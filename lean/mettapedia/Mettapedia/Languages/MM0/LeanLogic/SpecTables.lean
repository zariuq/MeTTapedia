module

meta import Lean
public import Mettapedia.Languages.MM0.SpecParserSoundness.Composition
public import Mettapedia.Languages.MM0.GSLTCompleteness
public meta import Mettapedia.Languages.MM0.Kernel.ProofChecking
public meta import Mettapedia.Languages.MM0.Kernel.TheoryAdmission
-- `import all` is required so kernel `rfl`/`decide` can reduce hidden stdlib & spec-parser bodies during byte-level verification.
import all Mettapedia.Languages.MM0.SpecParserSoundness.Composition
import all Mettapedia.Languages.MM0.SpecParserSoundness.Statements
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except

/-!
# Certified MM0 specification tables decoded from exact `core.mm0` and `mm0-rs join alpha.mm0` bytes

An untrusted `meta` declaration extractor reads raw `.mm0` bytes at elaboration time and
produces candidate `Kernel.ProofDeclaration` lists (`sort`, `term`, `axiom`, `delimiter`),
just as `#judgment_module_file` elaborates `.module` sources. The Lean kernel never trusts
the extractor: it runs `SpecParserSoundness.specVerifyBytes?` directly on the raw `List UInt8`
byte stream via `decide +kernel`, and `specVerifyBytes?_sound` certifies that the resulting
`Kernel.Theory` is the unique `SpecFileMeaning` of those exact bytes and satisfies
`Kernel.Theory.WellFormed`.

We instantiate this on:
1. the exact on-disk bytes of `metta/mm0/lean/core.mm0` (`coreBytes`, `coreTheory`), and
2. the exact bytes produced by `mm0-rs join alpha.mm0` (`leanAlphaJoinedBytes`,
   `leanAlphaTheory`), assembled directly from `core.mm0` and `alpha.mm0` without modifying
   either file and cross-checked byte-for-byte against stock `mm0-rs join alpha.mm0`.

From the certified decoded tables we prove `tableWF`, `binderSortsNonFree`, sort/term/axiom
counts, and the exact native-binder GSLT arities of `lam`, `pi`, and `subst` in
`mm0Sig leanAlphaTheory` (and `mm0Sig coreTheory`).
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.SpecTables

open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.SpecGrammarStage1
open Mettapedia.Languages.MM0.SpecGrammarStage2
open Mettapedia.Languages.MM0.SpecParserSoundness
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness

/-! ## Fast `applyDecls` projection linked to `specVerifyBytes?` -/

@[expose] public section

/-- Pure structural fold mirroring `Theory.step?`'s insertion order without re-checking. -/
def applyDecls (thy : Theory) (decls : List ProofDeclaration) : Theory :=
  decls.foldl (fun t d => d.admission.insert t) thy

theorem specStepDeclBytes?_theory_eq {st st' : SpecByteState} {thy thy' : Theory}
    {d : ProofDeclaration}
    (h : specStepDeclBytes? st thy d = some (st', thy')) :
    thy' = d.admission.insert thy := by
  unfold specStepDeclBytes? at h
  have hstep : ∀ {a : Admission} {t : Theory},
      Theory.step? thy a = some t → t = a.insert thy := by
    intro a t ht
    unfold Theory.step? at ht
    split at ht
    · exact (Option.some.inj ht).symm
    · cases ht
  split at h
  · split at h
    · cases hs : Theory.step? thy d.admission with
      | none => simp [hs] at h
      | some t =>
          simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          exact h.2.symm.trans (hstep hs)
    · cases h
  · cases hd : d.admission with
    | sort idx info =>
        simp only [hd, bind, Option.bind] at h
        cases h1 : stepSortBytes st idx info with
        | none => simp [h1] at h
        | some s1 =>
            simp only [h1] at h
            cases h2 : Theory.step? thy (.sort idx info) with
            | none => simp [h2] at h
            | some t2 =>
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                exact h.2.symm.trans (hstep h2)
    | term idx tdecl =>
        simp only [hd, bind, Option.bind] at h
        cases h1 : stepTermBytes st idx tdecl with
        | none => simp [h1] at h
        | some s1 =>
            simp only [h1] at h
            cases h2 : Theory.step? thy (.term idx tdecl) with
            | none => simp [h2] at h
            | some t2 =>
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                exact h.2.symm.trans (hstep h2)
    | definition idx tdecl body =>
        simp only [hd, bind, Option.bind] at h
        cases h1 : stepDefBytes st idx tdecl body with
        | none => simp [h1] at h
        | some s1 =>
            simp only [h1] at h
            cases h2 : Theory.step? thy (.definition idx tdecl body) with
            | none => simp [h2] at h
            | some t2 =>
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                exact h.2.symm.trans (hstep h2)
    | axiomDecl idx thdecl =>
        simp only [hd, bind, Option.bind] at h
        cases h1 : stepThmBytes st idx true thdecl with
        | none => simp [h1] at h
        | some s1 =>
            simp only [h1] at h
            cases h2 : Theory.step? thy (.axiomDecl idx thdecl) with
            | none => simp [h2] at h
            | some t2 =>
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                exact h.2.symm.trans (hstep h2)
    | theoremDecl idx thdecl dummies proof =>
        simp only [hd, bind, Option.bind] at h
        cases h1 : stepThmBytes st idx false thdecl with
        | none => simp [h1] at h
        | some s1 =>
            simp only [h1] at h
            cases h2 : Theory.step? thy (.theoremDecl idx thdecl dummies proof) with
            | none => simp [h2] at h
            | some t2 =>
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                exact h.2.symm.trans (hstep h2)

theorem specRunDeclsBytes?_theory_eq {st st' : SpecByteState} {thy thy' : Theory}
    {decls : List ProofDeclaration}
    (h : specRunDeclsBytes? st thy decls = some (st', thy')) :
    thy' = applyDecls thy decls := by
  induction decls generalizing st thy with
  | nil =>
      simp only [specRunDeclsBytes?, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.symm
  | cons d rest ih =>
      simp only [specRunDeclsBytes?, bind, Option.bind] at h
      cases hs : specStepDeclBytes? st thy d with
      | none => simp [hs] at h
      | some p =>
          rcases p with ⟨st1, thy1⟩
          simp only [hs] at h
          have h1 := specStepDeclBytes?_theory_eq hs
          subst thy1
          exact ih h

theorem specVerifyBytes?_eq_applyDecls {bs : List UInt8} {decls : List ProofDeclaration}
    (hok : (specVerifyBytes? bs decls).isSome = true) :
    specVerifyBytes? bs decls = some (applyDecls {} decls) := by
  cases hv : specVerifyBytes? bs decls with
  | none => simp [hv] at hok
  | some thy =>
      have hthy : thy = applyDecls {} decls := by
        unfold specVerifyBytes? at hv
        simp only [bind, Option.bind] at hv
        cases hr : specRunDeclsBytes? (SpecByteState.init bs) {} decls with
        | none => simp [hr] at hv
        | some p =>
            rcases p with ⟨stEnd, thyEnd⟩
            simp only [hr] at hv
            cases hf : stepFinishBytes stEnd with
            | none => simp [hf] at hv
            | some _ =>
                simp only [hf, Option.some.injEq] at hv
                subst hv
                exact specRunDeclsBytes?_theory_eq hr
      rw [hthy]

end

/-! ## Untrusted `meta` `.mm0` extractor and elaboration commands -/

public meta section

open Lean Elab Command

inductive OuterTok where
  | ident (s : String)
  | sym (c : Char)
  | math (s : String)
  deriving DecidableEq, Repr

inductive MathTok where
  | lparen
  | rparen
  | ident (s : String)
  deriving DecidableEq, Repr

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

def dropLine : List Char → List Char
  | [] => []
  | '\n' :: cs => cs
  | _ :: cs => dropLine cs

def takeIdent (acc : List Char) : List Char → String × List Char
  | c :: cs =>
      if isIdentChar c then takeIdent (c :: acc) cs
      else (String.ofList acc.reverse, c :: cs)
  | [] => (String.ofList acc.reverse, [])

def takeMath (acc : List Char) : List Char → Option (String × List Char)
  | [] => none
  | '$' :: cs => some (String.ofList acc.reverse, cs)
  | c :: cs => takeMath (c :: acc) cs

def lexOuterAux : Nat → List Char → List OuterTok → Option (List OuterTok)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | _, [], acc => some acc.reverse
  | fuel + 1, c :: cs, acc =>
      if c == ' ' || c == '\n' then
        lexOuterAux fuel cs acc
      else if c == '-' then
        match cs with
        | '-' :: rest => lexOuterAux fuel (dropLine rest) acc
        | _ => none
      else if c == '$' then
        match takeMath [] cs with
        | none => none
        | some (m, rest) => lexOuterAux fuel rest (.math m :: acc)
      else if c == ';' || c == ':' || c == '{' || c == '}' || c == '(' || c == ')' || c == '>' then
        lexOuterAux fuel cs (.sym c :: acc)
      else if isIdentChar c then
        let (name, rest) := takeIdent [c] cs
        lexOuterAux fuel rest (.ident name :: acc)
      else
        none

def lexOuter (s : String) : Option (List OuterTok) :=
  let cs := s.toList
  lexOuterAux (cs.length + 1) cs []

def isMathDelim (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '(' || c == ')'

def takeMathIdent (acc : List Char) : List Char → String × List Char
  | c :: cs =>
      if !isMathDelim c then takeMathIdent (c :: acc) cs
      else (String.ofList acc.reverse, c :: cs)
  | [] => (String.ofList acc.reverse, [])

def lexMathAux : Nat → List Char → List MathTok → List MathTok
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | fuel + 1, c :: cs, acc =>
      if c == ' ' || c == '\n' then lexMathAux fuel cs acc
      else if c == '(' then lexMathAux fuel cs (.lparen :: acc)
      else if c == ')' then lexMathAux fuel cs (.rparen :: acc)
      else
        let (tok, rest) := takeMathIdent [c] cs
        lexMathAux fuel rest (.ident tok :: acc)

def lexMath (s : String) : List MathTok :=
  let cs := s.toList
  lexMathAux (cs.length + 1) cs []

mutual

def parseMathAtom (vars terms : List (String × Nat)) :
    Nat → List MathTok → Option (Preterm × List MathTok)
  | 0, _ => none
  | _, [] => none
  | _, .rparen :: _ => none
  | _, .ident name :: rest =>
      match vars.lookup name with
      | some v => some (.var v, rest)
      | none =>
          match terms.lookup name with
          | some t => some (.term t, rest)
          | none => none
  | fuel + 1, .lparen :: rest => do
      let (head, rest1) ← parseMathAtom vars terms fuel rest
      let (args, rest2) ← parseMathArgs vars terms fuel rest1 []
      match rest2 with
      | .rparen :: rest3 => some (Preterm.applyArgs head args, rest3)
      | _ => none

def parseMathArgs (vars terms : List (String × Nat)) :
    Nat → List MathTok → List Preterm → Option (List Preterm × List MathTok)
  | 0, _, _ => none
  | _, [], acc => some (acc.reverse, [])
  | _, .rparen :: rest, acc => some (acc.reverse, .rparen :: rest)
  | fuel + 1, toks, acc => do
      let (arg, rest) ← parseMathAtom vars terms fuel toks
      parseMathArgs vars terms fuel rest (arg :: acc)

end

def parseMathFormula (vars terms : List (String × Nat)) (m : String) : Option Preterm := do
  let toks := lexMath m
  let fuel := toks.length + 2
  let (head, rest1) ← parseMathAtom vars terms fuel toks
  let (args, rest2) ← parseMathArgs vars terms fuel rest1 []
  match rest2 with
  | [] => some (Preterm.applyArgs head args)
  | _ :: _ => none

structure RawBinderSpec where
  isBound : Bool
  sort : Nat
  deps : List Nat

inductive RawDeclSpec where
  | sort (idx : Nat) (info : SortInfo)
  | term (idx : Nat) (args : List RawBinderSpec) (retSort : Nat) (retDeps : List Nat)
  | axiomDecl (idx : Nat) (args : List RawBinderSpec) (hyps : List Preterm) (concl : Preterm)

structure ParseEnv where
  sorts : List (String × Nat) := []
  terms : List (String × Nat) := []
  nextSort : Nat := 0
  nextTerm : Nat := 0
  nextThm : Nat := 0

def skipUntilSemi : List OuterTok → Option (List OuterTok)
  | [] => none
  | .sym ';' :: rest => some rest
  | _ :: rest => skipUntilSemi rest

def takeIdents (acc : List String) : List OuterTok → List String × List OuterTok
  | .ident s :: rest => takeIdents (s :: acc) rest
  | rest => (acc.reverse, rest)

def lookupDepsList (vars : List (String × Nat)) : List String → Option (List Nat)
  | [] => some []
  | d :: ds => do
      let idx ← vars.lookup d
      let rest ← lookupDepsList vars ds
      some (idx :: rest)

def parseBinderGroups (sorts : List (String × Nat)) (terms : List (String × Nat)) :
    Nat → List OuterTok → List RawBinderSpec → List (String × Nat) → List Preterm →
    Option (List RawBinderSpec × List (String × Nat) × List Preterm × List OuterTok)
  | 0, _, _, _, _ => none
  | fuel + 1, .sym '{' :: rest, binders, vars, hyps => do
      let (names, rest1) := takeIdents [] rest
      match rest1 with
      | .sym ':' :: .ident sortName :: .sym '}' :: rest2 =>
          let sid ← sorts.lookup sortName
          let (binders', vars') := names.foldl
            (fun (acc : List RawBinderSpec × List (String × Nat)) nm =>
              let idx := acc.1.length
              (acc.1 ++ [⟨true, sid, []⟩], acc.2 ++ [(nm, idx)]))
            (binders, vars)
          parseBinderGroups sorts terms fuel rest2 binders' vars' hyps
      | _ => none
  | fuel + 1, .sym '(' :: rest, binders, vars, hyps => do
      let (names, rest1) := takeIdents [] rest
      match rest1 with
      | .sym ':' :: .math m :: .sym ')' :: rest2 =>
          if names.length != 1 then none
          else
            let f ← parseMathFormula vars terms m
            parseBinderGroups sorts terms fuel rest2 binders vars (hyps ++ [f])
      | .sym ':' :: .ident sortName :: rest2 =>
          let sid ← sorts.lookup sortName
          let (depNames, rest3) := takeIdents [] rest2
          match rest3 with
          | .sym ')' :: rest4 =>
              let deps ← lookupDepsList vars depNames
              let (binders', vars') := names.foldl
                (fun (acc : List RawBinderSpec × List (String × Nat)) nm =>
                  let idx := acc.1.length
                  (acc.1 ++ [⟨false, sid, deps⟩], acc.2 ++ [(nm, idx)]))
                (binders, vars)
              parseBinderGroups sorts terms fuel rest4 binders' vars' hyps
          | _ => none
      | _ => none
  | _, rest, binders, vars, hyps => some (binders, vars, hyps, rest)

def parseTermArrows (sorts : List (String × Nat)) (vars : List (String × Nat)) :
    Nat → List OuterTok → List RawBinderSpec → Option (List RawBinderSpec × Nat × List Nat × List OuterTok)
  | 0, _, _ => none
  | fuel + 1, .ident sortName :: rest, acc => do
      let sid ← sorts.lookup sortName
      let (depNames, rest1) := takeIdents [] rest
      let deps ← lookupDepsList vars depNames
      match rest1 with
      | .sym '>' :: rest2 =>
          parseTermArrows sorts vars fuel rest2 (acc ++ [⟨false, sid, deps⟩])
      | .sym ';' :: rest2 =>
          some (acc, sid, deps, rest2)
      | _ => none
  | _, _, _ => none

def parseFormulaArrows (vars terms : List (String × Nat)) :
    Nat → List OuterTok → List Preterm → Option (List Preterm × Preterm × List OuterTok)
  | 0, _, _ => none
  | fuel + 1, .math m :: rest, hyps => do
      let f ← parseMathFormula vars terms m
      match rest with
      | .sym '>' :: rest1 =>
          parseFormulaArrows vars terms fuel rest1 (hyps ++ [f])
      | .sym ';' :: rest1 =>
          some (hyps, f, rest1)
      | _ => none
  | _, _, _ => none

def parseSortMods : List OuterTok → SortInfo → Option (SortInfo × List OuterTok)
  | .ident "pure" :: rest, info => parseSortMods rest { info with pure := true }
  | .ident "strict" :: rest, info => parseSortMods rest { info with strict := true }
  | .ident "provable" :: rest, info => parseSortMods rest { info with provable := true }
  | .ident "free" :: rest, info => parseSortMods rest { info with free := true }
  | .ident "sort" :: rest, info => some (info, rest)
  | _, _ => none

def parseDeclsLoop :
    Nat → ParseEnv → List OuterTok → List RawDeclSpec → Option (List RawDeclSpec)
  | 0, _, [], acc => some acc.reverse
  | 0, _, _ :: _, _ => none
  | _, _, [], acc => some acc.reverse
  | fuel + 1, env, toks, acc =>
      match toks with
      | .ident "delimiter" :: rest => do
          let rest' ← skipUntilSemi rest
          parseDeclsLoop fuel env rest' acc
      | .ident "term" :: .ident name :: rest => do
          let (binders, vars, hyps, rest1) ←
            parseBinderGroups env.sorts env.terms (rest.length + 1) rest [] [] []
          if !hyps.isEmpty then none
          else
            match rest1 with
            | .sym ':' :: rest2 => do
                let (fullBinders, retSort, retDeps, rest3) ←
                  parseTermArrows env.sorts vars (rest2.length + 1) rest2 binders
                let env' := { env with
                  terms := env.terms ++ [(name, env.nextTerm)]
                  nextTerm := env.nextTerm + 1 }
                parseDeclsLoop fuel env' rest3 (.term env.nextTerm fullBinders retSort retDeps :: acc)
            | _ => none
      | .ident "axiom" :: .ident _name :: rest => do
          let (binders, vars, hyps0, rest1) ←
            parseBinderGroups env.sorts env.terms (rest.length + 1) rest [] [] []
          match rest1 with
          | .sym ':' :: rest2 => do
              let (hyps, concl, rest3) ←
                parseFormulaArrows vars env.terms (rest2.length + 1) rest2 hyps0
              let env' := { env with nextThm := env.nextThm + 1 }
              parseDeclsLoop fuel env' rest3 (.axiomDecl env.nextThm binders hyps concl :: acc)
          | _ => none
      | _ => do
          let (info, rest) ← parseSortMods toks {}
          match rest with
          | .ident name :: .sym ';' :: rest' =>
              let env' := { env with
                sorts := env.sorts ++ [(name, env.nextSort)]
                nextSort := env.nextSort + 1 }
              parseDeclsLoop fuel env' rest' (.sort env.nextSort info :: acc)
          | _ => none

/-- Untrusted declaration extractor for definition-free prefix `.mm0` files. -/
def parseSimpleMM0 (text : String) : Option (List RawDeclSpec) := do
  let toks ← lexOuter text
  parseDeclsLoop (toks.length + 1) {} toks []

def quoteUInt8 (b : UInt8) : Term :=
  Syntax.mkNumLit (toString b.toNat)

def quoteBytes (bs : List UInt8) : MacroM Term := do
  let ts := bs.toArray.map quoteUInt8
  `(([$ts,*] : List UInt8))

def splitChunks (n : Nat) (bs : List UInt8) : List (List UInt8) :=
  let rec go (fuel : Nat) (xs : List UInt8) (acc : List (List UInt8)) : List (List UInt8) :=
    match fuel, xs with
    | 0, _ => acc.reverse
    | _, [] => acc.reverse
    | fuel + 1, _ => go fuel (xs.drop n) (xs.take n :: acc)
  go (bs.length / n + 2) bs []

def quoteFinsetNat : List Nat → MacroM Term
  | [] => `((∅ : Finset Nat))
  | x :: xs => do
      let rest ← quoteFinsetNat xs
      let lit := Syntax.mkNumLit (toString x)
      `(insert ($lit : Nat) $rest)

def quoteRawBinder (b : RawBinderSpec) : MacroM Term := do
  let lit := Syntax.mkNumLit (toString b.sort)
  if b.isBound then
    `(Binder.bound $lit)
  else
    let qds ← quoteFinsetNat b.deps
    `(Binder.regular $lit $qds)

def quotePreterm : Preterm → MacroM Term
  | .var i =>
      let lit := Syntax.mkNumLit (toString i)
      `(Preterm.var $lit)
  | .term i =>
      let lit := Syntax.mkNumLit (toString i)
      `(Preterm.term $lit)
  | .app f a => do
      let qf ← quotePreterm f
      let qa ← quotePreterm a
      `(Preterm.app $qf $qa)

def quoteBool (b : Bool) : MacroM Term :=
  if b then `(true) else `(false)

def quoteSortInfo (info : SortInfo) : MacroM Term := do
  let p ← quoteBool info.pure
  let s ← quoteBool info.strict
  let pr ← quoteBool info.provable
  let f ← quoteBool info.free
  `({ pure := $p, strict := $s, provable := $pr, free := $f : SortInfo })

def quoteRawDecl : RawDeclSpec → MacroM Term
  | .sort idx info => do
      let qi := Syntax.mkNumLit (toString idx)
      let qinfo ← quoteSortInfo info
      `(ProofDeclaration.mk (Admission.sort $qi $qinfo) false)
  | .term idx args retSort retDeps => do
      let qi := Syntax.mkNumLit (toString idx)
      let qbs ← args.toArray.mapM quoteRawBinder
      let qret := Syntax.mkNumLit (toString retSort)
      let qrds ← quoteFinsetNat retDeps
      `(ProofDeclaration.mk (Admission.term $qi ⟨[$qbs,*], $qret, $qrds⟩) false)
  | .axiomDecl idx args hyps concl => do
      let qi := Syntax.mkNumLit (toString idx)
      let qbs ← args.toArray.mapM quoteRawBinder
      let qhs ← hyps.toArray.mapM quotePreterm
      let qc ← quotePreterm concl
      `(ProofDeclaration.mk (Admission.axiomDecl $qi ⟨[$qbs,*], [$qhs,*], $qc⟩) false)

/-- Elaborate a raw `.mm0` string into kernel definitions `<name>Chunks`, `<name>Bytes`,
`<name>Decls`, and `<name>Theory`. The kernel subsequently certifies `<name>Theory` directly
against `<name>Bytes` via `specVerifyBytes?` and `specVerifyBytes?_sound`. -/
def elabMM0SpecDefs (baseName : Name) (text : String) : CommandElabM Unit := do
  let bs := text.toUTF8.toList
  let chunks := splitChunks 64 bs
  let some decls := parseSimpleMM0 text
    | throwError s!"parseSimpleMM0 failed while elaborating {baseName}"
  let qchunks ← liftMacroM (chunks.toArray.mapM quoteBytes)
  let qdecls ← liftMacroM (decls.toArray.mapM quoteRawDecl)
  let idChunks := mkIdent (baseName.appendAfter "ByteChunks")
  let idBytes := mkIdent (baseName.appendAfter "Bytes")
  let idDecls := mkIdent (baseName.appendAfter "Decls")
  let idTheory := mkIdent (baseName.appendAfter "Theory")
  elabCommand (← `(def $idChunks : List (List UInt8) := [$qchunks,*]))
  elabCommand (← `(def $idBytes : List UInt8 := List.flatten $idChunks))
  elabCommand (← `(def $idDecls : List ProofDeclaration := [$qdecls,*]))
  elabCommand (← `(def $idTheory : Theory := applyDecls {} $idDecls))

/-- Construct exact `mm0-rs join alpha.mm0` text from on-disk `core.mm0` and `alpha.mm0` texts. -/
def joinCoreAndAlphaText (coreText alphaText : String) : Except String String :=
  let header := "import \"core.mm0\";\n"
  if alphaText.startsWith header then
    let body := (alphaText.drop header.length).toString
    .ok <|
      "-- This is an autogenerated file constructed by `mm0-rs join alpha.mm0`.\n" ++
      "-- It concatenates the files:\n" ++
      "-- * core.mm0\n" ++
      "-- * alpha.mm0\n\n" ++
      "--------------\n-- core.mm0 --\n--------------\n" ++
      coreText ++
      "\n---------------\n-- alpha.mm0 --\n---------------\n\n" ++
      body
  else
    .error "alpha.mm0 did not start with expected `import \"core.mm0\";\\n` line"

end

/-! ## Elaboration commands for inline and on-disk `.mm0` specifications -/

@[expose] public section

scoped syntax (name := mm0SpecInlineCmd) "#mm0_spec_inline " ident str : command
scoped syntax (name := mm0CoreAlphaBundleCmd) "#mm0_core_alpha_bundle " str str : command

end

public meta section

open Lean Elab Command

@[command_elab mm0SpecInlineCmd]
def elabMM0SpecInline : CommandElab := fun stx => do
  let `(#mm0_spec_inline $id:ident $src:str) := stx | throwUnsupportedSyntax
  elabMM0SpecDefs id.getId src.getString

@[command_elab mm0CoreAlphaBundleCmd]
def elabMM0CoreAlphaBundle : CommandElab := fun stx => do
  let `(#mm0_core_alpha_bundle $coreRel:str $alphaRel:str) := stx | throwUnsupportedSyntax
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let coreText ← IO.FS.readFile (dir / coreRel.getString)
  let alphaText ← IO.FS.readFile (dir / alphaRel.getString)
  let joinedText ← match joinCoreAndAlphaText coreText alphaText with
    | .ok s => pure s
    | .error err => throwError err
  elabMM0SpecDefs `core coreText
  elabMM0SpecDefs `leanAlpha joinedText

end

/-! ## Certified tables decoded from on-disk `core.mm0` and `mm0-rs join alpha.mm0` -/

@[expose] public section

set_option maxRecDepth 200000 in
#mm0_core_alpha_bundle "../../../../../../metta/mm0/lean/core.mm0" "../../../../../../metta/mm0/lean/alpha.mm0"

set_option maxRecDepth 200000 in
theorem coreTheory_verified_isSome :
    (specVerifyBytes? coreBytes coreDecls).isSome = true := by
  decide +kernel

theorem coreTheory_verified :
    specVerifyBytes? coreBytes coreDecls = some coreTheory :=
  specVerifyBytes?_eq_applyDecls coreTheory_verified_isSome

/-- **Kernel-certified byte-level meaning of `core.mm0`:** `coreTheory` is the unique
`SpecFileMeaning` of the exact on-disk `coreBytes`, with `Kernel.Theory.WellFormed`. -/
theorem coreTheory_meaning :
    ∃ entries,
      SpecFileMeaning coreBytes entries ∧
      (∀ entries', SpecFileMeaning coreBytes entries' → entries' = entries) ∧
      Kernel.SpecificationAdmission.verify? entries coreDecls = some coreTheory ∧
      Kernel.Theory.WellFormed coreTheory ∧
      Kernel.SpecificationAdmission.declarationAxioms coreDecls =
        Kernel.SpecificationAdmission.specificationAxioms entries := by
  obtain ⟨entries, hmean, huniq, hver, _, hwf, hax⟩ := specVerifyBytes?_sound coreTheory_verified
  exact ⟨entries, hmean, huniq, hver, hwf, hax⟩

set_option maxRecDepth 200000 in
theorem coreTheory_tableWF : tableWF coreTheory = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem coreTheory_binderSortsNonFree : binderSortsNonFree coreTheory = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem leanAlphaTheory_verified_isSome :
    (specVerifyBytes? leanAlphaBytes leanAlphaDecls).isSome = true := by
  decide +kernel

theorem leanAlphaTheory_verified :
    specVerifyBytes? leanAlphaBytes leanAlphaDecls = some leanAlphaTheory :=
  specVerifyBytes?_eq_applyDecls leanAlphaTheory_verified_isSome

/-- **Kernel-certified byte-level meaning of `mm0-rs join alpha.mm0`:** `leanAlphaTheory` is the
unique `SpecFileMeaning` of the exact joined `leanAlphaBytes`, with `Kernel.Theory.WellFormed`. -/
theorem leanAlphaTheory_meaning :
    ∃ entries,
      SpecFileMeaning leanAlphaBytes entries ∧
      (∀ entries', SpecFileMeaning leanAlphaBytes entries' → entries' = entries) ∧
      Kernel.SpecificationAdmission.verify? entries leanAlphaDecls = some leanAlphaTheory ∧
      Kernel.Theory.WellFormed leanAlphaTheory ∧
      Kernel.SpecificationAdmission.declarationAxioms leanAlphaDecls =
        Kernel.SpecificationAdmission.specificationAxioms entries := by
  obtain ⟨entries, hmean, huniq, hver, _, hwf, hax⟩ := specVerifyBytes?_sound leanAlphaTheory_verified
  exact ⟨entries, hmean, huniq, hver, hwf, hax⟩

set_option maxRecDepth 200000 in
theorem leanAlphaTheory_tableWF : tableWF leanAlphaTheory = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem leanAlphaTheory_binderSortsNonFree : binderSortsNonFree leanAlphaTheory = true := by
  decide +kernel

/-! ## Decoded inventory and native-binder GSLT arities of `lam`, `pi`, `subst` -/

theorem coreTheory_counts :
    coreTheory.sorts.length = 10 ∧
    coreTheory.terms.length = 44 ∧
    coreTheory.definitions.length = 0 ∧
    coreTheory.theorems.length = 74 := by
  decide +kernel

theorem leanAlphaTheory_counts :
    leanAlphaTheory.sorts.length = 10 ∧
    leanAlphaTheory.terms.length = 45 ∧
    leanAlphaTheory.definitions.length = 0 ∧
    leanAlphaTheory.theorems.length = 82 := by
  decide +kernel

def claimSortIdx : Nat := 0
def numSortIdx : Nat := 1
def nameSortIdx : Nat := 2
def wordSortIdx : Nat := 3
def levelSortIdx : Nat := 4
def levelsSortIdx : Nat := 5
def maskSortIdx : Nat := 6
def worldSortIdx : Nat := 7
def scopeSortIdx : Nat := 8
def exprSortIdx : Nat := 9

def leanAlphaClaimSort : MM0Sort leanAlphaTheory := ⟨claimSortIdx, by decide +kernel⟩
def leanAlphaExprSort : MM0Sort leanAlphaTheory := ⟨exprSortIdx, by decide +kernel⟩

def leanAlphaClaimHead : MM0Head leanAlphaTheory :=
  ⟨leanAlphaClaimSort, by
    refine ⟨{ strict := true, provable := true }, ?_, rfl⟩
    decide +kernel⟩

def lamTermIdx : Nat := 20
def piTermIdx : Nat := 21
def substTermIdx : Nat := 39
def hasTermIdx : Nat := 40
def equationTermIdx : Nat := 41
def lookupTermIdx : Nat := 42
def eqTermIdx : Nat := 43
def alphaTermIdx : Nat := 44

theorem leanAlpha_lam_arity :
    ∃ (op : (mm0Sig leanAlphaTheory).Op leanAlphaExprSort),
      op.id = lamTermIdx ∧
      (mm0Sig leanAlphaTheory).arity op =
        [([], leanAlphaExprSort), ([leanAlphaExprSort], leanAlphaExprSort)] := by
  have hf : leanAlphaTheory.termSignature lamTermIdx =
      some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩ := by
    decide +kernel
  have har : termArity? leanAlphaTheory
      ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩ =
      some [([], leanAlphaExprSort), ([leanAlphaExprSort], leanAlphaExprSort)] := by
    decide +kernel
  exact ⟨⟨lamTermIdx, _, hf, rfl, _, har⟩, rfl, rfl⟩

theorem leanAlpha_pi_arity :
    ∃ (op : (mm0Sig leanAlphaTheory).Op leanAlphaExprSort),
      op.id = piTermIdx ∧
      (mm0Sig leanAlphaTheory).arity op =
        [([], leanAlphaExprSort), ([leanAlphaExprSort], leanAlphaExprSort)] := by
  have hf : leanAlphaTheory.termSignature piTermIdx =
      some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩ := by
    decide +kernel
  have har : termArity? leanAlphaTheory
      ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩ =
      some [([], leanAlphaExprSort), ([leanAlphaExprSort], leanAlphaExprSort)] := by
    decide +kernel
  exact ⟨⟨piTermIdx, _, hf, rfl, _, har⟩, rfl, rfl⟩

theorem leanAlpha_subst_arity :
    ∃ (op : (mm0Sig leanAlphaTheory).Op leanAlphaClaimSort),
      op.id = substTermIdx ∧
      (mm0Sig leanAlphaTheory).arity op =
        [([], leanAlphaExprSort), ([leanAlphaExprSort], leanAlphaExprSort), ([], leanAlphaExprSort)] := by
  have hf : leanAlphaTheory.termSignature substTermIdx =
      some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}, .regular exprSortIdx ∅],
            claimSortIdx, ∅⟩ := by
    decide +kernel
  have har : termArity? leanAlphaTheory
      ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}, .regular exprSortIdx ∅],
        claimSortIdx, ∅⟩ =
      some [([], leanAlphaExprSort), ([leanAlphaExprSort], leanAlphaExprSort), ([], leanAlphaExprSort)] := by
    decide +kernel
  exact ⟨⟨substTermIdx, _, hf, rfl, _, har⟩, rfl, rfl⟩

end

end Mettapedia.Languages.MM0.LeanLogic.SpecTables
