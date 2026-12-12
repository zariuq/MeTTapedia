module

public import Mettapedia.Languages.MM0.SpecParserSoundness.OuterLexer

public meta import Mettapedia.Languages.MM0.SpecParserSoundness.OuterLexer
import all Mettapedia.Languages.MM0.SpecParserSoundness.OuterLexer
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
@[expose] public section

/-!
# `MM0Spec.module` Soundness: Binder Groups and Arrow Types (`parseBinders_sound`)
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

namespace Mettapedia.Languages.MM0.SpecParserSoundness

open Mettapedia.GSLT.Readers.SLR (Sym Prod)
open Mettapedia.GSLT.Readers.TreeCheck (Tree Grammar Derives DerivesItems check)
open Mettapedia.GSLT.Readers.MM0.Math
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.SpecGrammarStage1
open Mettapedia.Languages.MM0.SpecGrammarStage2
open Mettapedia.Languages.MM0.RuleModuleSpecSoundness

/-! ### Section 5b-2: Binders, Arrow Types, General `notation`, and `nextDecl` -/

theorem eexprToSExpr_congr {t1 t2 v1 v2 : String → Option Nat}
    (ht : ∀ k, t1 k = t2 k) (hv : ∀ k, v1 k = v2 k) :
    ∀ e : EExpr, eexprToSExpr t1 v1 e = eexprToSExpr t2 v2 e := by
  intro e
  induction e using EExpr.rec
    (motive_2 := fun es => eexprToSExpr.eexprListToSExpr t1 v1 es = eexprToSExpr.eexprListToSExpr t2 v2 es) with
  | var x => simp [eexprToSExpr, hv x]
  | app f args ih => simp [eexprToSExpr, ht f, ih]
  | nil => rfl
  | cons a as iha ihas => simp [eexprToSExpr.eexprListToSExpr, iha, ihas]

/-- Computable Pratt-parser step budget from remaining byte length. -/
def formulaFuel (bs : List UInt8) : Nat := bs.length * 8 + 32

/-- Exact transcription of `is.dollar` (`MM0Spec.module` lines 2233–2234). -/
def isDollarHead : List UInt8 → Bool
  | 0x24 :: _ => true
  | _ => false

/-- Exact transcription of `is.ident-start` (`MM0Spec.module` lines 2235–2236). -/
def isIdentStartHead : List UInt8 → Bool
  | b :: _ => isIdentStartByte b
  | [] => false

/-- Exact transcription of `ty.match-binder` (`MM0Spec.module` lines 2343–2344). -/
def tyMatchBinder (curly : Bool) (srt : Nat) (deps : Finset Nat) : Binder → Bool
  | .bound s => curly && s == srt
  | .regular s d => !curly && s == srt && decide (deps = d)

private theorem tyMatchBinder_true_iff (curly : Bool) (srt : Nat) (deps : Finset Nat) (b : Binder) :
    tyMatchBinder curly srt deps b = true ↔
      (curly = true ∧ b = .bound srt) ∨ (curly = false ∧ b = .regular srt deps) := by
  cases b with
  | bound s =>
      cases curly
      · simp [tyMatchBinder]
      · simp only [tyMatchBinder, Bool.true_and, beq_iff_eq, true_and, Binder.bound.injEq,
          Bool.true_eq_false, false_and, or_false]
  | regular s d =>
      cases curly
      · simp only [tyMatchBinder, Bool.not_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq, Bool.false_eq_true, false_and, true_and, Binder.regular.injEq, false_or]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
      · simp [tyMatchBinder]

/-- Binder parsing context (`MM0Spec.module`: `bk.term`, `bk.def`, `bk.thm`). -/
inductive BKind where
  | term | def_ | thm
  deriving DecidableEq, Repr

/-- Single binder name parsed by `parseBNames` (with D.3a `._` refusal). -/
structure ParsedBName where
  dummy : Bool
  name : Option String
  deriving DecidableEq, Repr

def ParsedBName.toTokens : ParsedBName → List String
  | ⟨true, some s⟩ => [".", s]
  | ⟨false, some s⟩ => [s]
  | ⟨_, none⟩ => ["_"]

set_option linter.unusedVariables false in
/-- Exact transcription of `parse.bnames` (`MM0Spec.module` lines 2243–2251, including D.3a `._` refusal). -/
def parseBNames (bs : List UInt8) : Option (List ParsedBName × Bool × List UInt8) :=
  match chOuter 0x3A bs with
  | some rest => some ([], isDollarHead rest, rest)
  | none =>
      match hdot : chOuter 0x2E bs with
      | some afterDot =>
          match hid : lexIdent afterDot with
          | some (s, false, afterId) =>
              match parseBNames afterId with
              | some (more, isDol, rest) => some (⟨true, some s⟩ :: more, isDol, rest)
              | none => none
          | _ => none
      | none =>
          match hid : lexIdent bs with
          | some (s, blank, afterId) =>
              match parseBNames afterId with
              | some (more, isDol, rest) =>
                  some (⟨false, if blank then none else some s⟩ :: more, isDol, rest)
              | none => none
          | none => none
termination_by bs.length
decreasing_by
  · have h1 := (chOuter_spec (by decide : isSingleDelimByte 0x2E = true) hdot).1
    have h2 := (lexIdent_spec hid).1
    omega
  · have h1 := (lexIdent_spec hid).1
    omega

theorem parseBNames_spec :
    ∀ (bs rest : List UInt8) (bns : List ParsedBName) (isDol : Bool),
      parseBNames bs = some (bns, isDol, rest) →
      rest.length < bs.length ∧
      isDol = isDollarHead rest ∧
      (BytesValid bs → BytesValid rest) ∧
      (∀ bn ∈ bns, (bn.dummy = true → ∃ s, bn.name = some s) ∧
        (∀ s, bn.name = some s → isIdTok s = true)) ∧
      (∀ toks, LexesTo rest toks → LexesTo bs (bns.flatMap ParsedBName.toTokens ++ ":" :: toks)) := by
  suffices key : ∀ n (bs rest : List UInt8) (bns : List ParsedBName) (isDol : Bool),
      bs.length ≤ n →
      parseBNames bs = some (bns, isDol, rest) →
      rest.length < bs.length ∧
      isDol = isDollarHead rest ∧
      (BytesValid bs → BytesValid rest) ∧
      (∀ bn ∈ bns, (bn.dummy = true → ∃ s, bn.name = some s) ∧
        (∀ s, bn.name = some s → isIdTok s = true)) ∧
      (∀ toks, LexesTo rest toks → LexesTo bs (bns.flatMap ParsedBName.toTokens ++ ":" :: toks)) from
    fun bs rest bns isDol h => key bs.length bs rest bns isDol (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
      intro bs rest bns isDol hlen h
      cases bs with
      | nil => rw [parseBNames.eq_def] at h; simp [chOuter, lexIdent] at h
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro bs rest bns isDol hlen h
      rw [parseBNames.eq_def] at h
      cases hcol : chOuter 0x3A bs with
      | some r =>
          simp only [hcol, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          obtain ⟨hl, hbv, hlex⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3A = true) hcol
          have hcolStr : bytesToRawString [0x3A] = ":" := rfl
          rw [hcolStr] at hlex
          exact ⟨hl, rfl, hbv, by simp, fun toks ht => hlex toks ht⟩
      | none =>
          simp only [hcol] at h
          split at h
          · next afterDot hdot =>
              split at h
              · next s afterId hid =>
                  cases hrec : parseBNames afterId with
                  | none => simp [hrec] at h
                  | some res =>
                      rcases res with ⟨more, isDol', rest'⟩
                      simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl, rfl⟩
                      obtain ⟨hl1, hbv1, hlex1⟩ := chOuter_spec (by decide : isSingleDelimByte 0x2E = true) hdot
                      obtain ⟨hl2, hbv2, _, hid2, hlex2⟩ := lexIdent_spec hid
                      obtain ⟨hl3, hdol3, hbv3, hall3, hlex3⟩ := ih afterId rest' more isDol' (by omega) hrec
                      refine ⟨by omega, hdol3, fun hv => hbv3 (hbv2 (hbv1 hv)), ?_, ?_⟩
                      · intro bn hbn
                        rcases List.mem_cons.mp hbn with rfl | hm
                        · exact ⟨fun _ => ⟨s, rfl⟩, fun s' hs' => by cases Option.some.inj hs'; exact hid2 rfl⟩
                        · exact hall3 bn hm
                      · intro toks ht
                        have hdotStr : bytesToRawString [0x2E] = "." := rfl
                        rw [hdotStr] at hlex1
                        simpa [ParsedBName.toTokens, List.flatMap_cons] using
                          hlex1 _ (hlex2 _ (hlex3 toks ht))
              · cases h
          · next hdot =>
              split at h
              · next s blank afterId hid =>
                  cases hrec : parseBNames afterId with
                  | none => simp [hrec] at h
                  | some res =>
                      rcases res with ⟨more, isDol', rest'⟩
                      simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl, rfl⟩
                      obtain ⟨hl1, hbv1, hbl1, hid1, hlex1⟩ := lexIdent_spec hid
                      obtain ⟨hl2, hdol2, hbv2, hall2, hlex2⟩ := ih afterId rest' more isDol' (by omega) hrec
                      refine ⟨by omega, hdol2, fun hv => hbv2 (hbv1 hv), ?_, ?_⟩
                      · intro bn hbn
                        rcases List.mem_cons.mp hbn with rfl | hm
                        · refine ⟨(fun h => by cases h), fun s' hs' => ?_⟩
                          cases blank with
                          | true => simp at hs'
                          | false => cases Option.some.inj hs'; exact hid1 rfl
                        · exact hall2 bn hm
                      · intro toks ht
                        cases blank with
                        | true =>
                            have hsEq : s = "_" := hbl1 rfl
                            simpa [ParsedBName.toTokens, List.flatMap_cons, hsEq] using hlex1 _ (hlex2 toks ht)
                        | false =>
                            simpa [ParsedBName.toTokens, List.flatMap_cons] using hlex1 _ (hlex2 toks ht)
              · cases h

theorem di_nt_last {nt : String} {w : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar nt w t) :
    DerivesItems mm0Stage1Grammar [.nt nt] w [t] := by
  simpa only [List.append_nil] using DerivesItems.nt nt h .nil

/-- Stage 1 `ids` tree constructor from valid identifier strings. -/
private theorem ids_derives_of_valid (xs : List String) (h : ∀ x ∈ xs, isIdTok x = true) :
    ∃ t, Derives mm0Stage1Grammar "ids" xs t ∧ decodeIds t = some xs := by
  induction xs with
  | nil =>
      refine ⟨.node "ids_empty" [], ?_, rfl⟩
      exact Derives.node ⟨"ids_empty", "ids", []⟩ (by rw [stage1_prod_eq]; rfl) [] [] .nil
  | cons x rest ih =>
      obtain ⟨tr, htr, hdec⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      refine ⟨.node "ids_more" [.leaf "id_tok" x, tr], ?_, by simp [decodeIds, decodeLeaf, hdec]⟩
      exact Derives.node ⟨"ids_more", "ids", [.tok "id_tok", .nt "ids"]⟩
        (by rw [stage1_prod_eq]; rfl) (x :: rest) [.leaf "id_tok" x, tr]
        (.tok "id_tok" x (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
          (by simp [mm0Stage1Grammar, inSortUtf8, h x List.mem_cons_self])
          (di_nt_last htr))

/-- Stage 1 `ids` tree from non-dummy, non-blank `ParsedBName`s. -/
private theorem bns_to_ids_derives (bns : List ParsedBName)
    (h : ∀ bn ∈ bns, bn.dummy = false ∧ ∃ s, bn.name = some s ∧ isIdTok s = true) :
    ∃ xs t, bns.flatMap ParsedBName.toTokens = xs ∧
      bns.map ParsedBName.name = xs.map some ∧
      Derives mm0Stage1Grammar "ids" xs t ∧ decodeIds t = some xs := by
  induction bns with
  | nil =>
      obtain ⟨t, ht, hd⟩ := ids_derives_of_valid [] (by simp)
      exact ⟨[], t, rfl, rfl, ht, hd⟩
  | cons bn tl ih =>
      obtain ⟨hdum, s, hnm, hid⟩ := h bn List.mem_cons_self
      obtain ⟨xs, tr, hfl, hmp, htr, hdr⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      rcases bn with ⟨d, nm⟩
      dsimp only at hdum hnm; subst hdum; subst hnm
      refine ⟨s :: xs, .node "ids_more" [.leaf "id_tok" s, tr],
        by simp [ParsedBName.toTokens, hfl], by simp [hmp], ?_, by simp [decodeIds, decodeLeaf, hdr]⟩
      exact Derives.node ⟨"ids_more", "ids", [.tok "id_tok", .nt "ids"]⟩
        (by rw [stage1_prod_eq]; rfl) (s :: xs) [.leaf "id_tok" s, tr]
        (.tok "id_tok" s (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
          (by simp [mm0Stage1Grammar, inSortUtf8, hid]) (di_nt_last htr))

/-- Stage 1 `bids` tree from non-dummy `ParsedBName`s. -/
private theorem bns_to_bids_derives (bns : List ParsedBName)
    (h : ∀ bn ∈ bns, bn.dummy = false ∧ ∀ s, bn.name = some s → isIdTok s = true) :
    ∃ t, Derives mm0Stage1Grammar "bids" (bns.flatMap ParsedBName.toTokens) t ∧
      decodeBids t = some (bns.map ParsedBName.name) := by
  induction bns with
  | nil =>
      refine ⟨.node "bids_empty" [], ?_, rfl⟩
      exact Derives.node ⟨"bids_empty", "bids", []⟩ (by rw [stage1_prod_eq]; rfl) [] [] .nil
  | cons bn tl ih =>
      obtain ⟨hdum, hid⟩ := h bn List.mem_cons_self
      obtain ⟨tr, htr, hdr⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      rcases bn with ⟨d, nm⟩
      dsimp only at hdum hid; subst hdum
      cases nm with
      | none =>
          refine ⟨.node "bids_blank" [tr], ?_, by simp [decodeBids, hdr]⟩
          exact Derives.node ⟨"bids_blank", "bids", [.lit "_", .nt "bids"]⟩
            (by rw [stage1_prod_eq]; rfl) ("_" :: tl.flatMap ParsedBName.toTokens) [tr]
            (.lit "_" (di_nt_last htr))
      | some s =>
          refine ⟨.node "bids_more" [.leaf "id_tok" s, tr], ?_, by simp [decodeBids, decodeLeaf, hdr]⟩
          exact Derives.node ⟨"bids_more", "bids", [.tok "id_tok", .nt "bids"]⟩
            (by rw [stage1_prod_eq]; rfl) (s :: tl.flatMap ParsedBName.toTokens) [.leaf "id_tok" s, tr]
            (.tok "id_tok" s (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
              (by simp [mm0Stage1Grammar, inSortUtf8, hid s rfl]) (di_nt_last htr))

/-- Stage 1 `dummy_ids` tree from any valid `ParsedBName`s (matching `def` binders). -/
private theorem bns_to_dummyIds_derives (bns : List ParsedBName)
    (h : ∀ bn ∈ bns, (bn.dummy = true → ∃ s, bn.name = some s) ∧
      (∀ s, bn.name = some s → isIdTok s = true)) :
    ∃ t, Derives mm0Stage1Grammar "dummy_ids" (bns.flatMap ParsedBName.toTokens) t ∧
      decodeDummyIds t = some (bns.map fun bn => (bn.name, bn.dummy)) := by
  induction bns with
  | nil =>
      refine ⟨.node "dummy_ids_empty" [], ?_, rfl⟩
      exact Derives.node ⟨"dummy_ids_empty", "dummy_ids", []⟩ (by rw [stage1_prod_eq]; rfl) [] [] .nil
  | cons bn tl ih =>
      obtain ⟨hdum, hid⟩ := h bn List.mem_cons_self
      obtain ⟨tr, htr, hdr⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      rcases bn with ⟨d, nm⟩
      cases d with
      | true =>
          obtain ⟨s, rfl⟩ := hdum rfl
          have hd1 : Derives mm0Stage1Grammar "dummy_id" [".", s] (.node "dummy_dot" [.leaf "id_tok" s]) :=
            Derives.node ⟨"dummy_dot", "dummy_id", [.lit ".", .tok "id_tok"]⟩
              (by rw [stage1_prod_eq]; rfl) [".", s] [.leaf "id_tok" s]
              (.lit "." (.tok "id_tok" s (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                (by simp [mm0Stage1Grammar, inSortUtf8, hid s rfl]) .nil))
          refine ⟨.node "dummy_ids_more" [.node "dummy_dot" [.leaf "id_tok" s], tr], ?_,
            by simp [decodeDummyIds, decodeDummyId, decodeLeaf, hdr]⟩
          exact Derives.node ⟨"dummy_ids_more", "dummy_ids", [.nt "dummy_id", .nt "dummy_ids"]⟩
            (by rw [stage1_prod_eq]; rfl) ([".", s] ++ tl.flatMap ParsedBName.toTokens)
            [.node "dummy_dot" [.leaf "id_tok" s], tr] (.nt "dummy_id" hd1 (di_nt_last htr))
      | false =>
          cases nm with
          | none =>
              have hd1 : Derives mm0Stage1Grammar "dummy_id" ["_"] (.node "dummy_blank" []) :=
                Derives.node ⟨"dummy_blank", "dummy_id", [.lit "_"]⟩
                  (by rw [stage1_prod_eq]; rfl) ["_"] [] (.lit "_" .nil)
              refine ⟨.node "dummy_ids_more" [.node "dummy_blank" [], tr], ?_,
                by simp [decodeDummyIds, decodeDummyId, hdr]⟩
              exact Derives.node ⟨"dummy_ids_more", "dummy_ids", [.nt "dummy_id", .nt "dummy_ids"]⟩
                (by rw [stage1_prod_eq]; rfl) (["_"] ++ tl.flatMap ParsedBName.toTokens)
                [.node "dummy_blank" [], tr] (.nt "dummy_id" hd1 (di_nt_last htr))
          | some s =>
              have hd1 : Derives mm0Stage1Grammar "dummy_id" [s] (.node "dummy_plain" [.leaf "id_tok" s]) :=
                Derives.node ⟨"dummy_plain", "dummy_id", [.tok "id_tok"]⟩
                  (by rw [stage1_prod_eq]; rfl) [s] [.leaf "id_tok" s]
                  (.tok "id_tok" s (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                    (by simp [mm0Stage1Grammar, inSortUtf8, hid s rfl]) .nil)
              refine ⟨.node "dummy_ids_more" [.node "dummy_plain" [.leaf "id_tok" s], tr], ?_,
                by simp [decodeDummyIds, decodeDummyId, decodeLeaf, hdr]⟩
              exact Derives.node ⟨"dummy_ids_more", "dummy_ids", [.nt "dummy_id", .nt "dummy_ids"]⟩
                (by rw [stage1_prod_eq]; rfl) ([s] ++ tl.flatMap ParsedBName.toTokens)
                [.node "dummy_plain" [.leaf "id_tok" s], tr] (.nt "dummy_id" hd1 (di_nt_last htr))

set_option linter.unusedVariables false in
/-- Exact transcription of `parse.binders.deps` (`MM0Spec.module` lines 2327–2341). -/
def parseGrpDeps (closeByte : UInt8) (allowDeps : Bool) (lim : Nat)
    (expectedArgs : List Binder) (vars : List (String × Nat))
    (bs : List UInt8) (deps : Finset Nat) : Option (Finset Nat × List UInt8) :=
  match chOuter closeByte bs with
  | some rest => some (deps, rest)
  | none =>
      if !allowDeps then none
      else
        match hid : lexNamedIdent bs with
        | none => none
        | some (d, rest) =>
            match vars.lookup d with
            | none => none
            | some v =>
                if v < lim then
                  match expectedArgs[v]? with
                  | some (.bound _) => parseGrpDeps closeByte allowDeps lim expectedArgs vars rest (insert v deps)
                  | _ => none
                else none
termination_by bs.length
decreasing_by
  have := (lexNamedIdent_spec hid).1
  omega

set_option linter.unusedVariables false in
/-- Exact transcription of `parse.arrow.deps` (`MM0Spec.module` lines 2385–2393). -/
def parseArrowDeps (lim : Nat) (expectedArgs : List Binder) (vars : List (String × Nat))
    (bs : List UInt8) (deps : Finset Nat) : Option (Finset Nat × List UInt8) :=
  if isIdentStartHead bs then
    match hid : lexNamedIdent bs with
    | none => none
    | some (d, rest) =>
        match vars.lookup d with
        | none => none
        | some v =>
            if v < lim then
              match expectedArgs[v]? with
              | some (.bound _) => parseArrowDeps lim expectedArgs vars rest (insert v deps)
              | _ => none
            else none
  else some (deps, bs)
termination_by bs.length
decreasing_by
  have := (lexNamedIdent_spec hid).1
  omega

private theorem parseGrpDeps_spec (closeByte : UInt8) (hclose : isSingleDelimByte closeByte = true)
    (allowDeps : Bool) (lim : Nat) (expectedArgs : List Binder)
    (vars : List (String × Nat)) (depMap : List (String × Nat × Bool))
    (hdepRel : ∀ d v, vars.lookup d = some v → v < lim →
      (∃ s, expectedArgs[v]? = some (.bound s)) → depMap.lookup d = some (v, true)) :
    ∀ (bs rest : List UInt8) (acc deps : Finset Nat),
      parseGrpDeps closeByte allowDeps lim expectedArgs vars bs acc = some (deps, rest) →
      rest.length < bs.length ∧
      (BytesValid bs → BytesValid rest) ∧
      ∃ depNames depTree,
        (allowDeps = false → depNames = [] ∧ deps = acc) ∧
        Derives mm0Stage1Grammar "ids" depNames depTree ∧
        decodeIds depTree = some depNames ∧
        depNames.foldlM (fun a d => match depMap.lookup d with
          | some (idx, true) => some (insert idx a) | _ => none) acc = some deps ∧
        (∀ toks, LexesTo rest toks → LexesTo bs (depNames ++ bytesToRawString [closeByte] :: toks)) := by
  suffices key : ∀ n (bs rest : List UInt8) (acc deps : Finset Nat),
      bs.length ≤ n →
      parseGrpDeps closeByte allowDeps lim expectedArgs vars bs acc = some (deps, rest) →
      rest.length < bs.length ∧
      (BytesValid bs → BytesValid rest) ∧
      ∃ depNames depTree,
        (allowDeps = false → depNames = [] ∧ deps = acc) ∧
        Derives mm0Stage1Grammar "ids" depNames depTree ∧
        decodeIds depTree = some depNames ∧
        depNames.foldlM (fun a d => match depMap.lookup d with
          | some (idx, true) => some (insert idx a) | _ => none) acc = some deps ∧
        (∀ toks, LexesTo rest toks → LexesTo bs (depNames ++ bytesToRawString [closeByte] :: toks)) from
    fun bs rest acc deps h => key bs.length bs rest acc deps (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
      intro bs rest acc deps hlen h
      cases bs with
      | nil => rw [parseGrpDeps.eq_def] at h; simp [chOuter, lexNamedIdent, lexIdent] at h
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro bs rest acc deps hlen h
      rw [parseGrpDeps.eq_def] at h
      cases hcl : chOuter closeByte bs with
      | some r =>
          simp only [hcl, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hl, hbv, hlex⟩ := chOuter_spec hclose hcl
          obtain ⟨t0, ht0, hd0⟩ := ids_derives_of_valid [] (by simp)
          exact ⟨hl, hbv, [], t0, fun _ => ⟨rfl, rfl⟩, ht0, hd0, rfl, hlex⟩
      | none =>
          simp only [hcl] at h
          cases allowDeps with
          | false => simp at h
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              split at h
              · cases h
              · next d r1 hid =>
                  cases hlu : vars.lookup d with
                  | none => simp [hlu] at h
                  | some v =>
                      simp only [hlu] at h
                      by_cases hvlt : v < lim
                      · simp only [hvlt, ↓reduceIte] at h
                        cases hget : expectedArgs[v]? with
                        | none => simp [hget] at h
                        | some b =>
                            cases b with
                            | regular _ _ => simp [hget] at h
                            | bound s =>
                                simp only [hget] at h
                                obtain ⟨hl1, hbv1, hdId, hlex1⟩ := lexNamedIdent_spec hid
                                obtain ⟨hl2, hbv2, dn, dt, _, hdt, hdd, hfold, hlex2⟩ :=
                                  ih r1 rest (insert v acc) deps (by omega) h
                                have hdMap := hdepRel d v hlu hvlt ⟨s, hget⟩
                                refine ⟨by omega, fun hv => hbv2 (hbv1 hv), d :: dn,
                                  .node "ids_more" [.leaf "id_tok" d, dt],
                                  fun hf => Bool.noConfusion hf, ?_,
                                  by simp [decodeIds, decodeLeaf, hdd],
                                  by simp [List.foldlM_cons, hdMap, hfold],
                                  fun toks ht => hlex1 _ (hlex2 toks ht)⟩
                                exact Derives.node ⟨"ids_more", "ids", [.tok "id_tok", .nt "ids"]⟩
                                  (by rw [stage1_prod_eq]; rfl) (d :: dn) [.leaf "id_tok" d, dt]
                                  (.tok "id_tok" d (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                    (by simp [mm0Stage1Grammar, inSortUtf8, hdId]) (di_nt_last hdt))
                      · simp only [hvlt, ↓reduceIte] at h; cases h

private theorem parseArrowDeps_spec (lim : Nat) (expectedArgs : List Binder)
    (vars : List (String × Nat)) (depMap : List (String × Nat × Bool))
    (hdepRel : ∀ d v, vars.lookup d = some v → v < lim →
      (∃ s, expectedArgs[v]? = some (.bound s)) → depMap.lookup d = some (v, true)) :
    ∀ (bs rest : List UInt8) (acc deps : Finset Nat),
      parseArrowDeps lim expectedArgs vars bs acc = some (deps, rest) →
      rest.length ≤ bs.length ∧
      (BytesValid bs → BytesValid rest) ∧
      ∃ depNames depTree,
        Derives mm0Stage1Grammar "ids" depNames depTree ∧
        decodeIds depTree = some depNames ∧
        depNames.foldlM (fun a d => match depMap.lookup d with
          | some (idx, true) => some (insert idx a) | _ => none) acc = some deps ∧
        (∀ toks, LexesTo rest toks → LexesTo bs (depNames ++ toks)) := by
  suffices key : ∀ n (bs rest : List UInt8) (acc deps : Finset Nat),
      bs.length ≤ n →
      parseArrowDeps lim expectedArgs vars bs acc = some (deps, rest) →
      rest.length ≤ bs.length ∧
      (BytesValid bs → BytesValid rest) ∧
      ∃ depNames depTree,
        Derives mm0Stage1Grammar "ids" depNames depTree ∧
        decodeIds depTree = some depNames ∧
        depNames.foldlM (fun a d => match depMap.lookup d with
          | some (idx, true) => some (insert idx a) | _ => none) acc = some deps ∧
        (∀ toks, LexesTo rest toks → LexesTo bs (depNames ++ toks)) from
    fun bs rest acc deps h => key bs.length bs rest acc deps (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
      intro bs rest acc deps hlen h
      cases bs with
      | nil =>
          rw [parseArrowDeps.eq_def] at h
          simp only [isIdentStartHead, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨t0, ht0, hd0⟩ := ids_derives_of_valid [] (by simp)
          exact ⟨Nat.le_refl _, id, [], t0, ht0, hd0, rfl, fun _ ht => ht⟩
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro bs rest acc deps hlen h
      rw [parseArrowDeps.eq_def] at h
      by_cases hst : isIdentStartHead bs = true
      · simp only [hst, ↓reduceIte] at h
        split at h
        · cases h
        · next d r1 hid =>
            cases hlu : vars.lookup d with
            | none => simp [hlu] at h
            | some v =>
                simp only [hlu] at h
                by_cases hvlt : v < lim
                · simp only [hvlt, ↓reduceIte] at h
                  cases hget : expectedArgs[v]? with
                  | none => simp [hget] at h
                  | some b =>
                      cases b with
                      | regular _ _ => simp [hget] at h
                      | bound s =>
                          simp only [hget] at h
                          obtain ⟨hl1, hbv1, hdId, hlex1⟩ := lexNamedIdent_spec hid
                          obtain ⟨hl2, hbv2, dn, dt, hdt, hdd, hfold, hlex2⟩ :=
                            ih r1 rest (insert v acc) deps (by omega) h
                          have hdMap := hdepRel d v hlu hvlt ⟨s, hget⟩
                          refine ⟨by omega, fun hv => hbv2 (hbv1 hv), d :: dn,
                            .node "ids_more" [.leaf "id_tok" d, dt], ?_,
                            by simp [decodeIds, decodeLeaf, hdd],
                            by simp [List.foldlM_cons, hdMap, hfold],
                            fun toks ht => hlex1 _ (hlex2 toks ht)⟩
                          exact Derives.node ⟨"ids_more", "ids", [.tok "id_tok", .nt "ids"]⟩
                            (by rw [stage1_prod_eq]; rfl) (d :: dn) [.leaf "id_tok" d, dt]
                            (.tok "id_tok" d (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                              (by simp [mm0Stage1Grammar, inSortUtf8, hdId]) (di_nt_last hdt))
                · simp only [hvlt, ↓reduceIte] at h; cases h
      · simp only [hst, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨t0, ht0, hd0⟩ := ids_derives_of_valid [] (by simp)
        exact ⟨Nat.le_refl _, id, [], t0, ht0, hd0, rfl, fun _ ht => ht⟩

theorem parseFormula_provable_bytes_lt {ctx : SpecParseCtx} {fuel : Nat}
    {bs after : List UInt8} {target : Option Nat} {e : SExpr}
    (h : parseFormula ctx fuel bs target = some (e, after)) :
    after.length < bs.length := by
  cases bs with
  | nil => simp [parseFormula] at h
  | cons b rest =>
      by_cases hb : b = 0x24
      · subst hb
        simp only [parseFormula] at h
        cases hpe : parseExpr ctx fuel (wsMath rest) 0 with
        | none => simp [hpe] at h
        | some pr =>
            rcases pr with ⟨es, rem⟩
            simp only [hpe] at h
            cases hce : coerceExpr ctx.coeFuel ctx.coe ctx.termSig es.e es.sort target with
            | none => simp [hce] at h
            | some ce =>
                simp only [hce] at h
                cases rem with
                | nil => simp at h
                | cons b2 r2 =>
                    by_cases hb2 : b2 = 0x24
                    · subst hb2
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      obtain ⟨p1, hp1⟩ := wsMath_suffix rest
                      obtain ⟨p2, hp2⟩ := parseLoop_suffix ctx fuel _ _ _ _ es (0x24 :: r2) hpe
                      have hlen1 := congrArg List.length hp1
                      have hlen2 := congrArg List.length hp2
                      simp only [List.length_append, List.length_cons] at hlen1 hlen2 ⊢
                      omega
                    · exfalso
                      split at h
                      · next heq => exact hb2 (List.cons.inj heq).1
                      · cases h
      · exfalso
        unfold parseFormula at h
        split at h
        · next heq => exact hb (List.cons.inj heq).1
        · cases h

private theorem parseArrowDeps_length_le {lim : Nat} {expectedArgs : List Binder}
    {vars : List (String × Nat)} {bs rest : List UInt8} {acc deps : Finset Nat}
    (h : parseArrowDeps lim expectedArgs vars bs acc = some (deps, rest)) :
    rest.length ≤ bs.length := by
  have hspec := parseArrowDeps_spec lim expectedArgs vars
    (vars.map fun (d, v) => (d, v, true))
    (fun d v hlu _ _ => by
      clear h
      induction vars with
      | nil => simp at hlu
      | cons p tl ih =>
          rcases p with ⟨k, w⟩
          simp only [List.map_cons, List.lookup_cons] at hlu ⊢
          cases hdk : (d == k) with
          | true => simp only [hdk, Option.some.injEq] at hlu ⊢; subst hlu; rfl
          | false => simp only [hdk] at hlu ⊢; exact ih hlu)
    bs rest acc deps h
  exact hspec.1

/-- Result of `parseBinders` (`MM0Spec.module` `bdr.ok` plus local `varInfo` map). -/
structure BinderOut where
  vars : List (String × Nat)
  varInfo : Nat → Option (Nat × Bool)
  nvars : Nat
  rhyps : List SExpr
  rest : List UInt8

set_option linter.unusedVariables false in
/-- Exact transcription of `parse.arrow.loop` (`MM0Spec.module` lines 2362–2419). -/
def parseArrowLoop (st : SpecByteState) (bk : BKind)
    (expectedArgs : List Binder) (expectedRet : Option (Nat × Finset Nat))
    (argIdx nvars : Nat) (hadHyp : Bool)
    (vars : List (String × Nat)) (varInfo : Nat → Option (Nat × Bool))
    (rhyps : List SExpr) (bs : List UInt8) : Option BinderOut :=
  if isDollarHead bs then
    match bk with
    | .thm =>
        match hpf : parseFormula (st.toParseCtx vars varInfo) (formulaFuel bs) bs none with
        | none => none
        | some (e, afterDol) =>
            let afterW := wsOuter afterDol
            match hgt : chOuter 0x3E afterW with
            | some afterGt =>
                parseArrowLoop st bk expectedArgs expectedRet argIdx nvars true vars varInfo (e :: rhyps) afterGt
            | none =>
                if argIdx == expectedArgs.length then
                  some ⟨vars, varInfo, nvars, e :: rhyps, afterW⟩
                else none
    | .term | .def_ => none
  else if hadHyp then none
  else
    match hid : lexNamedIdent bs with
    | none => none
    | some (sName, rSort) =>
        match st.sortMap.lookup sName with
        | none => none
        | some srt =>
            match hdp : parseArrowDeps argIdx expectedArgs vars rSort ∅ with
            | none => none
            | some (deps, rDeps) =>
                match hgt : chOuter 0x3E rDeps with
                | some afterGt =>
                    if argIdx < expectedArgs.length then
                      match expectedArgs[argIdx]? with
                      | some eb =>
                          if tyMatchBinder false srt deps eb then
                            let varInfo' := fun k => if k == argIdx then some (srt, false) else varInfo k
                            parseArrowLoop st bk expectedArgs expectedRet (argIdx + 1) nvars false vars varInfo' rhyps afterGt
                          else none
                      | none => none
                    else none
                | none =>
                    match bk, expectedRet with
                    | .term, some (rs, rds) | .def_, some (rs, rds) =>
                        if srt == rs && decide (deps = rds) && argIdx == expectedArgs.length then
                          some ⟨vars, varInfo, nvars, rhyps, rDeps⟩
                        else none
                    | _, _ => none
termination_by bs.length
decreasing_by
  · have h1 := parseFormula_provable_bytes_lt hpf
    have hws := (wsOuter_spec afterDol).1
    have h2 := (chOuter_spec (by decide : isSingleDelimByte 0x3E = true) hgt).1
    dsimp only [afterW] at h2; omega
  · have h1 := (lexNamedIdent_spec hid).1
    have h2 := parseArrowDeps_length_le hdp
    have h3 := (chOuter_spec (by decide : isSingleDelimByte 0x3E = true) hgt).1
    omega

theorem parseFormula_lex_and_valid {bs inner after : List UInt8}
    (hbs : bs = 0x24 :: inner ++ 0x24 :: after)
    (hnoDol : ∀ b ∈ inner, b ≠ 0x24)
    (hbv : BytesValid bs) :
    (wsOuter after).length < bs.length ∧
    BytesValid (wsOuter after) ∧
    isMathTokUtf8 (bytesToRawString (0x24 :: inner ++ [0x24])) = true ∧
    (∀ toks, LexesTo (wsOuter after) toks →
      LexesTo bs (bytesToRawString (0x24 :: inner ++ [0x24]) :: toks)) := by
  subst hbs
  have ⟨hvAf, hmTok⟩ := bytesValid_mathTok hbv hnoDol
  have ⟨hlenW, hvW, hlexW⟩ := wsOuter_spec after
  refine ⟨by simp only [List.cons_append, List.length_cons, List.length_append]; omega,
    hvW hvAf, hmTok, fun toks ht => ?_⟩
  simpa only [List.cons_append] using LexesTo.math hnoDol (hlexW toks ht)

private theorem elabFormulaArrow_hadHyp_true {sortIdx : List (String × Nat)}
    {boundMap : List (String × Nat × Bool)} {arrow : List RawArrowItem}
    {bs : List Binder} {hs : List String} {c : String}
    (h : elabFormulaArrow sortIdx boundMap true arrow = some (bs, hs, c)) :
    bs = [] := by
  cases arrow with
  | nil => simp [elabFormulaArrow] at h
  | cons a rest =>
      cases a with
      | type _ _ => simp [elabFormulaArrow] at h
      | formula m =>
          cases rest with
          | nil =>
              simp only [elabFormulaArrow, Option.some.injEq, Prod.mk.injEq] at h
              exact h.1.symm
          | cons b rest' =>
              simp only [elabFormulaArrow, bind, Option.bind, pure] at h
              cases hrec : elabFormulaArrow sortIdx boundMap true (b :: rest') with
              | none => simp [hrec] at h
              | some triple =>
                  rcases triple with ⟨bs', hs', c'⟩
                  simp only [hrec] at h
                  by_cases he : (!bs'.isEmpty) = true
                  · simp [he] at h
                  · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    exact h.1.symm

theorem elabTermArrow_nonempty {sortIdx : List (String × Nat)}
    {boundMap : List (String × Nat × Bool)} {arrow : List RawArrowItem}
    {res} (h : elabTermArrow sortIdx boundMap arrow = some res) :
    arrow ≠ [] := by
  intro heq; subst heq; simp [elabTermArrow] at h

/-- Soundness of `parseArrowLoop` against Stage 1 `"arrow"`/`"farrow"` and Stage 2
`elabTermArrow`/`elabFormulaArrow` + `ElabFormulas`/`ElabFormula`. -/
theorem parseArrowLoop_sound
    {senv : SpecDeclEnv} {st : SpecByteState}
    (href : SpecStateRefines senv st)
    (bk : BKind) (expectedArgs : List Binder) (expectedRet : Option (Nat × Finset Nat))
    {scope : List Var} {vars : List (String × Nat)}
    {depMap : List (String × Nat × Bool)}
    (hvarInj : ∀ x1 x2 vid, vars.lookup x1 = some vid → vars.lookup x2 = some vid → x1 = x2)
    (hscopeHas : ∀ v, v ∈ scope → (vars.lookup v.name).isSome = true)
    (hdepRel : ∀ d v, vars.lookup d = some v → v < expectedArgs.length →
      (∃ s, expectedArgs[v]? = some (.bound s)) → depMap.lookup d = some (v, true)) :
    ∀ (bs : List UInt8) (argIdx nvars : Nat) (hadHyp : Bool)
      (varInfo : Nat → Option (Nat × Bool)) (rhyps : List SExpr) (out : BinderOut),
      argIdx ≤ expectedArgs.length →
      (∀ x v, vars.lookup x = some v → v < argIdx ∨ expectedArgs.length ≤ v) →
      (∀ x vid, vars.lookup x = some vid →
        ∃ v s, scope.find? (·.name == x) = some v ∧
          senv.sortIdx.lookup v.sort = some s ∧ varInfo vid = some (s, v.bound)) →
      BytesValid bs →
      parseArrowLoop st bk expectedArgs expectedRet argIdx nvars hadHyp vars varInfo rhyps bs = some out →
      out.vars = vars ∧
      out.nvars = nvars ∧
      out.rest.length < bs.length ∧
      BytesValid out.rest ∧
      (∀ k, expectedArgs.length ≤ k → out.varInfo k = varInfo k) ∧
      (∀ x vid, vars.lookup x = some vid → out.varInfo vid = varInfo vid) ∧
      match bk with
      | .term | .def_ =>
          hadHyp = false ∧
          out.rhyps = rhyps ∧
          ∃ rs rds, expectedRet = some (rs, rds) ∧
          ∃ arrowToks arrowTree arrow extraBs extraSigs rsName,
            Derives mm0Stage1Grammar "arrow" arrowToks arrowTree ∧
            decodeArrow arrowTree = some arrow ∧
            elabTermArrow senv.sortIdx depMap arrow = some (extraBs, extraSigs, rs, rsName, rds) ∧
            extraBs = expectedArgs.drop argIdx ∧
            arrow.length = extraBs.length + 1 ∧
            extraSigs.length = extraBs.length ∧
            senv.sortIdx.lookup rsName = some rs ∧
            (∀ i (hi : i < extraBs.length),
              ∃ sn sid, extraSigs[i]? = some (sn, false) ∧
                senv.sortIdx.lookup sn = some sid ∧
                ∃ ds, extraBs[i] = .regular sid ds) ∧
            (∀ toks, LexesTo out.rest toks → LexesTo bs (arrowToks ++ toks))
      | .thm =>
          ∃ arrowToks arrowTree arrow extraBs arrowHyps conclMath,
          ∃ (arrowHypSes : List SExpr) (conclSe : SExpr),
            Derives mm0Stage1Grammar "farrow" arrowToks arrowTree ∧
            decodeFArrow arrowTree = some arrow ∧
            elabFormulaArrow senv.sortIdx depMap hadHyp arrow = some (extraBs, arrowHyps, conclMath) ∧
            extraBs = expectedArgs.drop argIdx ∧
            ElabFormulas senv.mathEnv scope (fun k => senv.termIdx.lookup k) (fun k => vars.lookup k)
              arrowHyps (arrowHypSes.map SExpr.toPreterm) ∧
            (∃ conclE, ElabFormula senv.mathEnv scope conclMath conclE ∧
              eexprToSExpr (fun k => senv.termIdx.lookup k) (fun k => vars.lookup k) conclE = some conclSe) ∧
            out.rhyps = conclSe :: (arrowHypSes.reverse ++ rhyps) ∧
            (∀ toks, LexesTo out.rest toks → LexesTo bs (arrowToks ++ toks)) := by
  suffices key : ∀ n (bs : List UInt8) (argIdx nvars : Nat) (hadHyp : Bool)
      (varInfo : Nat → Option (Nat × Bool)) (rhyps : List SExpr) (out : BinderOut),
      bs.length ≤ n →
      argIdx ≤ expectedArgs.length →
      (∀ x v, vars.lookup x = some v → v < argIdx ∨ expectedArgs.length ≤ v) →
      (∀ x vid, vars.lookup x = some vid →
        ∃ v s, scope.find? (·.name == x) = some v ∧
          senv.sortIdx.lookup v.sort = some s ∧ varInfo vid = some (s, v.bound)) →
      BytesValid bs →
      parseArrowLoop st bk expectedArgs expectedRet argIdx nvars hadHyp vars varInfo rhyps bs = some out →
      out.vars = vars ∧
      out.nvars = nvars ∧
      out.rest.length < bs.length ∧
      BytesValid out.rest ∧
      (∀ k, expectedArgs.length ≤ k → out.varInfo k = varInfo k) ∧
      (∀ x vid, vars.lookup x = some vid → out.varInfo vid = varInfo vid) ∧
      match bk with
      | .term | .def_ =>
          hadHyp = false ∧
          out.rhyps = rhyps ∧
          ∃ rs rds, expectedRet = some (rs, rds) ∧
          ∃ arrowToks arrowTree arrow extraBs extraSigs rsName,
            Derives mm0Stage1Grammar "arrow" arrowToks arrowTree ∧
            decodeArrow arrowTree = some arrow ∧
            elabTermArrow senv.sortIdx depMap arrow = some (extraBs, extraSigs, rs, rsName, rds) ∧
            extraBs = expectedArgs.drop argIdx ∧
            arrow.length = extraBs.length + 1 ∧
            extraSigs.length = extraBs.length ∧
            senv.sortIdx.lookup rsName = some rs ∧
            (∀ i (hi : i < extraBs.length),
              ∃ sn sid, extraSigs[i]? = some (sn, false) ∧
                senv.sortIdx.lookup sn = some sid ∧
                ∃ ds, extraBs[i] = .regular sid ds) ∧
            (∀ toks, LexesTo out.rest toks → LexesTo bs (arrowToks ++ toks))
      | .thm =>
          ∃ arrowToks arrowTree arrow extraBs arrowHyps conclMath,
          ∃ (arrowHypSes : List SExpr) (conclSe : SExpr),
            Derives mm0Stage1Grammar "farrow" arrowToks arrowTree ∧
            decodeFArrow arrowTree = some arrow ∧
            elabFormulaArrow senv.sortIdx depMap hadHyp arrow = some (extraBs, arrowHyps, conclMath) ∧
            extraBs = expectedArgs.drop argIdx ∧
            ElabFormulas senv.mathEnv scope (fun k => senv.termIdx.lookup k) (fun k => vars.lookup k)
              arrowHyps (arrowHypSes.map SExpr.toPreterm) ∧
            (∃ conclE, ElabFormula senv.mathEnv scope conclMath conclE ∧
              eexprToSExpr (fun k => senv.termIdx.lookup k) (fun k => vars.lookup k) conclE = some conclSe) ∧
            out.rhyps = conclSe :: (arrowHypSes.reverse ++ rhyps) ∧
            (∀ toks, LexesTo out.rest toks → LexesTo bs (arrowToks ++ toks)) from
    fun bs argIdx nvars hadHyp varInfo rhyps out => key bs.length bs argIdx nvars hadHyp varInfo rhyps out (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro bs argIdx nvars hadHyp varInfo rhyps out hlen _ _ _ _ h
      cases bs with
      | nil =>
          rw [parseArrowLoop.eq_def] at h
          simp [isDollarHead, lexNamedIdent, lexIdent] at h
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro bs argIdx nvars hadHyp varInfo rhyps out hlen hargLe hnoGap hvarRel hbv h
      rw [parseArrowLoop.eq_def] at h
      by_cases hdol : isDollarHead bs = true
      · simp only [hdol, ↓reduceIte] at h
        cases bk with
        | term => simp at h
        | def_ => simp at h
        | thm =>
            simp only at h
            split at h
            · cases h
            · next e afterDol hpf =>
                have hctxRef := specStateRefines_toParseCtx href hvarInj hvarRel hscopeHas
                obtain ⟨inner, eC, hbsEq, hnoDol, hform, heC⟩ := parseFormula_provable_sound hctxRef hpf
                have heC' : eexprToSExpr (fun k => senv.termIdx.lookup k) (fun k => vars.lookup k) eC = some e := by
                  simpa only [SpecByteState.toParseCtx, href.termMapEq] using heC
                obtain ⟨hlenW, hbvW, hmTok, hlexM⟩ := parseFormula_lex_and_valid hbsEq hnoDol hbv
                let mStr := bytesToRawString (0x24 :: inner ++ [0x24])
                split at h
                · next afterGt hgt =>
                    obtain ⟨hlenG, hbvG, hlexG⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3E = true) hgt
                    obtain ⟨hov, hon, hore, hbvOut, hviHi, hviVars, hthm⟩ :=
                      ih afterGt argIdx nvars true varInfo (e :: rhyps) out
                        (by omega) hargLe hnoGap hvarRel (hbvG hbvW) h
                    obtain ⟨aToks, aTree, arrow', extraBs', arrowHyps', conclMath, aHypSes', conclSe,
                      hder', hdec', helab', hextra', hhyps', hconcl', hrhyps', hlex'⟩ := hthm
                    have hexNil : extraBs' = [] := elabFormulaArrow_hadHyp_true helab'
                    have hdropNil : expectedArgs.drop argIdx = [] := by rw [← hextra', hexNil]
                    have helabFull : elabFormulaArrow senv.sortIdx depMap hadHyp (.formula mStr :: arrow') =
                        some ([], mStr :: arrowHyps', conclMath) := by
                      cases arrow' with
                      | nil => simp [elabFormulaArrow] at helab'
                      | cons _ _ =>
                          simp [elabFormulaArrow, helab', hexNil]
                    refine ⟨hov, hon, by omega, hbvOut, hviHi, hviVars,
                      mStr :: ">" :: aToks,
                      .node "farrow_hyp" [.leaf "math_tok" mStr, aTree],
                      .formula mStr :: arrow', [], mStr :: arrowHyps', conclMath,
                      e :: aHypSes', conclSe, ?_,
                      by simp [decodeFArrow, decodeLeaf, hdec'],
                      helabFull, hdropNil.symm,
                      ElabFormulas.cons hform heC' hhyps',
                      hconcl',
                      by simpa [List.reverse_cons, List.append_assoc] using hrhyps',
                      fun toks ht => by
                        have hgtStr : bytesToRawString [0x3E] = ">" := rfl
                        rw [hgtStr] at hlexG
                        exact hlexM _ (hlexG _ (hlex' toks ht))⟩
                    exact Derives.node ⟨"farrow_hyp", "farrow", [.tok "math_tok", .lit ">", .nt "farrow"]⟩
                      (by rw [stage1_prod_eq]; rfl) (mStr :: ">" :: aToks) [.leaf "math_tok" mStr, aTree]
                      (.tok "math_tok" mStr (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                        (by simpa [mm0Stage1Grammar, inSortUtf8, mStr] using hmTok)
                        (.lit ">" (di_nt_last hder')))
                · next hgt =>
                    by_cases heq : (argIdx == expectedArgs.length) = true
                    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
                      subst out
                      have hidxEq : argIdx = expectedArgs.length := eq_of_beq heq
                      refine ⟨rfl, rfl, hlenW, hbvW, fun _ _ => rfl, fun _ _ _ => rfl,
                        [mStr], .node "farrow_last" [.leaf "math_tok" mStr],
                        [.formula mStr], [], [], mStr, [], e, ?_,
                        by simp [decodeFArrow, decodeLeaf],
                        rfl, by simp [hidxEq], .nil, ⟨eC, hform, heC'⟩, rfl,
                        fun toks ht => hlexM toks ht⟩
                      exact Derives.node ⟨"farrow_last", "farrow", [.tok "math_tok"]⟩
                        (by rw [stage1_prod_eq]; rfl) [mStr] [.leaf "math_tok" mStr]
                        (.tok "math_tok" mStr (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                          (by simpa [mm0Stage1Grammar, inSortUtf8, mStr] using hmTok) .nil)
                    · simp only [heq] at h; cases h
      · simp only [hdol, Bool.false_eq_true, ↓reduceIte] at h
        cases hadHyp with
        | true => simp at h
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases h
            · next sName rSort hid =>
                cases hslu : st.sortMap.lookup sName with
                | none => simp [hslu] at h
                | some srt =>
                    simp only [hslu] at h
                    split at h
                    · cases h
                    · next deps rDeps hdp =>
                        obtain ⟨hlenId, hbvId, hsIdTok, hlexId⟩ := lexNamedIdent_spec hid
                        have hsSortIdx : senv.sortIdx.lookup sName = some srt := by
                          rw [← href.sortMapEq]; exact hslu
                        obtain ⟨hlenDp, hbvDp, depNames, depTree, hdepDer, hdepDec, hdepFold, hlexDp⟩ :=
                          parseArrowDeps_spec argIdx expectedArgs vars depMap
                            (fun d v hlu hvlt hbd => hdepRel d v hlu (by omega) hbd)
                            rSort rDeps ∅ deps hdp
                        have hresD : resolveDeps depMap depNames = some deps := hdepFold
                        have htypDer : Derives mm0Stage1Grammar "typ" (sName :: depNames)
                            (.node "typ_deps" [.leaf "id_tok" sName, depTree]) :=
                          Derives.node ⟨"typ_deps", "typ", [.tok "id_tok", .nt "ids"]⟩
                            (by rw [stage1_prod_eq]; rfl) (sName :: depNames) [.leaf "id_tok" sName, depTree]
                            (.tok "id_tok" sName (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                              (by simp [mm0Stage1Grammar, inSortUtf8, hsIdTok]) (di_nt_last hdepDer))
                        have htypDec : decodeTyp (.node "typ_deps" [.leaf "id_tok" sName, depTree]) =
                            some (sName, depNames) := by
                          simp [decodeTyp, decodeLeaf, hdepDec]
                        split at h
                        · next afterGt hgt =>
                            by_cases hlt : argIdx < expectedArgs.length
                            · simp only [hlt, ↓reduceIte] at h
                              cases hget : expectedArgs[argIdx]? with
                              | none => simp [hget] at h
                              | some eb =>
                                  simp only [hget] at h
                                  by_cases htm : tyMatchBinder false srt deps eb = true
                                  · simp only [htm, ↓reduceIte] at h
                                    have hebEq : eb = .regular srt deps := by
                                      rcases (tyMatchBinder_true_iff false srt deps eb).mp htm with ⟨hf, _⟩ | ⟨_, hr⟩
                                      · exact Bool.noConfusion hf
                                      · exact hr
                                    subst eb
                                    obtain ⟨hlenG, hbvG, hlexG⟩ :=
                                      chOuter_spec (by decide : isSingleDelimByte 0x3E = true) hgt
                                    let varInfo' : Nat → Option (Nat × Bool) :=
                                      fun k => if k == argIdx then some (srt, false) else varInfo k
                                    have hviPres : ∀ x vid, vars.lookup x = some vid → varInfo' vid = varInfo vid := by
                                      intro x vid hlu
                                      have hne : vid ≠ argIdx := by
                                        rcases hnoGap x vid hlu with h1 | h2 <;> omega
                                      dsimp only [varInfo']; simp [beq_false_of_ne hne]
                                    have hviHi1 : ∀ k, expectedArgs.length ≤ k → varInfo' k = varInfo k := by
                                      intro k hk
                                      dsimp only [varInfo']; simp [beq_false_of_ne (by omega : k ≠ argIdx)]
                                    have hnoGap' : ∀ x v, vars.lookup x = some v →
                                        v < argIdx + 1 ∨ expectedArgs.length ≤ v := by
                                      intro x v hlu
                                      rcases hnoGap x v hlu with h1 | h2
                                      · exact Or.inl (by omega)
                                      · exact Or.inr h2
                                    have hvarRel' : ∀ x vid, vars.lookup x = some vid →
                                        ∃ v s, scope.find? (·.name == x) = some v ∧
                                          senv.sortIdx.lookup v.sort = some s ∧ varInfo' vid = some (s, v.bound) := by
                                      intro x vid hlu
                                      obtain ⟨v, s, hf, hs, hvi⟩ := hvarRel x vid hlu
                                      exact ⟨v, s, hf, hs, by rw [hviPres x vid hlu]; exact hvi⟩
                                    have hdropStep : expectedArgs.drop argIdx =
                                        .regular srt deps :: expectedArgs.drop (argIdx + 1) := by
                                      have h1 := List.drop_eq_getElem_cons hlt
                                      have hgetVal : expectedArgs[argIdx] = .regular srt deps := by
                                        rw [List.getElem?_eq_getElem hlt] at hget
                                        exact Option.some.inj hget
                                      simpa [hgetVal] using h1
                                    obtain ⟨hov, hon, hore, hbvOut, hviHi2, hviVars2, hrest⟩ :=
                                      ih afterGt (argIdx + 1) nvars false varInfo' rhyps out
                                        (by omega) (by omega) hnoGap' hvarRel' (hbvG (hbvDp (hbvId hbv))) h
                                    have hviHiAll : ∀ k, expectedArgs.length ≤ k → out.varInfo k = varInfo k :=
                                      fun k hk => (hviHi2 k hk).trans (hviHi1 k hk)
                                    have hviVarsAll : ∀ x vid, vars.lookup x = some vid → out.varInfo vid = varInfo vid :=
                                      fun x vid hlu => (hviVars2 x vid hlu).trans (hviPres x vid hlu)
                                    refine ⟨hov, hon, by omega, hbvOut, hviHiAll, hviVarsAll, ?_⟩
                                    cases bk with
                                    | thm =>
                                        obtain ⟨aToks, aTree, arrow', extraBs', arrowHyps', conclMath, aHypSes', conclSe,
                                          hder', hdec', helab', hextra', hhyps', hconcl', hrhyps', hlex'⟩ := hrest
                                        refine ⟨(sName :: depNames) ++ ">" :: aToks,
                                          .node "farrow_type" [.node "typ_deps" [.leaf "id_tok" sName, depTree], aTree],
                                          .type sName depNames :: arrow',
                                          .regular srt deps :: extraBs', arrowHyps', conclMath, aHypSes', conclSe,
                                          ?_, by simp [decodeFArrow, htypDec, hdec'],
                                          by simp [elabFormulaArrow, hsSortIdx, hresD, helab'],
                                          by rw [hdropStep, hextra'],
                                          hhyps', hconcl', hrhyps', ?_⟩
                                        · exact Derives.node ⟨"farrow_type", "farrow", [.nt "typ", .lit ">", .nt "farrow"]⟩
                                            (by rw [stage1_prod_eq]; rfl) ((sName :: depNames) ++ ">" :: aToks)
                                            [.node "typ_deps" [.leaf "id_tok" sName, depTree], aTree]
                                            (.nt "typ" htypDer (.lit ">" (di_nt_last hder')))
                                        · intro toks ht
                                          have hgtStr : bytesToRawString [0x3E] = ">" := rfl
                                          rw [hgtStr] at hlexG
                                          simpa only [List.cons_append, List.append_assoc] using
                                            hlexId _ (hlexDp _ (hlexG _ (hlex' toks ht)))
                                    | term | def_ =>
                                        obtain ⟨_, hrhyps', rs, rds, hretEq, aToks, aTree, arrow', extraBs', extraSigs', rsName,
                                          hder', hdec', helab', hextra', harLen', hsigLen', hrsLu', hsigRel', hlex'⟩ := hrest
                                        have harNe := elabTermArrow_nonempty helab'
                                        have helabFull : elabTermArrow senv.sortIdx depMap (.type sName depNames :: arrow') =
                                            some (.regular srt deps :: extraBs', (sName, false) :: extraSigs', rs, rsName, rds) := by
                                          cases arrow' with
                                          | nil => exact absurd rfl harNe
                                          | cons _ _ =>
                                              simp [elabTermArrow, hsSortIdx, hresD, helab']
                                        refine ⟨rfl, hrhyps', rs, rds, hretEq,
                                          (sName :: depNames) ++ ">" :: aToks,
                                          .node "arrow_more" [.node "typ_deps" [.leaf "id_tok" sName, depTree], aTree],
                                          .type sName depNames :: arrow',
                                          .regular srt deps :: extraBs', (sName, false) :: extraSigs', rsName,
                                          ?_, by simp [decodeArrow, htypDec, hdec'],
                                          helabFull, by rw [hdropStep, hextra'],
                                          by simp [harLen'], by simp [hsigLen'], hrsLu', ?_, ?_⟩
                                        · exact Derives.node ⟨"arrow_more", "arrow", [.nt "typ", .lit ">", .nt "arrow"]⟩
                                            (by rw [stage1_prod_eq]; rfl) ((sName :: depNames) ++ ">" :: aToks)
                                            [.node "typ_deps" [.leaf "id_tok" sName, depTree], aTree]
                                            (.nt "typ" htypDer (.lit ">" (di_nt_last hder')))
                                        · intro i hi
                                          cases i with
                                          | zero =>
                                              exact ⟨sName, srt, rfl, hsSortIdx, deps, rfl⟩
                                          | succ j =>
                                              exact hsigRel' j (by simp at hi; omega)
                                        · intro toks ht
                                          have hgtStr : bytesToRawString [0x3E] = ">" := rfl
                                          rw [hgtStr] at hlexG
                                          simpa only [List.cons_append, List.append_assoc] using
                                            hlexId _ (hlexDp _ (hlexG _ (hlex' toks ht)))
                                  · simp only [htm] at h; cases h
                            · simp only [hlt, ↓reduceIte] at h; cases h
                        · next hgt =>
                            cases bk with
                            | thm => simp at h
                            | term | def_ =>
                                cases hret : expectedRet with
                                | none => simp [hret] at h
                                | some rpr =>
                                    rcases rpr with ⟨rs, rds⟩
                                    simp only [hret] at h
                                    by_cases hcond : ((srt == rs) && decide (deps = rds) && (argIdx == expectedArgs.length)) = true
                                    · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
                                      subst out
                                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                                      rcases hcond with ⟨⟨rfl, rfl⟩, hidxEq⟩
                                      refine ⟨rfl, rfl, by dsimp only; omega, hbvDp (hbvId hbv),
                                        fun _ _ => rfl, fun _ _ _ => rfl,
                                        rfl, rfl, srt, deps, rfl,
                                        sName :: depNames,
                                        .node "arrow_last" [.node "typ_deps" [.leaf "id_tok" sName, depTree]],
                                        [.type sName depNames], [], [], sName,
                                        ?_, by simp [decodeArrow, htypDec],
                                        by simp [elabTermArrow, hsSortIdx, hresD],
                                        by simp [hidxEq], rfl, rfl, hsSortIdx,
                                        fun i hi => by simp at hi,
                                        fun toks ht => by
                                          simpa only [List.cons_append] using hlexId _ (hlexDp toks ht)⟩
                                      exact Derives.node ⟨"arrow_last", "arrow", [.nt "typ"]⟩
                                        (by rw [stage1_prod_eq]; rfl) (sName :: depNames)
                                        [.node "typ_deps" [.leaf "id_tok" sName, depTree]]
                                        (di_nt_last htypDer)
                                    · simp only [hcond] at h; cases h

/-- Exact transcription of `push.hyps-n` (`MM0Spec.module` lines 2253–2255). -/
def pushHypsN : Nat → SExpr → List SExpr → List SExpr
  | 0, _, acc => acc
  | n + 1, e, acc => pushHypsN n e (e :: acc)

private theorem pushHypsN_eq (n : Nat) (e : SExpr) (acc : List SExpr) :
    pushHypsN n e acc = List.replicate n e ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
      simp only [pushHypsN, ih, List.replicate_succ', List.append_assoc, List.singleton_append]

/-- Exact transcription of `parse.binders.hypcheck` (`MM0Spec.module` lines 2273–2277). -/
def hypCheckBNames (bk : BKind) (bns : List ParsedBName) : Bool :=
  match bk with
  | .def_ => true
  | .term | .thm => bns.all fun bn => !bn.dummy

/-- Exact transcription of `parse.binders.addvars` (`MM0Spec.module` lines 2299–2320,
including D.3a `{_: s}` refusal outside `def`). -/
def addGroupVars (bk : BKind) (curly : Bool) (nargs : Nat) :
    List ParsedBName → Nat → Nat → List (String × Nat) →
    Option (Nat × Nat × List (String × Nat))
  | [], argIdx, nvars, vars => some (argIdx, nvars, vars)
  | bn :: tail, argIdx, nvars, vars =>
      if bn.dummy then
        match bk with
        | .def_ =>
            match bn.name with
            | none => none
            | some sym =>
                match vars.lookup sym with
                | some _ => none
                | none => addGroupVars bk curly nargs tail argIdx (nvars + 1) ((sym, nvars) :: vars)
        | .term | .thm => none
      else
        if argIdx < nargs then
          match bn.name with
          | none =>
              if curly then
                match bk with
                | .def_ => addGroupVars bk curly nargs tail (argIdx + 1) nvars vars
                | .term | .thm => none
              else
                addGroupVars bk curly nargs tail (argIdx + 1) nvars vars
          | some sym =>
              match vars.lookup sym with
              | some _ => none
              | none => addGroupVars bk curly nargs tail (argIdx + 1) nvars ((sym, argIdx) :: vars)
        else none

/-- Exact transcription of `parse.binders.check-args` (`MM0Spec.module` lines 2346–2350). -/
def checkGroupArgs (i endI : Nat) (curly : Bool) (srt : Nat) (deps : Finset Nat)
    (expectedArgs : List Binder) (varInfo : Nat → Option (Nat × Bool)) :
    Option (Nat → Option (Nat × Bool)) :=
  if i < endI then
    match expectedArgs[i]? with
    | some eb =>
        if tyMatchBinder curly srt deps eb then
          let varInfo' := fun k => if k == i then some (srt, curly) else varInfo k
          checkGroupArgs (i + 1) endI curly srt deps expectedArgs varInfo'
        else none
    | none => none
  else if i == endI then some varInfo
  else none
termination_by endI - i

/-- Exact transcription of `parse.binders.set-dummies` (`MM0Spec.module` lines 2352–2354). -/
def setDummyInfo (ds nvars srt : Nat) (varInfo : Nat → Option (Nat × Bool)) :
    Nat → Option (Nat × Bool) :=
  fun k => if ds ≤ k && k < nvars then some (srt, true) else varInfo k

set_option linter.unusedVariables false in
/-- Exact transcription of `parse.binders.loop` (`MM0Spec.module` lines 2258–2360,
including all three D.3a binder tightenings). -/
def parseBindersLoop (st : SpecByteState) (bk : BKind)
    (expectedArgs : List Binder) (expectedRet : Option (Nat × Finset Nat))
    (argIdx nvars : Nat) (hadHyp : Bool)
    (vars : List (String × Nat)) (varInfo : Nat → Option (Nat × Bool))
    (rhyps : List SExpr) (bs : List UInt8) : Option BinderOut :=
  match chOuter 0x3A bs with
  | some afterCol =>
      parseArrowLoop st bk expectedArgs expectedRet argIdx nvars hadHyp vars varInfo rhyps afterCol
  | none =>
      let openRes : Option (Bool × List UInt8) :=
        match chOuter 0x28 bs with
        | some r => some (false, r)
        | none =>
            match chOuter 0x7B bs with
            | some r => some (true, r)
            | none => none
      match hopenRes : openRes with
      | none => none
      | some (curly, afterOpen) =>
          match hbn : parseBNames afterOpen with
          | none => none
          | some (bns, isDol, afterCol) =>
              if isDol then
                if hypCheckBNames bk bns then
                  match bk with
                  | .thm =>
                      if curly then none
                      else
                        match hpf : parseFormula (st.toParseCtx vars varInfo) (formulaFuel afterCol) afterCol none with
                        | none => none
                        | some (e, afterDol) =>
                            match hcl : chOuter 0x29 (wsOuter afterDol) with
                            | none => none
                            | some afterClose =>
                                parseBindersLoop st bk expectedArgs expectedRet argIdx nvars true
                                  vars varInfo (pushHypsN bns.length e rhyps) afterClose
                  | .term | .def_ => none
                else none
              else
                if hadHyp then none
                else
                  let gs := argIdx
                  let ds := nvars
                  match addGroupVars bk curly expectedArgs.length bns argIdx nvars vars with
                  | none => none
                  | some (argIdx', nvars', vars') =>
                      match hid : lexNamedIdent afterCol with
                      | none => none
                      | some (sName, afterSort) =>
                          match st.sortMap.lookup sName with
                          | none => none
                          | some srt =>
                              let closeByte : UInt8 := if curly then 0x7D else 0x29
                              let allowDeps : Bool := !curly && (ds == nvars')
                              match hdp : parseGrpDeps closeByte allowDeps gs expectedArgs vars' afterSort ∅ with
                              | none => none
                              | some (deps, afterClose) =>
                                  match checkGroupArgs gs argIdx' curly srt deps expectedArgs varInfo with
                                  | none => none
                                  | some varInfo1 =>
                                      let varInfo2 := setDummyInfo ds nvars' srt varInfo1
                                      parseBindersLoop st bk expectedArgs expectedRet argIdx' nvars' hadHyp
                                        vars' varInfo2 rhyps afterClose
termination_by bs.length
decreasing_by
  · have hopen : afterOpen.length < bs.length := by
      dsimp only [openRes] at hopenRes
      cases h1 : chOuter 0x28 bs with
      | some r =>
          rw [h1] at hopenRes
          cases Option.some.inj hopenRes
          exact (chOuter_spec (by decide : isSingleDelimByte 0x28 = true) h1).1
      | none =>
          rw [h1] at hopenRes
          cases h2 : chOuter 0x7B bs with
          | none => rw [h2] at hopenRes; cases hopenRes
          | some r2 =>
              rw [h2] at hopenRes
              cases Option.some.inj hopenRes
              exact (chOuter_spec (by decide : isSingleDelimByte 0x7B = true) h2).1
    have h1 := (parseBNames_spec afterOpen afterCol bns isDol hbn).1
    have h2 := parseFormula_provable_bytes_lt hpf
    have hws := (wsOuter_spec afterDol).1
    have h3 := (chOuter_spec (by decide : isSingleDelimByte 0x29 = true) hcl).1
    omega
  · have hopen : afterOpen.length < bs.length := by
      dsimp only [openRes] at hopenRes
      cases h1 : chOuter 0x28 bs with
      | some r =>
          rw [h1] at hopenRes
          cases Option.some.inj hopenRes
          exact (chOuter_spec (by decide : isSingleDelimByte 0x28 = true) h1).1
      | none =>
          rw [h1] at hopenRes
          cases h2 : chOuter 0x7B bs with
          | none => rw [h2] at hopenRes; cases hopenRes
          | some r2 =>
              rw [h2] at hopenRes
              cases Option.some.inj hopenRes
              exact (chOuter_spec (by decide : isSingleDelimByte 0x7B = true) h2).1
    have h1 := (parseBNames_spec afterOpen afterCol bns isDol hbn).1
    have h2 := (lexNamedIdent_spec hid).1
    have hcb : isSingleDelimByte closeByte = true := by
      dsimp [closeByte]; cases curly <;> decide
    have h3 := (parseGrpDeps_spec closeByte hcb allowDeps gs expectedArgs vars'
      (vars'.map fun (d, v) => (d, v, true))
      (fun d v hlu _ _ => by
        clear hdp
        induction vars' with
        | nil => simp at hlu
        | cons p tl ih =>
            rcases p with ⟨k, w⟩
            simp only [List.map_cons, List.lookup_cons] at hlu ⊢
            cases hdk : (d == k) with
            | true => simp only [hdk, Option.some.injEq] at hlu ⊢; subst hlu; rfl
            | false => simp only [hdk] at hlu ⊢; exact ih hlu)
      afterSort afterClose ∅ deps hdp).1
    omega

/-- Exact transcription of `parse.binders` (`MM0Spec.module` line 2257). -/
def parseBinders (st : SpecByteState) (bk : BKind)
    (expectedArgs : List Binder) (expectedRet : Option (Nat × Finset Nat))
    (bs : List UInt8) : Option BinderOut :=
  parseBindersLoop st bk expectedArgs expectedRet 0 expectedArgs.length false [] (fun _ => none) [] bs

private theorem checkGroupArgs_spec (curly : Bool) (srt : Nat) (deps : Finset Nat)
    (expectedArgs : List Binder) :
    ∀ (i endI : Nat) (varInfo varInfo1 : Nat → Option (Nat × Bool)),
      checkGroupArgs i endI curly srt deps expectedArgs varInfo = some varInfo1 →
      i ≤ endI ∧
      (∀ k, i ≤ k → k < endI →
        expectedArgs[k]? = some (if curly then .bound srt else .regular srt deps)) ∧
      (∀ k, varInfo1 k = if i ≤ k && k < endI then some (srt, curly) else varInfo k) := by
  suffices key : ∀ d (i endI : Nat) (varInfo varInfo1 : Nat → Option (Nat × Bool)),
      endI - i ≤ d →
      checkGroupArgs i endI curly srt deps expectedArgs varInfo = some varInfo1 →
      i ≤ endI ∧
      (∀ k, i ≤ k → k < endI →
        expectedArgs[k]? = some (if curly then .bound srt else .regular srt deps)) ∧
      (∀ k, varInfo1 k = if i ≤ k && k < endI then some (srt, curly) else varInfo k) from
    fun i endI vi vi1 h => key (endI - i) i endI vi vi1 (Nat.le_refl _) h
  intro d
  induction d with
  | zero =>
      intro i endI varInfo varInfo1 hle h
      rw [checkGroupArgs.eq_def] at h
      have hnlt : ¬ (i < endI) := by omega
      simp only [hnlt, ↓reduceIte] at h
      by_cases heq : (i == endI) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h
        subst varInfo1
        have hie : i = endI := eq_of_beq heq
        subst endI
        refine ⟨Nat.le_refl _, fun k h1 h2 => by omega, fun k => ?_⟩
        have hf : (i ≤ k && k < i) = false := by
          cases h1 : decide (i ≤ k) <;> cases h2 : decide (k < i) <;> simp_all
          omega
        simp [hf]
      · simp only [heq] at h; cases h
  | succ d ih =>
      intro i endI varInfo varInfo1 hle h
      rw [checkGroupArgs.eq_def] at h
      by_cases hlt : i < endI
      · simp only [hlt, ↓reduceIte] at h
        cases hget : expectedArgs[i]? with
        | none => simp [hget] at h
        | some eb =>
            simp only [hget] at h
            by_cases htm : tyMatchBinder curly srt deps eb = true
            · simp only [htm, ↓reduceIte] at h
              have hebEq : eb = if curly then .bound srt else .regular srt deps := by
                rcases (tyMatchBinder_true_iff curly srt deps eb).mp htm with ⟨hc, hb⟩ | ⟨hc, hr⟩
                · subst hc; exact hb
                · subst hc; exact hr
              subst eb
              obtain ⟨h1, hmatch, hvi⟩ :=
                ih (i + 1) endI (fun k => if k == i then some (srt, curly) else varInfo k) varInfo1
                  (by omega) h
              refine ⟨by omega, fun k hk1 hk2 => ?_, fun k => ?_⟩
              · by_cases hki : k = i
                · subst k; exact hget
                · exact hmatch k (by omega) hk2
              · rw [hvi k]
                by_cases hki : k = i
                · subst k
                  simp [hlt]
                · have heqCond : (i + 1 ≤ k && k < endI) = (i ≤ k && k < endI) := by
                    apply Bool.eq_iff_iff.mpr; simp; omega
                  rw [heqCond]
                  cases hcond : (i ≤ k && k < endI) <;> simp [beq_false_of_ne hki]
            · simp only [htm] at h; cases h
      · simp only [hlt, ↓reduceIte] at h
        by_cases heq : (i == endI) = true
        · simp only [heq, ↓reduceIte, Option.some.injEq] at h
          subst varInfo1
          have hie : i = endI := eq_of_beq heq
          subst endI
          refine ⟨Nat.le_refl _, fun k h1 h2 => by omega, fun k => ?_⟩
          have hf : (i ≤ k && k < i) = false := by
            cases h1 : decide (i ≤ k) <;> cases h2 : decide (k < i) <;> simp_all
            omega
          simp [hf]
        · simp only [heq] at h; cases h

private theorem addGroupVars_basic (bk : BKind) (curly : Bool) (nargs : Nat) :
    ∀ (bns : List ParsedBName) (argIdx nvars argIdx' nvars' : Nat) (vars vars' : List (String × Nat)),
      argIdx ≤ nargs → nargs ≤ nvars →
      addGroupVars bk curly nargs bns argIdx nvars vars = some (argIdx', nvars', vars') →
      argIdx ≤ argIdx' ∧ argIdx' ≤ nargs ∧ nvars ≤ nvars' ∧
      (∀ x v, vars.lookup x = some v → vars'.lookup x = some v) ∧
      (∀ x v, vars'.lookup x = some v → v < argIdx → vars.lookup x = some v) ∧
      (bk ≠ .def_ → nvars' = nvars ∧ ∀ bn ∈ bns, bn.dummy = false ∧
        (curly = true → ∃ s, bn.name = some s)) := by
  intro bns
  induction bns with
  | nil =>
      intro argIdx nvars argIdx' nvars' vars vars' hale hnge h
      simp only [addGroupVars, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨Nat.le_refl _, hale, Nat.le_refl _, fun _ _ h => h, fun _ _ h _ => h, fun _ => ⟨rfl, by simp⟩⟩
  | cons bn tl ih =>
      intro argIdx nvars argIdx' nvars' vars vars' hale hnge h
      unfold addGroupVars at h
      cases hdm : bn.dummy with
      | true =>
          simp only [hdm, ↓reduceIte] at h
          cases bk with
          | term => simp at h
          | thm => simp at h
          | def_ =>
              simp only at h
              cases hnm : bn.name with
              | none => simp [hnm] at h
              | some sym =>
                  simp only [hnm] at h
                  cases hlu : vars.lookup sym with
                  | some _ => simp [hlu] at h
                  | none =>
                      simp only [hlu] at h
                      obtain ⟨ha1, ha2, hn1, hmono, hlt, _⟩ :=
                        ih argIdx (nvars + 1) argIdx' nvars' ((sym, nvars) :: vars) vars'
                          hale (by omega) h
                      refine ⟨ha1, ha2, by omega, ?_, ?_, fun hne => absurd rfl hne⟩
                      · intro x v hv
                        have hne : x ≠ sym := fun heq => by subst heq; rw [hlu] at hv; cases hv
                        exact hmono x v (by simp [List.lookup_cons, beq_false_of_ne hne, hv])
                      · intro x v hv hvlt
                        have hstep := hlt x v hv hvlt
                        by_cases hxs : x = sym
                        · subst x; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hstep
                          omega
                        · simp only [List.lookup_cons, beq_false_of_ne hxs] at hstep; exact hstep
      | false =>
          simp only [hdm, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hltN : argIdx < nargs
          · simp only [hltN, ↓reduceIte] at h
            cases hnm : bn.name with
            | none =>
                simp only [hnm] at h
                cases curly with
                | true =>
                    simp only [↓reduceIte] at h
                    cases bk with
                    | term => simp at h
                    | thm => simp at h
                    | def_ =>
                        simp only at h
                        obtain ⟨ha1, ha2, hn1, hmono, hlt, _⟩ :=
                          ih (argIdx + 1) nvars argIdx' nvars' vars vars' (by omega) hnge h
                        exact ⟨by omega, ha2, hn1, hmono, fun x v hv hvlt => hlt x v hv (by omega),
                          fun hne => absurd rfl hne⟩
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨ha1, ha2, hn1, hmono, hlt, hnd⟩ :=
                      ih (argIdx + 1) nvars argIdx' nvars' vars vars' (by omega) hnge h
                    refine ⟨by omega, ha2, hn1, hmono, fun x v hv hvlt => hlt x v hv (by omega), fun hne => ?_⟩
                    obtain ⟨hnEq, hall⟩ := hnd hne
                    refine ⟨hnEq, fun b hb => ?_⟩
                    rcases List.mem_cons.mp hb with rfl | htl
                    · exact ⟨hdm, fun hf => Bool.noConfusion hf⟩
                    · exact hall b htl
            | some sym =>
                simp only [hnm] at h
                cases hlu : vars.lookup sym with
                | some _ => simp [hlu] at h
                | none =>
                    simp only [hlu] at h
                    obtain ⟨ha1, ha2, hn1, hmono, hlt, hnd⟩ :=
                      ih (argIdx + 1) nvars argIdx' nvars' ((sym, argIdx) :: vars) vars'
                        (by omega) hnge h
                    refine ⟨by omega, ha2, hn1, ?_, ?_, fun hne => ?_⟩
                    · intro x v hv
                      have hne : x ≠ sym := fun heq => by subst heq; rw [hlu] at hv; cases hv
                      exact hmono x v (by simp [List.lookup_cons, beq_false_of_ne hne, hv])
                    · intro x v hv hvlt
                      have hstep := hlt x v hv (by omega)
                      by_cases hxs : x = sym
                      · subst x; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hstep
                        omega
                      · simp only [List.lookup_cons, beq_false_of_ne hxs] at hstep; exact hstep
                    · obtain ⟨hnEq, hall⟩ := hnd hne
                      refine ⟨hnEq, fun b hb => ?_⟩
                      rcases List.mem_cons.mp hb with rfl | htl
                      · exact ⟨hdm, fun _ => ⟨sym, hnm⟩⟩
                      · exact hall b htl
          · simp only [hltN, ↓reduceIte] at h; cases h

theorem elabFormulas_append {env : Env} {scope : List Var}
    {termIdx varIdx : String → Option Nat} {ms1 ms2 : List String} {p1 p2 : List Preterm}
    (h1 : ElabFormulas env scope termIdx varIdx ms1 p1)
    (h2 : ElabFormulas env scope termIdx varIdx ms2 p2) :
    ElabFormulas env scope termIdx varIdx (ms1 ++ ms2) (p1 ++ p2) := by
  induction h1 with
  | nil => exact h2
  | cons hf hse _ ih => exact .cons hf hse ih

private theorem elabFormulas_replicate {env : Env} {scope : List Var}
    {termIdx varIdx : String → Option Nat} {m : String} {e : EExpr} {se : SExpr}
    (hf : ElabFormula env scope m e) (hse : eexprToSExpr termIdx varIdx e = some se) :
    ∀ n, ElabFormulas env scope termIdx varIdx (List.replicate n m) ((List.replicate n se).map SExpr.toPreterm)
  | 0 => .nil
  | n + 1 => .cons hf hse (elabFormulas_replicate hf hse n)

/-- Loop invariant connecting `parseBindersLoop`'s byte-level accumulator to `elabVarBinders.go`'s
Stage 2 accumulator. -/
private structure BindersInv (senv : SpecDeclEnv) (bk : BKind) (expectedArgs : List Binder)
    (argIdx nvars : Nat) (hadHyp : Bool)
    (vars : List (String × Nat)) (varInfo : Nat → Option (Nat × Bool)) (rhyps : List SExpr)
    (formalCtx : List Binder) (argSigs : List (String × Bool))
    (formalMap : List (String × Nat × Bool))
    (dummyVars : List (Option String × String)) (hyps : List (Nat × String)) : Prop where
  argLe : argIdx ≤ expectedArgs.length
  nvarsEq : nvars = expectedArgs.length + dummyVars.length
  noDum : bk ≠ .def_ → dummyVars = []
  formalCtxEq : formalCtx = expectedArgs.take argIdx
  argSigsLen : argSigs.length = argIdx
  argSigsRel : ∀ (i : Nat) (sn : String) (bnd : Bool),
    argSigs[i]? = some (sn, bnd) →
    ∃ sid, senv.sortIdx.lookup sn = some sid ∧
      varInfo i = some (sid, bnd) ∧
      ((bnd = true ∧ expectedArgs[i]? = some (.bound sid)) ∨
       (bnd = false ∧ ∃ ds, expectedArgs[i]? = some (.regular sid ds)))
  formalMapDom : ∀ x v bnd, formalMap.lookup x = some (v, bnd) →
    v < argIdx ∧ vars.lookup x = some v ∧ (argSigs[v]?.map Prod.snd) = some bnd
  formalMapCov : ∀ x v, vars.lookup x = some v → v < argIdx →
    ∃ bnd, formalMap.lookup x = some (v, bnd)
  formalMapMem : ∀ x v bnd, (x, v, bnd) ∈ formalMap → formalMap.lookup x = some (v, bnd)
  dummiesDom : ∀ (j : Nat) (onm : Option String) (sn : String),
    dummyVars[j]? = some (onm, sn) →
    ∃ sid, senv.sortIdx.lookup sn = some sid ∧
      varInfo (expectedArgs.length + j) = some (sid, true) ∧
      (∀ nm, onm = some nm → vars.lookup nm = some (expectedArgs.length + j))
  dummiesCov : ∀ x v, vars.lookup x = some v → expectedArgs.length ≤ v →
    ∃ j sn, v = expectedArgs.length + j ∧ dummyVars[j]? = some (some x, sn)
  varsRange : ∀ x v, vars.lookup x = some v → v < argIdx ∨ (expectedArgs.length ≤ v ∧ v < nvars)
  varsInj : ∀ x1 x2 v, vars.lookup x1 = some v → vars.lookup x2 = some v → x1 = x2
  hadHypEq : hadHyp = !hyps.isEmpty
  noHyp : bk ≠ .thm → hyps = [] ∧ rhyps = []
  noHypFalse : hadHyp = false → hyps = [] ∧ rhyps = []
  hypsRel :
    let initScope := formalMap.filterMap fun (nm, idx, bnd) =>
      (argSigs[idx]?).map fun (sn, _) => (⟨nm, sn, bnd⟩ : Var)
    ∃ hypSes : List SExpr, rhyps = hypSes.reverse ∧
      ElabFormulas senv.mathEnv initScope (fun k => senv.termIdx.lookup k) (fun k => vars.lookup k)
        (expandHypGroups hyps) (hypSes.map SExpr.toPreterm)

private theorem initVmap_lookup (fMap : List (String × Nat × Bool)) (x : String) :
    (fMap.map fun (nm, idx, _) => (nm, idx)).lookup x = (fMap.lookup x).map Prod.fst := by
  induction fMap with
  | nil => rfl
  | cons p tl ih =>
      rcases p with ⟨nm, idx, bnd⟩
      simp only [List.map_cons, List.lookup_cons]
      cases (x == nm) <;> simp [ih]

private theorem initScope_props (fMap : List (String × Nat × Bool)) (argSigs : List (String × Bool))
    (hmem : ∀ x v bnd, (x, v, bnd) ∈ fMap → ∃ sn, argSigs[v]? = some (sn, bnd)) :
    let initScope := fMap.filterMap fun (nm, idx, bnd) =>
      (argSigs[idx]?).map fun (sn, _) => (⟨nm, sn, bnd⟩ : Var)
    let initVmap := fMap.map fun (nm, idx, _) => (nm, idx)
    (∀ x, initScope.find? (·.name == x) =
      match fMap.lookup x with
      | none => none
      | some (idx, bnd) => (argSigs[idx]?).map fun (sn, _) => (⟨x, sn, bnd⟩ : Var)) ∧
    (∀ vr, vr ∈ initScope → (initVmap.lookup vr.name).isSome = true) := by
  induction fMap with
  | nil => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  | cons p tl ih =>
      rcases p with ⟨nm, idx, bnd⟩
      obtain ⟨sn, hsn⟩ := hmem nm idx bnd List.mem_cons_self
      obtain ⟨hfind, hsub⟩ := ih (fun x v b hm => hmem x v b (List.mem_cons_of_mem _ hm))
      constructor
      · intro x
        simp only [List.filterMap_cons, hsn, Option.map_some, List.find?_cons, List.lookup_cons]
        by_cases hxn : x = nm
        · subst x; simp [hsn]
        · have h1 : (nm == x) = false := beq_false_of_ne (Ne.symm hxn)
          have h2 : (x == nm) = false := beq_false_of_ne hxn
          simpa only [h1, h2] using hfind x
      · intro vr hvr
        simp only [List.filterMap_cons, hsn, Option.map_some, List.mem_cons] at hvr
        rcases hvr with rfl | htl
        · simp
        · have hrec := hsub vr htl
          simp only [List.map_cons, List.lookup_cons]
          cases (vr.name == nm) <;> simp [hrec]

private theorem buildDummies_step (sortIdx : List (String × Nat))
    (vars : List (String × Nat)) (varInfo : Nat → Option (Nat × Bool))
    (base : Nat) :
    ∀ (ds : List (Option String × String)) (idx : Nat)
      (sc : List Var) (vmap : List (String × Nat)) (dsorts : List (Nat × Nat)),
      base ≤ idx →
      (∀ (j : Nat) onm sn, ds[j]? = some (onm, sn) →
        ∃ sid, sortIdx.lookup sn = some sid ∧
          varInfo (idx + j) = some (sid, true) ∧
          (∀ nm, onm = some nm → vars.lookup nm = some (idx + j))) →
      (∀ nm v, vmap.lookup nm = some v → v < idx ∧ vars.lookup nm = some v) →
      (∀ nm v, vmap.lookup nm = some v →
        ∃ vr s, sc.find? (·.name == nm) = some vr ∧
          sortIdx.lookup vr.sort = some s ∧ varInfo v = some (s, vr.bound)) →
      (∀ vr ∈ sc, (vmap.lookup vr.name).isSome = true) →
      (∀ k sid, dsorts.lookup k = some sid → k < idx ∧ varInfo k = some (sid, true)) →
      (∀ k, base ≤ k → k < idx → ∃ sid, dsorts.lookup k = some sid ∧ varInfo k = some (sid, true)) →
      ∃ sc' vmap' dsorts',
        elabVarBinders.go.buildDummies sortIdx idx ds sc vmap dsorts = some (sc', vmap', dsorts') ∧
        (∀ nm v, vmap'.lookup nm = some v → vars.lookup nm = some v) ∧
        (∀ nm v, vmap.lookup nm = some v → vmap'.lookup nm = some v) ∧
        (∀ (j : Nat) nm sn, ds[j]? = some (some nm, sn) → vmap'.lookup nm = some (idx + j)) ∧
        (∀ nm v, vmap'.lookup nm = some v →
          ∃ vr s, sc'.find? (·.name == nm) = some vr ∧
            sortIdx.lookup vr.sort = some s ∧ varInfo v = some (s, vr.bound)) ∧
        (∀ vr ∈ sc', (vmap'.lookup vr.name).isSome = true) ∧
        (∀ k, base ≤ k → k < idx + ds.length →
          ∃ sid, dsorts'.lookup k = some sid ∧ varInfo k = some (sid, true)) := by
  intro ds
  induction ds with
  | nil =>
      intro idx sc vmap dsorts _ _ hvmap hscRel hscSub _ hdsCov
      exact ⟨sc, vmap, dsorts, rfl, fun nm v h => (hvmap nm v h).2, fun _ _ h => h,
        (fun _ _ _ h => by cases h), hscRel, hscSub, fun k h1 h2 => hdsCov k h1 (by simpa using h2)⟩
  | cons d rest ih =>
      intro idx sc vmap dsorts hbase hdsInfo hvmap hscRel hscSub hdsDom hdsCov
      rcases d with ⟨onm, sname⟩
      obtain ⟨sid, hsid, hviIdx, hnmVar⟩ := hdsInfo 0 onm sname rfl
      have hdsortsNone : dsorts.lookup idx = none := by
        cases h : dsorts.lookup idx with
        | none => rfl
        | some s => have := (hdsDom idx s h).1; omega
      have hdsDom' : ∀ k s, (dsorts ++ [(idx, sid)]).lookup k = some s →
          k < idx + 1 ∧ varInfo k = some (s, true) := by
        intro k s hk
        by_cases hki : k = idx
        · subst k
          rw [List.lookup_append, hdsortsNone, Option.none_or] at hk
          simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hk
          subst s; exact ⟨by omega, hviIdx⟩
        · cases hl : dsorts.lookup k with
          | some s0 =>
              rw [List.lookup_append, hl, Option.some_or, Option.some.injEq] at hk
              subst s0
              have ⟨h1, h2⟩ := hdsDom k s hl
              exact ⟨by omega, h2⟩
          | none =>
              rw [List.lookup_append, hl, Option.none_or] at hk
              simp [List.lookup_cons, beq_false_of_ne hki] at hk
      have hdsCov' : ∀ k, base ≤ k → k < idx + 1 →
          ∃ s, (dsorts ++ [(idx, sid)]).lookup k = some s ∧ varInfo k = some (s, true) := by
        intro k hk1 hk2
        by_cases hki : k = idx
        · subst k
          exact ⟨sid, by rw [List.lookup_append, hdsortsNone, Option.none_or]; simp, hviIdx⟩
        · obtain ⟨s, hs, hvi⟩ := hdsCov k hk1 (by omega)
          exact ⟨s, (by rw [List.lookup_append, hs]; rfl), hvi⟩
      have hrestInfo : ∀ (j : Nat) onm' sn', rest[j]? = some (onm', sn') →
          ∃ sid', sortIdx.lookup sn' = some sid' ∧
            varInfo ((idx + 1) + j) = some (sid', true) ∧
            (∀ nm, onm' = some nm → vars.lookup nm = some ((idx + 1) + j)) := by
        intro j onm' sn' hj
        have h' := hdsInfo (j + 1) onm' sn' (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h'
      cases onm with
      | none =>
          obtain ⟨sc', vmap', dsorts', hbd, hvSub, hvMono, hvRest, hscRel', hscSub', hdsCov''⟩ :=
            ih (idx + 1) sc vmap (dsorts ++ [(idx, sid)]) (by omega) hrestInfo
              (fun nm v h => let ⟨h1, h2⟩ := hvmap nm v h; ⟨by omega, h2⟩)
              hscRel hscSub hdsDom' hdsCov'
          refine ⟨sc', vmap', dsorts', ?_, hvSub, hvMono, ?_, hscRel', hscSub', ?_⟩
          · simp [elabVarBinders.go.buildDummies, hsid, hbd]
          · intro j nm sn hj
            cases j with
            | zero => simp at hj
            | succ j' =>
                simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hvRest j' nm sn (by simpa using hj)
          · intro k hk1 hk2
            exact hdsCov'' k hk1 (by simp at hk2; omega)
      | some nm =>
          have hnmV : vars.lookup nm = some idx := hnmVar nm rfl
          have hvmapNone : vmap.lookup nm = none := by
            cases h : vmap.lookup nm with
            | none => rfl
            | some v =>
                have ⟨hlt, hv⟩ := hvmap nm v h
                rw [hnmV] at hv; cases Option.some.inj hv; omega
          have hanyFalse : vmap.any (·.1 == nm) = false := by
            rw [← lookup_isSome_iff_any, hvmapNone]; rfl
          have hscNone : sc.find? (·.name == nm) = none := by
            cases h : sc.find? (·.name == nm) with
            | none => rfl
            | some vr =>
                have hmem := List.mem_of_find?_eq_some h
                have hnmEq : vr.name = nm := eq_of_beq (List.find?_some (p := fun v : Var => v.name == nm) h)
                have hsome := hscSub vr hmem
                rw [hnmEq, hvmapNone] at hsome; cases hsome
          have hvmap' : ∀ x v, (vmap ++ [(nm, idx)]).lookup x = some v → v < idx + 1 ∧ vars.lookup x = some v := by
            intro x v hx
            by_cases hxn : x = nm
            · subst x
              rw [List.lookup_append, hvmapNone, Option.none_or] at hx
              simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hx
              subst v; exact ⟨by omega, hnmV⟩
            · cases hl : vmap.lookup x with
              | some v0 =>
                  rw [List.lookup_append, hl, Option.some_or, Option.some.injEq] at hx
                  subst v0
                  have ⟨h1, h2⟩ := hvmap x v hl
                  exact ⟨by omega, h2⟩
              | none =>
                  rw [List.lookup_append, hl, Option.none_or] at hx
                  simp [List.lookup_cons, beq_false_of_ne hxn] at hx
          have hscRel1 : ∀ x v, (vmap ++ [(nm, idx)]).lookup x = some v →
              ∃ vr s, (sc ++ [(⟨nm, sname, true⟩ : Var)]).find? (·.name == x) = some vr ∧
                sortIdx.lookup vr.sort = some s ∧ varInfo v = some (s, vr.bound) := by
            intro x v hx
            by_cases hxn : x = nm
            · subst x
              rw [List.lookup_append, hvmapNone, Option.none_or] at hx
              simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hx
              subst v
              refine ⟨(⟨nm, sname, true⟩ : Var), sid, ?_, hsid, hviIdx⟩
              rw [List.find?_append, hscNone]; simp
            · cases hl : vmap.lookup x with
              | some v0 =>
                  rw [List.lookup_append, hl, Option.some_or, Option.some.injEq] at hx
                  subst v0
                  obtain ⟨vr, s, hf, hs, hvi⟩ := hscRel x v hl
                  exact ⟨vr, s, (by rw [List.find?_append, hf]; rfl), hs, hvi⟩
              | none =>
                  rw [List.lookup_append, hl, Option.none_or] at hx
                  simp [List.lookup_cons, beq_false_of_ne hxn] at hx
          have hscSub1 : ∀ vr ∈ (sc ++ [(⟨nm, sname, true⟩ : Var)]),
              ((vmap ++ [(nm, idx)]).lookup vr.name).isSome = true := by
            intro vr hvr
            rcases List.mem_append.mp hvr with h1 | h2
            · have hsome := hscSub vr h1
              cases hl : vmap.lookup vr.name with
              | none => rw [hl] at hsome; cases hsome
              | some v => rw [List.lookup_append, hl]; rfl
            · rw [List.mem_singleton] at h2; subst vr
              rw [List.lookup_append, hvmapNone, Option.none_or]; simp
          obtain ⟨sc', vmap', dsorts', hbd, hvSub, hvMono, hvRest, hscRel', hscSub', hdsCov''⟩ :=
            ih (idx + 1) (sc ++ [(⟨nm, sname, true⟩ : Var)]) (vmap ++ [(nm, idx)]) (dsorts ++ [(idx, sid)])
              (by omega) hrestInfo hvmap' hscRel1 hscSub1 hdsDom' hdsCov'
          refine ⟨sc', vmap', dsorts', ?_, hvSub, ?_, ?_, hscRel', hscSub', ?_⟩
          · simp [elabVarBinders.go.buildDummies, hsid, hanyFalse, hbd]
          · intro x v hv; exact hvMono x v ((by rw [List.lookup_append, hv]; rfl))
          · intro j x sn hj
            cases j with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
                rcases hj with ⟨rfl, rfl⟩
                exact hvMono nm idx (by rw [List.lookup_append, hvmapNone, Option.none_or]; simp)
            | succ j' =>
                simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hvRest j' x sn (by simpa using hj)
          · intro k hk1 hk2
            exact hdsCov'' k hk1 (by simp at hk2; omega)

private theorem buildDummies_of_inv {senv : SpecDeclEnv} {bk : BKind} {expectedArgs : List Binder}
    {argIdx nvars : Nat} {hadHyp : Bool}
    {vars : List (String × Nat)} {varInfo : Nat → Option (Nat × Bool)} {rhyps : List SExpr}
    {formalCtx : List Binder} {argSigs : List (String × Bool)}
    {formalMap : List (String × Nat × Bool)}
    {dummyVars : List (Option String × String)} {hyps : List (Nat × String)}
    (hinv : BindersInv senv bk expectedArgs argIdx nvars hadHyp vars varInfo rhyps
      formalCtx argSigs formalMap dummyVars hyps)
    (extraCount : Nat)
    (hextra : bk = .def_ → argIdx + extraCount = expectedArgs.length) :
    ∃ bout : ElabBindersOut,
      elabVarBinders.go (bk == .def_) senv.sortIdx extraCount [] hadHyp
        formalCtx argSigs formalMap dummyVars hyps = some bout ∧
      bout.formalCtx = formalCtx ∧
      bout.argSigs = argSigs ∧
      bout.hypGroups = hyps ∧
      (∀ x, bout.varIdx.lookup x = vars.lookup x) ∧
      (∀ x vid, vars.lookup x = some vid →
        ∃ vr s, bout.mathScope.find? (·.name == x) = some vr ∧
          senv.sortIdx.lookup vr.sort = some s ∧ varInfo vid = some (s, vr.bound)) ∧
      (∀ vr ∈ bout.mathScope, (vars.lookup vr.name).isSome = true) ∧
      (bk = .def_ → ∀ k, expectedArgs.length ≤ k → k < nvars →
        ∃ sid, bout.dummySorts.lookup k = some sid ∧ varInfo k = some (sid, true)) ∧
      (bk = .thm → bout.mathScope = formalMap.filterMap fun (nm, idx, bnd) =>
        (argSigs[idx]?).map fun (sn, _) => (⟨nm, sn, bnd⟩ : Var)) := by
  have hfcLen : formalCtx.length = argIdx := by
    rw [hinv.formalCtxEq, List.length_take]; exact Nat.min_eq_left hinv.argLe
  let initScope := formalMap.filterMap fun (nm, idx, bnd) =>
    (argSigs[idx]?).map fun (sn, _) => (⟨nm, sn, bnd⟩ : Var)
  let initVmap := formalMap.map fun (nm, idx, _) => (nm, idx)
  have hmemSigs : ∀ x v bnd, (x, v, bnd) ∈ formalMap → ∃ sn, argSigs[v]? = some (sn, bnd) := by
    intro x v bnd hm
    obtain ⟨hvlt, _, hsb⟩ := hinv.formalMapDom x v bnd (hinv.formalMapMem x v bnd hm)
    have hltS : v < argSigs.length := by rw [hinv.argSigsLen]; exact hvlt
    cases hget : argSigs[v]? with
    | none => rw [List.getElem?_eq_none_iff] at hget; omega
    | some pr =>
        rcases pr with ⟨sn, b'⟩
        simp only [hget, Option.map_some, Option.some.injEq] at hsb
        subst b'; exact ⟨sn, rfl⟩
  obtain ⟨hfindInit, hsubInit⟩ := initScope_props formalMap argSigs hmemSigs
  by_cases hdef : bk = .def_
  · have hbase : formalCtx.length + extraCount = expectedArgs.length := by
      rw [hfcLen]; exact hextra hdef
    have hvmapInit : ∀ nm v, initVmap.lookup nm = some v → v < expectedArgs.length ∧ vars.lookup nm = some v := by
      intro nm v h
      rw [initVmap_lookup, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨v', bnd⟩, hlu, rfl⟩
      obtain ⟨hlt, hvl, _⟩ := hinv.formalMapDom nm v' bnd hlu
      exact ⟨by omega, hvl⟩
    have hscRelInit : ∀ nm v, initVmap.lookup nm = some v →
        ∃ vr s, initScope.find? (·.name == nm) = some vr ∧
          senv.sortIdx.lookup vr.sort = some s ∧ varInfo v = some (s, vr.bound) := by
      intro nm v h
      rw [initVmap_lookup, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨v', bnd⟩, hlu, rfl⟩
      obtain ⟨hlt, _, hsb⟩ := hinv.formalMapDom nm v' bnd hlu
      have hltS : v' < argSigs.length := by rw [hinv.argSigsLen]; exact hlt
      cases hget : argSigs[v']? with
      | none => rw [List.getElem?_eq_none_iff] at hget; omega
      | some pr =>
          rcases pr with ⟨sn, b'⟩
          simp only [hget, Option.map_some, Option.some.injEq] at hsb
          subst b'
          obtain ⟨sid, hsid, hvi, _⟩ := hinv.argSigsRel v' sn bnd hget
          refine ⟨⟨nm, sn, bnd⟩, sid, ?_, hsid, hvi⟩
          rw [hfindInit nm, hlu]; dsimp only; rw [hget]; rfl
    obtain ⟨sc', vmap', dsorts', hbd, hvSub, hvMono, hvDum, hscRel', hscSub', hdsCov⟩ :=
      buildDummies_step senv.sortIdx vars varInfo expectedArgs.length
        dummyVars expectedArgs.length initScope initVmap [] (Nat.le_refl _)
        hinv.dummiesDom hvmapInit hscRelInit hsubInit
        (fun _ _ h => by cases h) (fun _ h1 h2 => by omega)
    have hvmapEq : ∀ x, vmap'.lookup x = vars.lookup x := by
      intro x
      cases h : vars.lookup x with
      | none =>
          cases h2 : vmap'.lookup x with
          | none => rfl
          | some v => have := hvSub x v h2; rw [h] at this; cases this
      | some v =>
          rcases hinv.varsRange x v h with hlt | ⟨hge, _⟩
          · obtain ⟨bnd, hlu⟩ := hinv.formalMapCov x v h hlt
            exact hvMono x v (by rw [initVmap_lookup, hlu]; rfl)
          · obtain ⟨j, sn, rfl, hj⟩ := hinv.dummiesCov x v h hge
            exact hvDum j x sn hj
    refine ⟨⟨formalCtx, sc', vmap', dsorts', hyps, argSigs⟩, ?_, rfl, rfl, rfl, hvmapEq, ?_, ?_, ?_, ?_⟩
    · unfold elabVarBinders.go; dsimp only
      rw [hbase]; dsimp only [initScope, initVmap] at hbd; rw [hbd]
    · intro x vid hlu
      exact hscRel' x vid (by rw [hvmapEq]; exact hlu)
    · intro vr hvr
      rw [← hvmapEq]; exact hscSub' vr hvr
    · intro _ k hk1 hk2
      exact hdsCov k hk1 (by rw [← hinv.nvarsEq]; exact hk2)
    · intro hthm; rw [hdef] at hthm; cases hthm
  · have hdumNil : dummyVars = [] := hinv.noDum hdef
    have hnvarsEq : nvars = expectedArgs.length := by rw [hinv.nvarsEq, hdumNil]; simp
    have hvmapEq : ∀ x, initVmap.lookup x = vars.lookup x := by
      intro x
      cases h : vars.lookup x with
      | none =>
          rw [initVmap_lookup]
          cases hlu : formalMap.lookup x with
          | none => rfl
          | some pr =>
              have := (hinv.formalMapDom x pr.1 pr.2 hlu).2.1
              rw [h] at this; cases this
      | some v =>
          rcases hinv.varsRange x v h with hlt | ⟨hge, hltN⟩
          · obtain ⟨bnd, hlu⟩ := hinv.formalMapCov x v h hlt
            rw [initVmap_lookup, hlu]; rfl
          · omega
    refine ⟨⟨formalCtx, initScope, initVmap, [], hyps, argSigs⟩, ?_, rfl, rfl, rfl, hvmapEq, ?_, ?_,
      fun h => absurd h hdef, fun _ => rfl⟩
    · unfold elabVarBinders.go; rw [hdumNil]; rfl
    · intro x vid hlu
      have hlu' : initVmap.lookup x = some vid := by rw [hvmapEq]; exact hlu
      rw [initVmap_lookup, Option.map_eq_some_iff] at hlu'
      rcases hlu' with ⟨⟨v', bnd⟩, hfm, rfl⟩
      obtain ⟨hlt, _, hsb⟩ := hinv.formalMapDom x v' bnd hfm
      have hltS : v' < argSigs.length := by rw [hinv.argSigsLen]; exact hlt
      cases hget : argSigs[v']? with
      | none => rw [List.getElem?_eq_none_iff] at hget; omega
      | some pr =>
          rcases pr with ⟨sn, b'⟩
          simp only [hget, Option.map_some, Option.some.injEq] at hsb
          subst b'
          obtain ⟨sid, hsid, hvi, _⟩ := hinv.argSigsRel v' sn bnd hget
          refine ⟨⟨x, sn, bnd⟩, sid, ?_, hsid, hvi⟩
          rw [hfindInit x, hfm]; dsimp only; rw [hget]; rfl
    · intro vr hvr
      rw [← hvmapEq]; exact hsubInit vr hvr

private theorem addGroupVars_refines_addBs {senv : SpecDeclEnv} (bk : BKind) (curly : Bool)
    (expectedArgs : List Binder) (sName : String) (srt : Nat) (depNames : List String)
    (deps : Finset Nat) (formalMap0 : List (String × Nat × Bool))
    (hsrt : senv.sortIdx.lookup sName = some srt)
    (hresDeps : curly = false → depNames ≠ [] → resolveDeps formalMap0 depNames = some deps)
    (hdepEmpty : depNames = [] → deps = ∅)
    (hcurlyNoDeps : curly = true → depNames = [])
    (varInfo2 : Nat → Option (Nat × Bool))
    (gs argIdxEnd ds nvarsEnd : Nat)
    (hchkArgs : ∀ k, gs ≤ k → k < argIdxEnd →
      expectedArgs[k]? = some (if curly then .bound srt else .regular srt deps) ∧
      varInfo2 k = some (srt, curly))
    (hdumInfo : ∀ k, ds ≤ k → k < nvarsEnd → varInfo2 k = some (srt, true)) :
    ∀ (bns : List ParsedBName) (argIdx nvars : Nat) (vars vars' : List (String × Nat))
      (formalCtx : List Binder) (argSigs : List (String × Bool))
      (formalMap : List (String × Nat × Bool)) (dummyVars : List (Option String × String)),
      gs ≤ argIdx → argIdx ≤ argIdxEnd → argIdxEnd ≤ expectedArgs.length →
      ds ≤ nvars → nvars ≤ nvarsEnd →
      (ds < nvarsEnd → depNames = []) →
      BindersInv senv bk expectedArgs argIdx nvars false vars varInfo2 []
        formalCtx argSigs formalMap dummyVars [] →
      addGroupVars bk curly expectedArgs.length bns argIdx nvars vars = some (argIdxEnd, nvarsEnd, vars') →
      ∃ fCtx' aSigs' fMap' dVars',
        elabVarBinders.go.addBs (bk == .def_) senv.sortIdx formalMap0
          (bns.map fun bn => ⟨bn.name, sName, curly, depNames, bn.dummy⟩)
          formalCtx argSigs formalMap dummyVars = some (fCtx', aSigs', fMap', dVars') ∧
        BindersInv senv bk expectedArgs argIdxEnd nvarsEnd false vars' varInfo2 []
          fCtx' aSigs' fMap' dVars' [] := by
  intro bns
  induction bns with
  | nil =>
      intro argIdx nvars vars vars' formalCtx argSigs formalMap dummyVars
        _ _ _ _ _ _ hinv h
      simp only [addGroupVars, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨formalCtx, argSigs, formalMap, dummyVars, rfl, hinv⟩
  | cons bn tl ih =>
      intro argIdx nvars vars vars' formalCtx argSigs formalMap dummyVars
        hgsLe hargLeEnd hendLe hdsLe hnvarsLeEnd hdumNoDep hinv h
      have hfcLen : formalCtx.length = argIdx := by
        rw [hinv.formalCtxEq, List.length_take]; exact Nat.min_eq_left hinv.argLe
      unfold addGroupVars at h
      cases hdm : bn.dummy with
      | true =>
          simp only [hdm, ↓reduceIte] at h
          cases bk with
          | term => simp at h
          | thm => simp at h
          | def_ =>
              simp only at h
              cases hnm : bn.name with
              | none => simp [hnm] at h
              | some sym =>
                  simp only [hnm] at h
                  cases hlu : vars.lookup sym with
                  | some _ => simp [hlu] at h
                  | none =>
                      simp only [hlu] at h
                      obtain ⟨ha1, _, hn1, _, _, _⟩ :=
                        addGroupVars_basic .def_ curly expectedArgs.length tl argIdx (nvars + 1)
                          argIdxEnd nvarsEnd ((sym, nvars) :: vars) vars' hinv.argLe (by rw [hinv.nvarsEq]; omega) h
                      have hdepNil : depNames = [] := hdumNoDep (by omega)
                      have hviCur : varInfo2 nvars = some (srt, true) := hdumInfo nvars hdsLe (by omega)
                      have hinvNext : BindersInv senv .def_ expectedArgs argIdx (nvars + 1) false
                          ((sym, nvars) :: vars) varInfo2 []
                          formalCtx argSigs formalMap (dummyVars ++ [(some sym, sName)]) [] :=
                        { argLe := hinv.argLe
                          nvarsEq := by simp [hinv.nvarsEq]; omega
                          noDum := fun hne => absurd rfl hne
                          formalCtxEq := hinv.formalCtxEq
                          argSigsLen := hinv.argSigsLen
                          argSigsRel := hinv.argSigsRel
                          formalMapDom := fun x v bnd hfm => by
                            obtain ⟨h1, h2, h3⟩ := hinv.formalMapDom x v bnd hfm
                            have hne : x ≠ sym := fun heq => by subst heq; rw [hlu] at h2; cases h2
                            exact ⟨h1, by simp [List.lookup_cons, beq_false_of_ne hne, h2], h3⟩
                          formalMapCov := fun x v hv hvlt => by
                            by_cases hxs : x = sym
                            · subst x; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hv
                              rw [hinv.nvarsEq] at hv; omega
                            · simp only [List.lookup_cons, beq_false_of_ne hxs] at hv
                              exact hinv.formalMapCov x v hv hvlt
                          formalMapMem := hinv.formalMapMem
                          dummiesDom := fun j onm sn hj => by
                            by_cases hjlt : j < dummyVars.length
                            · rw [List.getElem?_append_left hjlt] at hj
                              obtain ⟨sid, hsid, hvi, hnmV⟩ := hinv.dummiesDom j onm sn hj
                              refine ⟨sid, hsid, hvi, fun nm hnmEq => ?_⟩
                              have hold := hnmV nm hnmEq
                              have hne : nm ≠ sym := fun heq => by subst heq; rw [hlu] at hold; cases hold
                              simp [List.lookup_cons, beq_false_of_ne hne, hold]
                            · by_cases hjeq : j = dummyVars.length
                              · subst j
                                rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
                                simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
                                rcases hj with ⟨rfl, rfl⟩
                                refine ⟨srt, hsrt, by rw [← hinv.nvarsEq]; exact hviCur, fun nm hnmEq => ?_⟩
                                cases Option.some.inj hnmEq
                                simp [hinv.nvarsEq]
                              · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
                          dummiesCov := fun x v hv hvge => by
                            by_cases hxs : x = sym
                            · subst x
                              simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hv
                              subst v
                              exact ⟨dummyVars.length, sName, hinv.nvarsEq,
                                by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl⟩
                            · simp only [List.lookup_cons, beq_false_of_ne hxs] at hv
                              obtain ⟨j, sn, rfl, hj⟩ := hinv.dummiesCov x v hv hvge
                              have hjlt : j < dummyVars.length := by
                                by_contra hge
                                rw [List.getElem?_eq_none (by omega)] at hj; cases hj
                              exact ⟨j, sn, rfl, by rw [List.getElem?_append_left hjlt]; exact hj⟩
                          varsRange := fun x v hv => by
                            by_cases hxs : x = sym
                            · subst x; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hv
                              subst v; exact Or.inr ⟨by rw [hinv.nvarsEq]; omega, by omega⟩
                            · simp only [List.lookup_cons, beq_false_of_ne hxs] at hv
                              rcases hinv.varsRange x v hv with h1 | ⟨h2, h3⟩
                              · exact Or.inl h1
                              · exact Or.inr ⟨h2, by omega⟩
                          varsInj := fun x1 x2 v h1 h2 => by
                            by_cases hx1 : x1 = sym <;> by_cases hx2 : x2 = sym
                            · exact hx1.trans hx2.symm
                            · subst x1; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h1
                              subst v; simp only [List.lookup_cons, beq_false_of_ne hx2] at h2
                              rcases hinv.varsRange x2 nvars h2 with hlt1 | ⟨_, hlt2⟩
                              · rw [hinv.nvarsEq] at hlt1; omega
                              · omega
                            · subst x2; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h2
                              subst v; simp only [List.lookup_cons, beq_false_of_ne hx1] at h1
                              rcases hinv.varsRange x1 nvars h1 with hlt1 | ⟨_, hlt2⟩
                              · rw [hinv.nvarsEq] at hlt1; omega
                              · omega
                            · simp only [List.lookup_cons, beq_false_of_ne hx1] at h1
                              simp only [List.lookup_cons, beq_false_of_ne hx2] at h2
                              exact hinv.varsInj x1 x2 v h1 h2
                          hadHypEq := rfl
                          noHyp := fun _ => ⟨rfl, rfl⟩
                          noHypFalse := fun _ => ⟨rfl, rfl⟩
                          hypsRel := ⟨[], rfl, .nil⟩ }
                      obtain ⟨fCtx', aSigs', fMap', dVars', hadd', hinv'⟩ :=
                        ih argIdx (nvars + 1) ((sym, nvars) :: vars) vars'
                          formalCtx argSigs formalMap (dummyVars ++ [(some sym, sName)])
                          hgsLe ha1 hendLe (by omega) hn1 hdumNoDep hinvNext h
                      refine ⟨fCtx', aSigs', fMap', dVars', ?_, hinv'⟩
                      simpa [List.map_cons, elabVarBinders.go.addBs, hsrt, hdm, hnm, hdepNil] using hadd'
      | false =>
          simp only [hdm, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hltN : argIdx < expectedArgs.length
          · simp only [hltN, ↓reduceIte] at h
            have hstepCheck : ∀ vars1 formalMap1,
                (∀ x v, vars1.lookup x = some v → v < argIdx + 1 ∨ (expectedArgs.length ≤ v ∧ v < nvars)) →
                (∀ x1 x2 v, vars1.lookup x1 = some v → vars1.lookup x2 = some v → x1 = x2) →
                (∀ x v bnd, formalMap1.lookup x = some (v, bnd) →
                  v < argIdx + 1 ∧ vars1.lookup x = some v ∧
                  ((argSigs ++ [(sName, curly)])[v]?.map Prod.snd) = some bnd) →
                (∀ x v, vars1.lookup x = some v → v < argIdx + 1 →
                  ∃ bnd, formalMap1.lookup x = some (v, bnd)) →
                (∀ x v bnd, (x, v, bnd) ∈ formalMap1 → formalMap1.lookup x = some (v, bnd)) →
                (∀ (j : Nat) onm sn, dummyVars[j]? = some (onm, sn) →
                  ∃ sid, senv.sortIdx.lookup sn = some sid ∧
                    varInfo2 (expectedArgs.length + j) = some (sid, true) ∧
                    (∀ nm, onm = some nm → vars1.lookup nm = some (expectedArgs.length + j))) →
                (∀ x v, vars1.lookup x = some v → expectedArgs.length ≤ v →
                  ∃ j sn, v = expectedArgs.length + j ∧ dummyVars[j]? = some (some x, sn)) →
                argIdx < argIdxEnd →
                BindersInv senv bk expectedArgs (argIdx + 1) nvars false vars1 varInfo2 []
                  (formalCtx ++ [if curly then .bound srt else .regular srt deps])
                  (argSigs ++ [(sName, curly)]) formalMap1 dummyVars [] := by
              intro vars1 fMap1 hvRange1 hvInj1 hfmDom1 hfmCov1 hfmMem1 hdDom1 hdCov1 hargLtEnd
              obtain ⟨hexpCur, hviCur⟩ := hchkArgs argIdx hgsLe hargLtEnd
              have htakeStep : formalCtx ++ [if curly then .bound srt else .regular srt deps] =
                  expectedArgs.take (argIdx + 1) := by
                rw [hinv.formalCtxEq, List.take_add_one, hexpCur]; rfl
              refine
                { argLe := by omega
                  nvarsEq := hinv.nvarsEq
                  noDum := hinv.noDum
                  formalCtxEq := htakeStep
                  argSigsLen := by simp [hinv.argSigsLen]
                  argSigsRel := fun i sn bnd hi => by
                    by_cases hilt : i < argIdx
                    · have hiltS : i < argSigs.length := by rw [hinv.argSigsLen]; exact hilt
                      rw [List.getElem?_append_left hiltS] at hi
                      exact hinv.argSigsRel i sn bnd hi
                    · by_cases hieq : i = argIdx
                      · subst i
                        rw [List.getElem?_append_right (by rw [hinv.argSigsLen]), hinv.argSigsLen, Nat.sub_self] at hi
                        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
                        rcases hi with ⟨rfl, rfl⟩
                        refine ⟨srt, hsrt, hviCur, ?_⟩
                        cases curly with
                        | true => exact Or.inl ⟨rfl, hexpCur⟩
                        | false => exact Or.inr ⟨rfl, deps, hexpCur⟩
                      · rw [List.getElem?_eq_none (by simp [hinv.argSigsLen]; omega)] at hi; cases hi
                  formalMapDom := hfmDom1
                  formalMapCov := hfmCov1
                  formalMapMem := hfmMem1
                  dummiesDom := hdDom1
                  dummiesCov := hdCov1
                  varsRange := hvRange1
                  varsInj := hvInj1
                  hadHypEq := rfl
                  noHyp := fun _ => ⟨rfl, rfl⟩
                  noHypFalse := fun _ => ⟨rfl, rfl⟩
                  hypsRel := ⟨[], rfl, .nil⟩ }
            cases hnm : bn.name with
            | none =>
                simp only [hnm] at h
                have hrecCall : addGroupVars bk curly expectedArgs.length tl (argIdx + 1) nvars vars =
                    some (argIdxEnd, nvarsEnd, vars') := by
                  cases curly with
                  | false => simpa using h
                  | true =>
                      cases bk with
                      | def_ => simpa using h
                      | term => simp at h
                      | thm => simp at h
                obtain ⟨ha1, _, hn1, _, _, _⟩ :=
                  addGroupVars_basic bk curly expectedArgs.length tl (argIdx + 1) nvars
                    argIdxEnd nvarsEnd vars vars' (by omega) (by rw [hinv.nvarsEq]; omega) hrecCall
                have hinvNext := hstepCheck vars formalMap
                  (fun x v hv => by
                    rcases hinv.varsRange x v hv with h1 | h2
                    · exact Or.inl (by omega)
                    · exact Or.inr h2)
                  hinv.varsInj
                  (fun x v bnd hfm => by
                    obtain ⟨h1, h2, h3⟩ := hinv.formalMapDom x v bnd hfm
                    have hilt : v < argSigs.length := by rw [hinv.argSigsLen]; exact h1
                    exact ⟨by omega, h2, by rw [List.getElem?_append_left hilt]; exact h3⟩)
                  (fun x v hv hvlt => by
                    rcases hinv.varsRange x v hv with h1 | ⟨h2, _⟩
                    · exact hinv.formalMapCov x v hv h1
                    · omega)
                  hinv.formalMapMem hinv.dummiesDom hinv.dummiesCov (by omega)
                obtain ⟨fCtx', aSigs', fMap', dVars', hadd', hinv'⟩ :=
                  ih (argIdx + 1) nvars vars vars'
                    (formalCtx ++ [if curly then .bound srt else .regular srt deps])
                    (argSigs ++ [(sName, curly)]) formalMap dummyVars
                    (by omega) ha1 hendLe hdsLe hn1 hdumNoDep hinvNext hrecCall
                refine ⟨fCtx', aSigs', fMap', dVars', ?_, hinv'⟩
                simp only [List.map_cons, elabVarBinders.go.addBs, hsrt, hdm, hnm,
                  Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
                cases curly with
                | true =>
                    have hdn := hcurlyNoDeps rfl
                    simpa [hdn] using hadd'
                | false =>
                    cases depNames with
                    | nil =>
                        have hde := hdepEmpty rfl
                        subst hde
                        simpa [resolveDeps] using hadd'
                    | cons d ds' =>
                        have hrd := hresDeps rfl (by simp)
                        simpa [hrd] using hadd'
            | some sym =>
                simp only [hnm] at h
                cases hlu : vars.lookup sym with
                | some _ => simp [hlu] at h
                | none =>
                    simp only [hlu] at h
                    obtain ⟨ha1, _, hn1, _, _, _⟩ :=
                      addGroupVars_basic bk curly expectedArgs.length tl (argIdx + 1) nvars
                        argIdxEnd nvarsEnd ((sym, argIdx) :: vars) vars'
                        (by omega) (by rw [hinv.nvarsEq]; omega) h
                    have hfmNone : formalMap.lookup sym = none := by
                      cases hf : formalMap.lookup sym with
                      | none => rfl
                      | some pr =>
                          have := (hinv.formalMapDom sym pr.1 pr.2 hf).2.1
                          rw [hlu] at this; cases this
                    have hanyFalse : formalMap.any (·.1 == sym) = false := by
                      rw [← lookup_isSome_iff_any, hfmNone]; rfl
                    have hinvNext := hstepCheck ((sym, argIdx) :: vars)
                      (formalMap ++ [(sym, argIdx, curly)])
                      (fun x v hv => by
                        by_cases hxs : x = sym
                        · subst x; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hv
                          subst v; exact Or.inl (by omega)
                        · simp only [List.lookup_cons, beq_false_of_ne hxs] at hv
                          rcases hinv.varsRange x v hv with h1 | h2
                          · exact Or.inl (by omega)
                          · exact Or.inr h2)
                      (fun x1 x2 v h1 h2 => by
                        by_cases hx1 : x1 = sym <;> by_cases hx2 : x2 = sym
                        · exact hx1.trans hx2.symm
                        · subst x1; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h1
                          subst v; simp only [List.lookup_cons, beq_false_of_ne hx2] at h2
                          rcases hinv.varsRange x2 argIdx h2 with hlt1 | ⟨hge2, _⟩ <;> omega
                        · subst x2; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h2
                          subst v; simp only [List.lookup_cons, beq_false_of_ne hx1] at h1
                          rcases hinv.varsRange x1 argIdx h1 with hlt1 | ⟨hge2, _⟩ <;> omega
                        · simp only [List.lookup_cons, beq_false_of_ne hx1] at h1
                          simp only [List.lookup_cons, beq_false_of_ne hx2] at h2
                          exact hinv.varsInj x1 x2 v h1 h2)
                      (fun x v bnd hfm => by
                        by_cases hxs : x = sym
                        · subst x
                          rw [List.lookup_append, hfmNone, Option.none_or] at hfm
                          simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfm
                          rcases hfm with ⟨rfl, rfl⟩
                          refine ⟨by omega, by simp, ?_⟩
                          rw [List.getElem?_append_right (by rw [hinv.argSigsLen]), hinv.argSigsLen, Nat.sub_self]
                          rfl
                        · cases hl : formalMap.lookup x with
                          | some pr =>
                              rcases pr with ⟨v0, b0⟩
                              rw [List.lookup_append, hl, Option.some_or, Option.some.injEq, Prod.mk.injEq] at hfm
                              rcases hfm with ⟨rfl, rfl⟩
                              obtain ⟨h1, h2, h3⟩ := hinv.formalMapDom x v0 b0 hl
                              have hilt : v0 < argSigs.length := by rw [hinv.argSigsLen]; exact h1
                              exact ⟨by omega, by simp [List.lookup_cons, beq_false_of_ne hxs, h2],
                                by rw [List.getElem?_append_left hilt]; exact h3⟩
                          | none =>
                              rw [List.lookup_append, hl, Option.none_or] at hfm
                              simp [List.lookup_cons, beq_false_of_ne hxs] at hfm)
                      (fun x v hv hvlt => by
                        by_cases hxs : x = sym
                        · subst x; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hv
                          subst v
                          exact ⟨curly, by rw [List.lookup_append, hfmNone, Option.none_or]; simp⟩
                        · simp only [List.lookup_cons, beq_false_of_ne hxs] at hv
                          rcases hinv.varsRange x v hv with h1 | ⟨h2, _⟩
                          · obtain ⟨bnd, hlu'⟩ := hinv.formalMapCov x v hv h1
                            exact ⟨bnd, (by rw [List.lookup_append, hlu']; rfl)⟩
                          · omega)
                      (fun x v bnd hm => by
                        rcases List.mem_append.mp hm with h1 | h2
                        · exact (by rw [List.lookup_append, hinv.formalMapMem x v bnd h1]; rfl)
                        · rw [List.mem_singleton] at h2
                          rcases Prod.mk.inj h2 with ⟨rfl, hrest⟩
                          rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
                          rw [List.lookup_append, hfmNone, Option.none_or]; simp)
                      (fun j onm sn hj => by
                        obtain ⟨sid, hsid, hvi, hnmV⟩ := hinv.dummiesDom j onm sn hj
                        refine ⟨sid, hsid, hvi, fun nm hnmEq => ?_⟩
                        have hold := hnmV nm hnmEq
                        have hne : nm ≠ sym := fun heq => by subst heq; rw [hlu] at hold; cases hold
                        simp [List.lookup_cons, beq_false_of_ne hne, hold])
                      (fun x v hv hvge => by
                        by_cases hxs : x = sym
                        · subst x; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hv
                          omega
                        · simp only [List.lookup_cons, beq_false_of_ne hxs] at hv
                          exact hinv.dummiesCov x v hv hvge)
                      (by omega)
                    obtain ⟨fCtx', aSigs', fMap', dVars', hadd', hinv'⟩ :=
                      ih (argIdx + 1) nvars ((sym, argIdx) :: vars) vars'
                        (formalCtx ++ [if curly then .bound srt else .regular srt deps])
                        (argSigs ++ [(sName, curly)]) (formalMap ++ [(sym, argIdx, curly)]) dummyVars
                        (by omega) ha1 hendLe hdsLe hn1 hdumNoDep hinvNext h
                    refine ⟨fCtx', aSigs', fMap', dVars', ?_, hinv'⟩
                    simp only [List.map_cons, elabVarBinders.go.addBs, hsrt, hdm, hnm,
                      Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure, hfcLen, hanyFalse]
                    cases curly with
                    | true =>
                        have hdn := hcurlyNoDeps rfl
                        simpa [hdn] using hadd'
                    | false =>
                        cases depNames with
                        | nil =>
                            have hde := hdepEmpty rfl
                            subst hde
                            simpa [resolveDeps] using hadd'
                        | cons d ds' =>
                            have hrd := hresDeps rfl (by simp)
                            simpa [hrd] using hadd'
          · simp only [hltN, ↓reduceIte] at h; cases h

def bkindNt : BKind → String
  | .term => "tbinders"
  | .def_ => "dbinders"
  | .thm => "fbinders"

def decodeBindersOfKind : BKind → Tree → Option (List RawGroup)
  | .term => decodeTBinders
  | .def_ => decodeDBinders
  | .thm => decodeFBinders

theorem elabFormulas_congr_varIdx {env : Env} {scope : List Var}
    {termIdx v1 v2 : String → Option Nat}
    (hv : ∀ k, v1 k = v2 k) {ms : List String} {pts : List Preterm}
    (h : ElabFormulas env scope termIdx v1 ms pts) :
    ElabFormulas env scope termIdx v2 ms pts := by
  induction h with
  | nil => exact .nil
  | cons hf hse _ ih =>
      rw [eexprToSExpr_congr (fun _ => rfl) hv] at hse
      exact .cons hf hse ih

private theorem lookup_depMap_of_inv {senv : SpecDeclEnv} {bk : BKind} {expectedArgs : List Binder}
    {argIdx nvars : Nat} {hadHyp : Bool}
    {vars : List (String × Nat)} {varInfo : Nat → Option (Nat × Bool)} {rhyps : List SExpr}
    {formalCtx : List Binder} {argSigs : List (String × Bool)}
    {formalMap : List (String × Nat × Bool)}
    {dummyVars : List (Option String × String)} {hyps : List (Nat × String)}
    (hinv : BindersInv senv bk expectedArgs argIdx nvars hadHyp vars varInfo rhyps
      formalCtx argSigs formalMap dummyVars hyps)
    {vmap : List (String × Nat)}
    (hvEq : ∀ x, vmap.lookup x = vars.lookup x) :
    let depMap := vmap.map fun (nm, i) => (nm, i, (argSigs[i]?.map Prod.snd).getD false)
    ∀ d v, vars.lookup d = some v → v < expectedArgs.length →
      (∃ s, expectedArgs[v]? = some (.bound s)) → depMap.lookup d = some (v, true) := by
  intro depMap d v hlu hvlt hbd
  have hdepLu : depMap.lookup d = (vmap.lookup d).map fun i => (i, (argSigs[i]?.map Prod.snd).getD false) := by
    dsimp only [depMap]
    clear hlu hvlt hbd hvEq hinv
    induction vmap with
    | nil => rfl
    | cons p tl ih =>
        rcases p with ⟨nm, i⟩
        simp only [List.map_cons, List.lookup_cons]
        cases (d == nm) <;> simp [ih]
  rw [hdepLu, hvEq, hlu, Option.map_some, Option.some.injEq, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  rcases hinv.varsRange d v hlu with hltA | ⟨hge, _⟩
  · have hltS : v < argSigs.length := by rw [hinv.argSigsLen]; exact hltA
    cases hget : argSigs[v]? with
    | none => rw [List.getElem?_eq_none_iff] at hget; omega
    | some pr =>
        rcases pr with ⟨sn, bnd⟩
        obtain ⟨sid, _, _, hor⟩ := hinv.argSigsRel v sn bnd hget
        rcases hbd with ⟨s, hs⟩
        rcases hor with ⟨rfl, _⟩ | ⟨rfl, ds, hreg⟩
        · simp
        · rw [hs] at hreg; cases hreg
  · omega

private theorem parseBindersLoop_sound
    {senv : SpecDeclEnv} {st : SpecByteState}
    (href : SpecStateRefines senv st)
    (bk : BKind) (expectedArgs : List Binder) (expectedRet : Option (Nat × Finset Nat)) :
    ∀ (bs : List UInt8) (argIdx nvars : Nat) (hadHyp : Bool)
      (vars : List (String × Nat)) (varInfo : Nat → Option (Nat × Bool)) (rhyps : List SExpr)
      (formalCtx : List Binder) (argSigs : List (String × Bool))
      (formalMap : List (String × Nat × Bool))
      (dummyVars : List (Option String × String)) (hyps : List (Nat × String))
      (out : BinderOut),
      (∀ k, nvars ≤ k → varInfo k = none) →
      BindersInv senv bk expectedArgs argIdx nvars hadHyp vars varInfo rhyps
        formalCtx argSigs formalMap dummyVars hyps →
      BytesValid bs →
      parseBindersLoop st bk expectedArgs expectedRet argIdx nvars hadHyp vars varInfo rhyps bs = some out →
      out.rest.length < bs.length ∧
      BytesValid out.rest ∧
      ∃ grpToks grpTree groups bout,
        Derives mm0Stage1Grammar (bkindNt bk) grpToks grpTree ∧
        decodeBindersOfKind bk grpTree = some groups ∧
        (∀ x, bout.varIdx.lookup x = out.vars.lookup x) ∧
        (∀ x1 x2 vid, out.vars.lookup x1 = some vid → out.vars.lookup x2 = some vid → x1 = x2) ∧
        (∀ x vid, out.vars.lookup x = some vid →
          ∃ vr s, bout.mathScope.find? (·.name == x) = some vr ∧
            senv.sortIdx.lookup vr.sort = some s ∧ out.varInfo vid = some (s, vr.bound)) ∧
        (∀ vr ∈ bout.mathScope, (out.vars.lookup vr.name).isSome = true) ∧
        match bk with
        | .term =>
            bout.hypGroups = [] ∧
            out.rhyps = [] ∧
            elabVarBinders.go false senv.sortIdx 0 groups hadHyp
              formalCtx argSigs formalMap dummyVars hyps = some bout ∧
            ∃ rs rds, expectedRet = some (rs, rds) ∧
            ∃ arrowToks arrowTree arrow extraBs extraSigs rsName,
              Derives mm0Stage1Grammar "arrow" arrowToks arrowTree ∧
              decodeArrow arrowTree = some arrow ∧
              elabTermArrow senv.sortIdx
                (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
                arrow = some (extraBs, extraSigs, rs, rsName, rds) ∧
              bout.formalCtx ++ extraBs = expectedArgs ∧
              (bout.argSigs ++ extraSigs).length = expectedArgs.length ∧
              senv.sortIdx.lookup rsName = some rs ∧
              (∀ i, i < expectedArgs.length →
                ∃ sn sid bnd, (bout.argSigs ++ extraSigs)[i]? = some (sn, bnd) ∧
                  senv.sortIdx.lookup sn = some sid ∧
                  ((bnd = true ∧ expectedArgs[i]? = some (.bound sid)) ∨
                   (bnd = false ∧ ∃ ds, expectedArgs[i]? = some (.regular sid ds)))) ∧
              (∀ toks, LexesTo out.rest toks → LexesTo bs (grpToks ++ ":" :: (arrowToks ++ toks)))
        | .def_ =>
            bout.hypGroups = [] ∧
            out.rhyps = [] ∧
            (∀ k, expectedArgs.length ≤ k → k < out.nvars →
              ∃ sid, bout.dummySorts.lookup k = some sid ∧ out.varInfo k = some (sid, true)) ∧
            (∀ k, expectedArgs.length ≤ k → out.nvars ≤ k → out.varInfo k = none) ∧
            (∀ x v, out.vars.lookup x = some v → v < out.nvars) ∧
            ∃ rs rds, expectedRet = some (rs, rds) ∧
            ∃ arrowToks arrowTree arrow extraBs extraSigs rsName,
              elabVarBinders.go true senv.sortIdx (arrow.length - 1) groups hadHyp
                formalCtx argSigs formalMap dummyVars hyps = some bout ∧
              Derives mm0Stage1Grammar "arrow" arrowToks arrowTree ∧
              decodeArrow arrowTree = some arrow ∧
              elabTermArrow senv.sortIdx
                (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
                arrow = some (extraBs, extraSigs, rs, rsName, rds) ∧
              bout.formalCtx ++ extraBs = expectedArgs ∧
              (bout.argSigs ++ extraSigs).length = expectedArgs.length ∧
              senv.sortIdx.lookup rsName = some rs ∧
              (∀ i, i < expectedArgs.length →
                ∃ sn sid bnd, (bout.argSigs ++ extraSigs)[i]? = some (sn, bnd) ∧
                  senv.sortIdx.lookup sn = some sid ∧
                  ((bnd = true ∧ expectedArgs[i]? = some (.bound sid)) ∨
                   (bnd = false ∧ ∃ ds, expectedArgs[i]? = some (.regular sid ds)))) ∧
              (∀ toks, LexesTo out.rest toks → LexesTo bs (grpToks ++ ":" :: (arrowToks ++ toks)))
        | .thm =>
            elabVarBinders.go false senv.sortIdx 0 groups hadHyp
              formalCtx argSigs formalMap dummyVars hyps = some bout ∧
            ∃ arrowToks arrowTree arrow extraBs arrowHyps conclMath,
            ∃ (allHypSes : List SExpr) (conclSe : SExpr),
              Derives mm0Stage1Grammar "farrow" arrowToks arrowTree ∧
              decodeFArrow arrowTree = some arrow ∧
              elabFormulaArrow senv.sortIdx
                (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
                (!bout.hypGroups.isEmpty) arrow = some (extraBs, arrowHyps, conclMath) ∧
              bout.formalCtx ++ extraBs = expectedArgs ∧
              ElabFormulas senv.mathEnv bout.mathScope (fun k => senv.termIdx.lookup k) (fun k => bout.varIdx.lookup k)
                (expandHypGroups bout.hypGroups ++ arrowHyps) (allHypSes.map SExpr.toPreterm) ∧
              (∃ conclE, ElabFormula senv.mathEnv bout.mathScope conclMath conclE ∧
                eexprToSExpr (fun k => senv.termIdx.lookup k) (fun k => bout.varIdx.lookup k) conclE = some conclSe) ∧
              out.rhyps = conclSe :: allHypSes.reverse ∧
              (∀ toks, LexesTo out.rest toks → LexesTo bs (grpToks ++ ":" :: (arrowToks ++ toks))) := by
  suffices key : ∀ n (bs : List UInt8) (argIdx nvars : Nat) (hadHyp : Bool)
      (vars : List (String × Nat)) (varInfo : Nat → Option (Nat × Bool)) (rhyps : List SExpr)
      (formalCtx : List Binder) (argSigs : List (String × Bool))
      (formalMap : List (String × Nat × Bool))
      (dummyVars : List (Option String × String)) (hyps : List (Nat × String))
      (out : BinderOut),
      bs.length ≤ n →
      (∀ k, nvars ≤ k → varInfo k = none) →
      BindersInv senv bk expectedArgs argIdx nvars hadHyp vars varInfo rhyps
        formalCtx argSigs formalMap dummyVars hyps →
      BytesValid bs →
      parseBindersLoop st bk expectedArgs expectedRet argIdx nvars hadHyp vars varInfo rhyps bs = some out →
      out.rest.length < bs.length ∧
      BytesValid out.rest ∧
      ∃ grpToks grpTree groups bout,
        Derives mm0Stage1Grammar (bkindNt bk) grpToks grpTree ∧
        decodeBindersOfKind bk grpTree = some groups ∧
        (∀ x, bout.varIdx.lookup x = out.vars.lookup x) ∧
        (∀ x1 x2 vid, out.vars.lookup x1 = some vid → out.vars.lookup x2 = some vid → x1 = x2) ∧
        (∀ x vid, out.vars.lookup x = some vid →
          ∃ vr s, bout.mathScope.find? (·.name == x) = some vr ∧
            senv.sortIdx.lookup vr.sort = some s ∧ out.varInfo vid = some (s, vr.bound)) ∧
        (∀ vr ∈ bout.mathScope, (out.vars.lookup vr.name).isSome = true) ∧
        match bk with
        | .term =>
            bout.hypGroups = [] ∧
            out.rhyps = [] ∧
            elabVarBinders.go false senv.sortIdx 0 groups hadHyp
              formalCtx argSigs formalMap dummyVars hyps = some bout ∧
            ∃ rs rds, expectedRet = some (rs, rds) ∧
            ∃ arrowToks arrowTree arrow extraBs extraSigs rsName,
              Derives mm0Stage1Grammar "arrow" arrowToks arrowTree ∧
              decodeArrow arrowTree = some arrow ∧
              elabTermArrow senv.sortIdx
                (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
                arrow = some (extraBs, extraSigs, rs, rsName, rds) ∧
              bout.formalCtx ++ extraBs = expectedArgs ∧
              (bout.argSigs ++ extraSigs).length = expectedArgs.length ∧
              senv.sortIdx.lookup rsName = some rs ∧
              (∀ i, i < expectedArgs.length →
                ∃ sn sid bnd, (bout.argSigs ++ extraSigs)[i]? = some (sn, bnd) ∧
                  senv.sortIdx.lookup sn = some sid ∧
                  ((bnd = true ∧ expectedArgs[i]? = some (.bound sid)) ∨
                   (bnd = false ∧ ∃ ds, expectedArgs[i]? = some (.regular sid ds)))) ∧
              (∀ toks, LexesTo out.rest toks → LexesTo bs (grpToks ++ ":" :: (arrowToks ++ toks)))
        | .def_ =>
            bout.hypGroups = [] ∧
            out.rhyps = [] ∧
            (∀ k, expectedArgs.length ≤ k → k < out.nvars →
              ∃ sid, bout.dummySorts.lookup k = some sid ∧ out.varInfo k = some (sid, true)) ∧
            (∀ k, expectedArgs.length ≤ k → out.nvars ≤ k → out.varInfo k = none) ∧
            (∀ x v, out.vars.lookup x = some v → v < out.nvars) ∧
            ∃ rs rds, expectedRet = some (rs, rds) ∧
            ∃ arrowToks arrowTree arrow extraBs extraSigs rsName,
              elabVarBinders.go true senv.sortIdx (arrow.length - 1) groups hadHyp
                formalCtx argSigs formalMap dummyVars hyps = some bout ∧
              Derives mm0Stage1Grammar "arrow" arrowToks arrowTree ∧
              decodeArrow arrowTree = some arrow ∧
              elabTermArrow senv.sortIdx
                (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
                arrow = some (extraBs, extraSigs, rs, rsName, rds) ∧
              bout.formalCtx ++ extraBs = expectedArgs ∧
              (bout.argSigs ++ extraSigs).length = expectedArgs.length ∧
              senv.sortIdx.lookup rsName = some rs ∧
              (∀ i, i < expectedArgs.length →
                ∃ sn sid bnd, (bout.argSigs ++ extraSigs)[i]? = some (sn, bnd) ∧
                  senv.sortIdx.lookup sn = some sid ∧
                  ((bnd = true ∧ expectedArgs[i]? = some (.bound sid)) ∨
                   (bnd = false ∧ ∃ ds, expectedArgs[i]? = some (.regular sid ds)))) ∧
              (∀ toks, LexesTo out.rest toks → LexesTo bs (grpToks ++ ":" :: (arrowToks ++ toks)))
        | .thm =>
            elabVarBinders.go false senv.sortIdx 0 groups hadHyp
              formalCtx argSigs formalMap dummyVars hyps = some bout ∧
            ∃ arrowToks arrowTree arrow extraBs arrowHyps conclMath,
            ∃ (allHypSes : List SExpr) (conclSe : SExpr),
              Derives mm0Stage1Grammar "farrow" arrowToks arrowTree ∧
              decodeFArrow arrowTree = some arrow ∧
              elabFormulaArrow senv.sortIdx
                (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
                (!bout.hypGroups.isEmpty) arrow = some (extraBs, arrowHyps, conclMath) ∧
              bout.formalCtx ++ extraBs = expectedArgs ∧
              ElabFormulas senv.mathEnv bout.mathScope (fun k => senv.termIdx.lookup k) (fun k => bout.varIdx.lookup k)
                (expandHypGroups bout.hypGroups ++ arrowHyps) (allHypSes.map SExpr.toPreterm) ∧
              (∃ conclE, ElabFormula senv.mathEnv bout.mathScope conclMath conclE ∧
                eexprToSExpr (fun k => senv.termIdx.lookup k) (fun k => bout.varIdx.lookup k) conclE = some conclSe) ∧
              out.rhyps = conclSe :: allHypSes.reverse ∧
              (∀ toks, LexesTo out.rest toks → LexesTo bs (grpToks ++ ":" :: (arrowToks ++ toks))) from
    fun bs argIdx nvars hadHyp vars varInfo rhyps formalCtx argSigs formalMap dummyVars hyps out =>
      key bs.length bs argIdx nvars hadHyp vars varInfo rhyps formalCtx argSigs formalMap dummyVars hyps out (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro bs argIdx nvars hadHyp vars varInfo rhyps formalCtx argSigs formalMap dummyVars hyps out hlen _ _ _ h
      cases bs with
      | nil => rw [parseBindersLoop.eq_def] at h; simp [chOuter] at h
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro bs argIdx nvars hadHyp vars varInfo rhyps formalCtx argSigs formalMap dummyVars hyps out
        hlen hviNoneHi hinv hbv h
      rw [parseBindersLoop.eq_def] at h
      cases hcol : chOuter 0x3A bs with
      | some afterCol =>
          simp only [hcol] at h
          obtain ⟨hlenC, hbvC, hlexC⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3A = true) hcol
          have hcolStr : bytesToRawString [0x3A] = ":" := rfl
          rw [hcolStr] at hlexC
          let extraC := if bk == .def_ then expectedArgs.length - argIdx else 0
          have hextraC : bk = .def_ → argIdx + extraC = expectedArgs.length := by
            intro hdef; subst hdef; dsimp [extraC]; have := hinv.argLe; omega
          obtain ⟨bout, hgo, hfcEq, hasEq, hhgEq, hvEq, hscRel, hscSub, hdumSorts, hthmSc⟩ :=
            buildDummies_of_inv hinv extraC hextraC
          let depMap := bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false)
          have hdepRel : ∀ d v, vars.lookup d = some v → v < expectedArgs.length →
              (∃ s, expectedArgs[v]? = some (.bound s)) → depMap.lookup d = some (v, true) := by
            simpa [depMap, hasEq] using lookup_depMap_of_inv hinv hvEq
          have hnoGap : ∀ x v, vars.lookup x = some v → v < argIdx ∨ expectedArgs.length ≤ v := by
            intro x v hlu
            rcases hinv.varsRange x v hlu with h1 | ⟨h2, _⟩
            · exact Or.inl h1
            · exact Or.inr h2
          obtain ⟨hov, hon, hore, hbvOut, hviHi, hviVars, harrow⟩ :=
            parseArrowLoop_sound href bk expectedArgs expectedRet hinv.varsInj hscSub hdepRel
              afterCol argIdx nvars hadHyp varInfo rhyps out hinv.argLe hnoGap hscRel (hbvC hbv) h
          have hscRelOut : ∀ x vid, out.vars.lookup x = some vid →
              ∃ vr s, bout.mathScope.find? (·.name == x) = some vr ∧
                senv.sortIdx.lookup vr.sort = some s ∧ out.varInfo vid = some (s, vr.bound) := by
            intro x vid hlu
            rw [hov] at hlu
            obtain ⟨vr, s, hf, hs, hvi⟩ := hscRel x vid hlu
            exact ⟨vr, s, hf, hs, by rw [hviVars x vid hlu]; exact hvi⟩
          have hmergeSigs : ∀ (extraBs : List Binder) (extraSigs : List (String × Bool)),
              extraBs = expectedArgs.drop argIdx →
              extraSigs.length = extraBs.length →
              (∀ i (hi : i < extraBs.length),
                ∃ sn sid, extraSigs[i]? = some (sn, false) ∧
                  senv.sortIdx.lookup sn = some sid ∧
                  ∃ ds, extraBs[i] = .regular sid ds) →
              bout.formalCtx ++ extraBs = expectedArgs ∧
              (bout.argSigs ++ extraSigs).length = expectedArgs.length ∧
              (∀ i, i < expectedArgs.length →
                ∃ sn sid bnd, (bout.argSigs ++ extraSigs)[i]? = some (sn, bnd) ∧
                  senv.sortIdx.lookup sn = some sid ∧
                  ((bnd = true ∧ expectedArgs[i]? = some (.bound sid)) ∨
                   (bnd = false ∧ ∃ ds, expectedArgs[i]? = some (.regular sid ds)))) := by
            intro extraBs extraSigs hexEq hexLen hexRel
            have hcat : bout.formalCtx ++ extraBs = expectedArgs := by
              rw [hfcEq, hinv.formalCtxEq, hexEq, List.take_append_drop]
            have hlenTot : (bout.argSigs ++ extraSigs).length = expectedArgs.length := by
              rw [List.length_append, hasEq, hinv.argSigsLen, hexLen, hexEq, List.length_drop]
              have := hinv.argLe; omega
            refine ⟨hcat, hlenTot, fun i hi => ?_⟩
            by_cases hilt : i < argIdx
            · have hiltS : i < bout.argSigs.length := by rw [hasEq, hinv.argSigsLen]; exact hilt
              rw [List.getElem?_append_left hiltS, hasEq]
              cases hget : argSigs[i]? with
              | none => rw [List.getElem?_eq_none_iff] at hget; rw [hinv.argSigsLen] at hget; omega
              | some pr =>
                  rcases pr with ⟨sn, bnd⟩
                  obtain ⟨sid, hsid, _, hor⟩ := hinv.argSigsRel i sn bnd hget
                  exact ⟨sn, sid, bnd, rfl, hsid, hor⟩
            · have hgeS : bout.argSigs.length ≤ i := by rw [hasEq, hinv.argSigsLen]; omega
              rw [List.getElem?_append_right hgeS, hasEq, hinv.argSigsLen]
              have hjlt : i - argIdx < extraBs.length := by rw [hexEq, List.length_drop]; omega
              obtain ⟨sn, sid, hgetE, hsid, ds, hbe⟩ := hexRel (i - argIdx) hjlt
              refine ⟨sn, sid, false, hgetE, hsid, Or.inr ⟨rfl, ds, ?_⟩⟩
              have hdropGet : expectedArgs[i]? = some extraBs[i - argIdx] := by
                have heq1 : extraBs[i - argIdx] = (expectedArgs.drop argIdx)[i - argIdx]'(by rw [← hexEq]; exact hjlt) := by
                  simp [hexEq]
                have hadd : argIdx + (i - argIdx) = i := Nat.add_sub_cancel' (by omega)
                rw [heq1, List.getElem_drop, List.getElem?_eq_getElem hi]
                congr 1; simp [hadd]
              rw [hdropGet, hbe]
          refine ⟨by omega, hbvOut, [], ?_⟩
          cases bk with
          | term =>
              obtain ⟨hhyFalse, hrhypsEq, rs, rds, hretEq,
                aToks, aTree, arrow, extraBs, extraSigs, rsName,
                hader, hadec, haelab, hexEq, _, hexLen, hrsLu, hexRel, halex⟩ := harrow
              obtain ⟨hhNil, hrNil⟩ := hinv.noHyp (by intro hc; cases hc)
              obtain ⟨hcat, hlenTot, hallSigs⟩ := hmergeSigs extraBs extraSigs hexEq hexLen hexRel
              refine ⟨.node "tbinders_empty" [], [], bout,
                Derives.node ⟨"tbinders_empty", "tbinders", []⟩ (by rw [stage1_prod_eq]; rfl) [] [] .nil,
                rfl, fun x => by rw [hov]; exact hvEq x,
                fun x1 x2 v h1 h2 => hinv.varsInj x1 x2 v (hov ▸ h1) (hov ▸ h2),
                hscRelOut, fun vr hvr => by rw [hov]; exact hscSub vr hvr,
                by rw [hhgEq]; exact hhNil, by rw [hrhypsEq]; exact hrNil,
                hgo, rs, rds, hretEq, aToks, aTree, arrow, extraBs, extraSigs, rsName,
                hader, hadec, haelab, hcat, hlenTot, hrsLu, hallSigs,
                fun toks ht => hlexC _ (halex toks ht)⟩
          | def_ =>
              obtain ⟨hhyFalse, hrhypsEq, rs, rds, hretEq,
                aToks, aTree, arrow, extraBs, extraSigs, rsName,
                hader, hadec, haelab, hexEq, harLen, hexLen, hrsLu, hexRel, halex⟩ := harrow
              obtain ⟨hhNil, hrNil⟩ := hinv.noHyp (by intro hc; cases hc)
              obtain ⟨hcat, hlenTot, hallSigs⟩ := hmergeSigs extraBs extraSigs hexEq hexLen hexRel
              have hexEqLen : arrow.length - 1 = extraC := by
                dsimp [extraC]; rw [harLen, Nat.add_sub_cancel, hexEq, List.length_drop]
              have hgo' : elabVarBinders.go true senv.sortIdx (arrow.length - 1) [] hadHyp
                  formalCtx argSigs formalMap dummyVars hyps = some bout := by
                rw [hexEqLen]; exact hgo
              refine ⟨.node "dbinders_empty" [], [], bout,
                Derives.node ⟨"dbinders_empty", "dbinders", []⟩ (by rw [stage1_prod_eq]; rfl) [] [] .nil,
                rfl, fun x => by rw [hov]; exact hvEq x,
                fun x1 x2 v h1 h2 => hinv.varsInj x1 x2 v (hov ▸ h1) (hov ▸ h2),
                hscRelOut, fun vr hvr => by rw [hov]; exact hscSub vr hvr,
                by rw [hhgEq]; exact hhNil, by rw [hrhypsEq]; exact hrNil,
                fun k hk1 hk2 => by
                  obtain ⟨sid, hds, hvi⟩ := hdumSorts rfl k hk1 (by rw [← hon]; exact hk2)
                  exact ⟨sid, hds, by rw [hviHi k hk1]; exact hvi⟩,
                fun k hk1 hk2 => by
                  rw [hviHi k hk1]; exact hviNoneHi k (by rw [← hon]; exact hk2),
                fun x v hv => by
                  rw [hov] at hv; rw [hon]
                  rcases hinv.varsRange x v hv with h1 | ⟨_, h2⟩
                  · have := hinv.argLe; have := hinv.nvarsEq; omega
                  · exact h2,
                rs, rds, hretEq, aToks, aTree, arrow, extraBs, extraSigs, rsName,
                hgo', hader, hadec, haelab, hcat, hlenTot, hrsLu, hallSigs,
                fun toks ht => hlexC _ (halex toks ht)⟩
          | thm =>
              obtain ⟨aToks, aTree, arrow, extraBs, arrowHyps, conclMath, aHypSes, conclSe,
                hader, hadec, haelab, hexEq, hahyps, hconcl, hrhypsEq, halex⟩ := harrow
              have hcat : bout.formalCtx ++ extraBs = expectedArgs := by
                rw [hfcEq, hinv.formalCtxEq, hexEq, List.take_append_drop]
              obtain ⟨hypSes, hrOld, hhypsOld⟩ := hinv.hypsRel
              have hhypsOld' : ElabFormulas senv.mathEnv bout.mathScope (fun k => senv.termIdx.lookup k)
                  (fun k => bout.varIdx.lookup k) (expandHypGroups bout.hypGroups) (hypSes.map SExpr.toPreterm) := by
                rw [hhgEq, hthmSc rfl]
                exact elabFormulas_congr_varIdx (fun k => (hvEq k).symm) hhypsOld
              have hahyps' : ElabFormulas senv.mathEnv bout.mathScope (fun k => senv.termIdx.lookup k)
                  (fun k => bout.varIdx.lookup k) arrowHyps (aHypSes.map SExpr.toPreterm) :=
                elabFormulas_congr_varIdx (fun k => (hvEq k).symm) hahyps
              have hconcl' : ∃ conclE, ElabFormula senv.mathEnv bout.mathScope conclMath conclE ∧
                  eexprToSExpr (fun k => senv.termIdx.lookup k) (fun k => bout.varIdx.lookup k) conclE = some conclSe := by
                obtain ⟨ce, hcf, hcs⟩ := hconcl
                rw [eexprToSExpr_congr (fun _ => rfl) (fun k => (hvEq k).symm)] at hcs
                exact ⟨ce, hcf, hcs⟩
              have hallHyps : ElabFormulas senv.mathEnv bout.mathScope (fun k => senv.termIdx.lookup k)
                  (fun k => bout.varIdx.lookup k) (expandHypGroups bout.hypGroups ++ arrowHyps)
                  ((hypSes ++ aHypSes).map SExpr.toPreterm) := by
                rw [List.map_append]; exact elabFormulas_append hhypsOld' hahyps'
              have hrhypsFinal : out.rhyps = conclSe :: (hypSes ++ aHypSes).reverse := by
                rw [hrhypsEq, hrOld, List.reverse_append]
              refine ⟨.node "fbinders_empty" [], [], bout,
                Derives.node ⟨"fbinders_empty", "fbinders", []⟩ (by rw [stage1_prod_eq]; rfl) [] [] .nil,
                rfl, fun x => by rw [hov]; exact hvEq x,
                fun x1 x2 v h1 h2 => hinv.varsInj x1 x2 v (hov ▸ h1) (hov ▸ h2),
                hscRelOut, fun vr hvr => by rw [hov]; exact hscSub vr hvr,
                hgo, aToks, aTree, arrow, extraBs, arrowHyps, conclMath, hypSes ++ aHypSes, conclSe,
                hader, hadec, by rw [hhgEq, ← hinv.hadHypEq]; exact haelab,
                hcat, hallHyps, hconcl', hrhypsFinal,
                fun toks ht => hlexC _ (halex toks ht)⟩
      | none =>
          simp only [hcol] at h
          split at h
          · cases h
          · next curly afterOpen hopenRes =>
              split at h
              · cases h
              · next bns isDol afterCol hbn =>
                  obtain ⟨hlenBn, _, hbvBn, hbnValid, hlexBn⟩ := parseBNames_spec afterOpen afterCol bns isDol hbn
                  cases curly with
                  | false =>
                      have hopCh : chOuter 0x28 bs = some afterOpen := by
                        cases hlp : chOuter 0x28 bs with
                        | some r =>
                            rw [hlp] at hopenRes
                            simp only [Option.some.injEq, Prod.mk.injEq] at hopenRes
                            exact congrArg some hopenRes.2
                        | none =>
                            rw [hlp] at hopenRes
                            cases hlc : chOuter 0x7B bs <;> simp [hlc] at hopenRes
                      obtain ⟨hlenOp, hbvOp, hlexOp⟩ := chOuter_spec (by decide : isSingleDelimByte 0x28 = true) hopCh
                      have hlpStr : bytesToRawString [0x28] = "(" := rfl
                      rw [hlpStr] at hlexOp
                      cases isDol with
                      | true =>
                          simp only [↓reduceIte] at h
                          by_cases hhc : hypCheckBNames bk bns = true
                          · simp only [hhc, ↓reduceIte] at h
                            cases bk with
                            | term => simp at h
                            | def_ => simp at h
                            | thm =>
                                simp only [Bool.false_eq_true, ↓reduceIte] at h
                                split at h
                                · cases h
                                · next e afterDol hpf =>
                                    split at h
                                    · cases h
                                    · next afterClose hcl =>
                                        obtain ⟨bout0, _, _, _, _, hvEq0, hscRel0, hscSub0, _, hthmSc0⟩ :=
                                          buildDummies_of_inv hinv 0 (fun hc => by cases hc)
                                        have hctxRef := specStateRefines_toParseCtx href hinv.varsInj hscRel0 hscSub0
                                        obtain ⟨inner, eC, haColEq, hnoDol, hform, heC⟩ := parseFormula_provable_sound hctxRef hpf
                                        have hform' : ElabFormula senv.mathEnv
                                            (formalMap.filterMap fun (nm, idx, bnd) =>
                                              (argSigs[idx]?).map fun (sn, _) => (⟨nm, sn, bnd⟩ : Var))
                                            (bytesToRawString (0x24 :: inner ++ [0x24])) eC := by
                                          rw [← hthmSc0 rfl]; exact hform
                                        have heC' : eexprToSExpr (fun k => senv.termIdx.lookup k) (fun k => vars.lookup k) eC = some e := by
                                          simpa only [SpecByteState.toParseCtx, href.termMapEq] using heC
                                        obtain ⟨hlenW, hbvW, hmTok, hlexM⟩ :=
                                          parseFormula_lex_and_valid haColEq hnoDol (hbvBn (hbvOp hbv))
                                        obtain ⟨hlenCl, hbvCl, hlexCl⟩ :=
                                          chOuter_spec (by decide : isSingleDelimByte 0x29 = true) hcl
                                        have hrpStr : bytesToRawString [0x29] = ")" := rfl
                                        rw [hrpStr] at hlexCl
                                        let mStr := bytesToRawString (0x24 :: inner ++ [0x24])
                                        have hbnsNoDum : ∀ bn ∈ bns, bn.dummy = false ∧ ∀ s, bn.name = some s → isIdTok s = true := by
                                          intro bn hmem
                                          have hnd : (!bn.dummy) = true := (List.all_eq_true.mp hhc) bn hmem
                                          exact ⟨by cases h' : bn.dummy <;> simp_all, (hbnValid bn hmem).2⟩
                                        obtain ⟨bidsTree, hbidsDer, hbidsDec⟩ := bns_to_bids_derives bns hbnsNoDum
                                        have hhypTreeDer : Derives mm0Stage1Grammar "fbinder"
                                            ("(" :: (bns.flatMap ParsedBName.toTokens ++ [":", mStr, ")"]))
                                            (.node "fbinder_hyp" [bidsTree, .leaf "math_tok" mStr]) := by
                                          refine Derives.node ⟨"fbinder_hyp", "fbinder",
                                            [.lit "(", .nt "bids", .lit ":", .tok "math_tok", .lit ")"]⟩
                                            (by rw [stage1_prod_eq]; rfl) _ _ ?_
                                          exact .lit "(" (.nt "bids" hbidsDer (.lit ":" (.tok "math_tok" mStr
                                            (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                            (by simpa [mm0Stage1Grammar, inSortUtf8, mStr] using hmTok) (.lit ")" .nil))))
                                        have hhypTreeDec : decodeFBinder (.node "fbinder_hyp" [bidsTree, .leaf "math_tok" mStr]) =
                                            some (.hyps bns.length mStr) := by
                                          simp [decodeFBinder, hbidsDec, decodeLeaf]
                                        have hinvNext : BindersInv senv .thm expectedArgs argIdx nvars true vars varInfo
                                            (pushHypsN bns.length e rhyps) formalCtx argSigs formalMap dummyVars
                                            (hyps ++ [(bns.length, mStr)]) := by
                                          obtain ⟨hypSes, hrOld, hhypsOld⟩ := hinv.hypsRel
                                          refine
                                            { argLe := hinv.argLe, nvarsEq := hinv.nvarsEq, noDum := hinv.noDum
                                              formalCtxEq := hinv.formalCtxEq, argSigsLen := hinv.argSigsLen
                                              argSigsRel := hinv.argSigsRel, formalMapDom := hinv.formalMapDom
                                              formalMapCov := hinv.formalMapCov, formalMapMem := hinv.formalMapMem
                                              dummiesDom := hinv.dummiesDom, dummiesCov := hinv.dummiesCov
                                              varsRange := hinv.varsRange, varsInj := hinv.varsInj
                                              hadHypEq := by simp
                                              noHyp := fun hne => absurd rfl hne
                                              noHypFalse := fun hf => Bool.noConfusion hf
                                              hypsRel := ⟨hypSes ++ List.replicate bns.length e,
                                                by rw [List.reverse_append, List.reverse_replicate, ← hrOld, pushHypsN_eq],
                                                by
                                                  rw [List.map_append]
                                                  have hexp : expandHypGroups (hyps ++ [(bns.length, mStr)]) =
                                                      expandHypGroups hyps ++ List.replicate bns.length mStr := by
                                                    simp [expandHypGroups]
                                                  rw [hexp]
                                                  exact elabFormulas_append hhypsOld (elabFormulas_replicate hform' heC' bns.length)⟩ }
                                        obtain ⟨hlenRec, hbvRec, grpToks', grpTree', groups', bout,
                                          hder', hdec', hvEq', hinj', hscRel', hscSub', hgo', hrest⟩ :=
                                          ih afterClose argIdx nvars true vars varInfo (pushHypsN bns.length e rhyps)
                                            formalCtx argSigs formalMap dummyVars (hyps ++ [(bns.length, mStr)]) out
                                            (by omega) hviNoneHi hinvNext (hbvCl hbvW) h
                                        obtain ⟨aToks, aTree, arrow, extraBs, arrowHyps, conclMath, allHypSes, conclSe,
                                          hader, hadec, haelab, hcat, hallHyps, hconcl, hrhypsOut, halex⟩ := hrest
                                        have hdecFB : decodeFBinders grpTree' = some groups' := hdec'
                                        refine ⟨by omega, hbvRec,
                                          ("(" :: (bns.flatMap ParsedBName.toTokens ++ [":", mStr, ")"])) ++ grpToks',
                                          .node "fbinders_more" [.node "fbinder_hyp" [bidsTree, .leaf "math_tok" mStr], grpTree'],
                                          .hyps bns.length mStr :: groups', bout,
                                          ?_, by simp [decodeBindersOfKind, decodeFBinders, hhypTreeDec, hdecFB],
                                          hvEq', hinj', hscRel', hscSub',
                                          by simp [elabVarBinders.go, hgo'],
                                          aToks, aTree, arrow, extraBs, arrowHyps, conclMath, allHypSes, conclSe,
                                          hader, hadec, haelab, hcat, hallHyps, hconcl, hrhypsOut, ?_⟩
                                        · exact Derives.node ⟨"fbinders_more", "fbinders", [.nt "fbinder", .nt "fbinders"]⟩
                                            (by rw [stage1_prod_eq]; rfl) _ _ (.nt "fbinder" hhypTreeDer (di_nt_last hder'))
                                        · intro toks ht
                                          simpa only [mStr, List.cons_append, List.append_assoc, List.nil_append] using
                                            hlexOp _ (hlexBn _ (hlexM _ (hlexCl _ (halex toks ht))))
                          · simp only [hhc] at h; cases h
                      | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at h
                          cases hadHyp with
                          | true => simp at h
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte] at h
                              cases hag : addGroupVars bk false expectedArgs.length bns argIdx nvars vars with
                              | none => simp [hag] at h
                              | some agRes =>
                                  rcases agRes with ⟨argIdx', nvars', vars'⟩
                                  simp only [hag] at h
                                  split at h
                                  · cases h
                                  · next sName afterSort hid =>
                                    cases hslu : st.sortMap.lookup sName with
                                    | none => simp [hslu] at h
                                    | some srt =>
                                      simp only [hslu] at h
                                      split at h
                                      · cases h
                                      · next deps afterClose hdp =>
                                        cases hchk : checkGroupArgs argIdx argIdx' false srt deps expectedArgs varInfo with
                                        | none => simp [hchk] at h
                                        | some varInfo1 =>
                                        simp only [hchk] at h
                                        obtain ⟨hhNil, hrNil⟩ := hinv.noHypFalse rfl
                                        subst hhNil; subst hrNil
                                        obtain ⟨haLe', haLeN, hnLe', _, hvarsLtOld, hnotDef⟩ :=
                                          addGroupVars_basic bk false expectedArgs.length bns argIdx nvars
                                            argIdx' nvars' vars vars' hinv.argLe (by rw [hinv.nvarsEq]; omega) hag
                                        obtain ⟨hlenId, hbvId, hsIdTok, hlexId⟩ := lexNamedIdent_spec hid
                                        have hsSortIdx : senv.sortIdx.lookup sName = some srt := by
                                          rw [← href.sortMapEq]; exact hslu
                                        have hdepRelGrp : ∀ d v, vars'.lookup d = some v → v < argIdx →
                                            (∃ s, expectedArgs[v]? = some (.bound s)) → formalMap.lookup d = some (v, true) := by
                                          intro d v hlu hvlt hbd
                                          have hluOld := hvarsLtOld d v hlu hvlt
                                          obtain ⟨bnd, hfm⟩ := hinv.formalMapCov d v hluOld hvlt
                                          obtain ⟨_, _, hsb⟩ := hinv.formalMapDom d v bnd hfm
                                          have hilt : v < argSigs.length := by rw [hinv.argSigsLen]; exact hvlt
                                          cases hget : argSigs[v]? with
                                          | none => rw [List.getElem?_eq_none_iff] at hget; omega
                                          | some pr =>
                                              rcases pr with ⟨sn, b'⟩
                                              simp only [hget, Option.map_some, Option.some.injEq] at hsb
                                              subst b'
                                              obtain ⟨sid, _, _, hor⟩ := hinv.argSigsRel v sn bnd hget
                                              rcases hbd with ⟨s, hs⟩
                                              rcases hor with ⟨rfl, _⟩ | ⟨rfl, ds, hreg⟩
                                              · exact hfm
                                              · rw [hs] at hreg; cases hreg
                                        obtain ⟨hlenDp, hbvDp, depNames, depTree, hdepNo, hdepDer, hdepDec, hdepFold, hlexDp⟩ :=
                                          parseGrpDeps_spec 0x29 (by decide) (nvars == nvars') argIdx expectedArgs vars'
                                            formalMap hdepRelGrp afterSort afterClose ∅ deps (by simpa using hdp)
                                        obtain ⟨_, hchkMatch, hvi1Eq⟩ := checkGroupArgs_spec false srt deps expectedArgs argIdx argIdx' varInfo varInfo1 hchk
                                        let varInfo2 := setDummyInfo nvars nvars' srt varInfo1
                                        have hvi2Old : ∀ k, k < argIdx → varInfo2 k = varInfo k := by
                                          intro k hk
                                          have hn1 : ¬ (nvars ≤ k) := by rw [hinv.nvarsEq]; have := hinv.argLe; omega
                                          have hn2 : ¬ (argIdx ≤ k) := by omega
                                          simp [varInfo2, setDummyInfo, hvi1Eq k, hn1, hn2]
                                        have hvi2OldDum : ∀ k, expectedArgs.length ≤ k → k < nvars → varInfo2 k = varInfo k := by
                                          intro k hk1 hk2
                                          have hn1 : ¬ (nvars ≤ k) := by omega
                                          have hn2 : ¬ (k < argIdx') := by omega
                                          simp [varInfo2, setDummyInfo, hvi1Eq k, hn1, hn2]
                                        have hvi2NoneHi : ∀ k, nvars' ≤ k → varInfo2 k = none := by
                                          intro k hk
                                          have hn1 : ¬ (k < nvars') := by omega
                                          have hn2 : ¬ (k < argIdx') := by rw [hinv.nvarsEq] at hnLe'; omega
                                          simp [varInfo2, setDummyInfo, hvi1Eq k, hn1, hn2, hviNoneHi k (by omega)]
                                        have hinvVi2 : BindersInv senv bk expectedArgs argIdx nvars false vars varInfo2 []
                                            formalCtx argSigs formalMap dummyVars [] :=
                                          { argLe := hinv.argLe, nvarsEq := hinv.nvarsEq, noDum := hinv.noDum
                                            formalCtxEq := hinv.formalCtxEq, argSigsLen := hinv.argSigsLen
                                            argSigsRel := fun i sn bnd hi => by
                                              have hilt : i < argIdx := by
                                                rw [← hinv.argSigsLen]
                                                by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
                                              obtain ⟨sid, h1, h2, h3⟩ := hinv.argSigsRel i sn bnd hi
                                              exact ⟨sid, h1, by rw [hvi2Old i hilt]; exact h2, h3⟩
                                            formalMapDom := hinv.formalMapDom, formalMapCov := hinv.formalMapCov
                                            formalMapMem := hinv.formalMapMem
                                            dummiesDom := fun j onm sn hj => by
                                              have hjlt : j < dummyVars.length := by
                                                by_contra hge; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
                                              obtain ⟨sid, h1, h2, h3⟩ := hinv.dummiesDom j onm sn hj
                                              exact ⟨sid, h1, by rw [hvi2OldDum (expectedArgs.length + j) (by omega) (by rw [hinv.nvarsEq]; omega)]; exact h2, h3⟩
                                            dummiesCov := hinv.dummiesCov, varsRange := hinv.varsRange
                                            varsInj := hinv.varsInj, hadHypEq := rfl
                                            noHyp := fun _ => ⟨rfl, rfl⟩, noHypFalse := fun _ => ⟨rfl, rfl⟩
                                            hypsRel := ⟨[], rfl, .nil⟩ }
                                        have hchkArgs2 : ∀ k, argIdx ≤ k → k < argIdx' →
                                            expectedArgs[k]? = some (.regular srt deps) ∧ varInfo2 k = some (srt, false) := by
                                          intro k hk1 hk2
                                          have hn1 : ¬ (nvars ≤ k) := by rw [hinv.nvarsEq]; omega
                                          refine ⟨hchkMatch k hk1 hk2, ?_⟩
                                          simp [varInfo2, setDummyInfo, hvi1Eq k, hn1, hk1, hk2]
                                        have hdumInfo2 : ∀ k, nvars ≤ k → k < nvars' → varInfo2 k = some (srt, true) := by
                                          intro k hk1 hk2
                                          simp [varInfo2, setDummyInfo, hk1, hk2]
                                        have hdumNoDep : nvars < nvars' → depNames = [] := by
                                          intro hlt
                                          have hne : (nvars == nvars') = false := beq_false_of_ne (Nat.ne_of_lt hlt)
                                          exact (hdepNo hne).1
                                        have hdepEmpty : depNames = [] → deps = ∅ := by
                                          intro hnil; rw [hnil] at hdepFold; exact (Option.some.inj hdepFold).symm
                                        obtain ⟨fCtx', aSigs', fMap', dVars', haddBs, hinvNext⟩ :=
                                          addGroupVars_refines_addBs bk false expectedArgs sName srt depNames deps formalMap
                                            hsSortIdx (fun _ _ => hdepFold) hdepEmpty (fun hc => Bool.noConfusion hc)
                                            varInfo2 argIdx argIdx' nvars nvars' hchkArgs2 hdumInfo2
                                            bns argIdx nvars vars vars' formalCtx argSigs formalMap dummyVars
                                            (Nat.le_refl _) haLe' haLeN (Nat.le_refl _) hnLe' hdumNoDep hinvVi2 hag
                                        have htypDer : Derives mm0Stage1Grammar "typ" (sName :: depNames)
                                            (.node "typ_deps" [.leaf "id_tok" sName, depTree]) :=
                                          Derives.node ⟨"typ_deps", "typ", [.tok "id_tok", .nt "ids"]⟩
                                            (by rw [stage1_prod_eq]; rfl) (sName :: depNames) [.leaf "id_tok" sName, depTree]
                                            (.tok "id_tok" sName (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                              (by simp [mm0Stage1Grammar, inSortUtf8, hsIdTok]) (di_nt_last hdepDer))
                                        have htypDec : decodeTyp (.node "typ_deps" [.leaf "id_tok" sName, depTree]) =
                                            some (sName, depNames) := by
                                          simp [decodeTyp, decodeLeaf, hdepDec]
                                        obtain ⟨hlenRec, hbvRec, grpToks', grpTree', groups', bout,
                                          hder', hdec', hvEq', hinj', hscRel', hscSub', hrest⟩ :=
                                          ih afterClose argIdx' nvars' false vars' varInfo2 []
                                            fCtx' aSigs' fMap' dVars' [] out
                                            (by omega) hvi2NoneHi hinvNext (hbvDp (hbvId (hbvBn (hbvOp hbv)))) h
                                        let rawBs := bns.map fun bn => (⟨bn.name, sName, false, depNames, bn.dummy⟩ : RawBinder)
                                        let grpToks1 := "(" :: (bns.flatMap ParsedBName.toTokens ++ ":" :: ((sName :: depNames) ++ [")"]))
                                        have hlex1 : ∀ toks, LexesTo afterClose toks → LexesTo bs (grpToks1 ++ toks) := by
                                          intro toks ht
                                          have hrpStr : bytesToRawString [0x29] = ")" := rfl
                                          rw [hrpStr] at hlexDp
                                          simpa only [grpToks1, List.cons_append, List.append_assoc, List.nil_append] using
                                            hlexOp _ (hlexBn _ (hlexId _ (hlexDp toks ht)))
                                        cases bk with
                                        | term =>
                                            obtain ⟨_, hallNd⟩ := hnotDef (by intro hc; cases hc)
                                            obtain ⟨bidsTree, hbidsDer, hbidsDec⟩ :=
                                              bns_to_bids_derives bns (fun bn hm => ⟨(hallNd bn hm).1, (hbnValid bn hm).2⟩)
                                            have hgbDer : Derives mm0Stage1Grammar "tbinder" grpToks1
                                                (.node "tbinder_regular" [bidsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]]) := by
                                              refine Derives.node ⟨"tbinder_regular", "tbinder",
                                                [.lit "(", .nt "bids", .lit ":", .nt "typ", .lit ")"]⟩
                                                (by rw [stage1_prod_eq]; rfl) grpToks1 _ ?_
                                              exact .lit "(" (.nt "bids" hbidsDer (.lit ":" (.nt "typ" htypDer (.lit ")" .nil))))
                                            have hgbDec : decodeTBinder (.node "tbinder_regular"
                                                [bidsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]]) =
                                                some (.vars rawBs) := by
                                              simp only [decodeTBinder, htypDec, hbidsDec, bind, Option.bind, pure,
                                                Option.some.injEq, RawGroup.vars.injEq, rawBs, List.map_map]
                                              refine List.map_congr_left fun bn hmem => ?_
                                              simp [Function.comp_apply, (hallNd bn hmem).1]
                                            obtain ⟨hhg, hrhy, hgo', hrest'⟩ := hrest
                                            obtain ⟨rs, rds, hretEq, aToks, aTree, arrow, extraBs, extraSigs, rsName,
                                              hader, hadec, haelab, hcat, hlenTot, hrsLu, hallSigs, halex⟩ := hrest'
                                            refine ⟨by omega, hbvRec, grpToks1 ++ grpToks',
                                              .node "tbinders_more" [.node "tbinder_regular" [bidsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]], grpTree'],
                                              .vars rawBs :: groups', bout,
                                              Derives.node ⟨"tbinders_more", "tbinders", [.nt "tbinder", .nt "tbinders"]⟩
                                                (by rw [stage1_prod_eq]; rfl) _ _ (.nt "tbinder" hgbDer (di_nt_last hder')),
                                              by simp only [decodeBindersOfKind] at hdec' ⊢; simp [decodeTBinders, hgbDec, hdec'],
                                              hvEq', hinj', hscRel', hscSub',
                                              hhg, hrhy,
                                              by unfold elabVarBinders.go; dsimp only [rawBs]; rw [show elabVarBinders.go.addBs false senv.sortIdx formalMap _ formalCtx argSigs formalMap dummyVars = some (fCtx', aSigs', fMap', dVars') from haddBs]; exact hgo',
                                              rs, rds, hretEq, aToks, aTree, arrow, extraBs, extraSigs, rsName,
                                              hader, hadec, haelab, hcat, hlenTot, hrsLu, hallSigs,
                                              fun toks ht => by
                                                simpa only [List.append_assoc] using hlex1 _ (halex toks ht)⟩
                                        | def_ =>
                                            obtain ⟨didsTree, hdidsDer, hdidsDec⟩ := bns_to_dummyIds_derives bns hbnValid
                                            have hgbDer : Derives mm0Stage1Grammar "dbinder" grpToks1
                                                (.node "dbinder_regular" [didsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]]) := by
                                              refine Derives.node ⟨"dbinder_regular", "dbinder",
                                                [.lit "(", .nt "dummy_ids", .lit ":", .nt "typ", .lit ")"]⟩
                                                (by rw [stage1_prod_eq]; rfl) grpToks1 _ ?_
                                              exact .lit "(" (.nt "dummy_ids" hdidsDer (.lit ":" (.nt "typ" htypDer (.lit ")" .nil))))
                                            have hgbDec : decodeDBinder (.node "dbinder_regular"
                                                [didsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]]) =
                                                some (.vars rawBs) := by
                                              simp [decodeDBinder, htypDec, hdidsDec, rawBs, List.map_map, Function.comp_def]
                                            obtain ⟨hhg, hrhy, hd1, hd2, hvr, rs, rds, hretEq,
                                              aToks, aTree, arrow, extraBs, extraSigs, rsName,
                                              hgo', hader, hadec, haelab, hcat, hlenTot, hrsLu, hallSigs, halex⟩ := hrest
                                            refine ⟨by omega, hbvRec, grpToks1 ++ grpToks',
                                              .node "dbinders_more" [.node "dbinder_regular" [didsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]], grpTree'],
                                              .vars rawBs :: groups', bout,
                                              Derives.node ⟨"dbinders_more", "dbinders", [.nt "dbinder", .nt "dbinders"]⟩
                                                (by rw [stage1_prod_eq]; rfl) _ _ (.nt "dbinder" hgbDer (di_nt_last hder')),
                                              by simp only [decodeBindersOfKind] at hdec' ⊢; simp [decodeDBinders, hgbDec, hdec'],
                                              hvEq', hinj', hscRel', hscSub',
                                              hhg, hrhy, hd1, hd2, hvr, rs, rds, hretEq,
                                              aToks, aTree, arrow, extraBs, extraSigs, rsName,
                                              by unfold elabVarBinders.go; dsimp only [rawBs]; rw [show elabVarBinders.go.addBs true senv.sortIdx formalMap _ formalCtx argSigs formalMap dummyVars = some (fCtx', aSigs', fMap', dVars') from haddBs]; exact hgo',
                                              hader, hadec, haelab, hcat, hlenTot, hrsLu, hallSigs,
                                              fun toks ht => by
                                                simpa only [List.append_assoc] using hlex1 _ (halex toks ht)⟩
                                        | thm =>
                                            obtain ⟨_, hallNd⟩ := hnotDef (by intro hc; cases hc)
                                            obtain ⟨bidsTree, hbidsDer, hbidsDec⟩ :=
                                              bns_to_bids_derives bns (fun bn hm => ⟨(hallNd bn hm).1, (hbnValid bn hm).2⟩)
                                            have hgbDer : Derives mm0Stage1Grammar "fbinder" grpToks1
                                                (.node "fbinder_regular" [bidsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]]) := by
                                              refine Derives.node ⟨"fbinder_regular", "fbinder",
                                                [.lit "(", .nt "bids", .lit ":", .nt "typ", .lit ")"]⟩
                                                (by rw [stage1_prod_eq]; rfl) grpToks1 _ ?_
                                              exact .lit "(" (.nt "bids" hbidsDer (.lit ":" (.nt "typ" htypDer (.lit ")" .nil))))
                                            have hgbDec : decodeFBinder (.node "fbinder_regular"
                                                [bidsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]]) =
                                                some (.vars rawBs) := by
                                              simp only [decodeFBinder, htypDec, hbidsDec, bind, Option.bind, pure,
                                                Option.some.injEq, RawGroup.vars.injEq, rawBs, List.map_map]
                                              refine List.map_congr_left fun bn hmem => ?_
                                              simp [Function.comp_apply, (hallNd bn hmem).1]
                                            obtain ⟨hgo', aToks, aTree, arrow, extraBs, arrowHyps, conclMath, allHypSes, conclSe,
                                              hader, hadec, haelab, hcat, hallHyps, hconcl, hrhypsOut, halex⟩ := hrest
                                            refine ⟨by omega, hbvRec, grpToks1 ++ grpToks',
                                              .node "fbinders_more" [.node "fbinder_regular" [bidsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]], grpTree'],
                                              .vars rawBs :: groups', bout,
                                              Derives.node ⟨"fbinders_more", "fbinders", [.nt "fbinder", .nt "fbinders"]⟩
                                                (by rw [stage1_prod_eq]; rfl) _ _ (.nt "fbinder" hgbDer (di_nt_last hder')),
                                              by simp only [decodeBindersOfKind] at hdec' ⊢; simp [decodeFBinders, hgbDec, hdec'],
                                              hvEq', hinj', hscRel', hscSub',
                                              by unfold elabVarBinders.go; dsimp only [rawBs]; rw [show elabVarBinders.go.addBs false senv.sortIdx formalMap _ formalCtx argSigs formalMap dummyVars = some (fCtx', aSigs', fMap', dVars') from haddBs]; exact hgo',
                                              aToks, aTree, arrow, extraBs, arrowHyps, conclMath, allHypSes, conclSe,
                                              hader, hadec, haelab, hcat, hallHyps, hconcl, hrhypsOut,
                                              fun toks ht => by
                                                simpa only [List.append_assoc] using hlex1 _ (halex toks ht)⟩
                  -- Branch 2: `{` (`curly = true`)
                  | true =>
                      have hopCh : chOuter 0x7B bs = some afterOpen := by
                        cases hlp : chOuter 0x28 bs with
                        | some r => rw [hlp] at hopenRes; simp at hopenRes
                        | none =>
                            rw [hlp] at hopenRes
                            cases hlc : chOuter 0x7B bs with
                            | none => rw [hlc] at hopenRes; cases hopenRes
                            | some r =>
                                rw [hlc] at hopenRes
                                simp only [Option.some.injEq, Prod.mk.injEq] at hopenRes
                                exact congrArg some hopenRes.2
                      obtain ⟨hlenOp, hbvOp, hlexOp⟩ := chOuter_spec (by decide : isSingleDelimByte 0x7B = true) hopCh
                      have hlcStr : bytesToRawString [0x7B] = "{" := rfl
                      rw [hlcStr] at hlexOp
                      cases isDol with
                      | true =>
                          simp only [↓reduceIte] at h
                          cases hhc : hypCheckBNames bk bns with
                          | false => simp [hhc] at h
                          | true =>
                              simp only [hhc, ↓reduceIte] at h
                              cases bk <;> simp at h
                      | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at h
                          cases hadHyp with
                          | true => simp at h
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte] at h
                              cases hag : addGroupVars bk true expectedArgs.length bns argIdx nvars vars with
                              | none => simp [hag] at h
                              | some agRes =>
                                  rcases agRes with ⟨argIdx', nvars', vars'⟩
                                  simp only [hag] at h
                                  split at h
                                  · cases h
                                  · next sName afterSort hid =>
                                    cases hslu : st.sortMap.lookup sName with
                                    | none => simp [hslu] at h
                                    | some srt =>
                                      simp only [hslu] at h
                                      split at h
                                      · cases h
                                      · next deps afterClose hdp =>
                                        cases hchk : checkGroupArgs argIdx argIdx' true srt deps expectedArgs varInfo with
                                        | none => simp [hchk] at h
                                        | some varInfo1 =>
                                        simp only [hchk] at h
                                        obtain ⟨hhNil, hrNil⟩ := hinv.noHypFalse rfl
                                        subst hhNil; subst hrNil
                                        obtain ⟨haLe', haLeN, hnLe', _, _, hnotDef⟩ :=
                                          addGroupVars_basic bk true expectedArgs.length bns argIdx nvars
                                            argIdx' nvars' vars vars' hinv.argLe (by rw [hinv.nvarsEq]; omega) hag
                                        obtain ⟨hlenId, hbvId, hsIdTok, hlexId⟩ := lexNamedIdent_spec hid
                                        have hsSortIdx : senv.sortIdx.lookup sName = some srt := by
                                          rw [← href.sortMapEq]; exact hslu
                                        have hmapTrue : ∀ (xs : List (String × Nat)) d v,
                                            xs.lookup d = some v →
                                            (xs.map fun (k, w) => (k, w, true)).lookup d = some (v, true) := by
                                          intro xs d v hlu
                                          induction xs with
                                          | nil => simp at hlu
                                          | cons p tl ihv =>
                                              rcases p with ⟨k, w⟩
                                              simp only [List.map_cons, List.lookup_cons] at hlu ⊢
                                              cases hdk : (d == k) with
                                              | true => simp only [hdk, Option.some.injEq] at hlu ⊢; subst hlu; rfl
                                              | false => simp only [hdk] at hlu ⊢; exact ihv hlu
                                        obtain ⟨hlenDp, hbvDp, depNames, depTree, hdepNo, hdepDer, hdepDec, _, hlexDp⟩ :=
                                          parseGrpDeps_spec 0x7D (by decide) false argIdx expectedArgs vars'
                                            (vars'.map fun (d, v) => (d, v, true))
                                            (fun d v hlu _ _ => hmapTrue vars' d v hlu)
                                            afterSort afterClose ∅ deps (by simpa using hdp)
                                        obtain ⟨hdepNil, hdepsEmpty⟩ := hdepNo rfl
                                        subst depNames; subst deps
                                        obtain ⟨_, hchkMatch, hvi1Eq⟩ := checkGroupArgs_spec true srt ∅ expectedArgs argIdx argIdx' varInfo varInfo1 hchk
                                        let varInfo2 := setDummyInfo nvars nvars' srt varInfo1
                                        have hvi2Old : ∀ k, k < argIdx → varInfo2 k = varInfo k := by
                                          intro k hk
                                          have hn1 : ¬ (nvars ≤ k) := by rw [hinv.nvarsEq]; have := hinv.argLe; omega
                                          have hn2 : ¬ (argIdx ≤ k) := by omega
                                          simp [varInfo2, setDummyInfo, hvi1Eq k, hn1, hn2]
                                        have hvi2OldDum : ∀ k, expectedArgs.length ≤ k → k < nvars → varInfo2 k = varInfo k := by
                                          intro k hk1 hk2
                                          have hn1 : ¬ (nvars ≤ k) := by omega
                                          have hn2 : ¬ (k < argIdx') := by omega
                                          simp [varInfo2, setDummyInfo, hvi1Eq k, hn1, hn2]
                                        have hvi2NoneHi : ∀ k, nvars' ≤ k → varInfo2 k = none := by
                                          intro k hk
                                          have hn1 : ¬ (k < nvars') := by omega
                                          have hn2 : ¬ (k < argIdx') := by rw [hinv.nvarsEq] at hnLe'; omega
                                          simp [varInfo2, setDummyInfo, hvi1Eq k, hn1, hn2, hviNoneHi k (by omega)]
                                        have hinvVi2 : BindersInv senv bk expectedArgs argIdx nvars false vars varInfo2 []
                                            formalCtx argSigs formalMap dummyVars [] :=
                                          { argLe := hinv.argLe, nvarsEq := hinv.nvarsEq, noDum := hinv.noDum
                                            formalCtxEq := hinv.formalCtxEq, argSigsLen := hinv.argSigsLen
                                            argSigsRel := fun i sn bnd hi => by
                                              have hilt : i < argIdx := by
                                                rw [← hinv.argSigsLen]
                                                by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
                                              obtain ⟨sid, h1, h2, h3⟩ := hinv.argSigsRel i sn bnd hi
                                              exact ⟨sid, h1, by rw [hvi2Old i hilt]; exact h2, h3⟩
                                            formalMapDom := hinv.formalMapDom, formalMapCov := hinv.formalMapCov
                                            formalMapMem := hinv.formalMapMem
                                            dummiesDom := fun j onm sn hj => by
                                              have hjlt : j < dummyVars.length := by
                                                by_contra hge; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
                                              obtain ⟨sid, h1, h2, h3⟩ := hinv.dummiesDom j onm sn hj
                                              exact ⟨sid, h1, by rw [hvi2OldDum (expectedArgs.length + j) (by omega) (by rw [hinv.nvarsEq]; omega)]; exact h2, h3⟩
                                            dummiesCov := hinv.dummiesCov, varsRange := hinv.varsRange
                                            varsInj := hinv.varsInj, hadHypEq := rfl
                                            noHyp := fun _ => ⟨rfl, rfl⟩, noHypFalse := fun _ => ⟨rfl, rfl⟩
                                            hypsRel := ⟨[], rfl, .nil⟩ }
                                        have hchkArgs2 : ∀ k, argIdx ≤ k → k < argIdx' →
                                            expectedArgs[k]? = some (.bound srt) ∧ varInfo2 k = some (srt, true) := by
                                          intro k hk1 hk2
                                          have hn1 : ¬ (nvars ≤ k) := by rw [hinv.nvarsEq]; omega
                                          refine ⟨hchkMatch k hk1 hk2, ?_⟩
                                          simp [varInfo2, setDummyInfo, hvi1Eq k, hn1, hk1, hk2]
                                        have hdumInfo2 : ∀ k, nvars ≤ k → k < nvars' → varInfo2 k = some (srt, true) := by
                                          intro k hk1 hk2
                                          simp [varInfo2, setDummyInfo, hk1, hk2]
                                        obtain ⟨fCtx', aSigs', fMap', dVars', haddBs, hinvNext⟩ :=
                                          addGroupVars_refines_addBs bk true expectedArgs sName srt [] ∅ formalMap
                                            hsSortIdx (fun hc _ => Bool.noConfusion hc) (fun _ => rfl) (fun _ => rfl)
                                            varInfo2 argIdx argIdx' nvars nvars' hchkArgs2 hdumInfo2
                                            bns argIdx nvars vars vars' formalCtx argSigs formalMap dummyVars
                                            (Nat.le_refl _) haLe' haLeN (Nat.le_refl _) hnLe' (fun _ => rfl) hinvVi2 hag
                                        have htypDer : Derives mm0Stage1Grammar "typ" [sName]
                                            (.node "typ_deps" [.leaf "id_tok" sName, depTree]) :=
                                          Derives.node ⟨"typ_deps", "typ", [.tok "id_tok", .nt "ids"]⟩
                                            (by rw [stage1_prod_eq]; rfl) [sName] [.leaf "id_tok" sName, depTree]
                                            (.tok "id_tok" sName (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                              (by simp [mm0Stage1Grammar, inSortUtf8, hsIdTok]) (di_nt_last hdepDer))
                                        have htypDec : decodeTyp (.node "typ_deps" [.leaf "id_tok" sName, depTree]) =
                                            some (sName, []) := by
                                          simp [decodeTyp, decodeLeaf, hdepDec]
                                        obtain ⟨hlenRec, hbvRec, grpToks', grpTree', groups', bout,
                                          hder', hdec', hvEq', hinj', hscRel', hscSub', hrest⟩ :=
                                          ih afterClose argIdx' nvars' false vars' varInfo2 []
                                            fCtx' aSigs' fMap' dVars' [] out
                                            (by omega) hvi2NoneHi hinvNext (hbvDp (hbvId (hbvBn (hbvOp hbv)))) h
                                        let rawBs := bns.map fun bn => (⟨bn.name, sName, true, [], bn.dummy⟩ : RawBinder)
                                        let grpToks1 := "{" :: (bns.flatMap ParsedBName.toTokens ++ [":", sName, "}"])
                                        have hlex1 : ∀ toks, LexesTo afterClose toks → LexesTo bs (grpToks1 ++ toks) := by
                                          intro toks ht
                                          have hrcStr : bytesToRawString [0x7D] = "}" := rfl
                                          rw [hrcStr] at hlexDp
                                          simpa only [grpToks1, List.cons_append, List.append_assoc, List.nil_append] using
                                            hlexOp _ (hlexBn _ (hlexId _ (hlexDp toks ht)))
                                        cases bk with
                                        | term =>
                                            obtain ⟨_, hallNd⟩ := hnotDef (by intro hc; cases hc)
                                            have hbnsIds : ∀ bn ∈ bns, bn.dummy = false ∧ ∃ s, bn.name = some s ∧ isIdTok s = true := by
                                              intro bn hm
                                              obtain ⟨hnd, hnm⟩ := hallNd bn hm
                                              obtain ⟨s, hs⟩ := hnm rfl
                                              exact ⟨hnd, s, hs, (hbnValid bn hm).2 s hs⟩
                                            obtain ⟨xs, idsTree, hfl, hmp, hidsDer, hidsDec⟩ := bns_to_ids_derives bns hbnsIds
                                            have hgbDer : Derives mm0Stage1Grammar "tbinder" grpToks1
                                                (.node "tbinder_bound" [idsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]]) := by
                                              refine Derives.node ⟨"tbinder_bound", "tbinder",
                                                [.lit "{", .nt "ids", .lit ":", .nt "typ", .lit "}"]⟩
                                                (by rw [stage1_prod_eq]; rfl) grpToks1 _ ?_
                                              simpa only [grpToks1, hfl, List.cons_append, List.nil_append] using
                                                DerivesItems.lit "{" (.nt "ids" hidsDer (.lit ":" (.nt "typ" htypDer (.lit "}" .nil))))
                                            have hgbDec : decodeTBinder (.node "tbinder_bound"
                                                [idsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]]) =
                                                some (.vars rawBs) := by
                                              simp only [decodeTBinder, htypDec, hidsDec, bind, Option.bind, pure,
                                                Option.some.injEq, RawGroup.vars.injEq, rawBs]
                                              have hxsMap : xs.map (fun x => (⟨some x, sName, true, [], false⟩ : RawBinder)) =
                                                  (xs.map some).map (fun o => (⟨o, sName, true, [], false⟩ : RawBinder)) := by
                                                rw [List.map_map]; rfl
                                              rw [hxsMap, ← hmp, List.map_map]
                                              refine List.map_congr_left fun bn hm => ?_
                                              simp [Function.comp_apply, (hallNd bn hm).1]
                                            obtain ⟨hhg, hrhy, hgo', hrest'⟩ := hrest
                                            obtain ⟨rs, rds, hretEq, aToks, aTree, arrow, extraBs, extraSigs, rsName,
                                              hader, hadec, haelab, hcat, hlenTot, hrsLu, hallSigs, halex⟩ := hrest'
                                            refine ⟨by omega, hbvRec, grpToks1 ++ grpToks',
                                              .node "tbinders_more" [.node "tbinder_bound" [idsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]], grpTree'],
                                              .vars rawBs :: groups', bout,
                                              Derives.node ⟨"tbinders_more", "tbinders", [.nt "tbinder", .nt "tbinders"]⟩
                                                (by rw [stage1_prod_eq]; rfl) _ _ (.nt "tbinder" hgbDer (di_nt_last hder')),
                                              by simp only [decodeBindersOfKind] at hdec' ⊢; simp [decodeTBinders, hgbDec, hdec'],
                                              hvEq', hinj', hscRel', hscSub',
                                              hhg, hrhy,
                                              by unfold elabVarBinders.go; dsimp only [rawBs]; rw [show elabVarBinders.go.addBs false senv.sortIdx formalMap _ formalCtx argSigs formalMap dummyVars = some (fCtx', aSigs', fMap', dVars') from haddBs]; exact hgo',
                                              rs, rds, hretEq, aToks, aTree, arrow, extraBs, extraSigs, rsName,
                                              hader, hadec, haelab, hcat, hlenTot, hrsLu, hallSigs,
                                              fun toks ht => by
                                                simpa only [List.append_assoc] using hlex1 _ (halex toks ht)⟩
                                        | def_ =>
                                            obtain ⟨didsTree, hdidsDer, hdidsDec⟩ := bns_to_dummyIds_derives bns hbnValid
                                            have hgbDer : Derives mm0Stage1Grammar "dbinder" grpToks1
                                                (.node "dbinder_bound" [didsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]]) := by
                                              refine Derives.node ⟨"dbinder_bound", "dbinder",
                                                [.lit "{", .nt "dummy_ids", .lit ":", .nt "typ", .lit "}"]⟩
                                                (by rw [stage1_prod_eq]; rfl) grpToks1 _ ?_
                                              exact .lit "{" (.nt "dummy_ids" hdidsDer (.lit ":" (.nt "typ" htypDer (.lit "}" .nil))))
                                            have hgbDec : decodeDBinder (.node "dbinder_bound"
                                                [didsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]]) =
                                                some (.vars rawBs) := by
                                              simp [decodeDBinder, htypDec, hdidsDec, rawBs, List.map_map, Function.comp_def]
                                            obtain ⟨hhg, hrhy, hd1, hd2, hvr, rs, rds, hretEq,
                                              aToks, aTree, arrow, extraBs, extraSigs, rsName,
                                              hgo', hader, hadec, haelab, hcat, hlenTot, hrsLu, hallSigs, halex⟩ := hrest
                                            refine ⟨by omega, hbvRec, grpToks1 ++ grpToks',
                                              .node "dbinders_more" [.node "dbinder_bound" [didsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]], grpTree'],
                                              .vars rawBs :: groups', bout,
                                              Derives.node ⟨"dbinders_more", "dbinders", [.nt "dbinder", .nt "dbinders"]⟩
                                                (by rw [stage1_prod_eq]; rfl) _ _ (.nt "dbinder" hgbDer (di_nt_last hder')),
                                              by simp only [decodeBindersOfKind] at hdec' ⊢; simp [decodeDBinders, hgbDec, hdec'],
                                              hvEq', hinj', hscRel', hscSub',
                                              hhg, hrhy, hd1, hd2, hvr, rs, rds, hretEq,
                                              aToks, aTree, arrow, extraBs, extraSigs, rsName,
                                              by unfold elabVarBinders.go; dsimp only [rawBs]; rw [show elabVarBinders.go.addBs true senv.sortIdx formalMap _ formalCtx argSigs formalMap dummyVars = some (fCtx', aSigs', fMap', dVars') from haddBs]; exact hgo',
                                              hader, hadec, haelab, hcat, hlenTot, hrsLu, hallSigs,
                                              fun toks ht => by
                                                simpa only [List.append_assoc] using hlex1 _ (halex toks ht)⟩
                                        | thm =>
                                            obtain ⟨_, hallNd⟩ := hnotDef (by intro hc; cases hc)
                                            have hbnsIds : ∀ bn ∈ bns, bn.dummy = false ∧ ∃ s, bn.name = some s ∧ isIdTok s = true := by
                                              intro bn hm
                                              obtain ⟨hnd, hnm⟩ := hallNd bn hm
                                              obtain ⟨s, hs⟩ := hnm rfl
                                              exact ⟨hnd, s, hs, (hbnValid bn hm).2 s hs⟩
                                            obtain ⟨xs, idsTree, hfl, hmp, hidsDer, hidsDec⟩ := bns_to_ids_derives bns hbnsIds
                                            have hgbDer : Derives mm0Stage1Grammar "fbinder" grpToks1
                                                (.node "fbinder_bound" [idsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]]) := by
                                              refine Derives.node ⟨"fbinder_bound", "fbinder",
                                                [.lit "{", .nt "ids", .lit ":", .nt "typ", .lit "}"]⟩
                                                (by rw [stage1_prod_eq]; rfl) grpToks1 _ ?_
                                              simpa only [grpToks1, hfl, List.cons_append, List.nil_append] using
                                                DerivesItems.lit "{" (.nt "ids" hidsDer (.lit ":" (.nt "typ" htypDer (.lit "}" .nil))))
                                            have hgbDec : decodeFBinder (.node "fbinder_bound"
                                                [idsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]]) =
                                                some (.vars rawBs) := by
                                              simp only [decodeFBinder, htypDec, hidsDec, bind, Option.bind, pure,
                                                Option.some.injEq, RawGroup.vars.injEq, rawBs]
                                              have hxsMap : xs.map (fun x => (⟨some x, sName, true, [], false⟩ : RawBinder)) =
                                                  (xs.map some).map (fun o => (⟨o, sName, true, [], false⟩ : RawBinder)) := by
                                                rw [List.map_map]; rfl
                                              rw [hxsMap, ← hmp, List.map_map]
                                              refine List.map_congr_left fun bn hm => ?_
                                              simp [Function.comp_apply, (hallNd bn hm).1]
                                            obtain ⟨hgo', aToks, aTree, arrow, extraBs, arrowHyps, conclMath, allHypSes, conclSe,
                                              hader, hadec, haelab, hcat, hallHyps, hconcl, hrhypsOut, halex⟩ := hrest
                                            refine ⟨by omega, hbvRec, grpToks1 ++ grpToks',
                                              .node "fbinders_more" [.node "fbinder_bound" [idsTree, .node "typ_deps" [.leaf "id_tok" sName, depTree]], grpTree'],
                                              .vars rawBs :: groups', bout,
                                              Derives.node ⟨"fbinders_more", "fbinders", [.nt "fbinder", .nt "fbinders"]⟩
                                                (by rw [stage1_prod_eq]; rfl) _ _ (.nt "fbinder" hgbDer (di_nt_last hder')),
                                              by simp only [decodeBindersOfKind] at hdec' ⊢; simp [decodeFBinders, hgbDec, hdec'],
                                              hvEq', hinj', hscRel', hscSub',
                                              by unfold elabVarBinders.go; dsimp only [rawBs]; rw [show elabVarBinders.go.addBs false senv.sortIdx formalMap _ formalCtx argSigs formalMap dummyVars = some (fCtx', aSigs', fMap', dVars') from haddBs]; exact hgo',
                                              aToks, aTree, arrow, extraBs, arrowHyps, conclMath, allHypSes, conclSe,
                                              hader, hadec, haelab, hcat, hallHyps, hconcl, hrhypsOut,
                                              fun toks ht => by
                                                simpa only [List.append_assoc] using hlex1 _ (halex toks ht)⟩

/-- **Top-level Binder + Arrow Soundness (`parseBinders_sound`):** any accepted `parseBinders`
produces Stage 1 binder/arrow trees and matching Stage 2 `elabVarBinders` + `elabTermArrow`/
`elabFormulaArrow` + `ElabFormulas`/`ElabFormula` witnesses. -/
theorem parseBinders_sound
    {senv : SpecDeclEnv} {st : SpecByteState}
    (href : SpecStateRefines senv st)
    (bk : BKind) (expectedArgs : List Binder) (expectedRet : Option (Nat × Finset Nat))
    {bs : List UInt8} {out : BinderOut}
    (hbv : BytesValid bs)
    (h : parseBinders st bk expectedArgs expectedRet bs = some out) :
    out.rest.length < bs.length ∧
    BytesValid out.rest ∧
    ∃ grpToks grpTree groups bout,
      Derives mm0Stage1Grammar (bkindNt bk) grpToks grpTree ∧
      decodeBindersOfKind bk grpTree = some groups ∧
      (∀ x, bout.varIdx.lookup x = out.vars.lookup x) ∧
      (∀ x1 x2 vid, out.vars.lookup x1 = some vid → out.vars.lookup x2 = some vid → x1 = x2) ∧
      (∀ x vid, out.vars.lookup x = some vid →
        ∃ vr s, bout.mathScope.find? (·.name == x) = some vr ∧
          senv.sortIdx.lookup vr.sort = some s ∧ out.varInfo vid = some (s, vr.bound)) ∧
      (∀ vr ∈ bout.mathScope, (out.vars.lookup vr.name).isSome = true) ∧
      match bk with
      | .term =>
          bout.hypGroups = [] ∧
          out.rhyps = [] ∧
          elabVarBinders false senv.sortIdx groups = some bout ∧
          ∃ rs rds, expectedRet = some (rs, rds) ∧
          ∃ arrowToks arrowTree arrow extraBs extraSigs rsName,
            Derives mm0Stage1Grammar "arrow" arrowToks arrowTree ∧
            decodeArrow arrowTree = some arrow ∧
            elabTermArrow senv.sortIdx
              (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
              arrow = some (extraBs, extraSigs, rs, rsName, rds) ∧
            bout.formalCtx ++ extraBs = expectedArgs ∧
            (bout.argSigs ++ extraSigs).length = expectedArgs.length ∧
            senv.sortIdx.lookup rsName = some rs ∧
            (∀ i, i < expectedArgs.length →
              ∃ sn sid bnd, (bout.argSigs ++ extraSigs)[i]? = some (sn, bnd) ∧
                senv.sortIdx.lookup sn = some sid ∧
                ((bnd = true ∧ expectedArgs[i]? = some (.bound sid)) ∨
                 (bnd = false ∧ ∃ ds, expectedArgs[i]? = some (.regular sid ds)))) ∧
            (∀ toks, LexesTo out.rest toks → LexesTo bs (grpToks ++ ":" :: (arrowToks ++ toks)))
      | .def_ =>
          bout.hypGroups = [] ∧
          out.rhyps = [] ∧
          (∀ k, expectedArgs.length ≤ k → k < out.nvars →
            ∃ sid, bout.dummySorts.lookup k = some sid ∧ out.varInfo k = some (sid, true)) ∧
          (∀ k, expectedArgs.length ≤ k → out.nvars ≤ k → out.varInfo k = none) ∧
          (∀ x v, out.vars.lookup x = some v → v < out.nvars) ∧
          ∃ rs rds, expectedRet = some (rs, rds) ∧
          ∃ arrowToks arrowTree arrow extraBs extraSigs rsName,
            elabVarBinders true senv.sortIdx groups (arrow.length - 1) = some bout ∧
            Derives mm0Stage1Grammar "arrow" arrowToks arrowTree ∧
            decodeArrow arrowTree = some arrow ∧
            elabTermArrow senv.sortIdx
              (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
              arrow = some (extraBs, extraSigs, rs, rsName, rds) ∧
            bout.formalCtx ++ extraBs = expectedArgs ∧
            (bout.argSigs ++ extraSigs).length = expectedArgs.length ∧
            senv.sortIdx.lookup rsName = some rs ∧
            (∀ i, i < expectedArgs.length →
              ∃ sn sid bnd, (bout.argSigs ++ extraSigs)[i]? = some (sn, bnd) ∧
                senv.sortIdx.lookup sn = some sid ∧
                ((bnd = true ∧ expectedArgs[i]? = some (.bound sid)) ∨
                 (bnd = false ∧ ∃ ds, expectedArgs[i]? = some (.regular sid ds)))) ∧
            (∀ toks, LexesTo out.rest toks → LexesTo bs (grpToks ++ ":" :: (arrowToks ++ toks)))
      | .thm =>
          elabVarBinders false senv.sortIdx groups = some bout ∧
          ∃ arrowToks arrowTree arrow extraBs arrowHyps conclMath,
          ∃ (allHypSes : List SExpr) (conclSe : SExpr),
            Derives mm0Stage1Grammar "farrow" arrowToks arrowTree ∧
            decodeFArrow arrowTree = some arrow ∧
            elabFormulaArrow senv.sortIdx
              (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
              (!bout.hypGroups.isEmpty) arrow = some (extraBs, arrowHyps, conclMath) ∧
            bout.formalCtx ++ extraBs = expectedArgs ∧
            ElabFormulas senv.mathEnv bout.mathScope (fun k => senv.termIdx.lookup k) (fun k => bout.varIdx.lookup k)
              (expandHypGroups bout.hypGroups ++ arrowHyps) (allHypSes.map SExpr.toPreterm) ∧
            (∃ conclE, ElabFormula senv.mathEnv bout.mathScope conclMath conclE ∧
              eexprToSExpr (fun k => senv.termIdx.lookup k) (fun k => bout.varIdx.lookup k) conclE = some conclSe) ∧
            out.rhyps = conclSe :: allHypSes.reverse ∧
            (∀ toks, LexesTo out.rest toks → LexesTo bs (grpToks ++ ":" :: (arrowToks ++ toks))) := by
  have hinv0 : BindersInv senv bk expectedArgs 0 expectedArgs.length false [] (fun _ => none) []
      [] [] [] [] [] :=
    { argLe := Nat.zero_le _
      nvarsEq := by simp
      noDum := fun _ => rfl
      formalCtxEq := rfl
      argSigsLen := rfl
      argSigsRel := fun _ _ _ h => by cases h
      formalMapDom := fun _ _ _ h => by cases h
      formalMapCov := fun _ _ h => by cases h
      formalMapMem := fun _ _ _ h => by cases h
      dummiesDom := fun _ _ _ h => by cases h
      dummiesCov := fun _ _ h => by cases h
      varsRange := fun _ _ h => by cases h
      varsInj := fun _ _ _ h => by cases h
      hadHypEq := rfl
      noHyp := fun _ => ⟨rfl, rfl⟩
      noHypFalse := fun _ => ⟨rfl, rfl⟩
      hypsRel := ⟨[], rfl, .nil⟩ }
  cases bk <;>
    exact parseBindersLoop_sound href _ expectedArgs expectedRet bs 0 expectedArgs.length false
      [] (fun _ => none) [] [] [] [] [] [] out (fun _ _ => rfl) hinv0 hbv h


end Mettapedia.Languages.MM0.SpecParserSoundness

end
