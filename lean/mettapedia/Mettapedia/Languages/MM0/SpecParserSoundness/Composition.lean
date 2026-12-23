module

public import Mettapedia.Languages.MM0.SpecParserSoundness.Statements
public import Mettapedia.Languages.MM0.Kernel.SpecificationChecking

public meta import Mettapedia.Languages.MM0.SpecParserSoundness.Statements
import all Mettapedia.Languages.MM0.SpecParserSoundness.Statements
public meta import Mettapedia.Languages.MM0.Kernel.SpecificationChecking
import all Mettapedia.Languages.MM0.Kernel.SpecificationChecking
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
# MM0 Specification Parser Soundness — Layer 6: End-to-End Composition & Controls

Closes Phase D.3 by composing `Statements.lean`'s per-statement soundness theorems with
`Kernel.SpecificationAdmission.verify?` and `SpecGrammarStage2.SpecFileMeaning` /
`specFileMeaning_unique`, yielding two closed end-to-end theorems with ZERO checker-decided
premises:

1. `specVerifyBytes?_sound`: direct lockstep verification of a raw `.mm0` byte stream against
   `List Kernel.ProofDeclaration`, producing `SpecFileMeaning bs entries`, uniqueness of `entries`,
   `Kernel.SpecificationAdmission.verify? entries decls = some theory`, `Runs`, `Theory.WellFormed`,
   and exact axiom payload preservation.
2. `specVerifyBytesUnify?_sound`: lockstep verification running `MM0Spec.module`'s exact
   `checkExpr` on MMB `List UnifyCmd` streams (`stepDefBytesUnify` / `stepThmBytesUnify`),
   bridged to `Formats.MMB.Statements.termDecl` / `theoremDecl`, `SpecFileMeaning`, and
   `Kernel.SpecificationAdmission.verify?`.

Section 6 provides kernel-checked positive and negative controls covering whole-file raw-byte
verification, MMB unify-stream checking, D.0 secondary-parsing tightenings, D.3a binder
tightenings, and Stage 0/1/2 rejection cases.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.SpecParserSoundness

open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Kernel.SpecificationAdmission
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.SpecGrammarStage1
open Mettapedia.Languages.MM0.SpecGrammarStage2
open Mettapedia.Languages.MM0.RuleModuleSpecSoundness
open Mettapedia.GSLT.Readers.MM0

/-! ## Section 5c: Whole-File Lockstep Verifiers & Closed Phase D.3 Soundness Theorems -/

/-- One lockstep declaration check pairing `MM0Spec.module`'s byte-level parser with
`Kernel.Theory.step?`. Local auxiliary declarations (`isLocal = true`) consume no `.mm0` bytes
and only advance `thy`; public declarations consume the next logical declaration from `st`. -/
def specStepDeclBytes? (st : SpecByteState) (thy : Theory) (decl : ProofDeclaration) :
    Option (SpecByteState × Theory) :=
  if decl.isLocal then
    if ProofDeclaration.auxiliary decl.admission then
      (Theory.step? thy decl.admission).map (st, ·)
    else none
  else
    match decl.admission with
    | .sort idx info => do
        let st' ← stepSortBytes st idx info
        let thy' ← Theory.step? thy (.sort idx info)
        some (st', thy')
    | .term idx tdecl => do
        let st' ← stepTermBytes st idx tdecl
        let thy' ← Theory.step? thy (.term idx tdecl)
        some (st', thy')
    | .definition idx tdecl body => do
        let st' ← stepDefBytes st idx tdecl body
        let thy' ← Theory.step? thy (.definition idx tdecl body)
        some (st', thy')
    | .axiomDecl idx thdecl => do
        let st' ← stepThmBytes st idx true thdecl
        let thy' ← Theory.step? thy (.axiomDecl idx thdecl)
        some (st', thy')
    | .theoremDecl idx thdecl dummies proof => do
        let st' ← stepThmBytes st idx false thdecl
        let thy' ← Theory.step? thy (.theoremDecl idx thdecl dummies proof)
        some (st', thy')

/-- Sequential lockstep execution of `specStepDeclBytes?` across a list of proof declarations. -/
def specRunDeclsBytes? (st : SpecByteState) (thy : Theory) :
    List ProofDeclaration → Option (SpecByteState × Theory)
  | [] => some (st, thy)
  | d :: rest => do
      let (st', thy') ← specStepDeclBytes? st thy d
      specRunDeclsBytes? st' thy' rest

/-- Complete executable `.mm0` byte-stream + kernel proof-declaration verifier
(`spec.init` → `spec.step-{sort,term,thm}` + `Theory.step?` → `spec.step-finish`). -/
def specVerifyBytes? (bs : List UInt8) (decls : List ProofDeclaration) : Option Theory := do
  let (stEnd, thyEnd) ← specRunDeclsBytes? (SpecByteState.init bs) {} decls
  let _ ← stepFinishBytes stEnd
  some thyEnd

/-- The byte parser's half of `specStepDeclBytes?`: a public declaration is read from `st`; a local
auxiliary one consumes no bytes. -/
def parseDecl? (st : SpecByteState) (decl : ProofDeclaration) : Option SpecByteState :=
  if decl.isLocal then
    if ProofDeclaration.auxiliary decl.admission then some st else none
  else
    match decl.admission with
    | .sort idx info => stepSortBytes st idx info
    | .term idx tdecl => stepTermBytes st idx tdecl
    | .definition idx tdecl body => stepDefBytes st idx tdecl body
    | .axiomDecl idx thdecl => stepThmBytes st idx true thdecl
    | .theoremDecl idx thdecl _ _ => stepThmBytes st idx false thdecl

/-- The parser and the kernel never read each other's state, so a lockstep run is the parser's run
over the declarations, paired with their admission. -/
theorem specVerifyBytes?_eq (bs : List UInt8) (decls : List ProofDeclaration) :
    specVerifyBytes? bs decls = (do
      let st ← decls.foldlM parseDecl? (SpecByteState.init bs)
      let _ ← stepFinishBytes st
      Theory.run? {} (decls.map ProofDeclaration.admission)) := by
  have hstep (st thy) (d : ProofDeclaration) : specStepDeclBytes? st thy d = (do
      let st' ← parseDecl? st d
      let thy' ← Theory.step? thy d.admission
      some (st', thy')) := by
    rcases d with ⟨adm, _ | _⟩
    · cases adm <;> rfl
    · simp only [specStepDeclBytes?, parseDecl?, ite_eq_left]
      split <;> simp [Option.map_eq_bind]
  have hrun (ds : List ProofDeclaration) (st thy) : specRunDeclsBytes? st thy ds = (do
      let st' ← ds.foldlM parseDecl? st
      let thy' ← Theory.run? thy (ds.map ProofDeclaration.admission)
      some (st', thy')) := by
    induction ds generalizing st thy with
    | nil => rfl
    | cons d ds ih =>
      simp only [specRunDeclsBytes?, List.foldlM_cons, List.map_cons, Theory.run?, hstep, ih]
      cases parseDecl? st d <;> cases Theory.step? thy d.admission <;> simp
  simp only [specVerifyBytes?, hrun, Option.bind_eq_bind, Option.bind_assoc, Option.bind_some]
  congr 1; funext st
  cases stepFinishBytes st <;> simp

private theorem specRunDeclsBytes?_sound :
    ∀ (decls : List ProofDeclaration) (senv : SpecDeclEnv) (st stEnd stFin : SpecByteState)
      (thy thyEnd : Theory),
      SpecStateRefines senv st →
      specRunDeclsBytes? st thy decls = some (stEnd, thyEnd) →
      stepFinishBytes stEnd = some stFin →
      ∃ entries,
        SpecSuffixMeaning senv st.rest entries ∧
        Kernel.SpecificationAdmission.Runs ⟨thy, entries⟩ decls ⟨thyEnd, []⟩ := by
  intro decls
  induction decls with
  | nil =>
      intro senv st stEnd stFin thy thyEnd href hrun hfin
      simp only [specRunDeclsBytes?, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨[], stepFinishBytes_sound href hfin, .nil ⟨thy, []⟩⟩
  | cons d rest ih =>
      intro senv st stEnd stFin thy thyEnd href hrun hfin
      unfold specRunDeclsBytes? at hrun
      simp only [bind, Option.bind] at hrun
      cases hst : specStepDeclBytes? st thy d with
      | none => simp [hst] at hrun
      | some p =>
          rcases p with ⟨st', thy'⟩
          simp only [hst] at hrun
          rcases d with ⟨adm, isLoc⟩
          unfold specStepDeclBytes? at hst
          cases isLoc with
          | true =>
              simp only [↓reduceIte] at hst
              by_cases haux : ProofDeclaration.auxiliary adm = true
              · simp only [haux, ↓reduceIte] at hst
                cases hth : Theory.step? thy adm with
                | none => simp [hth] at hst
                | some t1 =>
                    simp only [hth, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
                    rcases hst with ⟨rfl, rfl⟩
                    obtain ⟨entries, hsm, hruns⟩ := ih senv st stEnd stFin t1 thyEnd href hrun hfin
                    exact ⟨entries, hsm,
                      .cons (.auxiliary ((ProofDeclaration.auxiliary_iff adm).mp haux)
                        ((Theory.step_eq_some_iff thy t1 adm).mp hth)) hruns⟩
              · simp [haux] at hst
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hst
              cases adm with
              | sort idx info =>
                  cases hs : stepSortBytes st idx info with
                  | none => simp [hs] at hst
                  | some st1 =>
                      simp only [hs] at hst
                      cases hth : Theory.step? thy (.sort idx info) with
                      | none => simp [hth] at hst
                      | some t1 =>
                          simp only [hth, Option.some.injEq, Prod.mk.injEq] at hst
                          rcases hst with ⟨rfl, rfl⟩
                          obtain ⟨senv', _, href', hcont⟩ := stepSortBytes_sound href hs
                          obtain ⟨entries, hsm', hruns⟩ := ih senv' st1 stEnd stFin t1 thyEnd href' hrun hfin
                          exact ⟨.sort idx info :: entries, hcont entries hsm',
                            .cons (.publicDecl (.sort idx info)
                              ((Theory.step_eq_some_iff thy t1 (.sort idx info)).mp hth)) hruns⟩
              | term idx tdecl =>
                  cases hs : stepTermBytes st idx tdecl with
                  | none => simp [hs] at hst
                  | some st1 =>
                      simp only [hs] at hst
                      cases hth : Theory.step? thy (.term idx tdecl) with
                      | none => simp [hth] at hst
                      | some t1 =>
                          simp only [hth, Option.some.injEq, Prod.mk.injEq] at hst
                          rcases hst with ⟨rfl, rfl⟩
                          obtain ⟨senv', _, href', hcont⟩ := stepTermBytes_sound href hs
                          obtain ⟨entries, hsm', hruns⟩ := ih senv' st1 stEnd stFin t1 thyEnd href' hrun hfin
                          exact ⟨.term idx tdecl :: entries, hcont entries hsm',
                            .cons (.publicDecl (.term idx tdecl)
                              ((Theory.step_eq_some_iff thy t1 (.term idx tdecl)).mp hth)) hruns⟩
              | definition idx tdecl body =>
                  cases hs : stepDefBytes st idx tdecl body with
                  | none => simp [hs] at hst
                  | some st1 =>
                      simp only [hs] at hst
                      cases hth : Theory.step? thy (.definition idx tdecl body) with
                      | none => simp [hth] at hst
                      | some t1 =>
                          simp only [hth, Option.some.injEq, Prod.mk.injEq] at hst
                          rcases hst with ⟨rfl, rfl⟩
                          obtain ⟨senv', optBody, hmatch, _, href', hcont⟩ := stepDefBytes_sound href hs
                          obtain ⟨entries, hsm', hruns⟩ := ih senv' st1 stEnd stFin t1 thyEnd href' hrun hfin
                          exact ⟨.definition idx tdecl optBody :: entries, hcont entries hsm',
                            .cons (.publicDecl (.definition idx tdecl optBody body hmatch)
                              ((Theory.step_eq_some_iff thy t1 (.definition idx tdecl body)).mp hth)) hruns⟩
              | axiomDecl idx thdecl =>
                  cases hs : stepThmBytes st idx true thdecl with
                  | none => simp [hs] at hst
                  | some st1 =>
                      simp only [hs] at hst
                      cases hth : Theory.step? thy (.axiomDecl idx thdecl) with
                      | none => simp [hth] at hst
                      | some t1 =>
                          simp only [hth, Option.some.injEq, Prod.mk.injEq] at hst
                          rcases hst with ⟨rfl, rfl⟩
                          obtain ⟨senv', _, href', hcont⟩ := stepThmBytes_sound href hs
                          obtain ⟨entries, hsm', hruns⟩ := ih senv' st1 stEnd stFin t1 thyEnd href' hrun hfin
                          exact ⟨.axiomDecl idx thdecl :: entries, hcont entries hsm',
                            .cons (.publicDecl (.axiomDecl idx thdecl)
                              ((Theory.step_eq_some_iff thy t1 (.axiomDecl idx thdecl)).mp hth)) hruns⟩
              | theoremDecl idx thdecl dummies proof =>
                  cases hs : stepThmBytes st idx false thdecl with
                  | none => simp [hs] at hst
                  | some st1 =>
                      simp only [hs] at hst
                      cases hth : Theory.step? thy (.theoremDecl idx thdecl dummies proof) with
                      | none => simp [hth] at hst
                      | some t1 =>
                          simp only [hth, Option.some.injEq, Prod.mk.injEq] at hst
                          rcases hst with ⟨rfl, rfl⟩
                          obtain ⟨senv', _, href', hcont⟩ := stepThmBytes_sound href hs
                          obtain ⟨entries, hsm', hruns⟩ := ih senv' st1 stEnd stFin t1 thyEnd href' hrun hfin
                          exact ⟨.theoremDecl idx thdecl :: entries, hcont entries hsm',
                            .cons (.publicDecl (.theoremDecl idx thdecl dummies proof)
                              ((Theory.step_eq_some_iff thy t1 (.theoremDecl idx thdecl dummies proof)).mp hth)) hruns⟩

/-- **Closed End-to-End Phase D.3 Soundness Theorem (`specVerifyBytes?_sound`):**
ZERO premises decided by the checker itself. Any `.mm0` raw byte stream `bs` and proof
declaration sequence `decls` accepted by `specVerifyBytes?` determines a unique declarative
specification `entries` (`SpecFileMeaning bs entries`), passes `Kernel.SpecificationAdmission.verify?`,
yields a well-formed `Kernel.Theory`, and preserves exact axiom payloads and multiplicity. -/
theorem specVerifyBytes?_sound
    {bs : List UInt8} {decls : List ProofDeclaration} {theory : Theory}
    (h : specVerifyBytes? bs decls = some theory) :
    ∃ entries,
      SpecFileMeaning bs entries ∧
      (∀ entries', SpecFileMeaning bs entries' → entries' = entries) ∧
      Kernel.SpecificationAdmission.verify? entries decls = some theory ∧
      Kernel.SpecificationAdmission.Runs ⟨{}, entries⟩ decls ⟨theory, []⟩ ∧
      Kernel.Theory.WellFormed theory ∧
      Kernel.SpecificationAdmission.declarationAxioms decls =
        Kernel.SpecificationAdmission.specificationAxioms entries := by
  unfold specVerifyBytes? at h
  simp only [bind, Option.bind] at h
  cases hrun : specRunDeclsBytes? (SpecByteState.init bs) {} decls with
  | none => simp [hrun] at h
  | some p =>
      rcases p with ⟨stEnd, thyEnd⟩
      simp only [hrun] at h
      cases hfin : stepFinishBytes stEnd with
      | none => simp [hfin] at h
      | some stFin =>
          simp only [hfin, Option.some.injEq] at h
          subst thyEnd
          obtain ⟨entries, hsm, hruns⟩ :=
            specRunDeclsBytes?_sound decls SpecDeclEnv.empty (SpecByteState.init bs) stEnd stFin
              {} theory (specStateRefines_init bs) hrun hfin
          have hmeaning : SpecFileMeaning bs entries := specFileMeaning_of_suffix hsm
          have hver : Kernel.SpecificationAdmission.verify? entries decls = some theory :=
            (verify_eq_some_iff entries decls theory).mpr hruns
          exact ⟨entries, hmeaning, fun _ h' => specFileMeaning_unique h' hmeaning,
            hver, hruns, verified_wellFormed hver, verified_axioms_exact hver⟩

/-! ### Section 5c-2: MMB Unify-Stream Lockstep Verifier (`specVerifyBytesUnify?`) -/

/-- A declaration command carrying raw MMB entries (`TermEntry` / `ThmEntry`) whose unify streams
are verified by `MM0Spec.module`'s `checkExpr` (`stepDefBytesUnify` / `stepThmBytesUnify`). -/
inductive UnifyProofCmd where
  | sort (idx : Nat) (info : SortInfo)
  | term (idx : Nat) (entry : TermEntry)
  | def_ (idx : Nat) (entry : TermEntry) (isLocal : Bool := false)
  | axiomDecl (idx : Nat) (entry : ThmEntry)
  | theoremDecl (idx : Nat) (entry : ThmEntry) (dummies : List Nat) (proof : ProofWitness)
      (isLocal : Bool := false)

/-- One lockstep unify-stream declaration check, returning both the updated state and the
decoded `Kernel.ProofDeclaration`. -/
def specStepUnifyCmd? (terms : List TermEntry) (st : SpecByteState) (thy : Theory)
    (cmd : UnifyProofCmd) : Option (SpecByteState × Theory × ProofDeclaration) :=
  match cmd with
  | .sort idx info => do
      let st' ← stepSortBytes st idx info
      let thy' ← Theory.step? thy (.sort idx info)
      some (st', thy', ⟨.sort idx info, false⟩)
  | .term idx entry => do
      if entry.value.isSome then none
      let (tdecl, _) ← Statements.termDecl terms entry
      if Statements.arityOf terms idx != some tdecl.arguments.length then none
      let st' ← stepTermBytes st idx tdecl
      let thy' ← Theory.step? thy (.term idx tdecl)
      some (st', thy', ⟨.term idx tdecl, false⟩)
  | .def_ idx entry isLocal => do
      let ucmds ← entry.value
      let (tdecl, optBody) ← Statements.termDecl terms entry
      let body ← optBody
      if isLocal then
        let thy' ← Theory.step? thy (.definition idx tdecl body)
        some (st, thy', ⟨.definition idx tdecl body, true⟩)
      else
        if Statements.arityOf terms idx != some tdecl.arguments.length then none
        let st' ← stepDefBytesUnify st idx tdecl ucmds
        let thy' ← Theory.step? thy (.definition idx tdecl body)
        some (st', thy', ⟨.definition idx tdecl body, false⟩)
  | .axiomDecl idx entry => do
      let st' ← stepThmBytesUnify st idx true (Statements.context entry.args) entry.unify
      let thdecl ← Statements.theoremDecl terms entry
      let thy' ← Theory.step? thy (.axiomDecl idx thdecl)
      some (st', thy', ⟨.axiomDecl idx thdecl, false⟩)
  | .theoremDecl idx entry dummies proof isLocal => do
      let thdecl ← Statements.theoremDecl terms entry
      if isLocal then
        let thy' ← Theory.step? thy (.theoremDecl idx thdecl dummies proof)
        some (st, thy', ⟨.theoremDecl idx thdecl dummies proof, true⟩)
      else
        let st' ← stepThmBytesUnify st idx false (Statements.context entry.args) entry.unify
        let thy' ← Theory.step? thy (.theoremDecl idx thdecl dummies proof)
        some (st', thy', ⟨.theoremDecl idx thdecl dummies proof, false⟩)

/-- Sequential execution of `specStepUnifyCmd?`, collecting the decoded `List ProofDeclaration`. -/
def specRunUnifyCmds? (terms : List TermEntry) (st : SpecByteState) (thy : Theory) :
    List UnifyProofCmd → Option (SpecByteState × Theory × List ProofDeclaration)
  | [] => some (st, thy, [])
  | cmd :: rest => do
      let (st', thy', decl) ← specStepUnifyCmd? terms st thy cmd
      let (stEnd, thyEnd, decls) ← specRunUnifyCmds? terms st' thy' rest
      some (stEnd, thyEnd, decl :: decls)

/-- Complete executable `.mm0` raw-byte + MMB unify-stream verifier running `MM0Spec.module`'s
`checkExpr` on every `def`, `axiom`, and `theorem` unify stream. -/
def specVerifyBytesUnify? (bs : List UInt8) (terms : List TermEntry) (cmds : List UnifyProofCmd) :
    Option (Theory × List ProofDeclaration) := do
  let (stEnd, thyEnd, decls) ← specRunUnifyCmds? terms (SpecByteState.init bs) {} cmds
  let _ ← stepFinishBytes stEnd
  some (thyEnd, decls)

private theorem lexNewTok_termSig {st st' : SpecByteState} {tok : Nat}
    (h : lexNewTok st = some (tok, st')) (tid : Nat) : st'.termSig tid = st.termSig tid := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hEq, _⟩ := lexNewTok_spec h
  have hst' : st' = (internTok _ _).2 := congrArg Prod.snd hEq
  rw [hst']; unfold internTok; split <;> rfl

private theorem tokSetPrec_termSig {st st' : SpecByteState} {tok pv : Nat}
    (h : tokSetPrec tok pv st = some st') (tid : Nat) : st'.termSig tid = st.termSig tid := by
  unfold tokSetPrec at h
  cases htk : st.tokens[tok]? with
  | none => simp [htk] at h
  | some tk =>
      simp only [htk] at h
      cases hpr : tk.prec with
      | none => rw [hpr] at h; simp only [Option.some.injEq] at h; subst h; rfl
      | some oldp =>
          rw [hpr] at h; dsimp only at h
          split at h
          · simp only [Option.some.injEq] at h; subst h; rfl
          · cases h

private theorem tokSetPrec_rest {st st' : SpecByteState} {tok pv : Nat}
    (h : tokSetPrec tok pv st = some st') : st'.rest = st.rest := by
  unfold tokSetPrec at h
  cases htk : st.tokens[tok]? with
  | none => simp [htk] at h
  | some tk =>
      simp only [htk] at h
      cases hpr : tk.prec with
      | none => rw [hpr] at h; simp only [Option.some.injEq] at h; subst h; rfl
      | some oldp =>
          rw [hpr] at h; dsimp only at h
          split at h
          · simp only [Option.some.injEq] at h; subst h; rfl
          · cases h

private theorem insertPrecAssoc_termSig {st st' : SpecByteState} {pv : Nat} {r : Bool}
    (h : insertPrecAssoc pv r st = some st') (tid : Nat) : st'.termSig tid = st.termSig tid := by
  unfold insertPrecAssoc at h
  cases hi : insertPrecAssocList st.precAssoc pv r with
  | none => simp [hi] at h
  | some _ => simp [hi] at h; subst st'; rfl

private theorem stmtDelimiter_termSig {st st' : SpecByteState}
    (h : stmtDelimiter st = some st') (tid : Nat) : st'.termSig tid = st.termSig tid := by
  unfold stmtDelimiter at h
  split at h; swap; · cases h
  simp (config := { zetaHave := true }) only at h
  split at h; · cases h
  split at h
  · split at h; · cases h
    simp only [Option.some.injEq] at h; subst h; rfl
  · split at h; · cases h
    split at h; · cases h
    simp only [Option.some.injEq] at h; subst h; rfl
  · cases h

private theorem stmtSimpleNota_termSig {k : SimpleNotaKind} {st st' : SpecByteState}
    (h : stmtSimpleNota k st = some st') (tid : Nat) : st'.termSig tid = st.termSig tid := by
  unfold stmtSimpleNota at h; simp (config := { zetaHave := true }) only [bind, Option.bind] at h
  cases h2 : lexNamedIdent st.rest with | none => simp [h2] at h | some p1 =>
    rcases p1 with ⟨fn, r1⟩; simp only [h2] at h
    cases h3 : st.termMap.lookup fn with | none => simp [h3] at h | some t0 =>
      simp only [h3] at h
      cases h4 : chOuter 0x3A r1 with | none => simp [h4] at h | some r2 =>
        simp only [h4] at h
        cases h5 : lexNewTok { st with rest := r2 } with | none => simp [h5] at h | some p2 =>
          rcases p2 with ⟨tok, aA⟩; simp only [h5] at h
          have hA := lexNewTok_termSig h5 tid
          rcases h6 : lexKw aA.rest with ⟨kw, r3⟩; simp only [h6] at h
          split at h; · cases h
          cases h7 : lexPrec r3 with | none => simp [h7] at h | some p3 =>
            rcases p3 with ⟨pv, r4⟩; simp only [h7] at h
            cases h8 : tokSetPrec tok pv { aA with rest := r4 } with | none => simp [h8] at h | some aB =>
              simp only [h8] at h
              have hB := tokSetPrec_termSig h8 tid
              cases h9 : aB.termSig t0 with | none => simp [h9] at h | some d0 =>
                simp only [h9] at h
                cases h10 : aB.tokens[tok]? with | none => simp [h10] at h | some tk =>
                  simp (config := { zetaHave := true }) only [h10] at h
                  cases k with
                  | prefix_ =>
                      dsimp only at h; split at h; · cases h
                      split at h
                      · cases hip : insertPrecAssoc pv true _ with
                        | none => rw [hip] at h; cases h
                        | some aC =>
                            rw [hip] at h; dsimp only at h
                            cases hsemi : chOuter 0x3B aC.rest with
                            | none => rw [hsemi] at h; cases h
                            | some _ => rw [hsemi] at h; simp only [Option.some.injEq] at h; subst h; exact (insertPrecAssoc_termSig hip tid).trans (hB.trans hA)
                      · cases hsemi : chOuter 0x3B aB.rest with
                        | none => rw [hsemi] at h; cases h
                        | some _ => rw [hsemi] at h; simp only [Option.some.injEq] at h; subst h; exact hB.trans hA
                  | infixl_ | infixr_ =>
                      dsimp only at h; split at h; · cases h
                      cases hip : insertPrecAssoc pv _ _ with
                      | none => rw [hip] at h; cases h
                      | some aC =>
                          rw [hip] at h; dsimp only at h
                          cases hsemi : chOuter 0x3B aC.rest with
                          | none => rw [hsemi] at h; cases h
                          | some _ => rw [hsemi] at h; simp only [Option.some.injEq] at h; subst h; exact (insertPrecAssoc_termSig hip tid).trans (hB.trans hA)

private theorem stmtGenNotaLoop_termSig {headTok nvars : Nat} {vars : List (String × Nat)}
    {rl0 rl : List SpecNLit} {pd0 pd : Option Nat} {us0 us : List Nat}
    {st st' : SpecByteState}
    (h : stmtGenNotaLoop headTok nvars vars rl0 pd0 us0 st = some (rl, pd, us, st')) (tid : Nat) :
    st'.termSig tid = st.termSig tid := by
  suffices ∀ (M : Nat) (rl0 : List SpecNLit) (pd0 : Option Nat) (us0 : List Nat) (x0 : SpecByteState),
      x0.rest.length ≤ M →
      stmtGenNotaLoop headTok nvars vars rl0 pd0 us0 x0 = some (rl, pd, us, st') →
      st'.termSig tid = x0.termSig tid from
    this st.rest.length rl0 pd0 us0 st (Nat.le_refl _) h
  intro M
  induction M with
  | zero =>
      intro rl0 pd0 us0 x0 hM hl
      unfold stmtGenNotaLoop at hl
      cases hc0 : chOuter 0x3B x0.rest with
      | some rS => rw [hc0] at hl; simp only [Option.some.injEq, Prod.mk.injEq] at hl; rcases hl with ⟨_, _, _, rfl⟩; rfl
      | none =>
          rw [hc0] at hl; dsimp only at hl
          cases hc1 : chOuter 0x28 x0.rest with
          | some _ => have := (chOuter_spec (by decide : isSingleDelimByte 0x28 = true) hc1).1; omega
          | none =>
              rw [hc1] at hl; dsimp only at hl
              cases hc2 : lexNamedIdent x0.rest with
              | none => rw [hc2] at hl; cases hl
              | some _ => have := (lexNamedIdent_spec hc2).1; omega
  | succ M ihM =>
      intro rl0 pd0 us0 x0 hM hl
      unfold stmtGenNotaLoop at hl
      cases hc0 : chOuter 0x3B x0.rest with
      | some rS => rw [hc0] at hl; simp only [Option.some.injEq, Prod.mk.injEq] at hl; rcases hl with ⟨_, _, _, rfl⟩; rfl
      | none =>
          rw [hc0] at hl; dsimp only at hl
          cases hc1 : chOuter 0x28 x0.rest with
          | some rL =>
              rw [hc1] at hl; dsimp only at hl
              cases hn : lexNewTok { x0 with rest := rL } with
              | none => rw [hn] at hl; cases hl
              | some pN =>
                  rcases pN with ⟨c, x1⟩; rw [hn] at hl; dsimp only at hl
                  have hx1 := lexNewTok_termSig hn tid
                  cases hco : chOuter 0x3A x1.rest with
                  | none => rw [hco] at hl; cases hl
                  | some rC =>
                      rw [hco] at hl; dsimp only at hl
                      cases hpr : lexPrec rC with
                      | none => rw [hpr] at hl; cases hl
                      | some pP =>
                          rcases pP with ⟨qv, rP⟩; rw [hpr] at hl; dsimp only at hl
                          cases hrp : chOuter 0x29 rP with
                          | none => rw [hrp] at hl; cases hl
                          | some rR =>
                              rw [hrp] at hl; dsimp only at hl
                              cases hsp' : tokSetPrec c qv { x1 with rest := rR } with
                              | none => rw [hsp'] at hl; cases hl
                              | some x2 =>
                                  rw [hsp'] at hl; dsimp only at hl
                                  have hx2 := tokSetPrec_termSig hsp' tid
                                  have hx2r := tokSetPrec_rest hsp'
                                  dsimp only at hx2r
                                  have hl1 := (chOuter_spec (by decide : isSingleDelimByte 0x28 = true) hc1).1
                                  obtain ⟨_, _, _, _, _, _, _, hl2, _⟩ := lexNewTok_spec hn
                                  dsimp only at hl2
                                  have hl3 := (chOuter_spec (by decide : isSingleDelimByte 0x3A = true) hco).1
                                  have hl4 := (lexPrec_spec hpr).1
                                  have hl5 := (chOuter_spec (by decide : isSingleDelimByte 0x29 = true) hrp).1
                                  cases pd0 with
                                  | none =>
                                      exact (ihM _ none us0 x2 (by rw [hx2r]; omega) hl).trans (hx2.trans hx1)
                                  | some _ =>
                                      dsimp only at hl
                                      split at hl; swap; · cases hl
                                      split at hl; · cases hl
                                      cases htkc : x2.tokens[c]? with
                                      | none => rw [htkc] at hl; cases hl
                                      | some _ =>
                                          rw [htkc] at hl; dsimp only at hl; split at hl; · cases hl
                                          exact (ihM _ none us0 _ (by dsimp only; rw [hx2r]; omega) hl).trans (hx2.trans hx1)
          | none =>
              rw [hc1] at hl; dsimp only at hl
              cases hc2 : lexNamedIdent x0.rest with
              | none => rw [hc2] at hl; cases hl
              | some pV =>
                  rcases pV with ⟨vn, rV⟩; rw [hc2] at hl; dsimp only at hl
                  cases hlu : vars.lookup vn with
                  | none => rw [hlu] at hl; cases hl
                  | some vi =>
                      rw [hlu] at hl; dsimp only at hl; split at hl; swap; · cases hl
                      have hlv := (lexNamedIdent_spec hc2).1
                      cases pd0 with
                      | none => exact ihM _ (some vi) (vi :: us0) { x0 with rest := rV } (by dsimp only; omega) hl
                      | some _ => exact ihM _ (some vi) (vi :: us0) { x0 with rest := rV } (by dsimp only; omega) hl

private theorem stmtGenNota_termSig {st st' : SpecByteState}
    (h : stmtGenNota st = some st') (tid : Nat) : st'.termSig tid = st.termSig tid := by
  unfold stmtGenNota at h; simp only [bind, Option.bind] at h
  cases h2 : lexNamedIdent st.rest with | none => simp [h2] at h | some p1 =>
    rcases p1 with ⟨fn, r1⟩; simp only [h2] at h
    cases h3 : st.termMap.lookup fn with | none => simp [h3] at h | some t0 =>
      simp only [h3] at h
      cases h4 : st.termSig t0 with | none => simp [h4] at h | some d0 =>
        simp only [h4] at h
        cases h5 : parseBinders st .term d0.arguments (some (d0.resultSort, d0.dependencies)) r1 with
        | none => simp [h5] at h
        | some out =>
            simp only [h5] at h
            cases h6 : chOuter 0x3D out.rest with | none => simp [h6] at h | some r2 =>
              simp only [h6] at h
              cases h7 : chOuter 0x28 r2 with | none => simp [h7] at h | some r3 =>
                simp only [h7] at h
                cases h8 : lexNewTok { st with rest := r3 } with | none => simp [h8] at h | some p2 =>
                  rcases p2 with ⟨tok, aA⟩; simp only [h8] at h
                  have hA := lexNewTok_termSig h8 tid
                  cases h9 : chOuter 0x3A aA.rest with | none => simp [h9] at h | some r4 =>
                    simp only [h9] at h
                    cases h10 : lexPrec r4 with | none => simp [h10] at h | some p3 =>
                      rcases p3 with ⟨pv, r5⟩; simp only [h10] at h
                      cases h11 : chOuter 0x29 r5 with | none => simp [h11] at h | some r6 =>
                        simp only [h11] at h
                        cases h12 : tokSetPrec tok pv { aA with rest := r6 } with | none => simp [h12] at h | some aB =>
                          simp only [h12] at h
                          have hB := tokSetPrec_termSig h12 tid
                          cases h13 : aB.tokens[tok]? with | none => simp [h13] at h | some _ =>
                            simp only [h13] at h; split at h; · cases h
                            cases h14 : stmtGenNotaLoop tok d0.arguments.length out.vars [] none [] aB with
                            | none => simp [h14] at h
                            | some q =>
                                rcases q with ⟨rl, pd, us, aC⟩; simp only [h14] at h
                                have hC := stmtGenNotaLoop_termSig h14 tid
                                split at h; · cases h
                                cases pd with
                                | none =>
                                    dsimp only at h
                                    cases htf : aC.tokens[tok]? with
                                    | none => rw [htf] at h; cases h
                                    | some _ => rw [htf] at h; simp only [Option.some.injEq] at h; subst h; exact hC.trans (hB.trans hA)
                                | some _ =>
                                    simp (config := { zetaHave := true }) only at h
                                    cases hip : insertPrecAssoc pv true aC with
                                    | none => rw [hip] at h; cases h
                                    | some aD =>
                                        rw [hip] at h; simp only [pure] at h
                                        have hD := insertPrecAssoc_termSig hip tid
                                        cases htf : aD.tokens[tok]? with
                                        | none => rw [htf] at h; cases h
                                        | some _ => rw [htf] at h; simp only [Option.some.injEq] at h; subst h; exact hD.trans (hC.trans (hB.trans hA))

private theorem stmtCoercion_termSig {st st' : SpecByteState}
    (h : stmtCoercion st = some st') (tid : Nat) : st'.termSig tid = st.termSig tid := by
  unfold stmtCoercion at h; simp only [bind, Option.bind] at h
  cases h2 : lexNamedIdent st.rest with | none => simp [h2] at h | some p1 =>
    rcases p1 with ⟨fn, r1⟩; simp only [h2] at h
    cases h3 : st.termMap.lookup fn with | none => simp [h3] at h | some _ =>
      simp only [h3] at h
      cases h4 : chOuter 0x3A r1 with | none => simp [h4] at h | some r2 =>
        simp only [h4] at h
        cases h5 : lexNamedIdent r2 with | none => simp [h5] at h | some p2 =>
          rcases p2 with ⟨s1n, r3⟩; simp only [h5] at h
          cases h6 : st.sortMap.lookup s1n with | none => simp [h6] at h | some _ =>
            simp only [h6] at h
            cases h7 : chOuter 0x3E r3 with | none => simp [h7] at h | some r4 =>
              simp only [h7] at h
              cases h8 : lexNamedIdent r4 with | none => simp [h8] at h | some p3 =>
                rcases p3 with ⟨s2n, r5⟩; simp only [h8] at h
                cases h9 : st.sortMap.lookup s2n with | none => simp [h9] at h | some _ =>
                  simp only [h9] at h
                  cases h10 : chOuter 0x3B r5 with | none => simp [h10] at h | some _ =>
                    simp only [h10] at h
                    cases h11 : addCoercion st.nsorts st.termSig st.coe _ _ _ with
                    | none => rw [h11] at h; cases h
                    | some _ => rw [h11] at h; simp only [Option.some.injEq] at h; subst h; rfl

private theorem nextDeclLoopAux_termSig (want : WantDecl) :
    ∀ (fuel : Nat) (a b : SpecByteState) (k : OuterKw) (m : SortInfo),
      nextDeclLoopAux fuel want a = some (k, m, b) → ∀ tid, b.termSig tid = a.termSig tid := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [nextDeclLoopAux] at h
  | succ f ihf =>
      intro a b k m h tid
      unfold nextDeclLoopAux at h
      cases hm : parseSortModsBytes 0 ⟨false, false, false, false⟩ a.rest with
      | none => simp [hm] at h
      | some quad =>
          rcases quad with ⟨k0, anyM, m0, nr⟩
          simp (config := { zetaHave := true }) only [hm] at h
          cases k0 with
          | sort | term | def_ | axiom_ | theorem_ | none =>
              dsimp only at h
              split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩; rfl
              · cases h
          | delimiter =>
              dsimp only at h
              split at h; · cases h
              cases h1 : stmtDelimiter { a with rest := nr } with
              | none => rw [h1] at h; cases h
              | some a2 =>
                  rw [h1] at h; simp only [Option.bind_some] at h
                  exact (ihf a2 b k m h tid).trans (stmtDelimiter_termSig h1 tid)
          | prefix_ | infixl_ | infixr_ =>
              dsimp only at h
              split at h; · cases h
              cases h1 : stmtSimpleNota _ { a with rest := nr } with
              | none => rw [h1] at h; cases h
              | some a2 =>
                  rw [h1] at h; simp only [Option.bind_some] at h
                  exact (ihf a2 b k m h tid).trans (stmtSimpleNota_termSig h1 tid)
          | notation_ =>
              dsimp only at h
              split at h; · cases h
              cases h1 : stmtGenNota { a with rest := nr } with
              | none => rw [h1] at h; cases h
              | some a2 =>
                  rw [h1] at h; simp only [Option.bind_some] at h
                  exact (ihf a2 b k m h tid).trans (stmtGenNota_termSig h1 tid)
          | coercion =>
              dsimp only at h
              split at h; · cases h
              cases h1 : stmtCoercion { a with rest := nr } with
              | none => rw [h1] at h; cases h
              | some a2 =>
                  rw [h1] at h; simp only [Option.bind_some] at h
                  exact (ihf a2 b k m h tid).trans (stmtCoercion_termSig h1 tid)
          | _ => simp at h

private theorem nextDecl_termSig {want : WantDecl} {s0 s1 : SpecByteState} {k : OuterKw} {m : SortInfo}
    (hnd : nextDecl want s0 = some (k, m, s1)) (tid : Nat) : s1.termSig tid = s0.termSig tid := by
  unfold nextDecl at hnd
  split at hnd
  · exact nextDeclLoopAux_termSig want _ s0 s1 k m hnd tid
  · split at hnd
    · exact nextDeclLoopAux_termSig want _ _ s1 k m hnd tid
    · cases hnd

private theorem specRunUnifyCmds?_sound (terms : List TermEntry) :
    ∀ (cmds : List UnifyProofCmd) (senv : SpecDeclEnv) (st stEnd stFin : SpecByteState)
      (thy thyEnd : Theory) (decls : List ProofDeclaration),
      SpecStateRefines senv st →
      (∀ tid d, st.termSig tid = some d → Statements.arityOf terms tid = some d.arguments.length) →
      specRunUnifyCmds? terms st thy cmds = some (stEnd, thyEnd, decls) →
      stepFinishBytes stEnd = some stFin →
      ∃ entries,
        SpecSuffixMeaning senv st.rest entries ∧
        Kernel.SpecificationAdmission.Runs ⟨thy, entries⟩ decls ⟨thyEnd, []⟩ := by
  intro cmds
  induction cmds with
  | nil =>
      intro senv st stEnd stFin thy thyEnd decls href _ hrun hfin
      simp only [specRunUnifyCmds?, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl, rfl⟩
      exact ⟨[], stepFinishBytes_sound href hfin, .nil ⟨thy, []⟩⟩
  | cons cmd rest ih =>
      intro senv st stEnd stFin thy thyEnd decls href har hrun hfin
      unfold specRunUnifyCmds? at hrun
      simp only [bind, Option.bind] at hrun
      cases hst : specStepUnifyCmd? terms st thy cmd with
      | none => simp [hst] at hrun
      | some p =>
          rcases p with ⟨st', thy', decl⟩
          simp only [hst] at hrun
          cases hrec : specRunUnifyCmds? terms st' thy' rest with
          | none => simp [hrec] at hrun
          | some q =>
              rcases q with ⟨stE, thyE, declsR⟩
              simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hrun
              obtain ⟨hstE, hthyE, rfl⟩ := hrun
              subst stE; subst thyE
              have harPres : ∀ {st1 : SpecByteState},
                  (∀ tid, st1.termSig tid = st.termSig tid) →
                  ∀ tid d, st1.termSig tid = some d →
                    Statements.arityOf terms tid = some d.arguments.length := by
                intro _ hEq tid d hd; exact har tid d (hEq tid ▸ hd)
              cases cmd with
              | sort idx info =>
                  unfold specStepUnifyCmd? at hst; simp only [bind, Option.bind] at hst
                  cases hs : stepSortBytes st idx info with
                  | none => simp [hs] at hst
                  | some st1 =>
                      simp only [hs] at hst
                      cases hth : Theory.step? thy (.sort idx info) with
                      | none => simp [hth] at hst
                      | some t1 =>
                          simp only [hth, Option.some.injEq, Prod.mk.injEq] at hst
                          rcases hst with ⟨rfl, rfl, rfl⟩
                          have htsigEq : ∀ tid, st1.termSig tid = st.termSig tid := by
                            unfold stepSortBytes at hs; simp only [bind, Option.bind] at hs
                            cases hnd : nextDecl .sort_ st with
                            | none => simp [hnd] at hs
                            | some q1 =>
                                rcases q1 with ⟨k1, m1, stA⟩; simp only [hnd] at hs
                                cases hid : lexNamedIdent stA.rest with
                                | none => simp [hid] at hs
                                | some p1 =>
                                    rcases p1 with ⟨nm, r1⟩; simp only [hid] at hs
                                    split at hs; · cases hs
                                    cases hsm : chOuter 0x3B r1 with
                                    | none => simp [hsm] at hs
                                    | some _ =>
                                        simp [hsm] at hs; subst st1
                                        intro tid; exact nextDecl_termSig hnd tid
                          obtain ⟨senv', _, href', hcont⟩ := stepSortBytes_sound href hs
                          obtain ⟨entries, hsm', hruns⟩ :=
                            ih senv' st1 stEnd stFin t1 thyEnd declsR href' (harPres htsigEq) hrec hfin
                          exact ⟨.sort idx info :: entries, hcont entries hsm',
                            .cons (.publicDecl (.sort idx info)
                              ((Theory.step_eq_some_iff thy t1 (.sort idx info)).mp hth)) hruns⟩
              | term idx entry =>
                  unfold specStepUnifyCmd? at hst; simp only [bind, Option.bind] at hst
                  split at hst; · cases hst
                  cases htd : Statements.termDecl terms entry with
                  | none => simp [htd] at hst
                  | some p1 =>
                      rcases p1 with ⟨tdecl, optB⟩; simp only [htd] at hst
                      split at hst; · cases hst
                      next harIdx =>
                      have harIdxEq : Statements.arityOf terms idx = some tdecl.arguments.length := by
                        by_contra hne; exact harIdx (bne_iff_ne.mpr hne)
                      cases hs : stepTermBytes st idx tdecl with
                      | none => simp [hs] at hst
                      | some st1 =>
                          simp only [hs] at hst
                          cases hth : Theory.step? thy (.term idx tdecl) with
                          | none => simp [hth] at hst
                          | some t1 =>
                              simp only [hth, Option.some.injEq, Prod.mk.injEq] at hst
                              rcases hst with ⟨rfl, rfl, rfl⟩
                              have har1 : ∀ tid d, st1.termSig tid = some d →
                                  Statements.arityOf terms tid = some d.arguments.length := by
                                unfold stepTermBytes at hs; simp only [bind, Option.bind] at hs
                                cases hnd : nextDecl .term_ st with
                                | none => simp [hnd] at hs
                                | some q1 =>
                                    rcases q1 with ⟨k1, m1, stA⟩; simp only [hnd] at hs
                                    split at hs; · cases hs
                                    cases hid : lexNamedIdent stA.rest with
                                    | none => simp [hid] at hs
                                    | some p2 =>
                                        rcases p2 with ⟨nm, r1⟩; simp only [hid] at hs
                                        cases hpb : parseBinders stA .term tdecl.arguments
                                            (some (tdecl.resultSort, tdecl.dependencies)) r1 with
                                        | none => simp [hpb] at hs
                                        | some out =>
                                            simp only [hpb] at hs; split at hs; · cases hs
                                            cases hsm : chOuter 0x3B out.rest with
                                            | none => simp [hsm] at hs
                                            | some _ =>
                                                simp [hsm] at hs; subst st1
                                                intro tid d hd; dsimp only at hd
                                                by_cases heq : tid = idx
                                                · subst heq; simp at hd; subst d; exact harIdxEq
                                                · simp [heq] at hd
                                                  exact har tid d (nextDecl_termSig hnd tid ▸ hd)
                              obtain ⟨senv', _, href', hcont⟩ := stepTermBytes_sound href hs
                              obtain ⟨entries, hsm', hruns⟩ :=
                                ih senv' st1 stEnd stFin t1 thyEnd declsR href' har1 hrec hfin
                              exact ⟨.term idx tdecl :: entries, hcont entries hsm',
                                .cons (.publicDecl (.term idx tdecl)
                                  ((Theory.step_eq_some_iff thy t1 (.term idx tdecl)).mp hth)) hruns⟩
              | def_ idx entry isLocal =>
                  unfold specStepUnifyCmd? at hst; simp only [bind, Option.bind] at hst
                  cases hval : entry.value with
                  | none => simp [hval] at hst
                  | some ucmds =>
                      simp only [hval] at hst
                      cases htd : Statements.termDecl terms entry with
                      | none => simp [htd] at hst
                      | some p1 =>
                          rcases p1 with ⟨tdecl, optB⟩; simp only [htd] at hst
                          cases optB with
                          | none => simp at hst
                          | some body =>
                              simp only at hst
                              cases isLocal with
                              | true =>
                                  simp only [↓reduceIte] at hst
                                  cases hth : Theory.step? thy (.definition idx tdecl body) with
                                  | none => simp [hth] at hst
                                  | some t1 =>
                                      simp only [hth, Option.some.injEq, Prod.mk.injEq] at hst
                                      rcases hst with ⟨rfl, rfl, rfl⟩
                                      obtain ⟨entries, hsm', hruns⟩ :=
                                        ih senv st stEnd stFin t1 thyEnd declsR href har hrec hfin
                                      exact ⟨entries, hsm',
                                        .cons (.auxiliary (.definition idx tdecl body)
                                          ((Theory.step_eq_some_iff thy t1 (.definition idx tdecl body)).mp hth)) hruns⟩
                              | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hst
                                  split at hst; · cases hst
                                  next harIdx =>
                                  have harIdxEq : Statements.arityOf terms idx = some tdecl.arguments.length := by
                                    by_contra hne; exact harIdx (bne_iff_ne.mpr hne)
                                  cases hs : stepDefBytesUnify st idx tdecl ucmds with
                                  | none => simp [hs] at hst
                                  | some st1 =>
                                      simp only [hs] at hst
                                      cases hth : Theory.step? thy (.definition idx tdecl body) with
                                      | none => simp [hth] at hst
                                      | some t1 =>
                                          simp only [hth, Option.some.injEq, Prod.mk.injEq] at hst
                                          rcases hst with ⟨rfl, rfl, rfl⟩
                                          have har1 : ∀ tid d, st1.termSig tid = some d →
                                              Statements.arityOf terms tid = some d.arguments.length := by
                                            unfold stepDefBytesUnify at hs; simp only [bind, Option.bind] at hs
                                            cases hc : stepDefBytesCore st idx tdecl with
                                            | none => simp [hc] at hs
                                            | some qc =>
                                                rcases qc with ⟨nm, optS, vi, rAf, stA⟩; simp only [hc] at hs
                                                have htsA : ∀ tid, stA.termSig tid = st.termSig tid := by
                                                  unfold stepDefBytesCore at hc; simp only [bind, Option.bind] at hc
                                                  cases hnd : nextDecl .term_ st with
                                                  | none => simp [hnd] at hc
                                                  | some q1 =>
                                                      rcases q1 with ⟨k1, m1, st0⟩; simp only [hnd] at hc
                                                      split at hc; · cases hc
                                                      cases hid : lexNamedIdent st0.rest with
                                                      | none => simp [hid] at hc
                                                      | some p2 =>
                                                          rcases p2 with ⟨_, r1⟩; simp only [hid] at hc
                                                          cases hpb : parseBinders st0 .def_ tdecl.arguments
                                                              (some (tdecl.resultSort, tdecl.dependencies)) r1 with
                                                          | none => simp [hpb] at hc
                                                          | some out =>
                                                              simp only [hpb] at hc
                                                              cases heqC : chOuter 0x3D out.rest with
                                                              | none => simp [heqC] at hc; rcases hc with ⟨_, _, _, _, rfl⟩; exact nextDecl_termSig hnd
                                                              | some rEq =>
                                                                  simp only [heqC] at hc
                                                                  cases hpf : parseFormula (st0.toParseCtx out.vars out.varInfo)
                                                                      (rEq.length * 4 + 16) rEq (some tdecl.resultSort) with
                                                                  | none => simp [hpf] at hc
                                                                  | some _ => simp [hpf] at hc; rcases hc with ⟨_, _, _, _, rfl⟩; exact nextDecl_termSig hnd
                                                split at hs; · cases hs
                                                cases optS with
                                                | none =>
                                                    cases hsm : chOuter 0x3B rAf with
                                                    | none => simp [hsm] at hs
                                                    | some _ =>
                                                        simp [hsm] at hs; subst st1
                                                        intro tid d hd; dsimp only at hd
                                                        by_cases heq : tid = idx
                                                        · subst heq; simp at hd; subst d; exact harIdxEq
                                                        · simp [heq] at hd
                                                          exact har tid d (htsA tid ▸ hd)
                                                | some bSe =>
                                                    cases hce : checkExpr tdecl.arguments.length (fun k => (vi k).map Prod.fst) ucmds bSe [] with
                                                    | none => simp [hce] at hs
                                                    | some _ =>
                                                        simp only [hce] at hs
                                                        cases hsm : chOuter 0x3B rAf with
                                                        | none => simp [hsm] at hs
                                                        | some _ =>
                                                            simp [hsm] at hs; subst st1
                                                            intro tid d hd; dsimp only at hd
                                                            by_cases heq : tid = idx
                                                            · subst heq; simp at hd; subst d; exact harIdxEq
                                                            · simp [heq] at hd
                                                              exact har tid d (htsA tid ▸ hd)
                                          obtain ⟨senv', optBody, hmatchOr, _, href', hcont⟩ :=
                                            stepDefBytesUnify_sound href har hs
                                          have hmatch : optBody = none ∨ optBody = some body := by
                                            rcases hmatchOr with rfl | ⟨pt, dec, hdecExpr, rfl⟩
                                            · exact Or.inl rfl
                                            · right
                                              unfold Statements.termDecl at htd
                                              simp only [hval, bind, Option.bind, pure] at htd
                                              have hlenA : tdecl.arguments.length = entry.args.length := by
                                                cases hde : Statements.decodeExpr (Statements.arityOf terms) entry.args.length
                                                    (2 * ucmds.length + 2) (Statements.initial entry.args.length) ucmds with
                                                | none => simp [hde] at htd
                                                | some t3 =>
                                                    rcases t3 with ⟨e3, s3, r3⟩; simp only [hde] at htd
                                                    split at htd; · cases htd
                                                    simp only [Option.some.injEq, Prod.mk.injEq] at htd
                                                    rw [← htd.1]; simp [Statements.context]
                                              rw [hlenA] at hdecExpr
                                              simp only [hdecExpr, ne_eq, not_true_eq_false, ↓reduceIte,
                                                Option.some.injEq, Prod.mk.injEq] at htd
                                              exact congrArg some htd.2
                                          obtain ⟨entries, hsm', hruns⟩ :=
                                            ih senv' st1 stEnd stFin t1 thyEnd declsR href' har1 hrec hfin
                                          exact ⟨.definition idx tdecl optBody :: entries, hcont entries hsm',
                                            .cons (.publicDecl (.definition idx tdecl optBody body hmatch)
                                              ((Theory.step_eq_some_iff thy t1 (.definition idx tdecl body)).mp hth)) hruns⟩
              | axiomDecl idx entry =>
                  unfold specStepUnifyCmd? at hst; simp only [bind, Option.bind] at hst
                  cases hs : stepThmBytesUnify st idx true (Statements.context entry.args) entry.unify with
                  | none => simp [hs] at hst
                  | some st1 =>
                      simp only [hs] at hst
                      cases htd : Statements.theoremDecl terms entry with
                      | none => simp [htd] at hst
                      | some thdecl =>
                          simp only [htd] at hst
                          cases hth : Theory.step? thy (.axiomDecl idx thdecl) with
                          | none => simp [hth] at hst
                          | some t1 =>
                              simp only [hth, Option.some.injEq, Prod.mk.injEq] at hst
                              rcases hst with ⟨rfl, rfl, rfl⟩
                              have htsigEq : ∀ tid, st1.termSig tid = st.termSig tid := by
                                unfold stepThmBytesUnify at hs; simp only [bind, Option.bind] at hs
                                cases hc : stepThmBytesCore st idx true (Statements.context entry.args) with
                                | none => simp [hc] at hs
                                | some qc =>
                                    rcases qc with ⟨nm, cSe, rH, vi, rAf, stA⟩; simp only [hc] at hs
                                    have htsA : ∀ tid, stA.termSig tid = st.termSig tid := by
                                      unfold stepThmBytesCore at hc; simp only [↓reduceIte, bind, Option.bind] at hc
                                      cases hnd : nextDecl .axiom_ st with
                                      | none => simp [hnd] at hc
                                      | some q1 =>
                                          rcases q1 with ⟨k1, m1, st0⟩; simp only [hnd] at hc
                                          split at hc; · cases hc
                                          cases hid : lexNamedIdent st0.rest with
                                          | none => simp [hid] at hc
                                          | some p2 =>
                                              rcases p2 with ⟨_, r1⟩; simp only [hid] at hc
                                              cases hpb : parseBinders st0 .thm (Statements.context entry.args) none r1 with
                                              | none => simp [hpb] at hc
                                              | some out =>
                                                  simp only [hpb] at hc
                                                  cases hr : out.rhyps with
                                                  | nil => simp [hr] at hc
                                                  | cons _ _ =>
                                                      simp only [hr] at hc; split at hc; · cases hc
                                                      simp only [Option.some.injEq, Prod.mk.injEq] at hc
                                                      rcases hc with ⟨_, _, _, _, _, rfl⟩; exact nextDecl_termSig hnd
                                    cases hce : checkExpr (Statements.context entry.args).length (fun k => (vi k).map Prod.fst) entry.unify cSe rH with
                                    | none => simp [hce] at hs
                                    | some _ =>
                                        simp only [hce] at hs
                                        cases hsm : chOuter 0x3B rAf with
                                        | none => simp [hsm] at hs
                                        | some _ => simp [hsm] at hs; subst st1; intro tid; exact htsA tid
                              obtain ⟨senv', thdecl0, htd0, _, href', hcont⟩ :=
                                stepThmBytesUnify_sound href har hs
                              rw [htd] at htd0; cases Option.some.inj htd0
                              obtain ⟨entries, hsm', hruns⟩ :=
                                ih senv' st1 stEnd stFin t1 thyEnd declsR href' (harPres htsigEq) hrec hfin
                              exact ⟨.axiomDecl idx thdecl :: entries, hcont entries hsm',
                                .cons (.publicDecl (.axiomDecl idx thdecl)
                                  ((Theory.step_eq_some_iff thy t1 (.axiomDecl idx thdecl)).mp hth)) hruns⟩
              | theoremDecl idx entry dummies proof isLocal =>
                  unfold specStepUnifyCmd? at hst; simp only [bind, Option.bind] at hst
                  cases htd : Statements.theoremDecl terms entry with
                  | none => simp [htd] at hst
                  | some thdecl =>
                      simp only [htd] at hst
                      cases isLocal with
                      | true =>
                          simp only [↓reduceIte] at hst
                          cases hth : Theory.step? thy (.theoremDecl idx thdecl dummies proof) with
                          | none => simp [hth] at hst
                          | some t1 =>
                              simp only [hth, Option.some.injEq, Prod.mk.injEq] at hst
                              rcases hst with ⟨rfl, rfl, rfl⟩
                              obtain ⟨entries, hsm', hruns⟩ :=
                                ih senv st stEnd stFin t1 thyEnd declsR href har hrec hfin
                              exact ⟨entries, hsm',
                                .cons (.auxiliary (.theoremDecl idx thdecl dummies proof)
                                  ((Theory.step_eq_some_iff thy t1 (.theoremDecl idx thdecl dummies proof)).mp hth)) hruns⟩
                      | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hst
                          cases hs : stepThmBytesUnify st idx false (Statements.context entry.args) entry.unify with
                          | none => simp [hs] at hst
                          | some st1 =>
                              simp only [hs] at hst
                              cases hth : Theory.step? thy (.theoremDecl idx thdecl dummies proof) with
                              | none => simp [hth] at hst
                              | some t1 =>
                                  simp only [hth, Option.some.injEq, Prod.mk.injEq] at hst
                                  rcases hst with ⟨rfl, rfl, rfl⟩
                                  have htsigEq : ∀ tid, st1.termSig tid = st.termSig tid := by
                                    unfold stepThmBytesUnify at hs; simp only [bind, Option.bind] at hs
                                    cases hc : stepThmBytesCore st idx false (Statements.context entry.args) with
                                    | none => simp [hc] at hs
                                    | some qc =>
                                        rcases qc with ⟨nm, cSe, rH, vi, rAf, stA⟩; simp only [hc] at hs
                                        have htsA : ∀ tid, stA.termSig tid = st.termSig tid := by
                                          unfold stepThmBytesCore at hc; simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hc
                                          cases hnd : nextDecl .thm_ st with
                                          | none => simp [hnd] at hc
                                          | some q1 =>
                                              rcases q1 with ⟨k1, m1, st0⟩; simp only [hnd] at hc
                                              split at hc; · cases hc
                                              cases hid : lexNamedIdent st0.rest with
                                              | none => simp [hid] at hc
                                              | some p2 =>
                                                  rcases p2 with ⟨_, r1⟩; simp only [hid] at hc
                                                  cases hpb : parseBinders st0 .thm (Statements.context entry.args) none r1 with
                                                  | none => simp [hpb] at hc
                                                  | some out =>
                                                      simp only [hpb] at hc
                                                      cases hr : out.rhyps with
                                                      | nil => simp [hr] at hc
                                                      | cons _ _ =>
                                                          simp only [hr] at hc; split at hc; · cases hc
                                                          simp only [Option.some.injEq, Prod.mk.injEq] at hc
                                                          rcases hc with ⟨_, _, _, _, _, rfl⟩; exact nextDecl_termSig hnd
                                        cases hce : checkExpr (Statements.context entry.args).length (fun k => (vi k).map Prod.fst) entry.unify cSe rH with
                                        | none => simp [hce] at hs
                                        | some _ =>
                                            simp only [hce] at hs
                                            cases hsm : chOuter 0x3B rAf with
                                            | none => simp [hsm] at hs
                                            | some _ => simp [hsm] at hs; subst st1; intro tid; exact htsA tid
                                  obtain ⟨senv', thdecl0, htd0, _, href', hcont⟩ :=
                                    stepThmBytesUnify_sound href har hs
                                  rw [htd] at htd0; cases Option.some.inj htd0
                                  obtain ⟨entries, hsm', hruns⟩ :=
                                    ih senv' st1 stEnd stFin t1 thyEnd declsR href' (harPres htsigEq) hrec hfin
                                  exact ⟨.theoremDecl idx thdecl :: entries, hcont entries hsm',
                                    .cons (.publicDecl (.theoremDecl idx thdecl dummies proof)
                                      ((Theory.step_eq_some_iff thy t1 (.theoremDecl idx thdecl dummies proof)).mp hth)) hruns⟩

/-- **Closed End-to-End Phase D.3 Unify-Stream Soundness Theorem (`specVerifyBytesUnify?_sound`):**
ZERO checker-decided premises. Links raw `.mm0` bytes + MMB `TermEntry`/`ThmEntry` unify streams
checked by `MM0Spec.module`'s `checkExpr` directly to `SpecFileMeaning`, `SpecificationAdmission.verify?`,
`Theory.WellFormed`, and exact axiom preservation. -/
theorem specVerifyBytesUnify?_sound
    {bs : List UInt8} {terms : List TermEntry} {cmds : List UnifyProofCmd}
    {theory : Theory} {decls : List ProofDeclaration}
    (h : specVerifyBytesUnify? bs terms cmds = some (theory, decls)) :
    ∃ entries,
      SpecFileMeaning bs entries ∧
      (∀ entries', SpecFileMeaning bs entries' → entries' = entries) ∧
      Kernel.SpecificationAdmission.verify? entries decls = some theory ∧
      Kernel.SpecificationAdmission.Runs ⟨{}, entries⟩ decls ⟨theory, []⟩ ∧
      Kernel.Theory.WellFormed theory ∧
      Kernel.SpecificationAdmission.declarationAxioms decls =
        Kernel.SpecificationAdmission.specificationAxioms entries := by
  unfold specVerifyBytesUnify? at h
  simp only [bind, Option.bind] at h
  cases hrun : specRunUnifyCmds? terms (SpecByteState.init bs) {} cmds with
  | none => simp [hrun] at h
  | some p =>
      rcases p with ⟨stEnd, thyEnd, decls0⟩
      simp only [hrun] at h
      cases hfin : stepFinishBytes stEnd with
      | none => simp [hfin] at h
      | some stFin =>
          simp only [hfin, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hthy, hdec⟩ := h
          subst thyEnd; subst decls0
          have har0 : ∀ tid d, (SpecByteState.init bs).termSig tid = some d →
              Statements.arityOf terms tid = some d.arguments.length := fun _ _ hd => by
            simp [SpecByteState.init] at hd
          obtain ⟨entries, hsm, hruns⟩ :=
            specRunUnifyCmds?_sound terms cmds SpecDeclEnv.empty (SpecByteState.init bs) stEnd stFin
              {} theory decls (specStateRefines_init bs) har0 hrun hfin
          have hmeaning : SpecFileMeaning bs entries := specFileMeaning_of_suffix hsm
          have hver : Kernel.SpecificationAdmission.verify? entries decls = some theory :=
            (verify_eq_some_iff entries decls theory).mpr hruns
          exact ⟨entries, hmeaning, fun _ h' => specFileMeaning_unique h' hmeaning,
            hver, hruns, verified_wellFormed hver, verified_axioms_exact hver⟩

/-! ## Section 6: Kernel-Checked Positive & Negative Controls -/

mutual
  private def firstOccDummiesAccK (nargs : Nat) (acc : List Nat) : SExpr → List Nat
    | .var v => if nargs ≤ v && !acc.contains v then acc ++ [v] else acc
    | .app _ args => firstOccDummiesAccListK nargs acc args

  private def firstOccDummiesAccListK (nargs : Nat) (acc : List Nat) : List SExpr → List Nat
    | [] => acc
    | e :: rest => firstOccDummiesAccListK nargs (firstOccDummiesAccK nargs acc e) rest
end

mutual
  private theorem firstOccDummiesAcc_eq_K (nargs : Nat) :
      ∀ (e : SExpr) (acc : List Nat), firstOccDummiesAcc nargs acc e = firstOccDummiesAccK nargs acc e
    | .var v, acc => by simp [firstOccDummiesAcc, firstOccDummiesAccK]
    | .app _ args, acc => by
        rw [firstOccDummiesAcc, firstOccDummiesAccK]
        exact firstOccDummiesAccList_eq_K nargs args acc

  private theorem firstOccDummiesAccList_eq_K (nargs : Nat) :
      ∀ (es : List SExpr) (acc : List Nat),
        es.foldl (firstOccDummiesAcc nargs) acc = firstOccDummiesAccListK nargs acc es
    | [], _ => rfl
    | e :: rest, acc => by
        simp only [List.foldl_cons, firstOccDummiesAccListK]
        rw [firstOccDummiesAcc_eq_K nargs e acc]
        exact firstOccDummiesAccList_eq_K nargs rest _
end

private theorem firstOccDummies_eq_K :
    firstOccDummies = fun nargs e => firstOccDummiesAccK nargs [] e := by
  funext nargs e; exact firstOccDummiesAcc_eq_K nargs e []

mutual
  private def sexprEqK : SExpr → SExpr → Bool
    | .var a, .var b => a == b
    | .app t1 a1, .app t2 a2 => t1 == t2 && sexprListEqK a1 a2
    | _, _ => false

  private def sexprListEqK : List SExpr → List SExpr → Bool
    | [], [] => true
    | x :: xs, y :: ys => sexprEqK x y && sexprListEqK xs ys
    | _, _ => false
end

mutual
  private theorem sexprEqK_iff : ∀ e1 e2 : SExpr, sexprEqK e1 e2 = true ↔ e1 = e2
    | .var a, .var b => by simp [sexprEqK]
    | .app t1 a1, .app t2 a2 => by
        simp only [sexprEqK, Bool.and_eq_true, beq_iff_eq, SExpr.app.injEq]
        exact and_congr Iff.rfl (sexprListEqK_iff a1 a2)
    | .var _, .app _ _ => by simp [sexprEqK]
    | .app _ _, .var _ => by simp [sexprEqK]

  private theorem sexprListEqK_iff : ∀ l1 l2 : List SExpr, sexprListEqK l1 l2 = true ↔ l1 = l2
    | [], [] => by simp [sexprListEqK]
    | x :: xs, y :: ys => by
        simp only [sexprListEqK, Bool.and_eq_true, List.cons.injEq]
        exact and_congr (sexprEqK_iff x y) (sexprListEqK_iff xs ys)
    | [], _ :: _ => by simp [sexprListEqK]
    | _ :: _, [] => by simp [sexprListEqK]
end

private theorem deepEq_eq_K : deepEq = sexprEqK := by
  funext e1 e2
  apply Bool.eq_iff_iff.mpr
  rw [deepEq_iff_eq, sexprEqK_iff]

private def checkExprLoopK (nargs : Nat) (vs : Nat → Option Nat) :
    List UnifyCmd → List SExpr → List SExpr → List SExpr → List Nat →
      Option (List Nat × List SExpr)
  | [], [], [], uh, drev => some (drev.reverse, uh)
  | [], _, _, _, _ => none
  | .ref idx :: urest, e :: srest, rhyps, uh, drev =>
      match uh[idx]? with
      | some he =>
          if sexprEqK he e then checkExprLoopK nargs vs urest srest rhyps uh drev
          else none
      | none => none
  | .term tid :: urest, .app gtid eargs :: srest, rhyps, uh, drev =>
      if gtid == tid then checkExprLoopK nargs vs urest (eargs ++ srest) rhyps uh drev
      else none
  | .termSave tid :: urest, .app gtid eargs :: srest, rhyps, uh, drev =>
      if gtid == tid then
        checkExprLoopK nargs vs urest (eargs ++ srest) rhyps (uh ++ [.app gtid eargs]) drev
      else none
  | .dummy wsrt :: urest, .var vid :: srest, rhyps, uh, drev =>
      if nargs ≤ vid then
        match vs vid with
        | some gsrt =>
            if wsrt == gsrt && !uheapHasDummy nargs uh vid then
              checkExprLoopK nargs vs urest srest rhyps (uh ++ [.var vid]) (vid :: drev)
            else none
        | none => none
      else none
  | .hyp :: urest, [], hh :: ht, uh, drev =>
      checkExprLoopK nargs vs urest [hh] ht uh drev
  | _ :: _, _, _, _, _ => none

private theorem checkExprLoop_eq_K (nargs : Nat) (vs : Nat → Option Nat) :
    ∀ ucmds st rhyps uh drev,
      checkExprLoop nargs vs ucmds st rhyps uh drev =
      checkExprLoopK nargs vs ucmds st rhyps uh drev := by
  intro ucmds
  induction ucmds with
  | nil => intro st rhyps uh drev; cases st <;> cases rhyps <;> rfl
  | cons u ur ih =>
      intro st rhyps uh drev
      cases u with
      | ref idx =>
          cases st with
          | nil => rfl
          | cons e sr =>
              simp only [checkExprLoop, checkExprLoopK, deepEq_eq_K]
              cases uh[idx]? with
              | none => rfl
              | some he =>
                  by_cases hEq : sexprEqK he e = true
                  · simp only [hEq, ↓reduceIte]; exact ih sr rhyps uh drev
                  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      | term tid =>
          cases st with
          | nil => rfl
          | cons e sr =>
              cases e with
              | var _ => rfl
              | app gtid ea =>
                  simp only [checkExprLoop, checkExprLoopK]
                  by_cases hEq : (gtid == tid) = true
                  · simp only [hEq, ↓reduceIte]; exact ih (ea ++ sr) rhyps uh drev
                  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      | termSave tid =>
          cases st with
          | nil => rfl
          | cons e sr =>
              cases e with
              | var _ => rfl
              | app gtid ea =>
                  simp only [checkExprLoop, checkExprLoopK]
                  by_cases hEq : (gtid == tid) = true
                  · simp only [hEq, ↓reduceIte]; exact ih (ea ++ sr) rhyps (uh ++ [.app gtid ea]) drev
                  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      | dummy wsrt =>
          cases st with
          | nil => rfl
          | cons e sr =>
              cases e with
              | app _ _ => rfl
              | var vid =>
                  simp only [checkExprLoop, checkExprLoopK]
                  by_cases hle : nargs ≤ vid
                  · simp only [hle, ↓reduceIte]
                    cases vs vid with
                    | none => rfl
                    | some gsrt =>
                        by_cases hok : (wsrt == gsrt && !uheapHasDummy nargs uh vid) = true
                        · simp only [hok, ↓reduceIte]; exact ih sr rhyps (uh ++ [.var vid]) (vid :: drev)
                        · simp only [hok, Bool.false_eq_true, ↓reduceIte]
                  · simp only [hle, ↓reduceIte]
      | hyp =>
          cases st with
          | cons _ _ => rfl
          | nil =>
              cases rhyps with
              | nil => rfl
              | cons hh ht => exact ih [hh] ht uh drev

private theorem checkExpr_eq_K :
    checkExpr = fun nargs vs ucmds target rhyps =>
      (checkExprLoopK nargs vs ucmds [target] rhyps ((List.range nargs).map SExpr.var) []).map Prod.fst := by
  funext nargs vs ucmds target rhyps
  simp only [checkExpr, checkExprLoop_eq_K]

def strBytes (s : String) : List UInt8 :=
  s.toUTF8.toList

def wffInfo : SortInfo := ⟨false, false, true, false⟩
def natInfo : SortInfo := ⟨false, false, false, false⟩

def ctrlMm0Bytes : List UInt8 :=
  strBytes (
    "-- caf\u00e9 \u22a2 full Phase D.3 control\n" ++
    "provable sort wff;\n" ++
    "sort nat;\n" ++
    "delimiter $ ( ~ $ $ ) $;\n" ++
    "term im (p q: wff): wff;\n" ++
    "infixr im: $->$ prec 25;\n" ++
    "term not (p: wff): wff;\n" ++
    "prefix not: $~$ prec 40;\n" ++
    "term eq (a b: nat): wff;\n" ++
    "notation eq (a b: nat): wff = ($=$:50) a ($==$:50) b;\n" ++
    "term cnat (a: nat): wff;\n" ++
    "coercion cnat: nat > wff;\n" ++
    "def imp_id (p: wff) {.x: nat}: wff = $ ~ p -> p $;\n" ++
    "def abs_def (p: wff): wff;\n" ++
    "axiom ax1 (p q: wff): $ p -> q -> p $;\n" ++
    "theorem thm1 (p: wff) (h: $ p $): $ p $;\n"
  )

def imDecl : TermDecl := ⟨[.regular 0 ∅, .regular 0 ∅], 0, ∅⟩
def notDecl : TermDecl := ⟨[.regular 0 ∅], 0, ∅⟩
def eqDecl : TermDecl := ⟨[.regular 1 ∅, .regular 1 ∅], 0, ∅⟩
def cnatDecl : TermDecl := ⟨[.regular 1 ∅], 0, ∅⟩
def impIdDecl : TermDecl := ⟨[.regular 0 ∅], 0, ∅⟩
def impIdBody : Definition.Body :=
  ⟨[], Preterm.applyArgs (.term 0) [Preterm.applyArgs (.term 1) [.var 0], .var 0]⟩
def absDefDecl : TermDecl := ⟨[.regular 0 ∅], 0, ∅⟩
def absDefBody : Definition.Body := ⟨[], .var 0⟩
def ax1Decl : TheoremDecl :=
  ⟨[.regular 0 ∅, .regular 0 ∅], [],
   Preterm.applyArgs (.term 0) [.var 0, Preterm.applyArgs (.term 0) [.var 1, .var 0]]⟩
def thm1Decl : TheoremDecl :=
  ⟨[.regular 0 ∅], [.var 0], .var 0⟩
def localThmDecl : TheoremDecl :=
  ⟨[.regular 0 ∅], [.var 0], .var 0⟩

def ctrlProofDecls : List ProofDeclaration :=
  [ ⟨.sort 0 wffInfo, false⟩
  , ⟨.sort 1 natInfo, false⟩
  , ⟨.term 0 imDecl, false⟩
  , ⟨.term 1 notDecl, false⟩
  , ⟨.term 2 eqDecl, false⟩
  , ⟨.term 3 cnatDecl, false⟩
  , ⟨.definition 4 impIdDecl impIdBody, false⟩
  , ⟨.definition 5 absDefDecl absDefBody, false⟩
  , ⟨.axiomDecl 0 ax1Decl, false⟩
  , ⟨.theoremDecl 99 localThmDecl [] (.hyp 0), true⟩
  , ⟨.theoremDecl 1 thm1Decl [] (.hyp 0), false⟩ ]

/-- **Positive Control 1 (Closed Whole-File Raw-Byte Verification):** exercises UTF-8 comments,
sort modifiers, delimiters, `infixr`, `prefix`, general `notation`, `coercion`, concrete `def`
with unused dummy and Pratt precedence (`~ p -> p`), abstract `def`, `axiom`, local auxiliary
`theorem`, and proved `theorem` — then instantiates `specVerifyBytes?_sound` directly. -/
theorem ctrl_d3_whole_file_positive :
    (specVerifyBytes? ctrlMm0Bytes ctrlProofDecls).isSome = true ∧
    ∃ theory entries,
      specVerifyBytes? ctrlMm0Bytes ctrlProofDecls = some theory ∧
      SpecFileMeaning ctrlMm0Bytes entries ∧
      Kernel.Theory.WellFormed theory ∧
      Kernel.SpecificationAdmission.declarationAxioms ctrlProofDecls =
        Kernel.SpecificationAdmission.specificationAxioms entries := by
  have hok : (specVerifyBytes? ctrlMm0Bytes ctrlProofDecls).isSome = true := by
    simp only [ctrlProofDecls, specVerifyBytes?, specRunDeclsBytes?, specStepDeclBytes?,
      stepDefBytes, canonicalizeDefBody, firstOccDummies_eq_K]
    decide +kernel
  cases h : specVerifyBytes? ctrlMm0Bytes ctrlProofDecls with
  | none => simp [h] at hok
  | some theory =>
      obtain ⟨entries, hmean, _, _, _, hwf, hax⟩ := specVerifyBytes?_sound h
      exact ⟨rfl, theory, entries, rfl, hmean, hwf, hax⟩

/-- **Positive Control 2 (MMB Unify-Stream `checkExpr` with `termSave` + `ref` + `dummy` + `hyp`):**
exercises `specVerifyBytesUnify?` and `specVerifyBytesUnify?_sound` on raw `.mm0` bytes + MMB
`TermEntry`/`ThmEntry` unify commands, including a bound dummy variable under a binder term. -/
def ctrlUnifyMm0Bytes : List UInt8 :=
  strBytes (
    "provable sort wff;\n" ++
    "delimiter $ ( ) $;\n" ++
    "term all {x: wff} (p: wff): wff;\n" ++
    "term g (p q: wff): wff;\n" ++
    "def dup (p: wff) {.d: wff}: wff = $ g (all d p) (all d p) $;\n" ++
    "axiom ax_id (p: wff) (h: $ p $): $ p $;\n"
  )

def ctrlTermAll : TermEntry :=
  ⟨0, [⟨0, true, ∅⟩, ⟨0, false, ∅⟩], ⟨0, false, ∅⟩, none⟩

def ctrlTermG : TermEntry :=
  ⟨0, [⟨0, false, ∅⟩, ⟨0, false, ∅⟩], ⟨0, false, ∅⟩, none⟩

def ctrlTermDup : TermEntry :=
  ⟨0, [⟨0, false, ∅⟩], ⟨0, false, ∅⟩,
    some ([.term 1, .termSave 0, .dummy 0, .ref 0, .ref 1] : List UnifyCmd)⟩

def ctrlUnifyTerms : List TermEntry :=
  [ctrlTermAll, ctrlTermG, ctrlTermDup]

def ctrlUnifyAxEntry : ThmEntry :=
  ⟨[⟨0, false, ∅⟩], [.ref 0, .hyp, .ref 0]⟩

def ctrlUnifyCmds : List UnifyProofCmd :=
  [ .sort 0 wffInfo
  , .term 0 ctrlTermAll
  , .term 1 ctrlTermG
  , .def_ 2 ctrlTermDup false
  , .axiomDecl 0 ctrlUnifyAxEntry ]

theorem ctrl_d3_unify_positive :
    (specVerifyBytesUnify? ctrlUnifyMm0Bytes ctrlUnifyTerms ctrlUnifyCmds).isSome = true ∧
    ∃ theory decls entries,
      specVerifyBytesUnify? ctrlUnifyMm0Bytes ctrlUnifyTerms ctrlUnifyCmds = some (theory, decls) ∧
      SpecFileMeaning ctrlUnifyMm0Bytes entries ∧
      Kernel.Theory.WellFormed theory := by
  have htd0 : Statements.termDecl ctrlUnifyTerms ctrlTermAll =
      some (⟨[.bound 0, .regular 0 ∅], 0, ∅⟩, none) := by
    simp [Statements.termDecl, Statements.context, Statements.binder, Statements.boundPositions, ctrlTermAll]
  have htd1 : Statements.termDecl ctrlUnifyTerms ctrlTermG =
      some (⟨[.regular 0 ∅, .regular 0 ∅], 0, ∅⟩, none) := by
    simp [Statements.termDecl, Statements.context, Statements.binder, Statements.boundPositions, ctrlTermG]
  have htd2 : Statements.termDecl ctrlUnifyTerms ctrlTermDup =
      some (⟨[.regular 0 ∅], 0, ∅⟩,
        some ⟨[0], Preterm.applyArgs (.term 1)
          [Preterm.applyArgs (.term 0) [.var 1, .var 0],
           Preterm.applyArgs (.term 0) [.var 1, .var 0]]⟩) := by
    unfold Statements.termDecl
    simp only [ctrlTermDup, Statements.context, Statements.binder, Statements.boundPositions,
      List.zipIdx, List.filter, List.map, Bool.false_eq_true, ↓reduceIte, Finset.image_empty,
      bind, Option.bind, pure]
    decide +kernel
  have hax : Statements.theoremDecl ctrlUnifyTerms ctrlUnifyAxEntry =
      some ⟨[.regular 0 ∅], [.var 0], .var 0⟩ := by
    simp [Statements.theoremDecl, Statements.context, Statements.binder, Statements.boundPositions,
      Statements.decodeExpr, Statements.initial, Statements.decodeHyps, ctrlUnifyAxEntry]
  have hctx : Statements.context ctrlUnifyAxEntry.args = [.regular 0 ∅] := by
    simp [Statements.context, Statements.binder, Statements.boundPositions, ctrlUnifyAxEntry]
  have hok : (specVerifyBytesUnify? ctrlUnifyMm0Bytes ctrlUnifyTerms ctrlUnifyCmds).isSome = true := by
    simp only [ctrlUnifyCmds, specVerifyBytesUnify?, specRunUnifyCmds?, specStepUnifyCmd?,
      htd0, htd1, htd2, hax, hctx, stepDefBytesUnify, stepThmBytesUnify, checkExpr_eq_K]
    decide +kernel
  cases h : specVerifyBytesUnify? ctrlUnifyMm0Bytes ctrlUnifyTerms ctrlUnifyCmds with
  | none => simp [h] at hok
  | some p =>
      rcases p with ⟨theory, decls⟩
      obtain ⟨entries, hmean, _, _, _, hwf, _⟩ := specVerifyBytesUnify?_sound h
      exact ⟨rfl, theory, decls, entries, rfl, hmean, hwf⟩

/-- **Negative Control 1 (D.0 Associativity Conflict):** `infixl` and `infixr` at the same
precedence level are rejected. -/
theorem ctrl_d3_neg_assoc_conflict :
    specVerifyBytes?
      (strBytes "provable sort wff; term a (p q: wff): wff; term b (p q: wff): wff; infixl a: $+$ prec 25; infixr b: $*$ prec 25;")
      [⟨.sort 0 wffInfo, false⟩, ⟨.term 0 imDecl, false⟩, ⟨.term 1 imDecl, false⟩] = none := by
  decide +kernel

/-- **Negative Control 2 (D.0 Role Disjointness):** an infixy constant following a variable in a
general `notation` cannot subsequently be declared as a `prefix` head. -/
theorem ctrl_d3_neg_infixy_head :
    specVerifyBytes?
      (strBytes "provable sort wff; term f (p q: wff): wff; term g (p: wff): wff; notation f (p q: wff): wff = ($[$:50) p ($|$:50) q; prefix g: $|$ prec 50;")
      [⟨.sort 0 wffInfo, false⟩, ⟨.term 0 imDecl, false⟩, ⟨.term 1 notDecl, false⟩] = none := by
  decide +kernel

/-- **Negative Control 3 (Strict Sort Modifier Order):** `strict pure sort wff;` is rejected. -/
theorem ctrl_d3_neg_sort_mod_order :
    specVerifyBytes?
      (strBytes "strict pure sort wff;")
      [⟨.sort 0 ⟨true, true, false, false⟩, false⟩] = none := by
  decide +kernel

/-- **Negative Control 4 (D.3a Binder Tightening — `._`):** anonymous dummy `._` is rejected in `def`. -/
theorem ctrl_d3_neg_dot_blank :
    specVerifyBytes?
      (strBytes "provable sort wff; def d (._: wff): wff;")
      [⟨.sort 0 wffInfo, false⟩, ⟨.definition 0 ⟨[], 0, ∅⟩ ⟨[], .var 0⟩, false⟩] = none := by
  decide +kernel

/-- **Negative Control 5 (D.3a Binder Tightening — `{_: s}` outside `def`):** blank bound variable
in `term` is rejected. -/
theorem ctrl_d3_neg_curly_blank_term :
    specVerifyBytes?
      (strBytes "provable sort wff; term t {_: wff}: wff;")
      [⟨.sort 0 wffInfo, false⟩, ⟨.term 0 ⟨[.bound 0], 0, ∅⟩, false⟩] = none := by
  decide +kernel

/-- **Negative Control 6 (D.3a Binder Tightening — Variable Group After Hypothesis):** variable
group after a hypothesis binder in `axiom` is rejected. -/
theorem ctrl_d3_neg_var_after_hyp :
    specVerifyBytes?
      (strBytes "provable sort wff; axiom a (p: wff) (h: $ p $) (q: wff): $ p $;")
      [⟨.sort 0 wffInfo, false⟩, ⟨.axiomDecl 0 ⟨[.regular 0 ∅, .regular 0 ∅], [.var 0], .var 0⟩, false⟩] = none := by
  decide +kernel

/-- **Negative Control 7 (Mismatched Sort Modifiers & Unconsumed Spec Declaration):**
both mismatched sort flags and trailing/unconsumed declarations are rejected. -/
theorem ctrl_d3_neg_mismatch_and_unconsumed :
    specVerifyBytes? (strBytes "provable sort wff;") [⟨.sort 0 natInfo, false⟩] = none ∧
    specVerifyBytes? (strBytes "provable sort wff; sort nat;") [⟨.sort 0 wffInfo, false⟩] = none ∧
    specVerifyBytes? (strBytes "provable sort wff; bogus") [⟨.sort 0 wffInfo, false⟩] = none := by
  decide +kernel

/-- **Negative Control 8 (`input`/`output`/`import` & Stage 0 Forbidden Bytes):**
I/O directives, `import`, and forbidden bytes (`\r`, `\t`, NUL, invalid UTF-8 `0xFF`) are rejected. -/
theorem ctrl_d3_neg_io_and_stage0 :
    specVerifyBytes? (strBytes "input string: $ a $;") [] = none ∧
    specVerifyBytes? (strBytes "output string: $ a $;") [] = none ∧
    specVerifyBytes? (strBytes "import \"foo.mm0\";") [] = none ∧
    specVerifyBytes? (strBytes "provable sort wff;\r\n") [⟨.sort 0 wffInfo, false⟩] = none ∧
    specVerifyBytes? (strBytes "\tprovable sort wff;") [⟨.sort 0 wffInfo, false⟩] = none ∧
    specVerifyBytes? ([0xFF] ++ strBytes "provable sort wff;") [⟨.sort 0 wffInfo, false⟩] = none := by
  decide +kernel

/-- **Negative Control 9 (Wrong Axiom Payload Rejected):** proof declaration claiming a different
conclusion than the `.mm0` specification is rejected. -/
theorem ctrl_d3_neg_wrong_axiom :
    specVerifyBytes?
      (strBytes "provable sort wff; axiom ax (p q: wff): $ p $;")
      [⟨.sort 0 wffInfo, false⟩,
       ⟨.axiomDecl 0 ⟨[.regular 0 ∅, .regular 0 ∅], [], .var 1⟩, false⟩] = none := by
  decide +kernel

end Mettapedia.Languages.MM0.SpecParserSoundness

end
