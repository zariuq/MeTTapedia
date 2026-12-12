module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.HOL.NativeVectorGuardedElimination
public import Mettapedia.Logic.HOL.Syntax.DecidableEq
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.HOL.NativeVectorEncodedConstructorControls
import all Init.Prelude

@[expose] public section

/-!
# Original Vec contexts with the constructed family guard

The operations are the previously checked encoded constructor and selected
projections. Both source contexts and the declared eliminator type are read
using the new guard. The earlier computation-only table lacks this family
entry and cannot read those dependent contexts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorComputationRows.GuardedFamily.Controls
open Mettapedia.Logic
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation TypedEquality.Annotated NativeNaturalVectorFamilies
local infixr:60 " ⇒ " => HOL.Ty.arr

deriving instance DecidableEq for EncodedConstructor.Controls.Const

def operations := EncodedConstructor.Controls.generated
abbrev Const := EncodedConstructor.Controls.Const
abbrev BaseSort := EncodedConstructor.Controls.BaseSort
def profile := EncodedConstructor.Controls.profile

def readContext (row : Row) :=
  AnnotatedPredicateReading.Reader.admitContext? (Programs.Annotated.church profile) (lexical operations)
    (Programs.Annotated.JudgmentReplay.decoder profile) (row.parameters operations)
    (EncodedConstructor.Controls.sourceContext row) (EncodedConstructor.Controls.contextCertificate row)

private theorem rename_familyCode {Γ Ξ : HOL.Ctx BaseSort} (rho : HOL.Rename BaseSort Γ Ξ) :
    HOL.rename rho (familyCode operations (Γ := Γ)) = familyCode operations (Γ := Ξ) := by
  simpa only [HOL.subst_ofRename] using subst_familyCode operations (HOL.Subst.ofRename rho)

private theorem weaken_weakenCtx {Γ : HOL.Ctx BaseSort} {σ τ : HOL.Ty BaseSort}
    (c : HOL.ClosedTerm Const τ) :
    HOL.weaken (σ := σ) (HOL.weakenCtx Γ c) = HOL.weakenCtx (σ :: Γ) c := by
  rw [HOL.weaken, ← HOL.subst_ofRename, HOL.subst_weakenCtx]

private theorem rename_weaken_weakenCtx {Γ : HOL.Ctx BaseSort} {σ τ : HOL.Ty BaseSort}
    (c : HOL.ClosedTerm Const τ) :
    HOL.rename (HOL.Rename.weaken (σ := σ)) (HOL.weakenCtx Γ c) = HOL.weakenCtx (σ :: Γ) c :=
  weaken_weakenCtx c

private theorem weakenCtx_full {Γ : HOL.Ctx BaseSort} (t : HOL.Ty BaseSort) :
    HOL.weakenCtx Γ (HOL.PredicateProducts.full (Const := Const) t) = HOL.PredicateProducts.full t := by
  let empty : HOL.Subst Const [] Γ := fun index => nomatch index
  exact (HOL.subst_weakenCtx empty _).symm.trans (HOL.PredicateProducts.subst_full empty t)

private theorem reads_nat {Γ : HOL.Ctx BaseSort} :
    AnnotatedPredicateReading.Reads (lexical operations) (Γ := Γ)
      (.const natName) (HOL.PredicateProducts.full operations.number) := by
  have h : (lexical operations).constCode? natName =
      some ⟨operations.number ⇒ .prop, HOL.PredicateProducts.full operations.number⟩ := by
    have h1 : natName ≠ vecName := by decide
    simp [lexical, Operations.lexicalReading, h1]
  rw [← weakenCtx_full]
  exact .constant h

private theorem reads_motiveHead {Γ : HOL.Ctx BaseSort} :
    AnnotatedPredicateReading.Reads (lexical operations) (Γ := Γ)
      (.head motiveHead) (HOL.PredicateProducts.full (operations.result ⇒ .prop)) := by
  have h : (lexical operations).headCode? motiveHead =
      some ⟨(operations.result ⇒ .prop) ⇒ .prop, HOL.PredicateProducts.full (operations.result ⇒ .prop)⟩ := by
    have h1 : motiveHead ≠ elementHead := by decide
    simp [lexical, h1]
  rw [← weakenCtx_full]
  exact .head h

private theorem reads_zero {Γ : HOL.Ctx BaseSort} :
    AnnotatedPredicateReading.Reads (lexical operations) (Γ := Γ)
      (.const zeroName) (HOL.weakenCtx Γ operations.zero) :=
  .constant (by
    have h1 : zeroName ≠ vecName := by decide
    have h2 : zeroName ≠ natName := by decide
    simp [lexical, Operations.lexicalReading, h1, h2])

private theorem reads_succ {Γ : HOL.Ctx BaseSort} :
    AnnotatedPredicateReading.Reads (lexical operations) (Γ := Γ)
      (.const succName) (HOL.weakenCtx Γ operations.successor) :=
  .constant (by
    have h1 : succName ≠ vecName := by decide
    have h2 : succName ≠ natName := by decide
    have h3 : succName ≠ zeroName := by decide
    simp [lexical, Operations.lexicalReading, h1, h2, h3])

private theorem reads_vnil {Γ : HOL.Ctx BaseSort} :
    AnnotatedPredicateReading.Reads (lexical operations) (Γ := Γ)
      (.const vnilName) (HOL.weakenCtx Γ operations.nilCode) :=
  .constant (by
    have h1 : vnilName ≠ vecName := by decide
    have h2 : vnilName ≠ natName := by decide
    have h3 : vnilName ≠ zeroName := by decide
    have h4 : vnilName ≠ succName := by decide
    simp [lexical, Operations.lexicalReading, h1, h2, h3, h4])

private theorem reads_vcons {Γ : HOL.Ctx BaseSort} :
    AnnotatedPredicateReading.Reads (lexical operations) (Γ := Γ)
      (.const vconsName) (HOL.weakenCtx Γ operations.consCode) :=
  .constant (by
    have h1 : vconsName ≠ vecName := by decide
    have h2 : vconsName ≠ natName := by decide
    have h3 : vconsName ≠ zeroName := by decide
    have h4 : vconsName ≠ succName := by decide
    have h5 : vconsName ≠ vnilName := by decide
    simp [lexical, Operations.lexicalReading, h1, h2, h3, h4, h5])

private def expectedNilDomain0 : HOL.Term Const [] (operations.elementPredicate ⇒ .prop) :=
  HOL.PredicateProducts.full operations.elementPredicate

private def expectedNilDomain1 : HOL.Term Const [operations.elementPredicate] (operations.motive ⇒ .prop) :=
  HOL.PredicateProducts.pi (HOL.PredicateProducts.full operations.number)
    (HOL.PredicateProducts.pi (.app (.app (familyCode operations) (.var (.vs .vz))) (.var .vz))
      (HOL.PredicateProducts.full (operations.result ⇒ .prop)))

private def expectedNilDomain2 :
    HOL.Term Const [operations.motive, operations.elementPredicate] (operations.result ⇒ .prop) :=
  basePredicate operations (.var (.vs .vz)) (.var .vz)

private def expectedNilDomain3 :
    HOL.Term Const [operations.result, operations.motive, operations.elementPredicate] (operations.method ⇒ .prop) :=
  methodPredicate operations (.var (.vs (.vs .vz))) (.var (.vs .vz))

private def expectedNilTelescope : HOL.PredicateContexts.Telescope Const (Row.nil.parameters operations) :=
  .snoc (.snoc (.snoc (.snoc .nil expectedNilDomain0) expectedNilDomain1) expectedNilDomain2) expectedNilDomain3

private theorem nil_reads0 : AnnotatedPredicateReading.Reads (lexical operations) (Γ := [])
    (.head elementHead) expectedNilDomain0 :=
  .head (closed := HOL.PredicateProducts.full operations.elementPredicate) (by simp [lexical])

private theorem nil_reads1 : AnnotatedPredicateReading.Reads (lexical operations)
    (Γ := [operations.elementPredicate])
    (liftTm (RussellTarski.substLevelsTm Programs.levels vecMotiveType)) expectedNilDomain1 := by
  change AnnotatedPredicateReading.Reads (lexical operations) (Γ := [operations.elementPredicate])
    (.pi (.const natName) (.pi (.app (.app (.const vecName) (.var 1)) (.var 0)) (.head motiveHead)))
    expectedNilDomain1
  exact .product reads_nat
    (.product (.application (.application (family_reads operations)
      (AnnotatedPredicateReading.Reads.var (Γ := [operations.number, operations.elementPredicate]) (.vs .vz)))
      (AnnotatedPredicateReading.Reads.var (Γ := [operations.number, operations.elementPredicate]) .vz))
      reads_motiveHead)

private theorem nil_reads2 : AnnotatedPredicateReading.Reads (lexical operations)
    (Γ := [operations.motive, operations.elementPredicate])
    (liftTm (RussellTarski.substLevelsTm Programs.levels vecNilCaseType)) expectedNilDomain2 := by
  change AnnotatedPredicateReading.Reads (lexical operations)
    (Γ := [operations.motive, operations.elementPredicate])
    (.app (.app (.var 0) (.const zeroName)) (.app (.const vnilName) (.var 1))) expectedNilDomain2
  exact .application (.application (.var .vz) reads_zero) (.application reads_vnil (.var (.vs .vz)))

private theorem nil_reads3 : AnnotatedPredicateReading.Reads (lexical operations)
    (Γ := [operations.result, operations.motive, operations.elementPredicate])
    (liftTm (RussellTarski.substLevelsTm Programs.levels vecConsCaseType)) expectedNilDomain3 := by
  let Γ6 : HOL.Ctx BaseSort := [operations.vector, operations.element, operations.number,
    operations.result, operations.motive, operations.elementPredicate]
  let Γ7 : HOL.Ctx BaseSort := operations.result :: Γ6
  have r3cod : AnnotatedPredicateReading.Reads (lexical operations) (Γ := Γ7)
      (.app (.app (.var 5) (.app (.const succName) (.var 3)))
        (.app (.app (.app (.app (.const vconsName) (.var 6)) (.var 3)) (.var 2)) (.var 1)))
      (HOL.weaken (.app (.app (.var (.vs (.vs (.vs (.vs .vz)))))
          (.app (HOL.weakenCtx Γ6 operations.successor) (.var (.vs (.vs .vz)))))
        (sourceCons operations (.var (.vs (.vs (.vs (.vs (.vs .vz))))))
          (.var (.vs (.vs .vz))) (.var (.vs .vz)) (.var .vz)))) := by
    have h : AnnotatedPredicateReading.Reads (lexical operations) (Γ := Γ7)
        (.app (.app (.var 5) (.app (.const succName) (.var 3)))
          (.app (.app (.app (.app (.const vconsName) (.var 6)) (.var 3)) (.var 2)) (.var 1)))
        (.app (.app (.var (.vs (.vs (.vs (.vs (.vs .vz))))))
            (.app (HOL.weakenCtx Γ7 operations.successor) (.var (.vs (.vs (.vs .vz))))))
          (.app (.app (.app (.app (HOL.weakenCtx Γ7 operations.consCode)
              (.var (.vs (.vs (.vs (.vs (.vs (.vs .vz)))))))) (.var (.vs (.vs (.vs .vz)))))
            (.var (.vs (.vs .vz)))) (.var (.vs .vz)))) :=
      .application (.application (.var (.vs (.vs (.vs (.vs (.vs .vz))))))
          (.application (reads_succ (Γ := Γ7)) (.var (.vs (.vs (.vs .vz))))))
        (.application (.application (.application (.application (reads_vcons (Γ := Γ7))
          (.var (.vs (.vs (.vs (.vs (.vs (.vs .vz)))))))) (.var (.vs (.vs (.vs .vz)))))
          (.var (.vs (.vs .vz)))) (.var (.vs .vz)))
    simpa only [sourceCons, HOL.weaken, HOL.rename, HOL.Rename.weaken, rename_weaken_weakenCtx] using h
  change AnnotatedPredicateReading.Reads (lexical operations)
    (Γ := [operations.result, operations.motive, operations.elementPredicate])
    (.pi (.const natName) (.pi (.var 3)
      (.pi (.app (.app (.const vecName) (.var 4)) (.var 1))
        (.pi (.app (.app (.var 4) (.var 2)) (.var 0))
          (.app (.app (.var 5) (.app (.const succName) (.var 3)))
            (.app (.app (.app (.app (.const vconsName) (.var 6)) (.var 3)) (.var 2)) (.var 1)))))))
    expectedNilDomain3
  let Γ4 : HOL.Ctx BaseSort := [operations.number, operations.result, operations.motive, operations.elementPredicate]
  let Γ5 : HOL.Ctx BaseSort := operations.element :: Γ4
  exact .product reads_nat (.product (AnnotatedPredicateReading.Reads.var (Γ := Γ4) (.vs (.vs (.vs .vz))))
    (.product (.application (.application (family_reads operations)
        (AnnotatedPredicateReading.Reads.var (Γ := Γ5) (.vs (.vs (.vs (.vs .vz))))))
        (AnnotatedPredicateReading.Reads.var (Γ := Γ5) (.vs .vz)))
      (.product (.application (.application (AnnotatedPredicateReading.Reads.var (Γ := Γ6) (.vs (.vs (.vs (.vs .vz)))))
          (AnnotatedPredicateReading.Reads.var (Γ := Γ6) (.vs (.vs .vz))))
          (AnnotatedPredicateReading.Reads.var (Γ := Γ6) .vz))
        r3cod)))

private theorem nil_context_reads : AnnotatedPredicateReading.ContextReads (lexical operations)
    (EncodedConstructor.Controls.sourceContext .nil) expectedNilTelescope :=
  .snoc (.snoc (.snoc (.snoc .nil nil_reads0) nil_reads1) nil_reads2) nil_reads3

private def expectedConsTelescope : HOL.PredicateContexts.Telescope Const (Row.cons.parameters operations) :=
  .snoc (.snoc (.snoc expectedNilTelescope (HOL.PredicateProducts.full operations.number))
    (.var (.vs (.vs (.vs (.vs .vz))))))
    (.app (.app (familyCode operations) (.var (.vs (.vs (.vs (.vs (.vs .vz))))))) (.var (.vs .vz)))

private theorem cons_context_reads : AnnotatedPredicateReading.ContextReads (lexical operations)
    (EncodedConstructor.Controls.sourceContext .cons) expectedConsTelescope := by
  have r6 : AnnotatedPredicateReading.Reads (lexical operations)
      (Γ := [operations.element, operations.number, operations.method, operations.result,
        operations.motive, operations.elementPredicate])
      (liftTm (RussellTarski.substLevelsTm Programs.levels (vecApp (.var 5) (.var 1))))
      (.app (.app (familyCode operations) (.var (.vs (.vs (.vs (.vs (.vs .vz))))))) (.var (.vs .vz))) := by
    change AnnotatedPredicateReading.Reads (lexical operations)
      (Γ := [operations.element, operations.number, operations.method, operations.result,
        operations.motive, operations.elementPredicate])
      (.app (.app (.const vecName) (.var 5)) (.var 1)) _
    exact .application (.application (family_reads operations) (.var (.vs (.vs (.vs (.vs (.vs .vz))))))) (.var (.vs .vz))
  exact .snoc (.snoc (.snoc nil_context_reads reads_nat) (.var (.vs (.vs (.vs (.vs .vz)))))) r6

private theorem readContext_nil_eq : readContext .nil =
    some ⟨expectedNilTelescope, nil_context_reads,
      TypedEquality.Annotated.Checking.checkContext_sound _ _ _
        (NativeVectorComputationRows.Controls.context_checked .nil)⟩ := by
  have hc : TypedEquality.Annotated.Checking.checkContext (Programs.Annotated.church profile)
      (Programs.Annotated.JudgmentReplay.decoder profile)
      (EncodedConstructor.Controls.sourceContext .nil)
      (EncodedConstructor.Controls.contextCertificate .nil) = true :=
    NativeVectorComputationRows.Controls.context_checked .nil
  have hr : AnnotatedPredicateReading.Reader.readContext? (lexical operations) (Row.nil.parameters operations)
      (EncodedConstructor.Controls.sourceContext .nil) = some ⟨expectedNilTelescope, nil_context_reads⟩ :=
    AnnotatedPredicateReading.Reader.readContext_complete nil_context_reads
  unfold readContext AnnotatedPredicateReading.Reader.admitContext?
  simp only [hc, ↓reduceDIte, hr, Option.map_some]

private theorem readContext_cons_eq : readContext .cons =
    some ⟨expectedConsTelescope, cons_context_reads,
      TypedEquality.Annotated.Checking.checkContext_sound _ _ _
        (NativeVectorComputationRows.Controls.context_checked .cons)⟩ := by
  have hc : TypedEquality.Annotated.Checking.checkContext (Programs.Annotated.church profile)
      (Programs.Annotated.JudgmentReplay.decoder profile)
      (EncodedConstructor.Controls.sourceContext .cons)
      (EncodedConstructor.Controls.contextCertificate .cons) = true :=
    NativeVectorComputationRows.Controls.context_checked .cons
  have hr : AnnotatedPredicateReading.Reader.readContext? (lexical operations) (Row.cons.parameters operations)
      (EncodedConstructor.Controls.sourceContext .cons) = some ⟨expectedConsTelescope, cons_context_reads⟩ :=
    AnnotatedPredicateReading.Reader.readContext_complete cons_context_reads
  unfold readContext AnnotatedPredicateReading.Reader.admitContext?
  simp only [hc, ↓reduceDIte, hr, Option.map_some]

theorem nil_context_admitted : (readContext .nil).isSome = true := by
  rw [readContext_nil_eq]; rfl
theorem cons_context_admitted : (readContext .cons).isSome = true := by
  rw [readContext_cons_eq]; rfl

theorem actual_guard_counts :
    (readContext .nil).map (fun result => result.code.hypotheses.length) = some 4 ∧
    (readContext .cons).map (fun result => result.code.hypotheses.length) = some 7 := by
  rw [readContext_nil_eq, readContext_cons_eq]
  simp [HOL.PredicateContexts.Telescope.hypotheses_length, Row.parameters]

def sourceEliminatorType : CTm Tower.Head 0 :=
  liftTm (RussellTarski.substLevelsTm Programs.levels vecEliminateType)
def typeReading := AnnotatedPredicateReading.Reader.infer? (lexical operations) [] sourceEliminatorType

private theorem result_reads : AnnotatedPredicateReading.Reads (lexical operations)
    (Γ := Row.nil.parameters operations)
    (liftTm (RussellTarski.substLevelsTm Programs.levels vecEliminateResultType))
    (resultPredicate operations (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz)))) := by
  let Γ5 : HOL.Ctx BaseSort := operations.number :: Row.nil.parameters operations
  let Γ6 : HOL.Ctx BaseSort := operations.vector :: Γ5
  change AnnotatedPredicateReading.Reads (lexical operations) (Γ := Row.nil.parameters operations)
    (.pi (.const natName) (.pi (.app (.app (.const vecName) (.var 4)) (.var 0))
      (.app (.app (.var 4) (.var 1)) (.var 0))))
    (resultPredicate operations (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz))))
  exact .product reads_nat
    (.product (.application (.application (family_reads operations)
        (AnnotatedPredicateReading.Reads.var (Γ := Γ5) (.vs (.vs (.vs (.vs .vz))))))
        (AnnotatedPredicateReading.Reads.var (Γ := Γ5) .vz))
      (.application (.application (AnnotatedPredicateReading.Reads.var (Γ := Γ6) (.vs (.vs (.vs (.vs .vz)))))
          (AnnotatedPredicateReading.Reads.var (Γ := Γ6) (.vs .vz)))
        (AnnotatedPredicateReading.Reads.var (Γ := Γ6) .vz)))

theorem declared_eliminator_type_read : typeReading.map Sigma.fst = some (operations.eliminatorType ⇒ .prop) := by
  have h : AnnotatedPredicateReading.Reads (lexical operations) (Γ := []) sourceEliminatorType
      (HOL.PredicateProducts.pi expectedNilDomain0
        (HOL.PredicateProducts.pi expectedNilDomain1
          (HOL.PredicateProducts.pi expectedNilDomain2
            (HOL.PredicateProducts.pi expectedNilDomain3
              (resultPredicate operations (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz)))))))) :=
    .product nil_reads0 (.product nil_reads1 (.product nil_reads2 (.product nil_reads3 result_reads)))
  unfold typeReading
  rw [AnnotatedPredicateReading.Reader.infer?_complete h]
  rfl

theorem old_context_table_refused :
    (AnnotatedPredicateReading.Reader.readContext? operations.lexicalReading (Row.nil.parameters operations)
      (EncodedConstructor.Controls.sourceContext .nil)).isNone = true := by
  have h0 : AnnotatedPredicateReading.Reader.readContext? operations.lexicalReading
      [operations.elementPredicate] (.snoc .nil (.head elementHead)) = none := by
    simp [AnnotatedPredicateReading.Reader.readContext?, AnnotatedPredicateReading.Reader.read?,
      Operations.lexicalReading]
  change (AnnotatedPredicateReading.Reader.readContext? operations.lexicalReading
    [operations.method, operations.result, operations.motive, operations.elementPredicate]
    (.snoc (.snoc (.snoc (.snoc .nil (.head elementHead))
      (liftTm (RussellTarski.substLevelsTm Programs.levels vecMotiveType)))
      (liftTm (RussellTarski.substLevelsTm Programs.levels vecNilCaseType)))
      (liftTm (RussellTarski.substLevelsTm Programs.levels vecConsCaseType)))).isNone = true
  simp only [AnnotatedPredicateReading.Reader.readContext?, h0, Option.bind_eq_bind, Option.bind_none,
    Option.isNone_none]

def exchangedParameters : HOL.Ctx BaseSort :=
  [operations.vector, operations.number, operations.element, operations.method,
    operations.result, operations.motive, operations.elementPredicate]

theorem exchanged_parameter_carriers_refused :
    (AnnotatedPredicateReading.Reader.readContext? (lexical operations) exchangedParameters
      (EncodedConstructor.Controls.sourceContext .cons)).isNone = true := by
  have hr : AnnotatedPredicateReading.Reader.readContext? (lexical operations) (Row.nil.parameters operations)
      (EncodedConstructor.Controls.sourceContext .nil) = some ⟨expectedNilTelescope, nil_context_reads⟩ :=
    AnnotatedPredicateReading.Reader.readContext_complete nil_context_reads
  have hn := AnnotatedPredicateReading.Reader.read?_complete (reads_nat (Γ := Row.nil.parameters operations))
  have hne : ¬ (HOL.Ty.arr operations.number .prop = HOL.Ty.arr operations.element .prop) := by
    intro h; cases h
  have hTail : AnnotatedPredicateReading.Reader.readContext? (lexical operations)
      (operations.element :: Row.nil.parameters operations)
      (.snoc (EncodedConstructor.Controls.sourceContext .nil) (.const natName)) = none := by
    simp only [AnnotatedPredicateReading.Reader.readContext?, hr, hn, Option.bind_eq_bind,
      Option.bind_some, hne, ↓reduceDIte]
  change (AnnotatedPredicateReading.Reader.readContext? (lexical operations)
    (operations.vector :: operations.number :: operations.element :: Row.nil.parameters operations)
    (.snoc (.snoc (.snoc (EncodedConstructor.Controls.sourceContext .nil) (.const natName)) (.var 4))
      (liftTm (RussellTarski.substLevelsTm Programs.levels (vecApp (.var 5) (.var 1)))))).isNone = true
  simp only [AnnotatedPredicateReading.Reader.readContext?, hTail, Option.bind_eq_bind,
    Option.bind_none, Option.isNone_none]

theorem original_nil_reading_preserved : AnnotatedPredicateReading.Reader.infer? (lexical operations)
    (Row.nil.parameters operations) (liftTm (Row.nil.rawLeft operations)) =
      some ⟨operations.result, Row.nil.leftCode operations⟩ :=
  AnnotatedPredicateReading.Reader.infer?_complete (original_rows_read operations .nil).1

theorem original_cons_reading_preserved : AnnotatedPredicateReading.Reader.infer? (lexical operations)
    (Row.cons.parameters operations) (liftTm (Row.cons.rawRight operations)) =
      some ⟨operations.result, Row.cons.rightCode operations⟩ :=
  AnnotatedPredicateReading.Reader.infer?_complete (original_rows_read operations .cons).2

def nilMembership := (algebra operations).nil_member (Γ := [operations.elementPredicate]) (Δ := []) (.var .vz)
theorem nil_membership_free : nilMembership.FunctionExtensionalityFree := (algebra operations).nil_member_free _

abbrev fields : HOL.Ctx BaseSort :=
  [operations.vector, operations.element, operations.number, operations.elementPredicate]
def A : HOL.Term Const fields operations.elementPredicate := .var (.vs (.vs (.vs .vz)))
def n : HOL.Term Const fields operations.number := .var (.vs (.vs .vz))
def h : HOL.Term Const fields operations.element := .var (.vs .vz)
def t : HOL.Term Const fields operations.vector := .var .vz
def premises : List (HOL.Formula Const fields) := [.app A h, (algebra operations).member A n t]

def consMembership : HOL.ProofSyntax Const premises
    ((algebra operations).member A (.app (HOL.weakenCtx fields operations.successor) n)
      ((algebra operations).consValue n h t)) :=
  (algebra operations).cons_member A n h t
    (.hyp (Δ := premises) ⟨0, by simp [premises]⟩)
    (.hyp (Δ := premises) ⟨1, by simp [premises]⟩)

theorem cons_membership_free : consMembership.FunctionExtensionalityFree := by
  unfold consMembership
  exact (algebra operations).cons_member_free _ _ _ _ _ _ True.intro True.intro

def familyReadback := family_apply (Δ := premises) operations A n t
theorem family_readback_free : familyReadback.FunctionExtensionalityFree := family_apply_free operations A n t

def sourceNilMembership := nil_member (Γ := [operations.elementPredicate]) (Δ := []) operations (.var .vz)
theorem source_nil_membership_free : sourceNilMembership.FunctionExtensionalityFree := nil_member_free operations _

def sourcePremises : List (HOL.Formula Const fields) := [.app A h, membership operations A n t]
def sourceConsMembership := cons_member (Δ := sourcePremises) operations A n h t
  (.hyp (Δ := sourcePremises) ⟨0, by simp [sourcePremises]⟩)
  (.hyp (Δ := sourcePremises) ⟨1, by simp [sourcePremises]⟩)

theorem source_cons_membership_free : sourceConsMembership.FunctionExtensionalityFree := by
  unfold sourceConsMembership
  exact cons_member_free operations _ _ _ _ _ _ True.intro True.intro

abbrev parameters := Row.nil.parameters operations

def parameterA : HOL.Term Const parameters operations.elementPredicate := .var (.vs (.vs (.vs .vz)))
def parameterP : HOL.Term Const parameters operations.motive := .var (.vs (.vs .vz))
def parameterZ : HOL.Term Const parameters operations.result := .var (.vs .vz)
def parameterS : HOL.Term Const parameters operations.method := .var .vz

def originalGuards : List (HOL.Formula Const parameters) :=
  ((readContext .nil).get nil_context_admitted).code.hypotheses

def motivePredicate := HOL.PredicateProducts.pi (HOL.PredicateProducts.full operations.number)
  (HOL.PredicateProducts.pi (.app (.app (familyCode operations) (HOL.weaken parameterA)) (.var .vz))
    (HOL.PredicateProducts.full (operations.result ⇒ .prop)))

theorem original_guard_list : originalGuards =
    [.app (methodPredicate operations parameterA parameterP) parameterS,
     .app (basePredicate operations parameterA parameterP) parameterZ,
     .app motivePredicate parameterP,
     .app (HOL.PredicateProducts.full operations.elementPredicate) parameterA] := by
  unfold originalGuards
  simp only [readContext_nil_eq, Option.get_some]
  simp only [expectedNilTelescope, expectedNilDomain0, expectedNilDomain1, expectedNilDomain2, expectedNilDomain3,
    motivePredicate, parameterA, parameterP, parameterZ, parameterS,
    HOL.PredicateContexts.Telescope.hypotheses, HOL.weakenHyps, List.map_cons, List.map_nil,
    HOL.weaken, HOL.rename, HOL.Rename.weaken, HOL.Rename.lift,
    rename_methodPredicate, rename_basePredicate, HOL.PredicateProducts.rename_pi,
    HOL.PredicateProducts.rename_full, rename_familyCode]

theorem original_method_guard : originalGuards[0]? =
    some (.app (methodPredicate operations parameterA parameterP) parameterS) := by
  rw [original_guard_list]; rfl

theorem original_base_guard : originalGuards[1]? =
    some (.app (basePredicate operations parameterA parameterP) parameterZ) := by
  rw [original_guard_list]; rfl

theorem original_result_reading : AnnotatedPredicateReading.Reader.infer? (lexical operations) parameters
    (liftTm (RussellTarski.substLevelsTm Programs.levels vecEliminateResultType)) =
      some ⟨_, resultPredicate operations parameterA parameterP⟩ :=
  AnnotatedPredicateReading.Reader.infer?_complete result_reads

def typingAssumptions :=
  EncodedConstructor.assumptions EncodedConstructor.Controls.raw EncodedConstructor.Controls.interface parameters ++ originalGuards

def typingRoots : RootEvidence operations parameters typingAssumptions := fun occurrence =>
  (encodedRoots EncodedConstructor.Controls.raw EncodedConstructor.Controls.interface parameters occurrence).mono
    (HOL.ProofSyntax.OccurrenceMap.appendRight _ originalGuards)

def baseMember : HOL.ProofSyntax Const typingAssumptions (.app (basePredicate operations parameterA parameterP) parameterZ) := by
  have bound : 1 < originalGuards.length := by rw [original_guard_list]; decide
  have same : originalGuards.get ⟨1, bound⟩ = .app (basePredicate operations parameterA parameterP) parameterZ := by
    simpa only [List.get_eq_getElem, List.getElem?_eq_getElem bound, Option.some.injEq] using original_base_guard
  exact (HOL.ProofSyntax.castIndices rfl same (.hyp ⟨1, bound⟩)).mono
    (HOL.ProofSyntax.OccurrenceMap.appendLeft _ originalGuards)

def methodMember : HOL.ProofSyntax Const typingAssumptions (.app (methodPredicate operations parameterA parameterP) parameterS) := by
  have bound : 0 < originalGuards.length := by rw [original_guard_list]; decide
  have same : originalGuards.get ⟨0, bound⟩ = .app (methodPredicate operations parameterA parameterP) parameterS := by
    simpa only [List.get_eq_getElem, List.getElem?_eq_getElem bound, Option.some.injEq] using original_method_guard
  exact (HOL.ProofSyntax.castIndices rfl same (.hyp ⟨0, bound⟩)).mono
    (HOL.ProofSyntax.OccurrenceMap.appendLeft _ originalGuards)

def dependentResult := result_typed operations parameterA parameterP parameterZ parameterS typingRoots baseMember methodMember

theorem dependent_result_free : dependentResult.FunctionExtensionalityFree := by
  apply result_typed_free
  · simp only [baseMember, HOL.ProofSyntax.functionExtensionalityFree_mono, HOL.ProofSyntax.functionExtensionalityFree_castIndices, HOL.ProofSyntax.FunctionExtensionalityFree]
  · simp only [methodMember, HOL.ProofSyntax.functionExtensionalityFree_mono, HOL.ProofSyntax.functionExtensionalityFree_castIndices, HOL.ProofSyntax.FunctionExtensionalityFree]
  · intro occurrence
    simpa only [typingRoots, HOL.ProofSyntax.functionExtensionalityFree_mono] using
      encodedRoots_free EncodedConstructor.Controls.raw EncodedConstructor.Controls.interface parameters occurrence

noncomputable def model := EncodedConstructor.Controls.model
def emptyValues : model.Valuation [] := fun index => nomatch index
noncomputable def elementValues : model.Valuation [operations.elementPredicate] :=
  model.extend (σ := operations.elementPredicate) emptyValues (fun _ => ULift.up True)
noncomputable def motiveValues : model.Valuation [operations.motive, operations.elementPredicate] :=
  model.extend (σ := operations.motive) elementValues (fun n _ r => ULift.up (r.down = n.down))
noncomputable def baseValues : model.Valuation [operations.result, operations.motive, operations.elementPredicate] :=
  model.extend (σ := operations.result) motiveValues (ULift.up 0)
noncomputable def parameterValues : model.Valuation parameters :=
  model.extend (σ := operations.method) baseValues (fun _ _ _ r => ULift.up (r.down + 1))

theorem original_guards_realizable : HOL.Soundness.SatisfiesHyps model parameterValues originalGuards := by
  intro formula member
  rw [original_guard_list] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · intro n _ _ h _ _ t _ _ r _ fits
    change r.down = n.down at fits
    change r.down + 1 = n.down + 1
    omega
  · rfl
  · intro n _ _ t _ _
    trivial
  · trivial

theorem typing_background_realizable : HOL.Soundness.SatisfiesHyps model parameterValues typingAssumptions := by
  intro formula member
  rcases List.mem_append.mp member with root | guard
  · rw [EncodedConstructor.assumptions_eq_closed] at root
    obtain ⟨closed, present, rfl⟩ := List.mem_map.mp root
    change (model.denote (HOL.weakenCtx parameters closed) parameterValues).down
    rw [model.denote_weakenCtx]
    exact EncodedConstructor.Controls.background_realizable closed present
  · exact original_guards_realizable formula guard

theorem dependent_result_valid :
    (model.denote (.app (resultPredicate operations parameterA parameterP)
      (appliedEliminator operations parameterA parameterP parameterZ parameterS)) parameterValues).down :=
  HOL.Soundness.extDerivation_sound dependentResult.erase (M := model) (ρ := parameterValues)
    (model.functionsRespectEqv_of_fullDomains (HOL.HenkinModel.fullDomains_standard _ _))
    (fun _ => trivial) typing_background_realizable

noncomputable def wrongMethodValues : model.Valuation parameters :=
  model.extend (σ := operations.method) baseValues (fun _ _ _ r => r)

theorem nonpreserving_method_refused :
    ¬ (model.denote (.app (methodPredicate operations parameterA parameterP) parameterS) wrongMethodValues).down := by
  intro claimed
  have emptyValid := HOL.Soundness.extDerivation_sound
    (nil_member (Γ := parameters) (Δ := []) operations parameterA).erase (M := model) (ρ := wrongMethodValues)
    (model.functionsRespectEqv_of_fullDomains (HOL.HenkinModel.fullDomains_standard _ _))
    (fun _ => trivial) (fun _ absent => nomatch absent)
  let n : HOL.Term Const parameters operations.number := HOL.weakenCtx parameters operations.zero
  let t : HOL.Term Const parameters operations.vector := .app (HOL.weakenCtx parameters operations.nilCode) parameterA
  let h : HOL.Term Const parameters operations.element := .app (HOL.weakenCtx parameters operations.head) t
  let premises : List (HOL.Formula Const parameters) :=
    [.app (methodPredicate operations parameterA parameterP) parameterS,
     .app parameterA h, membership operations parameterA n t,
     .app (.app (.app parameterP n) t) parameterZ]
  have proof := method_at (Δ := premises) operations parameterA parameterP parameterS n h t parameterZ
    (.hyp ⟨0, by simp [premises]⟩) (.hyp ⟨1, by simp [premises]⟩)
    (.hyp ⟨2, by simp [premises]⟩) (.hyp ⟨3, by simp [premises]⟩)
  have supported : HOL.Soundness.SatisfiesHyps model wrongMethodValues premises := by
    intro formula present
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl
    · exact claimed
    · trivial
    · exact emptyValid
    · rfl
  have impossible := HOL.Soundness.extDerivation_sound proof.erase (M := model) (ρ := wrongMethodValues)
    (model.functionsRespectEqv_of_fullDomains (HOL.HenkinModel.fullDomains_standard _ _))
    (fun _ => trivial) supported
  change (0 : Nat) = 1 at impossible
  exact Nat.zero_ne_one impossible

#print axioms nil_context_admitted
#print axioms cons_context_admitted
#print axioms declared_eliminator_type_read
#print axioms exchanged_parameter_carriers_refused
#print axioms nil_membership_free
#print axioms cons_membership_free
#print axioms source_nil_membership_free
#print axioms source_cons_membership_free
#print axioms original_result_reading
#print axioms dependent_result_free
#print axioms typing_background_realizable
#print axioms dependent_result_valid
#print axioms nonpreserving_method_refused
end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorComputationRows.GuardedFamily.Controls

end
