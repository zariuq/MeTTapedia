module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EliminationShape
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The result of a fieldless constructor

To activate K the declaration must have one constructor with no
fields. A nonempty list of result indices is allowed. At the higher
order interface the head is the locally bound former, and each
index must come from outside its binder.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace AppliedFamily

open Elimination (appliedAt under)

def sites : List Nat := evaluated% (["AppliedType", "AppliedIndex"].map names.idxOf)
theorem covers : Focus.Covers (judgment% "applied") sites [] (fun _ => false) where
  all := by kernel_reflexivity
  other := by simp

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

def ask (c : T B (expr :: Ω) expr) : J B Ω := appliedAt noSorts c

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def rootRule : Rule :=
  .mk [] (scope (names := []) []) ([], ask (.var .zero))

def nextRule : Rule :=
  let env : ParametricSource.Environment (withRules logicText sourceRules) (Parameter []) :=
    scope (names := []) [("F", .arrow expr expr), ("i",expr)] [("F",1),("F",1),("F",0),("i",0)]
  let E : ParametricSource.Environment (withRules logicText sourceRules) (Parameter []) :=
    { env with captures :=
      [("F",⟨[expr],[expr],List.suffix_rfl⟩), ("i",⟨[expr],[expr],List.suffix_rfl⟩)] }
  let f : T (unknowns E) [expr] expr := .op (.inr (.mk (0 : Fin 2))) (.cons (.var .zero) .nil)
  let i : T (unknowns E) [expr] expr := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (ask f)], ask (appAt noSorts f i))

abbrev bothRules := [rootRule,nextRule]

theorem read : readings (withRules logicText sourceRules) = .ok bothRules := by kernel_reflexivity

theorem present : bothRules = (part (found logicText) sites).map (·.within sourceRules) := by
  have inside : ∀ i ∈ sites, i < logicText.rules.length := by
    have result : sites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))

end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

section
variable (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)

theorem root_use
    (θ : OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (unknowns rootRule.scope)).arity
      B.arity Ω) :
    ((∀ p ∈ rootRule.body.1, GuardedPremises.Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, GuardedPremises.supply θ (unit B) (empty B) (SortInstantiation.atContext σ rootRule.body.2)⟩) ↔
      D ⟨Ω,hs,ask (.var .zero)⟩ := by
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := appliedAt (image σ) (.var .zero)) (by kernel_rfl)
    (by rw [sorts_none (image σ)]; rfl)

theorem next_use
    (θ : OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (unknowns nextRule.scope)).arity
      B.arity Ω) :
    let f : T B (expr :: Ω) expr := kernel! θ (0 : Fin 2)
    let i : T B Ω expr := kernel! θ (1 : Fin 2)
    ((∀ p ∈ nextRule.body.1, GuardedPremises.Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, GuardedPremises.supply θ (unit B) (empty B) (SortInstantiation.atContext σ nextRule.body.2)⟩) ↔
      (D ⟨Ω,hs,ask f⟩ → D ⟨Ω,hs,ask (appAt noSorts f (under i))⟩) := by
  intro f i
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, appliedAt (image σ) (writtenAtVar f)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := appliedAt (image σ) (appAt (image σ) (writtenAtVar f) (writtenBelow expr i)))
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenAtVar_eq,writtenBelow_eq]; rfl)
end

omit [DecidableEq V] in
structure Introduces (D : Query Judged B → Prop) : Prop where
  root : ∀ {Γ} {hs : Facts Judged B Γ}, D ⟨Γ,hs,ask (.var .zero)⟩
  next : ∀ {Γ} {hs : Facts Judged B Γ} {f i}, D ⟨Γ,hs,ask f⟩ →
    D ⟨Γ,hs,ask (appAt noSorts f (under i))⟩

variable (C) in
theorem intro_iff :
    (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔ Introduces D := by
  have within : (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔
      (∀ r ∈ bothRules, r.Holds B C D) := by
    rw [present,List.forall_mem_map]
    rfl
  rw [within]
  simp only [bothRules, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro Γ hs
      exact (root_use hs noSorts (fun i => Fin.elim0 i)).mp (a _ _ _ hs)
    · intro Γ hs f i h
      exact (next_use hs noSorts (two (kernel! f) (kernel! i))).mp (b _ _ _ hs) h
  · intro step
    exact ⟨fun _ σ θ hs => (root_use hs σ θ).mpr step.root,
      fun _ σ θ hs => (next_use hs σ θ).mpr step.next⟩

theorem introduces (d : (pageOf logicText).Closed B D) : Introduces D := by
  obtain ⟨C⟩ := exists_interpretation B
  have hs := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr d))).2
  exact (intro_iff C).mp (fun r mem => hs r (mem_of_part mem))

omit [DecidableEq V] in
inductive Spine : T B (expr :: Ω) expr → Prop where
  | root : Spine (.var .zero)
  | next {f} (i : T B Ω expr) : Spine f → Spine (appAt noSorts f (under i))

omit [DecidableEq V] in
def Clear (j : J B Ω) : Prop := j.head.index ≠ .inl (judgment% "applied")

omit [DecidableEq V] in
def Recovers (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Clear a) →
    ∀ f, q.conclusion = ask f → Spine f

omit [DecidableEq V] in
theorem clear_recovers {q : Query Judged B} (h : Clear q.conclusion) : Recovers q :=
  fun _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Recovers q) := by
  obtain ⟨C⟩ := exists_interpretation B
  refine covers.closed C d (fun mem hs => clear_recovers (hs _ mem) hs)
    (fun q apart => clear_recovers apart) (by simp) ((intro_iff C).mpr ?_)
  constructor
  · intro Γ hs
    refine ⟨(introduces d).root, fun _ _ eq => ?_⟩
    cases eq
    exact .root
  · intro Γ hs f i h
    refine ⟨(introduces d).next h.1, fun clear _ eq => ?_⟩
    cases eq
    exact .next i (h.2 clear f rfl)

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}

theorem applied_iff (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (c : T B (expr :: Ω) expr) : From A ⟨Ω, hs, ask c⟩ ↔ Spine c := by
  constructor
  · intro h
    refine (h _ (closed (D := From A) (pageOf logicText).derivesBy_closed) ?_).2 localFacts c rfl
    intro ps q rule all
    refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), clear_recovers ?_⟩
    rcases rule with law | line
    · cases law
      nofun
    · cases line with
      | line _ hit => exact clean _ hit
  · intro h
    have intro := introduces (D := From A) (pageOf logicText).derivesBy_closed
    induction h with
    | root => exact intro.root
    | next _ _ ih => exact intro.next ih

section Shape

open Mettapedia.Languages.Lean

/-- Apply the bound former to indices from the surrounding context.
A constructor may have many return indices and still have no fields. -/
noncomputable def applyIndices (f : T B (expr :: Ω) expr) (is : List (T B Ω expr)) :=
  is.foldl (fun g i => appAt noSorts g (under i)) f

omit [DecidableEq V] in
theorem Spine.apply {f : T B (expr :: Ω) expr} (h : Spine f) (is : List (T B Ω expr)) :
    Spine (applyIndices f is) := by
  induction is generalizing f with
  | nil => exact h
  | cons i is ih => exact ih (.next i h)

omit [DecidableEq V] in
theorem no_field (a : T B (expr :: Ω) expr) (b : T B (expr :: expr :: Ω) expr) :
    ¬ Spine (field a b) := by
  intro h
  generalize eq : field a b = c at h
  cases h <;> cases eq

/-- Only the outer shape is inspected. At the first field both its
domain and everything underneath it may be arbitrary. In the case
of no fields every return index must be outside the former's binder. -/
structure Display (B : Frame (Constructor.signature Terms V)) (Ω : List (Ty H V)) where
  index : Spec.Expr → T B Ω expr
  domain : Spec.Field → T B (expr :: Ω) expr
  body : Spec.Constructor → T B (expr :: expr :: Ω) expr

noncomputable def Display.outer (d : Display B Ω) (c : Spec.Constructor) :
    T B (expr :: Ω) expr :=
  match c.fields with
  | [] => applyIndices (.var .zero) (c.ret.map d.index)
  | a :: _ => field (d.domain a) (d.body c)

theorem outer_iff (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (view : Display B Ω) (c : Spec.Constructor) :
    From A ⟨Ω, hs, appliedAt noSorts (view.outer c)⟩ ↔ c.fields = [] := by
  change From A ⟨Ω, hs, ask (view.outer c)⟩ ↔ _
  rw [applied_iff clean localFacts]
  unfold Display.outer
  cases c.fields with
  | nil => exact iff_of_true (Spine.root.apply _) rfl
  | cons a rest => exact iff_of_false (no_field _ _) (by nofun)

private theorem genuinely_new {S : Mettapedia.OSLF.Binding.Signature} {Γ : Ctx S} {s : S.Srt}
    (i : Term S Γ s) : (Term.var .zero : Term S (s :: Γ) s) ≠ weaken i := by
  intro eq
  cases i <;> cases eq

omit [DecidableEq V] in
/-- The extra argument here mentions the very former being defined.
No weakening of an outside index can produce that argument. -/
theorem self_index :
    ¬ Spine (B := B) (Ω := Ω) (appAt noSorts (.var .zero) (.var .zero)) := by
  intro h
  generalize eq : appAt noSorts (.var .zero) (.var .zero) = c at h
  cases h with
  | root => cases eq
  | @next f i =>
    have inj {g g' a a' : T B (expr :: Ω) expr} :
        appAt noSorts g a = appAt noSorts g' a' → a = a' := by
      intro e
      cases e
      rfl
    exact genuinely_new (S := ParametricSource.ParameterTerms Terms B) i (inj eq)

end Shape

section Specification

open Mettapedia.Languages.Lean
open FieldLevels (origin ambient)

variable (X : Places V) (M : Places B.Names) (I : GuardedPremises.Interpretation B)
    (Δ : List (Ty H V)) {U : Nat}
    {locals : Facts Judged B (LevelAgreement.context Δ U)}
    (lines : ∀ j, A j → Clear j ∧ Elimination.Clear j ∧ LevelAgreement.separate j)
    (safe : ∀ j ∈ locals, Clear j ∧ Elimination.Clear j ∧ LevelAgreement.separate j)

include X M

omit [DecidableEq V] in
include safe in
theorem clean_environment : ∀ j ∈ ambient X M Δ locals, Clear j := by
  intro j hj
  rcases List.mem_append.mp hj with param | other
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp param
    nofun
  · exact (safe j other).1

include I lines safe

/-- After common parameters, varying the record marker or the
elimination mode under K cannot change the singleton test. -/
theorem k_iff (d : InductDecl) (ty : InductiveType) (flags : Features)
    (sole : d.types = [ty]) (wf : d.resultLevel.WF U)
    (t : T B (LevelAgreement.context Δ U) expr)
    (view : Display B (LevelAgreement.context Δ U))
    (tag : T B (LevelAgreement.context Δ U) elimination) :
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
        Elimination.ask (origin X M Δ U d.resultLevel)
          (Elimination.closedBlock t (Elimination.shape view.outer ty flags)) (withK tag)⟩ ↔
      Block.kTarget d = true := by
  have clean := Elimination.Permissions.clean_environment X M Δ (fun j h => (safe j h).2)
  rw [← from_iff I, Elimination.k_shape (fun j h => (lines j h).2.1) clean,
    Elimination.Permissions.at_zero X M I Δ (fun j h => (lines j h).2) (fun j h => (safe j h).2) wf]
  have app (c : Spec.Constructor) := outer_iff (fun j h => (lines j h).1)
    (clean_environment X M Δ safe) view c
  simp only [app,Block.kTarget,sole,Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  cases ty.ctors with
  | nil => simp
  | cons c cs => cases cs <;> simp

/-- A single declaration's explicit elimination request, retaining
the consistency check that its tag cannot express. Projections and
eta must independently be checked against the shape and recursion. -/
theorem explicit_iff (d : InductDecl) (ty : InductiveType) (flags : Features)
    (sole : d.types = [ty]) (wf : d.resultLevel.WF U)
    (project : flags.projections = true → ty.ctors.length = 1)
    (expand : flags.eta = true → flags.projections = true)
    (t : T B (LevelAgreement.context Δ U) expr)
    (view : Display B (LevelAgreement.context Δ U)) :
    (DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
        Elimination.ask (origin X M Δ U d.resultLevel)
          (Elimination.closedBlock t (Elimination.shape view.outer ty flags))
          (EquationPermission.policy .v438 flags)⟩ ∧
        (flags.impredicative = true → flags.large = false)) ↔
      (flags.impredicative = true → d.resultLevel ≈ .zero) ∧
      (flags.k = true → Block.kTarget d = true) ∧
      (flags.large = true → Features.Large d ty flags) := by
  cases hk : flags.k with
  | false =>
    rw [Elimination.Permissions.ordinary_iff X M I Δ (fun j h => (lines j h).2)
      (fun j h => (safe j h).2) t view.outer ty flags project expand d sole wf hk]
    simp
  | true =>
    have mode : EquationPermission.policy (B := B) (Γ := LevelAgreement.context Δ U) .v438 flags =
        withK (EquationPermission.kind flags) := by
      simp [EquationPermission.policy,hk,EquationPermission.annotate]
    rw [mode,k_iff X M I Δ lines safe d ty flags sole wf t view]
    constructor
    · rintro ⟨singleton,consistent⟩
      have parts := singleton
      simp only [Block.kTarget,sole,Bool.and_eq_true,decide_eq_true_eq] at parts
      refine ⟨fun _ => parts.1,fun _ => singleton,fun large => ?_⟩
      have pred : flags.impredicative = false := by
        apply Bool.eq_false_iff.mpr
        exact fun imp => Bool.false_ne_true ((consistent imp).symm.trans large)
      refine ⟨pred,.inr ⟨by rw [sole]; rfl, .inr ⟨?_,.inr hk⟩⟩⟩
      obtain ⟨_,possible⟩ := parts
      cases h : ty.ctors with
      | nil => simp [h] at possible
      | cons c cs => cases cs with
        | nil => rfl
        | cons => simp [h] at possible
    · rintro ⟨_,single,elim⟩
      exact ⟨single rfl,fun imp => Bool.eq_false_iff.mpr fun big =>
        Bool.false_ne_true ((elim big).1.symm.trans imp)⟩

end Specification

end AppliedFamily
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
