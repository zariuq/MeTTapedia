module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackTerms
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The local cases of the converse for open conversion

Induct over the clauses of the authored logic. An equality premise
carries an interpretation at every matching telescope. For other
premises we retain the original source judgment, which still permits
inversion of name, level and projection information.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace CoreReadback

noncomputable section

/-- All claims use the same public dictionary at the root. -/
structure Book (N : Type) (U : Nat) where
  places : Places N
  names : Name → Prop
  theory : Revision.Theory
  safety : DefinitionSafety
  root : Scope (Names N) (params U)
  old : Library N
  rule : ReadbackTerms.LocalRule

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {a b w : TermAt N Ω} {env : Scope (Names N) Ω} {Γ : List LocalDecl}

def localRules :=
  LocalBinding.sites ++ FieldSorting.sites ++ ApplicationJudgment.sites ++
    ProductJudgment.sites ++ BinderDischarge.sites ++ ScopedConversion.sites

def constants : List Nat := evaluated% (["Constant","Unfold"].map names.idxOf)
def equations : List Nat := evaluated% (["Computation"].map names.idxOf)
def records : List Nat := evaluated% (["FieldOf","FieldComputation","Extensionality"].map names.idxOf)
def quotient : List Nat := evaluated% (["LiftOfClass"].map names.idxOf)
def arithmetic : List Nat := evaluated%
  (["Number","NumberZero","NumberNext","Precedes","PrecedesZero","Computes","ComputesResidue",
    "ComputesLogarithm","IsEqual","IsLess","IsGreater","IsAtMost","IsNotAtMost","PlusZero",
    "PlusNext","IteratedTranslation"].map names.idxOf)
def strings : List Nat := evaluated%
  (["Sequence","Encoding","LiteralValue","LiteralData"].map names.idxOf)

def primitives := constants ++ equations ++ records ++ quotient ++ arithmetic ++ strings

theorem cover : Focus.Covers (judgment% "eq") (localRules ++ primitives) [] (fun _ => false) :=
  ⟨by kernel_reflexivity,by simp⟩

namespace Book

variable (R : Book N U)

abbrev Context (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω) (Γ : List LocalDecl)
    (D : ReadbackScope.Reader N U R.names := ReadbackScope.printed N U R.names) :=
  ReadbackTerms.Context R.places U R.names R.theory R.safety R.rule env hs Γ D

def Good (D : ReadbackScope.Reader N U R.names) (q : Query Judged (Names N)) : Prop :=
  ∀ a b w, q.conclusion = convert a b w →
    ReadbackTerms.Valid R.places U R.names R.theory R.safety R.rule R.root q.hypotheses a b w D

abbrev Strong (D : ReadbackScope.Reader N U R.names) (q : Query Judged (Names N)) :=
  From (Issued R.old) q ∧ R.Good D q

def Steps (C : GuardedPremises.Interpretation (Names N)) (sites : List Nat)
    (D : ReadbackScope.Reader N U R.names := ReadbackScope.printed N U R.names) :=
  ∀ r ∈ part (found logicText) sites, r.Holds (Names N) C (R.Strong D)

variable {D : ReadbackScope.Reader N U R.names}

theorem use (h : R.Strong D ⟨Ω,hs,convert a b w⟩) :
    ReadbackTerms.Valid R.places U R.names R.theory R.safety R.rule R.root hs a b w D := h.2 _ _ _ rfl

theorem keep (h : From (Issued R.old) ⟨Ω,hs,convert a b w⟩)
    (read : ReadbackTerms.Valid R.places U R.names R.theory R.safety R.rule R.root hs a b w D) :
    R.Strong D ⟨Ω,hs,convert a b w⟩ := by
  refine ⟨h,?_⟩
  intro x y A eq
  cases eq
  exact read

theorem closed : (pageOf logicText).Closed (Names N) (From (Issued R.old)) :=
  (pageOf logicText).derivesBy_closed

variable (C : GuardedPremises.Interpretation (Names N))

theorem append {left right : List Nat} (first : R.Steps C left D) (second : R.Steps C right D) :
    R.Steps C (left ++ right) D := by
  unfold Steps part
  rw [List.filterMap_append,List.forall_mem_append]
  exact ⟨first,second⟩

theorem lookup : R.Steps C LocalBinding.sites D := by
  unfold Steps
  rw [Introductions.selected LocalBinding.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (LocalBinding.use hs σ θ).mpr fun h => R.keep ?_ ?_
  · exact LocalBinding.lookup (LocalSubstitution.lookup_iff.mp h.1)
  · exact fun ⦃_ _⦄ _ ctx => ReadbackTerms.variableAt ctx.toState h.1

theorem levels : R.Steps C FieldSorting.sites D := by
  unfold Steps
  rw [Introductions.selected FieldSorting.read (by kernel_reflexivity) C]
  simp only [FieldSorting.both,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · intro Ω σ θ hs
    refine (FieldSorting.sort_use hs σ θ).mpr fun h => R.keep ?_ ?_
    · exact (FieldSorting.sort_use hs σ θ).mp ((FieldSorting.rules R.closed C).1 _ _ _ hs) h.1
    · exact fun ⦃_ _⦄ _ ctx => ReadbackTerms.sorts ctx.toState h.1
  · intro Ω σ θ hs
    refine (FieldSorting.conversion_use hs σ θ).mpr fun ⟨dom,val⟩ =>
      R.keep (FieldSorting.change_type R.closed dom.1 val.1) ?_
    exact fun ⦃_ _⦄ path ctx =>
      ReadbackTerms.change ctx.toState (R.use dom path ctx) (R.use val path ctx)

theorem application : R.Steps C ApplicationJudgment.sites D := by
  unfold Steps
  rw [Introductions.selected ApplicationJudgment.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (ApplicationJudgment.use hs σ θ).mpr fun ⟨fn,arg⟩ =>
    R.keep (ApplicationJudgment.derive R.closed fn.1 arg.1) ?_
  exact fun ⦃_ _⦄ path ctx =>
      ReadbackTerms.apply ctx.toState (R.use fn path ctx) (R.use arg path ctx)

theorem product : R.Steps C ProductJudgment.sites D := by
  unfold Steps
  rw [Introductions.selected ProductJudgment.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (ProductJudgment.use hs σ θ).mpr fun ⟨dom,body⟩ =>
    R.keep (ProductJudgment.derive R.closed dom.1 body.1) ?_
  exact fun ⦃_ _⦄ path ctx =>
      ReadbackTerms.forallE ctx.toState path ctx.entered ctx.guards (R.use dom path ctx) (R.use body)

theorem binders : R.Steps C BinderDischarge.sites D := by
  unfold Steps
  rw [Introductions.selected BinderDischarge.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  refine ⟨?_,?_,?_,?_⟩ <;> intro Ω σ θ hs
  · refine (BinderDischarge.reverse_use hs σ θ).mpr fun h =>
      R.keep (BinderDischarge.reverse R.closed h.1) ?_
    exact fun ⦃_ _⦄ path ctx => (R.use h path ctx).reverse
  · refine (BinderDischarge.compose_use hs σ θ).mpr fun ⟨first,second⟩ =>
      R.keep (BinderDischarge.compose R.closed first.1 second.1) ?_
    exact fun ⦃_ _⦄ path ctx =>
      ReadbackTerms.transitive ctx.toState (R.use first path ctx) (R.use second path ctx)
  · refine (BinderDischarge.abstract_use hs σ θ).mpr fun ⟨dom,body⟩ =>
      R.keep (BinderDischarge.abstracted R.closed dom.1 body.1) ?_
    exact fun ⦃_ _⦄ path ctx =>
      ReadbackTerms.lambda ctx.toState path ctx.entered ctx.guards (R.use dom path ctx) (R.use body)
  · refine (BinderDischarge.beta_use hs σ θ).mpr fun ⟨body,arg⟩ =>
      R.keep (BinderDischarge.beta R.closed body.1 arg.1) ?_
    exact fun ⦃_ _⦄ path ctx =>
      ReadbackTerms.beta ctx.toState path ctx.entered ctx.guards (R.use body) (R.use arg path ctx)

theorem scoped_rules : R.Steps C ScopedConversion.sites D := by
  unfold Steps
  rw [Introductions.selected ScopedConversion.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro Ω σ θ hs
  · refine (ScopedConversion.eta_use hs σ θ).mpr fun fn =>
      R.keep (ScopedConversion.expand R.closed fn.1) ?_
    exact fun ⦃_ _⦄ path ctx =>
      ReadbackTerms.eta ctx.toState (R.use fn path ctx)
  · refine (ScopedConversion.irrelevance_use hs σ θ).mpr fun ⟨p,h,k⟩ =>
      R.keep (ScopedConversion.proofIrrel R.closed p.1 h.1 k.1) ?_
    exact fun ⦃_ _⦄ path ctx =>
      ReadbackTerms.irrelevant ctx.toState (R.use p path ctx) (R.use h path ctx)
      (R.use k path ctx)
  · refine (ScopedConversion.localValue_use hs σ θ).mpr fun h =>
      R.keep (ScopedConversion.lookup R.closed (LocalSubstitution.value_iff.mp h.1)) ?_
    exact fun ⦃_ _⦄ _ ctx => ReadbackTerms.valueAt ctx.toState h.1
  · refine (ScopedConversion.congruence_use hs σ θ).mpr fun ⟨dom,val,body⟩ =>
      R.keep (ScopedConversion.bind R.closed dom.1 val.1 body.1) ?_
    exact fun ⦃_ _⦄ path ctx =>
      ReadbackTerms.letE ctx.toState path ctx.entered ctx.guards (R.use dom path ctx) (R.use val path ctx) (R.use body)
  · refine (ScopedConversion.zeta_use hs σ θ).mpr fun ⟨val,body⟩ =>
      R.keep (ScopedConversion.reduce R.closed val.1 body.1) ?_
    exact fun ⦃_ _⦄ path ctx =>
      ReadbackTerms.zeta ctx.toState path ctx.entered ctx.guards (R.use val path ctx) (R.use body)

/-- All fourteen local rules, including fresh binders and local definitions. -/
theorem localSteps : R.Steps C localRules D :=
  R.append C (R.append C (R.append C (R.append C (R.append C
    (R.lookup C) (R.levels C)) (R.application C)) (R.product C)) (R.binders C)) (R.scoped_rules C)

theorem elsewhere (q : Query Judged (Names N))
    (other : q.conclusion.head.index ≠ .inl (judgment% "eq")) : R.Good D q := by
  intro a b w eq
  exact (other (by rw [eq]; rfl)).elim

theorem under_assumptions {j : J (Names N) Ω} (h : j ∈ hs) : R.Good D ⟨Ω,hs,j⟩ := by
  intro a b w eq env Γ path ctx
  change j = _ at eq
  exact (ctx.guards (show convert a b w ∈ hs by rw [← eq]; exact h)).2

/-- An induction principle for primitive extensions. Each non-local clause
may use its own source premises, together with the readings of equality
premises, even when they were derived using further non-local clauses. -/
theorem induct (registered : R.Steps C primitives D) {q : Query Judged (Names N)}
    (seen : From (Issued R.old) q) : R.Good D q := by
  have supported := cover.closed (E := R.Good D) C R.closed
    (R.under_assumptions (D := D)) (R.elsewhere (D := D)) (by simp) (R.append C (R.localSteps C) registered)
  refine (seen _ supported ?_).2
  intro ps goal law all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ law (fun a mem => (all a mem).1),R.elsewhere goal ?_⟩
  rcases law with test | line
  · cases test; nofun
  · cases line with
    | line _ hit => obtain ⟨_,_,rfl⟩ := hit; nofun

theorem recover (registered : R.Steps C primitives D)
    (path : D.path R.root env hs Γ) (ctx : R.Context env hs Γ D)
    (seen : From (Issued R.old) ⟨Ω,hs,convert a b w⟩) :
    ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w D :=
  R.induct C registered seen _ _ _ rfl path ctx

/-- A mismatch at a well-scoped query entails failure at an actual
primitive clause. Its premises are still supported in the same library. -/
theorem obstruction (path : D.path R.root env hs Γ)
    (ctx : R.Context env hs Γ D)
    (seen : From (Issued R.old) ⟨Ω,hs,convert a b w⟩)
    (bad : ¬ ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w D) :
    ∃ r ∈ part (found logicText) primitives, ∃ Δ σ θ localFacts,
      ¬ Goes C (R.Strong D) (Ω := Δ) localFacts r σ θ := by
  by_contra! h
  exact bad (R.recover C h path ctx seen)

end Book

end
end CoreReadback
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
