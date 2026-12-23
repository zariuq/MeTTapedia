module

public import Mettapedia.Languages.OpenTheory.KernelInduction

/-!
# Further theorems are hypotheses

A user of HOL Light adds theorems to those that it starts from: the definitions of further constants and types, axioms,
and results that are already known. `library Θ` has the propositions of `Θ`, each as a theorem without hypotheses, and
`policy ⊔ library Θ` has them together with the axioms of `policy`.

`KernelProvable.closed_library_iff`: for propositions `Θ` without free variables, a sequent `A ⊢ p` is provable from
`policy ⊔ library Θ` exactly when `A, t₁, …, tₙ ⊢ p` is provable from `policy`, for finitely many type instances
`t₁, …, tₙ` of members of `Θ`. Several instances of one member can be needed: a theorem with a type variable can be used
at all types, but a hypothesis keeps its types, since INST_TYPE changes the hypotheses together with the conclusion.

`KernelProvable.library_iff` is the same for every library. A proposition with free variables is first closed: it proves
its universal closure, and the closure proves it (`KernelProvable.closure_iff`). This covers an axiom with free
variables, and the two theorems that a definition of a type returns, `abs (rep a) = a` and `P r = (rep (abs r) = r)`.
The closure is needed: as a theorem the variable `x` proves `F` (`KernelProvable.falsity_of_variable`), and as a
hypothesis it proves `F` only if `F` is provable without it (`KernelProvable.falsity_of_instances`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.OpenTheory

open Mettapedia.Logic
open CanonicalTerm (equalityDB)
open PrimitiveSentences (truthDB falsityDB)

/-! ## Closed terms -/

namespace DBTerm.HasNoFreeVariables

variable {term : DBTerm}

theorem not_occurs (closed : term.HasNoFreeVariables) (sourceVar : SourceVar) : ¬ FreeOccurrence sourceVar term := by
  induction closed with
  | const => nofun
  | bound => nofun
  | app _ _ hf hx =>
      intro occurs
      cases occurs with
      | appFunction occurs => exact hf occurs
      | appArgument occurs => exact hx occurs
  | abs _ ih =>
      intro occurs
      cases occurs with
      | absBody occurs => exact ih occurs

/-- A substitution changes a closed term only by its types. -/
theorem applyDB (closed : term.HasNoFreeVariables) (S : TermSubst) :
    S.applyDB term = (⟨S.types, []⟩ : TermSubst).applyDB term := by
  induction closed with
  | const => simp
  | bound => simp
  | app _ _ hf hx => rw [TermSubst.applyDB_app, TermSubst.applyDB_app, hf, hx]
  | abs _ ih => rw [TermSubst.applyDB_abs, TermSubst.applyDB_abs, ih]

theorem applied (closed : term.HasNoFreeVariables) (S : TermSubst) : (S.applyDB term).HasNoFreeVariables := by
  induction closed with
  | const => rw [TermSubst.applyDB_const]; exact .const
  | bound => rw [TermSubst.applyDB_bound]; exact .bound
  | app _ _ hf hx => rw [TermSubst.applyDB_app]; exact .app hf hx
  | abs _ ih => rw [TermSubst.applyDB_abs]; exact .abs ih

end DBTerm.HasNoFreeVariables

/-! ## Libraries without free variables -/

/-- The propositions `Θ` as theorems without hypotheses. -/
def library (Θ : CanonicalTerm → Prop) : AxiomPolicy := fun s => s.hyp = ∅ ∧ Θ s.concl

/-- The propositions `Θ` are closed: they have no free variables. They can have type variables. -/
def ClosedPropositions (Θ : CanonicalTerm → Prop) : Prop := ∀ t, Θ t → t.IsBool ∧ t.term.HasNoFreeVariables

/-- `t` is a type instance of a member of `Θ`. -/
def TypeInstance (Θ : CanonicalTerm → Prop) (t : CanonicalTerm) : Prop :=
  ∃ q, Θ q ∧ ∃ types : TypeSubst, t = (TypeCorrectTermSubstitution.ofTypes types).apply q

namespace TypeInstance

variable {Θ : CanonicalTerm → Prop}

/-- A member is an instance of itself. -/
theorem self {q : CanonicalTerm} (known : Θ q) : TypeInstance Θ q :=
  ⟨q, known, .empty, CanonicalTerm.ext_term (TermSubst.typeInstance_identity q.term).symm⟩

theorem closed (closed : ClosedPropositions Θ) {t : CanonicalTerm} (h : TypeInstance Θ t) :
    t.term.HasNoFreeVariables := by
  obtain ⟨q, known, types, rfl⟩ := h
  exact (closed q known).2.applied _

/-- A substitution turns an instance of a closed proposition into an instance. -/
theorem apply (closed : ClosedPropositions Θ) {t : CanonicalTerm} (h : TypeInstance Θ t)
    (S : TypeCorrectTermSubstitution) : TypeInstance Θ (S.apply t) := by
  obtain ⟨q, known, types, rfl⟩ := h
  refine ⟨q, known, types.compose S.raw.types, CanonicalTerm.ext_term ?_⟩
  exact (((closed q known).2.applied _).applyDB S.raw).trans (TermSubst.typeInstance_composition _ _ _)

/-- An instance of a theorem of the library is provable with the library. -/
theorem provable {policy : AxiomPolicy} (boolean : ∀ t, Θ t → t.IsBool) {t : CanonicalTerm} (h : TypeInstance Θ t) :
    KernelProvable (policy ⊔ library Θ) ∅ t.term := by
  obtain ⟨q, known, types, rfl⟩ := h
  exact (KernelProvable.axiom ⟨∅, q⟩ (.inr ⟨rfl, known⟩)
    ⟨boolean q known, fun _ mem => absurd mem (Finset.notMem_empty _)⟩).subst (.ofTypes types)

end TypeInstance

namespace KernelProvable

/-- What is provable is provable with a library. -/
theorem with_library {policy : AxiomPolicy} (Θ : CanonicalTerm → Prop) {hyp : Finset CanonicalTerm} {concl : DBTerm}
    (proved : KernelProvable policy hyp concl) : KernelProvable (policy ⊔ library Θ) hyp concl :=
  proved.of_axioms fun s given boolean => «axiom» s (.inl given) boolean

/-- **What is provable with a library of closed propositions is provable from finitely many type instances of them**,
taken as hypotheses. -/
theorem closed_library_iff {policy : AxiomPolicy} {Θ : CanonicalTerm → Prop} (closed : ClosedPropositions Θ)
    {hyp : Finset CanonicalTerm} {concl : DBTerm} :
    KernelProvable (policy ⊔ library Θ) hyp concl ↔
      ∃ used : Finset CanonicalTerm, (∀ t ∈ used, TypeInstance Θ t) ∧ KernelProvable policy (hyp ∪ used) concl := by
  constructor
  · have none : ∀ t ∈ (∅ : Finset CanonicalTerm), TypeInstance Θ t := fun _ mem => absurd mem (Finset.notMem_empty _)
    have both : ∀ {U V : Finset CanonicalTerm}, (∀ t ∈ U, TypeInstance Θ t) → (∀ t ∈ V, TypeInstance Θ t) →
        ∀ t ∈ U ∪ V, TypeInstance Θ t := fun hU hV t mem => (Finset.mem_union.mp mem).elim (hU t) (hV t)
    refine least (fun A p => ∃ used : Finset CanonicalTerm, (∀ t ∈ used, TypeInstance Θ t) ∧
      KernelProvable policy (A ∪ used) p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro s (given | ⟨without, known⟩) boolean
      · exact ⟨∅, none, («axiom» s given boolean).congr_hyp (Finset.union_empty _).symm⟩
      · refine ⟨{s.concl}, fun t mem => ?_, (assume s.concl boolean.1).congr_hyp ?_⟩
        · obtain rfl := Finset.mem_singleton.mp mem
          exact .self known
        · rw [without, Finset.empty_union]
    · exact fun t boolean => ⟨∅, none, (assume t boolean).congr_hyp (Finset.union_empty _).symm⟩
    · exact fun checked => ⟨∅, none, (refl checked).congr_hyp (Finset.union_empty _).symm⟩
    · rintro A B a b f g x y ⟨U, hU, hf⟩ ⟨V, hV, hx⟩
      exact ⟨U ∪ V, both hU hV, (mkComb hf hx).congr_hyp (Finset.union_union_union_comm _ _ _ _)⟩
    · rintro A B p q ⟨U, hU, hp⟩ ⟨V, hV, hq⟩
      refine ⟨U ∪ V, both hU hV, (deductAntisym p q hp hq).weaken (fun t mem => ?_) fun t mem => ?_⟩
      · simp only [Finset.mem_union, Finset.mem_erase] at mem ⊢
        tauto
      · have first := hp.hyp_isBool t
        have second := hq.hyp_isBool t
        simp only [Finset.mem_union, Finset.mem_erase] at mem first second
        tauto
    · rintro A B p q ⟨U, hU, h⟩ ⟨V, hV, hp⟩
      exact ⟨U ∪ V, both hU hV, (eqMp h hp).congr_hyp (Finset.union_union_union_comm _ _ _ _)⟩
    · rintro A ty l r v ⟨U, hU, h⟩ fresh
      refine ⟨U, hU, abs v h ?_⟩
      rintro ⟨t, mem, occurs⟩
      rcases Finset.mem_union.mp mem with mem | mem
      · exact fresh ⟨t, mem, occurs⟩
      · exact ((hU t mem).closed closed).not_occurs v occurs
    · exact fun checked => ⟨∅, none, (betaConv checked).congr_hyp (Finset.union_empty _).symm⟩
    · rintro A p S ⟨U, hU, h⟩
      refine ⟨S.applyHypotheses U, fun t mem => ?_, (h.subst S).congr_hyp (Finset.image_union _ _)⟩
      obtain ⟨u, inside, rfl⟩ := Finset.mem_image.mp mem
      exact (hU u inside).apply closed S
  · rintro ⟨used, instances, proved⟩
    have boolean := proved.hyp_isBool
    have booleans : ∀ t ∈ hyp, t.IsBool := fun t mem => boolean t (Finset.mem_union_left _ mem)
    refine (proved.with_library Θ).cut (fun t mem => ?_) booleans
    rcases Finset.mem_union.mp mem with mem | mem
    · exact (assume t (booleans t mem)).weaken (Finset.singleton_subset_iff.mpr mem) booleans
    · exact ((instances t mem).provable fun q known => (closed q known).1).weaken (Finset.empty_subset _) booleans

end KernelProvable

/-! ## Libraries with free variables -/

namespace DBTerm

/-- The free variables of a term, from the left, each once. -/
def freeVariables : DBTerm → List SourceVar
  | .const _ _ => []
  | .free v => [v]
  | .bound _ => []
  | .app f x => f.freeVariables ++ x.freeVariables.filter fun v => !f.hasFree v
  | .abs _ t => t.freeVariables

theorem mem_freeVariables {v : SourceVar} : ∀ {t : DBTerm}, v ∈ t.freeVariables ↔ FreeOccurrence v t
  | .const _ _ => ⟨fun mem => absurd mem List.not_mem_nil, nofun⟩
  | .free _ => ⟨fun mem => List.mem_singleton.mp mem ▸ .here, fun occurs => by
      cases occurs
      exact List.mem_singleton_self _⟩
  | .bound _ => ⟨fun mem => absurd mem List.not_mem_nil, nofun⟩
  | .app f x => by
      rw [freeVariables, List.mem_append, List.mem_filter, mem_freeVariables, mem_freeVariables]
      refine ⟨fun occurs => occurs.elim .appFunction fun occurs => .appArgument occurs.1, fun occurs => ?_⟩
      by_cases before : FreeOccurrence v f
      · exact .inl before
      · cases occurs with
        | appFunction occurs => exact .inl occurs
        | appArgument occurs => exact .inr ⟨occurs, by simp [Bool.eq_false_iff, hasFree_eq_true_iff, before]⟩
  | .abs _ t => by
      rw [freeVariables, mem_freeVariables]
      refine ⟨.absBody, fun occurs => ?_⟩
      cases occurs with
      | absBody occurs => exact occurs

theorem hasNoFreeVariables_of_not_occurs : ∀ {t : DBTerm}, (∀ v, ¬ FreeOccurrence v t) → t.HasNoFreeVariables
  | .const _ _, _ => .const
  | .free v, absent => absurd .here (absent v)
  | .bound _, _ => .bound
  | .app _ _, absent => .app (hasNoFreeVariables_of_not_occurs fun v occurs => absent v (.appFunction occurs))
      (hasNoFreeVariables_of_not_occurs fun v occurs => absent v (.appArgument occurs))
  | .abs _ _, absent => .abs (hasNoFreeVariables_of_not_occurs fun v occurs => absent v (.absBody occurs))

theorem occurs_of_closeFreeAt {v w : SourceVar} : ∀ {t : DBTerm} {depth : Nat},
    FreeOccurrence w (closeFreeAt v depth t) → FreeOccurrence w t ∧ w ≠ v
  | .const _ _, _, occurs => by
      simp only [closeFreeAt] at occurs
      cases occurs
  | .free u, depth, occurs => by
      by_cases same : v = u
      · subst same
        rw [closeFreeAt_exact] at occurs
        cases occurs
      · rw [closeFreeAt_other v u depth same] at occurs
        cases occurs
        exact ⟨.here, Ne.symm same⟩
  | .bound _, _, occurs => by
      simp only [closeFreeAt] at occurs
      cases occurs
  | .app _ _, _, occurs => by
      simp only [closeFreeAt] at occurs
      cases occurs with
      | appFunction occurs => exact (occurs_of_closeFreeAt occurs).imp_left .appFunction
      | appArgument occurs => exact (occurs_of_closeFreeAt occurs).imp_left .appArgument
  | .abs _ _, _, occurs => by
      simp only [closeFreeAt] at occurs
      cases occurs with
      | absBody occurs => exact (occurs_of_closeFreeAt occurs).imp_left .absBody

/-- `∀v. p`, by the definition of the quantifier: `(λv. p) = (λv. T)`. -/
def generalization (v : SourceVar) (p : DBTerm) : DBTerm :=
  equalityDB (.function v.ty .bool) (.abs v.ty (closeFreeAt v 0 p)) (.abs v.ty truthDB)

theorem occurs_of_generalization {v w : SourceVar} {p : DBTerm} (occurs : FreeOccurrence w (generalization v p)) :
    FreeOccurrence w p ∧ w ≠ v := by
  cases occurs with
  | appFunction occurs =>
      cases occurs with
      | appFunction occurs => cases occurs
      | appArgument occurs =>
          cases occurs with
          | absBody occurs => exact occurs_of_closeFreeAt occurs
  | appArgument occurs =>
      cases occurs with
      | absBody occurs =>
          exact absurd occurs (not_freeOccurrence_of_freeNames_eq_empty DerivedRules.freeNames_truthDB w)

theorem generalization_typed {v : SourceVar} {p : DBTerm} (typed : p.inferType [] = some .bool) :
    (generalization v p).inferType [] = some .bool :=
  inferType_equalityDB (inferType_abs_of (inferType_closeFreeAt v p [] typed))
    (inferType_abs_of DerivedRules.inferType_truthDB)

/-- The universal closure of a proposition. -/
def closure (p : DBTerm) : DBTerm := p.freeVariables.foldr generalization p

theorem generalizations_typed {p : DBTerm} (typed : p.inferType [] = some .bool) :
    ∀ vs : List SourceVar, (vs.foldr generalization p).inferType [] = some .bool
  | [] => typed
  | _ :: vs => generalization_typed (generalizations_typed typed vs)

theorem closure_typed {p : DBTerm} (typed : p.inferType [] = some .bool) : p.closure.inferType [] = some .bool :=
  generalizations_typed typed _

theorem closure_closed (p : DBTerm) : p.closure.HasNoFreeVariables := by
  have left : ∀ (vs : List SourceVar) {w : SourceVar}, FreeOccurrence w (vs.foldr generalization p) →
      FreeOccurrence w p ∧ w ∉ vs := by
    intro vs
    induction vs with
    | nil => exact fun occurs => ⟨occurs, List.not_mem_nil⟩
    | cons v vs ih =>
        intro w occurs
        obtain ⟨occurs, other⟩ := occurs_of_generalization occurs
        obtain ⟨occurs, others⟩ := ih occurs
        exact ⟨occurs, fun mem => (List.mem_cons.mp mem).elim other others⟩
  refine hasNoFreeVariables_of_not_occurs fun w occurs => ?_
  obtain ⟨occurs, absent⟩ := left _ occurs
  exact absent (mem_freeVariables.mpr occurs)

/-- A closed proposition is its own closure. -/
theorem HasNoFreeVariables.closure_eq {p : DBTerm} (closed : p.HasNoFreeVariables) : p.closure = p := by
  have none : p.freeVariables = [] := List.eq_nil_iff_forall_not_mem.mpr fun v mem =>
    closed.not_occurs v (mem_freeVariables.mp mem)
  rw [closure, none]
  rfl

end DBTerm

namespace KernelProvable

variable {policy : AxiomPolicy} {hyp : Finset CanonicalTerm} {p : DBTerm}

theorem generalization (v : SourceVar) (proved : KernelProvable policy hyp p) (fresh : ¬ FreeInHypotheses v hyp) :
    KernelProvable policy hyp (DBTerm.generalization v p) := by
  have h := abs v (eqtIntro proved) fresh
  rwa [DerivedRules.closeFreeAt_truthDB] at h

theorem of_generalization {v : SourceVar} (typed : p.inferType [] = some .bool)
    (proved : KernelProvable policy hyp (DBTerm.generalization v p)) : KernelProvable policy hyp p := by
  have applied := apThm proved (argument := .free v) (by simp)
  have left := betaConv_of_instantiateAt_eq (policy := policy) (inferType_equality_operands applied).1
    (DBTerm.instantiateAt_closeFreeAt v (DBTerm.looseBelow_of_inferType typed))
  have right := betaConv_of_instantiateAt_eq (policy := policy) (inferType_equality_operands applied).2
    (DerivedRules.instantiateAt_truthDB _ _)
  exact eqtElim ((left.sym.trans (applied.trans right)).congr_hyp (by simp))

/-- **A proposition and its universal closure prove each other**, as theorems without hypotheses. -/
theorem closure_iff (typed : p.inferType [] = some .bool) :
    KernelProvable policy ∅ p.closure ↔ KernelProvable policy ∅ p := by
  suffices all : ∀ vs : List SourceVar,
      KernelProvable policy ∅ (vs.foldr DBTerm.generalization p) ↔ KernelProvable policy ∅ p from all _
  intro vs
  induction vs with
  | nil => exact .rfl
  | cons v vs ih =>
      refine ⟨fun proved => ih.mp (proved.of_generalization (DBTerm.generalizations_typed typed vs)), fun proved =>
        (ih.mpr proved).generalization v ?_⟩
      rintro ⟨_, mem, _⟩
      exact absurd mem (Finset.notMem_empty _)

end KernelProvable

/-- The universal closures of the propositions `Θ`. -/
def closures (Θ : CanonicalTerm → Prop) : CanonicalTerm → Prop := fun c => ∃ t, Θ t ∧ c.term = t.term.closure

theorem CanonicalTerm.IsBool.typed {t : CanonicalTerm} (boolean : t.IsBool) : t.term.inferType [] = some .bool :=
  boolean ▸ t.checked

theorem closures_closed {Θ : CanonicalTerm → Prop} (boolean : ∀ t, Θ t → t.IsBool) :
    ClosedPropositions (closures Θ) := by
  rintro c ⟨t, known, same⟩
  exact ⟨DBTerm.inferType_unique c.checked (same ▸ DBTerm.closure_typed (boolean t known).typed),
    same ▸ t.term.closure_closed⟩

/-- Closed propositions are their own closures. -/
theorem ClosedPropositions.closures_eq {Θ : CanonicalTerm → Prop} (closed : ClosedPropositions Θ) : closures Θ = Θ := by
  funext c
  refine propext ⟨?_, fun known => ⟨c, known, (closed c known).2.closure_eq.symm⟩⟩
  rintro ⟨t, known, same⟩
  exact CanonicalTerm.ext_term (same.trans (closed t known).2.closure_eq) ▸ known

namespace KernelProvable

variable {policy : AxiomPolicy} {Θ : CanonicalTerm → Prop} {hyp : Finset CanonicalTerm} {concl : DBTerm}

/-- A library and the closures of its propositions prove the same. -/
theorem closures_iff (boolean : ∀ t, Θ t → t.IsBool) :
    KernelProvable (policy ⊔ library (closures Θ)) hyp concl ↔ KernelProvable (policy ⊔ library Θ) hyp concl := by
  constructor <;> refine fun proved => proved.of_axioms fun s given isBool => ?_
  · rcases given with given | ⟨without, t, known, same⟩
    · exact «axiom» s (.inl given) isBool
    · rw [without, same]
      exact (closure_iff (boolean t known).typed).mpr ((TypeInstance.self known).provable boolean)
  · rcases given with given | ⟨without, known⟩
    · exact «axiom» s (.inl given) isBool
    · have typed := (boolean _ known).typed
      let closed : CanonicalTerm := ⟨s.concl.term.closure, .bool, DBTerm.closure_typed typed⟩
      rw [without]
      exact (closure_iff typed).mp ((TypeInstance.self (q := closed) ⟨_, known, rfl⟩).provable fun t known =>
        (closures_closed boolean t known).1)

/-- **What is provable with a library is provable from finitely many hypotheses**: type instances of the universal
closures of its theorems. -/
theorem library_iff (boolean : ∀ t, Θ t → t.IsBool) :
    KernelProvable (policy ⊔ library Θ) hyp concl ↔
      ∃ used : Finset CanonicalTerm, (∀ t ∈ used, TypeInstance (closures Θ) t) ∧
        KernelProvable policy (hyp ∪ used) concl :=
  (closures_iff boolean).symm.trans (closed_library_iff (closures_closed boolean))

end KernelProvable

/-! ## A theorem with a free variable is more than a hypothesis -/

/-- The variable `x`, as a proposition. -/
def propositionVariable : CanonicalTerm := ⟨.free ⟨.global "x", .bool⟩, .bool, by simp⟩

/-- `∀x. x` is `F`. -/
theorem DBTerm.generalization_variable (name : Name) :
    generalization ⟨name, .bool⟩ (.free ⟨name, .bool⟩) = falsityDB := by
  rw [generalization, closeFreeAt_exact]
  rfl

namespace KernelProvable

variable {policy : AxiomPolicy}

/-- `⊢ x`, as a theorem, proves `F`: it holds for every `x`. -/
theorem falsity_of_variable : KernelProvable (policy ⊔ library (· = propositionVariable)) ∅ falsityDB := by
  have boolean : ∀ t, t = propositionVariable → t.IsBool := by
    rintro _ rfl
    rfl
  have start : KernelProvable (policy ⊔ library (· = propositionVariable)) ∅ propositionVariable.term :=
    (TypeInstance.self (Θ := (· = propositionVariable)) (q := propositionVariable) rfl).provable boolean
  exact DBTerm.generalization_variable (.global "x") ▸
    start.generalization ⟨.global "x", .bool⟩ fun ⟨_, mem, _⟩ => absurd mem (Finset.notMem_empty _)

/-- As a hypothesis, `x` proves `F` only if `F` is provable without it. So `closed_library_iff` would be false for the
library `x`. -/
theorem falsity_of_instances {used : Finset CanonicalTerm}
    (instances : ∀ t ∈ used, TypeInstance (· = propositionVariable) t) (proved : KernelProvable policy used falsityDB) :
    KernelProvable policy ∅ falsityDB := by
  let v : SourceVar := ⟨.global "x", .bool⟩
  have typed : falsityDB.inferType [] = some .bool :=
    DBTerm.generalization_variable (.global "x") ▸ DBTerm.generalization_typed (by simp)
  have only : used ⊆ {propositionVariable} := fun t mem => by
    obtain ⟨_, rfl, types, rfl⟩ := instances t mem
    refine Finset.mem_singleton.mpr (CanonicalTerm.ext_term ?_)
    exact (TermSubst.applyDB_free_of_lookup_none _ _ rfl).trans (by simp [propositionVariable, TypeSubst.applyVar])
  have fromVariable : KernelProvable policy {propositionVariable} falsityDB := proved.weaken only fun t mem => by
    obtain rfl := Finset.mem_singleton.mp mem
    rfl
  have fromFalsity : KernelProvable policy {⟨falsityDB, .bool, typed⟩} propositionVariable.term :=
    of_generalization (v := v) (by simp [propositionVariable])
      ((DBTerm.generalization_variable (.global "x")).symm ▸ assume ⟨falsityDB, .bool, typed⟩ rfl)
  -- `F = x` for every `x`, and so for `T`
  have equal := abs v ((deductAntisym ⟨falsityDB, .bool, typed⟩ propositionVariable fromVariable fromFalsity).congr_hyp
    (hyp' := ∅) (by simp)) fun ⟨_, mem, _⟩ => absurd mem (Finset.notMem_empty _)
  have applied := apThm equal (argument := truthDB) DerivedRules.inferType_truthDB
  have left := betaConv_of_instantiateAt_eq (policy := policy) (result := falsityDB)
    (inferType_equality_operands applied).1 (by
      rw [DBTerm.closeFreeAt_of_not_freeOccurrence
        (DBTerm.not_freeOccurrence_of_freeNames_eq_empty (by simp [falsityDB, DBTerm.freeNames, equalityDB,
          PrimitiveSentences.identityBool, DerivedRules.freeNames_truthDB]) _)]
      exact DBTerm.instantiateAt_closed typed _ _)
  have right := betaConv_of_instantiateAt_eq (policy := policy) (result := truthDB)
    (inferType_equality_operands applied).2 (by
      rw [propositionVariable, DBTerm.closeFreeAt_exact]
      simp)
  exact eqtElim ((left.sym.trans (applied.trans right)).congr_hyp (by simp))

end KernelProvable

end Mettapedia.Languages.OpenTheory
