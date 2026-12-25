module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.CandidateTable
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.SelectedSuperposition

/-!
# Ground instances of a finite clause set, below a term

A clause with variables is a list of literals `(negative, a, b)` over terms with variables;
`instances F` are all its ground instances, oriented by the order. If the terms at or below `m` are
listed, the instances with all terms at or below `m` are listed too (`cutList`): the value of every
variable occurs inside one of the terms of the instance, so it is at or below `m`
(`le_inst_of_occurs`).

* `mem_cutList_iff`: `cutList` lists exactly the clauses of `free S (instances F)` with all terms
  at or below `m`.
* `instances_joins_iff`: equality of two terms at or below `m` in the candidate model of
  `free S (instances F)` is decided by `evaluate` on the list of terms and `cutList`.
* `saturated_instances_joins_iff`: if the instances are saturated and do not contain the empty clause,
  this candidate model is a model of them.

So under an order with finitely many terms below each term, as a Knuth–Bendix order with positive
weights has, the model given by a saturated set of instances of finitely many clauses is decided
below every term by a run over finite lists.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition

open Mettapedia.Logic.LP

variable {sig : LPSignature}

/-! ## Instances of terms -/

/-- The ground instance of a term. -/
def termInst (θ : sig.vars → GroundTerm sig) : Term sig → GroundTerm sig
  | .var x => θ x
  | .const c => .const c
  | .app f args => .app f fun i => termInst θ (args i)

/-- The variables of a term, with repetitions. -/
def termVars : Term sig → List sig.vars
  | .var x => [x]
  | .const _ => []
  | .app _ args => (List.finRange _).flatMap fun i => termVars (args i)

theorem termInst_congr {θ θ' : sig.vars → GroundTerm sig} :
    ∀ t : Term sig, (∀ x ∈ termVars t, θ x = θ' x) → termInst θ t = termInst θ' t
  | .var x, h => h x (by simp [termVars])
  | .const _, _ => rfl
  | .app f args, h => by
      simp only [termInst]
      congr 1
      funext i
      exact termInst_congr (args i) fun x hx =>
        h x (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hx⟩)

variable [LinearOrder (GroundTerm sig)] [GroundSimplification sig]

/-- **The value of a variable lies at or below every term it occurs in.** -/
theorem le_inst_of_mem (θ : sig.vars → GroundTerm sig) {x : sig.vars} :
    ∀ t : Term sig, x ∈ termVars t → θ x ≤ termInst θ t
  | .var y, h => by simp only [termVars, List.mem_singleton] at h; subst h; exact le_rfl
  | .const _, h => by simp [termVars] at h
  | .app f args, h => by
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
      exact (le_inst_of_mem θ (args i) hi).trans
        (GroundSimplification.subterm f (fun i => termInst θ (args i)) i).le

/-! ## Clauses with variables -/

/-- A clause with variables: its literals as sign (`true` for a disequation) and two sides. -/
abbrev VClause (sig : LPSignature) := List (Bool × Term sig × Term sig)

def VClause.vars (C : VClause sig) : List sig.vars := C.flatMap fun l => termVars l.2.1 ++ termVars l.2.2

/-- The ground instance of a clause, each literal oriented by the order. -/
def VClause.inst (θ : sig.vars → GroundTerm sig) (C : VClause sig) : Clause (GroundTerm sig) :=
  ((C.map fun l => Lit.make l.1 (termInst θ l.2.1) (termInst θ l.2.2) : List _) : Multiset _)

omit [GroundSimplification sig] in
theorem VClause.inst_congr {θ θ' : sig.vars → GroundTerm sig} (C : VClause sig)
    (h : ∀ x ∈ C.vars, θ x = θ' x) : C.inst θ = C.inst θ' := by
  unfold VClause.inst
  congr 1
  apply List.map_congr_left
  intro l hl
  have h1 := termInst_congr l.2.1 fun x hx =>
    h x (List.mem_flatMap.mpr ⟨l, hl, List.mem_append_left _ hx⟩)
  have h2 := termInst_congr l.2.2 fun x hx =>
    h x (List.mem_flatMap.mpr ⟨l, hl, List.mem_append_right _ hx⟩)
  rw [h1, h2]

/-- All ground instances whose variables take values in `P`, such as the terms without predicate
symbols when predicates are written as equations. -/
def instances (P : GroundTerm sig → Prop) (F : List (VClause sig)) : Set (Clause (GroundTerm sig)) :=
  {D | ∃ C ∈ F, ∃ θ : sig.vars → GroundTerm sig, (∀ x, P (θ x)) ∧ D = C.inst θ}

/-- The value of a variable lies at or below the larger side of some literal. -/
theorem le_lhs_of_mem_vars (θ : sig.vars → GroundTerm sig) {C : VClause sig} {x : sig.vars}
    (hx : x ∈ C.vars) : ∃ M ∈ C.inst θ, θ x ≤ M.lhs := by
  obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
  refine ⟨Lit.make l.1 (termInst θ l.2.1) (termInst θ l.2.2), ?_, ?_⟩
  · exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
  · rw [Lit.make_lhs]
    rcases List.mem_append.mp hx with hx | hx
    · exact (le_inst_of_mem θ _ hx).trans (le_max_left _ _)
    · exact (le_inst_of_mem θ _ hx).trans (le_max_right _ _)

/-! ## Assignments with values in a list -/

variable [DecidableEq sig.vars]

/-- All assignments of the listed variables with values in `vals`, and `d` elsewhere. -/
def assignmentsIn (d : GroundTerm sig) (vals : List (GroundTerm sig)) :
    List sig.vars → List (sig.vars → GroundTerm sig)
  | [] => [fun _ => d]
  | x :: xs => vals.flatMap fun v => (assignmentsIn d vals xs).map fun θ => Function.update θ x v

omit [LinearOrder (GroundTerm sig)] [GroundSimplification sig] in
theorem exists_assignmentIn (d : GroundTerm sig) (vals : List (GroundTerm sig))
    (θ : sig.vars → GroundTerm sig) :
    ∀ xs : List sig.vars, (∀ x ∈ xs, θ x ∈ vals) →
      ∃ θ' ∈ assignmentsIn d vals xs, ∀ x ∈ xs, θ' x = θ x
  | [], _ => ⟨_, List.mem_singleton.mpr rfl, by simp⟩
  | x :: xs, h => by
      obtain ⟨θ', h1, h2⟩ := exists_assignmentIn d vals θ xs fun y hy => h y (List.mem_cons_of_mem _ hy)
      refine ⟨Function.update θ' x (θ x), List.mem_flatMap.mpr ⟨θ x, h x List.mem_cons_self,
        List.mem_map.mpr ⟨θ', h1, rfl⟩⟩, fun y hy => ?_⟩
      by_cases e : y = x
      · subst e; exact Function.update_self ..
      · rw [Function.update_of_ne e]
        exact h2 y ((List.mem_cons.mp hy).resolve_left e)

omit [LinearOrder (GroundTerm sig)] [GroundSimplification sig] in
/-- The listed assignments take values in `P`. -/
theorem values_mem {P : GroundTerm sig → Prop} [DecidablePred P] {d : GroundTerm sig} (hd : P d)
    {vals : List (GroundTerm sig)} :
    ∀ {xs : List sig.vars} {θ : sig.vars → GroundTerm sig},
      θ ∈ assignmentsIn d (vals.filter fun u => decide (P u)) xs → ∀ x, P (θ x)
  | [], θ, h, x => by rw [List.mem_singleton.mp h]; exact hd
  | y :: ys, θ, h, x => by
      obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
      obtain ⟨θ', h', rfl⟩ := List.mem_map.mp h
      by_cases e : x = y
      · subst e
        rw [Function.update_self]
        exact of_decide_eq_true (List.mem_filter.mp hv).2
      · rw [Function.update_of_ne e]
        exact values_mem hd h' x

/-! ## The cut, listed -/

/-- The instances without selected literal and with all terms at or below `m`, from the list of the
terms at or below `m`; `d` is a value in `P`. -/
def cutList (P : GroundTerm sig → Prop) [DecidablePred P] (F : List (VClause sig))
    (S : Selection (GroundTerm sig)) (m : GroundTerm sig) (terms : List (GroundTerm sig))
    (d : GroundTerm sig) : List (Clause (GroundTerm sig)) :=
  F.flatMap fun C => (assignmentsIn d (terms.filter fun u => decide (P u)) C.vars).filterMap fun θ =>
    if (∀ M ∈ C.inst θ, M.lhs ≤ m) ∧ S.sel (C.inst θ) = none then some (C.inst θ) else none

variable [WellFoundedLT (GroundTerm sig)]

omit [WellFoundedLT (GroundTerm sig)] in
/-- **`cutList` lists the cut.** -/
theorem mem_cutList_iff {P : GroundTerm sig → Prop} [DecidablePred P] {F : List (VClause sig)}
    {S : Selection (GroundTerm sig)} {m : GroundTerm sig} {terms : List (GroundTerm sig)}
    (hall : ∀ u, u ∈ terms ↔ u ≤ m) {d : GroundTerm sig} (hd : P d) (D : Clause (GroundTerm sig)) :
    D ∈ cutList P F S m terms d ↔ D ∈ cut (free S (instances P F)) m := by
  unfold cutList
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨C, hC, θ, hθ, h⟩
    split at h
    · next cond =>
      cases h
      exact ⟨⟨⟨C, hC, θ, values_mem hd hθ, rfl⟩, cond.2⟩, cond.1⟩
    · cases h
  · rintro ⟨⟨⟨C, hC, θ, hP, rfl⟩, hsel⟩, hsmall⟩
    have hvals : ∀ x ∈ C.vars, θ x ∈ terms.filter fun u => decide (P u) := by
      intro x hx
      obtain ⟨M, hM, le⟩ := le_lhs_of_mem_vars θ hx
      exact List.mem_filter.mpr ⟨(hall _).mpr (le.trans (hsmall M hM)), decide_eq_true (hP x)⟩
    obtain ⟨θ', hθ', agree⟩ := exists_assignmentIn d _ θ C.vars hvals
    have same := VClause.inst_congr C agree
    refine ⟨C, hC, θ', hθ', ?_⟩
    rw [same]
    split
    · rfl
    · next h => exact absurd ⟨hsmall, hsel⟩ h

/-- **Finite determination**: below `m`, equality in the candidate model of the instances without
selected literal is decided by a run over the terms at or below `m` and the listed cut. -/
theorem instances_joins_iff {P : GroundTerm sig → Prop} [DecidablePred P] {F : List (VClause sig)}
    {S : Selection (GroundTerm sig)} {m : GroundTerm sig} {terms : List (GroundTerm sig)}
    (sorted : terms.Pairwise (· < ·)) (hall : ∀ u, u ∈ terms ↔ u ≤ m) {d : GroundTerm sig} (hd : P d)
    {u v : GroundTerm sig} (hu : u ≤ m) (hv : v ≤ m) :
    Joins (candidate (free S (instances P F))) u v ↔
      look (evaluate terms (cutList P F S m terms d)).1 u =
        look (evaluate terms (cutList P F S m terms d)).1 v :=
  evaluate_joins sorted hall (mem_cutList_iff hall hd) hu hv

omit [DecidableEq sig.vars] in
/-- **The decided model is a model**: if the instances are saturated and do not contain the empty
clause, the candidate model of those without selected literal satisfies all instances. -/
theorem instances_model {P : GroundTerm sig → Prop} {F : List (VClause sig)}
    {S : Selection (GroundTerm sig)} (saturated : SelSaturated S (instances P F))
    (noEmpty : (0 : Clause (GroundTerm sig)) ∉ instances P F) :
    ∀ C ∈ instances P F, Models (Joins (candidate (free S (instances P F)))) C :=
  selected_models saturated noEmpty

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition

#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.instances_joins_iff
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.instances_model
