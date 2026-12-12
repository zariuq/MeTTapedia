module

public import Mettapedia.GSLT.Control.EvaluationMachineQueries
public import Mettapedia.Logic.Supervaluation
public import Mettapedia.OSLF.Framework.HennessyMilnerNativeTypes

/-! # Modal observations of a finite publication prefix

An observer may retain which answers occurred, their multiplicities, or their
positions. Its modal transition goes from the offered word to a reported
answer, with the corresponding occurrence evidence. Atomic tests at the
target name the answer. These generated OSLF predicates characterize each
resolution exactly. A projection of reports selects what counts as an answer.
Completion status is available separately on the query result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Publication

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT gsltOSLF)
open Mettapedia.OSLF.Framework.HennessyMilnerNativeTypes (formulaNativeType satisfies_formulaNativeType_iff)
open Mettapedia.GSLT.HennessyMilner (System Formula)
open Mettapedia.Logic.Supervaluation

inductive Resolution where
  | support | multiplicity | order

abbrev Resolution.Label : Resolution → Type
  | .support => Unit
  | .multiplicity | .order => Nat

abbrev Resolution.View (A : Type) : Resolution → Type
  | .support => Finset A
  | .multiplicity => Multiset A
  | .order => List A

def Resolution.read {A : Type} [DecidableEq A] : (mode : Resolution) → List A → mode.View A
  | .support, xs => xs.toFinset
  | .multiplicity, xs => (xs : Multiset A)
  | .order, xs => xs

/-- Label zero in the counting fragment asks for at least one occurrence. -/
def Resolution.select {A : Type} [DecidableEq A] :
    (mode : Resolution) → mode.Label → List A → A → Prop
  | .support, _, xs, a => a ∈ xs
  | .multiplicity, n, xs, a => n < xs.count a
  | .order, i, xs, a => xs[i]? = some a

def action {A : Type} [DecidableEq A] (mode : Resolution) (label : mode.Label) :
    Sum (List A) A → Sum (List A) A → Prop
  | .inl xs, .inr a => mode.select label xs a
  | _, _ => False

abbrev theory (A : Type) [DecidableEq A] (mode : Resolution) :=
  equalityGSLT (Sum (List A) A) fun s t => ∃ label, action mode label s t

abbrev system (A : Type) [DecidableEq A] (mode : Resolution) : System (theory A mode) where
  Atom := A
  observes a s := s = Sum.inr a
  observes_resp _ _ _ e := by cases e; rfl
  Label := mode.Label
  act := action mode
  act_resp_left e h := by cases e; exact ⟨_,h,rfl⟩
  act_resp_right e h := by cases h; exact e

variable {A : Type} [DecidableEq A] (mode : Resolution)

private theorem diamond (xs : List A) (label : mode.Label) (f : Formula A mode.Label) :
    (system A mode).sat (.dia label f) (.inl xs) ↔
      ∃ a : A, mode.select label xs a ∧ (system A mode).sat f (.inr a) := by
  constructor
  · rintro ⟨q,h,sat⟩
    cases q with
    | inl t => exact False.elim h
    | inr a => exact ⟨a,h,sat⟩
  · rintro ⟨a,h,sat⟩
    exact ⟨.inr a,h,sat⟩

private theorem atomic_test (xs : List A) (label : mode.Label) (a : A) :
    (system A mode).sat (.dia label (.atom a)) (.inl xs) ↔ mode.select label xs a := by
  rw [diamond]
  change (∃ b, mode.select label xs b ∧ Sum.inr (α := List A) b = .inr a) ↔ _
  simp

private theorem agreement_iff_tests (xs ys : List A) :
    (system A mode).LogicallyEquivalent (.inl xs) (.inl ys) ↔
      ∀ l a, mode.select l xs a ↔ mode.select l ys a := by
  constructor
  · intro equiv l a
    exact (atomic_test mode xs l a).symm.trans ((equiv _).trans (atomic_test mode ys l a))
  · intro agrees f
    induction f with
    | top | atom => simp [System.sat]
    | conj f g hf hg => exact and_congr hf hg
    | neg f hf => exact not_congr hf
    | dia l f _ =>
      rw [diamond,diamond]
      exact exists_congr fun a => and_congr_left fun _ => agrees l a

/-- Equality in the observation space characterizes all generated modal
formulas, including nested diamonds. A single named diamond suffices to
separate any two distinct observations. -/
theorem modal_adequacy (xs ys : List A) :
    (system A mode).LogicallyEquivalent (.inl xs) (.inl ys) ↔ mode.read xs = mode.read ys := by
  rw [agreement_iff_tests]
  cases mode with
  | support =>
    change (∀ _ : Unit, ∀ a : A, a ∈ xs ↔ a ∈ ys) ↔ xs.toFinset = ys.toFinset
    constructor
    · intro h; ext a; simpa using h () a
    · intro e _ a
      simpa using (show a ∈ xs.toFinset ↔ a ∈ ys.toFinset from e ▸ Iff.rfl)
  | multiplicity =>
    change (∀ n a, n < xs.count a ↔ n < ys.count a) ↔ (xs : Multiset A) = (ys : Multiset A)
    rw [Multiset.coe_eq_coe,List.perm_iff_count]
    constructor
    · intro h a
      have left := h (xs.count a) a
      have right := h (ys.count a) a
      omega
    · intro h n a; rw [h a]
  | order =>
    change (∀ i a, xs[i]? = some a ↔ ys[i]? = some a) ↔ xs = ys
    constructor
    · intro h
      apply List.ext_getElem?
      intro i
      cases x : xs[i]? with
      | some a => exact ((h i a).mp x).symm
      | none =>
        cases y : ys[i]? with
        | none => rfl
        | some a => exact False.elim (by simpa [x] using (h i a).mpr y)
    · rintro rfl _ _; rfl

theorem native_adequacy (xs ys : List A) :
    (∀ f : Formula A mode.Label,
      ((gsltOSLF (theory A mode)).satisfies (S := ()) (.inl xs) (formulaNativeType (system A mode) f).pred ↔
       (gsltOSLF (theory A mode)).satisfies (S := ()) (.inl ys) (formulaNativeType (system A mode) f).pred)) ↔
        mode.read xs = mode.read ys :=
  modal_adequacy mode xs ys

/-- A nonempty finite menu of operational choices has a computable common
readout exactly when every option preserves and reflects this fragment. -/
def choices {C : Type} (first : C) (others : List C) (run : C → List A) :
    Basis (fun (_ : Unit) c => c ∈ first :: others) (fun c => mode.read (run c)) () where
  points := first :: others
  admitted _ h := h
  realizes c h := ⟨c,h,rfl⟩

instance : DecidableEq (mode.View A) := by cases mode <;> dsimp [Resolution.View] <;> infer_instance

theorem choices_exact {C : Type} (first : C) (others : List C) (run : C → List A) :
    (choices mode first others run).policy = some (mode.read (run first)) ↔
      ∀ c ∈ first :: others, (system A mode).LogicallyEquivalent (.inl (run c)) (.inl (run first)) := by
  refine ((choices mode first others run).policy_exact ⟨first,List.mem_cons_self ..⟩ _).trans (settles_iff.trans ?_)
  exact forall_congr' fun c => forall_congr' fun _ => (modal_adequacy mode _ _).symm

/-- The same three fragments read the source publication and the derived
machine at a common source-round budget; the machine retains faults until
the caller projects them. -/
theorem machine_exact (m : Machine) (env : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (n : Nat) (t : Mettapedia.OSLF.MeTTaIL.Syntax.Pattern) (project : Report → Option A) :
    (system A mode).LogicallyEquivalent (.inl ((m.query env n t).reports.filterMap project))
      (.inl ((FairOccurrenceEnumeration.prefixAnswers (sourceNext env m.language m.spec)
        (sourceReport env m.language m.spec) [t] n).filterMap project)) := by
  rw [independent_query]
  exact (system A mode).logicallyEquivalent_refl _

/-- Each position is a separate edge, even when the answer at two positions
is equal. The weight of an individual publication is one. -/
abbrev occurrenceSpan (xs : List A) : Mettapedia.GSLT.WeightedAdequacy.WeightedSpan.{0,0,0,0,0} (Option A) Nat where
  span := ⟨Fin xs.length,fun _ => none,fun i => some (xs.get i)⟩
  Label := Unit
  label _ := ()
  weight _ := 1
  Atom := A
  observes a s := s = some a

private theorem position_count (xs : List A) (a : A) :
    (Finset.univ.filter (fun i : Fin xs.length => xs.get i = a)).card = xs.count a := by
  calc
    _ = (List.finRange xs.length).countP (fun i => xs.get i = a) := by
      rw [← List.toFinset_finRange, (List.nodup_finRange _).card_eq_countP]
    _ = ((List.finRange xs.length).map xs.get).count a := by
      simp only [List.count_eq_countP,List.countP_map,Function.comp_def]
      congr 1
    _ = xs.count a := by rw [List.map_get_finRange]

open Mettapedia.GSLT.WeightedAdequacy in
/-- The counting diamond is the established additive weighted modality on
the actual finite occurrence span. The witness is a finite family of edges. -/
theorem weighted_threshold (xs : List A) (n : Nat) (a : A) :
    (occurrenceSpan xs).sat atLeastTest (.test () (n+1) (.atom a)) none ↔
      (system A .multiplicity).sat (.dia n (.atom a)) (.inl xs) := by
  classical
  rw [atomic_test]
  change (occurrenceSpan xs).Reaches atLeastTest () none (fun t => t = some a) (n+1) ↔ n < xs.count a
  rw [(occurrenceSpan xs).reaches_iff_of_edges atLeastTest upwardClosed_atLeastTest Finset.univ
    (by intro i; simp [occurrenceSpan])]
  simp [occurrenceSpan,atLeastTest,naturalLE_iff_le]
  exact (congrArg (n < ·) (position_count xs a)).to_iff



end Mettapedia.GSLT.Control.AuthoredEvaluation.Publication
