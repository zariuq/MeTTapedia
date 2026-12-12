module

public import Mettapedia.GSLT.Dynamics.ConjunctiveInsertion
public import Mettapedia.GSLT.Dynamics.SnapshotConjunctiveJoin

/-! Insertion queries over two ceilings of the same captured postings. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.SnapshotConjunctiveInsertion

open ConjunctiveRegionProvenance ConjunctiveInsertion SnapshotConjunctiveJoin
open GenericJoinRegions IndexedJoinDelivery

variable {n : Nat} {Value : Type}

def change (older newer : Nat) (marked : Nat → Bool)
    (factor : Factor (Fin n) Value Nat) : Change n Value Nat where
  original := capture ⟨older, marked⟩ factor
  added := factor.rows.filter fun row => decide (older ≤ row.1) && (Window.mk newer marked).visible row.1

private theorem split_visible {α : Type} (older newer : Nat) (marked : Nat → Bool)
    (later : older ≤ newer) (rows : List (Nat × α))
    (ordered : rows.Pairwise (fun a b => a.1 ≤ b.1)) :
    rows.filter (fun row => (Window.mk newer marked).visible row.1) =
      rows.filter (fun row => (Window.mk older marked).visible row.1) ++
        rows.filter (fun row => decide (older ≤ row.1) && (Window.mk newer marked).visible row.1) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨bounds, sorted⟩ := List.pairwise_cons.mp ordered
    by_cases old : row.1 < older
    · have alsoNew := lt_of_lt_of_le old later
      have same : (Window.mk older marked).visible row.1 = (Window.mk newer marked).visible row.1 := by
        simp [Window.visible, old, alsoNew]
      have before : decide (older ≤ row.1) = false := by simp [Nat.not_le_of_lt old]
      simp only [List.filter_cons, same, before, Bool.false_and, Bool.false_eq_true, ite_false]
      by_cases visible : (Window.mk newer marked).visible row.1 = true <;> simp [visible, ih sorted]
    · have fresh : decide (older ≤ row.1) = true := by simp [Nat.le_of_not_gt old]
      have hidden : (Window.mk older marked).visible row.1 = false := by simp [Window.visible, old]
      have noOld : rest.filter (fun r => (Window.mk older marked).visible r.1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro entry member
        simp [Window.visible, Nat.not_lt_of_ge ((Nat.le_of_not_gt old).trans (bounds entry member))]
      have tail := ih sorted
      rw [noOld, List.nil_append] at tail
      simp only [List.filter_cons, hidden, fresh, Bool.true_and, Bool.false_eq_true, ite_false, noOld,
        List.nil_append]
      by_cases visible : (Window.mk newer marked).visible row.1 = true <;> simp [visible, tail]

theorem updated_is_capture (older newer : Nat) (marked : Nat → Bool)
    (later : older ≤ newer) (factor : Factor (Fin n) Value Nat)
    (ordered : factor.rows.Pairwise (fun a b => a.1 ≤ b.1)) :
    (change older newer marked factor).updated = capture ⟨newer, marked⟩ factor := by
  have rows := split_visible older newer marked later factor.rows ordered
  simp only [change, Change.updated, ConjunctiveInsertion.insert, ConjunctiveInsertion.replace, capture]
  rw [rows]
  rfl

/-- Last-change ownership is exact on captured occurrence bags. Projecting
these bags to sets can identify witnesses that come from different windows. -/
theorem captured_batch [LinearOrder Value] (older newer : Nat) (marked : Nat → Bool)
    (later : older ≤ newer) (factors : List (Factor (Fin n) Value Nat))
    (ordered : ∀ factor ∈ factors, factor.rows.Pairwise (fun a b => a.1 ≤ b.1))
    (domain : Finset Value) (outside : Value) (order : List (Fin n)) (before : Environment n Value) :
    sourceBag domain (factors.map (capture ⟨newer, marked⟩)) outside order before =
      sourceBag domain (factors.map (capture ⟨older, marked⟩)) outside order before +
        ((deltaQueries [] (factors.map (change older newer marked))).map
          (fun query => sourceBag domain query outside order before)).sum := by
  have newFactors : (factors.map (change older newer marked)).map Change.updated =
      factors.map (capture ⟨newer, marked⟩) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro factor present
    exact updated_is_capture older newer marked later factor (ordered factor present)
  simpa only [List.nil_append, newFactors, List.map_map, Function.comp_def, change] using
    batch_exact domain outside order before [] (factors.map (change older newer marked))

theorem projected_batch [LinearOrder Value] {Result : Type} [DecidableEq Result]
    (older newer : Nat) (marked : Nat → Bool) (later : older ≤ newer)
    (factors : List (Factor (Fin n) Value Nat))
    (ordered : ∀ factor ∈ factors, factor.rows.Pairwise (fun a b => a.1 ≤ b.1))
    (domain : Finset Value) (outside : Value) (order : List (Fin n)) (before : Environment n Value)
    (project : Environment n Value × List Nat → Result) :
    ((sourceBag domain (factors.map (capture ⟨newer, marked⟩)) outside order before).map project).toFinset =
      ((sourceBag domain (factors.map (capture ⟨older, marked⟩)) outside order before).map project).toFinset ∪
        ((((deltaQueries [] (factors.map (change older newer marked))).map
          (fun query => sourceBag domain query outside order before)).sum).map project).toFinset := by
  rw [captured_batch older newer marked later factors ordered domain outside order before,
    Multiset.map_add, Multiset.toFinset_add]

private theorem witness_count [DecidableEq Value] (assignment : Fin n → Value)
    (factors : List (Factor (Fin n) Value Nat)) :
    (witnesses assignment factors).length =
      (factors.map fun factor => (factor.occurrences assignment).length).prod := by
  induction factors with
  | nil => simp [witnesses]
  | cons factor later ih =>
    simp [witnesses, ih]

/-- A projection that reads the assignment preserves the multiplicity of
each answer when the executor changes which factor it reads first. -/
theorem projected_witness_reorder [LinearOrder Value] {Result : Type}
    (domain : Finset Value) (outside : Value) (order : List (Fin n)) (before : Environment n Value)
    (project : Environment n Value → Result) {factors reordered : List (Factor (Fin n) Value Nat)}
    (same : factors.Perm reordered) :
    (sourceBag domain factors outside order before).map (fun answer => project answer.1) =
      (sourceBag domain reordered outside order before).map (fun answer => project answer.1) := by
  simp only [sourceBag_common_carrier, Multiset.map_bind]
  apply Multiset.bind_congr
  intro environment _
  simp only [← Multiset.map_coe, Multiset.map_map, Function.comp_def, Multiset.map_const',
    Multiset.coe_card, witness_count]
  rw [(same.map fun factor => (factor.occurrences (valuation outside environment)).length).prod_eq]

section FirstWitness

variable {Position Result : Type} [LinearOrder Position] [DecidableEq Result]

def firstPosition (answer : Result) (witnesses : List (Position × Result)) : Option Position :=
  ((witnesses.filter fun witness => witness.2 = answer).map Prod.fst).min?

private theorem min_append (left right : List Position) :
    (left ++ right).min? = Option.merge min left.min? right.min? := by
  induction left with
  | nil => simp
  | cons position rest ih =>
    rw [List.cons_append, List.min?_cons, List.min?_cons, ih]
    cases rest.min? <;> cases right.min? <;> simp [min_assoc]

/-- Retaining the first witness of an answer is sufficient for insertion.
An inserted witness can precede the old one in the original read order. -/
theorem firstPosition_append (answer : Result) (older inserted : List (Position × Result)) :
    firstPosition answer (older ++ inserted) =
      Option.merge min (firstPosition answer older) (firstPosition answer inserted) := by
  simp only [firstPosition, List.filter_append, List.map_append]
  exact min_append _ _

theorem firstPosition_perm (answer : Result) {first second : List (Position × Result)}
    (same : first.Perm second) : firstPosition answer first = firstPosition answer second := by
  unfold firstPosition
  have positions := (same.filter (fun witness => witness.2 = answer)).map Prod.fst
  generalize hfirst : ((first.filter fun witness => witness.2 = answer).map Prod.fst) = xs at positions ⊢
  generalize hsecond : ((second.filter fun witness => witness.2 = answer).map Prod.fst) = ys at positions ⊢
  cases found : xs.min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp found
    have other : ys = [] := by simpa [empty] using positions.symm
    simp [other]
  | some position =>
    obtain ⟨there, first⟩ := List.min?_eq_some_iff.mp found
    exact (List.min?_eq_some_iff.mpr ⟨positions.mem_iff.mp there,
      fun other present => first other (positions.mem_iff.mpr present)⟩).symm

theorem firstPosition_in_order (answer : Result) (witnesses : List (Position × Result))
    (ordered : witnesses.Pairwise (fun a b => a.1 ≤ b.1)) :
    firstPosition answer witnesses =
      ((witnesses.filter fun witness => witness.2 = answer).head?).map Prod.fst := by
  unfold firstPosition
  rw [← List.head?_map]
  apply List.min?_eq_head?
  rw [List.pairwise_map]
  exact (ordered.filter _).imp fun le => min_eq_left le

end FirstWitness

namespace Controls

private def factor : Factor (Fin 1) Nat Nat :=
  ⟨1, fun _ => .variable 0, [(0, fun _ => 8), (1, fun _ => 8), (2, fun _ => 9)]⟩

example : (change 1 2 (fun _ => false) factor).added.map Prod.fst = [1] := by decide +kernel

example : (change 1 2 (fun _ => false) factor).added.map (fun row => row.2 ⟨0, by decide⟩) =
    (capture ⟨1, fun _ => false⟩ factor).rows.map (fun row => row.2 ⟨0, by decide⟩) := by decide +kernel

example : (change 1 2 (· == 1) factor).added = [] := by decide +kernel

example : firstPosition 8 ([(3, 8), (1, 9), (2, 8)] : List (Nat × Nat)) = some 2 := by decide +kernel

example : firstPosition 7 ([(3, 8), (1, 9), (2, 8)] : List (Nat × Nat)) = none := by decide +kernel

end Controls
end Mettapedia.GSLT.Dynamics.SnapshotConjunctiveInsertion
