module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort

/-! # A joint check for a finite round
Event identities are distinct even if their printed rules agree. Compute one
representative for every subset by running its events in sorted order. Check
each remaining edge on that representative. This is stronger than checking
just the squares at the empty prefix. It certifies the selected finite batch,
not fairness of a scheduler or maximality among unlisted events. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound
variable {I S : Type} [LinearOrder I]
def run (fire : S → I → Option S) : S → List I → Option S
  | s,[] => some s
  | s,i::xs => (fire s i).bind (run fire · xs)

omit [LinearOrder I] in
theorem run_append (fire : S → I → Option S) (s : S) (l r : List I) :
    run fire s (l++r) = (run fire s l).bind (run fire · r) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,run]; cases fire s i <;> simp [ih]

def face (fire : S → I → Option S) (s : S) (members : Finset I) := run fire s members.sort

def check [DecidableEq S] (fire : S → I → Option S) (s : S) (batch : Finset I) : Bool :=
  decide (∀ members ∈ batch.powerset, ∀ i ∈ batch \ members,
    ((face fire s members).bind (fire · i)).isSome ∧
      (face fire s members).bind (fire · i) = face fire s (insert i members))

theorem all_orders [DecidableEq S] {fire : S → I → Option S} {s : S} {batch : Finset I}
    (ok : check fire s batch = true) (order : List I) (unique : order.Nodup) (within : order.toFinset ⊆ batch) :
    (run fire s order).isSome ∧ run fire s order = face fire s order.toFinset := by
  have edges := of_decide_eq_true ok
  induction order using List.reverseRecOn with
  | nil => simp [run,face]
  | append_singleton before i ih =>
    have prev : before.toFinset ⊆ batch := fun _ hx => within (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))
    have unused : i ∉ before := fun hi => (List.nodup_append.mp unique).2.2 i hi i (.head _) rfl
    have nd := unique.of_append_left
    have head := ih nd prev
    have member : i ∈ batch := within (by simp)
    have edge := edges before.toFinset (Finset.mem_powerset.mpr prev) i (Finset.mem_sdiff.mpr ⟨member,by simpa using unused⟩)
    simpa [run_append,head.2,run,Finset.union_comm] using edge

theorem check_exact [DecidableEq S] (fire : S → I → Option S) (s : S) (b : Finset I) :
    check fire s b = true ↔ ∀ (l : List I), l.Nodup → l.toFinset ⊆ b →
      (run fire s l).isSome ∧ run fire s l = face fire s l.toFinset := by
  constructor
  · exact all_orders
  · intro all
    apply decide_eq_true
    intro members subset i inside
    obtain ⟨live,new_⟩ := Finset.mem_sdiff.mp inside
    have nd : (members.sort ++ [i]).Nodup := by
      apply List.Nodup.append (Finset.sort_nodup ..) (List.nodup_singleton i)
      intro j hj singleton; obtain rfl := List.mem_singleton.mp singleton
      exact new_ (by simpa using hj)
    have incl : (members.sort ++ [i]).toFinset ⊆ b := by
      simpa [Finset.union_comm] using Finset.insert_subset live (Finset.mem_powerset.mp subset)
    have checked := all _ nd incl
    simpa [face,run_append,run,Finset.union_comm] using checked

theorem permuted_batch [DecidableEq S] {fire : S → I → Option S} {s : S} {b : Finset I}
    (ok : check fire s b = true) {l r : List I} (perm : l.Perm r) (nd : l.Nodup) (included : l.toFinset ⊆ b) :
    run fire s l = run fire s r := by
  have one := all_orders ok l nd included
  have sets : l.toFinset = r.toFinset := by ext i; simpa using (perm.mem_iff (a := i))
  have two := all_orders ok r (perm.nodup_iff.mp nd) (sets ▸ included)
  rw [one.2,two.2,sets]

private theorem orders_of_pair_subset (a b : Nat) (order : List Nat)
    (unique : order.Nodup) (within : order.toFinset ⊆ {a, b}) :
    order = [] ∨ order = [a] ∨ order = [b] ∨ order = [a, b] ∨ order = [b, a] := by
  have length_le : order.length ≤ 2 := by
    rw [← List.toFinset_card_of_nodup unique]
    exact (Finset.card_le_card within).trans Finset.card_le_two
  have member (i : Nat) (hi : i ∈ order) : i = a ∨ i = b := by
    simpa using within (List.mem_toFinset.mpr hi)
  cases order with
  | nil => exact Or.inl rfl
  | cons first tail =>
    have first_mem := member first (by simp)
    cases tail with
    | nil => rcases first_mem with rfl | rfl <;> simp
    | cons second tail =>
      have second_mem := member second (by simp)
      have distinct : first ≠ second := by
        intro same
        exact (List.nodup_cons.mp unique).1 (by simp [same])
      cases tail with
      | nil =>
        rcases first_mem with rfl | rfl <;> rcases second_mem with rfl | rfl <;> simp_all
      | cons third rest =>
        simp only [List.length_cons] at length_le
        omega

private theorem check_pair_of_orders [DecidableEq S] (fire : S → Nat → Option S)
    (s : S) (a b : Nat)
    (tested : ∀ order ∈ [[], [a], [b], [a, b], [b, a]],
      (run fire s order).isSome ∧ run fire s order = face fire s order.toFinset) :
    check fire s {a, b} = true := by
  apply (check_exact _ _ _).mpr
  intro order unique within
  rcases orders_of_pair_subset a b order unique within with rfl | rfl | rfl | rfl | rfl <;>
    exact tested _ (by simp)

/-- Two removals and one positive existential guard. Each two-event batch
passes; removing both witnesses before the guarded event makes it refuse. -/
def exampleStep (s : Finset Nat) (i : Nat) : Option (Finset Nat) :=
  if i < 2 then (if i ∈ s then some (s.erase i) else none)
  else if i = 2 ∧ 2 ∉ s ∧ (0 ∈ s ∨ 1 ∈ s) then some (insert 2 s) else none

theorem pairs_do_not_make_a_cube :
    let s : Finset Nat := {0,1}
    check exampleStep s {0,1} = true ∧ check exampleStep s {0,2} = true ∧
    check exampleStep s {1,2} = true ∧ check exampleStep s {0,1,2} = false ∧
    run exampleStep s [0,1,2] = none ∧ run exampleStep s [2,0,1] = some {2} := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply check_pair_of_orders
    intro order named
    simp only [List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with rfl | rfl | rfl | rfl | rfl <;>
      simp [run, face, exampleStep, Finset.sort_insert]
    rw [Finset.pair_comm 1 0]
    simp [run, exampleStep, Finset.sort_insert]
    ext i
    simp [Finset.mem_erase]
    omega
  · apply check_pair_of_orders
    intro order named
    simp only [List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with rfl | rfl | rfl | rfl | rfl <;>
      simp [run, face, exampleStep, Finset.sort_insert]
    rw [Finset.pair_comm 2 0]
    simp [run, exampleStep, Finset.sort_insert]
    ext i
    simp [Finset.mem_erase]
    omega
  · apply check_pair_of_orders
    intro order named
    simp only [List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with rfl | rfl | rfl | rfl | rfl <;>
      simp [run, face, exampleStep, Finset.sort_insert]
    rw [Finset.pair_comm 2 1]
    simp [run, exampleStep, Finset.sort_insert]
    ext i
    simp [Finset.mem_erase]
    omega
  · apply Bool.eq_false_iff.mpr
    intro accepted
    have order_check := all_orders accepted [0, 1, 2] (by simp) (by simp)
    simpa [run, exampleStep, Finset.mem_erase] using order_check.1
  · simp [run, exampleStep]
  · simp [run, exampleStep]
    ext i
    simp [Finset.mem_erase]
    omega

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound
