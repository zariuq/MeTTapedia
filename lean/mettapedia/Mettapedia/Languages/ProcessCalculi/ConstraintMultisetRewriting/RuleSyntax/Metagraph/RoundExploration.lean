module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRoundCheck
public import Mathlib.Data.List.Permutation

/-! # Exploring finite schedules one checked batch at a time
The reference runs every ordering of each specified batch. At a state
where the cube passes, a single order suffices; otherwise keep all orders,
including those that get stuck. The theorem preserves possible final
answers and possible refusal, **not** trace multiplicities, callback order,
or exploration cut off mid-batch. Validation itself has a cost. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound.Exploration
variable {I S : Type} [LinearOrder I] [DecidableEq S]

def orders (b : Finset I) : List (List I) := b.sort.permutations

def admittedOrders (fire : S → I → Option S) (s : S) (b : Finset I) : List (List I) :=
  if check fire s b then [b.sort] else orders b

def endings (fire : S → I → Option S) (s : S) (os : List (List I)) := os.map (run fire s)

theorem one_batch (fire : S → I → Option S) (s : S) (b : Finset I) (out : Option S) :
    out ∈ endings fire s (admittedOrders fire s b) ↔ out ∈ endings fire s (orders b) := by
  by_cases ok : check fire s b = true
  · have member : b.sort ∈ orders b := List.mem_permutations.mpr (.refl _)
    have uniq := Finset.sort_nodup (s := b) (· ≤ ·)
    have included : b.sort.toFinset ⊆ b := by simp
    simp only [admittedOrders,ok,ite_true,endings,List.map_singleton,List.mem_singleton]
    constructor
    · rintro rfl; exact List.mem_map_of_mem member
    · rintro h
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
      exact (permuted_batch ok (List.mem_permutations.mp hl).symm uniq included).symm
  · simp [admittedOrders,ok]

/-- Every batch may make the test pass or fail differently at its own
entry. A refused execution remains a refusal in the reference too. -/
def explore (fire : S → I → Option S) (choose : S → Finset I → List (List I)) :
    Option S → List (Finset I) → List (Option S)
  | s,[] => [s]
  | none,_::_ => [none]
  | some s,b::bs => (endings fire s (choose s b)).flatMap fun t => explore fire choose t bs

theorem schedules (fire : S → I → Option S) (batches : List (Finset I)) (start out : Option S) :
    out ∈ explore fire (admittedOrders fire) start batches ↔
      out ∈ explore fire (fun _ => orders) start batches := by
  induction batches generalizing start with
  | nil => rfl
  | cons b bs ih =>
    cases start with
    | none => rfl
    | some s => simp only [explore,List.mem_flatMap,one_batch,ih]

theorem number_of_orders (fire : S → I → Option S) (s : S) (b : Finset I) (ok : check fire s b = true) :
    (admittedOrders fire s b).length = 1 ∧ (orders b).length = b.card.factorial := by
  simp [admittedOrders,ok,orders,List.length_permutations]

theorem retains_refusal :
    let s : Finset Nat := {0,1}
    let b : Finset Nat := {0,1,2}
    let os := admittedOrders exampleStep s b
    os.length = 6 ∧ none ∈ endings exampleStep s os ∧ some {2} ∈ endings exampleStep s os := by
  intro s b os
  have refused : check exampleStep s b = false := pairs_do_not_make_a_cube.2.2.2.1
  have sorted : b.sort = [0, 1, 2] := by
    change ({0, 1, 2} : Finset Nat).sort = _
    simp [Finset.sort_insert]
  have all_orders : os = orders b := by
    simp [os, admittedOrders, refused]
  rw [all_orders]
  refine ⟨?_, ?_, ?_⟩
  · simp [orders, sorted, List.length_permutations, Nat.factorial_succ]
  · refine List.mem_map.mpr ⟨[0, 1, 2], ?_, pairs_do_not_make_a_cube.2.2.2.2.1⟩
    simp [orders, sorted, List.mem_permutations]
  · refine List.mem_map.mpr ⟨[2, 0, 1], ?_, pairs_do_not_make_a_cube.2.2.2.2.2⟩
    rw [orders, sorted, List.mem_permutations]
    exact (List.perm_middle (a := 2) (l₁ := [0, 1]) (l₂ := [])).symm

theorem different_multiplicities :
    let s : Finset Nat := {0,1}
    let b : Finset Nat := {0,1}
    (endings exampleStep s (admittedOrders exampleStep s b)).length = 1 ∧
      (endings exampleStep s (orders b)).length = 2 ∧
      ∀ out, out ∈ endings exampleStep s (orders b) ↔ out = some ∅ := by
  intro s b
  have ok : check exampleStep s b = true := pairs_do_not_make_a_cube.1
  have n := number_of_orders exampleStep s b ok
  have sorted : b.sort = [0,1] := by
    change ({0, 1} : Finset Nat).sort = _
    simp [Finset.sort_insert]
  have size : b.card.factorial = 2 := by decide
  refine ⟨by simpa only [endings,List.length_map] using n.1,
    by simpa only [endings,List.length_map] using n.2.trans size,?_⟩
  intro out; rw [← one_batch]
  have one : run exampleStep s [0,1] = some ∅ := by
    simp [s, run, exampleStep]
  simp [endings,admittedOrders,ok,sorted,one]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound.Exploration
