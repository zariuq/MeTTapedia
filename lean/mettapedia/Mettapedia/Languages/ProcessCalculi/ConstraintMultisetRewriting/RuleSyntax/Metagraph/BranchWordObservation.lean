module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressedSchedules

/-! # When can an observer forget the order between branch words?
An action can denote a labelled branch segment, including its internal word.
For a fixed entry and observer, the result factors through the multiset of
actions exactly when every adjacent exchange at a reachable prefix preserves
the observation through every possible suffix. This is a semantic criterion,
not a decision procedure. A language with restricted schedules need only
consider its permitted paths, not all permutations. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BranchWords
open JointRound (run run_append)
variable {S I V : Type} (step : S → I → Option S) (see : S → V)

def result (s : S) (xs : List I) := (run step s xs).map see

def Reached (entry t : S) := ∃ pre, run step entry pre = some t

private theorem next {s t u : S} {i : I} (path : Reached step s t) (go : step t i = some u) :
    Reached step s u := by
  obtain ⟨pre,pre_⟩ := path
  exact ⟨pre++[i],by simp [run_append,pre_,run,go]⟩

def Exchanges (entry : S) := ∀ t, Reached step entry t → ∀ i j (tail : List I),
  result step see t (i::j::tail) = result step see t (j::i::tail)

theorem perm_at {s : S} (ok : Exchanges step see s) {xs ys : List I} (perm : xs.Perm ys) :
    ∀ t, Reached step s t → result step see t xs = result step see t ys := by
  induction perm with
  | nil => simp
  | cons i _ ih =>
    intro t ht
    cases h : step t i with
    | none => simp [result,run,h]
    | some u => simpa [result,run,h] using ih u (next step ht h)
  | swap i j rest => intro t ht; exact ok t ht _ _ _
  | trans _ _ left right => intro t ht; exact (left t ht).trans (right t ht)

/-- This uses multiset induction's underlying list quotient; duplicate
labels are not removed. Disabled schedules are observed as `none`. -/
theorem bag_iff (s : S) :
    (∃ f : Multiset I → Option V, ∀ xs : List I, f xs = result step see s xs) ↔ Exchanges step see s := by
  constructor
  · rintro ⟨f,spec⟩ t ⟨pre,at_⟩ i j tail
    have same : (pre++i::j::tail).Perm (pre++j::i::tail) := (List.Perm.swap _ _ _).append_left pre
    have eq := congrArg f (Multiset.coe_eq_coe.mpr same)
    rw [spec,spec] at eq
    simpa [result,run_append,at_] using eq
  · intro yes
    refine ⟨Quot.lift (result step see s) (fun xs ys perm => perm_at step see yes perm s ⟨[],rfl⟩),fun _ => rfl⟩

/-- A stronger, often checkable, sufficient condition: the actual two-step
states coincide (including failure). No suffix is then needed in the check. -/
theorem of_squares (s : S)
    (squares : ∀ t, Reached step s t → ∀ i j, run step t [i,j] = run step t [j,i]) :
    Exchanges step see s := by
  intro t ht i j tail
  change ((run step t ([i,j]++tail)).map see) = ((run step t ([j,i]++tail)).map see)
  rw [run_append,run_append,squares t ht i j]

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Publication
def initial : Store Nat := ⟨{0,1},fun _ => .leaf []⟩
def cell (separate : Bool) (who : Bool) : Nat := if separate && who then 1 else 0
def write (separate : Bool) (s : Store Nat) (who : Bool) :=
  apply? s (.put (cell separate who,[]) (.leaf [who]))
def readCell (s : Store Nat) := s.read (0,[])

/-- Both writers return the same guest result and have one fixed action
each. A subsequent observation of the shared cell distinguishes the runs. -/
theorem blind_writes :
    result (write false) readCell initial [true,false] = some (some (.leaf [false])) ∧
    result (write false) readCell initial [false,true] = some (some (.leaf [true])) := ⟨rfl,rfl⟩

theorem no_shared_bag :
    ¬ ∃ f : Multiset Bool → Option (Option Tree), ∀ xs : List Bool, f xs = result (write false) readCell initial xs := by
  intro factor
  have swap := ((bag_iff ..).mp factor) initial ⟨[],rfl⟩ true false []
  rw [blind_writes.1,blind_writes.2] at swap
  cases swap

theorem private_square (s : Store Nat) (i j : Bool) :
    run (write true) s [i,j] = run (write true) s [j,i] := by
  cases i <;> cases j <;> try rfl
  all_goals
    by_cases zero : 0 ∈ s.live <;> by_cases one : 1 ∈ s.live <;>
      simp [run,write,cell,apply?,replace?,zero,one,Function.update_comm (a:=0) (b:=1) (by decide : (0:Nat) ≠ 1)]

theorem private_bag (s : Store Nat) (observer : Store Nat → V) :
    ∃ f : Multiset Bool → Option V, ∀ xs : List Bool, f xs = result (write true) observer s xs :=
  (bag_iff ..).mpr (of_squares _ _ _ fun t _ => private_square t)

/-- A finite reference oracle for *membership*, without asserting that the
permitted schedules are equivalent. Enumeration is factorial and is not
a proposed execution algorithm. Here the scheduler supplies its own test. -/
def alternatives (s : S) (allowed : List I → Bool) (xs : List I) :=
  (xs.permutations.filter allowed).map (result step see s)

theorem permitted_iff (s : S) (allowed : List I → Bool) (xs : List I) (v : Option V) :
    v ∈ alternatives step see s allowed xs ↔
      ∃ ys, ys.Perm xs ∧ allowed ys = true ∧ result step see s ys = v := by
  simp only [alternatives,List.mem_map,List.mem_filter,List.mem_permutations,and_assoc]

/-- Sound local exchanges suffice for a single answer on this permitted
class when their certified paths cover the class. No claim that every
observationally harmless exchange must be recognized by a given checker. -/
theorem covered_outcome {cert : S → I → I → Bool} {region : S → Prop}
    (law : PrefixExchange.LocalLicence cert step see region) {s : S} (admitted : region s)
    (allowed : List I → Bool) (xs : List I) (yes : allowed xs = true)
    (covered : ∀ ys, ys.Perm xs → allowed ys = true → PrefixExchange.Reach (PrefixExchange.atPrefix step cert s) xs ys)
    (v : Option V) : v ∈ alternatives step see s allowed xs ↔ result step see s xs = v := by
  rw [permitted_iff]
  constructor
  · rintro ⟨ys,perm,legit,rfl⟩
    exact PrefixExchange.class_preserves law admitted (covered ys perm legit)
  · intro eq; exact ⟨xs,.refl _,yes,eq⟩

/-- Both serializations can be permitted without giving the same future
read. The schedules are selected executions, not approximations of one. -/
theorem both_permitted :
    let possible := alternatives (write false) readCell initial (fun _ => true) [true,false]
    some (some (.leaf [true])) ∈ possible ∧ some (some (.leaf [false])) ∈ possible := by
  constructor
  · exact (permitted_iff ..).mpr ⟨[false,true],.swap _ _ _,rfl,blind_writes.2⟩
  · exact (permitted_iff ..).mpr ⟨[true,false],.refl _,rfl,blind_writes.1⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BranchWords
