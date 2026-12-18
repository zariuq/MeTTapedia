module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.BranchReplay

/-!
# The program licensing a cached return

The outer request calls the inner one. Its second answer was cached
before the second alternative was removed. The restricted reader
checks the citation at the full request, but the cached proof does
not re-enter the removed alternative. Licensing the cache in the
original program therefore gives exactly an original answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Examples.CachedReturns

open Mettapedia.GSLT.Compilation.Hosting.Premises
open BranchReplay ReturnReplay
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search (Space)

def calls : Space Bool Bool where
  unfold
    | false => [.inr true]
    | true => [.inl false,.inl true]

abbrev pruned := initial calls 1

def charge : Work Bool Bool Empty Nat
  | _,.enter _ => 2
  | _,_ => 1

def book : Results Bool Bool := #[(true,true)]

def citation (q : Bool) : List (Move Bool Bool Nat) :=
  [.enter 0,.push true,.cite 0 q true,.pop true,.yield true]

def direct : List (Move Bool Bool Nat) :=
  [.enter 0,.push true,.enter 0,.yield false,.pop false,.yield false]

theorem licensed : book.Valid (program calls) := by
  have yes : publish (Reason := Empty) (reader calls) #[] charge true (fun _ => true)
      (.ok [.enter 1,.yield true]) = .checked true [.enter 1,.yield true] 3 := by decide +kernel
  intro i x y atIndex
  exact Results.Valid.push (empty calls) (published_sound _ _ _ _ _ (empty calls) yes) atIndex

/-- Changing just the request of the citation forces an independent
fallback proof. The two histories have different replay costs. -/
theorem fast_or_fallback :
    let run := fun q => functional (Reason := Empty) (reader pruned) book charge false
      (fun _ => true) (.ok (some (true,citation q))) (fun _ => .ok direct)
    run true = .checked true (citation true) 6 ∧ run false = .checked false direct 8 := by
  decide +kernel

theorem only_first {q v : Bool} (answered : (program pruned).leastModel q v) : v = false := by
  suffices (program pruned).leastModel ≤ (fun _ result => result = false) from this q v answered
  apply CallReturn.Program.leastModel_le
  rintro x y ⟨i,_,⟨next,found,rfl⟩,ok⟩
  cases next with
  | inl a =>
    change a = y at ok
    subst y
    have mem := List.mem_of_getElem? found
    cases x <;> simp [pruned,initial,calls] at mem
    exact mem
  | inr child =>
    change ∃ v, v = false ∧ v = y at ok
    obtain ⟨v,h,rfl⟩ := ok
    exact h

theorem original_only :
    (program calls).leastModel false true ∧
    ¬ (program pruned).leastModel false true ∧ ¬ book.Valid (program pruned) := by
  have accepted : publish (Reason := Empty) (reader pruned) book charge false (fun _ => true)
      (.ok (citation true)) = .checked true (citation true) 6 := by decide +kernel
  have missing : ¬ (program pruned).leastModel false true :=
    fun h => Bool.noConfusion (only_first h)
  exact ⟨(initial_restricts calls 1).published_answer _ _ _ _ licensed accepted,missing,
    fun valid => missing (published_answer _ _ _ _ _ valid accepted)⟩

#print axioms licensed
#print axioms fast_or_fallback
#print axioms original_only

end Mettapedia.GSLT.Examples.CachedReturns
