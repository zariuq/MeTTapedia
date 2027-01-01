module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableProducers

/-!
# A comparison after a primitive has computed its operands

Inspecting the leaves of a call is sufficient only if every value
it can supply to comparison is protected. A numeric operation can
create an endpoint of an equation even when all of its arguments
have singleton classes. The same issue arises with symbols obtained
by reflection.

The exact test below is about preserving an entire equivalence
class read. A consumer which retains only one bit may require less.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Created

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (bind run run_bind)
open AtomEquations (Equivalent Generator)
open EquationalLookupProtection (SameClass class_append_iff)
open Atoms (Content)

def test (left right : Atom) : Query Prop :=
  .read (.classOf left) fun
    | .classOf members => .pure (members right)
    | .rows _ => .pure False

def compare (make : Query (Atom × Atom)) : Query Prop :=
  bind make fun pair => test pair.1 pair.2

theorem compared (make : Query (Atom × Atom)) (p : List Atom) :
    (run (read p) (compare make)).answer ↔
      let pair := (run (read p) make).answer
      Equivalent p pair.1 pair.2 := by
  rw [compare,run_bind]
  rfl

theorem compare_iff (make : Query (Atom × Atom)) (p a : List Atom) :
    Unreached p a (compare make) ↔ Unreached p a make ∧
      SameClass p (p ++ a) (run (read p) make).answer.1 := by
  simp only [compare,Unreached,run_bind,List.forall_mem_append,test,run,read,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Outside,
    class_append_iff]

/-- A range analysis on the producer is sufficient. There is no
requirement that the result has occurred in its input. -/
theorem ranged {make : Query (Atom × Atom)} {p a : List Atom}
    {valid : Latent.Mask} {region : Latent.Region} {range : Atom → Prop}
    (makes : Latent.Covers valid region (fun pair => range pair.1) make)
    (prior : Latent.Models p valid region)
    (reads : ∀ key, region key → Outside p a key)
    (stable : ∀ v, range v → SameClass p (p ++ a) v) :
    Unreached p a (compare make) :=
  (compare_iff ..).mpr ⟨makes.stable prior a reads, stable _ (makes.sound prior).1⟩

def row (x y : Atom) := (Content.equation .indifferent x y []).syntax

theorem endpoint {x y a b : Atom} (edge : Generator [row x y] a b) :
    a = x ∧ b = y := by
  obtain ⟨pref,next,rest,written,member⟩ := edge
  have shape := List.mem_singleton.mp written
  change Atom.expression (_ :: a :: next :: rest) =
    Atom.expression [.symbol "=e", x, y] at shape
  obtain ⟨_, rfl, rfl, rfl⟩ := by simpa only [List.cons.injEq] using Atom.expression.inj shape
  exact ⟨rfl,List.mem_singleton.mp member⟩

theorem plain (x y : Atom) : Equivalent [] x y ↔ x = y :=
  AtomEquations.without_generators []
    (fun _ _ ⟨_,_,_,written,_⟩ => List.not_mem_nil written) x y

/-- Sharp at every scalar input. The output comparison can change
even though every input class is provably unchanged. -/
theorem new_endpoints (inputs : List Atom) (x y : Atom) (different : x ≠ y)
    (scalars : ∀ a ∈ inputs, ∀ xs, a ≠ .expression xs)
    (fresh : ∀ a ∈ inputs, a ≠ x ∧ a ≠ y) :
    (∀ a ∈ inputs, SameClass [] [row x y] a) ∧
    ¬ (run (read []) (compare (.pure (x,y)))).answer ∧
    (run (read [row x y]) (compare (.pure (x,y)))).answer ∧
    ¬ Unreached [] [row x y] (compare (.pure (x,y))) := by
  have link : Generator [row x y] x y :=
    ⟨.indifferent,y,[],List.mem_cons_self,List.mem_cons_self⟩
  have before := mt (plain x y).mp different
  have now := AtomEquations.authored link
  refine ⟨?_,before,now,?_⟩
  · intro a ha z
    have old := plain a z
    exact old.trans (AtomEquations.isolated_scalar a (scalars _ ha)
      (fun _ h => (fresh a ha).1 (endpoint h).1)
      (fun _ h => (fresh a ha).2 (endpoint h).2) z).symm
  · intro blind
    exact before (((compare_iff ..).mp blind).2 y |>.mpr now)

def num (x : ℕ) : Atom := .grounded (.int x)

theorem additions :
    let args := [num 40,num 2,num 97,num 3]
    let make : Query (Atom × Atom) := .pure (num (40+2),num (97+3))
    (∀ a ∈ args, SameClass [] [row (num 42) (num 100)] a) ∧
    ¬ (run (read []) (compare make)).answer ∧
    (run (read [row (num 42) (num 100)]) (compare make)).answer ∧
    ¬ Unreached [] [row (num 42) (num 100)] (compare make) := by
  apply new_endpoints _ _ _ (by decide)
  · simp [num]
  · decide

end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Created
