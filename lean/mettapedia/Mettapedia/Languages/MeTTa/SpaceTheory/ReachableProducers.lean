module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableNames
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableFilters

/-!
# Closing over names supplied by a space

A reachable operation may return a function found in data, a
declaration or another computation. A safe set of names has to be
closed under all these sources as well as under the equations.
We check the region of a primitive and the names of its replies
together, using the read algebra. This is a local invariant in the
style of Kildall's *A Unified Approach to Global Program Optimization*
(1973). Computing a least invariant is unnecessary for soundness.

In particular, discovering a function in a posting may open a
second posting with a different head. The handler of a returned
function must satisfy the same condition as the original entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Producers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open ModuleNoninterference (Program CallIn names)
open Latent (Covers Mask Models Region)

def Contains (scope : Set String) (value : Atom) :=
  ∀ s ∈ names true value, s ∈ scope

def Results (scope : Set String) (result : Option (List Atom)) :=
  ∀ values, result = some values → ∀ value ∈ values, Contains scope value

/-- An operation reading a posting may use any occurrence, including
an open one. Class requests do not enumerate a list of representatives. -/
def Rows (scope : Set String) : Mask := fun q r =>
  ∀ b, q = .rows b → ∃ xs, r = .rows xs ∧ ∀ x ∈ xs, Contains scope x

def Selects (f : HeadFilter) (region : Region) :=
  ∀ b, region (.rows b) → ∀ row, b.accepts row = true → f.accepts row

variable {scope : Set String} {f : HeadFilter} {region : Region}
  {p a : List Atom} {closed : String → Bool} {op : Calls.Primitive} {c : Atom}

theorem seen (scan : f.Clear p (Contains scope)) (covered : Selects f region) :
    Models p (Rows scope) region := by
  rintro q allowed b rfl
  refine ⟨_,rfl,?_⟩
  intro x mem
  obtain ⟨stored,visible⟩ := List.mem_filter.mp mem
  exact scan x stored (covered _ allowed _ visible)

theorem data {name : String} (ok : f.allows name) :
    Selects f (fun q => q = .rows (.data name)) := by
  intro b eq
  cases eq
  exact fun _ visible => HeadFilter.posting ok visible

/-- A primitive may return all, some or none of its inputs. Making
a new name requires a separate proof that it is in scope. -/
theorem selected (b : Bucket) (choose : List Atom → List Atom)
    (only : ∀ xs x, x ∈ choose xs → x ∈ xs) :
    Covers (Rows scope) (fun q => q = .rows b) (Results scope)
      (.read (.rows b) fun
        | .rows xs => .pure (some (choose xs))
        | .classOf _ => .pure none) := by
  refine .read rfl ?_
  intro r mask
  obtain ⟨xs,rfl,good⟩ := mask b rfl
  exact .pure (by
    rintro ys eq row h
    cases eq
    exact good _ (only _ _ h))

/-- The extra operation supplied by a caller can inspect a result even
when it was returned through another operation. -/
theorem apply {q : Query (Option (List Atom))} {k : Option (List Atom) → Query (Option (List Atom))}
    (producer : Covers (Rows scope) region (Results scope) q)
    (consumer : ∀ vs, Results scope vs → Covers (Rows scope) region (Results scope) (k vs)) :
    Covers (Rows scope) region (Results scope) (Mettapedia.Machines.ReadOnlyQuery.bind q k) :=
  (producer.sequence consumer).weaken (fun _ h => h.elim id id)

/-- A positive classification of operations yields the semantic
assumption needed by the higher-order call theorem. -/
theorem stays
    (covers : ∀ made, CallIn scope true made →
      Covers (Rows scope) region (Results scope) (op made))
    (safe : Models p (Rows scope) region) :
    (Calls.operations p op).StayIn scope true := by
  intro made values within result
  exact ((covers made within).sound safe).1 values result

/-- Check the old space and the primitive summaries once. New code
for unreachable names may itself call or construct anything. The
conclusions of `Calls.Avoids.same` and `Calls.Avoids.bag` apply. -/
theorem filtered
    (named : (Program.read closed p).Named)
    (bodies : (Program.read closed p).StayIn scope true)
    (starts : CallIn scope true c)
    (covers : ∀ made, CallIn scope true made →
      Covers (Rows scope) region (Results scope) (op made))
    (ok : Atom → Bool) (reflects : ∀ x, ok x = true → Contains scope x)
    (pass : (f.scan ok p).1 = true)
    (selectedRows : Selects f region)
    (isolated : ∀ key, region key → Outside p a key)
    (headless : Outside p a (.rows (.definitions none)))
    (rigid : ∀ s ∈ scope, Outside p a (.rows (.definitions (some s)))) :
    Calls.Avoids p closed op a c := by
  have clear := (HeadFilter.scan_iff ..).mp pass
  have seenAll := seen (scope := scope)
    (fun x mem hit => reflects x (clear x mem hit)) selectedRows
  exact Calls.of_closed named bodies starts (stays covers seenAll)
    (fun made within => (covers made within).stable seenAll a isolated) headless rigid

/-- A decidable set of allowed names gives the row test directly.
It inspects heads as well as their arguments. -/
def check (allowed : Finset String) (x : Atom) := (names true x).all (· ∈ allowed)

theorem check_iff (allowed : Finset String) (x : Atom) :
    check allowed x = true ↔ Contains (allowed : Set String) x := by
  simp [check,Contains]

end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Producers
