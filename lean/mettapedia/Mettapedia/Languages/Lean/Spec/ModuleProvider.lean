module

public import Mettapedia.Languages.Lean.Spec.ModuleSurfaceSharing
public import Mettapedia.Machines.FirstObservation

/-!
# A provider already loaded, or the first provider on a search path

A module may be mapped in full even though its client only has the
statement of a constant. A dependency needed by the owner can still be
missing from the client's import list. These two cases have different
dependencies on the store. A hit on a module with no such name is final.

One probe reads one candidate bucket for the module. File contents at
different keys may change independently. No lower bound is claimed for a
different representation with a precomputed directory or shared contents.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Provider

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)
open Publication
open Mettapedia.Machines ReadOnlyQuery PreparedQuery

variable {K : Type} {s t : K → List Env} {path : List K} {held : Option Env}
  {a : Access} {r : Revision} {n : Name}

/-- The permission is applied after selecting the provider. -/
def observe (r : Revision) (n : Name) (a : Access) (e : Option Env) : Option ConstInfo :=
  ((e.bind (·.lookup n)).bind (read a)).map (exposed r)

def select (held : Option Env) (path : List K) (s : K → List Env) : Option Env :=
  held.or (path.flatMap s).head?

def environment (held : Option Env) (path : List K) (s : K → List Env)
    (p : Name → Access) : Env :=
  view p ((select held path s).getD Env.empty)

theorem one_name (p : Name → Access) :
    (surface r (environment held path s p)).lookup n =
      observe r n (p n) (select held path s) := by
  unfold environment
  cases select held path s <;> rfl

/-- This covers a failed lookup, a bad instantiation and a missing
reduction body as well as a successful read. -/
theorem services (p q : Name → Access) (U : Nat) (safety : DefinitionSafety)
    (ls ls' : List VLevel) {other : Option Env} {next : List K}
    (same : observe r n (p n) (select held path s) =
      observe r n (q n) (select other next t)) :
    Check.constJ (environment held path s p) U safety n ls ls' =
      Check.constJ (environment other next t q) U safety n ls ls' ∧
    r.unfoldAt (environment held path s p) U safety n ls =
      r.unfoldAt (environment other next t q) U safety n ls := by
  rw [← typing r, ← typing r (environment other next t q),
      ← Publication.unfold, ← Publication.unfold]
  simp only [Check.constJ, Check.deltaJ, one_name, same, and_self]

def ask [DecidableEq K] (r : Revision) (n : Name) (a : Access)
    (held : Option Env) (path : List K) : Program K (List Env) (Option ConstInfo) :=
  match a, held with
  | .absent, _ => .pure none
  | _, some e => .pure (observe r n a (some e))
  | _, none => FirstObservation.scan (observe r n a) [] path

/-- An empty list of demands suffices for an invisible or resident name.
For the remaining case only the prefix through the first hit matters. -/
def demands (a : Access) (held : Option Env) (s : K → List Env) (path : List K) : List K :=
  if a = .absent ∨ held.isSome then [] else required s path

private theorem unseen (e : Option Env) : observe r n .absent e = none := by
  unfold observe
  cases e.bind (·.lookup n) <;> rfl

theorem correct [DecidableEq K] :
    (run s (ask r n a held path)).answer = observe r n a (select held path s) := by
  cases a <;> cases held <;>
    simp [ask, select, FirstObservation.result (seen := []) (by simp), unseen, run]

theorem probes_iff [DecidableEq K] (k : K) :
    k ∈ probes s (ask r n a held path) ↔ k ∈ demands a held s path := by
  cases a <;> cases held <;> simp [ask, demands]
  all_goals first
    | rw [FirstObservation.footprint (by simp)]; simp
    | simp [probes, run]

theorem once [DecidableEq K] : (probes s (ask r n a held path)).Nodup := by
  cases a <;> cases held <;> first | exact List.nodup_nil | exact FirstObservation.once (by simp)

theorem distinguishes (right : a ≠ .absent) :
    FirstObservation.Separates (observe r n a) := by
  let c := ConstInfo.defnInfo n 0 (.sort (.succ .zero)) (.sort .zero) .safe
  refine ⟨Env.empty, Env.empty.extend c, ?_⟩
  have found : (Env.empty.extend c).lookup n = some c := Env.lookup_extend_self _ _
  have miss : Env.empty.lookup n = none := rfl
  cases a <;> first | contradiction | simp only [observe, Option.bind_some, Option.bind_none, found,
    miss, Option.map_none, Option.map_some, read, ne_eq, not_false_eq_true, reduceCtorEq]

/-- Receipt of a complete module eliminates store reads. A retained
statement alone supplies no such guarantee about private dependencies.
Earlier misses at distinct addresses count even if the answer is negative. -/
theorem minimum [DecidableEq K] (hold : K → Prop) :
    (∀ t : K → List Env, (∀ k, hold k → t k = s k) →
      observe r n a (select held path t) = observe r n a (select held path s)) ↔
      ∀ k ∈ demands a held s path, hold k := by
  by_cases hidden : a = .absent
  · simp [hidden, unseen, demands]
  cases held with
  | some e => simp [select, demands]
  | none =>
    simpa [select, demands, hidden] using
      FirstObservation.sufficient_iff (s := s) (path := path)
        (distinguishes (r := r) (n := n) hidden) hold

theorem optimal [DecidableEq K] (program : Program K (List Env) (Option ConstInfo))
    (ok : ∀ t, (run t program).answer = observe r n a (select held path t)) :
    (run s (ask r n a held path)).reads.length ≤ (run s program).reads.length := by
  have subset : probes s (ask r n a held path) ⊆ probes s program := by
    intro k hit
    rw [probes_iff] at hit
    have needed := (minimum (s := s) (path := path) (held := held)
      (a := a) (n := n) (r := r) (· ∈ probes s program)).mp
    apply needed _ k hit
    intro t agree
    rw [← ok, ← ok, run_eq_of_agrees s t program]
    intro pair found
    exact (agree _ (List.mem_map_of_mem found)).trans (run_agrees _ _ pair found)
  simpa only [probes, List.length_map] using once.length_le_of_subset subset

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Provider
