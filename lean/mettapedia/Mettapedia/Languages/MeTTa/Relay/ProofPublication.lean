module

public import Mettapedia.GSLT.ProofPlans.Concurrent
public import Mettapedia.Machines.NativeStoreScopes
public import Mettapedia.Machines.ReadOnlySpecialization

/-!
# Publishing dependent refinements after a library edit

An invitation, proof profile and checker are fixed for the duration of a
query. A changing declaration, policy, permission or absence must be a read.
Independently prepared residuals may come from different snapshots. Recheck
them at a common base, then protect just the reads of that run and the write
scopes in a single transaction. Currentness is at the instant *before* the
write. It does not license a later use after withdrawal.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ProofPublication

open Mettapedia.Machines SpaceService NativeStoreTransactions NativeStoreScopes
open ReadOnlyQuery ReadOnlySpecialization
open Mettapedia.GSLT.LanguageDef Mettapedia.GSLT.ProofPlans Concurrent
universe u v w z

abbrev Query (α : Type u) := Program Scope (List Nat) α
def memory (s : Store) (k : Scope) := observe k s

variable {α : Type u} {q : Query α}

/-- Specialize pure reads only. A stale prefix returns to its own source. -/
def review (r : Residual q) (s : Store) :=
  match r.tryRun (memory s) with
  | none => run (memory s) q
  | some obs => obs

theorem review_exact (r : Residual q) (s : Store) : review r s = run (memory s) q := by
  unfold review
  split
  · rfl
  · exact r.tryRun_sound _ (by assumption)

def footprint (r : Residual q) (s : Store) := (review r s).reads.map Prod.fst

/-- Some other contributors' scopes may also be in the transaction. -/
theorem committed_review {base live next : Store} {reads writes : List Scope}
    {changes : List Mutation} (r : Residual q)
    (protectedReads : ∀ k ∈ footprint r base, k ∈ reads)
    (committed : commitViews live base reads writes changes = .ok next) :
    run (memory live) q = review r base := by
  unfold footprint at protectedReads
  rw [review_exact] at protectedReads ⊢
  apply run_eq_of_agrees
  intro kv mem
  have inside := protectedReads kv.1 (List.mem_map.mpr ⟨kv,mem,rfl⟩)
  have valid := ((committed_views_exact _ _ _ _ _ _).mp committed).2.2.1
  have same := List.all_eq_true.mp valid kv.1 (List.mem_append.mpr (Or.inr inside))
  have eq : observe kv.1 base = observe kv.1 live := by simpa using same
  exact eq.symm.trans (run_agrees (memory base) q kv mem)

/-- A writer cannot insert a formerly missing answer in an adaptive read
and still have the old review admitted at the same commit point. -/
theorem changed_read_conflicts {base live next : Store} {writes : List Scope}
    {changes : List Mutation} (r : Residual q) {k : Scope} {value : List Nat}
    (used : (k,value) ∈ (review r base).reads) (changed : observe k live ≠ value) :
    commitViews live base (footprint r base) writes changes ≠ .ok next := by
  intro committed
  have same := committed_review r (fun _ mem => mem) committed
  rw [← same] at used
  exact changed (run_agrees (memory live) q (k,value) used)

/-- Each worker may have specialized at a different private snapshot.
The merged result preserves the order and multiplicity of the requests. -/
abbrev Worker (α : Type u) := Σ query : Query α, Residual query

def readTeam (team : List (Worker α)) (base : Store) :=
  team.map fun job => (review job.2 base).answer

def scopes (team : List (Worker α)) (base : Store) :=
  team.flatMap fun job => footprint job.2 base

def fresh (team : List (Worker α)) (live : Store) :=
  team.map fun job => (run (memory live) job.1).answer

theorem current_team (team : List (Worker α)) {base live next : Store}
    {writes : List Scope} {changes : List Mutation}
    (ok : commitViews live base (scopes team base) writes changes = .ok next) :
    fresh team live = readTeam team base := by
  apply List.map_congr_left
  intro job mem
  exact congrArg Observation.answer (committed_review job.2
    (fun _ h => List.mem_flatMap.mpr ⟨job,mem,h⟩) ok)

variable {S : Type u} {C : MultiSortedClone.{u,v} S} {g : S}
  {I : Type w} {A : I → Type z} (plans : (∀ i, A i) → Plan C g)

/-- All contributors, re-evaluated in the world at publication, have
the same parameter agreement and reconstruct the very proof assembled
on the private check path. Alternative strategies need not agree. -/
theorem published_assembly (team : List (Worker (Contribution plans)))
    {base live next : Store} {writes : List Scope} {changes : List Mutation}
    (s : ∀ i, A i)
    (full : Covered (plans s) (offers plans (readTeam team base) s))
    (ok : (offers plans (readTeam team base) s).Pairwise Draft.Agree)
    (required : ∀ d ∈ readTeam team base, d.required.Fits s)
    (committed : commitViews live base (scopes team base) writes changes = .ok next) :
    ∃ proof ∈ completions C (plans s), ∀ d ∈ fresh team live, d.required.Fits s ∧
      C.substitute ((plans s).refine (splice (plans s) (d.supply s))).body
        (gather _ _ full) = proof := by
  rw [current_team team committed]
  exact reconcile_sound plans _ s full ok required

end Mettapedia.Languages.MeTTa.Relay.ProofPublication
