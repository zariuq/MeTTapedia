module

public import Mettapedia.GSLT.Scope.InteractionStructures
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerRevision

/-!
# Comparison: the supplier of fresh identities must remember them

The evidence ledgers of `Atlas.LedgerRevision` are causal histories: sets of
uniquely identified observations, revised by inserting fresh ones.  Three
parties can supply freshness: the environment, answering a request for a fresh
observation with an identity (a name supply); a checker, certifying an
identity the agent names; or the agent itself, generating a fresh identity
(gensym).

* **Environment-supplied freshness lets the agent keep counts.**  In the
  fresh-insertion interaction structure an insertion is available while some
  identity is absent, and its response is the identity the environment chose.
  The structure descends to the counts, with responses renamed
  (`environmentFresh_descends_counts`).  A fresh insertion adds exactly one
  positive sample (`counts_after_fresh`).
* **The supplier cannot work from counts**: no function of the counts picks a
  fresh identity for every ledger with room (`no_provider_from_counts`).
* **Neither can a checker** of freshness for a named identity
  (`no_checker_from_counts`).
* **An agent that generates fresh identities needs the whole ledger**: an
  abstraction function from which freshness of every identity can be read is
  injective (`naming_needs_ledger`).

So typing insertion by freshness does not remove the cost of remembering
identities; it moves that cost to whoever supplies or certifies freshness.
When each source numbers its own observations in order (dots: a source
identity with a counter), each party needs only its own count, and version
vectors merge exactly (`PLN.WorldModel.VersionVectorLedgers`).

* **The dependency belongs in the type.**  Every insertion by a program over
  the interaction structure records a new observation
  (`program_insertion_records`).  A client of the simply typed service, whose
  requests carry a ledger of their own, can ask for an identity fresh for a
  stale ledger; from `{1}` its insertion records nothing
  (`stale_request_records_nothing`).
* **Counts lose availability across a merge**: after merging an observation,
  whether an insertion is still available is not determined by the counts
  (`afterMerge_not_descends`).  The ledger itself keeps it, and so does a
  version vector, whose merge is the pointwise maximum
  (`VersionVectorLedgers.prefixLedger_sup`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.FreshnessProvision

open Mettapedia.GSLT.Scope.InteractionStructures
open Mettapedia.PLN.WorldModel.EvidenceSpaces
open Mettapedia.PLN.WorldModel.EvidenceContracts
open Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerRevision

/-- The count view of a ledger. -/
abbrev counts (ledger : Finset (Fin 2)) : Evidence ℕ := ledgerEvidence world holds ledger

/-- A single observation is one positive sample. -/
theorem counts_singleton (i : Fin 2) : counts {i} = ⟨1, 0⟩ := by
  ext <;> revert i <;> decide

/-- **A fresh insertion adds exactly one positive sample.** -/
theorem counts_after_fresh (ledger : Finset (Fin 2)) (i : Fin 2) (fresh : i ∉ ledger) :
    counts (insert i ledger) = counts ledger + ⟨1, 0⟩ := by
  rw [Finset.insert_eq, Finset.union_comm]
  rw [show counts (ledger ∪ {i}) = counts ledger + counts {i} from
    ledgerEvidence_union_of_disjoint world holds (Finset.disjoint_singleton_right.mpr fresh)]
  rw [counts_singleton]

/-- **The fresh-insertion interface**: an insertion is available while some
identity is absent, and its response is the identity the environment chose. -/
def environmentFresh : InteractionStructure (Finset (Fin 2)) where
  Action ledger := PLift (ledger.card < 2)
  Response ledger _ := {i : Fin 2 // i ∉ ledger}
  next ledger _ response := insert response.1 ledger

/-- **The same interface on counts**: an insertion is available below two
samples, it receives one of the remaining identities up to renaming, and it
adds a positive sample. -/
def countFresh : InteractionStructure (Evidence ℕ) where
  Action counted := PLift (counted.total < 2)
  Response counted _ := Fin (2 - counted.total)
  next counted _ _ := counted + ⟨1, 0⟩

theorem card_fresh (ledger : Finset (Fin 2)) :
    Fintype.card {i : Fin 2 // i ∉ ledger} = 2 - ledger.card := by
  revert ledger
  decide

/-- **The fresh-insertion interface descends along the counts**, renaming the
identity the environment chose. -/
noncomputable def environmentFresh_descends : Descends counts environmentFresh where
  quotient := countFresh
  actions ledger := Equiv.cast (by
    show PLift ((counts ledger).total < 2) = PLift (ledger.card < 2)
    rw [ledgerEvidence_total])
  responses ledger _ := Fintype.equivFinOfCardEq (α := {i : Fin 2 // i ∉ ledger}) (by
    rw [card_fresh, ledgerEvidence_total])
  next_view ledger _ response := counts_after_fresh ledger response.1 response.2

theorem environmentFresh_descends_counts : Nonempty (Descends counts environmentFresh) :=
  ⟨environmentFresh_descends⟩

/-- **No provider of fresh identities can work from the counts**: `{0}` and
`{1}` have the same counts and disjoint fresh identities. -/
theorem no_provider_from_counts (provide : Evidence ℕ → Fin 2)
    (fresh : ∀ ledger : Finset (Fin 2), ledger.card < 2 → provide (counts ledger) ∉ ledger) :
    False := by
  have same : counts {0} = counts {1} := by rw [counts_singleton, counts_singleton]
  have first := fresh {0} (by decide)
  have second := fresh {1} (by decide)
  rw [same] at first
  exact (by decide : ∀ j : Fin 2, j ∉ ({0} : Finset (Fin 2)) → j ∉ ({1} : Finset (Fin 2)) → False)
    _ first second

/-- **No checker of freshness for a named identity can decide from the
counts.** -/
theorem no_checker_from_counts (check : Evidence ℕ → Fin 2 → Bool)
    (sound : ∀ (ledger : Finset (Fin 2)) (i : Fin 2), check (counts ledger) i = true ↔ i ∉ ledger) :
    False := by
  have same : counts {0} = counts {1} := by rw [counts_singleton, counts_singleton]
  have accept := (sound {0} 1).mpr (by decide)
  rw [same] at accept
  exact absurd ((sound {1} 1).mp accept) (by decide)

/-- **An agent that names fresh identities needs the ledger**: a view from which
it can tell which identities are fresh is injective. -/
theorem naming_needs_ledger {V : Type*} (view : Finset (Fin 2) → V)
    (available : V → Fin 2 → Prop) (exact : ∀ ledger i, available (view ledger) i ↔ i ∉ ledger) :
    Function.Injective view := by
  intro first second same
  ext i
  have h1 := exact first i
  have h2 := exact second i
  rw [same] at h1
  exact not_iff_not.mp (h1.symm.trans h2)

/-! ## A program inserts; a client of the flattened service may not -/

open Mettapedia.GSLT.Dynamics

/-- **Every insertion by a program over the interface records a new
observation**, whichever fresh identity the environment chooses. -/
theorem program_insertion_records (respond : ∀ ledger a, environmentFresh.Response ledger a)
    (ledger : Finset (Fin 2)) (room : ledger.card < 2) :
    ((Program.act (I := environmentFresh) ⟨room⟩ fun _ => .done ()).run respond ledger).2.card =
      ledger.card + 1 :=
  Finset.card_insert_of_notMem (respond ledger ⟨room⟩).2

theorem zero_fresh_of_one_mem :
    ∀ ledger : Finset (Fin 2), ledger.card < 2 → (1 : Fin 2) ∈ ledger → (0 : Fin 2) ∉ ledger := by
  decide

/-- An environment that names `1` while it is absent, and `0` otherwise. -/
def preferOne (ledger : Finset (Fin 2)) (room : environmentFresh.Action ledger) :
    environmentFresh.Response ledger room :=
  if absent : (1 : Fin 2) ∉ ledger then ⟨1, absent⟩
  else ⟨0, zero_fresh_of_one_mem ledger room.down (Decidable.of_not_not absent)⟩

/-- A client of the flattened service: its requests carry a ledger, and it
keeps the current ledger in its own state.  It asks for an identity fresh for
the empty ledger and records the reply in its state. -/
def staleClient : ServiceResumption.Resumption (Σ ledger, environmentFresh.Action ledger)
    (fun request => environmentFresh.Response request.1 request.2) (Finset (Fin 2)) Unit Empty :=
  .request ⟨∅, ⟨by decide⟩⟩ fun fresh => .read fun ledger => .write (insert fresh.1 ledger) (.pure ())

/-- **A stale request records nothing**: from the ledger `{1}`, the reply is
fresh for the empty ledger, and the client's ledger stays `{1}`. -/
theorem stale_request_records_nothing :
    (ServiceResumption.runWorlds (fun request : (Σ ledger, environmentFresh.Action ledger) =>
        preferOne request.1 request.2) staleClient {1}).map (fun result => result.world.state) = [{1}] := by
  simp only [ServiceResumption.runWorlds, staleClient, ServiceResumption.runWorldsAt_request,
    ServiceResumption.runWorldsAt_read, ServiceResumption.runWorldsAt_write,
    ServiceResumption.runWorldsAt_pure, List.map_cons, List.map_nil]
  decide

/-! ## Revision by merging: counts do not transport -/

/-- Insertion after merging the observation `0` into the ledger. -/
def afterMerge : InteractionStructure (Finset (Fin 2)) where
  Action ledger := PLift ((ledger ∪ {0}).card < 2)
  Response ledger _ := {i : Fin 2 // i ∉ ledger ∪ {0}}
  next ledger _ response := insert response.1 (ledger ∪ {0})

/-- **Counts do not transport across a merge**: `{0}` and `{1}` have the same
counts, yet after merging `{0}` an insertion is available in the first and not
in the second, so the merged interface does not descend along the counts. -/
theorem afterMerge_not_descends : IsEmpty (Descends counts afterMerge) := by
  refine ⟨fun D => ?_⟩
  have same : counts {0} = counts {1} := by rw [counts_singleton, counts_singleton]
  have available : D.quotient.Action (counts {0}) :=
    (D.actions {0}).symm (PLift.up (by decide : (({0} : Finset (Fin 2)) ∪ {0}).card < 2))
  rw [same] at available
  exact absurd (PLift.down (D.actions {1} available)) (by decide)

/-- A request for an identity fresh for the empty ledger, then return. -/
def staleRequest : ServiceResumption.Resumption (Σ ledger, environmentFresh.Action ledger)
    (fun request => environmentFresh.Response request.1 request.2) (Finset (Fin 2)) Unit Empty :=
  .request ⟨∅, ⟨by decide⟩⟩ fun _ => .pure ()

theorem staleRequest_requestOnly : RequestOnly staleRequest := .request _ _ fun _ => .pure ()

/-- **On a world-dependent interface a request-only resumption need not be a
program at the current world**: no program at `{1}` requests at the empty
ledger.  On one world it always is (`InteractionStructures.ofService_programs`). -/
theorem stale_request_not_a_program :
    ¬ ∃ program : Program environmentFresh Unit {1}, program.toResumption {1} = staleRequest := by
  rintro ⟨program, same⟩
  cases program with
  | done answer => cases same
  | act action rest =>
      simp only [Program.toResumption, staleRequest] at same
      injection same with worlds _
      have ledgers : ({1} : Finset (Fin 2)) = ∅ := congrArg Sigma.fst worlds
      exact absurd ledgers (by decide)

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.FreshnessProvision
