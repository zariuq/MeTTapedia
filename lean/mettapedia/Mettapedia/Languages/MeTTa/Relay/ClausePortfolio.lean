module

public import Mettapedia.Languages.MeTTa.Relay.ClauseExclusion
public import Mettapedia.Machines.PortfolioReach.ServiceShare

/-!
# Model discovery under protected interleaving

An unsuccessful inference policy need not be complete. In the relational
fragment the table worker supplies a terminating route to a verdict. The
list of ranks specifies the visit order, not a requirement to materialize
every table. A live implementation must also check submitted exclusions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ClauseArticle.Cover

open Mettapedia.Logic.LP ClauseModels FirstOrderBridge
open Mettapedia.Machines.PortfolioReach.ServiceShare

abbrev Key (d : Alphabet) :=
  (j : Fin (max 1 d.constants.length)) × Fin (count d (j.val+1))

def keys (d : Alphabet) : List (Key d) :=
  (List.finRange (max 1 d.constants.length)).flatMap fun j =>
    (List.finRange (count d (j.val+1))).map (Sigma.mk j)

theorem present (d : Alphabet) (i : Key d) : i ∈ keys d := by
  obtain ⟨j,r⟩ := i
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,
    List.mem_map.mpr ⟨r,List.mem_finRange r,rfl⟩⟩

theorem length_keys (d : Alphabet) :
    (keys d).length = atSize d (max 1 d.constants.length) := by
  simp only [keys,List.length_flatMap,List.length_ofFn,
    ← List.ofFn_eq_map,List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun j => count d (j+1)) _

variable {d : Alphabet} (ff : (sig d).isFunctionFree) (p : Problem (sig d))

def table (i : Key d) := (rank ff (i.1.val+1)).symm i.2

def acceptsKey (i : Key d) := localCheck (table ff i) p

theorem hit {i : Key d} (matched : (keys d).find? (acceptsKey ff p) = some i) :
    @Models _ p (Fin (i.1.val+1)) (table ff i).structureOf :=
  ((localCheck_iff (table ff i) p).mp (List.find?_some (p := acceptsKey ff p) matched)).2

theorem miss (missing : (keys d).find? (acceptsKey ff p) = none)
    {M : Type*} [(language (sig d)).Structure M] [Nonempty M] : ¬ Models p M := by
  intro model
  obtain ⟨k,pos,le,T,yes⟩ := small_model ff model
  cases k with
  | zero => contradiction
  | succ n =>
    have below : n < max 1 d.constants.length := by simpa [bound, sig] using le
    let i : Key d := ⟨⟨n,below⟩,rank ff (n+1) T⟩
    apply List.find?_eq_none.mp missing i (present d i)
    simp only [i,acceptsKey,table,Equiv.symm_apply_apply]
    exact (localCheck_iff T p).mpr ⟨pos,yes⟩

/-- A protected execution either finds a checked interpretation or
excludes all nonempty interpretations. Here advice is the sequence of
requests until a separate proof wins or the indicated service is due.
The theorem bounds table visits, not the cost of the proof worker. -/
theorem protected_decision (burst : ℕ) (s : Counts) (advice : List Bool)
    (time : budget burst s (atSize d (max 1 d.constants.length)) ≤ advice.length) :
    let last := Scan.after (acceptsKey ff p) (keys d) burst s advice
    Scan.ready last = true ∧
      (∀ i, last.1 = some i → @Models _ p (Fin (i.1.val+1)) (table ff i).structureOf) ∧
      (last.1 = none → ∀ (M : Type*) [m : (language (sig d)).Structure M] [Nonempty M],
        ¬ @Models _ p M m) := by
  rw [← length_keys] at time
  obtain ⟨ready, final⟩ := Scan.service (acceptsKey ff p) (keys d) burst s advice time
  refine ⟨ready,fun i h => hit ff p (final.symm.trans h),?_⟩
  intro refused M inst ne
  exact miss ff p (final.symm.trans refused)

end Mettapedia.Languages.MeTTa.Relay.ClauseArticle.Cover
