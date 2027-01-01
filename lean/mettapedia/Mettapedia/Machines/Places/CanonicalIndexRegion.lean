module

public import Mettapedia.Machines.Places.CanonicalIndex
public import Mettapedia.Machines.Places.CanonicalSortReuse

/-!
# Live index requests and sort comparisons

Only the one-unit, positive shortcut is studied here. A check may
have independent duties, such as a freshness premise. The caller
must discharge them before submitting the index request. Unavailable
work and a completed negative answer remain distinguishable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Index

open Mettapedia.TypeTheory Mettapedia.TypeTheory.IndexedPolynomial
open Mettapedia.Machines.Cursor Mettapedia.Machines.Cursor.LiveAdmission
open ImageAgreement

variable {N State : Type}

abbrev protocol (N : Type) : IndexedPolynomial Unit (fun _ => Unit) where
  Shape _ _ := Question N
  Position _ := Option Bool
  next _ _ := ()

def reference (call : Apply N Nat) (same : Tree N → Tree N → Bool) : Provider (protocol N) where
  State _ _ := Nat
  step units q :=
    match q.usual call same units with
    | none => ⟨none,units⟩
    | some (answer,rest) => ⟨some answer,rest⟩

variable (call : Apply N Nat) (same : Tree N → Tree N → Bool)
  (reflexive : ∀ t, same t t = true)

def accepts (worker : PartialWorker (reference call same)) : Set (Question N × Nat × Nat) :=
  {item | worker.attempt (base := ()) (index := ()) item.2.1 item.1 =
    some ⟨some true,item.2.2⟩}

variable [DecidableEq N] (cache : History (Canonical.Request N) State)
    (safe : cache.hits ⊆ Canonical.machine.earlyRegion)

def worker (limit : Nat) : PartialWorker (reference call same) where
  attempt units q := (Question.attempt cache limit units q).map fun rest => ⟨some true,rest⟩
  correct := by
    intro base index units q result hit
    change Nat at units
    change Question N at q
    obtain ⟨k,yes,rfl⟩ := Option.map_eq_some_iff.mp hit
    have usual := Question.succeeds cache safe limit yes call same reflexive
    simp only [reference]
    rw [usual]

theorem admitted_by (limit units rest : Nat) (q : Question N) :
    (q,units,rest) ∈ accepts call same (worker call same reflexive cache safe limit) ↔
      Question.attempt cache limit units q = some rest := by
  simp only [accepts,Set.mem_ofPred_eq,worker]
  constructor
  · intro yes
    obtain ⟨left,hit,eq⟩ := Option.map_eq_some_iff.mp yes
    have sameRest : left = rest := congrArg (fun r : Response (reference call same)
      (base := ()) (index := ()) q => (show Nat from r.2)) eq
    exact hit.trans (congrArg some sameRest)
  · intro hit
    rw [hit]
    rfl

theorem monotone {a b : Nat} (le : a ≤ b) :
    accepts call same (worker call same reflexive cache safe a) ⊆
      accepts call same (worker call same reflexive cache safe b) := by
  rintro ⟨q,n,k⟩ hit
  rw [admitted_by] at hit ⊢
  unfold Question.attempt at hit ⊢
  split at hit
  · rename_i remaining raw bound
    split at hit
    · rename_i both
      obtain ⟨clean,success⟩ := Bool.and_eq_true _ _ |>.mp both
      have more : Canonical.machine.attempt cache b b
          (true,weakened q.index raw) (true,domain q.args q.template) =
          true := Canonical.machine.grow cache le le success
      rw [ite_eq_left ((Bool.and_eq_true _ _).mpr ⟨clean,more⟩)]
      exact hit
    · contradiction
  · contradiction

/-- The state and both views are chosen at the time of the request.
The right hand side is independent of the particular call service,
cache capacity, replacement policy and comparison chosen on the left. -/
theorem largest :
    (⋃ bound, accepts call same (worker call same reflexive cache safe bound)) =
      {item | item.1.uniform item.2.1 item.2.2} := by
  ext ⟨q,n,k⟩
  rw [Set.mem_iUnion,Set.mem_ofPred_eq,← Question.greatest cache safe]
  exact exists_congr fun limit => admitted_by call same reflexive cache safe limit n k q

end Mettapedia.Machines.SortSpelling.Index
