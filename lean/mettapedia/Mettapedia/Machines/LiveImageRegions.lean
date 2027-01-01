module

public import Mettapedia.Machines.RememberedImages
public import Mettapedia.Machines.LiveRegionAdmission

/-!
# Live regions for agreement and candidate readback

A language may compare normalized expressions, retain assumptions or
update its state on a reply. This worker bypasses a comparison only
on success. It emits the same reply-dependent state change. A failure
of the trial leaves the question to the next worker.

Among positive shortcuts justified for every reflexive comparison, the
union of the finite-budget regions is greatest. A particular language
may allow more, for example conversion between distinct expressions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

open Mettapedia.TypeTheory Mettapedia.TypeTheory.IndexedPolynomial
open Cursor Cursor.LiveAdmission

variable {V T L State World : Type}

namespace Machine

variable (M : Machine T V L) (cache : History V State)

def readback (space fuel : Nat) (source candidate : V) : T :=
  if M.attempt cache space fuel source candidate then M.read candidate else M.read source

theorem readback_exact (safe : cache.hits ⊆ M.earlyRegion) (space fuel : Nat)
    (source candidate : V) : M.readback cache space fuel source candidate = M.read source := by
  unfold readback
  split
  · rename_i ok
    exact (M.attempt_sound cache safe ok).symm
  · rfl

theorem some_budget_iff (safe : cache.hits ⊆ M.earlyRegion) (x y : V) :
    (∃ limit, M.attempt cache limit limit x y = true) ↔ M.read x = M.read y := by
  constructor
  · rintro ⟨_, ok⟩
    exact M.attempt_sound cache safe ok
  · intro eq
    exact ⟨M.nodes (M.read x), (M.attempt_iff cache safe le_rfl le_rfl).mpr eq⟩

end Machine

namespace Live

abbrev protocol (V : Type) : IndexedPolynomial Unit (fun _ => Unit) where
  Shape _ _ := V × V
  Position _ := Bool
  next _ _ := ()

variable (machine : World → Machine T V L) (test : World → T → T → Bool)
  (update : World → V × V → Bool → World)

def reference : Provider (protocol V) where
  State _ _ := World
  step world request :=
    let read := (machine world).read
    let answer := test world (read request.1) (read request.2)
    ⟨answer, update world request answer⟩

variable (reflects : ∀ w t, test w t t = true)
  (cache : History V State) (safe : ∀ w, cache.hits ⊆ (machine w).earlyRegion)

def worker (space fuel : Nat) : PartialWorker (reference machine test update) where
  attempt world request :=
    if (machine world).attempt cache space fuel request.1 request.2 then
      some ⟨true, update world request true⟩
    else none
  correct := by
    intro base index w request response ok
    dsimp only at ok
    split at ok
    · rename_i yes
      have same := (machine w).attempt_sound cache (safe w) yes
      cases ok
      simp only [reference, same]
      rw [reflects w ((machine w).read request.2)]
    · contradiction

/-- Selection depends on the state at the time of this request. -/
def region (w : PartialWorker (reference machine test update)) : Set (World × V × V) :=
  {e | (w.attempt (base := ()) (index := ()) e.1 e.2).isSome = true}

theorem alternative (a b : PartialWorker (reference machine test update)) :
    region machine test update (a.orElse b) =
      region machine test update a ∪ region machine test update b := by
  ext e
  simp only [region, Set.mem_ofPred_eq, Set.mem_union]
  rw [PartialWorker.orElse_admission a b (base := ()) (index := ()) e.1 e.2, Bool.or_eq_true]

theorem selected (space fuel : Nat) (w : World) (x y : V) :
    (w, x, y) ∈ region machine test update
        (worker machine test update reflects cache safe space fuel) ↔
      (machine w).attempt cache space fuel x y = true := by
  simp only [region, Set.mem_ofPred_eq, worker]
  split <;> simp_all

theorem monotone {space fuel more later : Nat} (room : space ≤ more) (time : fuel ≤ later) :
    region machine test update (worker machine test update reflects cache safe space fuel) ⊆
      region machine test update (worker machine test update reflects cache safe more later) := by
  rintro ⟨w, x, y⟩ hit
  rw [selected] at hit ⊢
  exact (machine w).grow cache room time hit

/-- A proof that a positive shortcut works for every reflexive client
must also handle a client that observes raw syntax. -/
def uniform : Set (World × V × V) :=
  {e | ∀ observe : T → T → Bool, (∀ t, observe t t = true) →
    observe ((machine e.1).read e.2.1) ((machine e.1).read e.2.2) = true}

theorem uniform_iff (w : World) (x y : V) :
    (w, x, y) ∈ uniform machine ↔ (machine w).read x = (machine w).read y := by
  constructor
  · intro h
    classical
    have exactTest := h (fun a b => decide (a = b)) (by simp)
    exact of_decide_eq_true exactTest
  · intro eq observe reflexive
    change observe ((machine w).read x) ((machine w).read y) = true
    rw [eq, reflexive]

/-- Every uniformly legal success is realized at some finite bound.
No assumption on the total size of the environment occurs in the bound. -/
theorem greatest :
    (⋃ n : Nat, region machine test update (worker machine test update reflects cache safe n n)) =
      uniform machine := by
  ext ⟨w, x, y⟩
  rw [Set.mem_iUnion, uniform_iff, ← (machine w).some_budget_iff cache (safe w)]
  exact exists_congr fun n => selected machine test update reflects cache safe n n w x y

end Live

end Mettapedia.Machines.ImageAgreement
