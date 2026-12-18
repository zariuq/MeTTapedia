module

public import Mettapedia.Machines.Specialization.CallObservation
public import Mettapedia.Languages.MeTTa.PeTTa.CheckedCardinality
public import Mettapedia.Machines.RunObservation

/-!
# Independent facts about completed calls and observed prefixes

The same finite control syntax has two analyses. One computes an upper
and lower multiplicity interval. The other classifies individual returns
in the current equation family. A sequence can specialize its second
computation under a fact about the particular packet received. An opaque
operation contributes no rigid-return fact.

This separates specialization of a literal consumer from selection of a
single-result calling convention. The latter requires a cardinality proof.
A pending observation has no completion license, even with no answers.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.CallDelivery

open Mettapedia.Languages.MeTTa.PeTTa.CheckedCardinality
open Mettapedia.GSLT.Dynamics.ContextualQuery (Key literal_selection)
open AnswerCardinality
open CallObservation

variable {N E T F B S : Type}

/-- Structural derivation of the origins of the values a consumer might
receive. The continuation of a sequence sees the producer's refinement. -/
inductive Origins (rules : N → List (Origin N)) :
    Expr (Packet E T) F → Origin N → Prop where
  | ret {p r} : Returns rules r p.2 → Origins rules (.ret p) r
  | fail {r} : Origins rules .failure r
  | unknown (f) : Origins rules (.foreign f) .variable
  | alternatives {l r a b} : Origins rules l a → Origins rules r b →
      Origins rules (.alternatives l r) (.branch a b)
  | seq {l k a b} : Origins rules l a →
      (∀ p, Returns rules a p.2 → Origins rules (k p) b) →
      Origins rules (.sequence l k) b
  | constrain {body a} (accept) : Origins rules body a →
      Origins rules (.constrain body accept) a
  | commit {body a} : Origins rules body a → Origins rules (.commit body) a
  | invoke {f body r} : r ∈ rules f → Origins rules body r →
      Origins rules body (.invoke f)

variable {rules : N → List (Origin N)} {body : Expr (Packet E T) F} {root : Origin N}

theorem origins_sound (deriv : Origins rules body root) (world : F → List (Packet E T)) :
    ∀ p ∈ evaluate world body, Returns rules root p.2 := by
  induction deriv with
  | ret h =>
    intro p hp
    simp only [evaluate, List.mem_singleton] at hp
    exact hp.symm ▸ h
  | fail => simp [evaluate]
  | unknown f => exact fun p _ => .variable p.2
  | alternatives _ _ il ir =>
    intro p hp
    rcases List.mem_append.mp hp with left | right
    · exact .left (il p left)
    · exact .right (ir p right)
  | seq _ _ il ik =>
    intro q hq
    obtain ⟨p, hp, resulting⟩ := List.mem_flatMap.mp hq
    exact ik p (il p hp) q resulting
  | constrain _ _ ih => exact fun p h => ih p (List.mem_filter.mp h).1
  | commit _ ih => exact fun p h => ih p (List.mem_of_mem_take h)
  | invoke h _ ih => exact fun p hp => .invoke h (ih p hp)

/-- Specialize an observer of a finite prefix. Retain the producer's
occurrence paths and stop reason. -/
def consume (k : Packet E T → Option (E × B)) (run : RunObservation S (Packet E T)) :
    RunObservation S (Option (E × B)) :=
  ⟨run.answers.map fun p => (k p.1, p.2), run.stop⟩

variable [DecidableEq N]

theorem prefix_exact (deriv : Origins rules body root) (candidates : List N)
    (accepted : check (infer rules candidates) root = true)
    (world : F → List (Packet E T)) (run : RunObservation S (Packet E T))
    (prefixOf : run.answerOccurrences <+: evaluate world body)
    (arms : List (Bool × B)) (unifyOpen : E → Option (E × B)) :
    consume (direct arms) run = consume (reference unifyOpen arms) run := by
  unfold consume
  congr 1
  apply List.map_congr_left
  rintro ⟨p, path⟩ h
  have observed : p ∈ run.answerOccurrences :=
    List.mem_map.mpr ⟨(p, path), h, rfl⟩
  have returned := origins_sound deriv world p (prefixOf.subset observed)
  obtain ⟨key, hk⟩ := check_sound (greatest rules candidates).2.1 returned accepted
  simp only [reference, direct, hk, literal_selection]
  cases key <;> rfl

/-- Only the completed, bounded convention may replace a sequence by
its first element. The continuation can produce multiple answers. -/
theorem one_packet {A : Type} {grade : Grade}
    (deriv : Origins rules body root) (candidates : List N)
    (accepted : check (infer rules candidates) root = true)
    (counted : Inferred body grade) (upper : AnswerCardinality.Refines grade .optional)
    (world : F → List (Packet E T)) (arms : List (Bool × B))
    (unifyOpen : E → Option (E × B)) (k : Option (E × B) → List A) :
    let packets := evaluate world body
    (packets.take 1).flatMap (fun p => k (direct arms p)) =
      packets.flatMap (fun p => k (reference unifyOpen arms p)) := by
  have le : (evaluate world body).length ≤ 1 := upper _ (inferred_sound counted world)
  dsimp only
  rw [List.take_of_length_le le]
  exact ordered_delivery (greatest rules candidates).2.1 accepted _
    (origins_sound deriv world) arms unifyOpen k

def two : Expr (Packet Nat Nat) Nat :=
  .alternatives (.ret (2, some (.truth true))) (.ret (2, some (.truth true)))

theorem repeated_rigid : Origins (fun _ : Nat => []) two (.branch .rigid .rigid) ∧
    Inferred two .nonempty := by
  exact ⟨.alternatives (.ret (.rigid _)) (.ret (.rigid _)),
    .alternatives (.ret _) (.ret _)⟩

theorem repeated_is_not_optional :
    ¬ ∃ grade, Inferred two grade ∧ AnswerCardinality.Refines grade .optional := by
  rintro ⟨grade, inferred, upper⟩
  have h : (evaluate (fun _ => []) two).length ≤ 1 := upper _ (inferred_sound inferred _)
  exact (by decide : ¬ (2 ≤ 1)) h

theorem pending_is_not_empty :
    let cut : RunObservation Nat (Packet Nat Nat) := ⟨[], .depthCut [(7, [1])] (by decide)⟩
    let result := consume (direct [(true, 4)]) cut
    result.answers = [] ∧ result.stop.depthFrontier = [(7, [1])] := by decide

end Mettapedia.Machines.Specialization.CallDelivery
