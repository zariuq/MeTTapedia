module

public import Mettapedia.GSLT.Dynamics.ConjunctiveBindingJoin

/-! A sequence of read premises can return just the new bindings its caller
uses. The caller retains the bindings it supplied to the match. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ConjunctiveReturnProjection

open ConjunctiveRegionProvenance GenericJoinRegions ConjunctiveRowMatching

variable {n : Nat} {Value Id Result : Type} [DecidableEq Value]

def receive (live : Fin n → Bool) (before after : Environment n Value) : Environment n Value :=
  fun name => (before name).or (if live name then after name else none)

theorem run_extends {before : Environment n Value} {factors : List (Factor (Fin n) Value Id)}
    {answer : Environment n Value × List Id}
    (found : answer ∈ ConjunctiveBindingJoin.run before factors) : Extends before answer.1 := by
  induction factors generalizing before answer with
  | nil =>
      simp [ConjunctiveBindingJoin.run] at found
      subst answer
      exact Extends.refl before
  | cons factor factors ih =>
      obtain ⟨entry, _, next⟩ := List.mem_flatMap.mp found
      cases bound : bindFactor before factor entry with
      | none => simp [bound] at next
      | some after =>
          simp only [bound, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_map] at next
          obtain ⟨inner, member, rfl⟩ := next
          have retained : Extends after inner.1 := ih (answer := inner) member
          exact (bindValues_sound bound).1.trans retained

omit [DecidableEq Value] in
theorem receive_live {live : Fin n → Bool} {before after : Environment n Value}
    (extension : Extends before after) {name : Fin n} (used : live name = true) :
    receive live before after name = after name := by
  cases value : before name with
  | none => simp [receive, value, used]
  | some value' => simp [receive, value, extension name value' value]

/-- The sequence can be replaced inside any continuation that observes only
its live variables. This equality preserves answer order and multiplicity. -/
theorem resume_projected (live : Fin n → Bool) (before : Environment n Value)
    (factors : List (Factor (Fin n) Value Id))
    (resume : Environment n Value → List Id → List Result)
    (qualified : ∀ a b, (∀ name, live name = true → a name = b name) →
      ∀ witnesses, resume a witnesses = resume b witnesses) :
    (ConjunctiveBindingJoin.run before factors).flatMap (fun answer =>
      resume (receive live before answer.1) answer.2) =
    (ConjunctiveBindingJoin.run before factors).flatMap (fun answer =>
      resume answer.1 answer.2) := by
  apply List.flatMap_congr
  intro answer found
  exact qualified _ _ (fun _ used => receive_live (run_extends found) used) _

namespace Controls

def source : Factor (Fin 2) Nat Nat :=
  ⟨2, fun i => .variable i, [(0, fun i => if i = 0 then 8 else 9)]⟩

def observeFirst (live : Fin 2 → Bool) : List (Option Nat) :=
  (ConjunctiveBindingJoin.run (fun _ => none) [source]).map fun answer =>
    receive live (fun _ => none) answer.1 0

theorem local_witness_can_be_dropped : observeFirst (· == 0) = [some 8] := by decide +kernel

theorem dropping_a_needed_output_changes_the_answer : observeFirst (fun _ => false) = [none] := by
  decide +kernel

end Controls

end Mettapedia.GSLT.Dynamics.ConjunctiveReturnProjection
