module

public import Mettapedia.Languages.MeTTa.HE.GroundedIntegerTables
public import Mettapedia.Machines.Specialization.ComparisonDelivery
public import Mettapedia.Machines.SliceSupport

/-!
# Comparing a returned truth value to a Boolean literal

After the written arguments have passed the HE type check, a fixed
Boolean operand determines the shared type of equality. A delivered
comparison may still be stuck. Such a packet retains the host's decision
with its original environment. A literal consumer cannot discard a
second answer or equate an unfinished run to an empty one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.BooleanComparisonDelivery

open Mettapedia.Machines Specialization
open CallObservation CallDelivery ComparisonDelivery
open Mettapedia.GSLT.Dynamics.ContextualQuery (Key select literal_selection)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open GroundedIntegerTables
open Mettapedia.Languages.MeTTa.PeTTa.CheckedCardinality

variable {N E T F B S : Type}

def operands (first literal value : Bool) : List Atom :=
  let fixed := Atom.grounded (.bool literal)
  let computed := Atom.grounded (.bool value)
  if first then [fixed,computed] else [computed,fixed]

theorem delivered (first literal value : Bool) :
    measuredOutcome (.symbol "==") (operands first literal value) =
      .ok [(.grounded (.bool (if literal then value else !value)), Bindings.empty)] := by
  cases first <;> cases literal <;> cases value <;> rfl

variable (first literal : Bool) (arms : List (Bool × B))
  (unresolved : E → Option (E × B)) (stalled : E → T → Option (E × B))

/-- The caller owns typed refusal, a stuck comparison and any open
unification. The equality dispatch here is the ground operation. -/
noncomputable def written (p : Packet E T) : Option (E × B) :=
  match p.2 with
  | none => unresolved p.1
  | some (.stuck call) => stalled p.1 call
  | some (.truth v) =>
    match measuredOutcome (.symbol "==") (operands first literal v) with
    | .ok [(.grounded (.bool out),_)] => select (Key.truth (Term := T) out) p.1 arms
    | _ => none

def specialized (p : Packet E T) : Option (E × B) :=
  match p.2 with
  | some (.truth v) =>
    (arms.find? fun arm => arm.1 == (if literal then v else !v)).map fun arm => (p.1,arm.2)
  | some (.stuck call) => stalled p.1 call
  | none => none

variable {rules : N → List (Origin N)} {root : Origin N} {steps : Nat}

theorem packet (ok : follow rules steps root) {p : Packet E T}
    (returned : Returns rules root p.2) :
    specialized literal arms stalled p = written first literal arms unresolved stalled p := by
  obtain ⟨k,read⟩ := finite_return ok returned
  cases k with
  | stuck => simp only [specialized,written,read]
  | truth => simp only [specialized,written,read,delivered,literal_selection]

/-- Reuse the comparison analysis across a disjoint edit, then consume
the actual new prefix. Every answer keeps its path and the run keeps
its stop reason. No past answer stream is used. -/
theorem prefix_after_edit {old : N → List (Origin N)}
    {lane : SupportWord.Lane N} {dirty : SparseOccupancy.Word}
    (covered : SupportWord.Changes lane old rules dirty)
    (ok : (ReadOnlyQuery.run old (inspect steps root)).answer)
    (clear : SupportWord.separated
      (SupportWord.footprint lane (ReadOnlyQuery.run old (inspect steps root)).reads) dirty)
    {body : Expr (Packet E T) F} (deriv : Origins rules body root)
    (world : F → List (Packet E T)) (seen : RunObservation S (Packet E T))
    (prefixOf : seen.answerOccurrences <+: evaluate world body) :
    consume (specialized literal arms stalled) seen =
      consume (written first literal arms unresolved stalled) seen := by
  have valid := SupportWord.untouched lane covered (ReadOnlyQuery.run_agrees _ _) clear
  have now : follow rules steps root = true := by
    rw [← (inspect_correct rules steps root).1,
      ReadOnlyQuery.run_eq_of_agrees old rules _ valid,ok]
  unfold consume
  congr 1
  apply List.map_congr_left
  rintro ⟨p,path⟩ member
  have observed : p ∈ seen.answerOccurrences := List.mem_map.mpr ⟨(p,path),member,rfl⟩
  rw [packet first literal arms unresolved stalled now (p := p)
    (origins_sound deriv world p (prefixOf.subset observed))]

theorem two_answers :
    let seen : RunObservation Nat (Packet Nat Nat) :=
      ⟨[((2,some (.truth true)),[0]),((2,some (.truth true)),[1])],.interrupted .cancelled⟩
    let out := consume (specialized false [(false,7),(false,9)] (fun _ _ => none)) seen
    out.answers = [(some (2,7),[0]),(some (2,7),[1])] ∧
      out.stop.externalInterruption = some .cancelled := by decide +kernel

theorem stuck_and_open :
    let arms := [(true,4)]
    let wait : Nat → Nat → Option (Nat × Nat) := fun env term => some (env,term)
    let bind : Nat → Option (Nat × Nat) := fun env => some (env+1,4)
    specialized false arms wait (7,some (.stuck 3)) ≠
      specialized false arms wait (7,some (.truth false)) ∧
    specialized false arms wait (7,none) ≠ written true false arms bind wait (7,none) := by
  exact ⟨by decide,nofun⟩

end Mettapedia.Languages.MeTTa.HE.BooleanComparisonDelivery
