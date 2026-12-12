module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.OrderedDerivations
public import Mettapedia.Logic.TierZero.ScopedFrames

/-!
# Calls for hypothetical judgments

A request is a sequent. A rule instance supplies its ordered premise sequents
from the caller's context. Each recursive call therefore receives exactly the
local assumptions of its premise. The existing scoped rule semantics identifies
which instances are admissible.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ScopedJudgmentCalls

open Mettapedia.Logic.TierZero.Scoped
open CallReturn
open Mettapedia.TypeTheory (IndexedPolynomial)

universe u
variable {T : Theory.{u}} [DecidableEq T.Decl] [DecidableEq T.J]

/-- Use the premise sequents of the selected source instance directly. -/
def rules (lib : List (Sequent T)) :
    OrderedRuleSystem.{u, u} (Sequent T) PUnit (Frames.Source T.Rule) where
  Rule result := {instance_ : Frames.Source T.Rule × List (Sequent T) //
    Frames.premises lib result.1 instance_.1 = some instance_.2}
  premises instance_ := instance_.val.2.map (fun sequent => (sequent, PUnit.unit))
  site instance_ := instance_.val.1

private theorem derives_of_derivation {lib : List (Sequent T)} {q : Sequent T}
    (proof : (rules lib).Derivation q PUnit.unit) : Derives T lib q := by
  let system := rules lib
  have sound (j : Sequent T × PUnit) (d : system.signature.Fix () j) : Derives T lib j.1 := by
    refine IndexedPolynomial.Fix.eliminate system.signature
      (fun _ j _ => Derives T lib j.1) ?_ () j d
    intro _ _ rule _ ih
    apply Frames.of_premises rule.property
    intro premise present
    have cited : (premise, PUnit.unit) ∈ system.premises rule :=
      List.mem_map.mpr ⟨premise, present, rfl⟩
    obtain ⟨i, same⟩ := List.mem_iff_get.mp cited
    have child : Derives T lib ((system.premises rule).get i).1 := ih i
    rw [same] at child
    exact child
  exact sound (q, PUnit.unit) proof

private theorem derivation_of_premises {lib : List (Sequent T)} {q : Sequent T}
    {source : Frames.Source T.Rule} {premises : List (Sequent T)}
    (instance_ : Frames.premises lib q source = some premises)
    (children : ∀ premise ∈ premises, Nonempty ((rules lib).Derivation premise PUnit.unit)) :
    Nonempty ((rules lib).Derivation q PUnit.unit) := by
  classical
  refine ⟨.roll ⟨⟨source, premises⟩, instance_⟩ fun i => ?_⟩
  change Fin (premises.map (fun sequent => (sequent, PUnit.unit))).length at i
  let position : Fin premises.length := ⟨i.val, by simpa using i.isLt⟩
  have child := (children _ (List.get_mem premises position)).some
  simpa [rules, position, OrderedRuleSystem.Derivation, OrderedRuleSystem.signature, List.get_eq_getElem] using child

theorem nonempty_derivation_iff (lib : List (Sequent T)) (q : Sequent T) :
    Nonempty ((rules lib).Derivation q PUnit.unit) ↔ Derives T lib q := by
  constructor
  · rintro ⟨proof⟩
    exact derives_of_derivation proof
  · intro derived
    induction derived with
    | @imported goal member =>
      obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp member
      exact derivation_of_premises (source := .citation i) (premises := [])
        (by simp [Frames.premises, hit]) (by simp)
    | @localAt Γ i j hit =>
      exact derivation_of_premises (source := .inference (.localAt i)) (premises := [])
        (by simp [Frames.premises, presentation, hit]) (by simp)
    | @applyRule Γ r premises j hit _ ih =>
      apply derivation_of_premises (source := .inference (.applyRule r))
        (premises := premises.map (under Γ)) (by simp [Frames.premises, presentation, hit])
      intro premise member
      obtain ⟨child, present, rfl⟩ := List.mem_map.mp member
      exact ih child present

theorem leastModel_iff (lib : List (Sequent T)) (q : Sequent T) :
    (rules lib).calls.leastModel q PUnit.unit ↔ Derives T lib q :=
  ((rules lib).nonempty_derivation_iff_leastModel q PUnit.unit).symm.trans (nonempty_derivation_iff lib q)

theorem walk_iff (lib : List (Sequent T)) (q : Sequent T) :
    (∃ trace, Walk (rules lib).calls ⟨.call q, []⟩ trace ⟨.returned PUnit.unit, []⟩) ↔
      Derives T lib q := by
  simp only [CallReturn.walk_iff]
  exact ((Program.leastModel_iff_derivable (rules lib).calls q PUnit.unit).symm).trans
    (leastModel_iff lib q)

/-- The existing stack interpretation and call-return have the same successful
requests in every local context. -/
theorem walk_iff_frames (lib : List (Sequent T)) (q : Sequent T) :
    (∃ trace, Walk (rules lib).calls ⟨.call q, []⟩ trace ⟨.returned PUnit.unit, []⟩) ↔
      ∃ commands, Frames.exec lib [[q]] commands = some [] :=
  (walk_iff lib q).trans (Frames.frames_iff lib q).symm

def stackCommands (path : OrderedRuleSystem.Trace (Sequent T) PUnit (Frames.Source T.Rule)) :
    List (Frames.Command T.Rule) :=
  path.filterMap fun
    | .enter source => some (.enter source)
    | .yield _ => some .ret
    | _ => none

private theorem exec_premises (lib : List (Sequent T)) (premises : List (Sequent T × PUnit))
    (logs : Fin premises.length → OrderedRuleSystem.Trace (Sequent T) PUnit (Frames.Source T.Rule))
    (value : PUnit) (caller : Frames.Stack T)
    (executed : ∀ i pending rest,
      Frames.exec lib ((premises[i].1 :: pending) :: rest) (stackCommands (logs i)) = some (pending :: rest)) :
    Frames.exec lib (premises.map Prod.fst :: caller)
      (stackCommands (OrderedRuleSystem.premiseTrace premises logs value)) = some caller := by
  induction premises generalizing caller with
  | nil => rfl
  | cons first later ih =>
    rw [OrderedRuleSystem.premiseTrace_cons]
    have head := executed 0 (later.map Prod.fst) caller
    change Frames.exec lib ((first.1 :: later.map Prod.fst) :: caller)
      (stackCommands (logs 0)) = some (later.map Prod.fst :: caller) at head
    have tail := ih (fun i => logs i.succ) caller (fun i => executed i.succ)
    simp only [stackCommands, List.filterMap_cons, List.filterMap_append, List.map_cons] at head tail ⊢
    rw [Frames.exec_append, head]
    exact tail

theorem exec_derivation {lib : List (Sequent T)} {q : Sequent T}
    (proof : (rules lib).Derivation q PUnit.unit) (siblings : List (Sequent T)) (caller : Frames.Stack T) :
    Frames.exec lib ((q :: siblings) :: caller)
      (stackCommands (OrderedRuleSystem.Derivation.trace (rules lib) proof)) = some (siblings :: caller) := by
  let system := rules lib
  have projects (answer : Sequent T × PUnit) (d : system.signature.Fix () answer) :
      ∀ siblings caller, Frames.exec lib ((answer.1 :: siblings) :: caller)
        (stackCommands (OrderedRuleSystem.Derivation.trace system d)) = some (siblings :: caller) := by
    refine IndexedPolynomial.Fix.eliminate system.signature (fun _ answer d => ∀ siblings caller,
      Frames.exec lib ((answer.1 :: siblings) :: caller)
        (stackCommands (OrderedRuleSystem.Derivation.trace system d)) = some (siblings :: caller)) ?_ () answer d
    intro _ answer rule children ih siblings caller
    change Frames.exec lib ((answer.1 :: siblings) :: caller)
      (.enter rule.val.1 :: stackCommands (OrderedRuleSystem.premiseTrace (system.premises rule)
        (fun i => OrderedRuleSystem.Derivation.trace system (children i)) answer.2)) = some (siblings :: caller)
    simp only [Frames.exec, Frames.step, rule.property, Option.map_some, Option.bind_some]
    have subcalls := exec_premises lib (system.premises rule)
      (fun i => OrderedRuleSystem.Derivation.trace system (children i)) answer.2 (siblings :: caller) ih
    simpa [system, rules, List.map_map, Function.comp_def] using subcalls
  exact projects (q, PUnit.unit) proof siblings caller

/-- Project the same entered witnesses into the existing stack checker.
The final return closes its outer frame. -/
theorem walk_projects_to_frames {lib : List (Sequent T)} {q : Sequent T}
    {path : OrderedRuleSystem.Trace (Sequent T) PUnit (Frames.Source T.Rule)}
    (run : Walk (rules lib).calls ⟨.call q, []⟩ path ⟨.returned PUnit.unit, []⟩) :
    Frames.exec lib [[q]] (stackCommands path ++ [.ret]) = some [] := by
  obtain ⟨proof, rfl⟩ := ((rules lib).walk_iff_derivation_trace q PUnit.unit path).mp run
  rw [Frames.exec_append, exec_derivation proof [] []]
  rfl

#print axioms leastModel_iff
#print axioms walk_iff_frames
#print axioms walk_projects_to_frames

end Mettapedia.GSLT.Compilation.Hosting.Premises.ScopedJudgmentCalls
