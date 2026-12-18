module

public import Mettapedia.GSLT.Compilation.Correctness.GuardedParameters
public import Mettapedia.GSLT.LanguageDef.CaptureScope

/-!
# Transport under quantified guards

At each local use the actual variable assignment and the variable's
capture site change together. In particular a member can shadow an
outer argument with the same spelling. A permutation cannot change
which of these checks succeeds.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Guarded

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open LanguageDef.CaptureScope (captureDepth_bodySites_parameter captureDepth_bodySites_other)
open Control.OperatorTemplates (term args)

variable {old new : GrammarRule} (r : Image old new) {p : Premise}

theorem remains : ∀ q : Premise, condition (r.premise q) = condition q
  | .forAll _ _ q => remains q
  | .freshness _ | .congruence .. | .scopedStep _ | .relationQuery .. => rfl

theorem at_local (u : Pattern) (d : Nat) (c x : String) (eligible : condition p) :
    Inputs.schematic.localSites (implicitFrame u d) c x p =
      implicitFrame (.apply "" [bodySites u c x]) (max d ((captureDepth c 0 u).getD 0)) := by
  cases p <;> try contradiction
  all_goals
    simp only [Inputs.localSites,implicitFrame,Inputs.inputSites,stepEndpoints,premiseSites,
      List.map_nil,ite_self,List.nil_append,Option.map_none]

def together (u v : Pattern) := ∀ x, captureDepth x 0 u = captureDepth x 0 v

variable {u v : Pattern} (place : together u v)

theorem under (c x : String) (place : together u v) :
    together (.apply "" [bodySites u c x]) (.apply "" [bodySites v c x]) := by
  intro y
  have same : captureDepth y 0 (bodySites u c x) = captureDepth y 0 (bodySites v c x) := by
    by_cases h : y = x
    · subst y
      rw [captureDepth_bodySites_parameter,captureDepth_bodySites_parameter,place c]
    · rw [captureDepth_bodySites_other _ _ _ h,captureDepth_bodySites_other _ _ _ h,place y]
  simp only [captureDepth,captureDepthList,same]

private theorem members {α β γ : Type} (xs : List α) (m : α → β)
    (f : α → Option γ) (g : β → Option γ) (same : ∀ x, (g (m x)).isSome = (f x).isSome) :
    ((xs.map m).mapM g).isSome = (xs.mapM f).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [reorder.allDefined,reorder.allDefined]
  constructor
  · intro all x mem
    rw [← same]
    exact all _ (List.mem_map_of_mem mem)
  · intro all x mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    rw [same]
    exact all _ ha

variable (named : namedArguments? old new) {bs cs : Bindings}
  (assign : Assignment r.action bs cs)

include named assign place

theorem same_check (d : Nat) (eligible : condition p) :
    (check (implicitFrame v d) cs (r.premise p)).isSome =
      (check (implicitFrame u d) bs p).isSome := by
  induction p generalizing u v bs cs d with
  | freshness fc =>
    obtain ⟨x,t⟩ := fc
    simp only [Image.premise,check,Assignment.fresh r named assign place]
    cases Guard.fresh (some (implicitFrame u d)) bs ⟨x,t⟩ <;> rfl
  | forAll c x p ih =>
    rw [Image.premise,check,check,assign.lookup]
    cases hit : bs.lookup c with
    | none => rfl
    | some t =>
      cases t with
      | apply op xs => rw [Option.map_some,r.acts named];rfl
      | collection k xs tail =>
        cases tail with
        | some => rfl
        | none =>
          have allowed : condition (r.premise p) := (remains r p).trans eligible
          simp only [Option.map_some,term,args,Option.bind_eq_bind,Option.bind_some,at_local _ _ c x allowed,
            at_local _ _ c x (show condition p from eligible),place c]
          have same := members xs (term r.action)
            (fun y => check (implicitFrame (.apply "" [bodySites u c x])
              (max d ((captureDepth c 0 v).getD 0))) (bindParameter bs x y) p)
            (fun z => check (implicitFrame (.apply "" [bodySites v c x])
              (max d ((captureDepth c 0 v).getD 0))) (bindParameter cs x z) (r.premise p))
            (fun y => ih (under c x place) (assign.shadow x y) _ eligible)
          have present (ws : Option (List Witness)) :
              (ws.bind (fun ps => pure (Witness.forAll ps))).isSome = ws.isSome := by
            cases ws <;> rfl
          rw [present,present]
          exact same
      | _ => rfl
  | _ => contradiction

theorem same_sequence (d : Nat) {ps : List Premise} (eligible : ps.all condition) :
    (sequence (implicitFrame v d) cs (ps.map r.premise)).isSome =
      (sequence (implicitFrame u d) bs ps).isSome := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons] at eligible
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp eligible
    have both (a : Option Witness) (b : Option (List Witness)) :
        (do return (← a) :: (← b) : Option (List Witness)).isSome = (a.isSome && b.isSome) := by
      cases a <;> cases b <;> rfl
    rw [List.map_cons,sequence,sequence,both,both,same_check r place named assign d first]
    exact congrArg (_ && ·) (ih last)

#print axioms same_check
#print axioms same_sequence

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Guarded
