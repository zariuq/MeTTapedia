module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery
public import Mettapedia.Logic.ConstraintTypes.TraceProgress

/-! Recursive depth is a suspension boundary, not a type outcome. Increasing
depth preserves the ordered offers already made, including their bindings. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (TypeTerm undefinedType named)
open MainlineOpenTypeGuard (Annotation)
open IndependentTypeOutput (elements isVariable parts row)

def MayResume : Issue → Prop
  | .depthLimit _ _ => True
  | _ => False

abbrev Improves := @Trace.Progress Frame Issue Empty MayResume

def Extends (before after : Query) : Prop := ∀ frame subject wanted,
  Improves (before frame subject wanted) (after frame subject wanted)

private theorem scan_improves {before after : Annotation → Search}
    (each : ∀ entry, Improves (before entry) (after entry)) (library : List Annotation) :
    Improves (scan before library) (scan after library) := by
  induction library with
  | nil => exact .done
  | cons entry rest ih => exact (each entry).append ih

private theorem checks_improve {before after : Query} (queryGrows : Extends before after)
    (obligations : List (TypeTerm × TypeTerm)) (frame : Frame) :
    Improves (checks before obligations frame) (checks after obligations frame) := by
  induction obligations generalizing frame with
  | nil => exact Trace.Progress.refl _
  | cons head rest ih => exact (queryGrows _ head.1 head.2).bind ih

private theorem children_improve {before after : Query} (queryGrows : Extends before after)
    (subjects requests : List TypeTerm) (frame : Frame) :
    Improves (children before subjects requests frame) (children after subjects requests frame) := by
  induction subjects generalizing requests frame with
  | nil => cases requests <;> exact Trace.Progress.refl _
  | cons subject rest ih =>
    cases requests with
    | nil => exact .done
    | cons expected pending => exact (queryGrows frame subject expected).bind (ih pending)

private theorem declaration_improves {before after : Query} (queryGrows : Extends before after)
    (fuel : Nat) (frame : Frame) (head : TypeTerm) (actuals : List TypeTerm) (wanted : TypeTerm) (fact : Annotation) :
    Improves (functionDeclaration fuel before frame head actuals wanted fact)
      (functionDeclaration fuel after frame head actuals wanted fact) := by
  simp only [functionDeclaration]
  refine Trace.Progress.bind (Trace.Progress.refl _) ?_
  intro matched
  by_cases openSpine : isVariable (matched.read (frame.activate fact).1.type) = true
  · simp only [if_pos openSpine, MainlineRecursiveTypeQuery.openSpine]
    exact (Trace.Progress.bind (Trace.Progress.refl _) (fun _ =>
      Trace.Progress.bind (Trace.Progress.refl _) (checks_improve queryGrows _))).append (Trace.Progress.refl _)
  · simp only [if_neg openSpine]
    cases shape : elements (matched.read (frame.activate fact).1.type) with
    | none => exact .done
    | some fields =>
      cases fields with
      | nil => exact .done
      | cons marker tail =>
        simp only []
        cases ready : parts actuals.length (named "->" :: tail) with
        | none => exact .done
        | some plan =>
          obtain ⟨domains, output⟩ := plan
          exact Trace.Progress.bind (Trace.Progress.refl _) (fun _ =>
            Trace.Progress.bind (Trace.Progress.refl _) (checks_improve queryGrows _))

private theorem functions_improve {before after : Query} (queryGrows : Extends before after)
    (fuel : Nat) (library : List Annotation) : Extends (functions fuel before library) (functions fuel after library) := by
  intro frame subject wanted
  cases shape : elements (frame.read subject) with
  | none => simp only [functions, shape]; exact .done
  | some items =>
    cases items with
    | nil => simp only [functions, shape]; exact .done
    | cons head args =>
      by_cases free : isVariable head = true
      · simp only [functions, shape, if_pos free]; exact .done
      · simp only [functions, shape, if_neg free]
        exact scan_improves (declaration_improves queryGrows fuel frame head args wanted) library

private theorem structural_improves {before after : Query} (queryGrows : Extends before after)
    (fuel : Nat) (frame : Frame) (actuals : List TypeTerm) (wanted : TypeTerm) :
    Improves (structural fuel before frame actuals wanted) (structural fuel after frame actuals wanted) := by
  by_cases free : isVariable (frame.read wanted) = true
  · simp only [structural, if_pos free]
    exact Trace.Progress.bind (Trace.Progress.refl _) (children_improve queryGrows _ _)
  · cases shape : elements (frame.read wanted) with
    | none => simp only [structural, if_neg free, shape]; exact .done
    | some fields => simp only [structural, if_neg free, shape]; exact children_improve queryGrows actuals fields frame

private theorem absence_improves {first second : Search} {otherwise otherwise' : Unit → Search}
    (test : Improves first second) (onAbsent : Improves (otherwise ()) (otherwise' ())) :
    Improves (absent first otherwise) (absent second otherwise') := by
  cases test with
  | done => exact onAbsent
  | fault reason => exact .fault reason
  | reopen retry _ => exact .reopen retry _
  | answer _ _ => exact .done
  | effect impossible _ => cases impossible

private theorem candidates_improve {before after : Query} (queryGrows : Extends before after)
    (fuel : Nat) (library : List Annotation) : Extends (candidates fuel before library) (candidates fuel after library) := by
  intro frame subject wanted
  cases readout : frame.read subject with
  | var _ => simp only [candidates, readout]; exact Trace.Progress.refl _
  | const _ => simp only [candidates, readout]; exact Trace.Progress.refl _
  | app _ fields =>
    simp only [candidates, readout, elements]
    exact (functions_improve queryGrows fuel library frame subject wanted).append
      ((absence_improves (functions_improve queryGrows fuel library frame.fresh.2 subject frame.fresh.1)
        (structural_improves queryGrows fuel frame (List.ofFn fields) wanted)).append (Trace.Progress.refl _))

private theorem fresh_improves (fuel : Nat) (frame : Frame) (wanted : TypeTerm) {raw raw' : TypeTerm → Frame → Search}
    (trials : Improves (raw frame.fresh.1 frame.fresh.2) (raw' frame.fresh.1 frame.fresh.2)) :
    Improves (freshOutput fuel raw frame wanted) (freshOutput fuel raw' frame wanted) := by
  simp only [freshOutput]
  generalize raw frame.fresh.1 frame.fresh.2 = firstTrace at trials ⊢
  generalize raw' frame.fresh.1 frame.fresh.2 = secondTrace at trials ⊢
  cases trials with
  | done => exact Trace.Progress.refl _
  | fault issue => exact .fault issue
  | reopen retry _ => exact .reopen retry _
  | answer first related => exact Trace.Progress.bind (.answer first related) (fun _ => .refl _)
  | effect impossible _ => cases impossible

private theorem demand_improves (frame : Frame) (wanted : TypeTerm) {raw raw' : TypeTerm → Frame → Search}
    (test : Improves (raw frame.fresh.1 frame.fresh.2) (raw' frame.fresh.1 frame.fresh.2))
    (bound : Improves (raw wanted frame) (raw' wanted frame)) :
    Improves (demandUndefined raw frame wanted) (demandUndefined raw' frame wanted) := by
  simp only [demandUndefined]
  generalize raw frame.fresh.1 frame.fresh.2 = firstTrace at test ⊢
  generalize raw' frame.fresh.1 frame.fresh.2 = secondTrace at test ⊢
  cases test with
  | done => exact Trace.Progress.refl _
  | fault issue => exact .fault issue
  | reopen retry _ => exact .reopen retry _
  | answer _ _ => exact bound
  | effect impossible _ => cases impossible

theorem step_improves {before after : Query} (queryGrows : Extends before after) (fuel : Nat) (library : List Annotation) :
    Extends (step fuel before library) (step fuel after library) := by
  intro frame subject wanted
  have raw := candidates_improve queryGrows fuel library
  by_cases free : isVariable (frame.read wanted) = true
  · simp only [step, if_pos free]
    exact fresh_improves _ _ _ (raw _ _ _)
  · by_cases undef : frame.read wanted = undefinedType
    · simp only [step, if_neg free, if_pos undef]
      exact demand_improves _ _ (raw _ _ _) (raw _ _ _)
    · simpa only [step, if_neg free, if_neg undef] using raw frame subject wanted

theorem run_succ_improves (fuel : Nat) (library : List Annotation) (depth : Nat) :
    Extends (run fuel library depth) (run fuel library (depth + 1)) := by
  induction depth with
  | zero => intro frame subject wanted; exact .reopen trivial _
  | succ depth ih => exact step_improves ih fuel library

theorem run_depth_improves (fuel : Nat) (library : List Annotation) {small large : Nat} (larger : small ≤ large) :
    Extends (run fuel library small) (run fuel library large) := by
  induction larger with
  | refl => intro frame subject wanted; exact Trace.Progress.refl _
  | step prior ih =>
    intro frame subject wanted
    exact (ih frame subject wanted).trans (run_succ_improves fuel library _ frame subject wanted)

theorem larger_depth_keeps_the_reached_frame_word (fuel : Nat) (library : List Annotation)
    {small large : Nat} (larger : small ≤ large) (frame : Frame) (subject wanted : TypeTerm) :
    ∃ suffix, (run fuel library large frame subject wanted).answers =
      (run fuel library small frame subject wanted).answers ++ suffix :=
  (run_depth_improves fuel library larger frame subject wanted).answers_extend

theorem completed_query_is_stable (fuel : Nat) (library : List Annotation)
    {small large : Nat} (larger : small ≤ large) (frame : Frame) (subject wanted : TypeTerm)
    (complete : (run fuel library small frame subject wanted).terminalFault = none) :
    run fuel library small frame subject wanted = run fuel library large frame subject wanted :=
  (run_depth_improves fuel library larger frame subject wanted).completed_exact complete

end Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery
