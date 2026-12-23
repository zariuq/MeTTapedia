module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval

/-!
# Immediate returns at an HE equation boundary

The completed evaluator runs a function at the producer boundary and
dispatches its result to a separate return continuation. For an immediate
return the first stage supplies precisely one raw payload in the matched
frame. The return continuation remains responsible for the expected type,
the effects, and every answer of evaluating that payload.

The equivalence is on the ordered work list after matching. No rule is
removed, and standalone functions retain their syntax-return semantics.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.ImmediateEquationReturn

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Steps Spec.Eval.Completed Spec.Eval.Completed.Stateful

def body (v : Entry.Value) : Entry.Value := .expression .active [.symbol "return",v]

def delimiter (v : Entry.Value) : Entry.Value := .expression .active [.symbol "function",body v]

def wrap (x : Atom) : Atom := .expression [.symbol "function",.expression [.symbol "return",x]]

variable {Context World : Type} {environment : WorldEnvironment Context World}
  {label : Context} {world final : World} {live : List Atom} {scope : List String}
  {caller : Option Atom} {frame : Frame} {results : List Result} {policy : Policy}
  {planning : Option (CallPlanner Context World)} {v : Entry.Value}

private theorem active (p : Entry.RebuildPolicy) (a b : Atom) :
    Entry.Value.rebuildStatus p .active a b = .active := by
  cases p <;> simp [Entry.Value.rebuildStatus]

theorem read_body (p : Policy) (f : Frame) (x : Entry.Value) :
    f.read p (body x) = body (f.read p x) := by
  simp [body,Frame.read,Entry.Value.substitute,active]

theorem read_wrap (p : Policy) (f : Frame) (x : Atom) :
    f.read p (.ofAtom (wrap x)) = delimiter (f.read p (.ofAtom x)) := by
  simp [wrap,delimiter,body,Frame.read,Entry.Value.ofAtom,Entry.Value.substitute,active]

private theorem raw_step
    (step : Stateful.MinimalRel environment label world live scope caller v frame results final
      (policy := policy) (planning := planning))
    (terminal : Minimal.embeddedInstruction v.erase = false) :
    results = [(v,frame)] ∧ final = world := by
  cases step <;> simp_all [Minimal.embeddedInstruction,Entry.Value.erase]

private theorem returned
    (step : Stateful.BodyRel environment label world live scope caller (body v) frame results final
      (policy := policy) (planning := planning)) :
    results = [(body (frame.read policy v),frame)] ∧ final = world := by
  cases step with
  | run first next =>
    obtain ⟨rfl,rfl⟩ := raw_step first (by simp [body,Entry.Value.erase,Minimal.embeddedInstruction])
    have read := Stateful.BoundaryBatchRel.single_iff.mp next
    cases read with
    | bodyTerminal => exact ⟨by rw [read_body],rfl⟩
    | bodyResume active _ =>
      rw [read_body] at active
      simp [body,Entry.Value.erase,Minimal.embeddedInstruction] at active

/-- The wrapper cannot call an operation hidden inside its return payload.
The frame may bind free variables, including variables shared with the caller. -/
theorem immediate
    (step : Stateful.MinimalRel environment label world live scope caller (delimiter v)
      frame results final (policy := policy) (planning := planning)) :
    results = [(frame.read policy v,frame)] ∧ final = world := by
  generalize entry : delimiter v = input at step
  cases step with
  | data falseHead =>
    rw [← entry] at falseHead
    simp [delimiter,body,Entry.Value.erase,Minimal.embeddedInstruction] at falseHead
  | function _ inside next =>
    unfold delimiter at entry
    cases entry
    obtain ⟨rfl,rfl⟩ := returned inside
    have result := Stateful.BoundaryBatchRel.single_iff.mp next
    unfold body at result
    cases result with
    | functionReturn => exact ⟨rfl,rfl⟩
    | functionNoReturn bad =>
      exact (bad (frame.read policy v).erase (by simp [Entry.Value.erase])).elim
  | _ => simp [delimiter] at entry

private theorem pending (p : Policy) (x : Entry.Value) : FunctionPending p (delimiter x) := by
  refine ⟨⟨(body x).erase,?_⟩,Or.inr rfl⟩
  simp [delimiter,Entry.Value.erase]

theorem producer :
    Stateful.BoundaryRel environment label world live scope caller .producer (delimiter v)
      frame results final (policy := policy) (planning := planning) ↔
      results = [(frame.read policy v,frame)] ∧ final = world := by
  constructor
  · intro step
    cases step with
    | producerRaw no => exact (no (pending ..)).elim
    | producerFunction _ work => exact immediate work
  · rintro ⟨answers,later⟩
    subst results final
    apply Stateful.BoundaryRel.producerFunction (pending policy v)
    refine .function (world1 := world) (raw := [(body (frame.read policy v),frame)]) rfl ?_ ?_
    · refine .run (world1 := world) (raw := [(body v,frame)])
        (.data (by simp [body,Entry.Value.erase,Minimal.embeddedInstruction])) ?_
      apply Stateful.BoundaryBatchRel.single_iff.mpr
      simpa only [read_body] using
        (Stateful.BoundaryRel.bodyTerminal (value := body v) (frame := frame)
          (policy := policy) (planning := planning)
          (by rw [read_body]; simp [body,Entry.Value.erase,Minimal.embeddedInstruction]))
    · exact Stateful.BoundaryBatchRel.single_iff.mpr .functionReturn

private theorem raw_producer (ordinary : ¬FunctionPending policy v) :
    Stateful.BoundaryRel environment label world live scope caller .producer v
      frame results final (policy := policy) (planning := planning) ↔
      results = [(v,frame)] ∧ final = world := by
  constructor
  · intro step
    cases step with
    | producerRaw => exact ⟨rfl,rfl⟩
    | producerFunction pending _ => exact (ordinary pending).elim
  · rintro ⟨rfl,rfl⟩
    exact .producerRaw ordinary

/-- Atoms with no operands cannot become function syntax under substitution.
An application also needs a fixed, enabled head distinct from the delimiters. -/
def canExpose (enabled : String → Bool) : Atom → Bool
  | .symbol _ | .grounded _ | .expression [] => true
  | .expression (.symbol head :: _) =>
      head != "function" && head != "return" && enabled head
  | _ => false

theorem read_not_pending {enabled : String → Bool} {payload : Atom}
    (allowed : canExpose enabled payload = true) (p : Policy) (f : Frame) :
    ¬FunctionPending p (f.read p (.ofAtom payload)) := by
  rintro ⟨⟨value,shape⟩,_⟩
  unfold canExpose at allowed
  split at allowed <;>
    simp_all [Frame.read,Entry.Value.ofAtom,Entry.Value.substitute,Entry.Value.erase]

/-- Keep the original delimiter when the payload may become a function
in the matched frame or its head is outside the plan. -/
def expose (enabled : String → Bool) : Atom → Atom
  | .expression [.symbol "function", .expression [.symbol "return",payload]] =>
      if canExpose enabled payload then payload else wrap payload
  | other => other

theorem expose_producer (enabled : String → Bool) (x : Atom) :
    Stateful.BoundaryRel environment label world live scope caller .producer
      (frame.read policy (.ofAtom (expose enabled x))) frame results final
      (policy := policy) (planning := planning) ↔
    Stateful.BoundaryRel environment label world live scope caller .producer
      (frame.read policy (.ofAtom x)) frame results final
      (policy := policy) (planning := planning) := by
  unfold expose
  split
  · rename_i payload
    split
    · rename_i allowed
      rw [raw_producer (read_not_pending allowed policy frame)]
      change _ ↔ Stateful.BoundaryRel _ _ _ _ _ _ _
        (frame.read policy (.ofAtom (wrap payload))) _ _ _ _ _
      rw [read_wrap,producer,Frame.read_idempotent]
    · rfl
  · rfl

example (enabled : String → Bool) (n : Int) :
    expose enabled (wrap (.grounded (.int n))) = .grounded (.int n) := by
  simp [expose,wrap,canExpose]

example (enabled : String → Bool) (name : String) :
    expose enabled (wrap (.var name)) = wrap (.var name) := by
  simp [expose,wrap,canExpose]

/-- Preserve occurrence identity and the matched pattern, including its
original left and right sides. Only the executable body is projected. -/
def project (enabled : String → Bool) (work : EquationWork) : EquationWork :=
  {work with body := expose enabled work.body}

/-- Every ordered answer, binding and final world is preserved in both
directions. The tail runs after the original return continuation, even on
a stuck, empty or diagnostic result. The list may contain repeated rules. -/
theorem equations (enabled : String → Bool) (works : List EquationWork)
    (original : Entry.Value) (expected : Atom) :
    Stateful.EquationBodiesRel environment label world live scope original expected frame
      (works.map (project enabled)) results final (policy := policy) (planning := planning) ↔
    Stateful.EquationBodiesRel environment label world live scope original expected frame
      works results final (policy := policy) (planning := planning) := by
  induction works generalizing world results with
  | nil => rfl
  | cons work rest ih =>
    rw [List.map_cons]
    constructor
    · intro steps
      cases steps with
      | cons matched unified produced continued tail =>
        exact .cons matched unified ((expose_producer enabled work.body).mp produced)
          continued (ih.mp tail)
    · intro steps
      cases steps with
      | cons matched unified produced continued tail =>
        exact .cons matched unified ((expose_producer enabled work.body).mpr produced)
          continued (ih.mpr tail)

/-- An extra delimiter changes what a producer returns. Treating its
payload as another function to enter would strip the inner delimiter. -/
theorem nested_return (env : WorldEnvironment Context World) (ctx : Context)
    (initial : World) (p : Policy) :
    let inner := delimiter (.symbol "answer")
    Stateful.BoundaryRel env ctx initial [] [] none .producer (delimiter inner)
      Frame.empty [(inner,Frame.empty)] initial (policy := p) ∧
    ¬Stateful.BoundaryRel env ctx initial [] [] none .producer inner
      Frame.empty [(inner,Frame.empty)] initial (policy := p) := by
  dsimp only
  rw [producer,producer,Frame.read_empty,Frame.read_empty]
  exact ⟨⟨rfl,rfl⟩,fun h => by cases h.1⟩

end Mettapedia.Languages.MeTTa.HE.ImmediateEquationReturn
