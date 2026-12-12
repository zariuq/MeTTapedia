module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMixedReturns
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSharedEvalFrames

@[expose] public section

/-!
# Depth at an authored HE instruction

The active atom sits one frame above its actual saved handlers.
The cursor's root marker and a departed active atom are not saved
frames. Wrapper installation supplies the count; the scheduler's
administrative transitions do not.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open HERawFunctionFrames (Cursor Finish Sections plan)
open HERawTypedPreparation (CastReads)
open HELiveRawReturns (Session Site)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open ScheduledAlternatives (Offer)

variable {Context World Parent : Type}

theorem source_depth_of_sections {outside : List String} {finish : Finish}
    {parents : LocalParents} {demand : ReturnDemand} {sections : Sections}
    {entry : BodyEntry} {activation : BodyActivation} {external handlerDepth : Option Nat}
    (installed : activateSections outside finish demand parents entry sections = some activation)
    (handler : finishSourceDepth finish (savedSourceDepth external (parents.map Prod.snd)) = handlerDepth) :
    savedSourceDepth external (activation.cursor :: activation.parents.map Prod.snd) =
      handlerDepth.map (· + sections.frames.length) := by
  induction sections generalizing entry activation with
  | outside chains =>
    simp only [activateSections,Option.some.injEq] at installed
    subst activation
    simp [savedSourceDepth,handler,Sections.frames]
  | function chains status scope farther ih =>
    let saved := (HERawFunctionFrames.WrapperFrame.function status scope).savedAtom
    cases opened : activateSections outside finish demand parents (.pending saved) farther with
    | none => simp [activateSections,saved,opened] at installed
    | some calling =>
      cases closest : farther.savedParent finish.savedParent with
      | none => simp [activateSections,saved,opened,closest] at installed
      | some parent =>
        dsimp only [saved] at opened
        simp only [activateSections,opened,closest,Option.some.injEq] at installed
        subst activation
        have earlier := ih opened
        let current : Cursor := ⟨entry.subject,scope,chains,.functionResult status⟩
        change (finishSourceDepth current.finish
          (savedSourceDepth external (calling.cursor :: calling.parents.map Prod.snd))).map (· + chains.length) = _
        rw [earlier]
        cases handlerDepth <;> simp only [current,finishSourceDepth,Option.map_some,Option.map_none,
          Sections.frames,List.length_append,List.length_map,List.length_cons,Option.some.injEq]
        omega

theorem installed_pending_depth {render : Value → Option String} {outside : List String} {finish : Finish}
    {demand : ReturnDemand} {parents : LocalParents} {program : HERawFunctionFrames.Installation}
    {activation : BodyActivation} {external handlerDepth : Option Nat}
    (installed : activateInstallation render outside finish demand parents program = some activation)
    (handler : finishSourceDepth finish (savedSourceDepth external (parents.map Prod.snd)) = handlerDepth) :
    pendingBodyDepth external activation.cursor activation.parents = handlerDepth.map (· + program.frames.length + 1) := by
  obtain ⟨_,sections⟩ := installed_activation_uses_sections installed
  unfold pendingBodyDepth
  rw [source_depth_of_sections sections handler,Sections.frames_split]
  cases handlerDepth <;> rfl

/-- At an authored root the computed depth is the height of the
installed source wrappers plus one active atom. The opaque external
hint is not consulted when the saved spine reaches the root. -/
theorem authored_depth_is_installed_depth {render : Value → Option String} {input : Value}
    {activation : BodyActivation} (installed : installRoot render input = some activation)
    (hint : Option Nat) :
    pendingBodyDepth hint activation.cursor activation.parents =
      some ((plan .throughFunctions [] input []).frames.length + 1) := by
  have counted := installed_pending_depth (external := hint) (handlerDepth := some 0) installed rfl
  simpa only [Option.map_some,Nat.zero_add] using counted

/-- Inline collection carries exactly the old active depth as the depth
of the saved handler, then installs its operand plus any authored wrappers. -/
theorem capture_operand_depth {render : Value → Option String} {scope : List String} {input : Value}
    {demand : ReturnDemand} {handlerDepth : Option Nat} {activation : BodyActivation}
    (installed : installCaptureOperand render scope input demand handlerDepth = some activation)
    (external : Option Nat) :
    pendingBodyDepth external activation.cursor activation.parents =
      handlerDepth.map (· + (plan .throughFunctions scope input []).frames.length + 1) :=
  installed_pending_depth installed rfl

variable [DecidableEq Parent]

/-- The configured source gate takes priority over ordinary execution.
Only the language's overflow case offers a normal return. An unlocated
instruction or a host abort does not offer such a step. -/
theorem blocked_body_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : Cursor} {frame : RawBindingScopeExit.Frame} {parents : LocalParents}
    {before reached : Session World Parent} {offers : List (Offer (Work Context Parent) Answer)}
    (blocked : bodyDepthGuard env.maxStackDepth (before.parentSourceDepth site.parent) cursor parents ≠ .enter) :
    Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before offers reached ↔
      bodyDepthGuard env.maxStackDepth (before.parentSourceDepth site.parent) cursor parents = .overflow ∧
      reached = before ∧
      offers = [.pending (.functionValue site demand cursor (HERawStackDepth.diagnostic cursor.atom) frame parents)] := by
  have inspected := HERawStackDepth.nonentry_requires_head_inspection blocked
  constructor
  · intro issued
    cases issued with
    | bodyTerminal allowed _ _ => exact (blocked allowed).elim
    | functionInvoke call =>
      generalize current : cursor.atom = atom at call inspected
      cases call <;> simp [HERawStackDepth.mettaHead,HERawStackDepth.emptyHead] at inspected
    | functionMetta _ admitted => exact (blocked admitted).elim
    | functionOverflow overflow => exact ⟨overflow,rfl,rfl⟩
    | functionLocal operation =>
      generalize current : cursor.atom = atom at operation inspected
      cases operation <;> simp [HERawStackDepth.mettaHead,HERawStackDepth.emptyHead] at inspected
    | functionFault _ admitted => exact (blocked admitted).elim
    | functionNativePrimitive ready _ _ =>
      simp [ready.input_eq,HERawNativePrimitive.Invocation.atom,HERawStackDepth.mettaHead,HERawStackDepth.emptyHead] at inspected
    | functionUnify unified =>
      generalize current : cursor.atom = atom at unified inspected
      cases unified <;> simp [HERawStackDepth.mettaHead,HERawStackDepth.emptyHead] at inspected
    | functionRestore restores =>
      obtain ⟨_,_,shape⟩ := restores
      simp [shape,HERawStackDepth.mettaHead,HERawStackDepth.emptyHead] at inspected
  · rintro ⟨exceeds,rfl,rfl⟩
    exact .functionOverflow exceeds

#print axioms source_depth_of_sections
#print axioms installed_pending_depth
#print axioms authored_depth_is_installed_depth
#print axioms capture_operand_depth
#print axioms blocked_body_step_iff

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
