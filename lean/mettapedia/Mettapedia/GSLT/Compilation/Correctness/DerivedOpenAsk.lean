module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedEntryFirings
public import Mettapedia.GSLT.Compilation.Correctness.SelectedRootImages
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedLibrary

/-!
# An open image of Ask, cut against Give

The single caller slot stands for the exact proof of Return(t) at the
chosen t. The rule that discharges Ask reads the two outputs in place.
It uses the caller proof once, between the request and its answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open EngineCoded.Schematic.Uniform.Conversion (Claim rules dataOf)
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
open AuthoredStages AuthoredStages.Derived
open ContextSubstitution (substitute)
open CertifiedStages (ModuleAt)

variable {k : CollType}

def requestPattern := Pattern.apply "Return" [.fvar "t"]
def output (k : CollType) := Pattern.collection k [.fvar "x",.fvar "y"] none
def condition (k : CollType) := Premise.congruence requestPattern (output k)

def askRule (k : CollType) : RewriteRule :=
  ⟨"Ask",[("x",.base "T"),("y",.base "T"),("t",.base "T")],[condition k],
    .apply "Call" [.fvar "t"],done,none⟩

theorem declared (k : CollType) : (language k).rewrites[4]? = some (askRule k) := by
  cases k <;> decide +kernel

abbrev frame (k : CollType) := Inputs.schematic.start (askRule k)
abbrev level (k : CollType) := Inputs.schematic.level (frame k) (condition k)

/-- All guards on the inference lines. These do not ask whether a
single step is possible from Return(t). -/
theorem placement (r : Row k) :
    r.input ∈ Inputs.schematic.matchLeft (askRule k) r.call ∧
    ruleReduct? (askRule k) r.final .schematic = some done ∧
    Inputs.schematic.request? (frame k) r.input (level k) requestPattern r.final =
      some r.request ∧
    r.bindings ∈ Inputs.schematic.outputs (frame k) (level k) (output k) r.subject
      (Inputs.schematic.enter? r.input requestPattern r.final) ∧
    Inputs.schematic.resolve? r.input requestPattern r.bindings r.final = some r.final := by
  obtain ⟨v,b,h⟩ := r
  cases k <;> cases b <;> cases v <;> decide +kernel +revert

def calls (k : CollType) : List (Row k → Claim) :=
  [fun r => .step r.request r.give r.subject]

/-- At the Give position a derivation is needed, even when the image
of the parent is the constant Done. -/
theorem openAsk (k : CollType) :
    Open .empty (language k) (calls k) (fun r => .step r.call r.ask done) := by
  refine Open.rule Row.call (fun _ => done) Row.ask Row.final
    (fun r => .premises (frame k) r.input [condition k] [r.premise] r.final) ?_ ?_
  · intro r
    obtain ⟨head,last,_⟩ := placement r
    simp only [rules,Conversion.stepRule,Row.ask,Conversion.witnessRule,dataOf,declared,
      Conversion.listed_iff.mpr head,last,decide_true,Bool.and_self,ite_true]
    rfl
  refine Open.cons (fun _ => frame k) Row.input Row.final Row.final
    (fun _ => condition k) (fun _ => []) Row.premise (fun _ => []) ?_
    (Open.nil (fun _ => Inputs.schematic.next (frame k)) Row.final)
  refine Open.premise _ Row.request Row.request Row.subject Row.subject Row.subject Row.give
    ?_ (Open.refl _) ?_ (Open.refl _) (Open.refl _)
  · intro r
    obtain ⟨_,_,sent,placed,merged⟩ := placement r
    have read : stepEndpoints (condition k) = some (requestPattern,output k) := rfl
    unfold level at sent placed
    simp only [rules,Conversion.premiseStepRule,Row.premise,Conversion.witnessStep,read,sent,
      Conversion.listed_iff.mpr placed,merged,decide_true,Bool.and_self,ite_true]
  · exact Open.caller (Γ := calls k) ⟨0,Nat.zero_lt_succ _⟩

theorem cutGive (r : Row k) :
    StepValid .empty (language k) r.call r.ask done
      (declaredBoundaryPolicy .empty (language k)) := by
  apply (openAsk k).holds r
  intro i
  match i with
  | ⟨0,_⟩ =>
    exact stepValid_equational_of_presentation _ _
      ((checkStep_eq_some_iff _ _ _).mp (accepted r).2.1)

/-- The selected module's actual equational program admits the cut.
The equality tests the whole language including rule bindings. -/
theorem emitted {text : ModuleGrammar.Files String} {q : CertifiedStages.Request}
    (a : ModuleAt text q) (order : Nat → Bool) (r : Row k)
    (selected : a.definition = language k) :
    ScopedContexts.fires .equational order (a.result .empty).program
      (r.image r.source.call) r.ask (r.image done) := by
  rw [a.firings,selected,(equivariant r).1,(equivariant r).2.1]
  exact cutGive r

/-- A partial proof action for the exact parent. A different proof
with the same final state fails this occurrence test. -/
def sendAsk (A B : Stage) (r : Row k) :
    Action A B r.image :=
  fun e h =>
    match issue B (r.image r.source.call) r.ask (r.image done) with
    | none => none
    | some p => Action.selected (A := A) (B := B) (x := r.source.call) (y := done)
        (f := r.image) r.source.ask p e h

theorem sendAsk_iff (A B : Stage) (r : Row k)
    (env : B.provider = .empty) (selected : B.definition = language k)
    {x y : State A} (e : Firing A) (h : Edge A x y e) :
    (sendAsk A B r e h).isSome ↔ e.val = root r.source.call r.source.ask done := by
  have good : (issue B (r.image r.source.call) r.ask (r.image done)).isSome := by
    rw [issue_iff,env,selected,(equivariant r).1,(equivariant r).2.1]
    exact (checkStep_eq_some_iff _ _ _).mp (accepted r).2.2
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp good
  unfold sendAsk
  rw [hp]
  exact Action.chosen (f := r.image) (x := r.source.call) (y := done) _ p e h

#print axioms openAsk
#print axioms cutGive
#print axioms emitted
#print axioms sendAsk_iff

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings
