module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawInvocationSyntax

/-!
# HE diagnostics at the minimal primitive boundary

These are the checks made when an already installed primitive receives its
atom. Wrapper installation, stack overflow, and a failed native invocation
are separate operations. A known non-space (or non-function) is rejected;
an opaque payload that has not been classified is not a refusal.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveFaults

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Spec.Eval.Entry (Value Status)
open HERawInvocationSyntax (MinimalEval TypedMetta LocalMinimal)

inductive Primitive where
  | eval | evalc | metta | consAtom | deconsAtom | contextSpace | callNative
  deriving DecidableEq

def Primitive.head : Primitive → String
  | .eval => "eval"
  | .evalc => "evalc"
  | .metta => "metta"
  | .consAtom => "cons-atom"
  | .deconsAtom => "decons-atom"
  | .contextSpace => "context-space"
  | .callNative => "call-native"

def Primitive.expected : Primitive → String
  | .eval => "(eval <atom>)"
  | .evalc => "(evalc <atom> <space>)"
  | .metta => "(metta atom type space)"
  | .consAtom => "(cons-atom <head> (: <tail> Expression))"
  | .deconsAtom => "(decons-atom (: <expr> Expression))"
  | .contextSpace => "(context-space)"
  | .callNative => "(call-native func args)"

def primitives : List Primitive := [.eval,.evalc,.metta,.consAtom,.deconsAtom,.contextSpace,.callNative]

def recognize (head : String) : Option Primitive := primitives.find? fun primitive => primitive.head == head

theorem recognize_exact (head : String) (primitive : Primitive) :
    recognize head = some primitive ↔ head = primitive.head := by
  constructor
  · intro read
    have named : primitive.head == head :=
      List.find?_some (p := fun candidate : Primitive => candidate.head == head) read
    exact (beq_iff_eq.mp named).symm
  · rintro rfl
    cases primitive <;> decide

inductive PayloadKind where
  | space | nativeFunction
  deriving DecidableEq

inductive Arguments where
  | ready
  | malformed
  | check (kind : PayloadKind) (payload : GroundedValue)

def arguments : Primitive → List Value → Arguments
  | .eval, [_] => .ready
  | .evalc, [_,.grounded payload] => .check .space payload
  | .metta, [_,_,.grounded payload] => .check .space payload
  | .consAtom, [_,.expression _ _] => .ready
  | .deconsAtom, [.expression _ (_ :: _)] => .ready
  | .contextSpace, [] => .ready
  | .callNative, [_,.grounded payload,_] => .check .nativeFunction payload
  | _, _ => .malformed

/-- Native kind evidence and diagnostic rendering are independent of the
binding frame. An attached space payload cannot be classified as non-space. -/
structure Access {Context : Type} (World : Type) (payload : Context → GroundedValue) where
  kind : World → PayloadKind → GroundedValue → Option Bool
  excludesSpace : ∀ world token, kind world .space token = some false → ∀ context, payload context ≠ token
  display : World → Value → Option String

def Access.structural {Context World : Type} (payload : Context → GroundedValue) : Access World payload where
  kind := fun _ _ _ => none
  excludesSpace := by intro _ _ impossible; cases impossible
  display := fun _ value => some value.erase.toString

variable {Context World : Type} {payload : Context → GroundedValue}

inductive Rejected (access : Access World payload) (world : World) : Arguments → Prop where
  | syntax : Rejected access world .malformed
  | kind {kind token} : access.kind world kind token = some false → Rejected access world (.check kind token)

def rejects (access : Access World payload) (world : World) : Arguments → Bool
  | .malformed => true
  | .ready => false
  | .check kind token => access.kind world kind token == some false

theorem rejects_exact (access : Access World payload) (world : World) (shape : Arguments) :
    rejects access world shape = true ↔ Rejected access world shape := by
  cases shape with
  | ready => constructor <;> intro impossible <;> cases impossible
  | malformed => exact ⟨fun _ => .syntax, fun _ => rfl⟩
  | check kind token =>
    exact ⟨fun rejected => .kind (beq_iff_eq.mp rejected), fun rejected => by
      cases rejected with | kind known => exact beq_iff_eq.mpr known⟩

def diagnostic (primitive : Primitive) (input : Value) (displayed : String) : Value :=
  .expression .active [.symbol "Error",input,.symbol ("expected: " ++ primitive.expected ++ ", found: " ++ displayed)]

def inspect (access : Access World payload) (world : World) (input : Value) : Option Value :=
  match input with
  | .expression _ (.symbol head :: args) =>
    match recognize head with
    | none => none
    | some primitive =>
      if rejects access world (arguments primitive args) then
        (access.display world input).map (diagnostic primitive input)
      else none
  | _ => none

inductive Reads (access : Access World payload) (world : World) : Value → Value → Prop where
  | received {status args displayed primitive} :
      Rejected access world (arguments primitive args) →
      access.display world (.expression status (.symbol primitive.head :: args)) = some displayed →
      Reads access world (.expression status (.symbol primitive.head :: args))
        (diagnostic primitive (.expression status (.symbol primitive.head :: args)) displayed)

theorem Reads.embedded {access : Access World payload} {world : World} {input result : Value}
    (read : Reads access world input result) : Spec.Eval.Minimal.embeddedInstruction input.erase = true := by
  cases read with
  | @received status args displayed primitive _ _ =>
    cases primitive <;> simp [Primitive.head, Value.erase, Spec.Eval.Minimal.embeddedInstruction]

theorem inspect_exact (access : Access World payload) (world : World) (input result : Value) :
    inspect access world input = some result ↔ Reads access world input result := by
  constructor
  · intro read
    cases input with
    | symbol _ | var _ | grounded _ => cases read
    | expression status values =>
      cases values with
      | nil => cases read
      | cons head args =>
        cases head with
        | var _ | grounded _ | expression _ _ => cases read
        | symbol name =>
          cases matched : recognize name with
          | none => simp [inspect, matched] at read
          | some primitive =>
            have spelling := (recognize_exact name primitive).mp matched
            subst name
            cases rejected : rejects access world (arguments primitive args) with
            | false => simp [inspect, matched, rejected] at read
            | true =>
              have shown : (access.display world (.expression status (.symbol primitive.head :: args))).map
                  (diagnostic primitive (.expression status (.symbol primitive.head :: args))) = some result := by
                simpa only [inspect, matched, rejected, ite_true] using read
              obtain ⟨displayed, rendered, rfl⟩ := Option.map_eq_some_iff.mp shown
              exact .received ((rejects_exact ..).mp rejected) rendered
  · intro read
    cases read with
    | @received status args displayed primitive rejected rendered =>
      simp only [inspect, (recognize_exact primitive.head primitive).mpr rfl,
        (rejects_exact ..).mpr rejected, ite_true, rendered, Option.map_some]

theorem Reads.unique {access : Access World payload} {world : World} {input first second : Value}
    (left : Reads access world input first) (right : Reads access world input second) : first = second :=
  Option.some.inj (((inspect_exact ..).mpr left).symm.trans ((inspect_exact ..).mpr right))

theorem no_diagnostic_for_unlisted_head (access : Access World payload) (world : World)
    (status : Status) (head : String) (args : List Value) (unlisted : recognize head = none) :
    inspect access world (.expression status (.symbol head :: args)) = none := by
  simp only [inspect, unlisted]

theorem unchanged_space_cannot_be_rejected (access : Access World payload) (world : World)
    {token : GroundedValue} {label : Context} (known : payload label = token) :
    rejects access world (.check .space token) = false := by
  apply Bool.eq_false_iff.mpr
  intro denied
  cases (rejects_exact ..).mp denied with
  | kind refusal => exact access.excludesSpace world token refusal label known

theorem valid_eval_has_no_diagnostic (access : Access World payload) (world : World)
    {input operand : Value} {target : HERawInvocationSyntax.Target Context}
    (valid : MinimalEval payload input operand target) : inspect access world input = none := by
  cases valid with
  | eval => rfl
  | evalc identified =>
    simp only [inspect, (recognize_exact "evalc" .evalc).mpr rfl, arguments,
      unchanged_space_cannot_be_rejected access world identified.names, Bool.false_eq_true, ite_false]

theorem valid_metta_has_no_diagnostic (access : Access World payload) (world : World)
    {input operand : Value} {expected : Atom} {label : Context}
    (valid : TypedMetta payload input operand expected label) : inspect access world input = none := by
  cases valid with
  | named identified =>
    simp only [inspect, (recognize_exact "metta" .metta).mpr rfl, arguments,
      unchanged_space_cannot_be_rejected access world identified.names, Bool.false_eq_true, ite_false]

theorem valid_local_has_no_diagnostic (access : Access World payload) (world : World)
    {current : GroundedValue} {input result : Value} (valid : LocalMinimal current input result) :
    inspect access world input = none := by
  cases valid <;> rfl

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveFaults
