module

public import Mettapedia.Machines.OrderedProtocol
public import Mettapedia.Logic.ConstraintTypes.Execution

/-!
# Heterogeneous producers in the ordered protocol

Fixing a kernel's entry state exposes an ordered producer. Unlike a list
of already produced values, its retry receives the world reached by the
continuation that consumed the last value. A pure logical query can also
offer its already selected witnesses without undoing changes to the world.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.OrderedProtocol.Offers

open Mettapedia.Logic.ConstraintTypes (Trace)

variable {A B W F P R E : Type}

abbrev Producer (A W F P R : Type) :=
  Success A W R → Failure W R → Failure W R → (F → W → R) → (P → W → R) → W → R

def yieldOne (value : A) : Producer A W F P R := done value

def refuse : Producer A W F P R := fun _ pending _ _ _ world => pending world

def raise (reason : F) : Producer A W F P R := fun _ _ _ fault _ world => fault reason world

def readWorld (start : W → Producer A W F P R) : Producer A W F P R :=
  fun success pending saved fault pause world => start world success pending saved fault pause world

def bind (offers : Producer A W F P R) (next : A → Producer B W F P R) : Producer B W F P R :=
  fun success pending saved fault pause world =>
    offers (fun value retry reached => next value success retry saved fault pause reached) pending saved fault pause world

def alternative (first second : Producer A W F P R) : Producer A W F P R :=
  fun success pending saved fault pause world =>
    first success (second success pending saved fault pause) saved fault pause world

theorem kernel_sequence_is_bind (left right : Kernel A W F P R) (initial : A) :
    sequence left right initial = bind (left initial) right := rfl

theorem kernel_choice_is_alternative (left right : Kernel A W F P R) (initial : A) :
    choice left right initial = alternative (left initial) (right initial) := rfl

theorem bind_assoc {C : Type} (first : Producer A W F P R) (second : A → Producer B W F P R)
    (third : B → Producer C W F P R) : bind (bind first second) third = bind first (fun a => bind (second a) third) := rfl

/-- A read-only word fixes its logical witnesses. It does not fix the world
in which a later witness is delivered after the caller resumes search. -/
def pureTrace : Trace A F Empty → Producer A W F P R
  | .done => refuse
  | .fault reason => raise reason
  | .effect impossible _ => nomatch impossible
  | .answer value rest => fun success pending saved fault pause world =>
    success value (fun reached => pureTrace rest success pending saved fault pause reached) world

theorem pure_trace_append (first second : Trace A F Empty) :
    pureTrace (W := W) (P := P) (R := R) (first.append second) = alternative (pureTrace first) (pureTrace second) := by
  induction first with
  | done | fault _ => rfl
  | effect impossible _ => nomatch impossible
  | answer value _ ih =>
    simp only [Trace.append, pureTrace, ih, alternative]
    rfl

theorem pure_trace_bind (first : Trace A F Empty) (later : A → Trace B F Empty) :
    pureTrace (W := W) (P := P) (R := R) (first.bind later) = bind (pureTrace first) (fun a => pureTrace (later a)) := by
  induction first with
  | done | fault _ => rfl
  | effect impossible _ => nomatch impossible
  | answer value _ ih =>
    simp only [Trace.bind, pure_trace_append, pureTrace, ih]
    rfl

def observe (project : A → W → B) (stopped : P → W → F)
    (offers : Producer A W F P (Trace B F E)) (world : W) : Trace B F E :=
  offers (fun value pending reached => .answer (project value reached) (pending reached))
    (fun _ => .done) (fun _ => .done) (fun reason _ => .fault reason)
    (fun reason reached => .fault (stopped reason reached)) world

theorem pure_observation_keeps_the_witness_word (project : A → W → B) (stopped : P → W → F)
    (trace : Trace A F Empty) (world : W) :
    (observe (E := E) project stopped (pureTrace trace) world).answers = trace.answers.map (project · world) := by
  induction trace with
  | done | fault _ => rfl
  | effect impossible _ => nomatch impossible
  | answer value _ ih => exact congrArg (List.cons (project value world)) ih

theorem pure_observation_keeps_the_stop (project : A → W → B) (stopped : P → W → F)
    (trace : Trace A F Empty) (world : W) :
    (observe (E := E) project stopped (pureTrace trace) world).terminalFault = trace.terminalFault := by
  induction trace with
  | done | fault _ => rfl
  | effect impossible _ => nomatch impossible
  | answer _ _ ih => exact ih

end Mettapedia.Machines.OrderedProtocol.Offers
