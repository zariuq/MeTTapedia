module

public import Mettapedia.GSLT.LanguageDef.OracleTraces
public import Mettapedia.GSLT.Dynamics.ResumptionAlgebra

/-!
# Free programs over an admitted oracle interface

An operation supplies an admitted declaration and its actual argument list;
the reply drives the remaining computation. The program is the existing
polynomial W-tree. A recursive control machine instead supplies one
observable return/request layer on demand. Both use the same receipt check.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.OraclePrograms

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open OracleExtension OracleRealization OracleTraces

universe u v w
variable {L : LanguageDef.Source} {lib : AdmittedLibrary L}

structure Request (lib : AdmittedLibrary L) where
  op : Admitted lib
  args : List Pattern
  deriving DecidableEq

def Request.record (q : Request lib) (reply : Pattern) : Receipt lib := ⟨q.op,q.args,reply⟩
def requestOf (e : Receipt lib) : Request lib := ⟨e.declaration,e.arguments⟩

@[simp] theorem request_record (q : Request lib) (v : Pattern) : requestOf (q.record v) = q := rfl
@[simp] theorem record_result (e : Receipt lib) : (requestOf e).record e.result = e := rfl

abbrev Program (lib : AdmittedLibrary L) (A : Type u) := Computation (Request lib) (fun _ => Pattern) A
abbrev Observation (lib : AdmittedLibrary L) (A : Type u) (C : Type v) := View (Request lib) (fun _ => Pattern) A C

variable {A : Type u} {B : Type v} {W : Type w}

/-- The primitive operation, returning the actual reply to its caller. -/
def call (q : Request lib) : Program lib Pattern := perform q pure

/-- One layer of an inductive program. -/
def observe : Program lib A → Observation lib A (Program lib A)
  | WType.mk (.inl a) _ => .returned a
  | WType.mk (.inr q) k => .request q k

/-- The algebra for an operation threads both world and receipt log. -/
def invoke (h : Handler lib W) (q : Request lib)
    (k : Pattern → W × List (Receipt lib) → Option (A × (W × List (Receipt lib)))) :
    W × List (Receipt lib) → Option (A × (W × List (Receipt lib))) :=
  fun (w,log) => match h q.op q.args w with
    | none => none
    | some (actual,next) => k actual (next,q.record actual :: log)

def execute (h : Handler lib W) (p : Program lib A) :
    W × List (Receipt lib) → Option (A × (W × List (Receipt lib))) :=
  fold (fun a st => some (a,st)) (invoke h) p

@[simp] theorem execute_pure (h : Handler lib W) (a : A) (st : W × List (Receipt lib)) :
    execute h (pure a) st = some (a,st) := rfl

@[simp] theorem execute_perform (h : Handler lib W) (q : Request lib) (k : Pattern → Program lib A) :
    execute h (perform q k) = invoke h q (fun r => execute h (k r)) := rfl

/-- This handler is uniquely determined by its return and operation clauses. -/
theorem execute_unique (h : Handler lib W)
    (other : Program lib A → W × List (Receipt lib) → Option (A × (W × List (Receipt lib))))
    (returns : ∀ a, other (pure a) = fun st => some (a,st))
    (calls : ∀ q k, other (perform q k) = invoke h q (fun r => other (k r)))
    (p : Program lib A) : other p = execute h p :=
  fold_unique _ _ _ returns calls p

theorem execute_bind (h : Handler lib W) (p : Program lib A) (k : A → Program lib B) (st : W × List (Receipt lib)) :
    execute h (bind p k) st = (execute h p st).bind (fun (a,next) => execute h (k a) next) := by
  induction p generalizing st with
  | mk shape children ih =>
    cases shape with
    | inl a => rfl
    | inr q =>
      obtain ⟨w,log⟩ := st
      change invoke h q (fun reply => execute h (bind (children reply) k)) (w,log) =
        (invoke h q (fun reply => execute h (children reply)) (w,log)).bind (fun (a,next) => execute h (k a) next)
      cases answer : h q.op q.args w with
      | none => simp [invoke,answer]
      | some pair =>
        obtain ⟨r,u⟩ := pair
        exact (by simpa only [invoke, answer] using ih r (u,q.record r :: log))

variable {C : Type v}
variable (see : C → Observation lib A C)

/-- Consume a recorded return only at the request actually issued by this control. -/
def advance (c : C) (e : Receipt lib) : Option C :=
  match see c with
  | .returned _ => none
  | .request q k => if q = requestOf e then some (k e.result) else none

def drive : C → List (Receipt lib) → Option C
  | c, [] => some c
  | c, e::rest => (advance see c e).bind fun d => drive d rest

/-- The transcript must end exactly when the program returns. -/
def result (c : C) (es : List (Receipt lib)) : Option A :=
  match drive see c es with
  | none => none
  | some d => match see d with
    | .returned a => some a
    | .request _ _ => none

theorem drive_append (c : C) (first later : List (Receipt lib)) :
    drive see c (first ++ later) = (drive see c first).bind fun d => drive see d later := by
  induction first generalizing c with
  | nil => rfl
  | cons e es ih =>
    cases h : advance see c e <;> simp [drive,h,ih]

/-- The program and environment advance on the same request and answer. -/
def system (allows : Behavior lib W) : GSLT where
  Term := C × W × List (Receipt lib)
  equations := ⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩⟩
  rewrites x y := ∃ e, advance see x.1 e = some y.1 ∧ allows x.2.1 e y.2.1 ∧ y.2.2 = e :: x.2.2
  rewrites_resp_left := fun eq edge => eq ▸ ⟨_,edge,rfl⟩
  rewrites_resp_right := fun edge eq => eq ▸ edge

theorem path_of_trace {allows : Behavior lib W} {w v} {es : List (Receipt lib)}
    (legal : Trace allows w es v) {c d : C} (follows : drive see c es = some d)
    (log : List (Receipt lib)) :
    (system see allows).MultiStep (c,w,log) (d,v,es.reverse ++ log) := by
  induction legal generalizing c log with
  | nil => simp [drive] at follows; subst d; exact .refl _
  | @cons w u v e rest edge _ ih =>
    cases moved : advance see c e with
    | none => simp [drive,moved] at follows
    | some next =>
      refine @GSLT.MultiStep.step (system see allows) _ (next,u,e::log) _ ⟨e,moved,edge,rfl⟩ ?_
      simpa [List.append_assoc] using ih (c := next) (by simpa [drive,moved] using follows) (e::log)

theorem trace_of_path {allows : Behavior lib W} {x y : (system see allows).Term}
    (path : (system see allows).MultiStep x y) :
    ∃ es, drive see x.1 es = some y.1 ∧ Trace allows x.2.1 es y.2.1 ∧ y.2.2 = es.reverse ++ x.2.2 := by
  induction path with
  | refl => exact ⟨[],rfl,.nil _,rfl⟩
  | step edge _ ih =>
    obtain ⟨e,accepted,allowed,logEq⟩ := edge
    obtain ⟨rest,done,legal,recorded⟩ := ih
    exact ⟨e::rest,by simp [drive,accepted,done],.cons allowed legal,by simp [recorded,logEq,List.append_assoc]⟩

theorem path_iff {allows : Behavior lib W} (c d : C) (w v : W) (es log : List (Receipt lib)) :
    (system see allows).MultiStep (c,w,log) (d,v,es.reverse ++ log) ↔
      drive see c es = some d ∧ Trace allows w es v := by
  constructor
  · intro path
    obtain ⟨events,done,legal,recorded⟩ := trace_of_path see path
    have same : es = events := List.reverse_inj.mp (List.append_cancel_right recorded)
    exact same.symm ▸ ⟨done,legal⟩
  · rintro ⟨done,legal⟩; exact path_of_trace see legal done log

/-- Among all paths permitted by the original world-only oracle GSLT,
the ones this program completes are exactly its compatible transcripts. -/
theorem completed_iff {allows : Behavior lib W} (c : C) (a : A) (w v : W) (es : List (Receipt lib)) :
    (∃ d, see d = .returned a ∧ (system see allows).MultiStep (c,w,[]) (d,v,es.reverse)) ↔
      result see c es = some a ∧ (OracleTraces.system allows).MultiStep (w,[]) (v,es.reverse) := by
  constructor
  · rintro ⟨d,returned,path⟩
    have full := (path_iff see c d w v es []).mp (by simpa using path)
    exact ⟨by simp [result,full.1,returned],by simpa using OracleTraces.trace_as_path full.2 []⟩
  · rintro ⟨ends,path⟩
    obtain ⟨es',legal,logEq⟩ := OracleTraces.path_as_trace path
    have same : es = es' := List.reverse_inj.mp (by simpa using logEq)
    subst es'
    cases done : drive see c es with
    | none => simp [result,done] at ends
    | some d =>
      cases final : see d with
      | returned b =>
        have equal : b = a := Option.some.inj (by simpa [result,done,final] using ends)
        subst b; exact ⟨d,final,by simpa using path_of_trace see legal done []⟩
      | request => simp [result,done,final] at ends

/-- Native-call replay and program-trace checking can be combined without
repeating actual I/O. This theorem compares their mathematical models. -/
theorem completed_iff_replay {h : Handler lib W} {allows : Behavior lib W}
    (meets : ∀ w e next, h e.declaration e.arguments w = some (e.result,next) ↔ allows w e next)
    (c : C) (a : A) (w v : W) (es : List (Receipt lib)) :
    (∃ d, see d = .returned a ∧ (system see allows).MultiStep (c,w,[]) (d,v,es.reverse)) ↔
      result see c es = some a ∧ OracleTraces.replay h w es = some v :=
  (completed_iff see c a w v es).trans (and_congr_right fun _ =>
    (OracleTraces.replay_iff_recorded_path meets w v es).symm)

end Mettapedia.GSLT.LanguageDef.OraclePrograms
