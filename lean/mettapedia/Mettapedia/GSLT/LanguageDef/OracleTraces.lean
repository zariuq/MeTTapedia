module

public import Mettapedia.GSLT.LanguageDef.OracleRealization

/-! # State and ordered receipts for external calls

An admitted declaration identifies the operation. Its open semantics relates
a request, an answer and two environment states. Recording both ends of
each call makes a sequence replayable against a model of a native handler.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.OracleTraces

open Mettapedia.OSLF.MeTTaIL.Syntax OracleExtension OracleRealization

variable {language : LanguageDef.Source} {library : AdmittedLibrary language}

structure Receipt (library : AdmittedLibrary language) where
  declaration : Admitted library
  arguments : List Pattern
  result : Pattern

variable {W : Type*}

/-- A request relation may allow several possible replies. -/
abbrev Behavior (library : AdmittedLibrary language) (W : Type*) := W → Receipt library → W → Prop

def pureBehavior (meaning : Meaning library) : Behavior library Unit :=
  fun _ event _ => meaning.relates event.declaration event.arguments event.result

inductive Trace (allows : Behavior library W) : W → List (Receipt library) → W → Prop
  | nil (w) : Trace allows w [] w
  | cons {w u v event rest} : allows w event u → Trace allows u rest v →
      Trace allows w (event :: rest) v

/-- Store the latest receipt at the head of the audit log. -/
def system (allows : Behavior library W) : GSLT where
  Term := W × List (Receipt library)
  equations := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  rewrites x y := ∃ event, allows x.1 event y.1 ∧ y.2 = event :: x.2
  rewrites_resp_left := fun eq edge => eq ▸ ⟨_, edge, rfl⟩
  rewrites_resp_right := fun edge eq => eq ▸ edge

theorem trace_as_path {allows : Behavior library W} {w v} {events} (valid : Trace allows w events v)
    (log : List (Receipt library)) :
    (system allows).MultiStep (w,log) (v,events.reverse ++ log) := by
  induction valid generalizing log with
  | nil => exact .refl _
  | @cons w u v e rest edge _ ih =>
    refine @GSLT.MultiStep.step (system allows) (w,log) (u,e::log) _ ⟨e, edge, rfl⟩ ?_
    simpa [List.append_assoc] using ih (e::log)

theorem path_as_trace {allows : Behavior library W} {x y : (system allows).Term}
    (path : (system allows).MultiStep x y) :
    ∃ events, Trace allows x.1 events y.1 ∧ y.2 = events.reverse ++ x.2 := by
  induction path with
  | refl => exact ⟨[], .nil _, rfl⟩
  | step edge _ ih =>
    obtain ⟨e, allowed, head⟩ := edge
    obtain ⟨rest, valid, history⟩ := ih
    exact ⟨e :: rest, .cons allowed valid, by simp [history, head, List.append_assoc]⟩

abbrev Handler (library : AdmittedLibrary language) (W : Type*) :=
  Admitted library → List Pattern → W → Option (Pattern × W)

def replay (handle : Handler library W) : W → List (Receipt library) → Option W
  | w, [] => some w
  | w, e :: rest => do
    let (returned, next) ← handle e.declaration e.arguments w
    if returned = e.result then replay handle next rest else none

/-- A partial deterministic handler can implement a sound refinement of an
underspecified oracle. Exact replay additionally requires completeness. -/
theorem replay_sound {handle : Handler library W} {allows : Behavior library W}
    (sound : ∀ w e next, handle e.declaration e.arguments w = some (e.result, next) → allows w e next)
    {w v : W} {events : List (Receipt library)} (accepted : replay handle w events = some v) :
    Trace allows w events v := by
  induction events generalizing w with
  | nil => simp [replay] at accepted; subst v; exact .nil _
  | cons e rest ih =>
    cases result : handle e.declaration e.arguments w with
    | none => simp [replay, result] at accepted
    | some pair =>
      obtain ⟨returned, next⟩ := pair
      by_cases same : returned = e.result
      · subst returned
        exact .cons (sound w e next result) (ih (by simpa [replay, result] using accepted))
      · simp [replay, result, same] at accepted

theorem replay_complete {handle : Handler library W} {allows : Behavior library W}
    (complete : ∀ w e next, allows w e next → handle e.declaration e.arguments w = some (e.result, next))
    {w v : W} {events : List (Receipt library)} (valid : Trace allows w events v) :
    replay handle w events = some v := by
  induction valid with
  | nil => rfl
  | cons allowed _ ih => simp [replay, complete _ _ _ allowed, ih]

/-- Exactness of a handler on calls gives exactness of the executable
checker for entire GSLT paths with a specified ordered transcript. -/
theorem replay_iff_recorded_path {handle : Handler library W} {allows : Behavior library W}
    (meets : ∀ w e next, handle e.declaration e.arguments w = some (e.result, next) ↔ allows w e next)
    (w v : W) (events : List (Receipt library)) :
    replay handle w events = some v ↔
      (system allows).MultiStep (w,[]) (v,events.reverse) := by
  constructor
  · intro accepted
    simpa using trace_as_path (replay_sound (fun x e y => (meets x e y).mp) accepted) []
  · intro path
    obtain ⟨es, valid, recorded⟩ := path_as_trace path
    have same : events = es := by
      apply List.reverse_inj.mp
      simpa using recorded
    subst es
    exact replay_complete (fun x e y => (meets x e y).mpr) valid

/-- Adapt the existing stateless FFI model to a trace handler. A call keeps
its arguments and reply; there is no mutable environment. -/
def pureHandler {Backend : Type*} (realization : NativeRealization language library Backend)
    (model : BackendModel Backend) : Handler library Unit :=
  fun op args _ => (model.run (realization.implementation op) args).map (fun result => (result, ()))

theorem pure_replay_iff {Backend : Type*} {realization : NativeRealization language library Backend}
    {model : BackendModel Backend} {meaning : Meaning library} (meets : Meets realization model meaning)
    (events : List (Receipt library)) :
    replay (pureHandler realization model) () events = some () ↔
      (system (pureBehavior meaning)).MultiStep ((), []) ((), events.reverse) := by
  apply replay_iff_recorded_path
  intro _ e _
  change _ ↔ meaning.relates e.declaration e.arguments e.result
  rw [← meets e.declaration e.arguments e.result]
  cases h : model.run (realization.implementation e.declaration) e.arguments <;> simp [pureHandler, h]

/-- Read one message from a queue. The request has the same spelling on
both calls; the environment determines whether another reply is possible. -/
private def receive : Handler library (List Pattern) :=
  fun _ _ queue => match queue with | [] => none | x :: rest => some (x, rest)

example (e : Receipt library) : replay receive [e.result, e.result] [e,e] = some [] := by simp [replay, receive]
example (e : Receipt library) : replay receive [e.result] [e,e] = none := by simp [replay, receive]

end Mettapedia.GSLT.LanguageDef.OracleTraces
