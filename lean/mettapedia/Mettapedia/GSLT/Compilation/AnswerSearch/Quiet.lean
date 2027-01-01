module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealizationLaws
public import Mettapedia.Logic.ConstraintTypes.TraceAnswers
public import Mettapedia.Logic.ConstraintTypes.TraceProgress

/-!
# Error delimiters for ordered answer search

A finite trace can end, pause with more work, or raise. Only the pause
admits later extension. Answer and effect events before either stopping
point are retained in order. A handler can inspect a raise. Turning a
pause into failure would incorrectly justify negative premises.

Each trace denotes one finite search observation. Before dropping the
distinction between a pause and a raise, apply any relevant handler.
The projection commutes with concatenation, sequential binding, first
success, and completed bag collection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Quiet

open Mettapedia.Logic.ConstraintTypes (Trace)

variable {A B C F E : Type}

/-- Errors are final for this search. Only a suspended prefix can grow. -/
inductive Stop (F : Type) where
  | pending
  | raised (reason : F)
  deriving DecidableEq, Repr

abbrev Run (A F E : Type) := Trace A (Stop F) E

def yields (a : A) : Run A F E := .answer a .done

def respond (onRaise : F → Run A F E) : Stop F → Run A F E
  | .pending => .fault .pending
  | .raised e => onRaise e

/-- Only the terminal error is intercepted. In particular a returned
error-shaped value remains an ordinary answer. -/
def handle (onRaise : F → Run A F E) (t : Run A F E) : Run A F E :=
  Trace.continueFault (respond onRaise) t

def quiet (t : Run A F E) : Run A F E := handle (fun _ => .done) t

def catchWith (render : F → A) (t : Run A F E) : Run A F E :=
  handle (fun e => yields (render e)) t

def attempt (t : Run A F E) : Run (Except F A) F E :=
  handle (fun e => yields (.error e)) (t.map Except.ok)

def first : Run A F E → Run A F E
  | .done => .done
  | .fault f => .fault f
  | .effect e rest => .effect e (first rest)
  | .answer x _ => yields x

/-- Effects occur as the producer runs. The accumulated list is passed
to a continuation only on exhaustion. -/
def collectInto : Run A F E → (List A → Run B F E) → Run B F E
  | .done, k => k []
  | .fault f, _ => .fault f
  | .effect e rest, k => .effect e (collectInto rest k)
  | .answer a rest, k => collectInto rest (fun xs => k (a :: xs))

def collect (t : Run A F E) : Run (List A) F E := collectInto t yields

def raised? (t : Run A F E) : Option F :=
  match t.terminalFault with
  | some (.raised f) => some f
  | _ => none

def pending? (t : Run A F E) : Option (Stop F) :=
  t.terminalFault.filter (· matches .pending)

theorem handle_exact (t : Run A F E) (k l : F → Run A F E) :
    handle k t = handle l t ↔ ∀ f, t.terminalFault = some (.raised f) → k f = l f := by
  induction t with
  | done => simp [handle, Trace.continueFault, Trace.terminalFault]
  | fault f => cases f <;> simp [handle, Trace.continueFault, Trace.terminalFault, respond]
  | effect x rest ih =>
    change Trace.effect x (handle k rest) = Trace.effect x (handle l rest) ↔ _
    simpa [Trace.terminalFault] using ih
  | answer x rest ih =>
    change Trace.answer x (handle k rest) = Trace.answer x (handle l rest) ↔ _
    simpa [Trace.terminalFault] using ih

theorem quiet_answers (t : Run A F E) : (quiet t).answers = t.answers := by
  induction t with
  | fault f => cases f <;> rfl
  | done => rfl
  | effect _ _ ih => exact ih
  | answer x _ ih => exact congrArg (List.cons x) ih

theorem quiet_effects (t : Run A F E) : (quiet t).effects = t.effects := by
  induction t with
  | fault f => cases f <;> rfl
  | done => rfl
  | effect x _ ih => exact congrArg (List.cons x) ih
  | answer _ _ ih => exact ih

theorem quiet_terminal (t : Run A F E) : (quiet t).terminalFault = pending? t := by
  induction t with
  | done => rfl
  | fault f => cases f <;> rfl
  | answer _ _ ih | effect _ _ ih => exact ih

theorem quiet_iff (t : Run A F E) : quiet t = t ↔ raised? t = none := by
  induction t with
  | done => exact iff_of_true rfl rfl
  | fault f =>
    cases f <;> simp [quiet, handle, Trace.continueFault, respond, raised?, Trace.terminalFault]
  | effect x rest ih =>
    change Trace.effect x (quiet rest) = Trace.effect x rest ↔ raised? rest = none
    simp [ih]
  | answer x rest ih =>
    change Trace.answer x (quiet rest) = Trace.answer x rest ↔ raised? rest = none
    simp [ih]

theorem catch_answers (render : F → A) (t : Run A F E) :
    (catchWith render t).answers = t.answers ++ ((raised? t).map render).toList := by
  induction t with
  | fault f => cases f <;> rfl
  | done => rfl
  | effect _ _ ih => exact ih
  | answer x _ ih => exact congrArg (List.cons x) ih

theorem catch_effects (render : F → A) (t : Run A F E) :
    (catchWith render t).effects = t.effects := by
  induction t with
  | fault f => cases f <;> rfl
  | done => rfl
  | effect x _ ih => exact congrArg (List.cons x) ih
  | answer _ _ ih => exact ih

theorem catch_terminal (render : F → A) (t : Run A F E) :
    (catchWith render t).terminalFault = pending? t := by
  induction t with
  | done => rfl
  | fault f => cases f <;> rfl
  | answer _ _ ih | effect _ _ ih => exact ih

theorem quiet_catch (render : F → A) (t : Run A F E) :
    quiet (catchWith render t) = catchWith render t := by
  rw [quiet_iff, raised?, catch_terminal, pending?]
  cases t.terminalFault with
  | none => rfl
  | some f => cases f <;> rfl

theorem catch_quiet (render : F → A) (t : Run A F E) :
    catchWith render (quiet t) = quiet t := by
  induction t with
  | done => rfl
  | fault f => cases f <;> rfl
  | effect x _ ih => exact congrArg (Trace.effect x) ih
  | answer x _ ih => exact congrArg (Trace.answer x) ih

/-- Consuming tagged attempts with an ordinary continuation and a handler
is equivalent to catching the error as data first. Errors in the continuation
are outside this delimiter. -/
theorem attempt_bind (render : F → A) (t : Run A F E) (k : A → Run B F E) :
    (attempt t).bind (fun | .ok a => k a | .error e => k (render e)) =
      (catchWith render t).bind k := by
  induction t with
  | done => rfl
  | fault f => cases f <;> rfl
  | effect x _ ih => exact congrArg (Trace.effect x) ih
  | answer x _ ih => exact congrArg (Trace.append (k x)) ih

/-- The caller does not receive effects from the producer suffix after a
winning answer. -/
theorem first_ignores_suffix (t u : Run A F E) (hit : t.answers ≠ []) :
    first (t.append u) = first t := by
  induction t with
  | done | fault _ => exact (hit rfl).elim
  | answer => rfl
  | effect e _ ih => exact congrArg (Trace.effect e) (ih hit)

theorem first_answers (t : Run A F E) : (first t).answers = t.answers.head?.toList := by
  induction t with
  | done | answer | fault => rfl
  | effect _ _ ih => exact ih

theorem first_handled (t : Run A F E) (k : F → Run A F E) :
    first (handle k t) = handle (fun f => first (k f)) (first t) := by
  induction t with
  | done | answer => rfl
  | fault f => cases f <;> rfl
  | effect e _ ih => exact congrArg (Trace.effect e) ih

theorem first_catch (t : Run A F E) (render : F → A) :
    first (catchWith render t) = catchWith render (first t) :=
  first_handled t _

theorem first_quiet (t : Run A F E) : first (quiet t) = quiet (first t) :=
  first_handled t _

theorem collect_answers (t : Run A F E) (k : List A → Run B F E) :
    (collectInto t k).answers =
      match t.terminalFault with
      | none => (k t.answers).answers
      | some _ => [] := by
  induction t generalizing k with
  | done | fault => rfl
  | effect _ _ ih => exact ih _
  | answer a _ ih => exact ih (fun xs => k (a :: xs))

theorem collect_effects (t : Run A F E) (k : List A → Run B F E) :
    (collectInto t k).effects = t.effects ++
      match t.terminalFault with
      | none => (k t.answers).effects
      | some _ => [] := by
  induction t generalizing k with
  | done => rfl
  | fault f => rfl
  | effect e _ ih => exact congrArg (List.cons e) (ih k)
  | answer a _ ih => exact ih (fun xs => k (a :: xs))

theorem collect_terminal (t : Run A F E) (k : List A → Run B F E) :
    (collectInto t k).terminalFault = t.terminalFault.or (k t.answers).terminalFault := by
  induction t generalizing k with
  | done | fault => rfl
  | effect _ _ ih => exact ih _
  | answer a _ ih => exact ih (fun xs => k (a :: xs))

theorem collect_preserves_effects (t : Run A F E) : (collect t).effects = t.effects := by
  rw [collect, collect_effects]
  cases t.terminalFault <;> simp [yields, Trace.effects]

theorem collect_emits_iff (t : Run A F E) (xs : List A) :
    (collect t).answers = [xs] ↔ t.terminalFault = none ∧ t.answers = xs := by
  rw [collect, collect_answers]
  cases t.terminalFault <;> simp [yields, Trace.answers]


theorem collect_fault (t : Run A F E) : (collect t).terminalFault = t.terminalFault := by
  rw [collect, collect_terminal]
  cases t.terminalFault <;> rfl

/-- Suppressing a fault inside collection releases a bag. Suppressing
the same fault outside collection loses the tentative aggregate. -/
theorem collect_quiet_iff (t : Run A F E) :
    collect (quiet t) = quiet (collect t) ↔ raised? t = none := by
  constructor
  · intro order
    cases failed : t.terminalFault with
    | none => simp [raised?, failed]
    | some f =>
      cases f with
      | pending => simp [raised?, failed]
      | raised f =>
        have same := congrArg Trace.answers order
        rw [quiet_answers, collect, collect, collect_answers, collect_answers, quiet_terminal,
          pending?, failed] at same
        cases same
  · intro clean
    have clean' : raised? (collect t) = none := by rwa [raised?, collect_fault]
    rw [(quiet_iff _).mpr clean, (quiet_iff _).mpr clean']

private theorem quiet_prepend (t : Run A F E) {u v : Run A F E} (h : quiet u = quiet v) :
    quiet (t.append u) = quiet (t.append v) := by
  induction t with
  | done => exact h
  | fault => rfl
  | effect x _ ih => exact congrArg (Trace.effect x) ih
  | answer x _ ih => exact congrArg (Trace.answer x) ih

theorem quiet_bind (t : Run A F E) (k : A → Run B F E) :
    quiet (t.bind k) = quiet ((quiet t).bind k) := by
  induction t with
  | done => rfl
  | fault f => cases f <;> rfl
  | effect x _ ih => exact congrArg (Trace.effect x) ih
  | answer x _ ih => exact quiet_prepend (k x) ih

/-- Moving a delimiter across a caller is valid exactly when the caller
has no escaping raise on this execution. -/
theorem quiet_bind_iff (t : Run A F E) (k : A → Run B F E) :
    quiet (t.bind k) = (quiet t).bind k ↔ raised? ((quiet t).bind k) = none := by
  rw [quiet_bind, quiet_iff]

/-! ## Safe extension of a suspended prefix -/

abbrev Extends (before after : Run A F E) :=
  Trace.Progress (fun reason => reason = .pending) before after

variable {t u : Run A F E}

theorem extend_handle (h : Extends t u) (k : F → Run A F E) :
    Extends (handle k t) (handle k u) := by
  induction h with
  | done => exact .done
  | fault => exact .refl _
  | reopen permit _ =>
    cases permit
    exact Trace.Progress.reopen (retry := fun f : Stop F => f = .pending) rfl _
  | answer a _ ih => exact .answer a ih
  | effect e _ ih => exact .effect e ih

theorem extend_first (h : Extends t u) : Extends (first t) (first u) := by
  induction h with
  | done => exact .done
  | fault f => exact .fault f
  | reopen permit _ =>
    exact Trace.Progress.reopen (retry := fun f : Stop F => f = .pending) permit _
  | answer => exact .refl _
  | effect e _ ih => exact .effect e ih

theorem extend_collect (h : Extends t u) {k l : List A → Run B F E}
    (next : ∀ xs, Extends (k xs) (l xs)) :
    Extends (collectInto t k) (collectInto u l) := by
  induction h generalizing k l with
  | done => exact next _
  | fault f => exact .fault f
  | reopen permit _ =>
    exact Trace.Progress.reopen (retry := fun f : Stop F => f = .pending) permit _
  | answer a _ ih =>
    exact ih (k := fun xs => k (a :: xs)) (l := fun xs => l (a :: xs))
      (fun xs => next (a :: xs))
  | effect e _ ih => exact .effect e (ih next)

/-- Once an answer has been emitted, no extension can change the winning
packet or the prefix of effects incurred to get it. -/
theorem first_stable (h : Extends t u) (hit : t.answers ≠ []) : first t = first u := by
  induction h with
  | done | fault | reopen => exact (hit rfl).elim
  | answer => rfl
  | effect e _ ih => exact congrArg (Trace.effect e) (ih hit)

/-! ## Exact readback as AnswerSearch -/

def report (t : Run A F E) : Report A :=
  match t.terminalFault with
  | none => .done t.answers
  | some _ => .more t.answers

def view (t : Run A F E) : Search A := fun r => r = report t

theorem done_iff (t : Run A F E) (xs : List A) :
    view t (.done xs) ↔ t.terminalFault = none ∧ xs = t.answers := by
  cases h : t.terminalFault <;> simp [view, report, h]

theorem ends_iff (t : Run A F E) (xs : Multiset A) :
    Search.ends (view t) xs ↔ t.terminalFault = none ∧ (t.answers : Multiset A) = xs := by
  constructor
  · rintro ⟨ys, seen, rfl⟩
    obtain ⟨done,rfl⟩ := (done_iff ..).mp seen
    exact ⟨done,rfl⟩
  · rintro ⟨done,rfl⟩
    exact ⟨_, (done_iff ..).mpr ⟨done,rfl⟩, rfl⟩

theorem answer_report (x : A) (t : Run A F E) :
    report (.answer x t) = (report t).prepend [x] := by
  cases h : t.terminalFault <;> simp [report, Trace.terminalFault, Trace.answers, h, Report.prepend]

open StreamingRealization.Laws (join)

theorem report_append (t u : Run A F E) :
    report (t.append u) = join (report t) (report u) := by
  induction t with
  | done => exact (Report.prepend_nil _).symm
  | fault f => rfl
  | effect _ _ ih => exact ih
  | answer a rest ih =>
    rw [Trace.append, answer_report, ih, answer_report]
    cases report rest <;> cases report u <;> rfl

theorem view_append (t u : Run A F E) :
    view (t.append u) = Search.append (view t) (view u) := by
  funext r
  apply propext
  rw [StreamingRealization.Laws.append_iff (q := view u) ⟨_, rfl⟩]
  simp [view, report_append]

theorem view_feed (t : Run A F E) (k : A → Run B F E) :
    view (t.bind k) = Search.feed (fun x => view (k x)) (report t) := by
  induction t with
  | done | fault => rfl
  | effect _ _ ih => exact ih
  | answer a rest ih =>
    rw [Trace.bind, view_append, ih, answer_report]
    cases report rest <;> rfl

theorem view_bind (t : Run A F E) (k : A → Run B F E) :
    view (t.bind k) = Search.bind (view t) (fun x => view (k x)) := by
  rw [view_feed]
  funext r
  simp [Search.bind, view]

theorem report_first (t : Run A F E) :
    report (first t) = Search.first (report t) := by
  induction t with
  | done | fault => rfl
  | effect _ _ ih => exact ih
  | answer a rest _ =>
    rw [answer_report]
    cases report rest <;> rfl

theorem view_once (t : Run A F E) :
    view (first t) = Search.once (view t) := by
  funext r
  simp [view, Search.once, report_first]

theorem view_gather (t : Run A F E) (k : Multiset A → Run B F E) :
    view (collectInto t (fun xs => k xs)) = Search.gather (view t) (fun bag => view (k bag)) := by
  funext r
  cases h : t.terminalFault <;>
    simp [view, Search.gather, report, collect_answers, collect_terminal, h, Option.or]

end Mettapedia.GSLT.Compilation.AnswerSearch.Quiet
