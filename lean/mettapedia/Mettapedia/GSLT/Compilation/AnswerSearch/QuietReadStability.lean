module

public import Mettapedia.GSLT.Compilation.AnswerSearch.QuietMaterialization

/-!
# Deferring a fold that reads a live space

The generator has a given interaction trace. Its writes and callback
writes both update the view presented to subsequent callbacks. A callback
may read this view even when its own trace contains no writes.

The extra law for arbitrary input traces is local. One generator write
must leave the *chosen update* unchanged. The callback need not read
the same rows, nor produce the same intermediate answers. A single
later write witnesses the necessity of the law. This statement concerns
materialization of a fixed generator, with observable writes. It does
not commute a writer past another process that reads its effects.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Quiet.Fold

open Mettapedia.Logic.ConstraintTypes (Trace)

variable {A B F E S : Type}
variable (put : S → E → S) (step : S → A → B → Run B F E)

def afterWrites (s : S) (t : Run A F E) := t.effects.foldl put s

/-- A committed update, if any, occurs after its last visible write.
A continuation therefore sees exactly the writes of the committed trace. -/
def live (c : Choice) : Run A F E → S → B → Run B F E
  | .done, _, b => yields b
  | .fault f, _, _ => .fault f
  | .effect e gen, s, b => .effect e (live c gen (put s e) b)
  | .answer x gen, s, b =>
      let t := commit c b (step s x b)
      t.bind (live c gen (afterWrites put s t))

def materialized (order : List A → List A) (gen : Run A F E) (s : S) (b : B) :=
  collectInto gen fun xs =>
    live put step .first (Trace.ofAnswers (order xs)) (afterWrites put s gen) b

def CanDefer : Prop :=
  ∀ order : List A → List A, (∀ xs, (order xs).Perm xs) →
    ∀ gen s b, live put step .last gen s b = materialized put step order gen s b

def ReadStable : Prop :=
  ∀ s e x b, next (results (step s)) .last x b =
    next (results (step (put s e))) .last x b

theorem ReadStable.across (h : ReadStable put step) (gen : Run A F E) (s : S) (x : A) (b : B) :
    next (results (step s)) .last x b =
      next (results (step (afterWrites put s gen))) .last x b := by
  induction gen generalizing s with
  | done | fault => rfl
  | effect e _ ih => exact (h s e x b).trans (ih _)
  | answer _ _ ih => exact ih s

theorem CanDefer.silent (h : CanDefer put step) (w : F ⊕ E) (s : S) (x : A) (b : B) :
    Silent (step s x b) := by
  refine silent_before_failure w _ (fun xs => yields (xs.getLast?.getD b)) ?_ ?_
  · exact fun f => h id (fun _ => .refl _) (.answer x (.fault f)) s b
  · exact fun e => h id (fun _ => .refl _) (.answer x (.effect e (.fault .pending))) s b

theorem live_one (c : Choice) (s : S) (x : A) (b : B) :
    live put step c (yields x) s b = commit c b (step s x b) := by
  change (commit c b (step s x b)).bind (fun y => .answer y .done) = _
  exact Trace.bind_return _

theorem CanDefer.choice (h : CanDefer put step) (s : S) (x : A) (b : B) :
    Compatible (step s x b) := by
  have one := h id (fun _ => .refl _) (yields x) s b
  change live put step .last (yields x) s b = live put step .first (yields x) s b at one
  rw [live_one,live_one] at one
  exact (commit_iff b _).mp one.symm

private theorem quiet_update (silent : ∀ s x b, Silent (step s x b))
    (x : A) (gen : Run A F E) (s : S) (b : B) :
    live put step .last (.answer x gen) s b =
      live put step .last gen s (next (results (step s)) .last x b) := by
  rw [live,commit_silent _ (silent s x b),yields,Trace.bind_answer]
  rfl

theorem live_word (silent : ∀ s x b, Silent (step s x b))
    (choice : ∀ s x b, Compatible (step s x b))
    (c : Choice) (xs : List A) (s : S) (b : B) :
    live put step c (Trace.ofAnswers xs) s b =
      yields (iterate (results (step s)) .last xs b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    have same : commit c b (step s x b) = commit .last b (step s x b) := by
      cases c
      · exact (commit_iff ..).mpr (choice s x b)
      · rfl
    rw [Trace.ofAnswers,live,same,commit_silent _ (silent s x b),yields,Trace.bind_answer]
    exact ih _

theorem CanDefer.exchange (h : CanDefer put step) (w : F ⊕ E) (s : S) :
    Exchange (step s) := by
  intro x y b
  have swap := h List.reverse List.reverse_perm (Trace.ofAnswers [x,y]) s b
  change live put step .last (Trace.ofAnswers [x,y]) s b =
    live put step .first (Trace.ofAnswers [y,x]) s b at swap
  have words := live_word put step (CanDefer.silent put step h w) (CanDefer.choice put step h)
  rw [words,words] at swap
  exact (Trace.answer.inj swap).1

theorem CanDefer.stable (h : CanDefer put step) (w : F ⊕ E) : ReadStable put step := by
  intro s e x b
  have late := h id (fun _ => .refl _) (.answer x (.effect e .done)) s b
  have silent := CanDefer.silent put step h w
  rw [quiet_update put step silent] at late
  change Trace.effect e (yields _) =
    Trace.effect e (live put step .first (Trace.ofAnswers [x]) (put s e) b) at late
  rw [live_word put step silent (CanDefer.choice put step h)] at late
  exact (Trace.answer.inj (Trace.effect.inj late).2).1

theorem capture_at_end (silent : ∀ s x b, Silent (step s x b)) (stable : ReadStable put step)
    (gen : Run A F E) (s : S) (b : B) :
    live put step .last gen s b = drive .last (step (afterWrites put s gen)) gen b := by
  induction gen generalizing s b with
  | done | fault => rfl
  | effect e _ ih => exact congrArg (Trace.effect e) (ih _ _)
  | answer x gen ih =>
    rw [quiet_update put step silent, ReadStable.across put step stable gen, ih, drive,
      commit_silent _ (silent _ x b),yields,Trace.bind_answer]
    rfl

theorem defer_of_local (silent : ∀ s x b, Silent (step s x b))
    (choice : ∀ s x b, Compatible (step s x b))
    (exchange : ∀ s, Exchange (step s)) (stable : ReadStable put step) :
    CanDefer put step := by
  intro order perm gen s b
  let final := afterWrites put s gen
  have frozen := mayCollect_of_local (step final) (silent final) (choice final) (exchange final)
  rw [capture_at_end put step silent stable,frozen order perm,delayed,materialized]
  apply congrArg (collectInto gen)
  funext xs
  rw [live_word put step silent choice,iterate_delayed (step final) (silent final) (choice final)]

theorem canDefer_iff (w : F ⊕ E) :
    CanDefer put step ↔ (∀ s x b, Silent (step s x b)) ∧
      (∀ s x b, Compatible (step s x b)) ∧ (∀ s, Exchange (step s)) ∧ ReadStable put step := by
  constructor
  · intro h
    exact ⟨CanDefer.silent put step h w, CanDefer.choice put step h,
      CanDefer.exchange put step h w, CanDefer.stable put step h w⟩
  · exact fun ⟨a,b,c,d⟩ => defer_of_local put step a b c d

end Mettapedia.GSLT.Compilation.AnswerSearch.Quiet.Fold
