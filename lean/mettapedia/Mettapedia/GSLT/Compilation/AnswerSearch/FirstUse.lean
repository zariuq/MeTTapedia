module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Replacement
public import Mettapedia.GSLT.Compilation.AnswerSearch.Bags

/-!
# The information needed by a first-answer consumer

Two producers can agree on the first observation without agreeing
on any later answer. A first observation can be a winner or completed
failure. This relation suffices for both arms of a choice. In a bind,
however, the consumer can skip any number of leading producer values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Search

universe v
variable {V : Type v} {p q p' q' : Search V} {k k' : V → Search V}

def FirstUse (p q : Search V) : Prop :=
  ∀ xs, once p (.done xs) → once q (.done xs)

theorem FirstUse.refl (p : Search V) : FirstUse p p := fun _ h => h

theorem Refines.firstUse (h : Refines p q) : FirstUse p q := fun _ => h.once.done

theorem FirstUse.start (h : FirstUse p q) : FirstUse (start p) (start q) := by
  rintro xs ⟨r,rfl|found,eq⟩
  · cases eq
  · obtain ⟨a,yes,e⟩ := h xs ⟨r,found,eq⟩
    exact ⟨a,Or.inr yes,e⟩

theorem FirstUse.cut (h : FirstUse p q) (stop : q (.more [])) :
    Refines (once p) (once q) := by
  rintro (xs|xs)
  · rintro ⟨r,_,e⟩
    have eq : xs = [] := by
      cases r with
      | more vs =>
        cases vs <;> cases e
        rfl
      | done vs => cases vs <;> cases e
    subst xs
    exact ⟨_,⟨_,stop,rfl⟩,.refl _⟩
  · exact fun got => ⟨_,h xs got,.refl _⟩

/-- An answer from the first arm needs no observation of the second
arm beyond its ability to stop before producing an answer. -/
private theorem before_tail {x : V} (left : once p (.done [x])) (tail : ∃ t, q t) :
    once (append p q) (.done [x]) := by
  obtain ⟨s,a,b⟩ := (once_singleton p x).mp left
  apply (once_singleton ..).mpr
  cases s with
  | more xs => exact ⟨.more xs,Or.inl a,b⟩
  | done xs =>
    obtain ⟨u,yes⟩ := tail
    refine ⟨_,append_report a yes,?_⟩
    rw [Report.prepend_visible]
    cases xs with
    | nil => cases b
    | cons _ _ => exact b

private theorem after_end {xs : List V} (left : p (.done [])) (right : once q (.done xs)) :
    once (append p q) (.done xs) := by
  obtain ⟨u,found,eq⟩ := right
  exact ⟨u,by simpa using append_report left found,eq⟩

theorem FirstUse.append (a : FirstUse p p') (b : FirstUse q q') (tail : ∃ t, q' t) :
    FirstUse (append p q) (append p' q') := by
  have next {xs ys} {r : Report V} (l : p (.done ys)) (right : q r)
      (e : Report.done xs = first (r.prepend ys)) : once (Search.append p' q') (.done xs) := by
    cases ys with
    | nil =>
      rw [Report.prepend_nil] at e
      exact after_end ((once_empty p').mp (a [] ((once_empty p).mpr l))) (b xs ⟨r,right,e⟩)
    | cons y ys =>
      have same : xs = [y] := by cases r <;> exact Report.done.inj e
      subst xs
      exact before_tail (a _ ⟨_,l,rfl⟩) tail
  rintro xs ⟨r,h,e⟩
  cases r with
  | more vs =>
    rcases h with left | ⟨ys,zs,l,right,rfl⟩
    · cases vs with
      | nil => cases e
      | cons y ys =>
        obtain rfl : xs = [y] := Report.done.inj e
        exact before_tail (a _ ⟨_,left,rfl⟩) tail
    · exact next l right e
  | done vs =>
    obtain ⟨ys,zs,l,right,rfl⟩ := h
    exact next l right e

theorem FirstUse.choice (o : Order) (a : FirstUse p p') (b : FirstUse q q')
    (left : ∃ t, p' t) (right : ∃ t, q' t) : FirstUse (choice o p q) (choice o p' q') := by
  rintro xs ⟨r,lt|⟨sched,rt⟩,e⟩
  · obtain ⟨s,run,ok⟩ := a.append b right xs ⟨r,lt,e⟩
    exact ⟨s,Or.inl run,ok⟩
  · obtain ⟨s,run,ok⟩ := b.append a left xs ⟨r,rt,e⟩
    exact ⟨s,Or.inr ⟨sched,run⟩,ok⟩

open Stream.Producer

theorem first_feed (each : ∀ x, FirstUse (k x) (k' x)) (stops : ∀ x, k' x (.more []))
    (r : Report V) : FirstUse (feed k r) (feed k' r) := by
  have step (x : V) (u : Report V) (ih : FirstUse (feed k u) (feed k' u)) :
      FirstUse (feed k (push x u)) (feed k' (push x u)) := by
    rw [feed_push,feed_push]
    exact (each x).append ih (feed_nonempty stops u)
  cases r with
  | done xs =>
    induction xs with
    | nil => exact .refl _
    | cons x xs ih => exact step x (.done xs) ih
  | more xs =>
    induction xs with
    | nil => exact .refl _
    | cons x xs ih => exact step x (.more xs) ih

theorem first_bind (inputs : Refines p p') (each : ∀ x, FirstUse (k x) (k' x))
    (stops : ∀ x, k' x (.more [])) : FirstUse (bind p k) (bind p' k') := by
  rintro xs ⟨r,⟨a,found,run⟩,ok⟩
  obtain ⟨b,matchInput,le⟩ := inputs a found
  have tail := feed_refines (fun x => Refines.refl (k' x)) stops le
  have single := first_feed each stops a xs ⟨r,run,ok⟩
  obtain ⟨s,endsAt,e⟩ := tail.firstUse xs single
  exact ⟨s,⟨b,matchInput,endsAt⟩,e⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.Search
