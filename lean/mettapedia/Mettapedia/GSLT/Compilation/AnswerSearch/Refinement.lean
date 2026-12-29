module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingAdequacy

/-!
# Replacement with variable stopping points

One implementation may deliver a group of results at once while
another permits observation after each offer. Their sets of reports
differ even if their meanings agree. A prefix can be supplied by a
longer run. A completed answer must be supplied exactly.

This relation allows an implementation to take a different number
of internal steps. It is preserved by every equation context,
including recursive clients that cut off a computation early.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v w z

variable {Q : Type u} {V : Type v} {W : Type w} {L : Type z}

namespace Report

def Below : Report V → Report V → Prop
  | .more xs, s => xs <+: s.visible
  | .done xs, s => s = .done xs

variable {r s : Report V}

theorem Below.refl (r : Report V) : Below r r := by
  cases r
  · exact List.prefix_rfl
  · rfl

theorem Below.prepend (h : Below r s) (xs : List V) :
    Below (r.prepend xs) (s.prepend xs) := by
  cases r with
  | more ys =>
    change xs ++ ys <+: (s.prepend xs).visible
    rw [prepend_visible,List.prefix_append_right_inj]
    exact h
  | done ys =>
    obtain rfl : s = .done ys := h
    rfl

theorem Below.first (h : Below r s) : Below (Search.first r) (Search.first s) := by
  cases r with
  | done xs =>
    obtain rfl : s = .done xs := h
    exact .refl _
  | more xs =>
    cases xs with
    | nil => exact List.nil_prefix
    | cons x xs =>
      cases s with
      | more ys | done ys =>
        cases ys with
        | nil => simp [Below,visible] at h
        | cons y ys =>
          obtain ⟨rfl,_⟩ := List.cons_prefix_cons.mp h
          rfl

end Report

namespace Search

/-- Each observation in the first search has at least as informative
an observation in the second. -/
def Refines (p q : Search V) : Prop := ∀ r, p r → ∃ s, q s ∧ r.Below s

theorem Refines.refl (p : Search V) : Refines p p :=
  fun _ h => ⟨_,h,.refl _⟩

theorem Refines.ends {p q : Search V} (h : Refines p q) {b} :
    ends p b → ends q b := by
  rintro ⟨xs,a,rfl⟩
  obtain ⟨s,g,e⟩ := h _ a
  obtain rfl : s = .done xs := e
  exact ⟨xs,g,rfl⟩

theorem Refines.done {p q : Search V} (h : Refines p q) {xs} :
    p (.done xs) → q (.done xs) := by
  intro a
  obtain ⟨s,b,e⟩ := h _ a
  obtain rfl : s = .done xs := e
  exact b

theorem Refines.start {p q : Search V} (h : Refines p q) : Refines (start p) (start q) := by
  rintro _ (rfl | a)
  · exact ⟨_,Or.inl rfl,.refl _⟩
  · obtain ⟨s,g,e⟩ := h _ a
    exact ⟨_,Or.inr g,e⟩

theorem append_report {p q : Search V} {xs : List V} {s : Report V}
    (l : p (.done xs)) (r : q s) : append p q (s.prepend xs) := by
  cases s
  · exact Or.inr ⟨_,_,l,r,rfl⟩
  · exact ⟨_,_,l,r,rfl⟩

theorem Refines.append {p p' q q' : Search V}
    (l : Refines p p') (r : Refines q q') (tail : ∃ t, q' t) :
    Refines (append p q) (append p' q') := by
  rintro (xs | xs)
  · rintro (h | ⟨ys,zs,h,g,rfl⟩)
    · obtain ⟨s,e,f⟩ := l _ h
      cases s with
      | more us => exact ⟨.more us,Or.inl e,f⟩
      | done us =>
        obtain ⟨t,a⟩ := tail
        refine ⟨_,append_report e a,?_⟩
        change xs <+: (t.prepend us).visible
        rw [Report.prepend_visible]
        exact List.prefix_append_of_prefix f
    · obtain ⟨t,a,b⟩ := r _ g
      exact ⟨_,append_report (l.done h) a,b.prepend ys⟩
  · rintro ⟨ys,zs,h,g,rfl⟩
    exact ⟨.done (ys ++ zs),⟨_,_,l.done h,r.done g,rfl⟩,.refl _⟩

theorem Refines.choice {p p' q q' : Search V} (o : Order) (l : Refines p p')
    (r : Refines q q') (left : ∃ t, p' t) (right : ∃ t, q' t) :
    Refines (choice o p q) (choice o p' q') := by
  rintro _ (h | ⟨e,h⟩)
  · obtain ⟨s,a,b⟩ := l.append r right _ h
    exact ⟨s,Or.inl a,b⟩
  · obtain ⟨s,a,b⟩ := r.append l left _ h
    exact ⟨s,Or.inr ⟨e,a⟩,b⟩

theorem Refines.once {p q : Search V} (h : Refines p q) : Refines (once p) (once q) := by
  rintro _ ⟨r,g,rfl⟩
  obtain ⟨s,k,e⟩ := h _ g
  exact ⟨_,⟨_,k,rfl⟩,e.first⟩

open Stream.Producer

theorem feed_nonempty {k : V → Search W} (stops : ∀ x, k x (.more [])) (r : Report V) :
    ∃ t, feed k r t := by
  cases r with
  | done xs | more xs =>
    cases xs with
    | nil => exact ⟨_,rfl⟩
    | cons v _ => exact ⟨.more [],Or.inl (stops v)⟩

theorem feed_refines {k k' : V → Search W} (each : ∀ x, Refines (k x) (k' x))
    (stops : ∀ x, k' x (.more [])) {r s : Report V} (h : r.Below s) :
    Refines (feed k r) (feed k' s) := by
  have add (x : V) {a b : Report V} (ih : Refines (feed k a) (feed k' b)) :
      Refines (feed k (push x a)) (feed k' (push x b)) := by
    rw [feed_push,feed_push]
    exact (each x).append ih (feed_nonempty stops b)
  cases r with
  | done xs =>
    obtain rfl : s = .done xs := h
    induction xs with
    | nil => exact .refl _
    | cons x xs ih => exact add x (a := .done xs) (b := .done xs) ih
  | more xs =>
    induction xs generalizing s with
    | nil =>
      intro t e
      obtain rfl : t = .more [] := e
      obtain ⟨_,start⟩ := feed_nonempty stops s
      exact ⟨_,start,List.nil_prefix⟩
    | cons x xs ih =>
      cases s with
      | done ys | more ys =>
        cases ys with
        | nil => simp [Report.Below,Report.visible] at h
        | cons y ys =>
          obtain ⟨rfl,le⟩ := List.cons_prefix_cons.mp h
          first
          | exact add x (a := .more xs) (b := .done ys) (ih le)
          | exact add x (a := .more xs) (b := .more ys) (ih le)

theorem Refines.bind {p p' : Search V} {k k' : V → Search W}
    (f : Refines p p') (each : ∀ x, Refines (k x) (k' x)) (stops : ∀ x, k' x (.more [])) :
    Refines (bind p k) (bind p' k') := by
  rintro r ⟨a,h,g⟩
  obtain ⟨s,hit,le⟩ := f _ h
  obtain ⟨t,tail,e⟩ := feed_refines each stops le _ g
  exact ⟨_,⟨_,hit,tail⟩,e⟩

theorem Refines.gather {p p' : Search V} {k k' : Multiset V → Search W}
    (f : Refines p p') (each : ∀ x, Refines (k x) (k' x)) (stops : ∀ x, k' x (.more [])) :
    Refines (gather p k) (gather p' k') := by
  rintro r (⟨xs,h,g⟩ | ⟨⟨xs,h⟩,rfl⟩)
  · obtain ⟨s,a,e⟩ := each _ _ g
    exact ⟨_,Or.inl ⟨_,f.done h,a⟩,e⟩
  · obtain ⟨s,a,_⟩ := f _ h
    cases s with
    | more => exact ⟨_,Or.inr ⟨⟨_,a⟩,rfl⟩,.refl _⟩
    | done => exact ⟨_,Or.inl ⟨_,a,stops _⟩,.refl _⟩

end Search

theorem Code.refines (o : Order) {ρ σ : Replies Q V}
    (le : ∀ q, Search.Refines (ρ q) (σ q)) (e : Code Q V) :
    Search.Refines (e.eval o ρ) (e.eval o σ) := by
  induction e with
  | empty | quote => exact .refl _
  | call q => exact (le q).start
  | superpose a b l r =>
    exact l.choice o r ⟨_,a.stoppable ..⟩ ⟨_,b.stoppable ..⟩
  | letE _ k prod each => exact prod.bind each fun x => (k x).stoppable ..
  | once _ prod => exact prod.once
  | collapse _ k prod each => exact prod.gather each fun b => (k b).stoppable ..

end Mettapedia.GSLT.Compilation.AnswerSearch
