module

public import Mettapedia.GSLT.Dynamics.AnswerEffect
public import Mathlib.Data.List.Perm.Basic

/-!
# Finite observations of a possibly unfinished search

An observation carries a list of occurrences and a separate end marker.
Only the list before an end marker is a bag of *all* answers. A first
answer can be observed before that marker. A stopped producer passes
its earlier replies to its consumer, then leaves the consumer stopped.
Every recursive call in an observation has a smaller justification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v w

inductive Report (V : Type v) where
  | more (xs : List V)
  | done (xs : List V)
  deriving Repr

abbrev Search (V : Type v) := Report V → Prop
abbrev Replies (Q : Type u) (V : Type v) := Q → Search V

variable {V : Type v} {W : Type w} {Q : Type u}

namespace Report

def visible : Report V → List V
  | more xs | done xs => xs

def prepend (xs : List V) : Report V → Report V
  | more ys => more (xs ++ ys)
  | done ys => done (xs ++ ys)

@[simp] theorem prepend_nil (r : Report V) : prepend [] r = r := by cases r <;> rfl

@[simp] theorem prepend_visible (xs : List V) (r : Report V) :
    (prepend xs r).visible = xs ++ r.visible := by cases r <;> rfl

@[simp] theorem prepend_prepend (xs ys : List V) (r : Report V) :
    prepend xs (prepend ys r) = prepend (xs ++ ys) r := by cases r <;> simp [prepend]

end Report

/-- Written order models one scheduler. In either order the two
occurrences are still distinct, even when their answers coincide. -/
inductive Order where
  | written
  | either
  deriving DecidableEq, Repr

namespace Search

/-- A producer can be observed before it starts. -/
def start (p : Search V) : Search V := fun r => r = .more [] ∨ p r

def exactList (xs : List V) : Search V := fun r => r = .done xs

/-- If the left branch has not ended, the right branch has not run. -/
def append (p q : Search V) : Search V
  | .more xs => p (.more xs) ∨ ∃ ys zs, p (.done ys) ∧ q (.more zs) ∧ xs = ys ++ zs
  | .done xs => ∃ ys zs, p (.done ys) ∧ q (.done zs) ∧ xs = ys ++ zs

def choice (o : Order) (p q : Search V) : Search V := fun r =>
  append p q r ∨ (o = .either ∧ append q p r)

/-- Each reply runs the continuation with its own local binding.
The last observation remembers whether the producer itself was finished. -/
def series (k : V → Search W) (tail : Search W) : List V → Search W
  | [] => tail
  | x :: xs => append (k x) (series k tail xs)

def feed (k : V → Search W) : Report V → Search W
  | .more xs => series k (fun r => r = .more []) xs
  | .done xs => series k (exactList []) xs

def bind (p : Search V) (k : V → Search W) : Search W :=
  fun result => ∃ r, p r ∧ feed k r result

def first : Report V → Report V
  | .done [] => .done []
  | .more [] => .more []
  | .done (x :: _) | .more (x :: _) => .done [x]

def once (p : Search V) : Search V :=
  fun r => ∃ s, p s ∧ r = first s

def gather (p : Search V) (k : Multiset V → Search W) : Search W :=
  fun r => (∃ xs, p (.done xs) ∧ k (xs : Multiset V) r) ∨
    ((∃ xs, p (.more xs)) ∧ r = .more [])

/-- Bag observation. An incomplete list, even a nonempty one, cannot witness it. -/
def ends (p : Search V) (bag : Multiset V) : Prop :=
  ∃ xs : List V, p (.done xs) ∧ (xs : Multiset V) = bag

theorem append_mono {p p' q q' : Search V} (hp : p ≤ p') (hq : q ≤ q') :
    append p q ≤ append p' q' := by
  rintro (xs | xs)
  · rintro (h | ⟨ys,zs,h,g,rfl⟩)
    · exact Or.inl (hp _ h)
    · exact Or.inr ⟨_,_,hp _ h,hq _ g,rfl⟩
  · rintro ⟨ys,zs,h,g,rfl⟩
    exact ⟨_,_,hp _ h,hq _ g,rfl⟩

theorem choice_mono {o : Order} {p p' q q' : Search V} (hp : p ≤ p') (hq : q ≤ q') :
    choice o p q ≤ choice o p' q' := by
  rintro r (h | ⟨e,h⟩)
  · exact Or.inl (append_mono hp hq _ h)
  · exact Or.inr ⟨e,append_mono hq hp _ h⟩

theorem series_mono {k k' : V → Search W} (hk : k ≤ k') (t : Search W) (xs : List V) :
    series k t xs ≤ series k' t xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact append_mono (hk x) ih

theorem bind_mono {p p' : Search V} {k k' : V → Search W} (hp : p ≤ p') (hk : k ≤ k') :
    bind p k ≤ bind p' k' := by
  rintro r ⟨s,h,g⟩
  refine ⟨s,hp _ h,?_⟩
  cases s <;> exact series_mono hk _ _ _ g

theorem once_mono {p p' : Search V} (h : p ≤ p') : once p ≤ once p' := by
  rintro r ⟨s,hp,eq⟩
  exact ⟨s,h _ hp,eq⟩

theorem gather_mono {p p' : Search V} {k k' : Multiset V → Search W}
    (hp : p ≤ p') (hk : k ≤ k') : gather p k ≤ gather p' k' := by
  rintro r (⟨xs,h,g⟩ | ⟨⟨xs,h⟩,rfl⟩)
  · exact Or.inl ⟨xs,hp _ h,hk _ _ g⟩
  · exact Or.inr ⟨⟨xs,hp _ h⟩,rfl⟩

theorem series_no_end (k : V → Search W) (xs : List V) (ys : List W) :
    ¬ series k (fun r => r = .more []) xs (.done ys) := by
  induction xs generalizing ys with
  | nil => simp [series]
  | cons _ _ ih =>
    rintro ⟨_,_,_,h,_⟩
    exact ih _ h

theorem bind_done {p : Search V} {k : V → Search W} {ys : List W} :
    bind p k (.done ys) ↔ ∃ xs, p (.done xs) ∧ series k (exactList []) xs (.done ys) := by
  constructor
  · rintro ⟨xs | xs,h,r⟩
    · exact (series_no_end k xs ys r).elim
    · exact ⟨xs,h,r⟩
  · rintro ⟨xs,h,r⟩
    exact ⟨_,h,r⟩

theorem first_ending (r : Report V) {ys : List V} (h : first r = .done ys) :
    ys = [] ∧ r = .done [] ∨ ∃ x, ys = [x] ∧ r.visible.head? = some x := by
  cases r with
  | more xs | done xs => cases xs <;> simp [first,Report.visible] at * <;> subst ys <;> simp

theorem once_singleton (p : Search V) (x : V) :
    once p (.done [x]) ↔ ∃ r, p r ∧ r.visible.head? = some x := by
  apply exists_congr
  intro r
  cases r with
  | more xs | done xs => cases xs <;> simp [first, Report.visible, eq_comm]

@[simp] theorem once_empty (p : Search V) : once p (.done []) ↔ p (.done []) := by
  constructor
  · rintro ⟨r,h,e⟩
    cases r with
    | more xs | done xs => cases xs <;> first | exact h | cases e
  · exact fun h => ⟨_,h,rfl⟩

theorem collect_done (p : Search V) (k : Multiset V → Search W) (ys : List W) :
    gather p k (.done ys) ↔ ∃ b, ends p b ∧ k b (.done ys) := by
  constructor
  · rintro (⟨xs,h,g⟩ | ⟨_,h⟩)
    · exact ⟨_,⟨xs,h,rfl⟩,g⟩
    · cases h
  · rintro ⟨_,⟨xs,h,rfl⟩,g⟩
    exact Or.inl ⟨_,h,g⟩

end Search

/-- Well-founded evidence for a finite observation, including the option
to stop at any call boundary. An oracle row used by a step must itself
have an earlier justification. No termination hypothesis is implicit. -/
inductive Reported (F : Replies Q V → Replies Q V) : Replies Q V where
  | stop (q) : Reported F q (.more [])
  | step {ρ : Replies Q V} {q r} (children : ∀ q r, ρ q r → Reported F q r)
      (body : F ρ q r) : Reported F q r

namespace Reported

variable {F G : Replies Q V → Replies Q V}

/-- Induction over the calls actually used, including recursive definitions. -/
theorem least {D : Replies Q V} (bottom : ∀ q, D q (.more []))
    (closed : ∀ ρ, ρ ≤ D → F ρ ≤ D) : Reported F ≤ D := by
  intro q r h
  induction h with
  | stop q => exact bottom q
  | step _ body ih => exact closed _ ih _ _ body

theorem open_iff (mono : Monotone F) (q : Q) (r : Report V) :
    Reported F q r ↔ Search.start (F (Reported F) q) r := by
  constructor
  · intro h
    cases h with
    | stop => exact Or.inl rfl
    | step children body => exact Or.inr (mono children _ _ body)
  · rintro (rfl | h)
    · exact .stop q
    · exact .step (fun _ _ h => h) h

theorem mono (step : ∀ ρ, F ρ ≤ G ρ) : Reported F ≤ Reported G :=
  least (fun q => .stop q) fun ρ h q r g => .step h (step ρ q r g)

end Reported

end Mettapedia.GSLT.Compilation.AnswerSearch
