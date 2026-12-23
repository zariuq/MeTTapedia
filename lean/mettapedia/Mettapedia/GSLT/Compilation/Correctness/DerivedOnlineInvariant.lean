module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixBoundary

/-!
# Choosing one translation before seeing the next firing

A family of plans can cover individual histories by anticipating the
entire word. An online translation must continue working whichever
legal continuation its caller submits. This file derives the resulting
invariant from a single controller.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

/-- A single translator must answer every source history in the domain.
It may choose between permitted answers, but it must choose each next
block from the input received so far. -/
structure Selects (R : History A → History B → Prop) (u : Controller A B f) : Prop where
  sound : ∀ p q, u.image p = some q → R p q
  covers : ∀ p q, R p q → ∃ r, u.image p = some r

variable (R : History A → History B → Prop)

def Demand (xs : List Event) : Prop :=
  ∃ p q, R p q ∧ xs <+: word p.block.val

def Permitted (rs : List (Row f)) : Prop :=
  ∀ p q, Segments p q rs → R p q

abbrev Output (f : State A → State B) (e : Firing A) :=
  Block B (f e.val.start) (f e.val.finish)

def extend (rs : List (Row f)) (e : Firing A) (b : Output f e) :=
  rs ++ [⟨e,b⟩]

/-- At every retained prefix, every possible next input must have a
reply from which the same guarantee continues to hold. -/
structure Invariant (S : List (Row f) → Prop) : Prop where
  safe : ∀ rs, S rs → Permitted R rs
  progress : ∀ rs, S rs → ∀ e : Firing A, Demand R (source rs ++ [e.val]) →
    ∃ b, S (extend rs e b)

variable {R} {u : Controller A B f} {s t m : u.Memory}
  {rs vs : List (Row f)} {e : Firing A}

theorem follows_append (first : Follows u s rs t) (last : Follows u t vs m) :
    Follows u s (rs ++ vs) m := by
  induction rs generalizing s with
  | nil => cases first; exact last
  | cons r rs ih =>
    obtain ⟨step,h,ok⟩ := first
    exact ⟨step,h,ih ok⟩

/-- Two runs of the same controller cannot silently revise the next
output by giving it a longer source word. -/
theorem next_unique (small : Follows u s rs t) (large : Follows u s vs m)
    (longer : source rs ++ [e.val] <+: source vs) :
    ∃ b : Output f e, ∃ t', u.read t e ⟨rfl⟩ = some (t',b) := by
  obtain ⟨tail,eq⟩ := longer
  induction rs generalizing s vs with
  | nil =>
    change s = t at small
    subst s
    cases vs with
    | nil => cases eq
    | cons h vs =>
      obtain ⟨m',first,_⟩ := large
      have same : e = h.input := Subtype.ext (List.cons.inj eq).1
      subst e
      exact ⟨h.output,m',first⟩
  | cons r rs ih =>
    cases vs with
    | nil => cases eq
    | cons h vs =>
      obtain ⟨x,left,started⟩ := small
      obtain ⟨y,right,other⟩ := large
      have same : r.input = h.input := Subtype.ext (List.cons.inj eq).1
      cases r with
      | mk a b =>
        cases h with
        | mk c d =>
          change a = c at same
          subst c
          obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (left.symm.trans right))
          exact ih started other (List.cons.inj eq).2

def reached (u : Controller A B f) (rs : List (Row f)) :=
  ∃ t, Follows u u.initial rs t

theorem reached_nil (u : Controller A B f) : reached u [] :=
  ⟨u.initial,rfl⟩

theorem Selects.invariant (h : Selects R u) : Invariant R (reached u) where
  safe _ run p q seg := by
    obtain ⟨t,steps⟩ := run
    exact h.sound p q ((realizes ..).mpr ⟨_,t,steps,seg⟩)
  progress rs run e d := by
    obtain ⟨t,small⟩ := run
    obtain ⟨p,q,hp,pre⟩ := d
    obtain ⟨q',mapped⟩ := h.covers p q hp
    obtain ⟨vs,m,large,seg⟩ := (realizes ..).mp mapped
    rw [← seg.2.2.1] at pre
    obtain ⟨b,t',out⟩ := next_unique (e := e) small large pre
    exact ⟨b,t',follows_append small (vs := [⟨e,b⟩]) ⟨t',out,rfl⟩⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
