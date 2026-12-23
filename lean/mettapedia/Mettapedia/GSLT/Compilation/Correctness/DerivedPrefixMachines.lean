module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixRows

/-!
# When an interpretation of histories can be run one firing at a time

A finite list of rows determines a partial controller. It consumes an
exact prefix of the list, retaining the validated receiving blocks.
Taking all such lists for a relation yields a presentation theorem
even when the relation has infinitely many alternatives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

local instance : DecidableEq Event := eventEq

def aligned {x y : State A} (r : Row f) (e : Firing A) (ends : Edge A x y e)
    (same : r.input.val = e.val) : Block B (f x) (f y) := by
  obtain ⟨l,d⟩ := Prod.mk.inj ends.down
  subst x y
  rw [← same]
  exact r.output

def consume {x y : State A} (rs : List (Row f)) (e : Firing A) (ends : Edge A x y e) :
    Option (List (Row f) × Block B (f x) (f y)) :=
  match rs with
  | [] => none
  | r :: more =>
    if h : r.input.val = e.val then some (more,aligned r e ends h) else none

def player (plan : List (Row f)) : Controller A B f where
  Memory := List (Row f)
  initial := plan
  read := consume

theorem consumes (s t : List (Row f)) (r : Row f) :
    consume s r.input ⟨rfl⟩ = some (t,r.output) ↔ s = r :: t := by
  cases s with
  | nil => simp [consume]
  | cons u us =>
    constructor
    · intro yes
      simp only [consume] at yes
      split at yes
      · rename_i h
        have eq := Subtype.ext h
        rcases r with ⟨a,b⟩
        rcases u with ⟨c,d⟩
        change c = a at eq
        subst c
        change some (us,d) = some (t,b) at yes
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj yes)
        rfl
      · contradiction
    · intro h
      cases h
      simp [consume]
      rfl

theorem follows_iff (plan s t rs : List (Row f)) :
    Follows (player plan) s rs t ↔ s = rs ++ t := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    change (∃ m, consume s r.input ⟨rfl⟩ = some (m,r.output) ∧ Follows (player plan) m rs t) ↔ _
    simp only [consumes,ih,List.cons_append]
    simp

theorem plays (plan : List (Row f)) (p : History A) (q : History B) :
    (player plan).image p = some q ↔ ∃ rs, rs <+: plan ∧ Segments p q rs := by
  rw [realizes]
  constructor
  · rintro ⟨rs,t,follow,ok⟩
    exact ⟨rs,⟨t,((follows_iff plan plan t rs).mp follow).symm⟩,ok⟩
  · rintro ⟨rs,⟨t,eq⟩,ok⟩
    exact ⟨rs,t,(follows_iff plan plan t rs).mpr eq.symm,ok⟩

variable (R : History A → History B → Prop)

/-- Test the relation at all nonempty prefixes, using the same cuts
between consecutive images as in the entire plan. -/
def Licensed (plan : List (Row f)) : Prop :=
  ∀ (rs : List (Row f)), rs <+: plan → ∀ p q, Segments p q rs → R p q

def Segmented (f : State A → State B) : Prop :=
  ∀ p q, R p q → ∃ plan : List (Row f), Licensed R plan ∧ Segments p q plan

def family (f : State A → State B) : Set (Controller A B f) :=
  player '' {r : List (Row f) | Licensed R r}

theorem certificate (h : Segmented R f) (p : History A) (q : History B) :
    R p q ↔ ∃ u ∈ family R f, u.image p = some q := by
  constructor
  · intro step
    obtain ⟨plan,ok,full⟩ := h p q step
    exact ⟨player plan,⟨plan,ok,rfl⟩,(plays ..).mpr ⟨plan,⟨[],List.append_nil _⟩,full⟩⟩
  · rintro ⟨_,⟨plan,ok,rfl⟩,hit⟩
    obtain ⟨rs,partialRun,eq⟩ := (plays ..).mp hit
    exact ok _ partialRun p q eq

theorem realizable_iff (f : State A → State B) :
    (∃ U : Set (Controller A B f), ∀ p q, R p q ↔ ∃ u ∈ U, u.image p = some q) ↔
      Segmented R f := by
  constructor
  · rintro ⟨U,exactly⟩ p q allowed
    obtain ⟨u,yes,eq⟩ := (exactly p q).mp allowed
    obtain ⟨rs,t,follow,terms⟩ := (realizes ..).mp eq
    refine ⟨rs,?_,terms⟩
    intro us shorter x y cuts
    obtain ⟨m,ran⟩ := truncate follow shorter
    exact (exactly x y).mpr ⟨u,yes,(realizes ..).mpr ⟨us,m,ran,cuts⟩⟩
  · intro good
    exact ⟨family R f,certificate R good⟩

def arrow (f : State A → State B) (ok : Segmented R f) : Arrow ⟨A⟩ ⟨B⟩ :=
  ⟨f,R,(realizable_iff R f).mpr ok⟩

theorem every {L M : Language} (g : Arrow L M) : Segmented g.carries g.term :=
  (realizable_iff ..).mp g.realized

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
