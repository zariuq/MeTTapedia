module

public import Mettapedia.GSLT.Core.InevitableObservation

/-! # Transport of universal observation through finite execution segments

A segment either establishes success, exhibits an avoiding deadlock, or
exposes a frontier. The branch constructor accounts for every enabled
successor. A segment that keeps a source state fixed must decrease the
target's administrative rank whenever it continues.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.InevitableObservation
open Relation

universe u v
variable {X : Type u} {Y : Type v}

inductive Frontier (X : Type u) where
  | blocked
  | open_ (next : X → Prop)

def Frontier.Holds (step : X → X → Prop) (hit : X → Prop) : Frontier X → Prop
  | .blocked => False
  | .open_ next => ∀ x, next x → Inevitable step hit x

inductive Segment (step : X → X → Prop) (hit : X → Prop) : X → Bool → Frontier X → Prop
  | idle (x : X) : Segment step hit x false (.open_ (· = x))
  | success {x : X} (seen : hit x) : Segment step hit x true (.open_ (fun _ => False))
  | deadlock {x : X} (miss : ¬hit x) (stuck : ∀ y, ¬step x y) : Segment step hit x true .blocked
  | forced {x y : X} {paid : Bool} {result : Frontier X} (miss : ¬hit x)
      (exactly : ∀ z, step x z ↔ z = y) (rest : Segment step hit y paid result) :
      Segment step hit x true result
  | branch {x : X} {used : Bool} {ends : X → X → Prop} (miss : ¬hit x) (live : ∃ y, step x y)
      (rest : ∀ y, step x y → Segment step hit y used (.open_ (ends y))) :
      Segment step hit x true (.open_ (fun z => ∃ y, step x y ∧ ends y z))

def Frontier.contains (result : Frontier X) (x : X) : Prop :=
  match result with
  | .blocked => False
  | .open_ next => next x


namespace Segment
variable {a : X → X → Prop} {p : X → Prop} {s : X} {paid : Bool} {result : Frontier X}

theorem inevitable (plan : Segment a p s paid result) :
    Inevitable a p s ↔ result.Holds a p := by
  induction plan with
  | idle x => simp [Frontier.Holds]
  | success seen => simp only [Frontier.Holds,false_implies,implies_true,iff_true]; exact .hit seen
  | deadlock miss stuck =>
    change Inevitable a p _ ↔ False
    constructor
    · intro h
      cases h with
      | hit yes => exact miss yes
      | progress enabled _ => obtain ⟨y,e⟩ := enabled; exact stuck y e
    · exact False.elim
  | @forced x y paid result miss exact_ _ ih =>
    rw [← ih]
    constructor
    · intro h; exact next h ⟨miss,(exact_ y).mpr rfl⟩
    · intro h
      exact .progress ⟨y,(exact_ y).mpr rfl⟩ (fun z e => ((exact_ z).mp e).symm ▸ h)
  | @branch x used ends miss live _ ih =>
    change Inevitable a p x ↔ ∀ z, (∃ y, a x y ∧ ends y z) → Inevitable a p z
    constructor
    · rintro yes z ⟨y,edge,leaf⟩
      exact (ih y edge).mp (next yes ⟨miss,edge⟩) z leaf
    · intro all_
      refine .progress live fun y edge => ?_
      exact (ih y edge).mpr (fun z leaf => all_ z ⟨y,edge,leaf⟩)


theorem path (plan : Segment a p s paid result) {t : X} (leaf : result.contains t) :
    if paid then TransGen (before a p) s t else s = t := by
  induction plan with
  | idle => exact leaf.symm
  | success | deadlock => exact False.elim leaf
  | @forced x y used out miss exact_ _ ih =>
    have step : before a p x y := ⟨miss,(exact_ y).mpr rfl⟩
    have tail := ih leaf
    cases used with
    | false => obtain rfl : y = t := tail; exact .single step
    | true => exact tail.head step
  | @branch x used ends miss live _ ih =>
    obtain ⟨y,edge,inside⟩ := leaf
    have later := ih y edge inside
    cases used with
    | false => obtain rfl : y = t := later; exact .single ⟨miss,edge⟩
    | true => exact later.head ⟨miss,edge⟩

theorem menu (miss : ¬p s) {next : X → Prop} (live : ∃ y, next y) (exactly : ∀ y, a s y ↔ next y) :
    Segment a p s true (.open_ next) := by
  let ends := fun y z : X => z = y
  have b : Segment a p s true (.open_ (fun z => ∃ y, a s y ∧ ends y z)) :=
    .branch miss (live.imp fun y e => (exactly y).mpr e) (fun y _ => .idle y)
  have eq : (fun z => ∃ y, a s y ∧ ends y z) = next := by
    funext z; apply propext; simp [ends,exactly]
  exact eq ▸ b

end Segment

/-- Pair the exposed alternatives by the state correspondence. An idle
source slice must spend some of the administrative rank of the target. -/
inductive Matching (link : X → Y → Prop) (rank : Y → Nat) (y : Y) (paid : Bool) :
    Frontier X → Frontier Y → Prop where
  | blocked : Matching link rank y paid .blocked .blocked
  | open_ {xs : X → Prop} {ys : Y → Prop}
      (forth : ∀ x, xs x → ∃ z, ys z ∧ link x z)
      (back : ∀ z, ys z → ∃ x, xs x ∧ link x z)
      (decreases : paid = false → ∀ z, ys z → rank z < rank y) :
      Matching link rank y paid (.open_ xs) (.open_ ys)

variable {a : X → X → Prop} {b : Y → Y → Prop} {p : X → Prop} {q : Y → Prop}
variable {link : X → Y → Prop} {rank : Y → Nat}

def SegmentAgreement (a : X → X → Prop) (b : Y → Y → Prop) (p : X → Prop) (q : Y → Prop)
    (link : X → Y → Prop) (rank : Y → Nat) :=
  ∀ x y, link x y → ∃ paid xs ys, Segment a p x paid xs ∧ Segment b q y true ys ∧ Matching link rank y paid xs ys

private theorem realize (agreement : SegmentAgreement a b p q link rank) {x : X}
    (win : Inevitable a p x) : ∀ y, link x y → Inevitable b q y := by
  have available := ((characterization ..).mp win).1.transGen
  induction available with
  | intro s _ smaller =>
    intro y linked
    generalize size : rank y = n
    induction n using Nat.strongRecOn generalizing y with
    | ind n lower =>
      obtain ⟨paid,xs,ys,first,second,paired⟩ := agreement s y linked
      have source := first.inevitable.mp win
      apply second.inevitable.mpr
      cases paired with
      | blocked => exact source
      | @open_ xs ys _ back decreases =>
        intro z enabled
        obtain ⟨u,chosen,related⟩ := back z enabled
        have later := source u chosen
        have path := first.path (t := u) chosen
        cases paid with
        | false =>
          have same : s = u := path
          subst u
          exact lower (rank z) (size ▸ decreases rfl z enabled) z related rfl
        | true =>
          exact smaller u ((transGen_swap).mpr path) later z related

private theorem reflect (agreement : SegmentAgreement a b p q link rank) {y : Y}
    (win : Inevitable b q y) : ∀ x, link x y → Inevitable a p x := by
  have available := ((characterization ..).mp win).1.transGen
  induction available with
  | intro t _ smaller =>
    intro x linked
    obtain ⟨paid,xs,ys,first,second,paired⟩ := agreement x t linked
    have target := second.inevitable.mp win
    apply first.inevitable.mpr
    cases paired with
    | blocked => exact target
    | open_ forth _ _ =>
      intro u active
      obtain ⟨v,seen,related⟩ := forth u active
      have path := second.path (t := v) seen
      exact smaller v ((transGen_swap).mpr path) (target v seen) u related

theorem segmented_iff (agreement : SegmentAgreement a b p q link rank) {x : X} {y : Y} (linked : link x y) :
    Inevitable b q y ↔ Inevitable a p x :=
  ⟨fun win => reflect agreement win x linked,fun win => realize agreement win y linked⟩

end Mettapedia.GSLT.InevitableObservation
