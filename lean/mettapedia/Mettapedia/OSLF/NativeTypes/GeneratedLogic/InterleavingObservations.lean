module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.InterleavingCardinality
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedLaws

/-!
# Which observations can forget the schedule?

Elementary swaps move one independent event past another, retaining
both proof objects. They generate exactly the fibres of the two ordered
local histories. Thus a test factors through serial execution precisely
when each such swap leaves it unchanged, including under an arbitrary
prefix. We also characterize preservation of every set of answers and
the two extremal cardinalities of an observation within a fibre.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.RouteOrder

open Mettapedia.GSLT.Ultrainfinite
open Mettapedia.GSLT.Ultrainfinite.Interleaving

universe u v w z h

variable {X : Type u} {Y : Type v} {A : X → X → Type w} {B : Y → Y → Type z}
    {x x' : X} {y y' : Y} {a b : X × Y}

abbrev Run (A : X → X → Type w) (B : Y → Y → Type z) := Route (Step A B)

inductive Swap : {a b : X × Y} → Run A B a b → Run A B a b → Prop
  | tile {x x' y y' t} (e : A x x') (f : B y y') (r : Run A B (x',y') t) :
      Swap (.cons (.right x f) (.cons (.left e y') r))
        (.cons (.left e y) (.cons (.right x' f) r))
  | later {p q t} (e : Step A B p q) {r s : Run A B q t} :
      Swap r s → Swap (.cons e r) (.cons e s)

abbrev Connected (r s : Run A B a b) := Relation.EqvGen Swap r s

def serial (r : Run A B a b) : Run A B a b := leftThenRight (projectLeft r) (projectRight r)

theorem swap_projects {r s : Run A B a b} (swaps : Swap r s) :
    projectLeft r = projectLeft s ∧ projectRight r = projectRight s := by
  induction swaps with
  | tile => exact ⟨rfl,rfl⟩
  | later _ _ ih => simp only [projectLeft,projectRight,ih.1,ih.2,and_self]

theorem connected_projects {r s : Run A B a b} (linked : Connected r s) :
    projectLeft r = projectLeft s ∧ projectRight r = projectRight s := by
  induction linked with
  | rel _ _ step => exact swap_projects step
  | refl => exact ⟨rfl,rfl⟩
  | symm _ _ _ reversed => exact ⟨reversed.1.symm,reversed.2.symm⟩
  | trans _ _ _ _ _ h k => exact ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem prepend {p : X × Y} (e : Step A B p a) {r s : Run A B a b} (linked : Connected r s) :
    Connected (.cons e r) (.cons e s) := by
  induction linked with
  | rel _ _ step => exact .rel _ _ (.later e step)
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k

theorem postpone {t : Y} (p : Route A x x') (e : B y y') (q : Route B y' t) :
    Connected (.cons (.right x e) (leftThenRight p q)) (leftThenRight p (.cons e q)) := by
  induction p with
  | refl => exact .refl _
  | cons f _ ih => exact .trans _ _ _ (.rel _ _ (.tile f e _)) (prepend (.left f _) ih)

theorem normalize (r : Run A B a b) : Connected r (serial r) := by
  induction r with
  | refl => exact .refl _
  | cons e r ih =>
    cases e with
    | left f y => exact prepend (.left f y) ih
    | right x f =>
      exact .trans _ _ _ (prepend (.right x f) ih) (postpone (projectLeft r) f (projectRight r))

theorem connected_iff {r s : Run A B a b} :
    Connected r s ↔ projectLeft r = projectLeft s ∧ projectRight r = projectRight s := by
  refine ⟨connected_projects,?_⟩
  rintro ⟨left,right⟩
  have common : serial r = serial s := by rw [serial,serial,left,right]
  exact .trans _ _ _ (normalize r) (.symm _ _ (common.symm ▸ normalize s))

theorem serial_id (p : Route A x x') (q : Route B y y') :
    serial (leftThenRight p q) = leftThenRight p q := by
  rw [serial,(schedules_project p q).1,(schedules_project p q).2.1]

variable {O : Type h}

def Invariant (observe : Run A B a b → O) : Prop :=
  ∀ r s, Swap r s → observe r = observe s

theorem Invariant.coherent {observe : Run A B a b → O} (h : Invariant observe)
    {r s : Run A B a b} (linked : Connected r s) : observe r = observe s := by
  induction linked with
  | rel _ _ step => exact h _ _ step
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem invariant_iff (observe : Run A B a b → O) :
    Invariant observe ↔ ∀ r, observe r = observe (serial r) := by
  refine ⟨fun h r => h.coherent (normalize r),?_⟩
  intro h r s swap
  obtain ⟨left,right⟩ := swap_projects swap
  rw [h r,h s,serial,serial,left,right]

theorem factor_iff (observe : Run A B a b → O) :
    Invariant observe ↔
      ∃! factor : Route A a.1 b.1 → Route B a.2 b.2 → O,
        ∀ r, observe r = factor (projectLeft r) (projectRight r) := by
  constructor
  · intro h
    refine ⟨fun p q => observe (leftThenRight p q),(invariant_iff _).mp h,?_⟩
    intro f factors
    funext p q
    have same := factors (leftThenRight p q)
    rw [(schedules_project p q).1,(schedules_project p q).2.1] at same
    exact same.symm
  · rintro ⟨_,factors,_⟩ r s swap
    obtain ⟨left,right⟩ := swap_projects swap
    rw [factors r,factors s,left,right]

def answers (observe : Run A B a b → O) (eligible : Route A a.1 b.1 → Route B a.2 b.2 → Prop) (v : O) :=
  ∃ r, eligible (projectLeft r) (projectRight r) ∧ observe r = v

def serialAnswers (observe : Run A B a b → O) (eligible : Route A a.1 b.1 → Route B a.2 b.2 → Prop)
    (v : O) := ∃ p q, eligible p q ∧ observe (leftThenRight p q) = v

/-- Preservation for all filters on local histories detects exactly
when the observer is safe for the fixed order. -/
theorem answers_iff (observe : Run A B a b → O) :
    Invariant observe ↔ ∀ eligible, answers observe eligible = serialAnswers observe eligible := by
  rw [invariant_iff]
  constructor
  · intro normalized eligible
    funext v
    apply propext
    constructor
    · rintro ⟨r,accepted,rfl⟩
      exact ⟨_,_,accepted,(normalized r).symm⟩
    · rintro ⟨p,q,accepted,rfl⟩
      exact ⟨leftThenRight p q,by rwa [(schedules_project p q).1,(schedules_project p q).2.1],rfl⟩
  · intro exactAt r
    let choose := fun p q => p = projectLeft r ∧ q = projectRight r
    have seen : answers observe choose (observe r) := ⟨r,⟨rfl,rfl⟩,rfl⟩
    rw [exactAt] at seen
    obtain ⟨p,q,⟨rfl,rfl⟩,same⟩ := seen
    exact same.symm

theorem graded {observe : Run A B a b → O} (h : Invariant observe) (model : Quantified.Reading O)
    (eligible : Route A a.1 b.1 → Route B a.2 b.2 → Prop) (n : ℕ) :
    model.many n (answers observe eligible) ↔ model.many n (serialAnswers observe eligible) := by
  rw [(answers_iff _).mp h eligible]

variable (p : Route A x x') (q : Route B y y')
    (observe : Run A B (x,y) (x',y') → O)

abbrev Seen := Set.range (fun r : Fibre p q => observe r.val)

def read (r : Fibre p q) : Seen p q observe := ⟨observe r.val,r,rfl⟩

theorem read_onto : Function.Surjective (read p q observe) := by
  rintro ⟨_,r,rfl⟩
  exact ⟨r,rfl⟩

theorem fibre_finite : Finite (Fibre p q) := by
  let _ := Schedule.finite p.length q.length
  exact Finite.of_equiv _ (schedules p q)

theorem bound : Nat.card (Seen p q observe) ≤ (p.length + q.length).choose p.length := by
  let _ := fibre_finite p q
  exact (Nat.card_le_card_of_surjective _ (read_onto p q observe)).trans_eq (fibre_card p q)

/-- Reaching the combinatorial upper bound is equivalent to retaining
every scheduling distinction for this pair of proofs. -/
theorem maximal :
    Nat.card (Seen p q observe) = (p.length + q.length).choose p.length ↔
      Function.Injective (fun r : Fibre p q => observe r.val) := by
  let _ := fibre_finite p q
  rw [← fibre_card]
  constructor
  · intro eq r s same
    exact ((read_onto p q observe).bijective_of_nat_card_le eq.ge).1 (Subtype.ext same)
  · intro faithful
    exact (Nat.card_eq_of_bijective (read p q observe)
      ⟨fun _ _ same => faithful (congrArg Subtype.val same),read_onto p q observe⟩).symm

theorem minimal :
    Nat.card (Seen p q observe) = 1 ↔ ∀ r : Fibre p q, observe r.val = observe (leftThenRight p q) := by
  let origin : Fibre p q := ⟨leftThenRight p q,(schedules_project p q).1,(schedules_project p q).2.1⟩
  rw [Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨v,all⟩ r
    exact congrArg Subtype.val ((all (read p q observe r)).trans (all (read p q observe origin)).symm)
  · intro all
    refine ⟨read p q observe origin,?_⟩
    rintro ⟨_,r,rfl⟩
    exact Subtype.ext (all r)

theorem one_of_invariant (safe : Invariant observe) : Nat.card (Seen p q observe) = 1 := by
  apply (minimal p q observe).mpr
  intro r
  exact safe.coherent (connected_iff.mpr
    ⟨r.property.1.trans (schedules_project p q).1.symm,r.property.2.trans (schedules_project p q).2.1.symm⟩)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.RouteOrder
