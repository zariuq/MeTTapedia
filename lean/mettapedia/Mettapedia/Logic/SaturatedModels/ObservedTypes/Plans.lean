module

public import Mettapedia.Logic.SaturatedModels.ObservedTypes

/-! # Plans: schedules that ask before they act

The world of `observations/plans.metta`: `done`, `ask`, `act`, one thing after another, two
things side by side, and the eight laws that make these operations what their
names say. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.ObservedTypes

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Regular

namespace Plans

inductive Constant | done | ask | act
  deriving DecidableEq
inductive Operation | next | both
  deriving DecidableEq
inductive Test | consented | asks
  deriving DecidableEq

instance : Fintype Constant := ⟨{.done, .ask, .act}, fun c => by cases c <;> decide⟩
instance : Fintype Operation := ⟨{.next, .both}, fun f => by cases f <;> decide⟩

abbrev sig : LPSignature.{0, 0, 0, 0} where
  constants := Constant
  vars := Fin 3
  relationSymbols := Test
  relationArity := fun _ => 1
  functionSymbols := Operation
  functionArity := fun _ => 2

abbrev Plan := GroundTerm sig
def done : Plan := .const .done
def ask : Plan := .const .ask
def act : Plan := .const .act
def next (p q : Plan) : Plan := .app .next ![p, q]
def both (p q : Plan) : Plan := .app .both ![p, q]

def laws : List (Equation sig) :=
  let x : Term sig := .var 0
  let y : Term sig := .var 1
  let z : Term sig := .var 2
  let e : Term sig := .const .done
  let n (a b : Term sig) : Term sig := .app .next ![a, b]
  let b (a b : Term sig) : Term sig := .app .both ![a, b]
  [⟨n e x, x⟩, ⟨n x e, x⟩, ⟨n (n x y) z, n x (n y z)⟩,
   ⟨b e x, x⟩, ⟨b x e, x⟩, ⟨b x y, b y x⟩, ⟨b (b x y) z, b x (b y z)⟩,
   ⟨b x (b y z), b y (b x z)⟩]

/-- The laws as a set, and the model they present. -/
abbrev Laws : Set (Equation sig) := {e | e ∈ laws}
abbrev Model := TermModel Laws

/-- What `see` returns: (acts before it has asked, asks). -/
def see : DTA sig (Bool × Bool) where
  constState
    | .done => (false, false)
    | .ask => (false, true)
    | .act => (true, false)
  funState
    | .next, q => ((q 0).1 || ((q 1).1 && !(q 0).2), (q 0).2 || (q 1).2)
    | .both, q => ((q 0).1 || (q 1).1, (q 0).2 || (q 1).2)
  relState
    | .consented, q => !(q 0).1
    | .asks, q => (q 0).2

def Consented : Bool × Bool → Bool := fun q => !q.1
def Asks : Bool × Bool → Bool := fun q => q.2

/-- The types of this world respect the laws, at every assignment. -/
theorem see_lawful : Lawful see Laws := by
  have all : ∀ e ∈ laws, ∀ ρ : Fin 3 → Bool × Bool,
      see.evalTerm ρ e.left = see.evalTerm ρ e.right := by decide +kernel
  exact fun e he ρ _ => all e he ρ

/-! ### The model is infinite -/

/-- Count the acts: a table with infinitely many states. -/
def count : DTA sig ℕ where
  constState
    | .act => 1
    | _ => 0
  funState _ q := q 0 + q 1
  relState _ _ := false

theorem count_lawful : Lawful count Laws := by
  intro e he ρ _
  simp only [Laws, laws, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [DTA.evalTerm, count] <;> omega

/-- There are infinitely many different plans, also after identifying all the
plans that the laws make equal. -/
theorem model_infinite : Infinite Model := by
  refine Infinite.of_surjective (view count_lawful) fun n => ?_
  induction n with
  | zero => exact ⟨⟦done⟧, rfl⟩
  | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨t, rfl⟩ := Quotient.exists_rep x
      refine ⟨⟦both t act⟧, ?_⟩
      simp only [view_mk] at hx ⊢
      change count.evalGround t + 1 = n + 1
      rw [hx]

/-- The four-row table forgets: `ask` and `next ask ask` look the same and are
different plans. Looking the same never proves equality. -/
theorem same_look_different_plans :
    see.evalGround ask = see.evalGround (next ask ask) ∧
      (⟦ask⟧ : Model) ≠ ⟦next ask ask⟧ := by
  refine ⟨by decide, fun h => ?_⟩
  let asksCount : DTA sig ℕ := { count with
    constState := fun c => match c with | .ask => 1 | _ => 0 }
  have ok : Lawful asksCount Laws := by
    intro e he ρ _
    simp only [Laws, laws, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [DTA.evalTerm, asksCount, count] <;> omega
  have := congrArg (view ok) h
  simp [view_mk, ask, next, DTA.evalGround, asksCount, count] at this

/-! ### The programs -/

inductive Name | hurry | careful
  deriving DecidableEq

instance : Fintype Name := ⟨{.hurry, .careful}, fun p => by cases p <;> decide⟩

/-- `hurry` runs everything side by side. `careful` does so only when the
later step needs no earlier consent. -/
def programs : Programs sig (Bool × Bool) Name where
  const _ c := .const c
  func
    | .hurry, .next => .app .both ![.call .hurry 0, .call .hurry 1]
    | .hurry, .both => .app .both ![.call .hurry 0, .call .hurry 1]
    | .careful, .next => .test Consented 1
        (.app .both ![.call .careful 0, .call .careful 1])
        (.app .next ![.call .careful 0, .call .careful 1])
    | .careful, .both => .app .both ![.call .careful 0, .call .careful 1]

/-- The rows that the search returns for the pair table. -/
def rows : List Plan := [done, ask, act, next ask act, both act ask]

theorem rows_closed : Closed (programs.table see) rows := by
  refine ⟨by decide +kernel, fun f args mem => ?_⟩
  have all : ∀ f, ∀ a ∈ rows, ∀ b ∈ rows, ∃ r ∈ rows,
      (programs.table see).evalGround r = (programs.table see).funState f
        ![(programs.table see).evalGround a, (programs.table see).evalGround b] := by
    decide +kernel
  have two : (fun i => (programs.table see).evalGround (args i)) =
      ![(programs.table see).evalGround (args 0), (programs.table see).evalGround (args 1)] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [two]
  exact all f _ (mem 0) _ (mem 1)

/-- `careful` keeps every consented plan consented, for all plans. -/
theorem careful_typed :
    Typed see programs .careful {q | Consented q = true} {q | Consented q = true} :=
  (typedRows_iff rows_closed _ _ _).1 (by decide +kernel)

/-- `hurry` does not, and the exception is a plan. -/
theorem hurry_not_typed :
    see.evalGround (next ask act) ∈ {q | Consented q = true} ∧
      see.evalGround (programs.run see (next ask act) .hurry) ∉ {q | Consented q = true} := by
  constructor <;> decide +kernel

/-- Both programs give equal-looking results on equal plans. -/
theorem programs_lawful : Lawful (programs.table see) Laws := by
  intro e he ρ real
  have states : ∀ x, ρ x ∈ rows.map (programs.table see).evalGround := fun x => by
    simpa only [List.mem_map] using (rows_closed.reached_iff _).1 (real x)
  have all : ∀ e ∈ laws, ∀ a ∈ rows.map (programs.table see).evalGround,
      ∀ b ∈ rows.map (programs.table see).evalGround,
      ∀ c ∈ rows.map (programs.table see).evalGround,
      (programs.table see).evalTerm ![a, b, c] e.left =
        (programs.table see).evalTerm ![a, b, c] e.right := by decide +kernel
  have := all e he _ (states 0) _ (states 1) _ (states 2)
  rwa [show ![ρ 0, ρ 1, ρ 2] = ρ from by ext i <;> fin_cases i <;> rfl] at this

/-! ### What has to be remembered -/

/-- Three kinds of plan suffice for the question `Consented`. -/
def keep : Keep see (fun _ : Unit => {q | Consented q = true}) (Fin 3) where
  kind q := if q.1 then 2 else if q.2 then 1 else 0
  step f l r h := by
    have all : ∀ f (x y : Fin 2 → Bool × Bool),
        (∀ i, (if (x i).1 then 2 else if (x i).2 then 1 else 0 : Fin 3) =
          if (y i).1 then 2 else if (y i).2 then 1 else 0) →
        (if (see.funState f x).1 then 2 else if (see.funState f x).2 then 1 else 0 : Fin 3) =
          if (see.funState f y).1 then 2 else if (see.funState f y).2 then 1 else 0 := by
      decide +kernel
    exact all f _ _ h
  answers _ s t h := by
    have all : ∀ x y : Bool × Bool,
        (if x.1 then 2 else if x.2 then 1 else 0 : Fin 3) =
          (if y.1 then 2 else if y.2 then 1 else 0) →
        (Consented x = true ↔ Consented y = true) := by decide
    exact all _ _ h
  example_ := ![done, ask, act]
  exemplary t := by
    have all : ∀ q : Bool × Bool, ∀ k : Fin 3,
        k = (if q.1 then 2 else if q.2 then 1 else 0) →
        (if (see.evalGround ((![done, ask, act] : Fin 3 → Plan) k)).1 then 2
          else if (see.evalGround ((![done, ask, act] : Fin 3 → Plan) k)).2 then 1 else 0 : Fin 3)
          = k := by decide +kernel
    exact all _ _ rfl
  told j k ne := by
    -- `done` and `ask` differ in front of an act; `act` differs at once.
    refine ⟨if j = 2 ∨ k = 2 then .hole else .app .next ![done, act] 0 .hole, (), ?_⟩
    revert ne
    revert j k
    decide +kernel

/-- Two plans may be stored as the same kind exactly when no larger plan built
around them ever gets a different answer. -/
theorem kinds_exact (s t : Plan) :
    keep.kind (see.evalGround s) = keep.kind (see.evalGround t) ↔
      Alike (asked see fun _ : Unit => {q | Consented q = true}) s t :=
  keep.exact s t

/-- Every memory that can answer `Consented` inside all larger plans has at
least three values. -/
theorem three_kinds_needed {M : Type*} [Finite M]
    (m : Memory (asked see fun _ : Unit => {q | Consented q = true}) M) : 3 ≤ Nat.card M := by
  have used : ∀ j : Fin 3, ∃ t, keep.kind (see.evalGround t) = j := by
    intro j
    fin_cases j
    · exact ⟨done, by decide +kernel⟩
    · exact ⟨ask, by decide +kernel⟩
    · exact ⟨act, by decide +kernel⟩
  simpa using keep.least used m

/-! ### The observer means what it says -/

inductive Event | ask | act
  deriving DecidableEq

/-- All ways to interleave two sequences of events. -/
inductive Weave : List Event → List Event → List Event → Prop
  | nil : Weave [] [] []
  | left {a : Event} {l r w : List Event} : Weave l r w → Weave (a :: l) r (a :: w)
  | right {a : Event} {l r w : List Event} : Weave l r w → Weave l (a :: r) (a :: w)

/-- The orders in which the events of a plan can happen. -/
inductive Order : Plan → List Event → Prop
  | done : Order done []
  | ask : Order ask [.ask]
  | act : Order act [.act]
  | next {p q : Plan} {l r : List Event} : Order p l → Order q r → Order (next p q) (l ++ r)
  | both {p q : Plan} {l r w : List Event} :
      Order p l → Order q r → Weave l r w → Order (both p q) w

theorem Weave.append (l r : List Event) : Weave l r (l ++ r) := by
  induction l with
  | nil =>
      induction r with
      | nil => exact .nil
      | cons a r ih => exact .right ih
  | cons a l ih => exact .left ih

theorem Weave.symm {l r w : List Event} (h : Weave l r w) : Weave r l w := by
  induction h with
  | nil => exact .nil
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

theorem Weave.mem_iff {l r w : List Event} (h : Weave l r w) (e : Event) :
    e ∈ w ↔ e ∈ l ∨ e ∈ r := by
  induction h with
  | nil => simp
  | left _ ih => simp only [List.mem_cons, ih, or_assoc]
  | right _ ih => simp only [List.mem_cons, ih]; tauto

/-- An unasked act: with only these two events, the first event is an act. -/
def Unasked (w : List Event) : Prop := w.head? = some .act

theorem Weave.unasked {l r w : List Event} (h : Weave l r w) (u : Unasked w) :
    Unasked l ∨ Unasked r := by
  cases h with
  | nil => exact .inl u
  | left _ => exact .inl (by simpa [Unasked] using u)
  | right _ => exact .inr (by simpa [Unasked] using u)

theorem unasked_append {l r : List Event} :
    Unasked (l ++ r) ↔ Unasked l ∨ (.ask ∉ l ∧ Unasked r) := by
  cases l with
  | nil => simp [Unasked]
  | cons e l => cases e <;> simp [Unasked]

/-- Every plan is built by the five constructors. -/
theorem plan_cases {motive : Plan → Prop} (hd : motive done) (hk : motive ask)
    (ha : motive act) (hn : ∀ p q, motive p → motive q → motive (next p q))
    (hb : ∀ p q, motive p → motive q → motive (both p q)) (p : Plan) : motive p := by
  induction p with
  | const c => cases c <;> assumption
  | app f args ih =>
      have two : args = ![args 0, args 1] := by ext i; fin_cases i <;> rfl
      cases f
      · rw [two]; exact hn _ _ (ih 0) (ih 1)
      · rw [two]; exact hb _ _ (ih 0) (ih 1)

theorem order_done {w : List Event} (h : Order done w) : w = [] := by
  generalize e : done = p at h
  cases h <;> simp_all [done, ask, act, next, both]
theorem order_ask {w : List Event} (h : Order ask w) : w = [.ask] := by
  generalize e : ask = p at h
  cases h <;> simp_all [done, ask, act, next, both]
theorem order_act {w : List Event} (h : Order act w) : w = [.act] := by
  generalize e : act = p at h
  cases h <;> simp_all [done, ask, act, next, both]
theorem order_next {p q : Plan} {w : List Event} (h : Order (next p q) w) :
    ∃ l r, Order p l ∧ Order q r ∧ w = l ++ r := by
  generalize e : next p q = t at h
  cases h with
  | next hl hr =>
      simp only [next, GroundTerm.app.injEq, heq_eq_eq, true_and] at e
      have h0 := congrFun e 0
      have h1 := congrFun e 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      subst h0 h1
      exact ⟨_, _, hl, hr, rfl⟩
  | _ => simp [done, ask, act, next, both] at e
theorem order_both {p q : Plan} {w : List Event} (h : Order (both p q) w) :
    ∃ l r, Order p l ∧ Order q r ∧ Weave l r w := by
  generalize e : both p q = t at h
  cases h with
  | both hl hr weave =>
      simp only [both, GroundTerm.app.injEq, heq_eq_eq, true_and] at e
      have h0 := congrFun e 0
      have h1 := congrFun e 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      subst h0 h1
      exact ⟨_, _, hl, hr, weave⟩
  | _ => simp [done, ask, act, next, both] at e

theorem see_next (p q : Plan) : see.evalGround (next p q) =
    ((see.evalGround p).1 || ((see.evalGround q).1 && !(see.evalGround p).2),
      (see.evalGround p).2 || (see.evalGround q).2) := rfl
theorem see_both (p q : Plan) : see.evalGround (both p q) =
    ((see.evalGround p).1 || (see.evalGround q).1,
      (see.evalGround p).2 || (see.evalGround q).2) := rfl

/-- **The table tells the truth about runs.** `see` reports an unasked act
exactly when some order of the plan's events has one, and reports an ask
exactly when every order contains one. -/
theorem see_means (p : Plan) :
    (∃ w, Order p w) ∧
    ((see.evalGround p).1 = true ↔ ∃ w, Order p w ∧ Unasked w) ∧
    (∀ w, Order p w → (.ask ∈ w ↔ (see.evalGround p).2 = true)) := by
  refine plan_cases (motive := fun p => (∃ w, Order p w) ∧
    ((see.evalGround p).1 = true ↔ ∃ w, Order p w ∧ Unasked w) ∧
    (∀ w, Order p w → (.ask ∈ w ↔ (see.evalGround p).2 = true))) ?_ ?_ ?_ ?_ ?_ p
  · refine ⟨⟨_, .done⟩, ⟨fun h => absurd h (by decide +kernel), ?_⟩, ?_⟩
    · rintro ⟨w, hw, u⟩
      rw [order_done hw] at u
      cases u
    · intro w hw
      rw [order_done hw]
      decide +kernel
  · refine ⟨⟨_, .ask⟩, ⟨fun h => absurd h (by decide +kernel), ?_⟩, ?_⟩
    · rintro ⟨w, hw, u⟩
      rw [order_ask hw] at u
      cases u
    · intro w hw
      rw [order_ask hw]
      decide +kernel
  · refine ⟨⟨_, .act⟩, ⟨fun _ => ⟨_, .act, rfl⟩, fun _ => by decide +kernel⟩, ?_⟩
    intro w hw
    rw [order_act hw]
    decide +kernel
  · rintro p q ⟨⟨l, hl⟩, needP, asksP⟩ ⟨⟨r, hr⟩, needQ, asksQ⟩
    refine ⟨⟨_, .next hl hr⟩, ⟨fun h => ?_, ?_⟩, ?_⟩
    · rw [see_next] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with h | ⟨h, free⟩
      · obtain ⟨w, hw, u⟩ := needP.1 h
        exact ⟨_, .next hw hr, unasked_append.2 (.inl u)⟩
      · obtain ⟨w, hw, u⟩ := needQ.1 h
        refine ⟨_, .next hl hw, unasked_append.2 (.inr ⟨fun mem => ?_, u⟩)⟩
        simp [(asksP l hl).1 mem] at free
    · rintro ⟨w, hw, u⟩
      obtain ⟨l, r, hl, hr, rfl⟩ := order_next hw
      rw [see_next]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      rcases unasked_append.1 u with u | ⟨free, u⟩
      · exact .inl (needP.2 ⟨l, hl, u⟩)
      · refine .inr ⟨needQ.2 ⟨r, hr, u⟩, ?_⟩
        exact Bool.eq_false_iff.2 fun h => free ((asksP l hl).2 h)
    · intro w hw
      obtain ⟨l, r, hl, hr, rfl⟩ := order_next hw
      rw [see_next, List.mem_append, asksP l hl, asksQ r hr]
      simp
  · rintro p q ⟨⟨l, hl⟩, needP, asksP⟩ ⟨⟨r, hr⟩, needQ, asksQ⟩
    refine ⟨⟨_, .both hl hr (.append l r)⟩, ⟨fun h => ?_, ?_⟩, ?_⟩
    · rw [see_both] at h
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨w, hw, u⟩ := needP.1 h
        exact ⟨_, .both hw hr (.append w r), unasked_append.2 (.inl u)⟩
      · obtain ⟨w, hw, u⟩ := needQ.1 h
        exact ⟨_, .both hl hw (Weave.append w l).symm, unasked_append.2 (.inl u)⟩
    · rintro ⟨w, hw, u⟩
      obtain ⟨l, r, hl, hr, weave⟩ := order_both hw
      rw [see_both]
      simp only [Bool.or_eq_true]
      exact (weave.unasked u).imp (fun u => needP.2 ⟨l, hl, u⟩) fun u => needQ.2 ⟨r, hr, u⟩
    · intro w hw
      obtain ⟨l, r, hl, hr, weave⟩ := order_both hw
      rw [see_both, weave.mem_iff, asksP l hl, asksQ r hr]
      simp

/-- In plain words: a plan has type `Consented` exactly when no order of its
events starts acting before it has asked. -/
theorem consented_means (p : Plan) :
    Consented (see.evalGround p) = true ↔ ∀ w, Order p w → ¬ Unasked w := by
  have := (see_means p).2.1
  simp only [Consented, Bool.not_eq_true', ← Bool.not_eq_true, this]
  push Not
  rfl

/-- So `careful`, on every plan whatever its size, never introduces an unasked
act, and `hurry` does on `next ask act`. -/
theorem careful_never_unasked (p : Plan) (safe : ∀ w, Order p w → ¬ Unasked w) :
    ∀ w, Order (programs.run see p .careful) w → ¬ Unasked w :=
  (consented_means _).1 (careful_typed p ((consented_means p).2 safe))

#print axioms see_lawful
#print axioms model_infinite
#print axioms same_look_different_plans
#print axioms careful_typed
#print axioms hurry_not_typed
#print axioms programs_lawful
#print axioms three_kinds_needed
#print axioms careful_never_unasked

end Plans

end Mettapedia.Logic.SaturatedModels.ObservedTypes
