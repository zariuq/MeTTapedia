module

public import Mettapedia.GSLT.Core.InterleavingRoute
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting proof-relevant interleavings exactly

At fixed endpoints a combined route is equivalent to its two local
routes and a schedule. The fibre over two given proofs has cardinal
`(m+n).choose m`. This remains true for repeated steps, equal payloads,
self-loops, nondeterministic components and infinite state spaces.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.RouteOrder

open Mettapedia.GSLT.Ultrainfinite
open Mettapedia.GSLT.Ultrainfinite.Interleaving

universe u v w z h

/-- The remaining numbers of firings are indices of the schedule. -/
inductive Schedule : ℕ → ℕ → Type
  | done : Schedule 0 0
  | left {m n} : Schedule m n → Schedule (m+1) n
  | right {m n} : Schedule m n → Schedule m (n+1)

namespace Schedule

def horizontal : (m : ℕ) → Schedule m 0
  | 0 => .done
  | m+1 => .left (horizontal m)

def vertical : (n : ℕ) → Schedule 0 n
  | 0 => .done
  | n+1 => .right (vertical n)

theorem no_right : ∀ {m} (s : Schedule m 0), s = horizontal m
  | _,.done => rfl
  | _,.left s => congrArg left (no_right s)

theorem no_left : ∀ {n} (s : Schedule 0 n), s = vertical n
  | _,.done => rfl
  | _,.right s => congrArg right (no_left s)

def first (m n : ℕ) : Schedule (m+1) (n+1) ≃ Schedule m (n+1) ⊕ Schedule (m+1) n where
  toFun
    | .left s => .inl s
    | .right s => .inr s
  invFun
    | .inl s => .left s
    | .inr s => .right s
  left_inv := by intro s; cases s <;> rfl
  right_inv := by intro s; cases s <;> rfl

theorem finite : ∀ m n, Finite (Schedule m n)
  | 0,n => Finite.of_injective (fun _ => ()) (fun x y _ => (no_left x).trans (no_left y).symm)
  | m+1,0 => Finite.of_injective (fun _ => ()) (fun x y _ => (no_right x).trans (no_right y).symm)
  | m+1,n+1 => by
    let _ := finite m (n+1)
    let _ := finite (m+1) n
    exact Finite.of_equiv _ (first m n).symm

theorem cardinal : ∀ m n, Nat.card (Schedule m n) = (m+n).choose m
  | 0,n => by
    rw [Nat.choose_zero_right,Nat.card_eq_one_iff_exists]
    exact ⟨vertical n,fun x => no_left x⟩
  | m+1,0 => by
    rw [Nat.add_zero,Nat.choose_self,Nat.card_eq_one_iff_exists]
    exact ⟨horizontal _,fun x => no_right x⟩
  | m+1,n+1 => by
    let _ := finite m (n+1)
    let _ := finite (m+1) n
    rw [Nat.card_congr (first m n),Nat.card_sum,cardinal m (n+1),cardinal (m+1) n,
      show m+1+n = m+(n+1) by omega,show m+1+(n+1) = m+(n+1)+1 by omega,Nat.choose_succ_succ']

end Schedule

variable {X : Type u} {Y : Type v} {A : X → X → Type w} {B : Y → Y → Type z}
    {x x' : X} {y y' : Y} {a b : X × Y}

structure Plan (A : X → X → Type w) (B : Y → Y → Type z) (a b : X × Y) where
  first : Route A a.1 b.1
  second : Route B a.2 b.2
  order : Schedule first.length second.length

def Plan.left (e : A x x') (p : Plan A B (x',y) b) : Plan A B (x,y) b :=
  ⟨.cons e p.first,p.second,.left p.order⟩

def Plan.right (e : B y y') (p : Plan A B (x,y') b) : Plan A B (x,y) b :=
  ⟨p.first,.cons e p.second,.right p.order⟩

def plan : {a b : X × Y} → Route (Step A B) a b → Plan A B a b
  | _,_,.refl a => ⟨.refl a.1,.refl a.2,.done⟩
  | _,_,.cons (.left e _) r => (plan r).left e
  | _,_,.cons (.right _ e) r => (plan r).right e

theorem plan_first (r : Route (Step A B) a b) : (plan r).first = projectLeft r := by
  induction r with
  | refl => rfl
  | cons e _ ih =>
    cases e <;> simp only [plan,Plan.left,Plan.right,projectLeft,stepLeft,Route.append,ih]

theorem plan_second (r : Route (Step A B) a b) : (plan r).second = projectRight r := by
  induction r with
  | refl => rfl
  | cons e _ ih =>
    cases e <;> simp only [plan,Plan.left,Plan.right,projectRight,stepRight,Route.append,ih]

def weave : {m n : ℕ} → Schedule m n → {x x' : X} → {y y' : Y} →
    (p : Route A x x') → (q : Route B y y') → p.length = m → q.length = n →
    Route (Step A B) (x,y) (x',y')
  | _,_,.done,_,_,_,_,p,q,hp,hq => by
    cases p with
    | cons => cases hp
    | refl => cases q with
      | cons => cases hq
      | refl => exact .refl _
  | _,_,.left tail,_,_,_,_,p,q,hp,hq => by
    cases p with
    | refl => cases hp
    | cons e r => exact .cons (.left e _) (weave tail r q (Nat.succ.inj hp) hq)
  | _,_,.right tail,_,_,_,_,p,q,hp,hq => by
    cases q with
    | refl => cases hq
    | cons e r => exact .cons (.right _ e) (weave tail p r hp (Nat.succ.inj hq))
termination_by structural _ _ order _ _ _ _ _ _ _ _ => order

def execute (p : Plan A B a b) : Route (Step A B) a b :=
  weave p.order p.first p.second rfl rfl

theorem execute_plan (r : Route (Step A B) a b) : execute (plan r) = r := by
  induction r with
  | refl => rfl
  | cons step tail ih =>
    cases step with
    | left e y => exact congrArg (Route.cons (Step.left e y)) ih
    | right x e => exact congrArg (Route.cons (Step.right x e)) ih

theorem plan_weave {m n : ℕ} (order : Schedule m n) (p : Route A x x') (q : Route B y y')
    (hp : p.length = m) (hq : q.length = n) :
    plan (weave order p q hp hq) =
      (⟨p,q,hp.symm ▸ hq.symm ▸ order⟩ : Plan A B (x,y) (x',y')) := by
  induction order generalizing x y with
  | done =>
    cases p with
    | cons => cases hp
    | refl => cases q with
      | cons => cases hq
      | refl => rfl
  | left tail ih =>
    cases p with
    | refl => cases hp
    | cons e r =>
      have eq := Nat.succ.inj hp
      cases hq
      cases eq
      exact congrArg (Plan.left e) (ih r q rfl rfl)
  | right tail ih =>
    cases q with
    | refl => cases hq
    | cons e r =>
      have eq := Nat.succ.inj hq
      cases hp
      cases eq
      exact congrArg (Plan.right e) (ih p r rfl rfl)

theorem plan_execute (p : Plan A B a b) : plan (execute p) = p := by
  cases a
  cases b
  cases p with
  | mk left right order => exact plan_weave order left right rfl rfl

def plans (A : X → X → Type w) (B : Y → Y → Type z) (a b : X × Y) :
    Route (Step A B) a b ≃ Plan A B a b where
  toFun := plan
  invFun := execute
  left_inv := execute_plan
  right_inv := plan_execute

abbrev Fibre (left : Route A x x') (right : Route B y y') :=
  {r : Route (Step A B) (x,y) (x',y') // projectLeft r = left ∧ projectRight r = right}

def weaveFibre (p : Route A x x') (q : Route B y y') (order : Schedule p.length q.length) :
    Fibre p q :=
  ⟨execute ⟨p,q,order⟩,by rw [← plan_first,← plan_second,plan_execute]; exact ⟨rfl,rfl⟩⟩

theorem recipes (p : Route A x x') (q : Route B y y') :
    Function.Bijective (weaveFibre p q) := by
  constructor
  · intro l r eq
    have same := congrArg (fun z : Fibre p q => plan z.val) eq
    simp only [weaveFibre,plan_execute,Plan.mk.injEq] at same
    exact eq_of_heq same.2.2
  · rintro ⟨r,left,right⟩
    rw [← plan_first] at left
    rw [← plan_second] at right
    have built := execute_plan r
    generalize plan r = d at left right built
    cases d with
    | mk l m word =>
      dsimp only at left right
      cases left
      cases right
      exact ⟨word,Subtype.ext built⟩

noncomputable def schedules (p : Route A x x') (q : Route B y y') :
    Schedule p.length q.length ≃ Fibre p q :=
  Equiv.ofBijective _ (recipes p q)

/-- Cardinality of a whole proof fibre, keeping every local occurrence. -/
theorem fibre_card (p : Route A x x') (q : Route B y y') :
    Nat.card (Fibre p q) = (p.length + q.length).choose p.length :=
  (Nat.card_congr (schedules p q).symm).trans (Schedule.cardinal _ _)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.RouteOrder
