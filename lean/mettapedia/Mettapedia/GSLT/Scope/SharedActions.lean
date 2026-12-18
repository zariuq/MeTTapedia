module

public import Mettapedia.GSLT.Scope.RouteDescent
public import Mettapedia.GSLT.Scope.UpdateSquares

/-!
# When do translated reports support a common program?

Local states carry their actual evidence. Correspondences are specified
on witnesses. The common view must preserve every witness at each one
site, answer the chosen questions, and support the selected partial
actions with their availability visible. Acting on a witness can change
both its site and its value.

The local tests are necessary even if one asks only for *some* faithful
common implementation. The canonical one is the quotient by transport:
it imposes no extra identifications. It needs no connectedness assumption.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.SharedActions

universe u v w

variable {I : Type u} (S : ViewSystem.{u,v,w} I)

abbrev Point := Sigma S.View

def Related (x y : Point S) :=
  ∃ path : S.Walk x.1 y.1, S.transport path x.2 = y.2

def connection : Setoid (Point S) where
  r := Related S
  iseqv := by
    refine ⟨fun _ => ⟨.nil _,rfl⟩, ?_, ?_⟩
    · rintro x y ⟨p,h⟩
      exact ⟨p.reverse, by rw [← h, ViewSystem.transport_reverse]⟩
    · rintro x y z ⟨p,e⟩ ⟨q,f⟩
      exact ⟨p.append q, by rw [ViewSystem.transport_append, e, f]⟩

variable {Q A Y : Type*}
  (ask : Q → Point S → Y) (step : A → Point S → Option (Point S))

/-- The least relation forced by the links and enabled continuations.
If we were to stop at the links, the successor might reveal the source. -/
inductive Forced : Point S → Point S → Prop
  | travel {x y : Point S} (p : Related S x y) : Forced x y
  | symm {x y : Point S} : Forced x y → Forced y x
  | trans {x y z : Point S} : Forced x y → Forced y z → Forced x z
  | move {x y l r : Point S} (a : A) :
      Forced x y → step a x = some l → step a y = some r → Forced l r

def congruence : Setoid (Point S) where
  r := Forced S step
  iseqv := ⟨fun x => .travel ((connection S).refl x), .symm, .trans⟩

abbrev Shared := Quotient (congruence S step)

def merge : Point S → Shared S step := Quotient.mk _

theorem merge_eq {x y : Point S} :
    merge S step x = merge S step y ↔ Forced S step x y :=
  ⟨Quotient.exact, fun e => Quotient.sound (s := congruence S step) e⟩

/-- Conditions solely on the sources, before constructing a host. -/
structure Consistent : Prop where
  answers : ∀ {x y}, Forced S step x y → ∀ q, ask q x = ask q y
  enabled : ∀ {x y}, Forced S step x y → ∀ a, (step a x).isSome = (step a y).isSome
  localExact : ∀ i (x y : S.View i), Forced S step ⟨i,x⟩ ⟨i,y⟩ → x = y

/-- A common realization in an independently supplied carrier. -/
structure Realization (T : Type*) where
  encode : Point S → T
  query : Q → T → Y
  act : A → T → Option T
  respects : ∀ {x y}, Related S x y → encode x = encode y
  faithful : ∀ i (x y : S.View i), encode ⟨i,x⟩ = encode ⟨i,y⟩ → x = y
  observes : ∀ q x, query q (encode x) = ask q x
  acts : ∀ a x, act a (encode x) = (step a x).map encode

variable {S ask step} {T : Type*}

theorem Realization.identifies (M : Realization S ask step T) {x y : Point S}
    (h : Forced S step x y) : M.encode x = M.encode y := by
  induction h with
  | travel p => exact M.respects p
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | @move x y l r a _ hl hr ih =>
    have e := congrArg (M.act a) ih
    rw [M.acts, M.acts, hl, hr] at e
    exact Option.some.inj e

theorem Realization.necessary (M : Realization S ask step T) : Consistent S ask step where
  answers h q := by rw [← M.observes, ← M.observes q _, M.identifies h]
  enabled h a := by
    have e := congrArg (M.act a) (M.identifies h)
    rw [M.acts, M.acts] at e
    simpa using congrArg Option.isSome e
  localExact i x y h := M.faithful i x y (M.identifies h)

theorem Consistent.moves (ok : Consistent S ask step) {x y : Point S}
    (h : Forced S step x y) (a : A) :
    (step a x).map (merge S step) = (step a y).map (merge S step) := by
  have avail := ok.enabled h a
  cases l : step a x <;> cases r : step a y <;> simp [l,r] at avail ⊢
  exact (merge_eq S step).mpr (.move a h l r)

def canonical (ok : Consistent S ask step) : Realization S ask step (Shared S step) where
  encode := merge S step
  query q := Quotient.lift (ask q) (fun _ _ h => ok.answers h q)
  act a := Quotient.lift (fun x => (step a x).map (merge S step)) (fun _ _ h => ok.moves h a)
  respects h := (merge_eq S step).mpr (.travel h)
  faithful i x y h := ok.localExact i x y ((merge_eq S step).mp h)
  observes _ _ := rfl
  acts _ _ := rfl

theorem exists_iff :
    (∃ T : Type (max u w), Nonempty (Realization S ask step T)) ↔ Consistent S ask step := by
  constructor
  · rintro ⟨_,⟨M⟩⟩
    exact M.necessary
  · intro ok
    exact ⟨_,⟨canonical ok⟩⟩

/-- The extension is unique on all shared states. Extra states in T
need not be reachable and are never chosen to complete a missing edge. -/
theorem universal (ok : Consistent S ask step) (M : Realization S ask step T) :
    ∃! k : Shared S step → T,
      (∀ x, k (merge S step x) = M.encode x) ∧
      (∀ q z, M.query q (k z) = (canonical ok).query q z) ∧
      (∀ a z, M.act a (k z) = ((canonical ok).act a z).map k) := by
  let k := Quotient.lift (s := congruence S step) M.encode (fun _ _ h => M.identifies h)
  refine ⟨k, ⟨fun _ => rfl, ?_, ?_⟩, ?_⟩
  · intro q z
    induction z using Quotient.inductionOn with
    | _ x => exact M.observes q x
  · intro a z
    induction z using Quotient.inductionOn with
    | _ x =>
      change M.act a (M.encode x) = ((step a x).map (merge S step)).map k
      rw [M.acts, Option.map_map]
      rfl
  · rintro g ⟨hg,_⟩
    funext z
    induction z using Quotient.inductionOn with
    | _ x => exact hg x

/-- Faithfulness rules out a nontrivial loop even without asking
anything or executing a single instruction. -/
theorem Consistent.holonomy (ok : Consistent S ask step) : S.TrivialHolonomy := by
  intro i p x
  exact ok.localExact i _ _ (.travel ⟨p.reverse, ViewSystem.transport_reverse p x⟩)

/-- Program behaviour seen after an arbitrary finite exchange. -/
def execute {Z : Type*} (act : A → Z → Option Z) : List A → Z → Option Z
  | [], x => some x
  | a :: actions, x => (act a x).bind (execute act actions)

theorem Realization.program (M : Realization S ask step T) (actions : List A) (x : Point S) :
    execute M.act actions (M.encode x) = (execute step actions x).map M.encode := by
  induction actions generalizing x with
  | nil => rfl
  | cons a rest ih =>
    rw [execute, execute, M.acts]
    cases step a x with
    | none => rfl
    | some y => exact ih y

namespace Laboratory

/-- Two sites use the same calibration of a bit. -/
def lab : ViewSystem.{0,0,0} Bool where
  View _ := Bool
  Edge i j := PLift (i ≠ j)
  translate _ := Equiv.refl Bool

abbrev point (i x : Bool) : Point lab := ⟨i,x⟩

theorem same {a b : Point lab} (h : Related lab a b) : a.2 = b.2 := by
  have travel {i j : Bool} (p : lab.Walk i j) (v : lab.View i) :
      lab.transport p v = v := by
    induction p with
    | nil => rfl
    | forward _ _ ih => exact ih v
    | backward _ _ ih => exact ih v
  obtain ⟨p,hp⟩ := h
  exact (travel p _).symm.trans hp

def report (negate : Bool) (x : Point lab) : Bool := xor negate x.2

def toggle (approved : Bool) (x : Point lab) : Option (Point lab) :=
  if approved then some (point (!x.1) (!x.2)) else none

def implementation : Realization lab report toggle Bool where
  encode := fun x => x.2
  query := xor
  act allowed x := if allowed then some (!x) else none
  respects := same
  faithful _ _ _ e := e
  observes _ _ := rfl
  acts a _ := by cases a <;> rfl

def misroute (_ : Bool) (x : Point lab) : Option (Point lab) :=
  some (point false (xor x.1 x.2))

theorem hidden_step :
    lab.TrivialHolonomy ∧ (∀ a x, (misroute a x).isSome = true) ∧
    ¬ Consistent lab report misroute := by
  refine ⟨implementation.necessary.holonomy, fun _ _ => rfl, ?_⟩
  have linked : Related lab (point false false) (point true false) :=
    ⟨.forward ⟨Bool.false_ne_true⟩ (.nil _),rfl⟩
  intro ok
  exact Bool.false_ne_true (ok.localExact false false true
    (.move true (.travel linked) rfl rfl))

end Laboratory
end Mettapedia.GSLT.Scope.SharedActions
