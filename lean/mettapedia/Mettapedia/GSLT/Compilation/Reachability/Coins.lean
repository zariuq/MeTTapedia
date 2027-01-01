module

public import Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch
public import Mettapedia.GSLT.Causality.ResourceLayers

/-!
# One coin per interaction

A coin is part of the subject. A visit belongs to the observer.
With no coins the observer can establish that there is no paid move,
even if it cannot finish reading the underlying relation. With a coin
left, the observer must still distinguish a blocked read from a dead end.

Equal endpoints suffice here because every occurrence has the same
price. Varying the price by occurrence would require keeping that
distinction through the reading of the steps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability.Coins

open Relation
open BottomUp.ReferenceSearch (Row Search)
open Mettapedia.GSLT.Core.InteractionEvent
open Mettapedia.GSLT.Causality.ResourceLayers

universe u v w a b
variable {X : Type a} {Y : Type b}

def step (R : X → X → Prop) (x y : X × ℕ) := R x.1 y.1 ∧ x.2 = y.2 + 1

/-- The layer charges the interaction and its resource in one step. -/
def layer {S : GSLT.{u}} (P : InteractionPresentation.{v,w} S) : Layer P ℕ :=
  ⟨fun _ n m => n = m + 1⟩

theorem layer_iff {S : GSLT.{u}} {P : InteractionPresentation.{v,w} S}
    (complete : P.Complete) (x y : S.Term × ℕ) :
    (layer P).language.Step x y ↔ step S.Step x y := by
  constructor
  · intro paid
    refine ⟨(layer P).erase_step paid,?_⟩
    obtain ⟨_,_,_,_,_,_,spent⟩ := paid
    exact spent
  · rintro ⟨base,spent⟩
    obtain ⟨⟨site,e⟩⟩ := complete base
    exact (layer P).step_of_uses e spent

def read (underlying : X → Row X) : X × ℕ → Row (X × ℕ)
  | (_,0) => ⟨[],true⟩
  | (x,n+1) =>
    let r := underlying x
    { targets := r.targets.map (fun y => (y,n)), complete := r.complete }

variable {R : X → X → Prop} {T : Y → Y → Prop}
    {underlying : X → Row X}

theorem valid (ok : ∀ x, (underlying x).Valid R x) (x : X × ℕ) :
    (read underlying x).Valid (step R) x := by
  obtain ⟨x,_ | n⟩ := x
  · exact ⟨by simp [read],by simp [read,step]⟩
  constructor
  · intro z seen
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp seen
    exact ⟨(ok x).sound y h,rfl⟩
  · rintro done ⟨y,m⟩ ⟨go,price⟩
    have same : n = m := Nat.succ.inj price
    subst m
    exact List.mem_map.mpr ⟨y,(ok x).covers done _ go,rfl⟩

theorem stopped (x : X × ℕ) :
    (¬∃ y, step R x y) ↔ x.2 = 0 ∨ ¬∃ y, R x.1 y := by
  obtain ⟨x,_ | n⟩ := x
  · simp [step]
  · simp [step]

/-- At each positive balance each occurrence is carried to the new
balance once. Zero coins require no calls to the underlying reader. -/
theorem count (x : X) (n : ℕ) :
    (read underlying (x,n)).targets.length =
      if n = 0 then 0 else (underlying x).targets.length := by
  cases n <;> simp [read]

/-- Mapping the term preserves the purse exactly. -/
def lift (f : X → Y) (x : X × ℕ) : Y × ℕ := (f x.1,x.2)

variable {f : X → Y}
  (exactStep : ∀ x y, T (f x) y ↔ ∃ z, R x z ∧ f z = y)

include exactStep in
theorem lift_step (x : X × ℕ) (y : Y × ℕ) :
    step T (lift f x) y ↔ ∃ z, step R x z ∧ lift f z = y := by
  constructor
  · rintro ⟨e,price⟩
    obtain ⟨z,h,hz⟩ := (exactStep _ _).mp e
    exact ⟨(z,y.2),⟨h,price⟩,Prod.ext hz rfl⟩
  · rintro ⟨z,⟨e,price⟩,rfl⟩
    exact ⟨(exactStep _ _).mpr ⟨z.1,e,rfl⟩,price⟩

include exactStep in
theorem lift_path (x : X × ℕ) (y : Y × ℕ) :
    ReflTransGen (step T) (lift f x) y ↔ ∃ z, ReflTransGen (step R) x z ∧ lift f z = y := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨x,.refl,rfl⟩
    | @tail a b _ e ih =>
      obtain ⟨u,h,rfl⟩ := ih
      obtain ⟨v,g,rfl⟩ := (lift_step exactStep u b).mp e
      exact ⟨v,h.tail g,rfl⟩
  · rintro ⟨z,path,rfl⟩
    induction path with
    | refl => exact .refl
    | @tail a b _ e ih =>
      exact ih.tail ((lift_step exactStep a _).mpr ⟨b,e,rfl⟩)

include exactStep in
theorem outcomes (x : X × ℕ) (y : Y × ℕ) :
    (ReflTransGen (step T) (lift f x) y ∧ ¬∃ u, step T y u) ↔
      ∃ z, ReflTransGen (step R) x z ∧ lift f z = y ∧ (z.2 = 0 ∨ ¬∃ w, R z.1 w) := by
  rw [lift_path exactStep]
  constructor
  · rintro ⟨⟨z,h,rfl⟩,quiet⟩
    exact ⟨z,h,rfl,(stopped z).mp fun ⟨w,e⟩ => quiet ⟨_,(lift_step exactStep z _).mpr ⟨w,e,rfl⟩⟩⟩
  · rintro ⟨z,h,rfl,stop⟩
    refine ⟨⟨z,h,rfl⟩,?_⟩
    rintro ⟨y,e⟩
    obtain ⟨w,go,_⟩ := (lift_step exactStep z y).mp e
    exact (stopped z).mpr stop ⟨w,go⟩

end Mettapedia.GSLT.Compilation.Reachability.Coins
