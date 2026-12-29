module

public import Mettapedia.Languages.Lean.Spec.EqualityIndexed

/-!
# The head of a supported equality observation

A non-bottom observation fixes its head. Compatible refinements may
add a graph row, but they cannot change that head. Consequently every
head requested from the result of equality elimination, including after
further applications, has a supporting diagonal point of that same kind.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.EqualitySupport

open NatShapeLattice ProjectionShapes EqualityShapes
open Lean4Lean (VLevel)

inductive Head where
  | universe (positive : Bool)
  | nat
  | zero
  | successor
  | product
  | function
  deriving DecidableEq

def classify : ∀ {n}, Shape n → Option Head
  | 0, .bot => none
  | 0, .sort t => some (.universe t)
  | 0, .nat => some .nat
  | _+1, .bot => none
  | _+1, .sort t => some (.universe t)
  | _+1, .nat => some .nat
  | _+1, .zero => some .zero
  | _+1, .succ _ => some .successor
  | _+1, .forallE _ _ => some .product
  | _+1, .lam _ => some .function

def head (x : TShape) := classify x.2.1

theorem classify_lift {n k : Nat} (x : Shape n) (le : n ≤ k) :
    classify (x.lift k) = classify x := by
  cases n <;> cases k <;> try omega
  all_goals cases x <;> rfl

theorem classify_below {n : Nat} {x y : Shape n} (le : x ≤ y) :
    classify x = none ∨ classify x = classify y := by
  change Shape.le x y = true at le
  cases n <;> cases x <;> cases y <;> simp [Shape.le,classify] at le ⊢
  all_goals exact le

variable {m n t : TShape} {h : Head}

theorem head_fixes (le : m ≤ n) : head m = none ∨ head m = head n := by
  have cmp := classify_below (n := max m.1 n.1)
    (x := m.2.1.lift (max m.1 n.1)) (y := n.2.1.lift (max m.1 n.1)) le
  rw [classify_lift _ (Nat.le_max_left _ _),classify_lift _ (Nat.le_max_right _ _)] at cmp
  exact cmp

theorem head_present (seen : head m = some h) (le : m ≤ n) : head n = some h := by
  rcases head_fixes le with absent | same
  · rw [seen] at absent
    contradiction
  exact same.symm.trans seen

theorem head_none : head m = none ↔ m ≤ TShape.bot := by
  rw [TShape.le_bot]
  rcases m with ⟨k,⟨s,w⟩⟩
  cases k <;> cases s <;> simp [head,classify,Subtype.ext_iff,WShape.bot,Shape.bot]

theorem head_sort {r : Bool} : head m = some (.universe r) ↔ TShape.sort r ≤ m := by
  constructor
  · intro found
    rcases m with ⟨k,⟨s,w⟩⟩
    rw [TShape.LE.def (Nat.zero_le k) (Nat.le_refl k)]
    dsimp only [TShape.sort]
    rw [WShape.lift_sort,WShape.lift_self]
    cases k <;> cases s <;> simp [head,classify] at found
    all_goals subst r; exact WShape.le_refl _
  · exact head_present (m := TShape.sort r) rfl

theorem head_product : head m = some .product ↔
    ∃ (k : Nat) (a : WShape k) (f : WShapeFun k), m = (WShape.forallE a f).T := by
  constructor
  · intro found
    rcases m with ⟨k,⟨s,w⟩⟩
    cases k <;> cases s <;> simp [head,classify] at found
    exact ⟨_,⟨_,w.1⟩,⟨_,w.2⟩,rfl⟩
  · rintro ⟨_,_,_,rfl⟩
    rfl

theorem head_function : head m = some .function ↔
    ∃ (k : Nat) (g : WShapeFun k) (nz : ShapeFun.NonZero g.1), m = (WShape.lam g nz).T := by
  constructor
  · intro found
    rcases m with ⟨k,⟨s,w⟩⟩
    cases k <;> cases s <;> simp [head,classify] at found
    exact ⟨_,⟨_,w.1⟩,w.2,rfl⟩
  · rintro ⟨_,_,_,rfl⟩
    rfl

variable {a x y b z p f : TShape} {C : Constant} {u v : VLevel}

theorem Supported.head_at (ok : Supported C v u f) (args : List TShape)
    (below : m ≤ feed (feed f [a,x,p,z,y,b]) args) (seen : head m = some h) :
    ∃ α i q w, Point C Valuation.nil (eqRecType.instL [v,u]) [α,i,q,w,i,TShape.bot] w ∧
      α ≤ a ∧ i ≤ x ∧ q ≤ p ∧ w ≤ z ∧ i ≤ y ∧ head (feed w args) = some h := by
  have asked := head_present seen below
  have max : feed (feed f [a,x,p,z,y,b]) args ≤ feed z args :=
    feed_mono (ok.bound _ rfl) args
  have upper := head_present asked max
  have live : ¬ feed (feed f [a,x,p,z,y,b]) args ≤ TShape.bot := by
    rw [← head_none,asked]
    nofun
  obtain ⟨α,i,q,w,point,αa,ix,qp,wz,iy,positive⟩ := ok.demand args live
  refine ⟨α,i,q,w,point,αa,ix,qp,wz,iy,?_⟩
  exact ((head_fixes (feed_mono wz args)).resolve_left (mt head_none.mp positive)).trans upper

end Mettapedia.Languages.Lean.Spec.EqualitySupport
