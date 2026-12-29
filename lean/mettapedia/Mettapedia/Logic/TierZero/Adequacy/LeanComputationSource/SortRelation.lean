module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortObservation

/-!
# A partial equivalence relation for universe observations

A pair can agree because neither term produces an answer.
Otherwise the sort levels must be equivalent, or the two
natural constructors must agree with related predecessors.
A product tests its domain and the instances of its codomain.
Both products and functions use the argument and result pairs
stored in their finite graphs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open Lean4Lean (VLevel)

namespace SortObservation

variable {x y z a b : Expr} {P Q : Expr → Expr → Prop} {l k : VLevel}

def Silent (x : Expr) := ∀ answer, ¬ Report x [] answer

def Levels (x y : Expr) :=
  Silent x ∧ Silent y ∨
    ∃ l k, Report x [] (.level l) ∧ Report y [] (.level k) ∧ l ≈ k

def Initial (x y : Expr) :=
  Silent x ∧ Silent y ∨ Report x [] .zero ∧ Report y [] .zero

def Next (P : Expr → Expr → Prop) (x y : Expr) :=
  Silent x ∧ Silent y ∨
    ∃ a b, Report x [] (.succ a) ∧ Report y [] (.succ b) ∧ P a b

theorem Levels.extract (same : Levels x y) (left : Report x [] (.level l)) (right : Report y [] (.level k)) :
    l ≈ k := by
  rcases same with ⟨empty,_⟩ | ⟨_,_,a,b,eq⟩
  · exact (empty _ left).elim
  cases a.determinate left
  cases b.determinate right
  exact eq

theorem Levels.symm (p : Levels x y) : Levels y x := by
  rcases p with ⟨a,b⟩ | ⟨_,_,a,b,e⟩
  · exact .inl ⟨b,a⟩
  exact .inr ⟨_,_,b,a,VLevel.equiv_def.mpr fun ρ => (VLevel.equiv_def.mp e ρ).symm⟩

theorem Levels.trans (p : Levels x y) (q : Levels y z) : Levels x z := by
  rcases p with ⟨a,b⟩ | ⟨_,_,a,b,e⟩ <;> rcases q with ⟨c,d⟩ | ⟨_,_,c,d,h⟩
  · exact .inl ⟨a,d⟩
  · exact (b _ c).elim
  · exact (c _ b).elim
  cases b.determinate c
  exact .inr ⟨_,_,a,d,VLevel.equiv_def.mpr fun ρ =>
    (VLevel.equiv_def.mp e ρ).trans (VLevel.equiv_def.mp h ρ)⟩

theorem Initial.trans (p : Initial x y) (q : Initial y z) : Initial x z := by
  rcases p with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases q with ⟨c,d⟩ | ⟨c,d⟩
  · exact .inl ⟨a,d⟩
  · exact (b _ c).elim
  · exact (c _ b).elim
  exact .inr ⟨a,d⟩

theorem Next.trans (link : ∀ ⦃x y z⦄, P x y → P y z → P x z)
    (p : Next P x y) (q : Next P y z) : Next P x z := by
  rcases p with ⟨a,b⟩ | ⟨_,_,a,b,e⟩ <;> rcases q with ⟨c,d⟩ | ⟨_,_,c,d,h⟩
  · exact .inl ⟨a,d⟩
  · exact (b _ c).elim
  · exact (c _ b).elim
  cases b.determinate c
  exact .inr ⟨_,_,a,d,link e h⟩

theorem Next.map (imp : ∀ ⦃a b⦄, P a b → Q a b) (p : Next P x y) : Next Q x y := by
  rcases p with quiet | ⟨_,_,a,b,h⟩
  · exact .inl quiet
  exact .inr ⟨_,_,a,b,imp h⟩

theorem Same.silent (same : Same x y) : Silent x ↔ Silent y :=
  forall_congr' fun ans => not_congr (same [] ans)

theorem Levels.change (left : Same x a) (right : Same y b) (p : Levels x y) : Levels a b := by
  rcases p with ⟨ha,hb⟩ | ⟨_,_,ha,hb,e⟩
  · exact .inl ⟨left.silent.mp ha,right.silent.mp hb⟩
  exact .inr ⟨_,_,(left _ _).mp ha,(right _ _).mp hb,e⟩

theorem Initial.change (left : Same x a) (right : Same y b) (p : Initial x y) : Initial a b := by
  rcases p with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact .inl ⟨left.silent.mp ha,right.silent.mp hb⟩
  exact .inr ⟨(left _ _).mp ha,(right _ _).mp hb⟩

theorem Next.change (left : Same x a) (right : Same y b) (p : Next P x y) : Next P a b := by
  rcases p with ⟨ha,hb⟩ | ⟨_,_,ha,hb,e⟩
  · exact .inl ⟨left.silent.mp ha,right.silent.mp hb⟩
  exact .inr ⟨_,_,(left _ _).mp ha,(right _ _).mp hb,e⟩

def Products (P Q : Expr → Expr → Prop) (x y : Expr) :=
  Silent x ∧ Silent y ∨
    ∃ A B C D, Report x [] (.product A B) ∧ Report y [] (.product C D) ∧ P A C ∧ Q B D

def Rows {n : Nat} (T : Shape n → Expr → Expr → Prop) (g : ShapeFun n)
    (F G : Expr → Expr) :=
  ∀ i o, (i,o) ∈ g → ∀ ⦃a b⦄, T i a b → T o (F a) (G b)

def Bodies {n : Nat} (T : Shape n → Expr → Expr → Prop) (g : ShapeFun n) (B D : Expr) :=
  Rows T g (fun x => B.inst x) (fun x => D.inst x)

/-- Only the stored finite graph entries are tested. -/
def Test : (n : Nat) → Shape n → Expr → Expr → Prop
  | 0,m,x,y => ∀ r, m = Shape0.sort r → Levels x y
  | n+1,m,x,y =>
      (∀ r, m = ShapeS.sort r → Levels x y) ∧
      (m = ShapeS.zero → Initial x y) ∧
      (∀ s, m = ShapeS.succ s → Next (Test n s) x y) ∧
      (∀ d g, m = ShapeS.forallE d g → Products (Test n d) (Bodies (Test n) g) x y) ∧
      (∀ g, m = ShapeS.lam g → Rows (Test n) g x.app y.app)

def Related (m : TShape) := Test m.1 m.2.1

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
