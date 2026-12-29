module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedTelescopes

/-!
# Interpreting n-ary operation tables by row witnesses

A row records its output at the first port and its ordered arguments
at the other ports. All projections must come from the same row. The
semantic law checks a specified graph, independently of whether every
input tuple has some admissible solution of the specification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified

open Mettapedia.OSLF.MeTTaIL.Syntax

universe u v w

variable {X : Type u} {Y : Type v} {S : Reading X} {U : Reading Y} {n : ℕ}

namespace Rows

def conjoin {m : ℕ} : (n : ℕ) → (Fin (n+1) → Law m) → Law m
  | 0, f => f 0
  | n+1, f => (f 0).both (conjoin n (fun i => f i.succ))

theorem conjoin_iff {m : ℕ} (a : Tuple X m) (f : Fin (n+1) → Law m) :
    S.holds (conjoin n f) a ↔ ∀ i, S.holds (f i) a := by
  induction n with
  | zero =>
    rw [conjoin]
    exact ⟨fun h i => (Fin.eq_zero i).symm ▸ h, fun h => h 0⟩
  | succ n ih =>
    rw [conjoin, Reading.holds, ih]
    constructor
    · rintro ⟨first,rest⟩ i
      cases i using Fin.cases with
      | zero => exact first
      | succ i => exact rest i
    · exact fun h => ⟨h 0, fun i => h i.succ⟩

structure Table (n : ℕ) where
  row : TypeExpr
  output : TypeExpr
  port : Fin (n+1) → StepLabel

namespace Table

variable (op : Table n)

def graph : Law (n+1) :=
  .someOf op.row (conjoin n fun i => .edge 0 (op.port i) i.succ)

def Gives (S : Reading X) (v : Tuple X n) (y : X) : Prop :=
  S.eligible op.output y ∧
    ∃ r, S.eligible op.row r ∧ ∀ i, S.step r (op.port i) (extend v y i)

theorem graph_iff (v : Tuple X n) (y : X) :
    S.eligible op.output y ∧ S.holds op.graph (extend v y) ↔ op.Gives S v y := by
  rw [graph, Reading.holds_some]
  apply and_congr_right
  intro _
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  rw [conjoin_iff]
  apply forall_congr'
  intro i
  simp only [Reading.holds, extend_zero, extend_succ]

def contract (T : Telescope n) (spec : Law (n+1)) :=
  T.selector op.output op.graph spec

def Satisfies (S : Reading X) (T : Telescope n) (spec : Law (n+1)) : Prop :=
  ∀ v, T.accepts S v → (∃ y, op.Gives S v y) ∧
    (∀ y z, op.Gives S v y → op.Gives S v z → S.same y z) ∧
    (∀ y, op.Gives S v y → S.holds spec (extend v y))

theorem contract_iff (T : Telescope n) (spec : Law (n+1)) :
    S.valid (op.contract T spec) ↔ op.Satisfies S T spec := by
  rw [contract, Telescope.selector_iff]
  constructor
  · intro h v good
    obtain ⟨⟨y⟩,one,meets⟩ := h ⟨v,good⟩
    exact ⟨⟨y.val,(op.graph_iff v _).mp y.property⟩,fun b c hb hc =>
      one ⟨b,(op.graph_iff v b).mpr hb⟩ ⟨c,(op.graph_iff v c).mpr hc⟩,
      fun z hz => meets ⟨z,(op.graph_iff v z).mpr hz⟩⟩
  · intro h v
    obtain ⟨⟨b,hb⟩,one,meets⟩ := h v.val v.property
    exact ⟨⟨⟨b,(op.graph_iff _ _).mpr hb⟩⟩,
      fun y z => one y.val z.val ((op.graph_iff _ _).mp y.property)
        ((op.graph_iff _ _).mp z.property),
      fun y => meets y.val ((op.graph_iff _ _).mp y.property)⟩

theorem finite_iff (F : FiniteStructure X) (T : Telescope n) (spec : Law (n+1)) :
    check F (op.contract T spec) empty = true ↔ op.Satisfies (native F.native) T spec :=
  (check_iff F _ _).trans (op.contract_iff _ _)

theorem partial_sound {K : Type w} [DecidableEq K] {A : Survey X K}
    (completion : A.Completion S) (T : Telescope n) (spec : Law (n+1)) :
    Sound (A.evaluate (op.contract T spec) empty) (op.Satisfies S T spec) := by
  rw [← op.contract_iff]
  exact completion.sound _ _

theorem transport {R : X → Y → Prop} (h : Interpretation S U unrestricted R)
    (T : Telescope n) (spec : Law (n+1)) :
    op.Satisfies S T spec ↔ op.Satisfies U T spec :=
  (op.contract_iff _ _).symm.trans ((h.valid (uses_all _)).trans (op.contract_iff _ _))

/-- The selected graph implies existence of a solution on every tuple.
This implication alone cannot certify the graph. -/
theorem witnesses {T : Telescope n} {spec : Law (n+1)} (ok : op.Satisfies S T spec) :
    S.valid (T.close (.someOf op.output spec)) := by
  apply (Telescope.close_iff _ _).mpr
  intro v hv
  obtain ⟨⟨y,hy⟩,_,compliant⟩ := ok v hv
  exact Reading.holds_some.mpr ⟨y,hy.1,compliant y hy⟩

end Table

/-- Membership of the chosen value in both input sets. -/
def both (member : StepLabel) : Law 3 :=
  (.edge 2 member 0 : Law 3).both (.edge 1 member 0)

def pairwise (sets values : TypeExpr) (member : StepLabel) : Law 0 :=
  (Telescope.Copies sets 2).close (.someOf values (both member))

theorem pairwise_iff (sets values : TypeExpr) (member : StepLabel) :
    S.valid (pairwise sets values member) ↔
      ∀ a b, S.eligible sets a → S.eligible sets b →
        ∃ y, S.eligible values y ∧ S.step a member y ∧ S.step b member y := by
  rw [pairwise,Telescope.close_iff]
  constructor
  · intro h a b ha hb
    have Good : (Telescope.Copies sets 2).accepts S (pair a b) := by
      exact ⟨⟨trivial,ha,by simp⟩,hb,by simp⟩
    exact Reading.holds_some.mp (h (pair a b) Good)
  · intro h v hv
    have all := (Telescope.copies_iff sets v).mp hv
    obtain ⟨y,hy,first,second⟩ := h (v 1) (v 0) (all 1) (all 0)
    apply Reading.holds_some.mpr
    refine ⟨y,hy,?_,?_⟩
    · change S.step (extend v y (Fin.succ 1)) member y
      rwa [extend_succ]
    · change S.step (extend v y (Fin.succ 0)) member y
      rwa [extend_succ]

end Rows

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified

