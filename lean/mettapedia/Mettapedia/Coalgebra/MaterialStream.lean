module

public import Mettapedia.Coalgebra.StreamGSLT
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.Streams
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedTags

/-!
# Two material observations of a deterministic state machine

The rule of the state GSLT, the position graph and the decoration
of the labelled transition relation read the same labels. Equality
of either material output need not identify machine states.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Coalgebra.MaterialStream

open StreamFinality StreamGSLT
open Mettapedia.TypeTheory.MaterialSets.Hypersets

universe u

variable {A : Type u} (m : Coalgebra.{u,u} A)

def edge (x : m.Carrier) (a : A) (y : m.Carrier) : Prop :=
  a = m.observe x ∧ (stateGSLT m).Step x y

theorem deterministic : Deterministic (edge m) := by
  intro x
  refine ⟨(m.observe x,m.next x),⟨rfl,rfl⟩,?_⟩
  rintro ⟨a,y⟩ ⟨ha,hy⟩
  exact Prod.ext ha hy

theorem labels (x : m.Carrier) :
    (deterministic m).labels x = unfold m x := by
  funext n
  have step (s) : (deterministic m).step s = (m.observe s,m.next s) :=
    (deterministic m).step_eq ⟨rfl,rfl⟩
  induction n generalizing x with
  | zero => rw [Deterministic.labels_zero,step]; rfl
  | succ n ih => rw [Deterministic.labels_succ,step,unfold_succ]; exact ih _

variable (D : PresentedType A)

noncomputable def graph (x : m.Carrier) :=
  (PresentedType.ordinals.product (fun _ => D)).value
    (fun i => unfold m x i.down)

noncomputable def circular (x : m.Carrier) :=
  HSet.decorateLabelled (edge m) D.value x

theorem graph_iff (x : m.Carrier) (n : ℕ) (y : HSet.{u}) :
    HSet.kpair (NaturalOrdinalModel.ordinal n) y ∈ graph m D x ↔
      D.value (unfold m x n) = y := by
  rw [← PresentedType.ordinals_value n]
  change _ ∈ HSet.mk (PresentedType.functionGraph PresentedType.ordinals (fun _ => D)
      (fun i => unfold m x i.down)) ↔ _
  rw [PresentedType.mem_functionGraph_iff]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨l,r⟩ := HSet.kpair_inj.mp h
    obtain rfl := PresentedType.ordinals.value_injective l
    exact r
  · rintro rfl
    exact ⟨⟨n⟩,rfl⟩

theorem observes (x : m.Carrier) (n : ℕ) :
    unfold m x n = m.observe (advance m n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih _

theorem at_step (x : m.Carrier) (n : ℕ) (y : HSet.{u}) :
    HSet.kpair (NaturalOrdinalModel.ordinal n) y ∈ graph m D x ↔
      D.value (m.observe (advance m n x)) = y := by
  rw [graph_iff,observes]

theorem circular_eq (x : m.Carrier) :
    circular m D x = HSet.streamOf D.value (unfold m x) := by
  rw [circular,HSet.decorateLabelled_eq_streamOf (deterministic m),labels]

theorem step (x : m.Carrier) :
    circular m D x = {HSet.kpair (D.value (m.observe x)) (circular m D (m.next x))} := by
  rw [circular_eq,circular_eq]
  exact HSet.streamOf_cons _

variable (q : Coalgebra.{u,u} A)

theorem graph_exact (x : m.Carrier) (y : q.Carrier) :
    graph m D x = graph q D y ↔ unfold m x = unfold q y := by
  constructor
  · intro h
    funext n
    apply D.value_injective
    rw [← graph_iff,h,graph_iff]
  · intro h
    unfold graph
    rw [h]

theorem circular_exact (x : m.Carrier) (y : q.Carrier) :
    circular m D x = circular q D y ↔ unfold m x = unfold q y := by
  rw [circular_eq,circular_eq]
  exact (HSet.streamOf_injective D.value_injective).eq_iff

theorem compares (x : m.Carrier) (y : q.Carrier) :
    graph m D x = graph q D y ↔ circular m D x = circular q D y :=
  (graph_exact m D q x y).trans (circular_exact m D q x y).symm

/-- The ordinal obtained by decreasing natural edges agrees with
the label read through the well-founded embedding. -/
theorem ordinal_label (n : ℕ) :
    NaturalOrdinalModel.ordinal.{u} n = HSet.numeralLabel n := by
  induction n with
  | zero => exact NaturalOrdinalModel.ordinal_zero.trans HSet.ofZFSet_empty.symm
  | succ n ih =>
    rw [NaturalOrdinalModel.ordinal_successor,ih,NaturalOrdinalModel.successor]
    exact (HSet.ofZFSet_insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n))).symm

theorem counter_value (x : Coalgebra.{u,u} (ULift.{u} ℕ)) (s : x.Carrier) (n : ℕ)
    (out : ∀ i, unfold x s i = ⟨n+i⟩) :
    circular x PresentedType.ordinals s = HSet.fromStream n := by
  have agree : PresentedType.ordinals.{u}.value = HSet.readNumber := by
    funext a
    exact (PresentedType.ordinals_value a.down).trans (ordinal_label a.down)
  rw [circular_eq,HSet.fromStream_eq_streamOf,agree,funext out]

end Mettapedia.Coalgebra.MaterialStream
