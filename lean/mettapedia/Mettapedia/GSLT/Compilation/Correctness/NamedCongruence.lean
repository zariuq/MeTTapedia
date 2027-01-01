module

public import Mettapedia.Order.SetoidFixedPoints
public import Mettapedia.GSLT.Compilation.Correctness.NamedRuleExecution

/-!
# Conditional equations on α-classes

A displayed pattern presents an α-class. An equation requests
conversions of these classes, including in its premises. Taking the
least fixed point on the quotient and pulling it back gives exactly
the least congruence containing α and closed under the laws. Every
conversion still has a finite derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open Mettapedia.Order.SetoidFixedPoints
open Engine (RelationEnv)
open PathsModulo (Library)
open EquationClosure (Theory)
open DerivedContexts (OneHoleContext)

variable (env : RelationEnv) (l : LanguageDef.Source)

def equations : Theory →o Theory where
  toFun := EquationClosure.generate .schematic env l
  monotone' := fun _ _ h _ _ e =>
    EquationClosure.mono .schematic env l (fun _ _ proof => h proof) _ _ e

theorem finite_equations : Finitary (equations env l) :=
  fun _ _ _ h => EquationClosure.generated_reads .schematic env l h

/-- The declarations are those of the resolved core. The operands,
including terms supplied by a caller, may still have display names. -/
@[instance_reducible] def congruence : Theory :=
  generated eraseBinderMetadata (equations env l)

theorem on_quotient :
    congruence env l =
      Setoid.comap (Quotient.mk Pattern.alphaSetoid)
        (induced (Quotient.mk Pattern.alphaSetoid) (equations env l)).lfp := by
  apply of_ker_eq
  exact Setoid.ext fun _ _ => ⟨Quotient.sound,Quotient.exact⟩

theorem least_congruence :
    IsLeast {R : Theory | Pattern.alphaSetoid ≤ R ∧
        ∀ x y, EquationClosure.Edge .schematic env l R x y → R.r x y}
      (congruence env l) := by
  have proof := least eraseBinderMetadata (equations env l)
  constructor
  · exact ⟨proof.1.1,fun x y h => proof.1.2 (Relation.EqvGen.rel x y h)⟩
  · rintro R ⟨kernel,closed⟩
    exact proof.2 ⟨kernel,Setoid.eqvGen_le closed⟩

theorem alpha {x y : Pattern} (same : x.AlphaEquiv y) : (congruence env l).r x y :=
  (least_congruence env l).1.1 same

/-- A raw derivation on a chosen representative is always sound.
Using only that representative is complete exactly when the pulled
back relation is closed under one more round of guarded laws. -/
theorem representatives_le :
    Setoid.comap eraseBinderMetadata (equivalentSetoid env l) ≤ congruence env l := by
  have closed := (least eraseBinderMetadata (equations env l)).1.2
  have raw : equivalentSetoid env l ≤ congruence env l :=
    fun {x y} h => EquationClosure.least .schematic env l
      (T := congruence env l) (fun _ _ g => closed g) x y h
  intro x y h
  have x' := alpha env l (x := x) (y := x.eraseBinderMetadata)
    (Pattern.eraseBinderMetadata_idempotent x).symm
  have y' := alpha env l (x := y.eraseBinderMetadata) (y := y)
    (Pattern.eraseBinderMetadata_idempotent y)
  exact (congruence env l).iseqv.trans x' ((congruence env l).iseqv.trans (raw h) y')

theorem representatives_iff :
    let R := Setoid.comap eraseBinderMetadata (equivalentSetoid env l)
    R = congruence env l ↔ ∀ x y, EquationClosure.Edge .schematic env l R x y → R.r x y := by
  intro R
  constructor
  · intro h
    rw [h]
    exact (least_congruence env l).1.2
  · intro closed
    exact le_antisymm (representatives_le env l)
      ((least_congruence env l).2 ⟨ker_le eraseBinderMetadata _,closed⟩)

theorem lift_congruence : Lifts (congruence env l) (congruence env l) := by
  intro s t related z same
  exact ⟨t,(congruence env l).iseqv.trans ((congruence env l).iseqv.symm
    (alpha env l same)) related,rfl⟩

theorem fill_alpha (c : OneHoleContext) {x y : Pattern} (same : x.AlphaEquiv y) :
    (c.fill x).AlphaEquiv (c.fill y) := by
  unfold Pattern.AlphaEquiv at *
  induction c <;>
    simp_all only [OneHoleContext.fill,eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
      List.map_append,List.map_cons]

theorem fill (c : OneHoleContext) {x y : Pattern} (equal : (congruence env l).r x y) :
    (congruence env l).r (c.fill x) (c.fill y) := by
  let R := congruence env l
  have step := (least_congruence env l).1.2
  have lifts {a b : Pattern} (edge : EquationClosure.Edge .schematic env l R a b) :
      R.r (c.fill a) (c.fill b) := by
    cases edge with
    | apply inner law =>
      apply step
      rw [← OneHoleContext.fill_comp,← OneHoleContext.fill_comp]
      exact .apply _ law
  have unfold : R = Pattern.alphaSetoid ⊔ equations env l R :=
    unfold_generated eraseBinderMetadata (equations env l)
  suffices R ≤ Setoid.comap c.fill R from this equal
  conv_lhs => rw [unfold]
  refine sup_le (fun {_ _} h => alpha env l (fill_alpha c h)) ?_
  exact Setoid.eqvGen_le (fun _ _ h => lifts h)

variable {n : Nat}

/-- Execute the actual compiled instructions at each previous round,
joining the resulting conversions along the representation map. -/
@[instance_reducible] def layers {B : Type} (q : Pattern → B) (lib : Library n) : Nat → Theory :=
  stage q (fun T => EquationClosure.close (ConditionalExecution.edge T lib))

theorem ordinary_layers (lib : Library n) (k : Nat) :
    layers id lib k = ConditionalExecution.layer lib k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Setoid.comap id (Setoid.map
      (EquationClosure.close (ConditionalExecution.edge (layers id lib k) lib)) id) = _
    rw [Setoid.map_id,Setoid.comap_id,ih]
    rfl

theorem stages {B : Type} (q : Pattern → B) :
    layers q (ScopedContexts.compile env l) = stage q (equations env l) := by
  unfold layers
  apply congrArg (stage q)
  funext T
  apply congrArg EquationClosure.close
  exact funext fun a => funext fun b => propext
    (ConditionalExecution.edge_iff T env l .schematic a b)

/-- A finite observation of the compiled laws. -/
def converts (lib : Library n) (x y : Pattern) : Prop :=
  ∃ k, (layers eraseBinderMetadata lib k).r x y

theorem conversion_iff (x y : Pattern) :
    converts (ScopedContexts.compile env l) x y ↔ (congruence env l).r x y := by
  rw [converts,stages]
  exact (finite_stage eraseBinderMetadata _ (finite_equations env l) x y).symm

#print axioms on_quotient
#print axioms least_congruence
#print axioms fill
#print axioms conversion_iff


end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
