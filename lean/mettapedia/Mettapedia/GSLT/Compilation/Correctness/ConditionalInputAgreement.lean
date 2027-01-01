module

public import Mettapedia.GSLT.Compilation.Correctness.ConditionalExecution
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepInputAgreement

/-!
# When a supplied input implements a schematic request

For recursive conditional equations the two input readings can reach
a common equality by different finite approximations. It suffices to
check the equation declarations at the opposite least fixed point.
With this equality fixed, the local criterion for requests transports
the entire proof at a contraction, then the path on a stable domain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConditionalExecution

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open DerivedContexts (OneHoleContext)
open EquationClosure (Instance Edge equality Below)
open ConditionalClosure (compile)

variable (E : Engine.RelationEnv) (L : LanguageDef.Source)

namespace Agreement

/-- Check each oriented law once against the receiver's full equality.
A derivation of the same equality by another receiving law is allowed. -/
def Respects (i j : Inputs) :=
  ∀ e ∈ L.equations, ∀ dir depth s t,
    Instance i E L (equality j E L) e dir depth s t → (equality j E L).r s t

theorem contextual (i : Inputs) (c : OneHoleContext) {s t : Pattern}
    (h : (equality i E L).r s t) : (equality i E L).r (c.fill s) (c.fill t) := by
  rw [← EquationClosure.fixed] at h ⊢
  change Relation.EqvGen (Edge i E L _) _ _ at h
  induction h with
  | rel x y edge =>
    cases edge with
    | apply inner step =>
      rw [← OneHoleContext.fill_comp,← OneHoleContext.fill_comp]
      exact .rel _ _ (.apply _ step)
  | refl => exact .refl _
  | symm _ _ _ a => exact .symm _ _ a
  | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

variable {E L} {i j : Inputs}

theorem included (ok : Respects E L i j) : Below (equality i E L) (equality j E L) := by
  apply EquationClosure.least
  intro x y eq
  change Relation.EqvGen (Edge i E L _) _ _ at eq
  induction eq with
  | rel x y edge =>
    cases edge with
    | apply c step =>
      rcases step with base | ⟨e,member,dir,depth,h⟩
      · rw [← EquationClosure.fixed]
        exact .rel _ _ (.apply c (.inl base))
      · exact contextual _ _ j c (ok e member dir depth _ _ h)
  | refl => exact (equality j E L).iseqv.refl _
  | symm _ _ _ a => exact (equality j E L).iseqv.symm a
  | trans _ _ _ _ _ a b => exact (equality j E L).iseqv.trans a b

theorem necessary (h : equality i E L = equality j E L) : Respects E L i j := by
  intro e member dir depth s t use
  rw [← h] at use ⊢
  rw [← EquationClosure.fixed]
  exact .rel _ _ (.apply .hole (.inr ⟨e,member,dir,depth,use⟩))

/-- The two least fixed points coincide exactly when each collection
of declared laws holds at the other fixed point. They need not
coincide at intermediate ranks. -/
theorem equal_iff :
    equality i E L = equality j E L ↔ Respects E L i j ∧ Respects E L j i :=
  ⟨fun h => ⟨necessary h,necessary h.symm⟩,fun ⟨left,right⟩ =>
    Setoid.ext fun _ _ => ⟨included left _ _,included right _ _⟩⟩

theorem compiled_iff :
    (∀ x y, conversion (compile i E L) x y ↔ conversion (compile j E L) x y) ↔
      Respects E L i j ∧ Respects E L j i := by
  simp only [conversion_iff]
  rw [← equal_iff]
  exact ⟨fun h => Setoid.ext h,fun h => by rw [h]; simp⟩

/-- An accepted shortcut must preserve the very same recursive
witness on every converted input to which it is applied. -/
theorem contract {Q : Pattern → Prop}
    (laws : Respects E L .literal .schematic ∧ Respects E L .schematic .literal)
    (out : Inputs.CompatibleOn Q E L .literal .schematic (.equational (equality .schematic E L)))
    (back : Inputs.CompatibleOn Q E L .schematic .literal (.equational (equality .schematic E L)))
    (select : ℕ → Bool) {x : Pattern} (inside : Q x) (w : Witness) (y : Pattern) :
    contraction (compile .literal E L) select x w y ↔
      contraction (compile .schematic E L) select x w y := by
  rw [contraction_iff,contraction_iff,equal_iff.mpr laws]
  exact Inputs.valid_on out back inside w

theorem moves {Q : Pattern → Prop}
    (laws : Respects E L .literal .schematic ∧ Respects E L .schematic .literal)
    (out : Inputs.CompatibleOn Q E L .literal .schematic (.equational (equality .schematic E L)))
    (back : Inputs.CompatibleOn Q E L .schematic .literal (.equational (equality .schematic E L)))
    (select : ℕ → Bool) (x y : Pattern) (closed : ∀ a, (equality .schematic E L).r x a → Q a) :
    step (compile .literal E L) select x y ↔ step (compile .schematic E L) select x y := by
  have same := compiled_iff.mpr laws
  unfold step
  refine exists_congr fun a => exists_congr fun b => exists_congr fun w => ?_
  rw [same x a,same b y]
  refine and_congr_right fun prior => and_congr_left fun _ => ?_
  exact contract laws out back select (closed a ((conversion_iff ..).mp prior)) w b

#print axioms compiled_iff
#print axioms contract
#print axioms moves

theorem laws_of_empty (none : L.equations = []) : Respects E L i j := by
  intro e mem
  rw [none] at mem
  contradiction

open Mettapedia.GSLT.LanguageDef.EquationSemantics
  (no_derivedInstance_of_isEquationFree equations_eq_nil_of_isEquationFree)

theorem equality_of_free (free : L.isEquationFree) {x y : Pattern} :
    (equality i E L).r x y ↔ x = y := by
  constructor
  · intro eq
    rw [← EquationClosure.fixed] at eq
    change Relation.EqvGen (Edge i E L _) _ _ at eq
    induction eq with
    | rel _ _ step =>
      cases step with
      | apply c source =>
        rcases source with base | ⟨e,mem,_⟩
        · exact False.elim (no_derivedInstance_of_isEquationFree free _ _ base)
        · rw [equations_eq_nil_of_isEquationFree free] at mem
          contradiction
    | refl => rfl
    | symm _ _ _ a => exact a.symm
    | trans _ _ _ _ _ a b => exact a.trans b
  · rintro rfl
    exact (equality i E L).iseqv.refl _

/-- Domain stability for the public reading suffices. Agreement of
the primitive steps then keeps both finite paths in that domain. -/
theorem reachable {Q : Pattern → Prop}
    (laws : Respects E L .literal .schematic ∧ Respects E L .schematic .literal)
    (out : Inputs.CompatibleOn Q E L .literal .schematic (.equational (equality .schematic E L)))
    (back : Inputs.CompatibleOn Q E L .schematic .literal (.equational (equality .schematic E L)))
    (select : ℕ → Bool)
    (convert : ∀ x y, Q x → (equality .schematic E L).r x y → Q y)
    (stable : ∀ x y, Q x → step (compile .schematic E L) select x y → Q y)
    {x : Pattern} (inside : Q x) (y : Pattern) :
    Relation.ReflTransGen (step (compile .literal E L) select) x y ↔
      Relation.ReflTransGen (step (compile .schematic E L) select) x y := by
  have one (a b) (qa : Q a) := moves laws out back select a b (fun c => convert a c qa)
  constructor
  · intro path
    suffices Relation.ReflTransGen (step (compile .schematic E L) select) x y ∧ Q y from this.1
    induction path with
    | refl => exact ⟨.refl,inside⟩
    | tail _ edge ih =>
      have sent := (one _ _ ih.2).mp edge
      exact ⟨.tail ih.1 sent,stable _ _ ih.2 sent⟩
  · intro path
    suffices Relation.ReflTransGen (step (compile .literal E L) select) x y ∧ Q y from this.1
    induction path with
    | refl => exact ⟨.refl,inside⟩
    | tail _ edge ih => exact ⟨.tail ih.1 ((one _ _ ih.2).mpr edge),stable _ _ ih.2 edge⟩

#print axioms reachable

end Agreement
end Mettapedia.GSLT.Compilation.Correctness.ConditionalExecution
