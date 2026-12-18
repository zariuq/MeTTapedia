module

public import Mettapedia.TypeTheory.Models.MaterialPathInduction
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Models.ZFSetTraceIdentityTypeInterpretation

/-!
# A material interpretation of the native J declaration at two local sets

Only the sets of allowed carriers and motive values are supplied.
Neither set need be a universe closed under type formers. This verifies
one declaration, not all formation or cumulativity judgments. We compare
the construction with the larger trace universe when one is available.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.ZFSetLocalIdentity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Logic.HOL.Embedding
open ZFSetDependentProducts ZFSetTraceProducts
open ZFSetTraceProofDecoding (truthCode mem_truthCode)
open ZFSetTypeExpressionInterpretation (interpret)
open NativeIndexedFamilies.Intrinsic
open Mettapedia.TypeTheory.Models.MaterialPathInduction

universe u

variable {a x y q p d U V : ZFSet.{u}}

noncomputable def motives (V a x : ZFSet.{u}) :=
  tracePiSet a fun y => tracePiSet (truthCode (x = y)) fun _ => V

noncomputable def expand (a x p : ZFSet.{u}) :=
  lam a fun y => lam (truthCode (x = y)) fun q => fibre p y q

theorem eta_motive (h : p ∈ motives V a x) : expand a x p = p := by
  refine Eq.trans ?_ (eta h)
  apply congrArg traceLam
  apply graph_congr
  intro t ht
  exact eta (traceApp_mem (a := a)
    (b := fun y => tracePiSet (truthCode (x = y)) fun _ => V) ⟨p,h⟩ ⟨t,ht⟩)

theorem fibre_allowed (h : p ∈ motives V a x) (hy : y ∈ a)
    (hq : q ∈ truthCode (x = y)) : fibre p y q ∈ V := by
  have hp := traceApp_mem (a := a)
    (b := fun y => tracePiSet (truthCode (x = y)) fun _ => V) ⟨p,h⟩ ⟨y,hy⟩
  exact traceApp_mem (a := truthCode (x = y)) (b := fun _ => V)
    ⟨traceApp p y,hp⟩ ⟨q,hq⟩

noncomputable def signature (U V : ZFSet.{u}) :=
  tracePiSet U fun a => tracePiSet a fun x => tracePiSet (motives V a x) fun p =>
    tracePiSet (fibre p x ∅) fun _ =>
      tracePiSet a fun y => tracePiSet (truthCode (x = y)) fun q => fibre p y q

noncomputable def operator (U V : ZFSet.{u}) :=
  lam U fun a => lam a fun x => lam (motives V a x) fun p =>
    lam (fibre p x ∅) fun d => lam a fun y => lam (truthCode (x = y)) fun _ => d

theorem member (U V : ZFSet.{u}) : operator U V ∈ signature U V := by
  refine intro fun a _ => intro fun x _ => intro fun p _ => intro fun d hd =>
    intro fun y _ => intro fun q hq => ?_
  obtain ⟨rfl,rfl⟩ := (mem_truthCode ..).mp hq
  exact hd

noncomputable def act (j a x p d y q : ZFSet.{u}) :=
  traceApp (traceApp (traceApp (traceApp (traceApp (traceApp j a) x) p) d) y) q

theorem compute (ha : a ∈ U) (hx : x ∈ a) (hp : p ∈ motives V a x)
    (hd : d ∈ fibre p x ∅) (hy : y ∈ a) (hq : q ∈ truthCode (x = y)) :
    act (operator U V) a x p d y q = d := by
  rw [act,operator,beta _ ha,beta _ hx,beta _ hp,beta _ hd,beta _ hy,beta _ hq]

def Computes (U V j : ZFSet.{u}) :=
  ∀ a ∈ U, ∀ x ∈ a, ∀ p ∈ motives V a x, ∀ d ∈ fibre p x ∅,
    act j a x p d x ∅ = d

theorem operator_computes (U V : ZFSet.{u}) : Computes U V (operator U V) :=
  fun _ ha _ hx _ hp _ hd => compute ha hx hp hd hx ((mem_truthCode ..).mpr ⟨rfl,rfl⟩)

noncomputable def based (a : ZFSet.{u}) (x : Elements a) :
    Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame.{u} :=
  ⟨a,x,fun y => truthCode (x.1 = y),⟨∅,(mem_truthCode ..).mpr ⟨rfl,rfl⟩⟩⟩

theorem rigid (a : ZFSet.{u}) (x : Elements a) : (based a x).Rigid := by
  intro y _ q hq
  obtain ⟨blank,same⟩ := (mem_truthCode (x.1 = y) q).mp hq
  exact ⟨same.symm,blank⟩

theorem at_point {j : ZFSet.{u}} (typed : j ∈ signature U V) (rule : Computes U V j)
    (ha : a ∈ U) (x : Elements a) :
    (based a x).Admits (motives V a x.1) (fibre j a x.1) := by
  unfold signature at typed
  have t := app typed ha
  have u := app t x.2
  exact ⟨u,rule a ha x.1 x.2⟩

theorem unique {j : ZFSet.{u}} (typed : j ∈ signature U V) (rule : Computes U V j) :
    j = operator U V := by
  have formed := member U V
  have l := typed
  have r := formed
  unfold signature at l r
  refine ext l r fun a ha => ?_
  have l' := app l ha
  have r' := app r ha
  refine ext l' r' fun x hx => ?_
  let X : Elements a := ⟨x,hx⟩
  have one := ((based a X).full_unique_iff (V := V)).mpr (.inl (rigid a X))
  exact one.unique (at_point typed rule ha X) (at_point formed (operator_computes U V) ha X)

theorem characterization (U V : ZFSet.{u}) :
    ∃! j, j ∈ signature U V ∧ Computes U V j :=
  ⟨operator U V,⟨member U V,operator_computes U V⟩,fun _ h => unique h.1 h.2⟩

open ZFSetTraceIdentityTypeInterpretation (declaration_supported)

theorem read_declaration (heads : Tower.Head → ZFSet.{u}) (constants : DeclName → ZFSet.{u}) :
    interpret heads constants identityEliminateType declaration_supported Fin.elim0 =
      signature (heads (.sort elementLevel)) (heads (.sort motiveLevel)) := rfl

section Tower

open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.UniverseLevel.ZFSetInterpretation
open ZFSetUniverseClosure (CofinalInaccessibles)
open ZFSetTraceUniverseInterpretation ZFSetTraceIdentityDeclaration
open ZFSetTraceIdentityTypeInterpretation

theorem tower (h : CofinalInaccessibles.{u}) (seed : ZFSet.{u}) (v : ℕ → ℕ) :
    (declarationValue h seed (v 0) (v 1)).1 =
      operator (universeSet h seed (v 0)) (universeSet h seed (v 1)) := by
  let c : DeclName → ZFSet.{u} := fun _ => ∅
  apply unique
  · have typed := declaration_value_typed (h := h) (seed := seed) ∅ v c
    rw [read_declaration] at typed
    exact typed
  intro a ha x hx p hp d hd
  let A : Code h seed (v 0) := ⟨a,ha⟩
  let X : El A := ⟨x,hx⟩
  have eq : motives (universeSet h seed (v 1)) a x = (motiveCode (v 1) A X).1 :=
    motive_interpretation ∅ v c A X
  rw [eq] at hp
  let P : El (motiveCode (v 1) A X) := ⟨p,hp⟩
  have dh : d ∈ (motiveAt A X P X (reflValue A X)).1 := by
    rw [motiveAt_value]
    exact hd
  exact declaration_beta A X P ⟨d,dh⟩

end Tower

section Examples

open ZFSetDependentProducts.Controls
open Mettapedia.TypeTheory.Models.MaterialPathInduction.Controls (different)

noncomputable def constantMotive (a x C : ZFSet.{u}) :=
  lam a fun y => lam (truthCode (x = y)) fun _ => C

theorem constant_mem {C : ZFSet.{u}} (h : C ∈ V) :
    constantMotive a x C ∈ motives V a x :=
  intro fun _ _ => intro fun _ _ => h

theorem constant_method (hx : x ∈ a) (C : ZFSet.{u}) :
    fibre (constantMotive a x C) x ∅ = C := by
  rw [fibre,constantMotive,beta _ hx,beta _ ((mem_truthCode ..).mpr ⟨rfl,rfl⟩)]

noncomputable def sample (d : ZFSet.{u}) :=
  act (operator {two} {two}) two ∅ (constantMotive two ∅ two) d ∅ ∅

theorem varies (hd : d ∈ two) : sample d = d := by
  exact compute (ZFSet.mem_singleton.mpr rfl) empty_mem_two
    (constant_mem (ZFSet.mem_singleton.mpr rfl))
    (by rwa [constant_method empty_mem_two]) empty_mem_two ((mem_truthCode ..).mpr ⟨rfl,rfl⟩)

theorem not_constant :
    sample (∅ : ZFSet.{u}) ≠ sample (ZFSet.powerset ∅) := by
  rw [varies empty_mem_two,varies power_empty_mem_two]
  exact different

end Examples

end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.ZFSetLocalIdentity
