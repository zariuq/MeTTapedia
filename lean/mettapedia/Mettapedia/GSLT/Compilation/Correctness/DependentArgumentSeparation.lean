module

public import Mettapedia.GSLT.Compilation.Correctness.FieldRefutation
public import Mettapedia.GSLT.LanguageDef.WellSorted
import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-!
# When an indexed argument can be checked independently

A simple two-argument signature checks the arguments separately at a
fixed pair of sorts. Its admissible pairs form a rectangle. A dependent
telescope need not admit the crossed pairs. The distinction concerns
formation alone. It leaves open translations that generate a joint
judgment, or pass the index into the second translation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentArgumentSeparation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted (ArgumentsHaveTypes FreeTypeContext)

variable {I X : Type*}

def Rectangular (R : I → X → Prop) : Prop :=
  ∀ ⦃i j x y⦄, R i x → R j y → R i y

theorem independent_iff (R : I → X → Prop) :
    (∃ (P : I → Prop) (Q : X → Prop), ∀ i x, R i x ↔ P i ∧ Q x) ↔ Rectangular R := by
  constructor
  · rintro ⟨P,Q,law⟩ i j x y left right
    exact (law i y).mpr ⟨((law i x).mp left).1,((law j y).mp right).2⟩
  · intro mix
    refine ⟨fun i => ∃ x, R i x, fun x => ∃ i, R i x, fun i x => ?_⟩
    exact ⟨fun h => ⟨⟨x,h⟩,⟨i,h⟩⟩,fun ⟨⟨_,u⟩,⟨_,v⟩⟩ => mix u v⟩

/-- Covering an infinite family of mutually incompatible fibres by
finitely many fixed parameter lists is impossible. -/
theorem no_finite_cover {J K : Type*} [Infinite J] [Finite K]
    (R : I → X → Prop) (a : J → I) (b : J → X)
    (diagonal : ∀ i j, R (a i) (b j) ↔ i = j)
    (parts : K → I → X → Prop) (uniform : ∀ k, Rectangular (parts k)) :
    ¬ ∀ i x, R i x ↔ ∃ k, parts k i x := by
  intro cover
  have hits (j : J) := (cover _ _).mp ((diagonal j j).mpr rfl)
  choose f hf using hits
  have unique : Function.Injective f := by
    intro i j same
    have right := hf j
    rw [← same] at right
    exact (diagonal i j).mp ((cover _ _).mpr ⟨f i,uniform _ (hf i) right⟩)
  exact Infinite.not_finite (Finite.of_injective f unique)

/-- This applies directly to the core's formation rule. The encodings
of the individual arguments can be arbitrary, including higher-order
terms in an open context. -/
theorem fixed_parameters (l : LanguageDef.Source) (free : FreeTypeContext) (bound : List TypeExpr)
    (p q : TermParam) (index : I → Pattern) (payload : X → Pattern) :
    Rectangular fun i x => ArgumentsHaveTypes l free bound [index i,payload x] [p,q] := by
  intro i j x y first second
  cases first with
  | cons shape ty typed =>
    cases second with
    | cons _ _ _ tail => exact .cons shape ty typed tail

section IndexedBag

open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments (Entry Term assemble propose)
open DependentJudgments.Objects (Admissible formed_iff admitWith mismatch mismatch_refutes search)

/-- The three families in the dependent collection example, restricted
to the constructors needed to distinguish the two readings. The ordinary
declaration reader registers the fields and collection operations. -/
def declarations : List JudgmentTelescopes.Section :=
  [.objects (.inductives [
    ⟨"U",[],[],.name "Type",[
      ⟨"Nat",[],.name "U"⟩,⟨"Bool",[],.name "U"⟩]⟩,
    ⟨"El",[],[⟨"a",.name "U"⟩],.name "Type",[
      ⟨"Zero",[],.app (.name "El") (.name "Nat")⟩,
      ⟨"Tt",[],.app (.name "El") (.name "Bool")⟩]⟩,
    ⟨"Answer",[],[],.name "Type",[
      ⟨"Check",[⟨"a",.name "U"⟩,
        ⟨"xs",.app (.name "HashBag") (.app (.name "El") (.name "a"))⟩],.name "Answer"⟩]⟩])]

theorem assembled : (assemble declarations).isOk := by decide +kernel

def objects : Entry :=
  match h : assemble declarations with
  | .ok e => e
  | .error msg => False.elim (by have yes := assembled; rw [h] at yes; contradiction)

def operation (a xs : Pattern) := Pattern.apply "Check" [a,xs]
abbrev answerType : Term 0 := .const (Lean.Name.mkSimple "Answer")

def accepts (a xs : Pattern) := Admissible objects .nil (operation a xs) answerType
def asks (a xs : Pattern) := ∃ k, (search objects .nil (operation a xs) answerType k).isSome

theorem checked (a xs : Pattern) : asks a xs ↔ accepts a xs :=
  DependentJudgments.Objects.search_iff ..

def offered (a xs : Pattern) :=
  (admitWith objects .nil (operation a xs) answerType (propose objects 16)).isSome

theorem accepted {a xs} (h : offered a xs) : asks a xs :=
  (checked ..).mpr ((formed_iff ..).mp ⟨(admitWith objects .nil
    (operation a xs) answerType (propose objects 16)).get h⟩)

abbrev nat := Pattern.apply "Nat" []
abbrev bool := Pattern.apply "Bool" []
abbrev zero := Pattern.apply "Zero" []
abbrev zeros := Pattern.collection .hashBag [zero] none
abbrev truths := Pattern.collection .hashBag [.apply "Tt" []] none
abbrev computed := Pattern.apply Pattern.evalHead [.lambda (some "unused") nat,zero]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem controls : asks nat zeros ∧ asks bool truths ∧ asks computed zeros ∧ ¬ asks bool zeros := by
  refine ⟨accepted ?_,accepted ?_,accepted ?_,fun h => ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have no : mismatch objects .nil (operation bool zeros) answerType 2 = some [2,2] := by
      decide +kernel
    exact mismatch_refutes _ _ _ _ no ((checked ..).mp h)

theorem dependent_bag : ¬ Rectangular accepts := by
  obtain ⟨left,right,_,refused⟩ := controls
  simp only [checked] at left right refused
  exact fun mix => refused (mix right left)

/-- Independent checks accepting the two required applications admit
a particular ill-typed application. -/
theorem crossed {R : Pattern → Pattern → Prop} (localChecks : Rectangular R)
    (keep : ∀ a xs, asks a xs → R a xs) : R bool zeros ∧ ¬ asks bool zeros := by
  obtain ⟨left,right,_,refused⟩ := controls
  exact ⟨localChecks (keep _ _ right) (keep _ _ left),refused⟩

theorem no_fixed_signature (l : LanguageDef.Source) (free : FreeTypeContext) (bound : List TypeExpr)
    (p q : TermParam) (index payload : Pattern → Pattern) :
    ¬ ∀ a xs, accepts a xs ↔
      ArgumentsHaveTypes l free bound [index a,payload xs] [p,q] := by
  intro exactAt
  have rect := fixed_parameters l free bound p q index payload
  exact dependent_bag (fun {i j x y} left right =>
    (exactAt i y).mpr (rect ((exactAt i x).mp left) ((exactAt j y).mp right)))

end IndexedBag

#print axioms independent_iff
#print axioms no_finite_cover
#print axioms crossed
#print axioms controls
#print axioms no_fixed_signature

end Mettapedia.GSLT.Compilation.Correctness.DependentArgumentSeparation
