module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.NestedColumns

/-!
# Permissions for interpretations with paths

There are two ways to recognize a column. A direct change of symbols
can use the receiving position without reducing an expression. A
declared operator body can select an argument, permute the arguments,
forget a position or put it beneath additional binders. Both methods
must meet the same obligations at the site where a proof uses a permission.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Program (Alternatives SameFibre Stationary Segment Parts Level)

open Program (Produced)

variable {A B : Program} {a : ActionOf A B}

/-- What the induction over a source proof needs from the position
and service declarations. It makes no demand for a particular target
rule number or a single receiving action. -/
structure SequenceData {A B : Program} (a : ActionOf A B) : Prop where
  projection : projected a
  separate : separating B
  terms : Motion.Display.plainTerms B.root
  scalar : scalarFields B.root
  display : ∀ x y, Program.Shows y x → Program.Shows (a.claim y) (a.claim x)
  position : B.root.Formed → ∀ {i} (x y : A.Claim),
    A.child (.inl i) x.val = some y.val → Carried a y → Produced B (a.claim x)
  field : B.root.Formed → ∀ (x y : A.Claim) i, A.grants x (.inr (.inr (.inr i,y))) →
    B.closed (a.claim y) → B.closed (a.claim x)

def acceptsColumns (a : ActionOf A B) :=
  fixedResults A && keepsLaws a && portContexts a &&
    scalarFields A.root && scalarFields B.root && Column.distinct B.root &&
    checkColumns A (Column.uses a)

def sequenceChecks (a : ActionOf A B) :=
  fixedResults B && separating B && Motion.Display.plainTerms B.root &&
    projected a && (structuralChecks a || acceptsColumns a)

theorem sequence_data {h : Hop} (parsed : action h A B = some a.val) (source : A.root.Formed)
    (checked : sequenceChecks a) : SequenceData a := by
  simp only [sequenceChecks,Bool.and_eq_true,Bool.or_eq_true] at checked
  obtain ⟨⟨⟨⟨fixed,separate⟩,plain⟩,project⟩,simple | general⟩ := checked
  · have rules := structural_services parsed simple
    simp only [structuralChecks,fieldImages,Bool.and_eq_true] at simple
    have scalar := simple.1.1.2.1.1.2
    refine ⟨project,separate,plain,scalar,rules.display,?_,?_⟩
    · intro formed i x y used ready
      obtain ⟨j,move,room⟩ := at_position simple.2 used
      exact Program.position_result (y := a.claim y) formed fixed
        (Program.retypes_of_plain plain (scalar_heads scalar)) room move
        (fun pos => ready.2 ((positive_image a y).symm.trans pos))
    · intro _ x y i granted proof
      obtain ⟨_,now⟩ := rules.field x y i granted
      refine Program.closed_by_use now fun z mem => ?_
      obtain rfl := List.mem_singleton.mp mem
      exact proof
  · simp only [acceptsColumns,Bool.and_eq_true] at general
    obtain ⟨⟨⟨⟨⟨⟨fixedA,laws⟩,ports⟩,scalarA⟩,scalar⟩,distinct⟩,checks⟩ := general
    have region (formed : B.root.Formed) : Region B := ⟨formed,fixed,plain,scalar,distinct⟩
    have columns (formed : B.root.Formed) : Columns a :=
      columns_of_check checks fun visible yes => Column.uses_carries (region formed) source visible yes
    refine ⟨project,separate,plain,scalar,(display_action parsed ports).shows laws,?_,?_⟩
    · intro formed i x y part ready
      exact (columns formed).position source fixedA x y part ready
    · intro formed x y i granted proof
      obtain ⟨_,_,hit⟩ := (A.congruence_iff ..).mp granted
      exact (columns formed).field (region formed) x.property y.property
        (Column.inside scalarA x.property hit) proof

theorem SequenceData.place (d : SequenceData a) (formed : B.root.Formed) (k : Program.Key)
    (x y : A.Claim) (used : A.child k x.val = some y.val) (ready : Carried a y) :
    Produced B (a.claim x) := by
  cases k with
  | inl i => exact d.position formed x y used ready
  | inr i =>
    obtain ⟨j,move⟩ := projection_at d.projection used
    exact Program.service_result (y := a.claim y) d.separate d.terms d.scalar move
      (fun pos => ready.2 ((positive_image a y).symm.trans pos))

#print axioms sequence_data
#print axioms SequenceData.place

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
