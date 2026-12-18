module

public import Mettapedia.GSLT.Compilation.Correctness.CoherentActions

/-!
# One ind-morphism for judgments and selected firings

Each stage carries a presentation over its own typed grammar. A map gives
an interpretation of judgments, the action on the arity signature and an
executable action on selected firings. The generator tests link the first
two actions, and the pattern action links the latter two.

The two observations of an ind-morphism use the same representative.
The judgment application can specialize caller variables. For that case
the arity action uses the erasure of precisely this specialization.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents mapDiagram mapHom)
open Mettapedia.OSLF.Binding (Args Term MetaArity DerivedSigMor mapArities withMetas)
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open CompilationMorphisms (RealizesAction RealizesPattern)
open AuthoredStages
open SourceTheoryInterpretation (typedPresentation toTypedJudgmentMap toTypedArrow)

structure Object where
  stage : Stage
  arities : List (String × Nat)
  table : Declares stage.definition.terms arities
  Head : Type
  arity : Head → List (MetaArity (typedSignature stage.definition.terms))
  theory : Presentation arity
  frame : Frame (typedSignature stage.definition.terms)

abbrev Object.presentation (X : Object) :=
  typedPresentation X.stage.definition.terms X.theory X.frame

abbrev Object.host (X : Object) := Interpretations.Object.mk X.stage

structure Arrow (X Y : Object) where
  typed : X.presentation ⟶ Y.presentation
  erased : DerivedSigMor (aritySignature X.arities) (aritySignature Y.arities)
  replay : X.host ⟶ Y.host
  generators : OnGenerators X.table Y.table typed.objectMap erased
  realizes : RealizesPattern erased replay.val.term

namespace Arrow

variable {X Y Z : Object}

theorem ext {f g : Arrow X Y} (typed : f.typed = g.typed) (erased : f.erased = g.erased)
    (replay : f.replay = g.replay) : f = g := by
  cases f
  cases g
  congr

def ident (X : Object) : Arrow X X where
  typed := 𝟙 X.presentation
  erased := DerivedSigMor.ident _
  replay := 𝟙 X.host
  generators := OnGenerators.ident X.table
  realizes := RealizesPattern.ident _

def comp (f : Arrow X Y) (g : Arrow Y Z) : Arrow X Z where
  typed := f.typed ≫ g.typed
  erased := f.erased.comp g.erased
  replay := f.replay ≫ g.replay
  generators := f.generators.comp g.generators
  realizes := f.realizes.comp g.realizes

/-- A checked rule map and an open derivation for each translated judgment
rule supply both components. The same source interpretation is used in each. -/
def ofChecked
    (I : SourceInterpretation X.stage.definition.terms Y.stage.definition.terms X.arities Y.arities)
    (generators : OnGenerators X.table Y.table I.typed I.erased)
    (spec : HeadRule.Specification) (real : RealizesAction I.erased spec.images)
    (checked : HeadRule.Checked X.stage Y.stage spec)
    (head : X.Head → Y.Head)
    (args : (h : X.Head) →
      Args (withMetas (typedSignature Y.stage.definition.terms) (mapArities I.typed.sortMap (X.arity h)))
        (Y.arity (head h)) [])
    (proof : ∀ i, IndCompilation.OpenProof Y.theory
      ((toTypedJudgmentMap I head args).inference (X.theory.rule i)))
    (assign : Assignment ((toTypedJudgmentMap I head args).frame X.frame).arity Y.frame.arity) :
    Arrow X Y where
  typed := toTypedArrow I head args proof assign
  erased := I.erased
  replay := operation checked
  generators := generators
  realizes := real.toRealizesPattern

/-- The term action here includes the judgment interpreter's assignment to
caller unknowns, even for an open term with local parameters. -/
theorem specialization (f : Arrow X Y) {Γ : List ValueSort} {s : ValueSort}
    (x : X.presentation.TermAt Γ s) :
    HEq (act Y.table.forget.toDerived (f.typed.term x))
      (f.erased.image (f.generators.assignment f.typed.assign) (act X.table.forget.toDerived x)) :=
  f.generators.image f.typed.assign x

theorem readback (f : Arrow X Y) {Γ : List ValueSort} {s : ValueSort}
    {v : String → ValueSort} (x : Term (Scoped X.stage.definition.terms v) Γ s) :
    pattern (v := f.typed.objectMap.sortMap ∘ v) (act f.typed.objectMap x) =
      f.replay.val.term (pattern x) :=
  f.generators.readback f.realizes x

end Arrow

instance : Category.{0} Object where
  Hom := Arrow
  id := Arrow.ident
  comp := Arrow.comp
  id_comp f := Arrow.ext (Category.id_comp f.typed) (DerivedSigMor.ident_comp f.erased)
    (Category.id_comp f.replay)
  comp_id f := Arrow.ext (Category.comp_id f.typed) (DerivedSigMor.comp_ident f.erased)
    (Category.comp_id f.replay)
  assoc f g h := Arrow.ext (Category.assoc f.typed g.typed h.typed)
    (DerivedSigMor.comp_assoc f.erased g.erased h.erased) (Category.assoc f.replay g.replay h.replay)

def contextual : Object ⥤ ContextualPresentation where
  obj := Object.presentation
  map f := f.typed
  map_id _ := rfl
  map_comp _ _ := rfl

def occurrences : Object ⥤ Interpretations.Object where
  obj := Object.host
  map f := f.replay
  map_id _ := rfl
  map_comp _ _ := rfl

open Interpretations (executed replayed send)

/-- One finite representative simultaneously carries all the answers and
all the executed events at the chosen stage. There is no prescribed target
stage or reindexing functor between the two diagrams. -/
theorem common_image {X Y : IndDiagram Object} (f : X.value ⟶ Y.value) (i : X.I) :
    ∃ (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j), Represents f i j a ∧
      (∀ x, ContextualPresentation.Answer (mapDiagram contextual X) i x →
        ContextualPresentation.Answer (mapDiagram contextual Y) j (a.typed.judgment x)) ∧
      ∀ e : Firing (X.F.obj i).stage,
        let out := send replayed a.replay e
        executed.carry (mapHom occurrences f) (executed.atStage (mapDiagram occurrences X) i e) =
          executed.atStage (mapDiagram occurrences Y) j out ∧
        a.replay.val.event e.val = some out.val ∧
        (out.val.start, out.val.finish) =
          (a.replay.val.term e.val.start, a.replay.val.term e.val.finish) := by
  obtain ⟨j,a,rep⟩ := IndDiagram.exists_rep f i
  refine ⟨j,a,rep,fun _ yes => ContextualPresentation.carried (rep.map contextual) yes,?_⟩
  intro e
  exact ⟨executed.carry_at (rep.map occurrences) e, Interpretations.sent replayed a.replay e,
    Interpretations.boundaries replayed a.replay e⟩

#print axioms Arrow.ofChecked
#print axioms Arrow.specialization
#print axioms Arrow.readback
#print axioms common_image

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations
