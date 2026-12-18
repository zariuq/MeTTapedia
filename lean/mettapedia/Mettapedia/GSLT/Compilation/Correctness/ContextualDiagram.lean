module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualInterpretation
public import Mettapedia.GSLT.Compilation.Correctness.IndMapSearch

/-!
# Filtered compilation of interpreted contextual presentations

At each stage use the authored contextual inferences with judgments as
labels. Every arrow interprets operations and judgments by templates and
then specializes the caller variables. No common signature or common
indexing category is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents mapHom mapDiagram)
open IndCompilation (Stage onRules open_iff)

abbrev stage (G : ContextualPresentation) := Stage.ofPresentation G.rules G.frame

def onStage {G H : ContextualPresentation} (f : G ⟶ H) : G.stage ⟶ H.stage :=
  onRules (G := G.rules) (H := H.rules) f.forms G.frame (fun i => open_iff.mp (f.proof i)) ≫
    ContextualBaseChange.reindex H.rules (B := f.forms.frame G.frame) (C := H.frame) f.assign

/-- Composition of the syntax interpretations and contextual assignments
implements composition at the level of arbitrary local assumptions. -/
def stages : ContextualPresentation ⥤ Stage where
  obj := stage
  map := onStage
  map_id G := by
    apply InferenceTheory.Translation.ext
    funext x
    exact Prod.ext (Interpretation.judgment_ident x.1) rfl
  map_comp f g := by
    apply InferenceTheory.Translation.ext
    funext x
    exact Prod.ext (Interpretation.judgment_comp f g x.1).symm rfl

abbrev source := stages ⋙ IndCompilation.source
abbrev program := stages ⋙ IndCompilation.compile

def comparison : source ≅ program :=
  Functor.isoWhiskerLeft stages IndCompilation.comparison

theorem compiled_action {G H : ContextualPresentation} (f : G ⟶ H) (x : G.Fact) :
    (program.map f).map (x,()) = (f.judgment x,()) := rfl

noncomputable section

abbrev compiler := IndDiagram.lift program

def comparisonInd : IndDiagram.lift source ≅ compiler :=
  IndDiagram.liftFunctor.mapIso comparison

def realization : compiler ⋙ InferenceTheory.realize ≅
    IndDiagram.extend program (fun X => InferenceTheory.realization (mapDiagram program X)) :=
  IndDiagram.liftExtend program (𝟭 _) InferenceTheory.realization

variable (D : IndDiagram ContextualPresentation)

abbrev inference := mapDiagram stages D

abbrev Derivable (i : D.I) (x : (D.F.obj i).Fact) : Prop :=
  IndCompilation.Derivable (inference D) i (x,())

abbrev Answer (i : D.I) (x : (D.F.obj i).Fact) : Prop :=
  IndCompilation.Answer (inference D) i (x,())

/-- A proof in the realized source has an actual ordered trace in one
compiled stage and conversely. Every arrow acts on the conclusion with
the specified binding and judgment templates and caller assignment. -/
theorem finite_trace (i : D.I) (x : (D.F.obj i).Fact) :
    Derivable D i x ↔ ∃ (j : D.I) (u : i ⟶ j),
      IndCompilation.Witness (D.F.obj j).stage ((D.F.map u).judgment x,()) :=
  IndCompilation.derivable_iff_witness (inference D) i (x,())

theorem program_iff (i : D.I) (x : (D.F.obj i).Fact) :
    Answer D i x ↔ Derivable D i x :=
  IndCompilation.answer_iff_derivable (inference D) i (x,())

/-- Transport agrees with compilation on the realized objects for every
ind-morphism, including those without a functor between their shapes. -/
theorem natural {X Y : IndDiagram ContextualPresentation} (f : X.value ⟶ Y.value) :
    InferenceTheory.transport (mapHom IndCompilation.source (mapHom stages f)) ≫
      (IndCompilation.agreement (inference Y)).hom =
    (IndCompilation.agreement (inference X)).hom ≫
      InferenceTheory.transport (mapHom IndCompilation.compile (mapHom stages f)) :=
  IndCompilation.agreement_natural (mapHom stages f)

theorem carried {X Y : IndDiagram ContextualPresentation} {f : X.value ⟶ Y.value}
    {i : X.I} {j : Y.I} {a : X.F.obj i ⟶ Y.F.obj j} (rep : Represents f i j a)
    {x : (X.F.obj i).Fact} (yes : Answer X i x) : Answer Y j (a.judgment x) :=
  IndCompilation.map_answer (rep.map stages) yes

theorem cofinal_iff {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ D.I) [p.Final] (j : J) (x : (D.F.obj (p.obj j)).Fact) :
    Answer (D.reindex p) j x ↔ Answer D (p.obj j) x :=
  IndCompilation.reindex_iff (inference D) p j (x,())

end

#print axioms stages
#print axioms comparisonInd
#print axioms finite_trace
#print axioms natural
#print axioms carried
#print axioms cofinal_iff

end Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation
