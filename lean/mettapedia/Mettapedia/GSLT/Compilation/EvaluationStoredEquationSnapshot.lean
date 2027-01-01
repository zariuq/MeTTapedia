module

public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationRuns

/-! # Installing the fixed rule table over an existing store of subjects

Every source-rule ordinal gets a separate physical occurrence. Existing data
roots keep their own namespace and can have arbitrary values, including the
same value at several roots.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredEquation
open Mettapedia.OSLF.MeTTaIL
open Syntax
open EvaluationMachineLowering
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Publication (Store)
open EvaluationMetagraphValues (tree)
open LanguageDef.WellSorted

abbrev Id (l : LanguageDef.Source) (D : Type) := Sum (Fin l.rewrites.length) D

def table (l : LanguageDef.Source) (D : Type) : Snapshot (Id l D) l := ⟨Sum.inl,Sum.inl_injective⟩

def install {D : Type} [DecidableEq D] (l : LanguageDef.Source) (data : Store D) : Store (Id l D) where
  live := (Finset.univ.image Sum.inl) ∪ data.live.image Sum.inr
  label := fun
    | .inl i => stored l.rewrites[i].left l.rewrites[i].right
    | .inr o => data.label o

theorem install_held {D : Type} [DecidableEq D] (l : LanguageDef.Source) (data : Store D) :
    (table l D).Held (install l data) := by
  intro i
  exact ⟨by simp [install,table],rfl⟩

theorem subject_live {D : Type} [DecidableEq D] (l : LanguageDef.Source) (data : Store D) (o : D) :
    Sum.inr o ∈ (install l data).live ↔ o ∈ data.live := by simp [install]

/-- At the public evaluator's source sorts, the default fixed snapshot can
be installed from its original rule list without any store hypotheses. -/
theorem installed_value_iff {lib src text sort supply pol} (p : SortedExecution.Prepared lib src text sort supply pol)
    (ordinary : OrdinarySource p.machine.language) (fo : FirstOrderRows p.machine.language) (decl : sort ∈ p.machine.language.typeNames)
    {start goal : Pattern}
    (initial : OpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) start)
    (typed : OpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) goal) :
    let data : Store Unit := ⟨{()},fun _ => tree start⟩
    let before : Configuration (Id p.machine.language Unit) := ⟨start,install p.machine.language data,[]⟩
    let obs := (∃ last, Relation.ReflTransGen (Physical p.machine (table p.machine.language Unit) (.inr ())) before last ∧ last.data = goal) ∧
      p.machine.spec.declaration.isValue goal = true
    let ask := p.out.target.reach Engine.RelationEnv.empty [] (load p.out.code.layout sort start) (value p.out.code.layout sort goal)
    ((∃ depth fuel, ask fuel depth = .yes) ↔ obs) ∧ (∀ fuel depth, ask fuel depth = .no → ¬ obs) := by
  intro data before
  exact public_physical_value p ordinary fo decl (table p.machine.language Unit) before (.inr ()) goal initial typed
    (install_held p.machine.language data) ((subject_live _ data ()).mpr (by simp [data])) rfl
    (fun _ eq => nomatch eq) (fun _ mem => nomatch mem)

#print axioms installed_value_iff
end Mettapedia.GSLT.Compilation.EvaluationStoredEquation
