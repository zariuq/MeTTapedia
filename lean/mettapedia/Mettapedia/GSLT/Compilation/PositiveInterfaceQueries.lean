module

public import Mettapedia.GSLT.Compilation.ModuleReachability
public import Mettapedia.GSLT.LanguageDef.PositiveInterface
public import Mettapedia.GSLT.LanguageDef.SortedStepInclusion
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepInclusion

/-! # Positive observations under a checked behavioral inclusion

An identity inclusion transports object moves and finite reachability. Source
variables keep their free and bound contexts, and recursive premises keep
their witnesses' endpoints. A supplying program can discover the same reached
object at a different search budget.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositiveInterfaceQueries
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.GSLT.LanguageDef (DeclarationInclusion)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedEquationContextStep)
open Mettapedia.GSLT.LanguageDef.PositiveInterface (check check_iff)

variable {small large : LanguageDef.Source} {env : RelationEnv} {bound : List TypeExpr} {ty : TypeExpr}

def embed (included : DeclarationInclusion small large) (x : ObjectTerm small bound ty) :
    ObjectTerm large bound ty := ⟨x.val,openSorted_of_terms_subset included.terms x.property⟩

private theorem equation_absent {s t : Pattern} (free : small.isEquationFree = true) :
    ¬ SortedEquationContextStep (engineBasePremises env) small bound ty s t := by
  intro one
  cases one with
  | inContext _ _ _ generator =>
    have nonempty := Uniform.TypedEquations.notFree_of_sortedGenerator generator
    simp [free] at nonempty

theorem move (checked : check small large = true) {s t : ObjectTerm small bound ty}
    (one : Uniform.TypedEquations.ObjectMove env small bound ty s t) :
    Uniform.TypedEquations.ObjectMove env large bound ty (embed ((check_iff ..).mp checked).2 s)
      (embed ((check_iff ..).mp checked).2 t) := by
  obtain ⟨free,included⟩ := (check_iff ..).mp checked
  rcases one with step | forward | reverse
  · exact Or.inl (sortedStep_of_inclusion included.terms included.rewrites step)
  · exact (equation_absent free forward).elim
  · exact (equation_absent free reverse).elim

theorem reaches (checked : check small large = true) {s t : ObjectTerm small bound ty}
    (path : CompiledObjectRunner.ObjectReaches env small bound ty s t) :
    CompiledObjectRunner.ObjectReaches env large bound ty (embed ((check_iff ..).mp checked).2 s)
      (embed ((check_iff ..).mp checked).2 t) := by
  apply Uniform.TypedEquations.objectMoves_iff.mp
  have steps := Uniform.TypedEquations.objectMoves_iff.mpr path
  exact Relation.ReflTransGen.lift (embed ((check_iff ..).mp checked).2) (fun _ _ one => move checked one) s t steps

open Mettapedia.GSLT.LanguageDef.ModuleSource (Module ApplicationPolicy)
open Uniform.QueryPremises (DataRows)
open ModuleProgram (Library Output compileAt)

/-- An actual affirmative query in the required program is eventually
affirmative in the supplying program on the same pair of objects. -/
theorem emitted_answer {pa pb : ApplicationPolicy} {la lb : Library} {ma mb : Module}
    {sa sb : List String} {a b : Output ty}
    (ha : compileAt la ma ty sa pa = .ok a) (hb : compileAt lb mb ty sb pb = .ok b)
    (envA : a.entry.SortedRows env) (envB : b.entry.SortedRows env)
    (dataA : DataRows env a.entry.language) (dataB : DataRows env b.entry.language)
    (checked : check a.entry.language.eraseBinderMetadata b.entry.language.eraseBinderMetadata = true)
    (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (s t : ObjectTerm a.entry.language.eraseBinderMetadata bound ty)
    (yes : ∃ depth fuel, a.reach env bound s.val t.val fuel depth = .yes) :
    ∃ depth fuel, b.reach env bound s.val t.val fuel depth = .yes := by
  let inclusion := ((check_iff ..).mp checked).2
  have sp := (ModuleProgram.reach_exact ha env envA dataA bound legal s t).1.mp yes
  exact (ModuleProgram.reach_exact hb env envB dataB bound legal (embed inclusion s) (embed inclusion t)).1.mpr
    (reaches checked sp)

end Mettapedia.GSLT.Compilation.PositiveInterfaceQueries
