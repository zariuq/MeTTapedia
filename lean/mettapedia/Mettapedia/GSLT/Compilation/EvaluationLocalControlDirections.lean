module

public import Mettapedia.GSLT.Compilation.EvaluationMixedBindingReader
public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceDirections

public meta import Mettapedia.GSLT.Compilation.EvaluationMixedBindingReader
import all Mettapedia.GSLT.Compilation.EvaluationMixedBindingReader
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingSourceDirections
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceDirections
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
public import Mettapedia.GSLT.Compilation.EvaluationOrdinaryAdmission
import all Mettapedia.GSLT.Compilation.EvaluationOrdinaryAdmission
public import Mettapedia.GSLT.Compilation.EvaluationOrdinarySchemaTyping
import all Mettapedia.GSLT.Compilation.EvaluationOrdinarySchemaTyping
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderInventory
@[expose] public section

/-! # Forward Transform clauses for the administrative control instructions

The qualification reads the actual source component through representation,
sort inference and binding elaboration. The two registers of an abstraction
instruction occur at capture depths one and zero respectively.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction ReferenceStep Match CaptureBindingSpec
open GeneralFirstOrderProjection (FirstOrder)
open Control.AuthoredEvaluation (Machine)
open LanguageDef.ModuleSource
open LanguageDef.SchemaSortInference
open LanguageDef.SortedRewriting (restNames)
open SourceInventory
open Mettapedia.GSLT.Compilation.Uniform
open Uniform.StepPremises (captureCompatible kindedRests)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_controls)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_syntax)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (canonical_ordinary)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (unary_control_read)

private theorem rests_empty {p : Pattern} (closed : restNames p = []) : kindedRests p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro pair ins
  exact List.not_mem_nil (closed ▸ TypedCorrespondence.kindedRests_restNames ins)

theorem first_order_direction {r : RewriteRule} (plain : r.bindings = none) (empty : r.premises = [])
    (left : FirstOrder r.left) (right : FirstOrder r.right) : DirectionalRow r := by
  have cap := leftByCapture_of_binderFree plain left.binderFree
  have L := rests_empty (ordinary_syntax r.left left).2.1
  have R := rests_empty (ordinary_syntax r.left right).2.1
  refine .capture (by simp [captureCompatible,DirectLeftMatching.admits,plain,readsByCapture,cap,
    keepsCaptures_of_premiseFree empty left.binderFree]) empty
    (canonical_ordinary right) R ?_
  intro pair bag
  exact (List.not_mem_nil ((List.append_eq_nil_iff.mp L).2 ▸ bag)).elim

theorem unary_direction {x k : String} (different : x ≠ k) (label source target head : String) (cod kont : TypeExpr) :
    DirectionalRow (ValueDeclaration.row label source target head x k cod kont) := by
  apply DirectionalRow.capture
  · simp [captureCompatible,DirectLeftMatching.admits,readsByCapture,leftByCapture,leftCapture,ValueDeclaration.row,
      ValueDeclaration.side,controlRule,spineOccurrences,spineOccurrencesList,captureDepth,captureDepthList,different,
      keepsCaptures,captureSites,captureSitesOf]
  · rfl
  · rfl
  · rfl
  · intro _ empty; cases empty

/-- Each instruction produced for a constructor in the mixed source class
has a public read and a forward clause, including right-to-left strict
orders. The read result is canonical. -/
theorem control_direction {m : Machine} {c : Code} (em : emit m = .ok c)
    (params : ∀ g ∈ m.language.terms, ∀ p ∈ g.params, BindingParameter p)
    {g : GrammarRule} (source : g ∈ m.language.terms) (regular : g.label ≠ Pattern.evalHead)
    (covered : ReadableConstructor g) {r : RewriteRule}
    (mem : r ∈ controlRules (layout m.language) m.spec g (slots m.spec g)) :
    ∃ q, readInstruction? m.language m.spec r = some q ∧ q.eraseBinderMetadata = q ∧ DirectionalRow q := by
  let n := layout m.language
  let l := m.language
  let s := m.spec
  have base := ((emitFor_coverage l s false).mp ⟨c,em⟩).1
  rcases covered with simple | ⟨p,dom,cod,field,depth,arrow⟩
  · have repr := represent_local_control em source simple mem
    have sortRead := infer_local_control em params source simple mem
    obtain ⟨bd,qs,lhs,rhs⟩ := ordinary_controls _ _ _ _ mem
    let ctx := positionContext (rowPresentation l s) (.base n.state) r
    let q := {r with typeContext := ctx}
    refine ⟨q,?_,?_,first_order_direction (r := q) bd qs lhs rhs⟩
    · unfold readInstruction? Reader.readRule? inferRuleSort
      rw [repr,sortRead]
      exact congrArg Except.toOption (ordinary_binding_read _ r bd qs lhs.binderFree rhs.binderFree ctx)
    · simp [q,RewriteRule.eraseBinderMetadata,qs,Pattern.eraseBinderMetadata_of_binderFree lhs.binderFree,
        Pattern.eraseBinderMetadata_of_binderFree rhs.binderFree]
  · have read (exit : ValueSorts.Exit) (applies : exit.applies s g.label) :
        ∃ q, readInstruction? l s r = some q ∧ q.eraseBinderMetadata = q ∧ DirectionalRow q := by
      refine ⟨ValueSorts.sortedFor exit n g.category g.label cod,
        unary_control_read exit m.admitted.valid params base source field depth regular applies arrow mem,?_,?_⟩
      · rfl
      · exact unary_direction (Ne.symm (Administration.register_separate n.forbidden (0 : Fin 1))) _ _ _ _ _ _
    by_cases value : g.label ∈ s.values
    · exact read .value value
    · exact read .ready value

theorem halt_direction (n : Layout) (ty : String) : DirectionalRow (haltRule n ty) := by
  apply first_order_direction rfl rfl
  · exact .constructor _ _ (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro x (rfl | rfl)
                               · exact .metavariable _
                               · exact .constructor _ [] (by simp))
  · exact .constructor _ _ (by simp only [List.mem_singleton]; rintro x rfl; exact .metavariable _)

#print axioms control_direction
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

end
