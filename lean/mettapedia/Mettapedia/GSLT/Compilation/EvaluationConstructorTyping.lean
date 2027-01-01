module

public import Mettapedia.GSLT.Compilation.EvaluationOrdinarySchemaTyping
public import Mettapedia.GSLT.Compilation.EvaluationSymbolicReading
import all Mettapedia.GSLT.Compilation.EvaluationAdministration
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderRepresentation
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # The source typing of generated registers, objects and suspended frames

An operand register has the sort of its original parameter. A frame stores
the other operands in their original order and the enclosing continuation.
Forming the principal variable context does not require guessing a sort.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Spec)
open LanguageDef.WellSorted
open LanguageDef.SortedRewriting (ofList_eq_some_of_mem)
open Administration (operands kont register_separate)
open private argName_injective inside_registers from Mettapedia.GSLT.Compilation.EvaluationAdministration
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (BaseParams)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

def localContext (n : Layout) (g : GrammarRule) : List (String × TypeExpr) :=
  (register n.forbidden g.params.length "continuation",.base (n.kont g.category)) ::
    List.ofFn (fun (i : Fin g.params.length) => (register n.forbidden g.params.length (argName i),g.params[i].typeExpr))

private theorem unique_ctx (n : Layout) (g : GrammarRule) : ((localContext n g).map Prod.fst).Nodup := by
  simp only [localContext,List.map_cons,List.map_ofFn,List.nodup_cons]
  refine ⟨?_,?_⟩
  · intro inside; obtain ⟨i,eq⟩ := List.mem_ofFn.mp inside; exact register_separate n.forbidden i eq.symm
  · apply List.pairwise_ofFn.mpr
    intro i j lt eq
    have same := (GeneratedVariableNames.injective_on (inside_registers i) (inside_registers j)).mp eq
    exact (Nat.ne_of_lt lt) (argName_injective same)

theorem local_kont (l : LanguageDef.Source) (n : Layout) (g : GrammarRule) :
    HasType l (FreeTypeContext.ofList (localContext n g)) [] (kont n.forbidden g.params.length) (.base (n.kont g.category)) :=
  .fvar (ofList_eq_some_of_mem (unique_ctx n g) List.mem_cons_self)

theorem local_operand (l : LanguageDef.Source) (n : Layout) (g : GrammarRule) (i : Fin g.params.length) :
    HasType l (FreeTypeContext.ofList (localContext n g)) [] (operands n.forbidden i) g.params[i].typeExpr :=
  .fvar (ofList_eq_some_of_mem (unique_ctx n g) (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))

private theorem simple_repr {p : TermParam} (simple : ∃ n ty, p = .simple n (.base ty)) (x : Pattern) :
    MatchesParameterRepresentation p x ∧ parameterType? p = some p.typeExpr := by
  obtain ⟨n,ty,rfl⟩ := simple
  exact ⟨trivial,rfl⟩

private theorem matching_spine {l : LanguageDef.Source} {free : FreeTypeContext} {xs : List Pattern} {ps : List TermParam}
    (align : List.Forall₂ (fun x p => MatchesParameterRepresentation p x ∧
      parameterType? p = some p.typeExpr ∧ HasType l free [] x p.typeExpr) xs ps) :
    ArgumentsHaveTypes l free [] xs ps := by
  induction align with
  | nil => exact .nil
  | cons h _ rest => exact .cons h.1 h.2.1 h.2.2 rest

private theorem ordinary_gate {g : GrammarRule} (base : BaseParams g.params) : ¬ UsesBareCollection g := by
  rintro ⟨n,k,t,shape⟩
  unfold GrammarRule.bareParams at shape
  split at shape
  · obtain ⟨_,_,wrong⟩ := base _ (shape ▸ List.mem_cons_self); cases wrong
  · cases shape

private theorem erase_arguments {l : LanguageDef.Source} {free : FreeTypeContext} {xs : List Pattern} {ps : List TermParam}
    (args : ArgumentsHaveTypes l free [] xs ps) (i : Nat) :
    ArgumentsHaveTypes l free [] (xs.eraseIdx i) (ps.eraseIdx i) := by
  induction xs generalizing ps i with
  | nil => cases args; exact .nil
  | cons x xs ih =>
    cases args with
    | cons repr ty a rest =>
      cases i with
      | zero => exact rest
      | succ j => exact .cons repr ty a (ih rest j)

private theorem append_arg {l : LanguageDef.Source} {free : FreeTypeContext} {xs : List Pattern} {ps : List TermParam}
    (args : ArgumentsHaveTypes l free [] xs ps) {a : Pattern} {p : TermParam} {ty : TypeExpr}
    (repr : MatchesParameterRepresentation p a) (sort : parameterType? p = some ty) (typed : HasType l free [] a ty) :
    ArgumentsHaveTypes l free [] (xs ++ [a]) (ps ++ [p]) := by
  induction xs generalizing ps with
  | nil => cases args; exact .cons repr sort typed .nil
  | cons x xs ih => cases args with | cons rh sh deriv rest => exact .cons rh sh deriv (ih rest)

theorem local_arguments (l : LanguageDef.Source) (n : Layout) (g : GrammarRule) (base : BaseParams g.params) :
    ArgumentsHaveTypes l (FreeTypeContext.ofList (localContext n g)) [] (List.ofFn (@operands g.params.length n.forbidden)) g.params := by
  apply matching_spine
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro j hj hp
  have simple := simple_repr (base g.params[j] (List.getElem_mem hp)) (@operands g.params.length n.forbidden ⟨j,hp⟩)
  simpa only [List.get_eq_getElem,List.getElem_ofFn,Fin.getElem_fin] using And.intro simple.1 (And.intro simple.2 (local_operand l n g ⟨j,hp⟩))

theorem original_member {l : LanguageDef.Source} {s : Spec} {g : GrammarRule} (inside : g ∈ l.terms) :
    g ∈ (rowPresentation l s).terms := List.mem_append_left _ (List.mem_append_left _ inside)

theorem fixed_member {l : LanguageDef.Source} {s : Spec} {ty : String} (inTypes : ty ∈ l.typeNames) {g : GrammarRule}
    (atSort : g ∈ sortCtors (layout l) ty) : g ∈ (rowPresentation l s).terms :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ty,inTypes,atSort⟩))

theorem local_object {l : LanguageDef.Source} {s : Spec} {g : GrammarRule} (inside : g ∈ l.terms) (base : BaseParams g.params) :
    HasType (rowPresentation l s) (FreeTypeContext.ofList (localContext (layout l) g)) []
      (.apply g.label (List.ofFn (@operands g.params.length (layout l).forbidden))) (.base g.category) :=
  .constructor (original_member inside) (ordinary_gate base) (local_arguments _ _ _ base)

theorem local_frame {l : LanguageDef.Source} {s : Spec} {g : GrammarRule} (inside : g ∈ l.terms) (base : BaseParams g.params)
    {p : OperandSlot} {j : Nat} (position : (slots s g)[j]? = some p) :
    HasType (rowPresentation l s) (FreeTypeContext.ofList (localContext (layout l) g)) []
      (packFrame (layout l) g.label j ((List.ofFn (@operands g.params.length (layout l).forbidden)).eraseIdx p.index)
        (kont (layout l).forbidden g.params.length)) (.base ((layout l).kont p.sort)) := by
  let row := frameCtor (layout l) g p j
  have has : row ∈ (rowPresentation l s).terms :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,inside,List.mem_map.mpr ⟨(p,j),List.mk_mem_zipIdx_iff_getElem?.mpr position,rfl⟩⟩)
  apply HasType.constructor has
  · apply ordinary_gate
    intro pp mem
    rcases List.mem_append.mp mem with old | k
    · exact base pp (List.mem_of_mem_eraseIdx old)
    · exact List.mem_singleton.mp k ▸ ⟨_,_,rfl⟩
  · exact append_arg (erase_arguments (local_arguments _ _ _ base) p.index) trivial rfl (local_kont _ _ _)

#print axioms local_frame
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
