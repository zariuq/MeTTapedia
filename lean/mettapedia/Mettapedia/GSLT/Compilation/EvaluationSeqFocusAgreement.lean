module

public import Mettapedia.GSLT.Compilation.EvaluationFocusBlocks
public import Mettapedia.GSLT.Control.FocusContextExpansion

/-! # The named sequential directive and its explicit Focus expansion compile alike -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Spec Order)
open Control.AuthoredEvaluation.Named (Block expand expand_fields field parameters)
open LanguageDef.ModuleSource (Module ApplicationPolicy elaborate)

def focusExpansion (head : String) (arity : Nat) (order : List Nat) :=
  (expand arity order).map (fun marks => (head,marks))

private theorem one_head (head : String) (ms : List (List Control.AuthoredEvaluation.Focus.Mark)) (nonempty : ms ≠ []) :
    ((ms.map (fun m => (head,m))).map Prod.fst).eraseDups = [head] := by
  cases ms with
  | nil => contradiction
  | cons m ms =>
    simp only [List.map_cons,List.map_map,Function.comp_def,List.eraseDups_cons]
    simp

private theorem regroup (head : String) (ms : List (List Control.AuthoredEvaluation.Focus.Mark)) :
    Control.AuthoredEvaluation.Named.atHead head (ms.map (fun m => (head,m))) = ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simpa [Control.AuthoredEvaluation.Named.atHead, List.filter_cons] using congrArg (List.cons m) ih

/-- After resolving the fields of a nonempty named sequence, expand its
entire operator arity into visual patterns. Either surface yields the same
source declaration, including any independent value-head or target error. -/
theorem seq_focus_resolve (target : String) (l : LanguageDef.Source) (name theoryName head : String)
    (vs : List (String × Nat)) (ps : List TermParam) (names : List String) (slots : List (Fin ps.length))
    (params : parameters l head = .ok ps) (once : names.Nodup) (used : names ≠ [])
    (read : names.mapM (field head ps) = .ok slots) :
    Control.AuthoredEvaluation.Named.resolve target l ⟨name,theoryName,vs,[(head,names)]⟩ =
      Control.AuthoredEvaluation.Named.resolveStrategy target l (.focus name theoryName vs (focusExpansion head ps.length (slots.map Fin.val))) := by
  have length := (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ read).length_eq
  have nonempty : slots ≠ [] := by intro nil; apply used; apply List.length_eq_zero_iff.mp; simpa [nil] using length
  have exists_ : expand ps.length (slots.map Fin.val) ≠ [] := by
    cases slots with
    | nil => contradiction
    | cons h t => simp [expand,Control.Declaration.fieldContexts]
  have yes := expand_fields l head ps names slots params once read
  have focus :
      Control.AuthoredEvaluation.Named.focusOrders l (focusExpansion head ps.length (slots.map Fin.val)) =
        .ok [⟨head,slots.map Fin.val⟩] := by
    rw [Control.AuthoredEvaluation.Named.focusOrders,focusExpansion,one_head head _ exists_]
    simp [regroup,yes,bind,Except.bind,pure,Except.pure]
  by_cases targetOk : theoryName = target
  · subst target
    cases v : vs.mapM (Control.AuthoredEvaluation.Named.resolveValue l) <;>
      simp [Control.AuthoredEvaluation.Named.resolve,Control.AuthoredEvaluation.Named.resolveWith,Control.AuthoredEvaluation.Named.resolveStrategy,
        Control.AuthoredEvaluation.Named.resolveOrders,Control.AuthoredEvaluation.Named.namedOrder,v,params,once,read,focus,bind,Except.bind,pure,Except.pure]
  · simp [Control.AuthoredEvaluation.Named.resolve,Control.AuthoredEvaluation.Named.resolveWith,Control.AuthoredEvaluation.Named.resolveStrategy,targetOk,bind,Except.bind,throw]
    rfl

/-- Equality is at the compiler result, including row refusal and the full
machine on success. A premise about the success of the visual reader is
unnecessary. -/
theorem seq_focus_compile (lib : ModuleProgram.Library) (src : Module) (policy : ApplicationPolicy)
    (l : LanguageDef.Source) (guest : elaborate lib src policy = .ok l) (name theoryName head : String)
    (vs : List (String × Nat)) (ps : List TermParam) (names : List String) (slots : List (Fin ps.length))
    (params : parameters l head = .ok ps) (once : names.Nodup) (used : names ≠ [])
    (read : names.mapM (field head ps) = .ok slots) :
    compileNamed lib src ⟨name,theoryName,vs,[(head,names)]⟩ policy =
      compileBlock lib src (.focus name theoryName vs (focusExpansion head ps.length (slots.map Fin.val))) policy := by
  simp only [compileNamed,compileBlock,compileAtLanguage,entryName,guest,Except.mapError,bind,Except.bind]
  conv_lhs => simp only [Control.AuthoredEvaluation.Named.resolveStrategy]
  rw [seq_focus_resolve _ l _ _ _ vs ps names slots params once used read]

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
