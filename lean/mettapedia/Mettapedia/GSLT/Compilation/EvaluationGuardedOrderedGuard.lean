module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedOrderedCalls
import all Mettapedia.GSLT.Compilation.EvaluationGuardedOrderedCalls
import all Mettapedia.GSLT.Compilation.EvaluationGuardedRootMenu
import Mettapedia.OSLF.MeTTaIL.StructuredQueries

/-! # The ordered word of a scoped return guard

The miss query has one compound operand. Each of its fields is a
parameter of the root pattern. Echoing the operand checks those fields
in place and preserves their exact values, including display names.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference
open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec Engine ReferenceStep
open Correctness
open Correctness.PresentedCalls (code explore replies unchanged Stepper)
open ScopedPremiseCorrespondence hiding replies
open ConstructorEquality (numbered numbered_distinct)
open Installation (guardRow wrap)
open RootQueries (frame)
open private vars_free vars_no_binder guard_fresh
  from Mettapedia.GSLT.Compilation.EvaluationGuardedRootMenu
open private invoke from Mettapedia.GSLT.Compilation.EvaluationGuardedOrderedCalls

variable {sites : Pattern}

private theorem echo_field (root : binderFree sites) (bs : Bindings) (x : String) (i : Nat) :
    let value := applyBindings bs (.fvar x)
    (frame sites).compareAt bs 0 x [i] 0 value = some value := by
  simp only [Frame.compareAt,Bindings.lookup,applyBindings]
  cases h : bs.find? (·.1 == x) with
  | none => exact StructuredQueries.backward root 0 x [i] _
  | some p => cases p; simp [StructuredQueries.forward root,Frame.agrees]

private theorem echo_fields (root : binderFree sites) (bs : Bindings) (ids : List String) (i : Nat) :
    let ps := ids.map Pattern.fvar
    let vs := ps.map (applyBindings bs)
    matchArgsReading Frame.agrees ((frame sites).compareAt bs 0) [] 0 i ps vs =
      matchArgsReading Frame.agrees identityReading [] 0 i ps vs := by
  induction ids generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,matchArgsReading,matchPatternReading,List.nil_append,readBinding,
      echo_field root,identityReading,ih]

private theorem echo (root : binderFree sites) (bs : Bindings) (head : String)
    (ids : List String) (distinct : ids.Nodup) :
    let p := Pattern.apply head (ids.map .fvar)
    (frame sites).receive bs 0 p (applyBindings bs p) = matchPattern p (applyBindings bs p) := by
  intro p
  have linear : p.freeFvarNames.Nodup := by simpa only [p,Pattern.freeFvarNames,vars_free] using distinct
  have direct := (LinearReading.term Frame.agrees (· == ·) identityReading [] 0 p
    (applyBindings bs p) linear).agree.trans (matchPatternReading_identity _ _ _ _)
  rw [←direct]
  simp only [p,Frame.receive, show (frame sites).depth = 0 from rfl,applyBindings.eq_def,
    matchPatternReading,echo_fields root]

private theorem query_word (root : binderFree sites) (bs : Bindings) (head rel : String)
    (ids : List String) (distinct : ids.Nodup) (env : RelationEnv) (l : LanguageDef.Source)
    (n : Nat) (call : Stepper) (enabled : Bool)
    (tuples : let obj := applyBindings bs (.apply head (ids.map .fvar))
              env.tuples rel [obj] = if enabled then [[obj]] else []) :
    let p := Pattern.apply head (ids.map .fvar)
    let obj := applyBindings bs p
    replies (code env l) unchanged [] n call
      (.inl (.relation rel bs (ScopedPatterns.columns (some (frame sites)) [p]))) =
      (premiseStepWithEnv env l bs (.relationQuery rel [p])).map
        (fun final => .inl (.related [obj] final)) := by
  intro p obj
  have sent : Guard.offer (some (frame sites)) bs [p] = some [obj] :=
    (StructuredQueries.request (seed := bs) 0 root [p] (by
      simp [p,binderFreeList,binderFree,vars_no_binder])).1
  have accepted : Guard.accept (some (frame sites)) bs [p] [obj] = matchRelationArgs bs [p] [obj] := by
    simp only [Guard.accept,Frame.readFields,matchRelationArgs,p,obj,echo root bs head ids distinct,
      matchRelationArgument]
    rfl
  have builtin : builtinRelationTuples l rel [obj] = [] := by
    by_cases same : rel = "eq" <;> simp [builtinRelationTuples,same]
  have supplied : Guard.provided (some (frame sites)) env l bs rel [p] = if enabled then [[obj]] else [] := by
    rw [Guard.provided,sent]
    exact (congrArg (· ++ env.tuples rel [obj]) builtin).trans tuples
  have given : env.tuples rel [obj] = if enabled then [[obj]] else [] := tuples
  have one : List.sections [unchanged obj] = [[obj]] := rfl
  simp only [replies,ScopedSearch.query,PresentedCalls.code,RequestInputs.translate,
    ToTransform.translate,ScopedPatterns.provided_exact,ScopedPatterns.accept_exact,supplied,
    premiseStepWithEnv,relationQueryStep,List.map_cons,List.map_nil,
    show applyBindings bs p = obj from rfl,builtin,List.nil_append,given]
  cases enabled <;>
    simp only [Bool.false_eq_true,↓reduceIte,List.flatMap_nil,List.map_nil,List.flatMap_singleton,
      List.map_cons,one,accepted,List.map_filterMap]

private theorem field_shape (ids : List String) : isMatchCorrectListAux (ids.map .fvar) = true := by
  induction ids <;> simp [isMatchCorrectListAux,isMatchCorrectAux, *]

/-- Every invocation of the generated guard has the same word as the
fixed-input row. The continuation is independent of the echoed operand. -/
theorem ordered_guard (env : RelationEnv) (l : LanguageDef.Source) (stage sort head : String)
    (fields : List String) (xs : List Pattern) (outer : Pattern) (n i : Nat) (enabled : Bool)
    (tuples : env.tuples (Wire.relationName sort) [.apply head xs] = if enabled then [[.apply head xs]] else []) :
    let subject := Pattern.apply stage [.apply head xs,outer]
    let row := guardRow stage sort head fields
    scopedRow (readAt env l n) subject i row = rowAnswers env l (stepsAt env l n) subject i row := by
  intro subject row
  let ids := numbered "cekArg" fields.length
  let p := Pattern.apply head (ids.map .fvar)
  let rel := Wire.relationName sort
  have ps : row.premises = [.relationQuery rel [p]] := rfl
  have distinct := numbered_distinct "cekArg" fields.length
  have simple : leftByCapture row :=
    leftByCapture_of_binderFree rfl (by
      change binderFree (wrap stage p "cekK") = true
      simp [wrap,p,binderFree,binderFreeList,vars_no_binder])
  have root : binderFree (captureSites row) := by
    change binderFree (captureSitesOf (wrap stage p "cekK") [.relationQuery rel [p]]) = true
    simp [captureSitesOf,premiseSites,wrap,p,binderFree,binderFreeList,vars_no_binder]
  have linear : row.left.freeFvarNames.Nodup := by
    change (wrap stage p "cekK").freeFvarNames.Nodup
    simp only [wrap,p,Pattern.freeFvarNames,Pattern.freeFvarNamesList,vars_free,List.append_nil]
    simp [ids,List.nodup_append,distinct]
    rintro x member rfl
    exact guard_fresh fields.length member
  have initial : Inputs.schematic.start row = frame (captureSites row) := rfl
  have reduct (b) : ruleReduct? row b .schematic = ruleReduct? row b := rfl
  rw [scopedRow,rowAnswers,MatchedOccurrences.identical (.inr simple) (.inr linear),
    matchRule_eq_matchPattern simple]
  apply List.flatMap_congr
  intro b hit
  have instantiated : applyBindings b p = .apply head xs := by
    have correct : Match.Pattern.isMatchCorrect row.left := by
      change Match.Pattern.isMatchCorrect (wrap stage p "cekK") = true
      simp [wrap,p,Match.Pattern.isMatchCorrect,isMatchCorrectAux,isMatchCorrectListAux,field_shape]
    have eq := matchPattern_correct hit correct
    change applyBindings b (.apply stage [p,.fvar "cekK"]) = .apply stage [.apply head xs,outer] at eq
    rw [applyBindings.eq_def] at eq
    exact (List.cons.inj (Pattern.apply.inj eq).2).1
  have seen := query_word root b head rel ids distinct env l n (explore (code env l) unchanged [] n)
    enabled (by
      change env.tuples rel [applyBindings b p] = if enabled then [[applyBindings b p]] else []
      rw [instantiated]
      exact tuples)
  simp only [RequestInputs.enter,initial,ps,RequestInputs.readPorts,RequestInputs.readPort,readCall,Inputs.scope,
    invoke,readAt,p,seen,reduct,premisesAtUsing,premiseAtUsing,isBase,↓reduceIte,
    List.filterMap_flatMap,List.flatMap_map,List.map_cons,List.map_nil,List.filterMap_cons,List.filterMap_nil]
  apply List.flatMap_congr
  intro final _
  cases ruleReduct? row final <;> rfl

#print axioms ordered_guard

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference
