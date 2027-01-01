module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedReference
import all Mettapedia.GSLT.Compilation.EvaluationClosedPremiseInstallation
import all Mettapedia.GSLT.Compilation.EvaluationClosedPremiseReceipts
import all Mettapedia.GSLT.Compilation.EvaluationClosedPremiseRounds
import all Mettapedia.GSLT.Compilation.EvaluationPremiseDescent

/-! # The generated guarded return at a typed root

The private miss tuple feeds an ordinary relation premise on a linear
constructor pattern. The premise preserves the existing match, including
the continuation. Its row contributes exactly one unchanged return.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference
open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ReferenceStep Engine
open Mettapedia.OSLF.Framework.PredFiniteSufficient (lookupOrFvar)
open EvaluationMachineLowering
open EvaluationStructuralValues
open Installation (guardRow)
open ConstructorEquality (numbered numbered_distinct Object)
open Control (Shape TermView)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)
open EvaluationPremiseMachine (Request requests? Clause table run replies resume)
open private child_typed from Mettapedia.GSLT.Compilation.EvaluationClosedPremiseRounds
open private next_extends child_height from Mettapedia.GSLT.Compilation.EvaluationPremiseDescent
open private fill_wrap from Mettapedia.GSLT.Compilation.EvaluationClosedPremiseInstallation
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation (wrap)
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation (child)

/-- Evaluate one indexed row using the recursive scanner of its language. -/
def rowAnswers (env : RelationEnv) (l : LanguageDef.Source) (call : Pattern → List (Witness × Pattern))
    (t : Pattern) (i : Nat) (r : RewriteRule) : List (Witness × Pattern) :=
  (matchRule r t).flatMap fun initial =>
    (premisesAtUsing env l call (captureSites r) initial r.premises).filterMap fun entry =>
      (ruleReduct? r entry.2).map fun out => (.rule i initial entry.1,out)

private theorem merge_known (b ext : Bindings) (unique : (b.map Prod.fst).Nodup) (subset : ext ⊆ b) :
    mergeBindings b ext = some b := by
  induction ext with
  | nil => simp [mergeBindings]
  | cons pair tail ih =>
    obtain ⟨x,v⟩ := pair
    have known := LinearMatch.find?_of_mem_of_nodup b unique (subset List.mem_cons_self)
    have tailSubset : tail ⊆ b := fun r mem => subset (List.mem_cons_of_mem _ mem)
    simpa [mergeBindings,List.foldlM_cons,known] using ih tailSubset

private theorem vars_shape (ids : List String) :
    LinearRootPatterns.shapes (ids.map Pattern.fvar) = some (Shape.holes ids.length) := by
  induction ids with
  | nil => rfl
  | cons x xs ih => simp [LinearRootPatterns.shapes,LinearRootPatterns.shape,Shape.holes,List.replicate_succ,ih,pure]

private theorem vars_free (ids : List String) : Pattern.freeFvarNamesList (ids.map Pattern.fvar) = ids := by
  rw [Pattern.freeFvarNamesList_eq_flatMap,List.flatMap_map]
  simpa only [Function.comp_def,Pattern.freeFvarNames] using List.flatMap_singleton' ids

private theorem vars_no_binder (ids : List String) : binderFreeList (ids.map Pattern.fvar) = true := by
  induction ids <;> simp [binderFreeList,binderFree, *]

private theorem guard_fresh (n : Nat) : "cekK" ∉ numbered "cekArg" n := by
  intro found
  obtain ⟨i,_,same⟩ := List.mem_map.mp found
  have different := congrArg (fun s : String => s.toList.take 4) same
  have takeFour : ("cekArg" ++ toString i).toList.take 4 = "cekA".toList := by
    rw [String.toList_append,List.take_append_of_le_length (by decide : 4 ≤ "cekArg".toList.length)]
    rfl
  exact (by decide : "cekA".toList ≠ "cekK".toList) (takeFour.symm.trans different)

private theorem bound_query (env : RelationEnv) (l : LanguageDef.Source) (b raw : Bindings)
    (unique : (b.map Prod.fst).Nodup) (sub : raw ⊆ b) (rel : String) (enabled : Bool)
    (head : String) (ps : List Pattern) (obj : Pattern)
    (matched : matchPattern (.apply head ps) obj = [raw])
    (request : applyBindings b (.apply head ps) = obj)
    (tuples : env.tuples rel [obj] = if enabled then [[obj]] else []) :
    premiseStepWithEnv env l b (.relationQuery rel [.apply head ps]) = if enabled then [b] else [] := by
  have keep := merge_known b raw unique sub
  have query : matchRelationArgs b [.apply head ps] [obj] = [raw] := by
    simp [matchRelationArgs,matchRelationArgument,matched,keep,show mergeBindings raw [] = some raw from rfl]
  have builtin : builtinRelationTuples l rel [obj] = [] := by
    by_cases same : rel = "eq" <;> simp [builtinRelationTuples,same]
  cases h : enabled <;>
    simp [premiseStepWithEnv,relationQueryStep,request,tuples,builtin,query,keep,h]

/-- A unary miss query cannot create a new binding at the return. The
constructor pattern and its distinct variable names come from the emitter. -/
theorem guard_answers (env : RelationEnv) (l : LanguageDef.Source) (call : Pattern → List (Witness × Pattern))
    (stage sort head : String) (fieldSorts : List String) (xs : List Pattern)
    (arity : xs.length = fieldSorts.length) (k : Pattern) (i : Nat) (enabled : Bool)
    (tuples : env.tuples (Wire.relationName sort) [.apply head xs] = if enabled then [[.apply head xs]] else []) :
    (rowAnswers env l call (.apply stage [.apply head xs,k]) i (guardRow stage sort head fieldSorts)).map
      Installation.childReceipt =
      if enabled then [([],.apply (NativeTable.layout.ret sort) [.apply head xs,k])] else [] := by
  let ids := numbered "cekArg" fieldSorts.length
  let pattern := Pattern.apply head (ids.map Pattern.fvar)
  let obj := Pattern.apply head xs
  let mask : Shape String := .con head (Shape.holes ids.length)
  let row := guardRow stage sort head fieldSorts
  have names : pattern.freeFvarNames = ids := vars_free ids
  have parse : LinearRootPatterns.shape pattern = some mask := by
    simp [pattern,mask,LinearRootPatterns.shape,vars_shape,pure]
  have fits : LinearRootPatterns.fits mask obj = true := by
    change (decide (head = head) && LinearRootPatterns.fitsArgs _ xs) = true
    simp only [decide_true,Bool.true_and]
    exact (Shape.fitsArgs_holes (V := TermView.ofPattern)).trans (decide_eq_true (by simpa [ids,numbered] using arity))
  have linear : pattern.freeFvarNames.Nodup := names.symm ▸ numbered_distinct "cekArg" fieldSorts.length
  have fresh : "cekK" ∉ pattern.freeFvarNames := names.symm ▸ guard_fresh fieldSorts.length
  have read := LinearRootPatterns.pattern_read pattern obj mask parse linear
  rw [fits] at read
  generalize matched : matchPattern pattern obj = rows at read
  cases read with
  | @hit raw keys restores =>
    let b := ("cekK",k) :: raw
    have sub : raw ⊆ b := fun _ h => List.mem_cons_of_mem _ h
    have unique : (b.map Prod.fst).Nodup := by
      simp only [b,List.map_cons,List.nodup_cons]
      exact ⟨fun h => fresh (keys.mem_iff.mp h),keys.nodup_iff.mpr linear⟩
    have instantiated := restores b sub unique
    have lc : leftByCapture row = true :=
      leftByCapture_of_binderFree rfl (by
        change binderFree (.apply stage [pattern,.fvar "cekK"]) = true
        simp [pattern,binderFree,binderFreeList,vars_no_binder])
    have binds : matchRule row (.apply stage [obj,k]) = [b] := by
      rw [matchRule_eq_matchPattern lc]
      change matchPattern (.apply stage [pattern,.fvar "cekK"]) (.apply stage [obj,k]) = [b]
      rw [ScopedContraction.match_outer _ _ _ _ _ fresh,matched]
      rfl
    have accepts : premiseStepWithEnv env l b (.relationQuery (Wire.relationName sort) [pattern]) =
        if enabled then [b] else [] :=
      bound_query env l b raw unique sub _ _ _ _ _ matched instantiated tuples
    have rhs : LinearRootPatterns.shape row.right =
        some (.con (NativeTable.layout.ret sort) [mask,.hole]) := by
      change LinearRootPatterns.shape (.apply _ [pattern,.fvar "cekK"]) = _
      simp [LinearRootPatterns.shape,LinearRootPatterns.shapes,parse,pure]
    have kept : keepsCaptures (captureSites row) row.right = true := by
      apply keepsCaptures_of_binderFree
      change binderFree (captureSitesOf (.apply stage [pattern,.fvar "cekK"])
        [.relationQuery (Wire.relationName sort) [pattern]]) = true
      simp [captureSitesOf,premiseSites,binderFree,binderFreeList,pattern,vars_no_binder]
    have reduct : ruleReduct? row b = some (.apply (NativeTable.layout.ret sort) [obj,k]) := by
      rw [ruleReduct?_of_undeclared (show row.bindings = none from rfl) kept,
        LinearRootPatterns.scoped_zero _ _ _ rhs]
      change some (applyBindings b (wrap (NativeTable.layout.ret sort) pattern "cekK")) = _
      rw [fill_wrap,instantiated]
      simp [b,OSLF.Framework.PredFiniteSufficient.lookupOrFvar,applyBindings]
    change (rowAnswers env l call (.apply stage [obj,k]) i row).map Installation.childReceipt = _
    have premise : row.premises = [.relationQuery (Wire.relationName sort) [pattern]] := rfl
    unfold rowAnswers
    rw [binds,premise]
    cases h : enabled <;>
      simp [premisesAtUsing,premiseAtUsing,isBase,accepts,reduct,h,obj,Installation.childReceipt,child]

private theorem flatMap_kept {α β : Type} (xs : List α) (test : α → Bool) (out : α → List β)
    (absent : ∀ a, test a = false → out a = []) :
    xs.flatMap out = (xs.filter test).flatMap out := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases read : test a
    · simp [read,absent a read,ih]
    · simp [read,ih]

/-- Candidate selection keeps the original row indices and order. The
recursive answers still come from the entire original language. -/
theorem stepsAt_select (env : RelationEnv) (l : LanguageDef.Source) (fuel : Nat)
    (t : Pattern) (candidate : RewriteRule → Bool)
    (keeps : ∀ r b, b ∈ matchRule r t → candidate r = true) :
    stepsAt env l (fuel+1) t =
      (l.rewrites.zipIdx.filter (fun row => candidate row.1)).flatMap
        (fun row => rowAnswers env l (stepsAt env l fuel) t row.2 row.1) := by
  let answer := fun (row : RewriteRule × Nat) => rowAnswers env l (stepsAt env l fuel) t row.2 row.1
  have indices : l.rewrites.zipIdx.map Prod.snd = List.range l.rewrites.length := by
    rw [List.zipIdx_map_snd,List.range_eq_range']
  have indexed : stepsAt env l (fuel+1) t = l.rewrites.zipIdx.flatMap answer := by
    simp only [stepsAt,←indices,List.flatMap_map]
    apply List.flatMap_congr
    rintro ⟨row,i⟩ member
    rw [List.mk_mem_zipIdx_iff_getElem?.mp member]
    rfl
  rw [indexed,flatMap_kept _ _ answer]
  rintro ⟨r,i⟩ dropped
  have absent : matchRule r t = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun b hb => ?_
    simp [keeps r b hb] at dropped
  simp [answer,rowAnswers,absent]

def namedReceipt (l : LanguageDef.Source) (visible : String → Option String) (e : Witness × Pattern) :
    Option String × (List Witness × Pattern) :=
  let n := match e.1 with
    | .rule i _ _ => (l.rewrites[i]?).bind (fun r => visible r.name)
    | _ => none
  (n,Installation.childReceipt e)

theorem named_row (l : LanguageDef.Source) (visible : String → Option String)
    (env : RelationEnv) (call : Pattern → List (Witness × Pattern)) (t : Pattern)
    {i : Nat} {r : RewriteRule} (found : l.rewrites[i]? = some r) :
    (rowAnswers env l call t i r).map (namedReceipt l visible) =
      (rowAnswers env l call t i r).map (fun e => (visible r.name,Installation.childReceipt e)) := by
  apply List.map_congr_left
  intro e member
  unfold rowAnswers at member
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp member
  obtain ⟨entry,_,matched⟩ := List.mem_filterMap.mp h
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp matched
  simp [namedReceipt,found]

theorem arm_rule {r : RewriteRule} {a : Arm} (read : arm? r = some a) : a.rule = r := by
  cases req : requests? r with
  | none =>
    have attached := Option.attach_eq_none_iff.mpr req
    simp [arm?,attached] at read
  | some qs =>
    have attached := Option.attach_eq_some (requests? r) ⟨qs,req⟩
    unfold arm? at read
    simp only [attached,bind,Option.bind] at read
    split at read
    · split at read
      · cases read; rfl
      · contradiction
    · contradiction

private theorem row_fire {r : RewriteRule} {a : Arm} (read : arm? r = some a)
    (env : RelationEnv) (l : LanguageDef.Source) (call : Pattern → List (Witness × Pattern)) (t : Pattern) (i : Nat) :
    rowAnswers env l call t i r = (Clause.mk a.rule a.qs).fire i call t := by
  rw [←arm_rule read]
  unfold rowAnswers Clause.fire
  apply List.flatMap_congr
  intro b _
  have same := EvaluationPremiseMachine.resume_eq l env (captureSites a.rule) call a.qs b
  rw [(EvaluationPremiseMachine.request_fields a.requests).1] at same
  rw [same]

private theorem below_object {sig s t u} (obj : Object sig s t) (below : Below u t) :
    ∃ r, Object sig r u := by
  induction below generalizing s with
  | single edge =>
    obtain ⟨h,xs,rfl,mem⟩ := edge
    cases obj with
    | app _ typed => exact child_typed typed mem
  | tail _ edge ih =>
    obtain ⟨h,xs,rfl,mem⟩ := edge
    cases obj with
    | app _ typed =>
      obtain ⟨r,inner⟩ := child_typed typed mem
      exact ih inner

private theorem resume_inputs {left right : Pattern → List (Witness × Pattern)} {initial : Bindings}
    (qs : List Request) (b : Bindings) (extends_ : BindingsExtends initial b)
    (agrees : ∀ b' : Bindings, BindingsExtends initial b' → ∀ q ∈ qs,
      left (applyBindings b' (.fvar q.input)) = right (applyBindings b' (.fvar q.input))) :
    resume left b qs = resume right b qs := by
  induction qs generalizing b with
  | nil => rfl
  | cons q qs ih =>
    have replies_eq : replies left b q = replies right b q := by
      unfold replies
      rw [agrees b extends_ q List.mem_cons_self]
    simp only [resume,replies_eq]
    apply List.flatMap_congr
    rintro ⟨w,env⟩ used
    have ext := next_extends used
    rw [ih env (fun x v h => ext x v (extends_ x v h))
      (fun b' sup p mem => agrees b' sup p (List.mem_cons_of_mem _ mem))]

private theorem guest_calls {p mode packet} (s : Installation.Installed p mode packet) (a : Arm)
    {t : Pattern} {sort : String} (typed : Object (ConstructorEquality.Wire.signature p.presentation) sort t)
    (fuel i : Nat) :
    let env := provider p.presentation s.service.links
    let code := Installation.combined p.presentation packet
    (Clause.mk a.rule a.qs).fire i (stepsAt env code fuel) t =
      (Clause.mk a.rule a.qs).fire i (stepsAt .empty p.presentation fuel) t := by
  intro env code
  unfold Clause.fire
  apply List.flatMap_congr
  intro b matched
  rw [resume_inputs (left := stepsAt env code fuel) (right := stepsAt .empty p.presentation fuel)
    a.qs b (fun _ _ h => h)]
  intro b' ext q needed
  have sourceMatch : b ∈ matchPattern a.rule.left t := by
    simpa only [matchRule_eq_matchPattern a.capture] using matched
  have same := MatchSpec.matchRel_correct_of_extends (MatchSpec.matchPattern_sound sourceMatch) a.firstOrder.isMatchCorrect ext
  have below := same ▸ a.proper b' needed
  obtain ⟨_,argument⟩ := below_object typed below
  change stepsAt env code fuel (lookupOrFvar b' q.input) =
    stepsAt .empty p.presentation fuel (lookupOrFvar b' q.input)
  rw [s.orderedChildren env fuel _ (Installation.typed_ground argument)]
  rw [← EvaluationPremiseMachine.runAt_eq _ env s.service.program.admitted,
    ← EvaluationPremiseMachine.runAt_eq _ .empty s.service.program.admitted]

/-- The wrapper has exactly the guest proof word at the typed root, even
when the compiled language supplies the recursive calls. -/
theorem paired_answers {p mode packet} (s : Installation.Installed p mode packet)
    {stage sort : String} {r w : RewriteRule} (checked : Installation.hit stage sort r w = true)
    (t k : Pattern) (typed : Object (ConstructorEquality.Wire.signature p.presentation) sort t)
    (fuel guest physical : Nat) :
    let env := provider p.presentation s.service.links
    let code := Installation.combined p.presentation packet
    (rowAnswers env code (stepsAt env code fuel) (.apply stage [t,k]) physical w).map Installation.childReceipt =
      (rowAnswers .empty p.presentation (stepsAt .empty p.presentation fuel) t guest r).map fun e =>
        ((Installation.childReceipt e).1,.apply (NativeTable.layout.eval sort) [e.2,k]) := by
  intro env code
  obtain ⟨a,b,c,src,dst,wrapper⟩ := Installation.hit_checked checked
  rw [row_fire dst,row_fire src,wrapper.ordered _ guest physical t k,guest_calls s a typed]

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference
