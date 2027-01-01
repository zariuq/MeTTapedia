module

public import Mettapedia.GSLT.Compilation.EvaluationSourceTraversal
public import Mettapedia.GSLT.Compilation.EvaluationApplications

/-! # Exact raw contraction rows from a source presentation

At a constructor-headed left side the grammar determines a result sort that
must occur among the source rule's candidate sorts. Erasing duplicate sorts
installs one wrapper at that sort. Duplicate guest rules remain distinct
occurrences, in source order. The proof also excludes outgoing final rows.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (binderFree binderFreeList)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (leftByCapture_of_binderFree readsByCapture)
open Control.AuthoredEvaluation (Spec Machine)
open Administration (ControlShape possibleHead rawRows operationalRow)

private theorem control_head (n : Layout) (s : Spec) (g : GrammarRule) (ps : List OperandSlot)
    {r : RewriteRule} (member : r ∈ controlRules n s g ps) :
    ∃ a xs, r.left = .apply (n.eval a) xs ∨ r.left = .apply (n.ret a) xs := by
  let rs := controlRules n s g ps
  have split : rs = rs.take 1 ++ rs.tail := by cases rs <;> rfl
  change r ∈ rs at member
  rw [split,List.mem_append] at member
  rcases member with head | tail
  · obtain ⟨entry,at_,args,k,lhs,_⟩ := source_entry (n := n) s g ps
    rw [at_,List.mem_singleton] at head
    exact ⟨_,_,Or.inl (head ▸ lhs)⟩
  · obtain ⟨ty,x,j,ks,lhs⟩ := source_resumes s g ps tail
    exact ⟨_,_,Or.inr lhs⟩

private theorem headers_ne (n : Layout) (p q a b : String) (different : (p ++ a).toList.head? ≠ (q ++ b).toList.head?) :
    n.stem ++ p ++ a ≠ n.stem ++ q ++ b := by
  intro eq
  have e := (String.append_right_inj n.stem).mp (by simpa only [String.append_assoc] using eq)
  exact different (congrArg (fun s : String => s.toList.head?) e)

theorem finished_checked {l : LanguageDef.Source} {s : Spec} {c : Code} (em : emitFor l s false = .ok c) (root : String) :
    RootExecution.finishedChecked (layout l) {l with «rewrites» := rawRows c} root = true := by
  let n := layout l
  have ev (t : String) : n.eval t ≠ n.done_ root := headers_ne n _ _ _ _ (by simp)
  have ret (t : String) : n.ret t ≠ n.done_ root := headers_ne n _ _ _ _ (by simp)
  have red (t : String) : n.reduce t ≠ n.done_ root := headers_ne n _ _ _ _ (by simp)
  apply List.all_eq_true.mpr
  intro r inside
  change r ∈ rawRows c at inside
  rw [emitted_rows em] at inside
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at inside
  change (!possibleHead (n.done_ root) r.left) = true
  rcases inside with (part | halt) | wrap
  · obtain ⟨g,_,one⟩ := List.mem_flatMap.mp part
    obtain ⟨a,xs,left | left⟩ := control_head n s g (slots s g) one
    · simp [left,possibleHead,ev]
    · simp [left,possibleHead,ret]
  · obtain ⟨ty,_,rfl⟩ := List.mem_map.mp halt
    simp [haltRule,controlRule,possibleHead,ret,n]
  · obtain ⟨⟨row,i⟩,_,one⟩ := List.mem_flatMap.mp wrap
    obtain ⟨ty,_,rfl⟩ := List.mem_map.mp one
    simp [contractionRule,wrapRule,possibleHead,red,n]

private theorem filter_wrapped_types (n : Layout) (r : RewriteRule) (index : Nat) (sort head : String)
    (tys : List TypeExpr) :
    let wrap := fun t => contractionRule n r index t (n.wrapperName r)
    (((tys.filterMap (fun | .base t => some t | _ => none)).map wrap).filter
      (fun row => (ControlShape.first (n.reduce sort) head).admits row.left)) =
      tys.flatMap (fun ty => if ty = .base sort ∧ possibleHead head r.left = true then [wrap sort] else []) := by
  dsimp only
  induction tys with
  | nil => rfl
  | cons ty ts ih =>
    cases ty with
    | base t =>
      by_cases equal : t = sort <;> cases hit : possibleHead head r.left <;>
        simp [ControlShape.admits,contractionRule,wrapRule,Layout.reduce,equal,hit] at ih ⊢ <;> assumption
    | arrow | multiBinder | collection => simpa using ih

private def Headed (l : LanguageDef.Source) := ∀ r ∈ l.rewrites, ∃ h args, r.left = .apply h args

private theorem sort_mem {l : LanguageDef.Source} (heads : Headed l) {g : GrammarRule} (inLang : g ∈ l.terms)
    {r : RewriteRule} (inRules : r ∈ l.rewrites) (matchHead : possibleHead g.label r.left = true) :
    .base g.category ∈ Uniform.WellFormedCheck.ruleSorts l r := by
  obtain ⟨h,args,lhs⟩ := heads r inRules
  have same : h = g.label := by simpa [possibleHead,lhs] using matchHead
  simp only [Uniform.WellFormedCheck.ruleSorts,List.mem_eraseDups,List.mem_append]
  left
  rw [lhs,same]
  change _ ∈ l.terms.filterMap _
  exact List.mem_filterMap.mpr ⟨g,inLang,by simp⟩

private theorem wrapped_at {n : Layout} {l : LanguageDef.Source} (heads : Headed l) {g : GrammarRule} (inLang : g ∈ l.terms)
    (r : RewriteRule) (mem : r ∈ l.rewrites) (index : Nat) :
    (wrappers n l (r,index)).filter (fun row => (ControlShape.first (n.reduce g.category) g.label).admits row.left) =
      if possibleHead g.label r.left then [contractionRule n r index g.category (n.wrapperName r)] else [] := by
  refine (filter_wrapped_types n r index g.category g.label (Uniform.WellFormedCheck.ruleSorts l r)).trans ?_
  cases hit : possibleHead g.label r.left with
  | false => simp
  | true =>
    simp only [and_true,↓reduceIte]
    apply flat_at
    · exact LanguageDef.LanguageSortInference.nodup_eraseDups _
    · exact sort_mem heads inLang mem hit

private theorem flat_filter {α β} (xs : List α) (test : α → Bool) (out : α → β) :
    xs.flatMap (fun x => if test x then [out x] else []) = (xs.filter test).map out := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp [h,ih]

theorem contraction_candidates {l : LanguageDef.Source} {s : Spec} {c : Code} (em : emitFor l s false = .ok c)
    (heads : ∀ r ∈ l.rewrites, ∃ h args, r.left = .apply h args) {g : GrammarRule} (inLang : g ∈ l.terms) :
    let n := layout l
    (rawRows c).filter (fun r => (ControlShape.first (n.reduce g.category) g.label).admits r.left) =
      ((l.rewrites.zipIdx.filter (fun ri => possibleHead g.label ri.1.left)).map
        (fun ri => contractionRule n ri.1 ri.2 g.category (n.wrapperName ri.1))) := by
  let n := layout l
  let test := fun r : RewriteRule => (ControlShape.first (n.reduce g.category) g.label).admits r.left
  have ev (ty : String) : n.eval ty ≠ n.reduce g.category := headers_ne n _ _ _ _ (by simp)
  have ret (ty : String) : n.ret ty ≠ n.reduce g.category := headers_ne n _ _ _ _ (by simp)
  have admin : (l.terms.flatMap (fun x => controlRules n s x (slots s x))).filter test = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r inside
    obtain ⟨x,_,part⟩ := List.mem_flatMap.mp inside
    obtain ⟨ty,xs,h | h⟩ := control_head n s x (slots s x) part
    all_goals
      change ¬(ControlShape.first (n.reduce g.category) g.label).admits r.left = true
      rw [h]
      cases xs with
      | nil => simp [ControlShape.admits]
      | cons a rest =>
        cases rest with
        | nil => simp [ControlShape.admits]
        | cons b tail => cases tail <;> simp [ControlShape.admits,ev,ret]
  have halted : (l.typeNames.map (haltRule n)).filter test = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r inside
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp inside
    simp [test,haltRule,controlRule,ControlShape.admits,ret]
  dsimp only
  rw [emitted_rows em]
  change ([] ++ ((l.terms.flatMap (fun x => controlRules n s x (slots s x))) ++ l.typeNames.map (haltRule n) ++
    l.rewrites.zipIdx.flatMap (wrappers n l))).filter test = _
  rw [List.nil_append,List.filter_append,List.filter_append,admin,halted,List.nil_append,List.nil_append,List.filter_flatMap]
  refine Eq.trans (List.flatMap_congr (fun ri inside => ?_)) (flat_filter l.rewrites.zipIdx _ _)
  exact wrapped_at heads inLang ri.1 (List.fst_mem_of_mem_zipIdx inside) ri.2

/-- Source syntax for ordinary heterogeneous operands and direct, directional
contractions. This literal inventory concerns constructor terms with no
pending formal applications. The higher-order reader resolves those before
it presents a tree to a consumer of this fragment. -/
structure OrdinarySource (l : LanguageDef.Source) : Prop where
  ordinary : ∀ g ∈ l.terms, SortedExecution.ordinaryParams g = true ∧ LanguageDef.WellSorted.usesBareCollection? g = false
  headed : ∀ r ∈ l.rewrites, ∃ g ∈ l.terms, ∃ args, r.left = .apply g.label args
  direct : ∀ r ∈ l.rewrites, r.premises = [] ∧ r.bindings = none ∧ binderFree r.left = true
  scopes : ResolvedSource l

private theorem readable (n : Layout) (r : RewriteRule) (i : Nat) (sort : String)
    (prem : r.premises = []) (plain : r.bindings = none) (free : binderFree r.left = true) :
    ScopedContraction.reads n r i sort = true := by
  have capture (q : RewriteRule) (h : q.bindings = none) (p : q.premises = []) (f : binderFree q.left = true) :
      (Uniform.StepPremises.captureCompatible q && readsByCapture q) = true := by
    simp [Uniform.StepPremises.captureCompatible,Uniform.DirectLeftMatching.admits,readsByCapture,h,leftByCapture_of_binderFree h f,
      Mettapedia.OSLF.MeTTaIL.ReferenceStep.keepsCaptures_of_premiseFree p f]
  let q := contractionRule n r i sort (n.wrapperName r)
  have noBind : q.bindings = none := by simp [q,contractionRule,wrapRule,plain]
  have noLambda : binderFree q.left = true := by simp [q,contractionRule,wrapRule,binderFree,binderFreeList,free]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨List.isEmpty_iff.mpr prem,capture r plain prem free⟩,
    capture q noBind prem noLambda⟩

private theorem table {l : LanguageDef.Source} {s : Spec} {c : Code} (em : emitFor l s false = .ok c)
    (src : OrdinarySource l) {g : GrammarRule} (inLang : g ∈ l.terms) :
    ScopedContraction.table (layout l) l {l with «rewrites» := rawRows c} g.category g.label = true := by
  let n := layout l
  let eligible := l.rewrites.zipIdx.filter (fun ri => possibleHead g.label ri.1.left)
  let wrap := fun ri : RewriteRule × Nat => contractionRule n ri.1 ri.2 g.category (n.wrapperName ri.1)
  change (eligible.all (fun e => ScopedContraction.reads n e.1 e.2 g.category) &&
    ((rawRows c).filter (fun r => (ControlShape.first (n.reduce g.category) g.label).admits r.left)).map operationalRow ==
    eligible.map (fun p => operationalRow (wrap p))) = true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro ri h
    obtain ⟨emp,no,free⟩ := src.direct ri.1 (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp h).1)
    exact readable n ri.1 ri.2 g.category emp no free
  · have candidates := contraction_candidates em (fun r mem => by
      obtain ⟨g,_,args,head⟩ := src.headed r mem
      exact ⟨g.label,args,head⟩) inLang
    change (((rawRows c).filter _).map operationalRow == _) = true
    dsimp only at candidates
    rw [candidates]
    simp [eligible,wrap,List.map_map,Function.comp_def,n]

/-- Every actual pre-reader rule table of this source class passes the full
mixed-sort evaluator check at a declared root sort. No target test or
simulation is a hypothesis. -/
theorem raw_checks {m : Machine} (src : OrdinarySource m.language) {c : Code} (em : emit m = .ok c)
    (root : String) (decl : root ∈ m.language.typeNames) :
    SortedExecution.check m c.layout {m.language with «rewrites» := rawRows c} root = true := by
  have direct : emitFor m.language m.spec false = .ok c := em
  rw [(Administration.emitted_rows_for direct).1]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,halt_checked direct m.admitted.valid decl⟩,finished_checked direct root⟩
  intro g inside
  obtain ⟨params,ordinary⟩ := src.ordinary g inside
  have walk := traversal_checked em inside
  have roots := table direct src inside
  by_cases val : g.label ∈ m.spec.values <;> simp [SortedExecution.rowCheck,ordinary,params,walk,roots,val]

private theorem all_base_slots {m : Machine} (src : OrdinarySource m.language) : BaseSlots m := by
  intro g member i strict
  unfold Control.AuthoredEvaluation.Spec.order at strict
  cases find : m.spec.orders.find? (fun row => row.head == g.label) with
  | none => simp [find] at strict
  | some order =>
    have inside : i ∈ order.positions := by simpa [find] using strict
    have right : (order.head == g.label) = true := List.find?_some
      (p := fun r : Control.AuthoredEvaluation.Order => r.head == g.label) find
    obtain ⟨g',other,name,p,atPos,_⟩ := m.admitted.strategy.slots order (List.mem_of_find?_eq_some find) i inside
    have same := List.inj_on_of_nodup_map (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil m.language m.admitted.valid)
      other member (name.trans (eq_of_beq right))
    subst g'
    have field : g.params[i]? = some p := by simpa using atPos
    have ordinary := List.all_eq_true.mp (src.ordinary g member).1 p (List.mem_iff_getElem?.mpr ⟨i,field⟩)
    cases p with
    | simple x t =>
      cases t with
      | base ty => exact ⟨x,ty,field⟩
      | _ => contradiction
    | _ => contradiction

/-- Source-only existence as well as symbolic admission: base slots and
constructor-headed rules produce an evaluator passing the directory check. -/
theorem emits_checked {m : Machine} (src : OrdinarySource m.language)
    (root : String) (decl : root ∈ m.language.typeNames) :
    ∃ c, emit m = .ok c ∧ SortedExecution.check m c.layout {m.language with «rewrites» := rawRows c} root = true := by
  have located : LocatedRoots m := by
    intro r member
    obtain ⟨g,inTerms,args,h⟩ := src.headed r member
    refine ⟨g.category,Or.inl ?_⟩
    rw [h]
    change _ ∈ m.language.terms.filterMap _
    exact List.mem_filterMap.mpr ⟨g,inTerms,by simp⟩
  obtain ⟨c,em⟩ := (emission_coverage m).mpr ⟨all_base_slots src,located⟩
  exact ⟨c,em,raw_checks src em root decl⟩

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
