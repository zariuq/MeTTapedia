module

public import Mettapedia.GSLT.Compilation.IndexedQueryCompiler
public import Mathlib.Data.List.Sort

/-! # Exact ordered query witnesses for first-order root firings

Within a source rule, row identity determines the ordered list, even when
several witnesses have the same visible endpoint. A complete table sorted
by the ordinal sequence therefore reconstructs the source's occurrence
word. The final result uses the actual Transform read-rule firing relation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.IndexedQueryWitnesses
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection (FirstOrder)
open Mettapedia.OSLF.Framework.GeneralCanonicalAgreement (matchPattern_length_le_one)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.Framework.PredFiniteSufficient
open Mettapedia.GSLT.Control.QueryOccurrences
open Mettapedia.GSLT.Compilation.Uniform.OrderedMatching
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations RelationStep)
open IndexedQueryCompiler (Code Instance)

private theorem list_shape (xs : List Pattern) (h : ∀ x ∈ xs, ordered x = true ∧ restNames x = [] ∧
    names x = freeVars x ∧ binderFree x = true) :
    orderedList xs = true ∧ restNamesList xs = [] ∧ namesList xs = xs.flatMap freeVars ∧ binderFreeList xs = true := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨o,r,n,f⟩ := h a List.mem_cons_self
    obtain ⟨os,rs,ns,fs⟩ := ih (fun x mem => h x (List.mem_cons_of_mem _ mem))
    simp [orderedList,restNamesList,namesList,binderFreeList,o,r,n,f,os,rs,ns,fs]

private theorem shape {p : Pattern} (s : FirstOrder p) :
    ordered p = true ∧ restNames p = [] ∧ names p = freeVars p ∧ binderFree p = true := by
  induction s with
  | metavariable x => simp [ordered,restNames,names,freeVars,binderFree]
  | constructor head args children ih => simpa only [ordered,restNames,names,freeVars,binderFree] using list_shape _ ih

structure Supported (r : RewriteRule) (qs : List Call) : Prop where
  left : FirstOrder r.left
  right : FirstOrder r.right
  inputs : ∀ q ∈ qs, ∀ p ∈ q.2, FirstOrder p
  premises : r.premises = qs.map fun q => .relationQuery q.1 q.2
  undeclared : r.bindings = none
  external_ : ∀ q ∈ qs, q.1 ≠ "eq"

def alternatives (facts : List Fact) (r : RewriteRule) (qs : List Call) (ordinal : Nat) (s : Pattern) :
    List (List Nat × Witness × Pattern) :=
  (matchPattern r.left s).flatMap fun b => (derive facts qs b).map fun e =>
    (e.indices,.rule ordinal b e.witnesses,applyBindings e.final r.right)

def outputs (facts : List Fact) (r : RewriteRule) (qs : List Call) (s : Pattern) : List (List Nat × Pattern) :=
  (matchPattern r.left s).flatMap fun b => (derive facts qs b).map fun e => (e.indices,applyBindings e.final r.right)

/-- A supported rule binds its metavariables outside every binder: its left side and its query arguments are
first order. -/
private theorem sites_binderFree {r : RewriteRule} {qs : List Call} (support : Supported r qs) :
    binderFree (captureSites r) = true := by
  rw [captureSites, support.premises, captureSitesOf_queries]
  apply binderFreeList_of_mem
  intro pattern member
  simp only [List.mem_cons, List.mem_flatMap] at member
  rcases member with rfl | ⟨query, inQueries, inArguments⟩
  · exact (shape support.left).2.2.2
  · exact (shape (support.inputs query inQueries pattern inArguments)).2.2.2

theorem erase_rule (lang : LanguageDef.Source) (facts : List Fact) (r : RewriteRule) (qs : List Call)
    (support : Supported r qs) (ordinal : Nat) (s : Pattern) (fuel : Nat) :
    (alternatives facts r qs ordinal s).map Prod.snd =
      (matchRule r s).flatMap fun b =>
        (premisesAtUsing (provider facts) lang (stepsAt (provider facts) lang fuel) (captureSites r) b r.premises).filterMap
          fun witness => (ruleReduct? r witness.2).map fun out => (.rule ordinal b witness.1,out) := by
  rw [matchRule_eq_matchPattern (leftByCapture_of_binderFree support.undeclared (shape support.left).2.2.2)]
  simp only [alternatives,List.map_flatMap,support.premises]
  apply List.flatMap_congr
  intro b mem
  rw [← derive_exact lang facts qs b support.external_]
  simp [List.filterMap_map,List.map_map,Function.comp_def,Evidence.erase,
    ruleReduct?_of_undeclared support.undeclared (keepsCaptures_of_binderFree (sites_binderFree support) _),
    applyBindingsScoped_zero_of_binderFree _ _ _ (shape support.right).2.2.2]

theorem outputs_iff {facts : List Fact} (data : ∀ f ∈ facts, isDataList f.2 = true)
    {r : RewriteRule} {qs code} (support : Supported r qs) (ok : IndexedQueryCompiler.compile r.left r.right qs = some code)
    {s t : Pattern} (object : isData s = true) (ids : List Nat) :
    (ids,t) ∈ outputs facts r qs s ↔ Instance facts r.left r.right qs ids s t := by
  have queryShapes (q) (mem : q ∈ qs) := list_shape q.2 (fun p part => shape (support.inputs q mem p part))
  have ls := shape support.left
  have rs := shape support.right
  constructor
  · intro mem
    obtain ⟨b,matched,rest⟩ := List.mem_flatMap.mp mem
    obtain ⟨e,derived,same⟩ := List.mem_map.mp rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have grow : BindingsExtends b e.final := IndexedQueryInstances.extends_seed derived
    exact ⟨e.final,match_exact _ ls.1 object (matchPattern_sound matched) grow,rfl,
      IndexedQueryInstances.selected_by_source data qs (fun q h => (queryShapes q h).1) derived (extends_refl _)⟩
  · rintro ⟨w,rfl,rfl,selected⟩
    obtain ⟨b,matched,valued⟩ := match_complete w r.left ls.1 (by simp [Settled,ls.2.1])
    have covered := (match_binds r.left ls.1 matched).1
    obtain ⟨e,derived,keys,eVal,eCov⟩ := IndexedQueryInstances.source_of_selection selected
      (fun q h => ⟨(queryShapes q h).1,(queryShapes q h).2.1⟩) valued covered
    refine List.mem_flatMap.mpr ⟨b,matchPattern_iff_matchRel.mpr matched,List.mem_map.mpr ⟨e,derived,Prod.ext keys ?_⟩⟩
    apply instance_agree _ rs.1
    intro n here
    apply lookup_of_valued eVal eCov
    rw [rs.2.2.1] at here
    have coveredVars := IndexedQueryCompiler.range_restricted ok n here
    rcases List.mem_append.mp coveredVars with left | premise
    · exact List.mem_append_left _ (ls.2.2.1 ▸ left)
    · obtain ⟨q,hq,hn⟩ := List.mem_flatMap.mp premise
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hq,(queryShapes q hq).2.2.1 ▸ hn⟩)

abbrev Ordered (rows : List (List Nat × Pattern)) := rows.Pairwise (fun a b => List.Lex (· < ·) a.1 b.1)

theorem ordered_outputs (facts : List Fact) (r : RewriteRule) (qs : List Call) (support : Supported r qs) (s : Pattern) :
    Ordered (outputs facts r qs s) := by
  have small := matchPattern_length_le_one support.left s
  unfold outputs
  generalize matched : matchPattern r.left s = bs at small ⊢
  cases bs with
  | nil => exact .nil
  | cons b rest =>
    cases rest with
    | nil =>
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact List.pairwise_map.mpr (evidence_order facts qs b support.inputs)
    | cons => simp at small

/-- Equality of an output word with the mathematical source word has two
independent tests: the replay order, and exactly the tagged edges the
emitted rule can fire into the store. Dropping the tags before replay
would lose the multiplicity guarantee. -/
theorem replay_iff {facts : List Fact} (data : ∀ f ∈ facts, isDataList f.2 = true)
    {r : RewriteRule} {qs code} (supported : Supported r qs)
    (compiled : IndexedQueryCompiler.compile r.left r.right qs = some code)
    (R : Relations) (ordinal : Nat) (origin : Expr) (source : Pattern) (object : isData source = true)
    (rows : List (List Nat × Pattern)) :
    rows = outputs facts r qs source ↔ Ordered rows ∧ ∀ x,
      x ∈ rows ↔ ∃ after, RelationStep R (IndexedFactFirings.emit ordinal code.origin code.input code.output code.reads)
        (IndexedFactFirings.bag origin (RootRewritesOnTheStep.encode source) facts) after ∧
        IndexedFactFirings.edge ordinal (IndexedFactFirings.rowList (x.1.map RootRewritesOnTheStep.numeral)) origin
          (RootRewritesOnTheStep.encode x.2) ∈ after := by
  have edges (x : List Nat × Pattern) := (outputs_iff (s := source) (t := x.2) data supported compiled object x.1).trans
    (IndexedQueryCompiler.fires_exact compiled R ordinal facts origin source x.2 x.1).symm
  constructor
  · rintro rfl
    exact ⟨ordered_outputs facts r qs supported source,edges⟩
  · rintro ⟨order,complete⟩
    let pred := fun a b : List Nat × Pattern => List.Lex (· < ·) a.1 b.1
    let : Std.Irrefl pred := ⟨fun x => lt_irrefl x.1⟩
    let : Std.Antisymm pred := ⟨fun a b ab ba => (List.lex_asymm (fun {x y : Nat} h => Nat.not_lt_of_ge (Nat.le_of_lt h)) (l₁ := a.1) (l₂ := b.1) ab ba).elim⟩
    exact @List.Pairwise.eq_of_mem_iff _ pred _ _ _ _ order (ordered_outputs facts r qs supported source)
      (fun x => (complete x).trans (edges x).symm)

/-- The order of physical store enumeration is immaterial. Identical
copies of the same tagged row are deduplicated before sorting by key. -/
def replay (rows : List (List Nat × Pattern)) := rows.dedup.mergeSort (fun a b => decide (a.1 ≤ b.1))

theorem replay_complete {facts : List Fact} (data : ∀ f ∈ facts, isDataList f.2 = true)
    {r : RewriteRule} {qs code} (supported : Supported r qs)
    (compiled : IndexedQueryCompiler.compile r.left r.right qs = some code)
    (R : Relations) (ordinal : Nat) (origin : Expr) (source : Pattern) (object : isData source = true)
    (rows : List (List Nat × Pattern))
    (complete : ∀ x, x ∈ rows ↔ ∃ after, RelationStep R (IndexedFactFirings.emit ordinal code.origin code.input code.output code.reads)
        (IndexedFactFirings.bag origin (RootRewritesOnTheStep.encode source) facts) after ∧
        IndexedFactFirings.edge ordinal (IndexedFactFirings.rowList (x.1.map RootRewritesOnTheStep.numeral)) origin
          (RootRewritesOnTheStep.encode x.2) ∈ after) :
    replay rows = outputs facts r qs source := by
  let src := outputs facts r qs source
  have law := replay_iff data supported compiled R ordinal origin source object
  have exact_ := ((law src).mp rfl).2
  have srcKeys : (src.map Prod.fst).SortedLT :=
    (List.pairwise_map.mpr (ordered_outputs facts r qs supported source)).sortedLT
  have perm : rows.dedup.Perm src := (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.Nodup.of_map _ srcKeys.nodup)).mpr
      (fun x => by rw [List.mem_dedup]; exact (complete x).trans (exact_ x).symm)
  have reordered : (replay rows).Perm src := (List.mergeSort_perm ..).trans perm
  have nodup := (reordered.map Prod.fst).nodup_iff.mpr srcKeys.nodup
  have weak : ((replay rows).map Prod.fst).SortedLE := by
    apply List.Pairwise.sortedLE
    rw [List.pairwise_map]
    let le := fun (a b : List Nat × Pattern) => decide (a.1 ≤ b.1)
    have sorted := List.pairwise_mergeSort (le := le)
      (fun a b c ab bc => decide_eq_true <| le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
      (fun a b => by simpa [le] using le_total a.1 b.1) rows.dedup
    exact sorted.imp (fun h => of_decide_eq_true h)
  apply (law _).mpr
  exact ⟨List.pairwise_map.mp (weak.sortedLT_of_nodup nodup).pairwise,
    fun x => (reordered.mem_iff).trans (exact_ x)⟩

/-- The first coordinate chooses a source rule. The remaining coordinates
select its successive premise witnesses. -/
def frontier (facts : List Fact) (lang : LanguageDef.Source) (calls : Nat → List Call) (s : Pattern) :
    List (List Nat × Witness × Pattern) :=
  (List.range lang.rewrites.length).flatMap fun i => match lang.rewrites[i]? with
    | none => []
    | some r => (alternatives facts r (calls i) i s).map fun entry => (i :: entry.1,entry.2)

theorem frontier_exact (facts : List Fact) (lang : LanguageDef.Source) (calls : Nat → List Call)
    (accepted : ∀ i r, lang.rewrites[i]? = some r → Supported r (calls i)) (s : Pattern) (n : Nat) :
    (frontier facts lang calls s).map Prod.snd = stepsAt (provider facts) lang (n+1) s := by
  simp only [frontier,List.map_flatMap,stepsAt]
  apply List.flatMap_congr
  intro i _
  cases found : lang.rewrites[i]? with
  | none => rfl
  | some r =>
    simp only [List.map_map,Function.comp_def]
    exact erase_rule lang facts r (calls i) (accepted i r found) i s n

/-- Recover one whole real source contraction frontier from complete physical
edge tables in arbitrary enumeration order, including repeated identical
physical copies. Clustering first by authored rule prevents table order from
changing the relative order of answers from different rules. -/
theorem materialized_steps (facts : List Fact) (lang : LanguageDef.Source) (calls : Nat → List Call) (s : Pattern)
    (data : ∀ f ∈ facts, isDataList f.2 = true) (object : isData s = true) (n : Nat)
    (R : Relations) (origin : Expr) (table : Nat → List (List Nat × Pattern))
    (qualified : ∀ i r, lang.rewrites[i]? = some r →
      Supported r (calls i) ∧ ∃ code, IndexedQueryCompiler.compile r.left r.right (calls i) = some code ∧
        ∀ x, x ∈ table i ↔ ∃ after, RelationStep R (IndexedFactFirings.emit i code.origin code.input code.output code.reads)
             (IndexedFactFirings.bag origin (RootRewritesOnTheStep.encode s) facts) after ∧
           IndexedFactFirings.edge i (IndexedFactFirings.rowList (x.1.map RootRewritesOnTheStep.numeral)) origin
             (RootRewritesOnTheStep.encode x.2) ∈ after) :
    (List.range lang.rewrites.length).flatMap (fun i => (replay (table i)).map Prod.snd) =
      (stepsAt (provider facts) lang (n+1) s).map Prod.snd := by
  rw [← frontier_exact facts lang calls (fun i r h => (qualified i r h).1) s n]
  simp only [frontier,List.map_flatMap,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro i hi
  let r := lang.rewrites[i]'(List.mem_range.mp hi)
  have atIndex : lang.rewrites[i]? = some r := List.getElem?_eq_getElem (List.mem_range.mp hi)
  obtain ⟨supported,code,compiled,complete⟩ := qualified i r atIndex
  rw [replay_complete data supported compiled R i origin s object _ complete]
  simp only [atIndex,alternatives,outputs,List.map_flatMap,List.map_map,Function.comp_def]

open Mettapedia.GSLT.Control.AuthoredEvaluation (Spec Machine AnswerDemand AnswerResult Report sourceNext sourceReport)
open Mettapedia.GSLT.Control.FairOccurrenceEnumeration (prefixAnswers status)

/-- Refocusing plugs each indexed contraction back into its original
context. A source contraction is still a single observed round. -/
def next (facts : List Fact) (lang : LanguageDef.Source) (spec : Spec) (calls : Nat → List Call) (s : Pattern) :
    List (List Nat × Pattern) := match spec.declaration.decompose () s with
    | .redex ctx redex => (frontier facts lang calls redex.val).map fun entry => (entry.1,ctx.plug entry.2.2)
    | _ => []

theorem next_exact (facts : List Fact) (lang : LanguageDef.Source) (spec : Spec) (calls : Nat → List Call)
    (accepted : ∀ i r, lang.rewrites[i]? = some r → Supported r (calls i)) (s : Pattern) :
    (next facts lang spec calls s).map Prod.snd = sourceNext (provider facts) lang spec s := by
  cases h : spec.declaration.decompose () s with
  | value | blocked => simp [next,sourceNext,h]
  | redex ctx redex =>
    simp only [next,sourceNext,h,← frontier_exact facts lang calls accepted redex.val 0,List.map_map,Function.comp_def]
    exact (List.map_map ..).symm

/-- On admitted presentations the indexed frontier and derived machine agree
on answer order and status for requests for the first k answers or all answers. -/
theorem answers (facts : List Fact) (m : Machine) (calls : Nat → List Call)
    (accepted : ∀ i r, m.language.rewrites[i]? = some r → Supported r (calls i))
    (q : AnswerDemand) (budget : Nat) (s : Pattern) :
    let step := fun t => (next facts m.language m.spec calls t).map Prod.snd
    m.askAnswers (provider facts) q Report.value? budget s =
      q.observe (prefixAnswers step (fun t => (sourceReport (provider facts) m.language m.spec t).bind Report.value?) [s] budget)
        (status step [s] budget) := by
  simpa only [next_exact facts m.language m.spec calls accepted] using
    Mettapedia.GSLT.Control.AuthoredEvaluation.askAnswers_source m (provider facts) q Report.value? budget s


/-- The conservative open-provider boundary: no matching source contraction
at this focus needs a query. An uninspected request cannot change this row. -/
def Independent (lang : LanguageDef.Source) (spec : Spec) (calls : Nat → List Call) (s : Pattern) : Prop :=
  match spec.declaration.decompose () s with
  | .redex _ p => ∀ i r, lang.rewrites[i]? = some r → calls i = [] ∨ matchPattern r.left p.val = []
  | _ => True

private theorem next_independent (first second : List Fact) (lang : LanguageDef.Source) (spec : Spec) (calls : Nat → List Call)
    (accepted : ∀ i r, lang.rewrites[i]? = some r → Supported r (calls i)) (s : Pattern)
    (closed : Independent lang spec calls s) :
    sourceNext (provider first) lang spec s = sourceNext (provider second) lang spec s := by
  rw [←next_exact first lang spec calls accepted,←next_exact second lang spec calls accepted]
  cases h : spec.declaration.decompose () s with
  | value | blocked => simp [next,h]
  | redex ctx p =>
    simp only [Independent,h] at closed
    suffices same : frontier first lang calls p.val = frontier second lang calls p.val by simp [next,h,same]
    apply List.flatMap_congr
    intro i mem
    cases atI : lang.rewrites[i]? with
    | none => rfl
    | some r =>
      rcases closed i r atI with empty | noMatch
      · simp [empty,alternatives,derive]
      · simp [noMatch,alternatives]

private theorem value_any_provider (first second : List Fact) (lang : LanguageDef.Source) (spec : Spec) (s : Pattern) :
    (sourceReport (provider first) lang spec s).bind Report.value? = (sourceReport (provider second) lang spec s).bind Report.value? := by
  cases h : spec.declaration.decompose () s with
  | value | blocked => simp [sourceReport,h]
  | redex ctx r =>
    cases a : (stepsAt (provider first) lang 1 r.val).isEmpty <;>
      cases b : (stepsAt (provider second) lang 1 r.val).isEmpty <;> simp [sourceReport,h,a,b,Report.value?]

open Mettapedia.GSLT.Control.FairOccurrenceEnumeration (layer batch prefix_succ)

/-- The publications up to and including the first potentially dependent
frontier are the same in every completion. The next frontier can depend
on the provider, so its publications cannot in general be issued yet. -/
theorem open_prefix (first second : List Fact) (lang : LanguageDef.Source) (spec : Spec) (calls : Nat → List Call)
    (accepted : ∀ i r, lang.rewrites[i]? = some r → Supported r (calls i)) (roots : List Pattern) (n : Nat)
    (before : ∀ j < n, ∀ s ∈ layer (sourceNext (provider first) lang spec) j roots, Independent lang spec calls s) :
    layer (sourceNext (provider first) lang spec) n roots = layer (sourceNext (provider second) lang spec) n roots ∧
    prefixAnswers (sourceNext (provider first) lang spec) (fun s => (sourceReport (provider first) lang spec s).bind Report.value?)
        roots (n+1) =
      prefixAnswers (sourceNext (provider second) lang spec) (fun s => (sourceReport (provider second) lang spec s).bind Report.value?)
        roots (n+1) := by
  have values := funext (value_any_provider first second lang spec)
  induction n with
  | zero =>
    exact ⟨rfl,by simp [prefixAnswers,batch,layer,values,List.range_succ]⟩
  | succ n ih =>
    obtain ⟨levels,prefixes⟩ := ih (fun j lt => before j (Nat.lt_succ_of_lt lt))
    have current : layer (sourceNext (provider first) lang spec) (n+1) roots =
        layer (sourceNext (provider second) lang spec) (n+1) roots := by
      simp only [layer,← levels]
      apply List.flatMap_congr
      intro x mem
      exact next_independent first second lang spec calls accepted x (before n (Nat.lt_succ_self n) x mem)
    refine ⟨current,?_⟩
    conv_lhs => rw [prefix_succ]
    conv_rhs => rw [prefix_succ]
    rw [prefixes]
    simp only [batch,current,values]

end Mettapedia.GSLT.Compilation.IndexedQueryWitnesses
