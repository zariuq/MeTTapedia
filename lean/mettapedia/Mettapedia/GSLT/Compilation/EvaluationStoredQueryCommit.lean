module

public import Mettapedia.GSLT.Compilation.EvaluationStoredQueryFiring
public import Mettapedia.GSLT.Compilation.EvaluationStoredQueryIssue

/-! # Named fact witnesses and actual addressed conditional firings -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredQuery
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.QueryOccurrences (Fact Call)
open Control.AuthoredEvaluation (Machine)
open Uniform.OrderedMatching (isData isDataList)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open EvaluationMetagraphValues (tree)
open Hosting.EvaluationContexts (licence)
open ClosedValues (ground)

variable {O : Type} [DecidableEq O]
def Receipt.inputs (r : Receipt O) : List (O × Tree) :=
  (r.declaration,tree r.schema.syntax) :: r.reads.map factRead
def Receipt.dest (r : Receipt O) : Address O := (r.subject,r.path)
def Receipt.write (r : Receipt O) : Write O := .put r.dest (tree r.answer)
def Receipt.plan (r : Receipt O) := prepare r.inputs r.dest (tree r.redex) (tree r.answer)
def Receipt.updated (r : Receipt O) (st : Store O) : Store O := {st with label := Function.update st.label r.subject (tree r.result)}

theorem exact_reads (r : Receipt O) :
    r.plan.event.selection.read = .site (r.declaration,[]) :: r.reads.map (fun x => .site (x.1,[])) := by
  change r.inputs.map slot = _
  simp [Receipt.inputs,slot,factRead,List.map_map,Function.comp_def]

/-- Compare the original whole subject and re-read all occurrences selected
by this receipt. The physical publication is the existing single-write
transaction. -/
def commit? (m : Machine) (tables : Tables O m.language) (st : Store O) (o : O) (s : Pattern)
    (i : Fin m.language.rewrites.length) (r : Receipt O) (can : Write O → Bool) : Option (Store O) :=
  if r ∈ issueOne m tables st o s i then stage can st [r.write] else none

omit [DecidableEq O] in
private theorem from_table {fs : FactTable O} {ids : List Nat} {records : List (O × Fact)} (g : List.Forall₂ (fun id r => fs.entries[id]? = some r) ids records) :
    ∀ x ∈ records, x ∈ fs.entries := by
  induction g with
  | nil => simp
  | cons h _ ih => intro x member; exact (List.mem_cons.mp member).elim (fun eq => eq ▸ List.mem_iff_getElem?.mpr ⟨_,h⟩) (ih x)

theorem Use.geometry {m : Machine} {tables : Tables O m.language} {st o s i qs r}
    (used : Use m tables st o s i qs r) (admission : eligible tables st o s = true) :
    r.subject = o ∧ r.declaration = tables.equations.occurrence i ∧ r.ordinal = i ∧
    st.label o = tree s ∧ r.subject ∈ st.live ∧
    RulePositions.probe (licence m.spec.declaration) (st.label r.subject) r.path = some (tree r.redex) ∧
    Edit (st.label r.subject) r.path (tree r.answer) (tree r.result) ∧
    (∀ x ∈ r.inputs, liveRead st x = true) ∧ (∀ x ∈ r.inputs, (x.1,[]) ≠ r.dest) := by
  obtain ⟨k,ctx,red,ids,rs,ans,rfl,_,held,_,registered,active,rfl⟩ := used
  obtain ⟨subject,whole,awayE,awayF⟩ := (eligible_iff ..).mp admission
  have edit := (PositionedEvaluation.shell m.spec.declaration ctx).put (tree red.1) (tree ans)
  rw [PositionedEvaluation.fill_shell,PositionedEvaluation.fill_shell,←whole] at edit
  refine ⟨rfl,rfl,rfl,whole,subject,whole ▸ EvaluationStoredEquation.probe_context m ctx red.1,edit,?_,?_⟩
  · intro x mem
    rcases List.mem_cons.mp mem with rfl | used_
    · exact held
    · obtain ⟨rec,inside,rfl⟩ := List.mem_map.mp used_
      exact (liveRead_iff ..).mpr (active _ inside)
  · intro x mem eq
    rcases List.mem_cons.mp mem with rfl | used_
    · exact awayE i (congrArg Prod.fst eq)
    · obtain ⟨rec,inside,rfl⟩ := List.mem_map.mp used_
      exact awayF (List.mem_map.mpr ⟨rec,from_table registered _ inside,congrArg Prod.fst eq⟩)

private theorem writes_exact {st : Store O} {r : Receipt O} (live : r.subject ∈ st.live)
    (edit : Edit (st.label r.subject) r.path (tree r.answer) (tree r.result)) (can : Write O → Bool) (out : Store O) :
    stage can st [r.write] = some out ↔ can r.write = true ∧ out = r.updated st := by
  have applied : apply? st r.write = some (r.updated st) := by
    simp [Receipt.write,Receipt.dest,apply?,live,(replace_exact ..).mpr edit,Receipt.updated]
  rw [stage,applied]
  cases right : can r.write <;> simp only [Bool.false_eq_true,ite_true,ite_false,reduceCtorEq,true_and,false_and,
    Option.bind_some,stage,Option.some.injEq]
  exact eq_comm

theorem commit_iff {m : Machine} (tables : Tables O m.language) (st : Store O) (o : O) (s : Pattern)
    (i : Fin m.language.rewrites.length) {qs program} (support : IndexedQueryWitnesses.Supported m.language.rewrites[i] qs)
    (compiled : IndexedQueryCompiler.compile m.language.rewrites[i].left m.language.rewrites[i].right qs = some program)
    (data : ∀ f ∈ tables.facts.facts, isDataList f.2 = true) (admission : eligible tables st o s = true)
    (r : Receipt O) (can : Write O → Bool) (out : Store O) :
    commit? m tables st o s i r can = some out ↔ Use m tables st o s i qs r ∧ can r.write = true ∧ out = r.updated st := by
  have exact_ := issued_iff m tables st o s i support compiled data admission r
  unfold commit?
  by_cases a : r ∈ issueOne m tables st o s i
  · have use := exact_.mp a
    obtain ⟨_,_,_,_,live,_,edit,_,_⟩ := use.geometry admission
    rw [ite_eq_left a,writes_exact live edit]
    exact (and_iff_right use).symm
  · rw [ite_eq_right a]
    constructor
    · intro h; cases h
    · intro h; exact (a (exact_.mpr h.1)).elim

theorem Use.fires {m : Machine} {tables : Tables O m.language} {st o s i qs r}
    (u : Use m tables st o s i qs r) (admission : eligible tables st o s = true)
    (k : EquationStore Tree) (consistent : ground.Models (a := ()) (b := ()) () k)
    (can : Write O → Bool) (allowed : can r.write = true) :
    Interchange.Ready ground (licence m.spec.declaration) k st r.plan ∧
    Fires (E := Extensions.identity.{0,0,0,0} ground)
      (.parts (licence m.spec.declaration) (code (r.inputs.map Prod.snd) (tree r.redex) (tree r.answer)))
      ground (Interchange.state () k st)
      (Interchange.state () (k ++ Interchange.contribution ground (licence m.spec.declaration) st r.plan.event) (r.updated st)) can := by
  obtain ⟨_,_,_,_,live,old,edit,facts,apart⟩ := u.geometry admission
  exact publish r.inputs st (licence m.spec.declaration) r.dest (tree r.redex) (tree r.answer) (tree r.result)
    k consistent live old facts apart edit can allowed

/-- At the required authority the executable commit has exactly the source
witnesses, and each carries its exact addressed Transform event. -/
theorem committed_firing_iff {m : Machine} (tables : Tables O m.language) (st : Store O) (o : O) (s : Pattern)
    (i : Fin m.language.rewrites.length) {qs program} (support : IndexedQueryWitnesses.Supported m.language.rewrites[i] qs)
    (compiled : IndexedQueryCompiler.compile m.language.rewrites[i].left m.language.rewrites[i].right qs = some program)
    (data : ∀ f ∈ tables.facts.facts, isDataList f.2 = true) (admission : eligible tables st o s = true)
    (r : Receipt O) (can : Write O → Bool) (allowed : can r.write = true)
    (k : EquationStore Tree) (consistent : ground.Models (a := ()) (b := ()) () k) :
    Use m tables st o s i qs r ↔
      commit? m tables st o s i r can = some (r.updated st) ∧ Interchange.Ready ground (licence m.spec.declaration) k st r.plan ∧
        Fires (E := Extensions.identity.{0,0,0,0} ground)
          (.parts (licence m.spec.declaration) (code (r.inputs.map Prod.snd) (tree r.redex) (tree r.answer)))
          ground (Interchange.state () k st)
          (Interchange.state () (k ++ Interchange.contribution ground (licence m.spec.declaration) st r.plan.event) (r.updated st)) can := by
  have exact_ := commit_iff tables st o s i support compiled data admission r can (r.updated st)
  constructor
  · intro u; exact ⟨exact_.mpr ⟨u,allowed,rfl⟩,u.fires admission k consistent can allowed⟩
  · exact fun h => (exact_.mp h.1).1

#print axioms committed_firing_iff
end Mettapedia.GSLT.Compilation.EvaluationStoredQuery
