module

public import Mettapedia.GSLT.Compilation.EvaluationStoredQueryRows

/-! # Ordered selection of live positive-relation witnesses -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredQuery
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.QueryOccurrences (Fact Call)
open Uniform.OrderedMatching (isData isDataList)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication (Store)

def Schema.raw (s : Schema) : RewriteRule := { name := "", typeContext := [], premises := [], left := s.lhs, right := s.rhs }
def body (r : RewriteRule) (qs : List Call) : Schema := ⟨r.left,r.right,qs⟩

def surviving {O : Type} [DecidableEq O] (fs : FactTable O) (st : Store O) (s : Schema) (subject : Pattern) :=
  (IndexedQueryWitnesses.outputs fs.facts s.raw s.calls subject).filter (fun row => fs.accepts st row.1)

theorem outputs_body (facts : List Fact) (r : RewriteRule) (qs : List Call) (subject : Pattern) :
    IndexedQueryWitnesses.outputs facts (body r qs).raw qs subject = IndexedQueryWitnesses.outputs facts r qs subject := rfl

theorem surviving_order {O : Type} [DecidableEq O] (fs : FactTable O) (st : Store O) (r : RewriteRule) (qs : List Call)
    (support : IndexedQueryWitnesses.Supported r qs) (s : Pattern) : IndexedQueryWitnesses.Ordered (surviving fs st (body r qs) s) :=
  (IndexedQueryWitnesses.ordered_outputs fs.facts r qs support s).filter _

theorem surviving_iff {O : Type} [DecidableEq O] (fs : FactTable O) (st : Store O)
    (data : ∀ f ∈ fs.facts, isDataList f.2 = true) {r : RewriteRule} {qs code} (support : IndexedQueryWitnesses.Supported r qs)
    (compiled : IndexedQueryCompiler.compile r.left r.right qs = some code) {s t : Pattern} (object : isData s = true) (ids : List Nat) :
    (ids,t) ∈ surviving fs st (body r qs) s ↔ IndexedQueryCompiler.Instance fs.facts r.left r.right qs ids s t ∧
      ∃ records, List.Forall₂ (fun i r => fs.entries[i]? = some r) ids records ∧
        ∀ x ∈ records, x.1 ∈ st.live ∧ st.label x.1 = factTree x.2 := by
  change _ ∈ (IndexedQueryWitnesses.outputs fs.facts r qs s).filter _ ↔ _
  rw [List.mem_filter,IndexedQueryWitnesses.outputs_iff data support compiled object ids,accepts_iff]

/-- Selection under a complete live table retains every occurrence and its
original position, including repeated use in the same witness. -/
theorem full_table {O : Type} [DecidableEq O] (fs : FactTable O) (st : Store O) (held : fs.Held st)
    (data : ∀ f ∈ fs.facts, isDataList f.2 = true) {r : RewriteRule} {qs code} (support : IndexedQueryWitnesses.Supported r qs)
    (compiled : IndexedQueryCompiler.compile r.left r.right qs = some code) {s : Pattern} (object : isData s = true) :
    surviving fs st (body r qs) s = IndexedQueryWitnesses.outputs fs.facts r qs s := by
  apply List.filter_eq_self.mpr
  intro pair mem
  obtain ⟨ids,t⟩ := pair
  have instance_ := (IndexedQueryWitnesses.outputs_iff data support compiled object ids).mp mem
  obtain ⟨w,_,_,selection⟩ := instance_
  have collect : ∀ {qs ids}, IndexedQueryInstances.Selects fs.facts w qs ids →
      ∃ records, fs.atIndices ids = some records ∧ ∀ x ∈ records, x ∈ fs.entries := by
    intro calls indices sel
    induction sel with
    | nil => exact ⟨[],rfl,by simp⟩
    | @cons q i tail js fact rest ih =>
      obtain ⟨records,read,valid⟩ := ih
      change (fs.entries.map Prod.snd)[i]? = _ at fact
      simp only [List.getElem?_map,Option.map_eq_some_iff] at fact
      obtain ⟨entry,at_,_⟩ := fact
      refine ⟨entry :: records,?_,?_⟩
      · change (i::js).mapM (fun j => fs.entries[j]?) = _
        rw [List.mapM_cons,at_]; change (fs.atIndices js).bind _ = _; rw [read]; rfl
      · intro x inside
        rcases List.mem_cons.mp inside with eq | later
        · exact eq ▸ List.mem_iff_getElem?.mpr ⟨i,at_⟩
        · exact valid _ later
  obtain ⟨records,at_,valid⟩ := collect selection
  simp only [FactTable.accepts,at_,Option.any_some,List.all_eq_true]
  exact fun x mem => held x (valid x mem)

@[simp] theorem empty_calls (facts : List Fact) (lhs rhs s : Pattern) :
    IndexedQueryWitnesses.outputs facts (Schema.mk lhs rhs []).raw [] s =
      (EvaluationStoredEquation.instances lhs rhs s).map (fun pair => ([],pair.2)) := by
  simp [IndexedQueryWitnesses.outputs,EvaluationStoredEquation.instances,Control.QueryOccurrences.derive,
    Schema.raw,List.map_map,Function.comp_def]
  generalize Match.matchPattern lhs s = bs
  induction bs with
  | nil => rfl
  | cons h t ih => simp [ih]

#print axioms surviving_iff
#print axioms full_table
end Mettapedia.GSLT.Compilation.EvaluationStoredQuery
