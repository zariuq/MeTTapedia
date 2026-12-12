module

public import Mettapedia.GSLT.Compilation.EvaluationStoredQuerySource

/-! # Removing one fact filters precisely the witnesses which read it -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredQuery
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.QueryOccurrences (Fact Call)
open Control.AuthoredEvaluation (Machine)
open Uniform.OrderedMatching (isData isDataList)
open EvaluationMetagraphValues (tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication (Store)

variable {O : Type} [DecidableEq O]

def erase (st : Store O) (which : O) : Store O := {st with live := st.live.erase which}

def avoids (fs : FactTable O) (which : O) (ids : List Nat) : Bool :=
  (fs.atIndices ids).any fun rs => rs.all fun r => r.1 != which

private theorem accepts_erase (fs : FactTable O) (st : Store O) (which : O) (ids : List Nat) :
    fs.accepts (erase st which) ids = (fs.accepts st ids && avoids fs which ids) := by
  apply Bool.eq_iff_iff.mpr
  unfold FactTable.accepts avoids
  cases entries : fs.atIndices ids with
  | none => simp
  | some rs =>
    simp only [Option.any_some,List.all_eq_true,liveRead_iff,Bool.and_eq_true,bne_iff_ne,erase,Finset.mem_erase, factRead]
    constructor
    · intro h
      exact ⟨fun x mem => ⟨(h x mem).1.2,(h x mem).2⟩,fun x mem => (h x mem).1.1⟩
    · rintro ⟨good,untouched⟩ x mem
      exact ⟨⟨untouched x mem,(good x mem).1⟩,(good x mem).2⟩

/-- Answers not using the removed occurrence retain both their original
indices and their order. The other physical copy of an equal tuple can
therefore continue to produce its own witnesses. -/
theorem surviving_erase (fs : FactTable O) (st : Store O) (which : O) (schema : Schema) (s : Pattern) :
    surviving fs (erase st which) schema s =
      (surviving fs st schema s).filter (fun entry => avoids fs which entry.1) := by
  simp [surviving,List.filter_filter,accepts_erase,Bool.and_comm]

/-- At commit, the live reads are revalidated. An absent fact cannot be
substituted by a different occurrence producing the same endpoint. -/
theorem stale_fact {m : Machine} (tables : Tables O m.language) (st : Store O) (o : O) (s : Pattern)
    (i : Fin m.language.rewrites.length) {qs program} (support : IndexedQueryWitnesses.Supported m.language.rewrites[i] qs)
    (compiled : IndexedQueryCompiler.compile m.language.rewrites[i].left m.language.rewrites[i].right qs = some program)
    (data : ∀ f ∈ tables.facts.facts, isDataList f.2 = true) (admission : eligible tables st o s = true)
    (r : Receipt O) (can) {x : O × Fact} (selected : x ∈ r.reads)
    (missing : x.1 ∉ st.live ∨ st.label x.1 ≠ factTree x.2) : commit? m tables st o s i r can = none := by
  cases step : commit? m tables st o s i r can with
  | none => rfl
  | some out =>
    obtain ⟨u,_,_⟩ := (commit_iff tables st o s i support compiled data admission r can out).mp step
    obtain ⟨_,_,_,_,_,_,_,active,_⟩ := u.geometry admission
    have access := (liveRead_iff ..).mp (active (factRead x) (List.mem_cons_of_mem _ (List.mem_map_of_mem selected)))
    exact (missing.elim (fun h => h access.1) (fun h => h access.2)).elim

#print axioms surviving_erase
#print axioms stale_fact
end Mettapedia.GSLT.Compilation.EvaluationStoredQuery
