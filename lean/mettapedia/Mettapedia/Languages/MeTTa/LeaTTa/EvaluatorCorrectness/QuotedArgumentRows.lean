module

public import Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.RuntimeCorrectness

@[expose] public section

namespace Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.RuntimeCorrectness

open Metta Metta.Minimal

/-- Complete the middle argument's results in order using the observed quoted
head and the retention scope of the worker's seed. -/
def quotedEvalQuotedRows (seed : Bindings) (source : List Atom) (head tail : Atom)
    (results : List (Atom × Bindings)) : List (List Atom × Bindings) :=
  let scope := expectedApplicationRetentionScope seed source
  let rows := results.map fun out =>
    ([head, out.1], restrictBnd scope ((Bindings.merge seed out.2).head?.getD out.2))
  rows.map (completeQuotedTailArgument source tail)

theorem quotedEvalQuotedRows_mem_origin {seed : Bindings} {source : List Atom} {head tail : Atom}
    {results : List (Atom × Bindings)} {row : List Atom × Bindings}
    (member : row ∈ quotedEvalQuotedRows seed source head tail results) :
    ∃ out ∈ results,
      let scope := expectedApplicationRetentionScope seed source
      let retained := restrictBnd scope ((Bindings.merge seed out.2).head?.getD out.2)
      row = completeQuotedTailArgument source tail ([head, out.1], retained) := by
  obtain ⟨part, hpartial, rfl⟩ := List.mem_map.mp member
  obtain ⟨out, hout, rfl⟩ := List.mem_map.mp hpartial
  exact ⟨out, hout, rfl⟩

theorem quotedEvalQuotedRows_clean_origin {seed : Bindings} {source : List Atom} {head tail : Atom}
    {results : List (Atom × Bindings)} {row : List Atom × Bindings}
    (member : row ∈ quotedEvalQuotedRows seed source head tail results)
    (clean : (row.1.zip source).find?
      (fun p => (p.1 == emptyA || p.1.isError) && p.1 != p.2) = none) :
    ∃ out ∈ results,
      let scope := expectedApplicationRetentionScope seed source
      let retained := restrictBnd scope ((Bindings.merge seed out.2).head?.getD out.2)
      row = ([head, out.1, instantiate retained tail], retained) := by
  obtain ⟨out, hout, hrow⟩ := quotedEvalQuotedRows_mem_origin member
  let retained := restrictBnd (expectedApplicationRetentionScope seed source)
    ((Bindings.merge seed out.2).head?.getD out.2)
  have append := completeQuotedTailArgument_eq_append_of_completed_clean source tail
    ([head, out.1], retained) (hrow ▸ clean)
  exact ⟨out, hout, hrow.trans append⟩

theorem mettaEval_quotedEvalQuotedRows_fold_mem
    (env : MinEnv) (fuel : Nat) (st stArg : St) (op : String)
    (p atom templ : Atom) (argPairs : List (Atom × Bindings)) (result : Atom × Bindings)
    (hResultNotError : result.1.isError = false)
    (hArg : mettaEval env fuel st [] atom = (argPairs, stArg))
    (policy : RecursionNeutralApplicationPolicy env st.world op
      [p, atom, templ] [false, true, false] false)
    (hNotError : (Atom.expr [Atom.sym op, p, atom, templ]).isError = false)
    (hmem : result ∈ (mettaEval env (fuel + 1) st [] (Atom.expr [Atom.sym op, p, atom, templ])).1) :
    result ∈ ((quotedEvalQuotedRows [] [p, atom, templ] p templ argPairs).foldl
      (mettaEvalExprPartFoldStep env fuel ([p, atom, templ].flatMap Atom.vars)
        op [p, atom, templ] [] false) ([], stArg)).1 := by
  exact mettaEval_quoted_eval_quoted_mem_implies_partFold_mem env fuel st stArg op
    p atom templ argPairs result hResultNotError hArg policy hNotError hmem

end Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.RuntimeCorrectness
