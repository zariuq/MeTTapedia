import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.AddressTransport

/-!
Run the admitted open ledger experiment. The first ledger starts empty;
one branch adds the key and the other does not. Then ask which helpers
can jointly perform a comparison before and after a pair substitution.
-/

open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId Presentation
open Mettapedia.GSLT.Dynamics.IsolatedExecution
open Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas
open LedgerService PairKeyTransport
open LedgerPublication (checkpoint ask)

namespace LedgerDemo

def report (policy : LedgerPublication.Controller Unit) (steps : ℕ) (mayResume : Bool) :=
  let now := checkpoint policy (false,0) [] steps
  let view := ask policy (false,0) [] mayResume steps
  ((published now).map (fun w => (w.branch,w.intents)),view.occurrences.map (·.branch),
    view.resume?.isSome, now.search.frontier.isEmpty)

#eval report dfs 9 true
#eval report fifo 9 false
#eval (delivered dfs (checkpoint dfs (false,0) [] 9) 2).map (·.branch)
#eval report dfs 11 true

#guard (report dfs 9 true).2 = ([],true,false)
#guard (report dfs 9 false).2 = ([],false,false)
#guard (report fifo 9 false).2 = ([[true]],false,false)
#guard (report dfs 11 true).2 = ([[true]],false,true)

def result {n : ℕ} (team : List Bool) (bound : ℕ) (σ : Sub Tower.Head 2 n) : String :=
  match CooperativeKeys.Trial.observeAt team bound σ with
  | none => "unresolved"
  | some (.fst _) => "present"
  | some (.snd _) => "absent"
  | some _ => "unexpected shape"

def sample (people : List Bool) (bound : ℕ) :=
  (result people bound ids, result people bound fill)

#eval sample [false] 6
#eval sample [true] 6
#eval (List.range 7).map (fun n => (n,sample [false,true] n))
#guard sample [false,true] 2 = ("absent", "unresolved")
#guard sample [false,true] 6 = ("absent", "present")

end LedgerDemo
