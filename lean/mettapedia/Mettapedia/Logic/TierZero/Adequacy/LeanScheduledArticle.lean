module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Execution
public import Mettapedia.Machines.Step.ArticleSchedule

/-!
# Assembling an article from independently planned Lean judgments

A value is an immutable reference to a closed declaration. Its
meaning is fixed for the duration of a publication. Checking that
two references agree requires no comparison of higher-order terms.
Different references can have the same meaning.

A proposal names an earlier snapshot and a search for positions in
the authored page. The searches can choose their next lookup using
the answers so far. The proof obligations are about the selected
positions and the declarations actually read. They do not presuppose
that the full library accepts the article.

Preparation checks name availability, scope support, positive and
negative dependencies, and the range of the proposed positions.
A successful preparation returns a list of obligations. Only their
derivations in the source semantics license publication.
-/

@[expose] public section

set_option autoImplicit false
set_option smartUnfolding false
set_option maxRecDepth 8192

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduledArticle

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Mettapedia.Machines.Step.ArticleSchedule
open CodedDerivations
open FamilyFormation (DerivesWith EqualityLaw reconstructed)
open Articles (Policy publishing admitted checked)
open Files (Names Issued)
open UnseenValues (Alike)

variable {N V R : Type} [DecidableEq N] [DecidableEq V]
  {w : Offer N V R} {before : Library N V} {need : Obligation N V}

def line (decode : V → Files.Says N) (p : Policy) (w : Offer N V R) : (publishing N p).Step :=
  match w.name with
  | some n => .publish n (decode w.statement)
  | none => .require (decode w.statement)

/-- Interpretation does not change order, names or multiplicities. -/
def interpret (decode : V → Files.Says N) (rows : Library N V) : List (N × Files.Says N) :=
  rows.map fun row => (row.1,decode row.2)

variable (decode : V → Files.Says N)
  (C : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    {p : Policy}

/-- The verifier checks the support, the permitted shortening of the
statement, and a derivation using the named inference positions. -/
def Discharged (p : Policy) (need : Obligation N V) : Prop :=
  (∀ c, c ∉ need.mentions → New c (decode need.statement)) ∧
  Alike (decode need.statement) (decode need.visible) ∧
  Execution.Returns C need.sites (Issued (interpret decode need.inputs))
    (admitted p.term (decode need.statement))

theorem admitted_request (ok : request firstFact before w = some need)
    (checked : Discharged decode C p need) :
    (publishing N p).Over (before.map Prod.fst) (s := (publishing N p).entry) (decode w.statement) ∧
    Execution.Uses C p (interpret decode before) (decode w.statement) ∧
    Alike (decode w.statement) (decode w.visible) := by
  obtain ⟨sites,_,_,scope,bounded,same,rfl⟩ := request_iff.mp ok
  obtain ⟨closed,shortened,run⟩ := checked
  refine ⟨fun c absent => closed c (fun h => absent (scope c h)), ⟨sites,_,bounded,?_,run⟩,shortened⟩
  rintro row mem
  obtain ⟨a,prior,rfl⟩ := List.mem_map.mp mem
  exact List.mem_map_of_mem (inputs_available same a prior)

theorem assembled {jobs : List (Offer N V R)} {todo : List (Obligation N V)}
    (ready : prepare firstFact before jobs = some todo) (proofs : ∀ task ∈ todo, Discharged decode C p task) :
    Execution.Checks C p (interpret decode before) (jobs.map (line decode p)) := by
  induction jobs generalizing before todo with
  | nil => exact .empty
  | cons job jobs ih =>
    rw [prepare] at ready
    simp only [Bind.bind, Option.bind_eq_some_iff] at ready
    obtain ⟨task,ok,more,tail,out⟩ := ready
    cases out
    obtain ⟨closed,issued,shorter⟩ := admitted_request decode C ok (proofs task List.mem_cons_self)
    have rest := ih tail (fun q mem => proofs _ (List.mem_cons_of_mem _ mem))
    have fresh := (request_iff.mp ok).choose_spec.2.1
    rw [List.map_cons]
    have names : (interpret decode before).map Prod.fst = before.map Prod.fst := by
      simp only [interpret, List.map_map, Function.comp_def]
    rw [← names] at closed
    cases h : job.name with
    | none =>
      rw [Offer.next,h] at rest
      rw [line,h]
      exact .require closed issued rest
    | some n =>
      rw [Offer.next,h] at rest
      rw [line,h]
      exact .publish (by rw [names]; simpa [Offer.unused,h] using fresh) closed issued shorter rest

/-- The returned article is closed and is checked in the logic read
from the actual authored module. -/
theorem article (M : Places N) (C₀ : GuardedPremises.Interpretation (Names N))
    {jobs : List (Offer N V R)} {todo : List (Obligation N V)}
    (ready : prepare firstFact [] jobs = some todo) (proofs : ∀ task ∈ todo, Discharged decode C p task) :
    (∀ c, New c ((publishing N p).articleOf (jobs.map (line decode p)))) ∧
      DerivesWith (reconstructed logicText) (Names N) C₀ EqualityLaw
        ⟨[], [], checked p.term ((publishing N p).articleOf (jobs.map (line decode p)))⟩ :=
  Execution.article C M C₀ (assembled decode C ready proofs)

/-- The order-independent batch may sit between an already checked
prefix and a dependent suffix. Evidence is supplied once for the
original order, including for the suffix. The permuted article need
not be syntactically identical to the original. -/
theorem article_after_reorder (M : Places N) (C₀ : GuardedPremises.Interpretation (Names N))
    {prior rest : List (Offer N V R)} {a b : List (Obligation N V)}
    {batch alternate : List (Packet N V R)}
    (early : prepare firstFact [] prior = some a)
    (individual : ∀ e ∈ batch, request firstFact (finish [] prior) e.1 = some e.2)
    (independent : batch.Pairwise Apart) (perm : batch.Perm alternate)
    (late : prepare firstFact (finish (finish [] prior) (batch.map Prod.fst)) rest = some b)
    (proofs : ∀ task ∈ a ++ (batch.map Prod.snd ++ b), Discharged decode C p task) :
    let lines := (prior ++ (alternate.map Prod.fst ++ rest)).map (line decode p)
    (∀ c, New c ((publishing N p).articleOf lines)) ∧
      DerivesWith (reconstructed logicText) (Names N) C₀ EqualityLaw
        ⟨[], [], checked p.term ((publishing N p).articleOf lines)⟩ := by
  apply article decode C M C₀ (todo := a ++ (alternate.map Prod.snd ++ b))
  · rw [Mettapedia.Machines.Step.ArticleSchedule.append early, arrival individual independent perm, late]
    rfl
  · intro task mem
    apply proofs task
    simp only [List.mem_append, (perm.map Prod.snd).mem_iff] at mem ⊢
    exact mem

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduledArticle
