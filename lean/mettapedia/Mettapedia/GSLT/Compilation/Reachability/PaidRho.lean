module

public import Mettapedia.GSLT.Compilation.Reachability.Coins
public import Mettapedia.GSLT.Compilation.Reachability.Rho

/-!
# A purse beside a reflective process

Charge once per semantic communication. Carry the remaining coins in
the visited state, including in the comparison of two states. A zero
balance blocks a process even when its unpriced version could move.
This is the unit-price policy. A choice between differently priced
witnesses would have to be made before forgetting the witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.Compilation.Correctness
open BottomUp.ReferenceSearch (Row Search)

open Relation
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefSemanticAgreement
  (rhoReflectiveGSLT)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical (lexCanon)

namespace RhoSearch

abbrev Process := rhoReflectiveGSLT.Term

def key (p : Process) := lexCanon p.1

variable (env : RelationEnv) (s : Process)

/-- A canonical edge has an actual source process and an actual
successor, and every communication has a representative. -/
theorem project (y : Pattern) :
    CoherentSearch.edge (Rho.forms env) (key s) y ↔
      ∃ u, rhoReflectiveGSLT.Step s u ∧ key u = y := by
  have saturated := referenceStructure_saturated env rhoCalc Rho.reading
  have law := Rho.lexCanonical env
  have origin := law.indistinct (Rho.domain_of_process (Rho.admitted_term s))
  constructor
  · rintro ⟨step,_,fixed⟩
    have raw := saturated.stepSource (saturated.equivalence.symm origin) (label := .any) step
    obtain ⟨u,rfl⟩ := Rho.image s .any y rfl raw
    exact ⟨u,(Rho.step_iff s u).mp raw,fixed⟩
  · rintro ⟨u,go,rfl⟩
    have admitted := Rho.domain_of_process (Rho.admitted_term u)
    have raw := (Rho.step_iff (relEnv := env) s u).mpr go
    exact ⟨saturated.stepTarget (law.indistinct admitted) (saturated.stepSource origin raw),
      law.admitted_canon admitted,law.idempotent admitted⟩

def paid (balance visits : ℕ) :=
  Search.run (Coins.read (CoherentSearch.read (Rho.forms env))) visits
    (Search.beginAt (key s,balance))

/-- The answer includes both the process class and the remaining purse. -/
def PaidResult (balance : ℕ) (y : Pattern × ℕ) :=
  ∃ z, ReflTransGen (Coins.step rhoReflectiveGSLT.Step) (s,balance) z ∧
    Coins.lift key z = y ∧ (z.2 = 0 ∨ ¬∃ w, rhoReflectiveGSLT.Step z.1 w)

theorem paid_sound {balance visits : ℕ} {y : Pattern × ℕ}
    (seen : y ∈ (paid env s balance visits).forms) : PaidResult s balance y :=
  (Coins.outcomes (project env) (s,balance) y).mp
    ((Search.initial.run (start := (key s,balance))
      (Coins.valid (CoherentSearch.valid (Rho.forms env))) visits).form seen)

theorem paid_iff {balance visits : ℕ} {runnable : Bool}
    (done : status (paid env s balance visits) runnable = .complete) (y : Pattern × ℕ) :
    y ∈ (paid env s balance visits).forms ↔ PaidResult s balance y :=
  ((Search.initial.run (start := (key s,balance))
    (Coins.valid (CoherentSearch.valid (Rho.forms env))) visits).form_iff
      ((complete_iff _ _).mp done) _).trans (Coins.outcomes (project env) (s,balance) y)

end RhoSearch
end Mettapedia.GSLT.Compilation.Reachability
