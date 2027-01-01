module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionExecution
import all Mettapedia.GSLT.Compilation.Correctness.JointSearch

/-!
# Trying named applications first

Supply likely declaration instances and relation questions before the
general enumeration. The caller still has to derive every offered fact.
A trial for a fixed rule tests every child in the same round and finds
a proof exactly when one can be returned with that rule at the root.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.Program

open Mettapedia.OSLF.MeTTaIL Syntax
open DependentJudgments
open Motion (Endpoint Sequent Scheme)
open JointDerivation (Goal System)

variable (P : Program)

open JointDerivation
open RelationReads (Use)

def suggest (fuel : Nat) (i : P.Invocation) (hints : List P.Hint) : Option P.Site := do
  let h ← propose P.ordinary.entry fuel (P.fire i).obligations.checks
  P.issue ⟨i,h,hints⟩

variable (host : LanguageDef.Source) (env : Engine.RelationEnv)
  (sites : List P.Site) (questions : List Use)

def guide : Search.Presentation (P.joint host env) where
  instances
    | 0 => sites
    | n+1 => (P.presentation host env).instances n
  facts γ
    | 0 => questions.filterMap (P.offer host env γ)
    | n+1 => (P.presentation host env).facts γ n

theorem guided : Search.Covers (P.guide host env sites questions) := by
  obtain ⟨instances,facts⟩ := P.covers host env
  constructor
  · intro s
    obtain ⟨n,h⟩ := instances s
    exact ⟨n+1,h⟩
  · intro γ u
    obtain ⟨n,h⟩ := facts γ u
    exact ⟨n+1,h⟩

def test (s : P.Site) (n : Nat) :=
  s.body.all (Search.check (P.guide host env sites questions) n)

theorem test_iff (s : P.Site) :
    let G := P.joint host env
    (∃ n, P.test host env sites questions s n) ↔
      ∃ cs, JudgmentCalls.returns G.layout (.claim s.head)
        (.node (.claim s.head) (.inference s) cs) := by
  let G := P.joint host env
  let L := P.guide host env sites questions
  have covers := P.guided host env sites questions
  refine Iff.trans ?_ (DependentFormation.answers_node G.layout (j := .claim s.head) (.inference s)).symm
  have proof (j : P.Question) := (JudgmentCalls.answers_iff G.layout j).symm.trans (G.answers_iff j)
  constructor
  · rintro ⟨n,done⟩ i
    exact (proof _).mpr (Search.sound L (List.all_eq_true.mp done _ (List.get_mem s.body i)))
  · intro given
    have later (q : P.Question) (mem : q ∈ s.body) : Search.Eventually L q := by
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
      exact Search.eventual covers _ ((proof _).mp (given i) _ (Search.model covers))
    obtain ⟨k,all⟩ := Search.common (P := fun n q => Search.check L n q = true) later
    exact ⟨k,List.all_eq_true.mpr (all k le_rfl)⟩

#print axioms guided
#print axioms test_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.Program
