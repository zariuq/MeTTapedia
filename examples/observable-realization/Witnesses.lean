import Mettapedia.Languages.MeTTa.PrimeComparisons.WitnessChoice

/-!
Two kinds of answer lists. In Witness.p both terms are individually
justified. In Disjunction.p their disjunction is justified. The report
bit used below is an additional observation in a model of the latter
problem; it is not returned by proving the disjunction.
-/

namespace WitnessExperiments

open Mettapedia.Logic.TheoryModel.AnswerContinuation Unary
open Mettapedia.Logic.Metaphysics.Ultrainfinite DisjunctiveReports
open Mettapedia.Languages.MeTTa.PrimeComparisons WitnessChoice
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT Observer

#check exact_witnesses
#check no_ground_answer
#check consequence_iff

def term (bit : Bool) :=
  let n := (compile (probe (numeral 0))).run (fun _ => bit)
  if Instances.name n == direct then "f(f(f(a)))" else "b"

#eval [term false, term true]
#guard term false = "b"
#guard term true = "f(f(f(a)))"
#check Instances.no_report
#check Instances.one_read

/-- A pulse on the fifth or sixth tick. The two streams agree
through the first four reads. Deadlines count the number of reads. -/
def history (first : ℕ) :=
  (List.range 8).map (fun n => (compile (Signal.watcher n)).run fun i => i == first)

#eval [history 4, history 5]
#guard history 4 = [0,0,0,0,0,0,0,0]
#guard history 5 = [0,0,0,0,0,0,1,1]
#check Signal.implementation
#check Signal.callers
#check Messages.Late.no_uniform_message

namespace Mixed

/-- Mixed.p adds an independently justified disjunction involving the
two constants to the direct witness. All three are forced distinct. -/
def base : Name := (0,false)

def theory : Set Model :=
  {w | w.valid (w.f (w.f (w.f w.a))) ∧ (w.valid w.b ∨ w.valid w.a) ∧
    w.f (w.f (w.f w.a)) ≠ w.b ∧ w.f (w.f (w.f w.a)) ≠ w.a ∧ w.b ≠ w.a}

theorem left : free {direct,base} ∈ theory :=
  ⟨Or.inl rfl,Or.inr (Or.inr rfl),(by decide : direct ≠ derived),
    (by decide : direct ≠ base),(by decide : derived ≠ base)⟩

theorem right : free {direct,derived} ∈ theory :=
  ⟨Or.inl rfl,Or.inl (Or.inr rfl),(by decide : direct ≠ derived),
    (by decide : direct ≠ base),(by decide : derived ≠ base)⟩

open Mettapedia.Logic.TheoryModel DisjunctiveAnswers CommitmentFrontier

/-- All disjunctive ground answers, not just the two outputs seen. -/
theorem alternatives (S : Set Name) :
    covers accepts theory S ↔ direct ∈ S ∨ (base ∈ S ∧ derived ∈ S) := by
  constructor
  · intro h
    have forced {a : Name} (w : free {direct,a} ∈ theory) : direct ∈ S ∨ a ∈ S := by
      obtain ⟨t,mt,yes⟩ := h _ w
      have choice : t ∈ profile accepts (free {direct,a}) := yes
      rw [answers] at choice
      rcases choice with rfl|rfl
      · exact Or.inl mt
      exact Or.inr mt
    by_cases has : direct ∈ S
    · exact Or.inl has
    exact Or.inr ⟨(forced left).resolve_left has,(forced right).resolve_left has⟩
  intro valid w hw
  rcases valid with yes | ⟨a,b⟩
  · exact ⟨direct,yes,hw.1⟩
  exact hw.2.1.elim (fun h => ⟨derived,b,h⟩) (fun h => ⟨base,a,h⟩)

theorem individual : theoryOf accepts theory = {direct} := by
  ext a
  rw [← single,alternatives]
  simp only [Set.mem_singleton_iff]
  have ne : base ≠ derived := by decide
  exact ⟨fun h => h.elim Eq.symm (fun p => (ne (p.1.trans p.2.symm)).elim),
    fun eq => Or.inl eq.symm⟩

theorem outcomes {B : Type*} (f : Name → B) (b : B) :
    b ∈ returns accepts theory f ↔ f direct = b ∨ (f base = b ∧ f derived = b) := by
  have test := alternatives {t | f t = b}
  constructor
  · intro h
    apply test.mp
    intro w hw
    obtain ⟨a,ma,eq⟩ := h hw
    exact ⟨a,eq,ma⟩
  intro valid w hw
  obtain ⟨a,eq,ok⟩ := test.mpr valid w hw
  exact ⟨a,ok,eq⟩

#print axioms left
#print axioms right
#print axioms alternatives
#print axioms individual
#print axioms outcomes

end Mixed

end WitnessExperiments
