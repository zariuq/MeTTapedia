module

public import Mettapedia.GSLT.Compilation.BottomUp.StagingEmission
public import Mettapedia.GSLT.Compilation.AnswerSearch.Observations

/-!
# An acyclic exponential family and a recursive linear cut

The growing family has two sites referring to the previous level. A cut
on cycles alone therefore changes nothing. In contrast, the single-use
policy handles both this family and the mutual recursion below. Work on
the hot path is separate from duplication during staging.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Staging.Examples

open AnswerSearch

def openAll {Q : Type} (_ _ : Q) := true

def test : Probe Bool := ⟨false,0⟩

/-- Two call sites, even though a first-success observer can skip
the second at run time. -/
def diamond : Equations Nat Bool
  | 0 => .quote true
  | n+1 => .once (.superpose (.call n) (.call n))

theorem acyclic (i j : Nat) (edge : j ∈ sites test (diamond i)) : j < i := by
  cases i with
  | zero => cases edge
  | succ n => simp [diamond,sites] at edge; exact edge ▸ Nat.lt_succ_self _

theorem copied (n : Nat) :
    size test (expand diamond openAll n n) + 2 = 3 * 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [recurrence, pow_succ]
    change 2 + (size test (expand diamond openAll n n) +
      (size test (expand diamond openAll n n) + 0)) + 2 = _
    omega

theorem source_size (n : Nat) :
    weight (bodyCost diamond test) (List.range (n+1)) = 4*n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : bodyCost diamond test (n + 1) = 4 := rfl
    unfold weight at *
    rw [List.range_succ, List.map_append,List.sum_append,ih]
    simp only [List.map_singleton,List.sum_singleton,step]
    omega

theorem covered (n : Nat) (openEdge : Nat → Nat → Bool) :
    Covered diamond test (List.range (n+1)) openEdge := by
  rintro (_|i) hi
  · trivial
  · simp only [diamond,Code.Within,sites]
    simp at hi ⊢
    omega

def keepTop (n i : Nat) := decide (i = n)

theorem shared (n : Nat) :
    ((emittedBodies diamond test (List.range (n+1)) (keepTop n)).map
      (fun p => size test p.2)).sum ≤ 4*n+1 ∧
    ∀ o, (installed diamond test (List.range (n+1)) (keepTop n)).runs o n =
      (expand diamond openAll n).runs o n := by
  refine ⟨(output_size _ _ _ _ List.nodup_range).trans_eq (source_size n),?_⟩
  intro o
  rw [correct]
  exact install_correct _ _ _ _ List.nodup_range (covered n _) (by simp) (by simp [keepTop]) _

/-- One successful return before the recursive edge. -/
def pair : Equations Bool Bool
  | false => .call true
  | true => .superpose (.quote true) (.call false)

def table := [false,true]

theorem cut_cycle :
    roots pair test table Bool.not = [false] ∧
    next pair (policy pair test table Bool.not) test false = [true] ∧
    next pair (policy pair test table Bool.not) test true = [] ∧
    size test (installed pair test table Bool.not false) = 3 := by decide

theorem cyclic_reports (o : Order) :
    (installed pair test table Bool.not).runs o false = pair.runs o false := by
  refine install_correct _ _ _ _ (by decide) ?_ (by decide) rfl _
  intro i _
  cases i <;> simp [pair,Code.Within,sites,table]

theorem cyclic_does_not_finish (b : Multiset Bool) :
    ¬ (installed pair test table Bool.not).Returns .written false b := by
  rintro ⟨xs,h,_⟩
  rw [cyclic_reports] at h
  obtain ⟨m,hit⟩ := (Stream.end_iff ..).mp h
  have shape (n : Nat) : ∀ i, ∃ ys, (Stream.run pair n i).report = .more ys := by
    induction n with
    | zero => intro i; exact ⟨[],rfl⟩
    | succ n ih =>
      rintro (_|_)
      · exact ih true
      · obtain ⟨ys,e⟩ := ih false
        refine ⟨true::ys,?_⟩
        change Stream.Producer.push true (Stream.run pair n false).report = _
        rw [e]
        rfl
  obtain ⟨_,e⟩ := shape m false
  rw [hit] at e
  cases e

end Mettapedia.GSLT.Compilation.BottomUp.Staging.Examples
