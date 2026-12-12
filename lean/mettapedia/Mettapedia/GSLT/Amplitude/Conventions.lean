module

public import Mettapedia.GSLT.Amplitude.Configurations

@[expose] public section

/-!
# What is normalized: four conventions on five configurations

Meredith, *Finding Mind*, Section 39.3.2: "Normalizing over sites, over candidates, or over
matchings without the fiber sum each give the wrong squared norm on one of five test
configurations; only the fiber convention gives 1 on all five."

The four conventions, as a semantics of the step together with a normalization of the clause
values:

* **site**: every candidate fires alone, the outer sum of Equation (14.2) taken literally
  (`aloneImage`), with the clause values of each receipt site normalized separately;
* **candidate**: every candidate fires alone, with all clause values normalized together;
* **matching**: the step fires a maximal matching (`Site.column`), with the matchings' weights
  normalized without summing over outcomes;
* **fibre**: the step fires a maximal matching, normalized after summing over the matchings with
  a common outcome (Proposition 39.2).

The five configurations (`race`, `twoReceipts`, `distributedJoin`, `twoFoldJoin`, `twoRaces`)
are built as configurations with their candidates. For each convention the clause values are
chosen in phase and normalized by that convention, and the squared norm of the step's image is
computed exactly:

| configuration | site | candidate | matching | fibre |
|---|---|---|---|---|
| the race | 1 | 1 | 1 | 1 |
| two receipts, one datum | 2 | 1 | 1 | 1 |
| the distributed join | 2 | 1 | 49/25 | 1 |
| the two-fold join | 49/25 | 49/25 | 49/25 | 1 |
| two independent races | 2 | 1 | 1 | 1 |

(`race_conventions`, `twoReceipts_conventions`, `distributedJoin_conventions`,
`twoFoldJoin_conventions`, `twoRaces_conventions`). Every convention but the fibre one is wrong
on some configuration; the candidate convention gets the two independent races right because it
treats their concurrency as choice. With uniform in-phase values the matching convention reads
`2` on the joins; in general it reads `1 + 2 Re(a b̄)` on two matchings with a common outcome
(`matching_convention_reading`), which exceeds `1` for every in-phase pair. The fibre
convention is the squared norm of the column of the one-step operator (`Site.bornNorm_column`),
so it is right by Proposition 39.2.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude.Conventions

open Mettapedia.GSLT.Amplitude
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Ans)
open Mettapedia.Algebra.RationalComplexAmplitude (Amplitude born)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AnnotatedRuns.AmplitudeRuns
  (endReadout endReadout_of_injOn endReadout_of_one_end classicalWeight interference born_add)

/-- Occurrences: messages `ch!(p)`, the residue `k⟨p⟩` of a continuation that received `p`, and
receipts. -/
inductive Atom where
  | msg (ch : Fin 4) (p : Fin 5)
  | res (k : Fin 4) (p : Fin 5)
  | rcpt (r : Fin 4)
  deriving DecidableEq

/-- **The literal sum over sites and candidates** of Equation (14.2): every candidate fires
alone. -/
noncomputable def aloneImage {Occ Cand : Type*} [Fintype Occ] [DecidableEq Occ] [Fintype Cand]
    [DecidableEq Cand] (P : Site Occ Cand Atom) : Ans Amplitude (Multiset Atom) :=
  columnState (fun σ => P.outcome {σ}) P.value Finset.univ

/-- **The matching convention on two matchings with a common outcome** reads `1 + 2 Re(a b̄)`
once the weights are normalized without the fibre sum. -/
theorem matching_convention_reading {E : Type*} [DecidableEq E] (a b : Amplitude) (o : E)
    (normalized : born a + born b = 1) :
    endReadout (fun _ : Bool => o) (fun x => if x then a else b) Finset.univ =
      1 + interference a b := by
  rw [endReadout_of_one_end _ Finset.univ_nonempty fun _ _ => rfl, Fintype.sum_bool, ite_eq_left rfl,
    ite_eq_right (by decide), born_add, normalized]

/-! ## The race -/

/-- The race's candidate `σ` consumes the datum `σ` and the receipt. -/
def raceUses : Fin 2 → Finset (Fin 3) := fun σ => {σ.castSucc, 2}

/-- `x!(Q₁) | for(y ← x)P | x!(Q₂)`: one receipt, two data. -/
def race (ψ : Fin 2 → Amplitude) : Site (Fin 3) (Fin 2) Atom where
  atom := ![.msg 0 0, .msg 0 1, .rcpt 0]
  uses := raceUses
  value := ψ
  emits := fun σ => {.res 0 σ.castSucc.castSucc.castSucc}

/-- In-phase values `3/5`, `4/5`: normalized by every convention. -/
def threeFour : Fin 2 → Amplitude := ![realAmp (3 / 5), realAmp (4 / 5)]

theorem race_maximal (ψ : Fin 2 → Amplitude) :
    maximalMatchings (conflict (race ψ).uses) = {{0}, {1}} :=
  show maximalMatchings (conflict raceUses) = {{0}, {1}} by decide

/-- **The race reads `1` under every convention.** -/
theorem race_conventions :
    bornNorm (aloneImage (race threeFour)) = 1 ∧ bornNorm (race threeFour).column = 1 := by
  refine ⟨?_, ?_⟩
  · rw [aloneImage, bornNorm_columnState, endReadout_of_injOn _ (by decide)]
    simp [classicalWeight, Fin.sum_univ_two, threeFour, race, born_realAmp]
    norm_num
  · rw [Site.bornNorm_column, completionReadout, race_maximal, endReadout_of_injOn _ (by decide)]
    simp [classicalWeight, matchingWeight, threeFour, race, born_realAmp]
    norm_num

/-! ## Two receipts, one datum -/

/-- The candidate at receipt `σ` consumes the datum and its receipt. -/
def twoReceiptsUses : Fin 2 → Finset (Fin 3) := fun σ => {0, σ.succ}

/-- `x!(Q) | for(y ← x)P₁ | for(z ← x)P₂`: two receipts compete for one datum. -/
def twoReceipts (ψ : Fin 2 → Amplitude) : Site (Fin 3) (Fin 2) Atom where
  atom := ![.msg 0 0, .rcpt 0, .rcpt 1]
  uses := twoReceiptsUses
  value := ψ
  emits := fun σ => {.res σ.castSucc.castSucc 0}

theorem twoReceipts_maximal (ψ : Fin 2 → Amplitude) :
    maximalMatchings (conflict (twoReceipts ψ).uses) = {{0}, {1}} :=
  show maximalMatchings (conflict twoReceiptsUses) = {{0}, {1}} by decide

/-- Values `1, 1`: each site normalized on its own. -/
def ones : Fin 2 → Amplitude := ![1, 1]

/-- **Two receipts, one datum**: the site convention reads `2`, the others `1`. -/
theorem twoReceipts_conventions :
    bornNorm (aloneImage (twoReceipts ones)) = 2 ∧
      bornNorm (aloneImage (twoReceipts threeFour)) = 1 ∧
      bornNorm (twoReceipts threeFour).column = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [aloneImage, bornNorm_columnState, endReadout_of_injOn _ (by decide)]
    simp [classicalWeight, Fin.sum_univ_two, ones, twoReceipts]
    norm_num
  · rw [aloneImage, bornNorm_columnState, endReadout_of_injOn _ (by decide)]
    simp [classicalWeight, Fin.sum_univ_two, threeFour, twoReceipts, born_realAmp]
    norm_num
  · rw [Site.bornNorm_column, completionReadout, twoReceipts_maximal,
      endReadout_of_injOn _ (by decide)]
    simp [classicalWeight, matchingWeight, threeFour, twoReceipts, born_realAmp]
    norm_num

/-! ## The distributed join -/

/-- Candidates `0, 1`: receipt one with datum one or two; `2, 3`: receipt two with datum one or
two. -/
def distributedUses : Fin 4 → Finset (Fin 4)
  | 0 => {0, 2}
  | 1 => {1, 2}
  | 2 => {0, 3}
  | 3 => {1, 3}

/-- `x!(Q₁) | x!(Q₂) | for(y ← x){a!(0)} | for(z ← x){b!(0)}`: the continuations discard what
they receive, so the two complete matchings reconverge. -/
def distributedJoin (ψ : Fin 4 → Amplitude) : Site (Fin 4) (Fin 4) Atom where
  atom := ![.msg 0 0, .msg 0 1, .rcpt 0, .rcpt 1]
  uses := distributedUses
  value := ψ
  emits := fun σ => if σ.val < 2 then {.msg 1 4} else {.msg 2 4}

theorem distributedJoin_maximal (ψ : Fin 4 → Amplitude) :
    maximalMatchings (conflict (distributedJoin ψ).uses) = {{0, 3}, {1, 2}} :=
  show maximalMatchings (conflict distributedUses) = {{0, 3}, {1, 2}} by decide

/-- Per-site normalized values. -/
def siteValues : Fin 4 → Amplitude := ![realAmp (3 / 5), realAmp (4 / 5), realAmp (3 / 5),
  realAmp (4 / 5)]

/-- Values normalized over all four candidates. -/
def halves : Fin 4 → Amplitude := fun _ => realAmp (1 / 2)

/-- Values whose matchings weigh `3/5` and `4/5`. -/
def matchingValues : Fin 4 → Amplitude := ![realAmp (3 / 5), realAmp (4 / 5), realAmp 1, realAmp 1]

/-- Values whose matchings weigh `1/2` and `1/2`. -/
def fibreValues : Fin 4 → Amplitude := ![realAmp (1 / 2), realAmp (1 / 2), realAmp 1, realAmp 1]

/-- **The distributed join**: site `2`, candidate `1`, matching `49/25`, fibre `1`. The matching
convention's weights are normalized (`3/5` and `4/5`) and the fibre sum adds them. -/
theorem distributedJoin_conventions :
    bornNorm (aloneImage (distributedJoin siteValues)) = 2 ∧
      bornNorm (aloneImage (distributedJoin halves)) = 1 ∧
      born (matchingWeight matchingValues {0, 3}) + born (matchingWeight matchingValues {1, 2}) = 1 ∧
      bornNorm (distributedJoin matchingValues).column = 49 / 25 ∧
      bornNorm (distributedJoin fibreValues).column = 1 := by
  have sameM : (distributedJoin matchingValues).outcome {0, 3} =
      (distributedJoin matchingValues).outcome {1, 2} := by decide
  have sameF : (distributedJoin fibreValues).outcome {0, 3} =
      (distributedJoin fibreValues).outcome {1, 2} := by decide
  have pair : ({0, 3} : Finset (Fin 4)) ≠ {1, 2} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [aloneImage, bornNorm_columnState, endReadout_of_injOn _ (by decide)]
    simp [classicalWeight, Fin.sum_univ_four, siteValues, distributedJoin, born_realAmp]
    norm_num
  · rw [aloneImage, bornNorm_columnState, endReadout_of_injOn _ (by decide)]
    simp [classicalWeight, halves, distributedJoin, born_realAmp]
    norm_num
  · simp [matchingWeight, matchingValues, realAmp_mul, born_realAmp]
    norm_num
  · rw [Site.bornNorm_column, completionReadout, distributedJoin_maximal,
      endReadout_of_one_end _ (by decide) (e := (distributedJoin matchingValues).outcome {0, 3})
        (fun M hM => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hM
          rcases hM with rfl | rfl
          · rfl
          · exact sameM.symm)]
    simp [matchingWeight, matchingValues, distributedJoin, Finset.sum_pair pair, realAmp_mul,
      realAmp_add, born_realAmp]
    norm_num
  · rw [Site.bornNorm_column, completionReadout, distributedJoin_maximal,
      endReadout_of_one_end _ (by decide) (e := (distributedJoin fibreValues).outcome {0, 3})
        (fun M hM => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hM
          rcases hM with rfl | rfl
          · rfl
          · exact sameF.symm)]
    simp [matchingWeight, fibreValues, distributedJoin, Finset.sum_pair pair, realAmp_mul,
      realAmp_add, born_realAmp]
    norm_num

/-! ## The two-fold join -/

/-- Both candidates of the join consume both data and the receipt. -/
def twoFoldUses : Fin 2 → Finset (Fin 3) := fun _ => Finset.univ

/-- `for(y₁ ← x & y₂ ← x){z!(*y₁) | z!(*y₂)} | x!(Q₁) | x!(Q₂)`: the continuation is symmetric,
so both matchings reach one outcome. -/
def twoFoldJoin (ψ : Fin 2 → Amplitude) : Site (Fin 3) (Fin 2) Atom where
  atom := ![.msg 0 0, .msg 0 1, .rcpt 0]
  uses := twoFoldUses
  value := ψ
  emits := fun _ => {.msg 3 0, .msg 3 1}

theorem twoFoldJoin_maximal (ψ : Fin 2 → Amplitude) :
    maximalMatchings (conflict (twoFoldJoin ψ).uses) = {{0}, {1}} :=
  show maximalMatchings (conflict twoFoldUses) = {{0}, {1}} by decide

/-- Values `1/2, 1/2`: normalized after the fibre sum. -/
def halfPair : Fin 2 → Amplitude := fun _ => realAmp (1 / 2)

/-- **The two-fold join**: site, candidate and matching all read `49/25` on the normalized values
`3/5, 4/5`; the fibre convention reads `1`. -/
theorem twoFoldJoin_conventions :
    bornNorm (aloneImage (twoFoldJoin threeFour)) = 49 / 25 ∧
      bornNorm (twoFoldJoin threeFour).column = 49 / 25 ∧
      bornNorm (twoFoldJoin halfPair).column = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [aloneImage, bornNorm_columnState,
      endReadout_of_one_end _ Finset.univ_nonempty (fun σ _ => (by decide :
        ∀ τ : Fin 2, (twoFoldJoin threeFour).outcome {τ} = (twoFoldJoin threeFour).outcome {0})
          σ)]
    simp [Fin.sum_univ_two, threeFour, twoFoldJoin, realAmp_add, born_realAmp]
    norm_num
  · rw [Site.bornNorm_column, completionReadout, twoFoldJoin_maximal,
      endReadout_of_one_end _ (by decide) (e := (twoFoldJoin threeFour).outcome {0})
        (fun M hM => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hM
          rcases hM with rfl | rfl <;> decide)]
    simp [matchingWeight, threeFour, twoFoldJoin, realAmp_add, born_realAmp]
    norm_num
  · rw [Site.bornNorm_column, completionReadout, twoFoldJoin_maximal,
      endReadout_of_one_end _ (by decide) (e := (twoFoldJoin halfPair).outcome {0})
        (fun M hM => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hM
          rcases hM with rfl | rfl <;> decide)]
    simp [matchingWeight, halfPair, twoFoldJoin, realAmp_add, born_realAmp]
    norm_num

/-! ## The normalizations -/

/-- **Each convention's values are normalized by that convention**: `3/5, 4/5` over one site or
all candidates; `1, 1` per site of two receipts; `3/5, 4/5` per site of the four-candidate
configurations; `1/2` four times over all candidates. -/
theorem normalizations :
    born (threeFour 0) + born (threeFour 1) = 1 ∧ born (ones 0) = 1 ∧ born (ones 1) = 1 ∧
      born (siteValues 0) + born (siteValues 1) = 1 ∧
      born (siteValues 2) + born (siteValues 3) = 1 ∧ ∑ σ, born (halves σ) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [threeFour, ones, siteValues, halves, born_realAmp] <;> norm_num

/-! ## Two independent races -/

/-- Candidates `0, 1` race at the first receipt, `2, 3` at the second. -/
def twoRacesUses' : Fin 4 → Finset (Fin 6)
  | 0 => {0, 2}
  | 1 => {1, 2}
  | 2 => {3, 5}
  | 3 => {4, 5}

/-- `x!(Q₁) | x!(Q₂) | for(y ← x)P` beside `x'!(Q₃) | x'!(Q₄) | for(y' ← x')P'`. -/
def twoRaces (ψ : Fin 4 → Amplitude) : Site (Fin 6) (Fin 4) Atom where
  atom := ![.msg 0 0, .msg 0 1, .rcpt 0, .msg 1 2, .msg 1 3, .rcpt 1]
  uses := twoRacesUses'
  value := ψ
  emits := fun σ => {.res (if σ.val < 2 then 0 else 1) σ.castSucc}

theorem twoRaces_maximal' (ψ : Fin 4 → Amplitude) :
    maximalMatchings (conflict (twoRaces ψ).uses) = {{0, 2}, {0, 3}, {1, 2}, {1, 3}} :=
  show maximalMatchings (conflict twoRacesUses') = {{0, 2}, {0, 3}, {1, 2}, {1, 3}} by decide

/-- **Two independent races**: the site convention reads `2`; the candidate convention reads `1`,
treating concurrency as choice; matching and fibre read `1`. -/
theorem twoRaces_conventions :
    bornNorm (aloneImage (twoRaces siteValues)) = 2 ∧
      bornNorm (aloneImage (twoRaces halves)) = 1 ∧
      bornNorm (twoRaces siteValues).column = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [aloneImage, bornNorm_columnState, endReadout_of_injOn _ (by decide)]
    simp [classicalWeight, Fin.sum_univ_four, siteValues, twoRaces, born_realAmp]
    norm_num
  · rw [aloneImage, bornNorm_columnState, endReadout_of_injOn _ (by decide)]
    simp [classicalWeight, halves, twoRaces, born_realAmp]
    norm_num
  · rw [Site.bornNorm_column, completionReadout, twoRaces_maximal',
      endReadout_of_injOn _ (by decide)]
    rw [classicalWeight, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [matchingWeight, siteValues, twoRaces, born_realAmp]
    norm_num

end Mettapedia.GSLT.Amplitude.Conventions

end
