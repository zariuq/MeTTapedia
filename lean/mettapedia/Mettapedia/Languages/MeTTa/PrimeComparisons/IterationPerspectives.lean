module

public import Mettapedia.Computability.FiniteIterationPerspectives
public import Mettapedia.Logic.Metaphysics.UltrainfiniteCofinite
public import Mettapedia.Languages.MeTTa.PrimeComparisons.NativeTransformIteration
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ScopedDemand

/-!
# A finite message outside finite iteration tests

The producer-identification bit is a concrete observation of counts.
It separates two free perspectives at every infinite phase, even
though their predictions agree on every finite machine. This is a
comparison of observer families, not a finite procedure for sampling
an ultrafilter.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.IterationPerspectives

open Filter
open Mettapedia.Computability.FiniteIteration Perspectives
open Mettapedia.GSLT.Dynamics.DemandIdentification
open Mettapedia.Logic.Metaphysics.Ultrainfinite
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC

universe u

theorem programmed_iff (U : Ultrafilter ℕ) :
    (∃ p : Iteration.Program, ∀ t : Probe,
      NativeTransformIteration.Reads p t.tick t.start (response U t)) ↔ ¬ IsFree U := by
  constructor
  · rintro ⟨p,h⟩ free
    have eq : response U = numeral (Iteration.length p) :=
      funext fun t => ((NativeTransformIteration.reads_iff ..).mp (h t)).symm
    exact free _ ((ordinary_iff ..).mp eq)
  · intro nonfree
    unfold IsFree at nonfree
    push Not at nonfree
    obtain ⟨n,rfl⟩ := nonfree
    refine ⟨ProofByReflection.numeral n,fun t => (NativeTransformIteration.reads_iff ..).mpr ?_⟩
    rw [ordinary,Iteration.length_numeral]
    rfl

theorem invisible : ¬ Descends bit := by
  intro law
  obtain ⟨p,read,same⟩ := (finite_machine_iff bit).mp law
  exact finite_fails false p read (by rw [← Function.comp_assoc,← same]; exact one_bit)

/-- Move just beyond a square, retaining a prescribed residue. -/
def companion (m n : ℕ) := n + m * ((n*n - n) / m + 1)

theorem companion_bounds {m n : ℕ} (hm : 0 < m) (small : m ≤ n) :
    n*n ≤ companion m n ∧ companion m n < (n+1)*(n+1) := by
  have div := Nat.mod_add_div (n*n - n) m
  have less := Nat.mod_lt (n*n - n) hm
  have big := Nat.le_mul_self n
  unfold companion
  rw [Nat.mul_add m, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_add n,Nat.mul_one]
  omega

theorem same_level {d n : ℕ} (large : d ≤ n) (enough : period d ≤ n) :
    Same d n (companion (period d) n) := by
  have lower := (companion_bounds (period_pos d) enough).1
  have big := Nat.le_mul_self n
  apply (criterion ..).mpr
  refine ⟨by omega,?_⟩
  show n % period d = companion _ n % period d
  rw [companion,Nat.add_mul_mod_self_left]

theorem opposite {m n : ℕ} (positive : 0 < m) (small : m ≤ n) (many : 1 < n) :
    bit (companion m n) = !bit n := by
  have bound := companion_bounds positive small
  have big := Nat.le_mul_self n
  rw [bit,dite_eq_left (by omega),← Nat.eq_sqrt.mpr bound]

def first (p : Phases) (d : ℕ) := p.lengthAt (d+2)
def second (p : Phases) (d : ℕ) := companion (period (d+2)) (first p d)

theorem at_level (p : Phases) (d : ℕ) :
    Same (d+2) (first p d) (second p d) ∧ bit (second p d) = !bit (first p d) := by
  have large : d+2 ≤ first p d := p.large _
  have small : period (d+2) ≤ first p d := Nat.le_add_right _ _
  exact ⟨same_level large small,opposite (period_pos _) small (by omega)⟩

/-- For either specified bit choose a finite count realizing the
given phase to the required resolution. -/
def witness (p : Phases) (b : Bool) (d : ℕ) :=
  if bit (first p d) = b then first p d else second p d

theorem finite_witness (p : Phases) (b : Bool) (d : ℕ) :
    bit (witness p b d) = b ∧
    ∀ t : Probe, size t ≤ d → run t (witness p b d) = p.response t := by
  obtain ⟨same,flip⟩ := at_level p d
  unfold witness
  split
  · rename_i h
    exact ⟨h,fun t small => (p.at_probe t (d+2) (by omega)).symm⟩
  · rename_i h
    refine ⟨?_,fun t small => ?_⟩
    · rw [flip]
      cases he : bit (first p d) <;> cases b <;> simp_all
    · exact (same t (by omega)).symm.trans (p.at_probe t (d+2) (by omega)).symm

noncomputable def perspective (p : Phases) (b : Bool) : Ultrafilter ℕ :=
  (hyperfilter ℕ).map (witness p b)

theorem agreed (p : Phases) (b : Bool) : response (perspective p b) = p.response := by
  funext t
  rw [perspective,response,map_pick]
  exact pick_eq.mpr ((beyond (size t)).mono (fun d le => (finite_witness p b d).2 t le))

theorem free (p : Phases) (b : Bool) : IsFree (perspective p b) := by
  intro i eq
  exact p.not_finite i ((agreed p b).symm.trans ((ordinary_iff _ _).mpr eq))

theorem report (p : Phases) (b : Bool) : pick (perspective p b) bit = b := by
  rw [perspective,map_pick]
  exact pick_eq.mpr (Eventually.of_forall fun d => (finite_witness p b d).1)

theorem distinct (p : Phases) : perspective p false ≠ perspective p true := by
  intro eq
  have wrong := report p false
  rw [eq,report] at wrong
  contradiction

/-- Adding this report splits every limiting phase into both choices;
at a finite count it adds no degrees of freedom. -/
theorem joint_iff (x : Response) (b : Bool) :
    (∃ U : Ultrafilter ℕ, response U = x ∧ pick U bit = b) ↔
      Uniform x ∧ ∀ n, x = numeral n → bit n = b := by
  constructor
  · rintro ⟨U,rfl,output⟩
    refine ⟨uniform U,fun n h => ?_⟩
    have eq := (ordinary_iff U n).mp h
    rw [eq] at output
    exact (show pick (pure n) bit = bit n from pick_eq.mpr (show bit n = bit n from rfl)).symm.trans output
  · rintro ⟨h,forced⟩
    obtain ⟨z,shape⟩ := realize_surjective ⟨x,h⟩
    cases z with
    | inl n =>
      have eq : numeral n = x := congrArg Subtype.val shape
      refine ⟨pure n,(ordinary n).trans eq,?_⟩
      exact pick_eq.mpr (show bit n = b from forced n eq.symm)
    | inr p =>
      have eq : p.response = x := congrArg Subtype.val shape
      exact ⟨perspective p b,(agreed p b).trans eq,report p b⟩

theorem programs (p : Phases) (d : ℕ) :
    let a := first p d
    let b := second p d
    NativeIteration.Contextual.{u} d (NativeIteration.atCount a) (NativeIteration.atCount b) ∧
      bit a ≠ bit b := by
  obtain ⟨eq,oppositeBit⟩ := at_level p d
  dsimp only
  rw [NativeIteration.contextual_iff, NativeIteration.amount_atCount,NativeIteration.amount_atCount]
  refine ⟨eq.weaken (by omega),?_⟩
  rw [oppositeBit]
  cases bit (first p d) <;> decide

end Mettapedia.Languages.MeTTa.PrimeComparisons.IterationPerspectives
