module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentShift
public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentLocalTest

/-!
# Growth of proof words under iteration

An independent local bound applies to each chosen block. The word
length grows by at most its nth power after n stages. The installed
retry rule admits an exact doubling at every length.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Series

open _root_.CategoryTheory

variable {L : Language} (r : Program L L)

abbrev weight (p : History L.stage) := (word p.block.val).length

def Bounded (d : ℕ) :=
  ∀ (e : Firing L.stage) k b, r.apply e k = some b → (word b.val).length ≤ d

theorem upper {d : ℕ} (limit : Bounded r d) (p q : History L.stage)
    (yes : r.view.carries p q) : weight (L := L) q ≤ weight (L := L) p * d := by
  obtain ⟨ks,run⟩ := (r.correct ..).mp yes
  obtain ⟨rs,h,t,each⟩ := (Reader.play_iff ..).mp run
  have bound : ∀ a ∈ rs, Reader.permits r.apply a :=
    (Reader.possible _ _).mp ⟨ks,each⟩
  have general (rows : List (Row r.term)) (hit : ∀ a ∈ rows, Reader.permits r.apply a) :
      (target rows).length ≤ (source rows).length * d := by
    induction rows with
    | nil => simp [target,source]
    | cons a rows ih =>
      obtain ⟨k,read⟩ := hit _ List.mem_cons_self
      have head := limit _ k _ read
      have tail := ih (fun _ m => hit _ (List.mem_cons_of_mem _ m))
      change (word a.output.val ++ target rows).length ≤ (a.input.val :: source rows).length * d
      rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add tail head
  unfold weight
  rw [← h,← t]
  exact general _ bound

theorem power_bound {d : ℕ} (limit : Bounded r d) (n : ℕ) (p q : History L.stage)
    (yes : (atDepth r n).carries p q) :
    weight (L := L) q ≤ weight (L := L) p * d^n := by
  induction n generalizing q with
  | zero =>
    rw [zero] at yes
    have same := Derived.Growth.strict.normal L _ _ yes
    rw [show p = q from same,pow_zero,mul_one]
  | succ n ih =>
    rw [succ] at yes
    obtain ⟨h,left,right⟩ := yes
    rw [pow_succ,← Nat.mul_assoc]
    exact (upper r limit _ _ right).trans (Nat.mul_le_mul_right _ (ih _ left))

end Series

namespace RetryTrial

open Series
open Trials (h L)

theorem at_most_two : Bounded retryReader 2 := by
  intro e k b hit
  have here : Reader.permits (Menu.atIndex alternatives) ⟨e,b⟩ := ⟨k,hit⟩
  rw [offers] at here
  change some b ∈ [Action.identity L e ⟨rfl⟩,twice e ⟨rfl⟩] at here
  rcases List.mem_cons.mp here with first|second
  · have eq : b = Derived.single e rfl := Option.some.inj first
    rw [eq];exact Nat.le_succ _
  have ok := (List.mem_singleton.mp second).symm
  dsimp only [twice,Retry.twice] at ok
  split at ok <;> cases ok <;> first | exact Nat.le_refl _ | exact Nat.le_succ _

theorem viewed (n : ℕ) :
    word (h n).block.val = List.replicate (n+1) Retry.pulse.val := by
  change (authentic (Retry.ticks Retry.pulse (x := Retry.retry) ⟨rfl⟩ (n+1))).map Subtype.val = _
  erw [Count.repeats,List.map_replicate]

theorem doubled (n : ℕ) : retryReader.view.carries (h n) (h (n+n+1)) := by
  induction n with
  | zero =>
    apply (eligible ..).mpr
    exact ⟨[1],by decide +kernel⟩
  | succ n ih =>
    have left := retryReader.factors (h (n+1)) (h 0) (h n) rfl (h (n+1+(n+1)+1))
    have step : retryReader.view.carries (h 0) (h 1) :=
      (eligible ..).mpr ⟨[1],by decide +kernel⟩
    refine left.mpr ⟨_,_,step,ih,?_⟩
    rw [viewed,viewed,viewed,← List.replicate_add]
    congr 1
    omega

end RetryTrial

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
