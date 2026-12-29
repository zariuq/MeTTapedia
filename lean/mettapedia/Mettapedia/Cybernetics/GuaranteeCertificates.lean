module

public import Mettapedia.Cybernetics.Guarantees
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTParityAuthority
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# Certificates for guarantees

`Guarantees` defines what a coalition can bring about again and again.  Here such a guarantee is reduced to a parity
game on a finite graph, for which there is a checker of winning strategies with finite certificates
(`CertificateGSLT.Parity`).  First the coalition chooses its acts, and then the others, who see them, choose the outcome.
States of the goal have the priority 2, all other states the priority 1.

* `forcesAgain_of_parityWinning`: whoever wins the parity game can come back to the goal again and again in the arena.
* `forcesAgain_of_check`: so it is enough to check a finite certificate.
* `repair_again`, `cannot_repair_alone`: two people keep something in repair.  Together they can always repair it again,
  with a checked certificate; alone nobody can, with a region from which the other one keeps it broken.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Cybernetics.Guarantees

open Set Filter
open Mettapedia.GSLT.LanguageDef.CertificateGSLT

universe u v w

namespace Arena

variable {I : Type u} {State : Type v} (G : Arena.{u, v, w} I State) (C : Set I) (T : Set State)

/-- A state in which the coalition chooses its acts, or a state with such a choice, in which the others choose. -/
abbrev Position (G : Arena.{u, v, w} I State) : Type (max u v w) := State ⊕ Σ s, ∀ i, G.Act i s

/-- The parity game of a guarantee. -/
def parityGame [DecidableEq State] [DecidablePred (· ∈ T)] [∀ s a t, Decidable (t ∈ G.outcomes C s a)] :
    Parity.Game G.Position where
  edge
    | .inl s, .inr choice => decide (s = choice.1)
    | .inr choice, .inl t => decide (t ∈ G.outcomes C choice.1 choice.2)
    | _, _ => false
  owner
    | .inl _ => .verifier
    | .inr _ => .falsifier
  priority
    | .inl s => if s ∈ T then 2 else 1
    | .inr _ => 0

variable {G C T} [DecidableEq State] [DecidablePred (· ∈ T)] [∀ s a t, Decidable (t ∈ G.outcomes C s a)]

/-- **Whoever wins the parity game has the guarantee.** -/
theorem forcesAgain_of_parityWinning [Finite State] {σ : Parity.Strategy G.Position} {s : State}
    (wins : σ.ParityWinning (G.parityGame C T) (.inl s)) : G.ForcesAgain C T s := by
  classical
  obtain ⟨⟨root, valid⟩, fair⟩ := wins
  -- the acts that the strategy chooses
  have chosen (t : State) (active : σ.active (.inl t) = true) : ∃ a, σ.next (.inl t) = .inr ⟨t, a⟩ := by
    obtain ⟨⟨target, edge, same⟩, _⟩ := valid _ active
    simp only [parityGame] at same
    subst same
    cases next : σ.next (.inl t) with
    | inl _ => simp [parityGame, next] at edge
    | inr choice =>
      obtain ⟨t', a⟩ := choice
      have : t = t' := by simpa [parityGame, next] using edge
      subst this
      exact ⟨a, rfl⟩
  let act (t : State) : ∀ i, G.Act i t :=
    if active : σ.active (.inl t) = true then (chosen t active).choose else fun i => (G.some i t).some
  have act_eq (t : State) (active : σ.active (.inl t) = true) : σ.next (.inl t) = .inr ⟨t, act t⟩ := by
    have : act t = (chosen t active).choose := dite_eq_left active
    rw [this]
    exact (chosen t active).choose_spec
  refine forcesAgain_iff_exists_strategy.mpr ⟨fun _ => act, fun p play => ?_⟩
  -- the same play in the parity game
  let q (n : ℕ) : G.Position := if n % 2 = 0 then .inl (p (n / 2)) else .inr ⟨p (n / 2), act (p (n / 2))⟩
  have even (n : ℕ) : q (2 * n) = .inl (p n) := by simp [q]
  have odd (n : ℕ) : q (2 * n + 1) = .inr ⟨p n, act (p n)⟩ := by
    have any (k m : ℕ) (half : k / 2 = m) (rest : k % 2 = 1) : q k = .inr ⟨p m, act (p m)⟩ := by
      subst half
      simp [q, rest]
    exact any _ n (by omega) (by omega)
  have moveOwn (n : ℕ) (active : σ.active (.inl (p n)) = true) :
      σ.ControlledEdge (G.parityGame C T) (.inl (p n)) (.inr ⟨p n, act (p n)⟩) :=
    ⟨by simp [parityGame], (act_eq _ active).symm⟩
  have moveOther (n : ℕ) : σ.ControlledEdge (G.parityGame C T) (.inr ⟨p n, act (p n)⟩) (.inl (p (n + 1))) :=
    ⟨by simpa [parityGame] using play.follows n, trivial⟩
  have active (n : ℕ) : σ.active (.inl (p n)) = true := by
    induction n with
    | zero => rw [play.start]; exact root
    | succ n ih => exact (valid _ ((valid _ ih).2 _ (moveOwn n ih))).2 _ (moveOther n)
  let controlled : Parity.Strategy.Play (G.parityGame C T) σ (.inl s) :=
    { state := q
      starts := by rw [show (0 : ℕ) = 2 * 0 from rfl, even, play.start]
      follows := fun n => by
        obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
        · rw [even, odd]
          exact moveOwn m (active m)
        · rw [odd, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, even]
          exact moveOther m }
  -- if the goal came only finitely often, the odd priority 1 would dominate
  by_contra rare
  rw [not_frequently, eventually_atTop] at rare
  obtain ⟨last, never⟩ := rare
  refine fair controlled ⟨1, odd_one, ?_, 2 * last, fun n late => ?_⟩
  · refine Set.infinite_of_not_bddAbove fun ⟨bound, above⟩ => ?_
    have inside : 2 * (last + bound + 1) ∈ {n | (G.parityGame C T).priority (controlled.state n) = 1} := by
      change (G.parityGame C T).priority (q _) = 1
      rw [even]
      exact ite_eq_right (never _ (by omega))
    have := above inside
    omega
  · change (G.parityGame C T).priority (q n) ≤ 1
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [even]
      exact (ite_eq_right (never m (by omega))).le
    · rw [odd]
      exact Nat.zero_le _

/-- **It is enough to check a finite certificate.** -/
theorem forcesAgain_of_check [Fintype State] [Fintype G.Position] [DecidableEq G.Position] {σ : Parity.Strategy G.Position}
    {s : State} (measure : Parity.ProgressMeasure (G.parityGame C T))
    (checked : measure.check (G.parityGame C T) σ (.inl s) = true) : G.ForcesAgain C T s :=
  forcesAgain_of_parityWinning (Parity.ProgressMeasure.parity_sound
    ((Parity.ProgressMeasure.check_eq_true_iff _ _ _ _).mp checked))

/-! ## Keeping something in repair -/

section Repair

/-- Something is in repair after a round exactly if both have worked on it. -/
def upkeep : Arena Bool Bool where
  Act _ _ := Bool
  some _ _ := inferInstance
  next _ a := a false && a true

/-- Everybody always works. -/
def work : Parity.Strategy upkeep.Position where
  active _ := true
  next
    | .inl s => .inr ⟨s, fun _ => true⟩
    | .inr choice => .inr choice

/-- The acts of two people, compared one by one. -/
def compareActs : DecidableEq (Bool → Bool) := fun a b =>
  decidable_of_iff (a false = b false ∧ a true = b true)
    ⟨fun both => funext fun i => Bool.casesOn i both.1 both.2, fun same => ⟨congrFun same false, congrFun same true⟩⟩

/-- Two people have four pairs of acts. -/
@[instance_reducible] def pairsOfActs : Fintype (Bool → Bool) :=
  letI := compareActs
  ⟨{fun _ => false, fun i => i, fun i => !i, fun _ => true}, fun a => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases one : a false <;> cases two : a true
    · exact Or.inl (funext fun i => by cases i <;> assumption)
    · exact Or.inr (Or.inl (funext fun i => by cases i <;> assumption))
    · exact Or.inr (Or.inr (Or.inl (funext fun i => by cases i <;> assumption)))
    · exact Or.inr (Or.inr (Or.inr (funext fun i => by cases i <;> assumption)))⟩

instance (s : Bool) : DecidableEq (∀ i, upkeep.Act i s) := compareActs

instance (s : Bool) : Fintype (∀ i, upkeep.Act i s) := pairsOfActs

instance : Fintype upkeep.Position := inferInstanceAs (Fintype (Bool ⊕ Σ s : Bool, ∀ i, upkeep.Act i s))

instance : DecidableEq upkeep.Position := inferInstanceAs (DecidableEq (Bool ⊕ Σ s : Bool, ∀ i, upkeep.Act i s))

/-- If all belong to the coalition, their acts decide what comes out. -/
instance (s : Bool) (a : ∀ i, upkeep.Act i s) (t : Bool) : Decidable (t ∈ upkeep.outcomes univ s a) :=
  decidable_of_iff (upkeep.next s a = t) ⟨fun here => ⟨a, fun _ _ => rfl, here⟩, fun ⟨b, same, here⟩ => by
    rw [← here, show b = a from funext fun i => same i (mem_univ i)]⟩

/-- How far it is, at most, until something is in repair if all work. -/
def distance : Parity.ProgressMeasure (upkeep.parityGame univ {true}) where
  rank _
    | .inl _ => 1
    | .inr choice => if choice.2 false && choice.2 true then 0 else 1

/-- **Together two people can always repair it again**, from a checked certificate. -/
theorem repair_again (s : Bool) : upkeep.ForcesAgain univ {true} s := by
  refine forcesAgain_of_check (σ := work) distance ?_
  cases s <;> decide +kernel

/-- **Alone nobody can**: if the other one never works, it stays broken. -/
theorem cannot_repair_alone (i : Bool) : ¬ upkeep.Forces {i} {true} false := by
  refine not_forces_iff.mpr ⟨{false}, rfl, by simp, ?_⟩
  rintro _ rfl a
  refine ⟨false, ⟨fun j => if j = i then a j else false, fun j member => ite_eq_left (mem_singleton_iff.mp member), ?_⟩,
    rfl⟩
  cases i
  · exact Bool.and_false (a false)
  · exact Bool.false_and (a true)

end Repair

end Arena

end Mettapedia.Cybernetics.Guarantees
