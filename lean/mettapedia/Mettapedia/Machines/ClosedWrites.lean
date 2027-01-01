module

public import Mettapedia.Languages.MeTTa.RankedOccursCheck
public import Mettapedia.Machines.ReadOnlyQuerySupport

/-!
# Writes independent of the current substitution

The target is free and the input substitution is acyclic. Nothing is
promised about which frame can refer to which other one. Exactly the
closed values can then be installed unconditionally without any further
information from the store. A sequence of such writes preserves all
strict rank assignments and all frame escape bits.

With one distinct source name a single observation may suffice. On the
empty substitution that name must be read by every correct decision tree,
even one promised that the input is acyclic and the target free. A caller
that already knows the source is unbound has paid for that observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ClosedWrites

open Languages.MeTTa.OSLFCore (Atom)
open Languages.MeTTa.SubstitutionAlgebra (Var Subst vars)
open Languages.MeTTa.FreshFrameOccursCheck
open Languages.MeTTa.FrameEscapeOccursCheck (EscapeStore EscapeSound mentions)
open Languages.MeTTa.RankedOccursCheck (Ranked ranked_bind_iff)
open ReadOnlyQuery

def empty : Subst := fun _ => none

theorem closed {t : Atom} (no : vars t = []) (σ : Subst) (x : Var) :
    ¬ Reaches σ t x := by
  intro path
  cases path with
  | here mem => simp [no] at mem
  | through mem _ _ => simp [no] at mem

theorem at_empty (t : Atom) (x : Var) :
    Reaches empty t x ↔ x ∈ vars t := by
  refine ⟨?_, Reaches.here⟩
  intro path
  cases path with
  | here mem => exact mem
  | through _ edge _ => cases edge

/-- Two acyclic stores differing only at one source variable. -/
theorem witness (t : Atom) (x y : Var) (seen : y ∈ vars t) (apart : x ≠ y) :
    let τ := bind empty y (.var x)
    Acyclic τ ∧ τ x = none ∧ ¬ Acyclic (bind τ x t) := by
  refine ⟨(bind_acyclic_iff empty_acyclic _ _).mpr ?_, bind_other _ _ apart,
    not_acyclic_bind_of_reaches (.through seen (bind_self _ _ _) (.here (by simp [vars])))⟩
  change ¬ Reaches empty (.var x) y
  rw [at_empty]
  simp [vars, Ne.symm apart]

theorem universal (t : Atom) (x : Var) :
    (∀ σ : Subst, Acyclic σ → σ x = none → Acyclic (bind σ x t)) ↔ vars t = [] := by
  refine ⟨?_, fun no σ ac _ => bind_acyclic_of_not_reaches ac (closed no σ x)⟩
  intro safe
  cases h : vars t with
  | nil => rfl
  | cons y ys =>
    have seen : y ∈ vars t := by simp [h]
    exfalso
    by_cases same : x = y
    · subst y
      exact not_acyclic_bind_of_reaches (.here seen) (safe empty empty_acyclic rfl)
    · obtain ⟨ac,free,bad⟩ := witness t x y seen same
      exact bad (safe _ ac free)

/-- This observation needs exactly two possible summaries. -/
theorem two_states {S : Type} (remember : Atom → S) (check : S → Bool) (x : Var)
    (correct : ∀ t, check (remember t) = true ↔
      ∀ σ : Subst, Acyclic σ → σ x = none → Acyclic (bind σ x t)) :
    remember (.symbol x) ≠ remember (.var x) := by
  intro same
  have yes := (correct (.symbol x)).mpr ((universal _ _).mpr (by simp [vars]))
  rw [same] at yes
  have no := (universal _ _).mp ((correct _).mp yes)
  simp [vars] at no

theorem closed_bit (t : Atom) (x : Var) :
    (vars t).isEmpty = true ↔
      ∀ σ : Subst, Acyclic σ → σ x = none → Acyclic (bind σ x t) := by
  simp [universal]

def install (owner : Var → Option Nat) (s : EscapeStore) :
    List (Var × Atom) → EscapeStore
  | [] => s
  | (x,t) :: rest => install owner (s.bind owner x t) rest

theorem preserve {α : Type} [Preorder α] (rank : Var → α)
    (owner : Var → Option Nat) (s : EscapeStore) (initial : Ranked rank s.σ)
    (sound : EscapeSound owner s)
    (writes : List (Var × Atom)) (valid : ∀ w ∈ writes, vars w.2 = []) :
    let out := install owner s writes
    out.escaped = s.escaped ∧ Ranked rank out.σ ∧ EscapeSound owner out := by
  induction writes generalizing s with
  | nil => exact ⟨rfl, initial, sound⟩
  | cons pair tail ih =>
    obtain ⟨x,t⟩ := pair
    have no : vars t = [] := valid (x,t) (by simp)
    have ok : Ranked rank (s.bind owner x t).σ :=
      (ranked_bind_iff initial x t).mpr (by simp [no])
    have keep : (s.bind owner x t).escaped = s.escaped := by
      funext i
      simp [EscapeStore.bind, mentions, no]
    obtain ⟨eq,ranks,flags⟩ := ih _ ok (sound.bind x t)
      (fun w h => valid w (List.mem_cons_of_mem _ h))
    exact ⟨eq.trans keep,ranks,flags⟩

theorem one_source {t : Atom} {x y : Var} (apart : x ≠ y)
    (only : ∀ v ∈ vars t, v = y) (σ : Subst) (ac : Acyclic σ)
    (leaf : ∀ u, σ y = some u → vars u = []) : Acyclic (bind σ x t) := by
  apply bind_acyclic_of_not_reaches ac
  intro path
  cases path with
  | here member => exact apart (only _ member)
  | through member edge tail =>
    rw [only _ member] at edge
    exact closed (leaf _ edge) _ _ tail

theorem required (t : Atom) (x y : Var) (mentioned : y ∈ vars t)
    (safe : x ∉ vars t) (tree : Program Var (Option Atom) Bool)
    (right : ∀ σ : Subst, Acyclic σ → σ x = none →
      ((run σ tree).answer = true ↔ Acyclic (bind σ x t))) :
    y ∈ (run empty tree).reads.map Prod.fst := by
  by_contra absent
  have apart : x ≠ y := fun eq => safe (eq.symm ▸ mentioned)
  let τ := bind empty y (.var x)
  obtain ⟨ac,free,bad⟩ := witness t x y mentioned apart
  have agree : Agrees τ (run empty tree).reads := by
    intro read mem
    have different : read.1 ≠ y := fun eq => absent (List.mem_map.mpr ⟨read, mem, eq⟩)
    exact (bind_other empty (.var x) different).trans (run_agrees empty tree _ mem)
  have ok : Acyclic (bind empty x t) :=
    (bind_acyclic_iff empty_acyclic _ _).mpr (mt (at_empty t x).mp safe)
  have succeeds := (right empty empty_acyclic rfl).mpr ok
  rw [← run_eq_of_agrees empty τ tree agree] at succeeds
  exact bad ((right τ ac free).mp succeeds)

end Mettapedia.Machines.ClosedWrites
