module

public import Mettapedia.Languages.Lean.Spec.DestinationReads

/-!
# Pointwise and worst-case optimality on admitted libraries

The ordered scan is worst-case optimal. There is a single reader
attaining the best cost on every extension precisely for lists
with at most one destination. With two or more names, any one
could be occupied by an independent declaration while every other
name retains its former lookup.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.Destination

open _root_.Lean (Name Declaration)
open Check (Decl)
open Revision Revision.Theory
open Mettapedia.Machines.ReadOnlyQuery

variable {p : AxiomPolicy} {t u : Theory} {ds : List Decl} {r : Reader}
    {k : Name} {next : Option ConstInfo → Reader}

structure Best (p : AxiomPolicy) (t : Theory) (ds : List Decl) (r : Reader) : Prop where
  solves : Solves p t ds r
  optimal : ∀ u, History p u → Grows t u → ∀ other, Solves p t ds other → cost r u ≤ cost other u

theorem first (prior : History p t) (file : Admissible p t ds)
    (best : Best p t ds (.read k next)) (n : Name) (used : n ∈ destinations ds) : n = k := by
  obtain ⟨step, extension, blocked⟩ := file.competing prior used
  obtain ⟨_, ok, one⟩ := (negative prior file step extension blocked).1
  have short := (best.optimal _ step extension _ ok).trans one.le
  let lookup := (occupy t n).env.lookup
  have stop : (run lookup (next (lookup k))).reads = [] := by
    apply List.length_eq_zero_iff.mp
    change ((k, lookup k) :: (run lookup (next (lookup k))).reads).length ≤ 1 at short
    simpa using short
  by_contra different
  have same := Equality.same_path lookup t.env.lookup (.read k next)
    (by
      intro i hit
      simp only [Equality.addresses, run, stop, List.map_cons, List.map_nil,
        List.mem_singleton] at hit
      subst i
      exact (occupy_ne (Ne.symm different)).symm)
  have no := (best.solves _ step extension).not.mpr blocked
  apply no
  rw [same]
  exact (best.solves t prior (.refl _) |>.mpr file)

theorem simultaneous (prior : History p t) (file : Admissible p t ds) :
    (∃ r, Best p t ds r) ↔ (destinations ds).length ≤ 1 := by
  constructor
  · rintro ⟨r, best⟩
    cases r with
    | pure =>
      have lower := (positive prior file prior (.refl _) file).2 _ best.solves
      exact lower.trans (Nat.zero_le _)
    | read k next =>
      have sub : destinations ds ⊆ [k] := by
        intro n mem
        exact List.mem_singleton.mpr (first prior file best n mem)
      exact file.unique.length_le_of_subset sub
  · intro short
    refine ⟨scan (destinations ds), solves prior.valid file, ?_⟩
    intro u history more reader correct
    by_cases installed : Admissible p u ds
    · exact (scan_bound ..).trans ((positive prior file history more installed).2 reader correct)
    · exact (scan_bound ..).trans (short.trans ((negative prior file history more installed).2
        reader correct))

/-- The input is the submitted file and a history allowing it. The
competitors may access all fields of any earlier or later declaration
and only have to answer correctly on admitted extensions. -/
theorem source_optimum {raw : List Declaration} {rules : List Equation} {fuel : Nat}
    (prior : History p t) (table : Core.Complete t rules)
    (yes : checkValues p rules fuel t raw = .ok ds) :
    Solves p t ds (scan (destinations ds)) ∧
    (∀ u, History p u → Grows t u → cost (scan (destinations ds)) u ≤ (destinations ds).length) ∧
    (∀ r, Solves p t ds r → (destinations ds).length ≤ cost r t) ∧
    ((∃ r, Best p t ds r) ↔ (destinations ds).length ≤ 1) := by
  have file : Admissible p t ds := publications prior table yes
  exact ⟨solves prior.valid file, fun _ _ _ => scan_bound ..,
    (positive prior file prior (.refl _) file).2, simultaneous prior file⟩

end Mettapedia.Languages.Lean.Spec.Source.Destination
