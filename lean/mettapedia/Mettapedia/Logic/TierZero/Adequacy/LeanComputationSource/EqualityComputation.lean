module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualitySeparation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedLibrary
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleSupport
public import Mettapedia.Languages.Lean.Spec.NatWeakHead

/-!
# Exactly when the scheduled equality equation is active

An ordinary continuation contributes no equations. In the
interleaved history the canonical equality law is available exactly
when the equality group was published. Any prefix containing
quotient installation therefore has a law outside the quotient and
natural recursor equations, for either natural elimination policy.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)

namespace SmallEquality

open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations (Places)
open Lean4Lean (recName)
open NatWeakHead (natRecZeroEq natRecSuccEq)
open BranchSchedule
open CanonicalFamilies (Group)
open DeclarationOrder (Library)

theorem zero_head : usesEqualityRecursor natRecZeroEq = false := by decide +kernel

theorem successor_head : usesEqualityRecursor natRecSuccEq = false := by decide +kernel

theorem beyond_naturals :
    ¬ (originalRule = quotEqn ∨ originalRule = natRecZeroEq ∨ originalRule = natRecSuccEq) := by
  rintro (eq | eq | eq)
  · exact different_rule eq
  · exact Bool.false_ne_true (zero_head.symm.trans (eq ▸ original_head))
  · exact Bool.false_ne_true (successor_head.symm.trans (eq ▸ original_head))

variable {xs : List Command} {t : Theory}

theorem separate_exports {i : CanonicalSchedule.Item} (absent : Entry.standard i ∉ published xs) :
    List.Disjoint (exports (.standard i)) ((published xs).flatMap exports) := by
  intro n left right
  obtain ⟨item,used,member⟩ := List.mem_flatMap.mp right
  refine apart (a := .standard i) (b := item) ?_ left member
  intro same
  cases item with
  | family => cases same
  | standard => cases same; exact absent used

theorem scheduled (large : Bool) (good : ordered [] xs = true) :
    (finalTheory large xs).equations originalRule ↔ Entry.standard .equality ∈ published xs := by
  constructor
  · intro active
    by_contra absent
    have away : List.Disjoint [recName eqName] ((published xs).flatMap exports) := by
      intro c member
      exact separate_exports absent (.tail _ (.tail _ member))
    have no := (outside_law large good away active).1
    exact Bool.false_ne_true (no.symm.trans original_head)
  · intro used
    have included := growth Theory.init (Group.equality.reference .standard)
      ((reference large).mpr good).1 (posted large used)
    exact included.laws original_computes

theorem extra_law {large : Bool} (more : Grows (finalTheory large xs) t) (good : ordered [] xs = true)
    (used : Entry.standard .quotient ∈ published xs) :
    ¬ ∀ df, t.equations df → df = quotEqn ∨ df = natRecZeroEq ∨ df = natRecSuccEq := by
  have present := required (j := .equality) good used List.mem_cons_self
  exact fun few => beyond_naturals (few _ (more.laws ((scheduled large good).mpr present)))

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {all : List Command} {old : Library N}
    (cut : Interleaving.State M D f large all xs old t)
include cut

theorem interleaved : t.equations originalRule ↔ Entry.standard .equality ∈ published xs :=
  ⟨fun law => (scheduled large cut.good).mp (cut.continued.laws law),
    fun used => cut.continued.grows.laws ((scheduled large cut.good).mpr used)⟩

theorem active_pair (used : Entry.standard .quotient ∈ published xs) :
    t.equations quotEqn ∧ t.equations originalRule :=
  ⟨cut.continued.grows.laws (authorized_quotient large cut.good used).2.2,
    (interleaved cut).mpr (required cut.good used List.mem_cons_self)⟩

theorem needs_more (used : Entry.standard .quotient ∈ published xs) :
    ¬ ∀ df, t.equations df → df = quotEqn ∨ df = natRecZeroEq ∨ df = natRecSuccEq :=
  fun few => beyond_naturals (few _ (active_pair cut used).2)

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
