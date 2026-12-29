module

public import Mettapedia.Languages.MeTTa.PeTTa.LibTransformCandidates
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.UninterpretedVersions
public import Mettapedia.Logic.LP.VariantMatchingEquivalence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GroundAtomEffects
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ResourceOccupationCounting

/-!
# Matching a PeTTa kernel and allocating copies by variable-renaming class

Use the ordinary one-way PeTTa walk on the stored atoms, which may be
open. One substitution must fit every proposed row at once. After a
proposal is found, the resource question can be asked at the variant
classes of its rows. Each stored occurrence contributes one copy of its
class. The names within one open row are renamed together.

This is a class-based resource policy for positive takes and reads.
The proposal still records the original spellings. Only the allocation
and its residual bag are observed through classes. The policy can differ
from literal removal, and does not change the matching relation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.LibTransformVariantClasses

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Subst subst)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.UnifyAtoms (sig encode)
open Mettapedia.Logic.LP.VariantMatching (VariantBatch sameVariant same_variant_iff)
open Mettapedia.Languages.ProcessCalculi
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open LibTransform (Mode Footprint Store takes reads)
open LibTransformCandidates (Candidates Fit)

/-- Renaming is injective on the support of the entire atom. In
particular, two occurrences of one variable cannot be split. -/
def variants : Setoid Atom where
  r a b := VariantBatch [encode a] [encode b]
  iseqv := ⟨fun _ => VariantBatch.refl (σ := sig) _,
    fun h => VariantBatch.symm (σ := sig) h, fun h k => VariantBatch.trans (σ := sig) h k⟩

abbrev VariantClass := Quotient variants

def key (a : Atom) : VariantClass := Quotient.mk variants a

def variant (a b : Atom) : Bool := sameVariant (σ := sig) [encode a] [encode b]

theorem key_eq_iff (a b : Atom) : key a = key b ↔ VariantBatch [encode a] [encode b] :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem variant_iff (a b : Atom) : variant a b = true ↔ key a = key b :=
  (same_variant_iff (σ := sig) _ _).trans (key_eq_iff a b).symm

open scoped Classical

/-- Count rows, preserving all the occurrences of a repeated spelling. -/
def copies (s : Store) (a : Atom) := s.countP (variant a)

theorem copies_eq_count (s : Store) (a : Atom) :
    copies s a = (s.map key).count (key a) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [copies, List.map_cons, List.countP_cons, List.count_cons] at ih ⊢
    rw [ih]
    have same : (key b == key a) = variant a b := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, variant_iff]
      exact eq_comm
    rw [same]

theorem copies_eq_of_variant (s : Store) {a b : Atom} (same : key a = key b) :
    copies s a = copies s b := by
  rw [copies_eq_count, copies_eq_count, same]

/-- Every consuming port needs its own row. Any number of read ports for
the same class can use a single remaining row. -/
def demand (fp : Footprint) (a : Atom) : ℕ :=
  copies (takes fp) a + if (reads fp).any (variant a) then 1 else 0

def ports (fp : Footprint) : RuleInstance VariantClass :=
  (LibTransformStep.kernelRule fp).map key

theorem demand_eq (fp : Footprint) (a : Atom) :
    demand fp a = (ports fp).take.count (key a) +
      (if key a ∈ (ports fp).read then 1 else 0) := by
  have seen : (reads fp).any (variant a) = true ↔ key a ∈ (reads fp).map key := by
    rw [List.any_eq_true, List.mem_map]
    exact exists_congr fun b => and_congr_right fun _ => (variant_iff a b).trans eq_comm
  unfold demand
  rw [copies_eq_count, if_congr seen rfl rfl]
  rfl

/-- The arithmetic criterion includes the supply of read-only classes.
It is exactly admission at the multiset of classes. -/
theorem bag_admits_iff (s : Store) (fp : Footprint) :
    GroundAtomEffects.Admits (ports fp) (s.map key : Multiset VariantClass) ↔
      ∀ a, demand fp a ≤ copies s a := by
  constructor
  · intro admits a
    rw [demand_eq, copies_eq_count]
    split
    · rename_i read
      have spare := Multiset.mem_sub.mp (admits.reads _ read)
      simpa only [Multiset.coe_count, Nat.succ_le_iff] using spare
    · simpa only [Nat.add_zero, Multiset.coe_count] using
        Multiset.le_iff_count.mp admits.takes (key a)
  · intro enough
    have counts (c : VariantClass) :
        (ports fp).take.count c + (if c ∈ (ports fp).read then 1 else 0) ≤
          (s.map key).count c := by
      obtain ⟨a⟩ := c
      have criterion := enough a
      rw [demand_eq, copies_eq_count] at criterion
      exact criterion
    refine ⟨Multiset.le_iff_count.mpr ?_, ?_, SubstitutionAction.models_nil _ _, fun _ mem => nomatch mem⟩
    · intro c
      simp only [Multiset.coe_count]
      exact le_trans (Nat.le_add_right _ _) (counts c)
    · intro c read
      apply Multiset.mem_sub.mpr
      simpa only [Multiset.coe_count, ite_eq_left read, Nat.succ_le_iff] using counts c

section Occurrences

variable {O : Type*} [DecidableEq O] (label : O → Atom)

/-- No fresh supply hypothesis is needed to allocate the input ports.
The selection makes no rows. -/
theorem selection_iff (present : Finset O) (fp : Footprint) :
    (∃ pick : Selection O, pick.Valid (GroundAtomEffects.action VariantClass)
      (key ∘ label) (ports fp) ⟨[], present⟩) ↔
      GroundAtomEffects.Admits (ports fp) (labels (key ∘ label) present) := by
  constructor
  · rintro ⟨_, valid⟩
    exact GroundAtomEffects.admits_of_valid valid
  · intro admits
    let lab := key ∘ label
    obtain ⟨used, distinct, stored, taken⟩ := GuardedMultisetRewriting.exists_occurrences
      lab (ports fp).take present admits.takes
    have subset : used.toFinset ⊆ present := fun _ mem => stored _ (List.mem_toFinset.mp mem)
    have rest := labels_sdiff_of_subset lab subset
    rw [GuardedMultisetRewriting.labels_toFinset _ distinct, taken] at rest
    obtain ⟨kept, live, read⟩ := GuardedMultisetRewriting.exists_list_of_mem
      lab (present \ used.toFinset) (ports fp).read (fun c inside =>
        (GroundAtomEffects.mem_labels _ _).mp (rest.symm ▸ admits.reads c inside))
    have aligned {ps : List VariantClass} {os : List O} (h : os.map lab = ps) :
        List.Forall₂ (fun a o => a = lab o) ps os := by
      apply List.forall₂_map_right_iff.mp
      simpa only [List.forall₂_eq_eq_eq] using h.symm
    have nt : (ports fp).take.length = used.length := by rw [← taken, List.length_map]
    have nr : (ports fp).read.length = kept.length := by rw [← read, List.length_map]
    refine ⟨⟨used, kept, []⟩, distinct, .nil, nt, nr, rfl, ?_, ?_, fun _ mem => nomatch mem⟩
    · refine ⟨subset, ?_, ?_, by simp [Selection.commit], by simp [Selection.commit]⟩
      · intro o mem
        exact (Finset.mem_sdiff.mp (live o (List.mem_toFinset.mp mem))).1
      · apply Finset.disjoint_left.mpr
        intro o consumed keptHere
        exact (Finset.mem_sdiff.mp (live o (List.mem_toFinset.mp keptHere))).2 consumed
    · refine ⟨(), ?_⟩
      simp only [Selection.problem, SubstitutionAction.models_append]
      exact ⟨⟨⟨SubstitutionAction.models_nil _ _,
          (Selection.models_equations_iff _ _ _ nt).mpr (aligned taken)⟩,
          (Selection.models_equations_iff _ _ _ nr).mpr (aligned read)⟩, admits.tells⟩

/-- Physical ids are distinct even when their labels are variants. -/
theorem enough_iff (rows : List O) (distinct : rows.Nodup) (fp : Footprint) :
    (∃ pick : Selection O, pick.Valid (GroundAtomEffects.action VariantClass)
      (key ∘ label) (ports fp) ⟨[], rows.toFinset⟩) ↔
      ∀ a, demand fp a ≤ copies (rows.map label) a := by
  rw [selection_iff, GuardedMultisetRewriting.labels_toFinset _ distinct,
    ← bag_admits_iff, List.map_map]

/-- The selected occurrence identities may differ. The projected
remainder removes exactly the requested multiset of classes. -/
theorem residual {present : Finset O} {fp : Footprint} {pick : Selection O}
    (valid : pick.Valid (GroundAtomEffects.action VariantClass)
      (key ∘ label) (ports fp) ⟨[], present⟩) :
    labels (key ∘ label) (present \ pick.taken.toFinset) =
      labels (key ∘ label) present - ((takes fp).map key : Multiset VariantClass) := by
  obtain ⟨⟨⟩, solved⟩ := valid.consistent
  have same := (Selection.models_problem _ valid solved).2.1
  have taken : pick.taken.map (key ∘ label) = (ports fp).take := by
    have eq : List.Forall₂ Eq (ports fp).take (pick.taken.map (key ∘ label)) :=
      List.forall₂_map_right_iff.mpr same
    symm
    simpa only [List.forall₂_eq_eq_eq] using eq
  have rest := labels_sdiff_of_subset (key ∘ label) valid.occurrences.taken_subset
  change labels (key ∘ label) (present \ pick.taken.toFinset) =
    labels (key ∘ label) present - labels (key ∘ label) pick.taken.toFinset at rest
  rw [GuardedMultisetRewriting.labels_toFinset _ valid.take_distinct, taken] at rest
  exact rest

/-- Physical choices within one class. The index set consists of
occurrences, so distinct spellings and exact duplicates both contribute. -/
theorem card_choices (rows : List O) (distinct : rows.Nodup) (a : Atom) (t r : ℕ) :
    let eligible := rows.toFinset.filter fun o => variant a (label o)
    Fintype.card (ResourceOccupationCounting.MixedSelection eligible t r) =
      (copies (rows.map label) a).descFactorial t * (copies (rows.map label) a - t) ^ r := by
  intro eligible
  have count : eligible.card = copies (rows.map label) a := by
    unfold eligible copies
    rw [List.countP_eq_length_filter, List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup (distinct.filter _), List.toFinset_filter]
    rfl
  rw [ResourceOccupationCounting.card_mixed_selections, count]

theorem card_take_read (rows : List O) (distinct : rows.Nodup) (a : Atom) :
    let eligible := rows.toFinset.filter fun o => variant a (label o)
    let m := copies (rows.map label) a
    Fintype.card (ResourceOccupationCounting.MixedSelection eligible 1 1) = m * (m - 1) := by
  simpa [Nat.descFactorial] using card_choices label rows distinct a 1 1

end Occurrences

private theorem product_pos (s : Store) (g : Footprint) :
    0 < (g.map fun e => s.count e.2).prod ↔ ∀ e ∈ g, e.2 ∈ s := by
  induction g with
  | nil => simp
  | cons e g ih =>
    have pos (x y : ℕ) : 0 < x * y ↔ 0 < x ∧ 0 < y :=
      ⟨fun h => ⟨pos_of_mul_pos_left h (Nat.zero_le _), pos_of_mul_pos_right h (Nat.zero_le _)⟩,
       fun h => Nat.mul_pos h.1 h.2⟩
    simp only [List.map_cons, List.prod_cons, pos, List.count_pos_iff, ih, List.forall_mem_cons]

/-- Which literal rows a kernel can propose. The same incoming
substitution extends across all its ports. -/
theorem candidate_iff (s : Store) (pats g : Footprint) :
    g ∈ Candidates s pats ↔ Fit pats g ∧ ∀ e ∈ g, e.2 ∈ s := by
  rw [← Multiset.count_pos, LibTransformCandidates.count_candidates]
  by_cases ok : Fit pats g
  · rw [ite_eq_left ok, product_pos, and_iff_right ok]
  · simp [ok]

variable {O : Type*} [DecidableEq O]

/-- A proposal of the existing PeTTa walk that can be furnished with
physical occurrences of the requested classes. -/
def Admitted (label : O → Atom) (rows : List O) (pats g : Footprint) : Prop :=
  g ∈ Candidates (rows.map label) pats ∧
    ∃ pick : Selection O, pick.Valid (GroundAtomEffects.action VariantClass)
      (key ∘ label) (ports g) ⟨[], rows.toFinset⟩

theorem admitted_iff (label : O → Atom) (rows : List O) (distinct : rows.Nodup)
    (pats g : Footprint) :
    Admitted label rows pats g ↔
      Fit pats g ∧ (∀ e ∈ g, e.2 ∈ rows.map label) ∧
      ∀ a, demand g a ≤ copies (rows.map label) a := by
  rw [Admitted, candidate_iff, enough_iff label rows distinct, and_assoc]

/-- Joint selection without a preselected footprint. Each occurrence of
a pattern variable sees one simultaneous substitution, including when
its value is itself an open term. -/
theorem exists_admitted_iff (label : O → Atom) (rows : List O) (distinct : rows.Nodup)
    (pats : Footprint) :
    (∃ g, Admitted label rows pats g) ↔
      ∃ ρ : Subst, (∀ e ∈ pats, subst ρ e.2 ∈ rows.map label) ∧
        ∀ a, demand (pats.map fun e => (e.1, subst ρ e.2)) a ≤ copies (rows.map label) a := by
  constructor
  · rintro ⟨g, allowed⟩
    obtain ⟨⟨ρ, fit⟩, seen, enough⟩ := (admitted_iff label rows distinct pats g).mp allowed
    have eq : pats.map (fun e => (e.1, subst ρ e.2)) = g := by
      have rowsEq : List.Forall₂ Eq (pats.map (fun e => (e.1, subst ρ e.2))) g :=
        List.forall₂_map_left_iff.mpr (fit.imp fun _ _ h => Prod.ext h.1 h.2)
      simpa only [List.forall₂_eq_eq_eq] using rowsEq
    subst g
    exact ⟨ρ, fun e inside => seen _ (List.mem_map_of_mem inside), enough⟩
  · rintro ⟨ρ, seen, enough⟩
    refine ⟨_, (admitted_iff label rows distinct pats _).mpr ⟨⟨ρ, ?_⟩, ?_, enough⟩⟩
    · apply List.forall₂_map_right_iff.mpr
      exact List.forall₂_same.mpr (fun _ _ => ⟨rfl, rfl⟩)
    · exact List.forall_mem_map.mpr seen

/-- A single variable shared between a take and a read. Both proposals
must name the same atom, and the two ports need different physical rows. -/
def both (a : Atom) : Footprint := [(.take, a), (.read, a)]

theorem demand_both (a b : Atom) : demand (both a) b = if key b = key a then 2 else 0 := by
  by_cases same : variant b a = true
  · simp [demand, both, copies, same, (variant_iff b a).mp same]
  · have diff := mt (variant_iff b a).mpr same
    simp [demand, both, copies, Bool.eq_false_iff.mpr same, diff]

theorem both_iff (label : O → Atom) (rows : List O) (distinct : rows.Nodup) (x : String) :
    (∃ g, Admitted label rows (both (.var x)) g) ↔
      ∃ a ∈ rows.map label, 2 ≤ copies (rows.map label) a := by
  rw [exists_admitted_iff label rows distinct]
  constructor
  · rintro ⟨ρ, stored, enough⟩
    let a := subst ρ (.var x)
    refine ⟨a, stored _ List.mem_cons_self, ?_⟩
    have cap : demand (both a) a ≤ _ := enough a
    rwa [demand_both, ite_eq_left rfl] at cap
  · rintro ⟨a, mem, cap⟩
    refine ⟨fun _ => some a, ?_, ?_⟩
    · simp [both, subst]
      exact List.mem_map.mp mem
    · intro b
      change demand (both a) b ≤ _
      rw [demand_both]
      split
      · rename_i eq
        rwa [copies_eq_of_variant _ eq]
      · exact Nat.zero_le _

/-- On two rows, the shared-variable kernel can fire exactly when
one injective renaming carries one whole row to the other. -/
theorem two_rows_iff (a b : Atom) (x : String) :
    (∃ g, Admitted (fun i : Bool => if i then b else a) [false, true] (both (.var x)) g) ↔
      VariantBatch [encode a] [encode b] := by
  rw [both_iff _ _ (by decide), ← key_eq_iff]
  change (∃ c ∈ [a, b], 2 ≤ copies [a, b] c) ↔ key a = key b
  have aa := (variant_iff a a).mpr rfl
  constructor
  · rintro ⟨c, mem, enough⟩
    by_contra ne
    have ab := Bool.eq_false_iff.mpr (mt (variant_iff a b).mp ne)
    have ba := Bool.eq_false_iff.mpr (mt (variant_iff b a).mp (Ne.symm ne))
    have bb := (variant_iff b b).mpr rfl
    rcases List.mem_cons.mp mem with rfl | last
    · simp [copies, aa, ab] at enough
    · rw [List.mem_singleton.mp last] at enough
      simp [copies, bb, ba] at enough
  · intro same
    refine ⟨a, List.mem_cons_self, ?_⟩
    simp [copies, aa, (variant_iff a b).mpr same]

namespace Controls

def paired (x y : String) : Atom := .expression [.symbol "p", .var x, .var y]

def shared : Atom := paired "a" "a"

def renamed : Atom := paired "b" "b"

def splitRow : Atom := paired "b" "c"

/-- A consistent renaming changes the spelling but keeps a copy. Using
two names in place of the repeated name changes the class. -/
theorem aliases :
    shared ≠ renamed ∧ key shared = key renamed ∧ key shared ≠ key splitRow := by
  simp only [ne_eq, ← variant_iff]
  decide +kernel

/-- Two occurrences with different raw names really do supply two
copies for the same selected class. Literal validation would refuse. -/
theorem renamed_spare :
    Admitted (fun i : Bool => if i then renamed else shared) [false, true]
      (both (.var "x")) (both shared) ∧
    LibTransform.valid [shared, renamed] (both shared) = false := by
  constructor
  · rw [admitted_iff _ _ (by decide)]
    refine ⟨⟨fun _ => some shared, .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)⟩, ?_, ?_⟩
    · simp [both]
    · intro a
      rw [demand_both]
      split
      · rename_i eq
        rw [copies_eq_of_variant _ eq]
        decide +kernel
      · exact Nat.zero_le _
  · decide +kernel

/-- Even one common unifier for both rows does not furnish two copies.
The walk proposes the repeated row, yet no candidate for this kernel
can be assigned a take and a surviving read. -/
theorem unifiers_insufficient :
    let label := fun i : Bool => if i then splitRow else shared
    let rows := [false, true]
    let s := rows.map label
    s.length = 2 ∧
      (∃ ρ : Subst, ∀ b ∈ s, subst ρ shared = subst ρ b) ∧
      both shared ∈ Candidates s (both (.var "x")) ∧
      ¬ ∃ g, Admitted label rows (both (.var "x")) g := by
  intro label rows s
  refine ⟨rfl, ⟨fun _ => some (.symbol "value"), ?_⟩, ?_, ?_⟩
  · intro b mem
    change b ∈ [shared, splitRow] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rfl
    · rw [List.mem_singleton.mp tail]
      rfl
  · apply (candidate_iff _ _ _).mpr
    exact ⟨⟨fun _ => some shared, .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)⟩, by simp [both, s, rows, label]⟩
  · exact fun choice => aliases.2.2 ((key_eq_iff _ _).mpr ((two_rows_iff shared splitRow "x").mp choice))

end Controls

#print axioms key_eq_iff
#print axioms variant_iff
#print axioms copies_eq_count
#print axioms copies_eq_of_variant
#print axioms demand_eq
#print axioms bag_admits_iff
#print axioms selection_iff
#print axioms enough_iff
#print axioms residual
#print axioms card_choices
#print axioms card_take_read
#print axioms candidate_iff
#print axioms admitted_iff
#print axioms exists_admitted_iff
#print axioms demand_both
#print axioms both_iff
#print axioms two_rows_iff
#print axioms Controls.aliases
#print axioms Controls.renamed_spare
#print axioms Controls.unifiers_insufficient

end Mettapedia.Languages.MeTTa.PeTTa.LibTransformVariantClasses
