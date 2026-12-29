module

public import Mettapedia.Machines.ConstraintPropagation.DistinctDomains
public import Mettapedia.Machines.ConstraintPropagation.DomainProjection
public import Mathlib.Logic.Relation

/-!
# Supported choices in an all-different relation

Fix one system of distinct representatives. A choice is supported when
some system uses it. Its obstruction is a tight set of other questions
that consumes the whole pool containing the chosen value.

The same test can be made by following replacements in the fixed
matching. This is the alternating path criterion of J.-C. Régin,
*A Filtering Algorithm for Constraints of Difference in CSPs* (1994),
with the matched edges contracted. The proofs use Hall's condition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.DistinctDomains

variable {Q V : Type*} [DecidableEq V] (D : Q → Finset V)

/-- The value can participate in a simultaneous choice for all questions. -/
def Supported (q : Q) (v : V) : Prop := ∃ w ∈ Solutions D, w q = v

/-- A representative may be replaced by any other member of its menu. -/
def Replacement (m : Q → V) (x y : V) : Prop := ∃ i, m i = x ∧ y ∈ D i

variable {m : Q → V} {q : Q} {v : V}

omit [DecidableEq V] in
/-- A positive answer survives precisely the edits preserving this
assignment's edges, if the same assignment is to serve as the witness. -/
theorem recheck_matching (ok : m ∈ Solutions D) (E : Q → Finset V) :
    m ∈ Solutions E ↔ ∀ i, m i ∈ E i :=
  ⟨fun h => h.2, fun kept => ⟨ok.1, kept⟩⟩

omit [DecidableEq V] in
/-- A failed positive answer has lost at least one of the chosen edges.
The row witnessing the loss need not be the row in the question. -/
theorem lost_support (ok : m ∈ Solutions D) (E : Q → Finset V)
    (lost : ¬ Supported E q (m q)) : ∃ i, m i ∈ D i ∧ m i ∉ E i := by
  by_contra! h
  exact lost ⟨m, (recheck_matching D ok E).mpr (fun i => h i (ok.2 i)), rfl⟩

/-- A negative certificate uses complete menus only on its named rows.
Arbitrary edits are allowed elsewhere. Even within those rows, changes
that keep all choices inside the certified pool are harmless. -/
theorem shortage_of_cover (s : Finset Q) (pool : Finset V)
    (covered : ∀ i ∈ s, D i ⊆ pool) (short : pool.card < s.card) :
    Solutions D = ∅ := by
  refine (impossible_iff D).mpr ⟨s, lt_of_le_of_lt (Finset.card_le_card ?_) short⟩
  exact Finset.biUnion_subset.mpr covered

/-- The pool need only bound the current menus from above. They may
have shrunk since the tight set was found. -/
theorem matching_cover (ok : m ∈ Solutions D) (s : Finset Q) (pool : Finset V)
    (covered : ∀ i ∈ s, D i ⊆ pool) (tight : pool.card = s.card) :
    s.image m = pool := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact covered i hi (ok.2 i)
  · rw [tight, Finset.card_image_of_injective _ ok.1]

/-- Rechecking an exclusion needs neither feasibility of the edited
family nor a new matching. The offered pair is tested separately. -/
theorem excluded_of_cover (s : Finset Q) (pool : Finset V)
    (covered : ∀ i ∈ s, D i ⊆ pool) (tight : pool.card = s.card)
    (outside : q ∉ s) (inside : v ∈ pool) : ¬ Supported D q v := by
  rintro ⟨w, hw, rfl⟩
  rw [← matching_cover D hw s pool covered tight] at inside
  obtain ⟨i, hi, e⟩ := Finset.mem_image.mp inside
  exact outside (hw.1 e ▸ hi)

/-- Every matching uses the entire pool of a tight set. -/
theorem matching_image (ok : m ∈ Solutions D) (s : Finset Q)
    (tight : (s.biUnion D).card = s.card) : s.image m = s.biUnion D :=
  matching_cover D ok s _ (fun i hi _ ha => Finset.mem_biUnion.mpr ⟨i, hi, ha⟩) tight

variable [DecidableEq Q]

/-- Every deletion has a tight-set explanation. Feasibility before the
pin is essential to obtain equality of the two cardinalities. -/
theorem unsupported_iff_tight (ok : m ∈ Solutions D) (available : v ∈ D q) :
    ¬ Supported D q v ↔
      ∃ s : Finset Q, q ∉ s ∧ (s.biUnion D).card = s.card ∧ v ∈ s.biUnion D := by
  constructor
  · intro unsupported
    have empty : Solutions (pin D q v) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨fits, chose⟩ := (mem_pin D).mp hw
      exact unsupported ⟨w, fits, chose⟩
    obtain ⟨s, short⟩ := (impossible_iff _).mp empty
    unfold Shortage at short
    let t := s.erase q
    have sub : t.biUnion D ⊆ s.biUnion (pin D q v) := by
      intro a ha
      obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
      exact Finset.mem_biUnion.mpr ⟨i, mem, by simpa [pin, ne] using h⟩
    have lower : t.card ≤ (t.biUnion D).card := by
      rw [← Finset.card_image_of_injective t ok.1]
      apply Finset.card_le_card
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_biUnion.mpr ⟨i, hi, ok.2 i⟩
    have le := Finset.card_le_card sub
    have inside : q ∈ s := by
      by_contra absent
      have eq : t = s := Finset.erase_eq_of_notMem absent
      rw [eq] at lower le
      omega
    have size : t.card + 1 = s.card := Finset.card_erase_add_one inside
    have equal : t.biUnion D = s.biUnion (pin D q v) :=
      Finset.eq_of_subset_of_card_le sub (by omega)
    refine ⟨t, Finset.notMem_erase _ _, by omega, ?_⟩
    rw [equal]
    exact Finset.mem_biUnion.mpr ⟨q, inside, by simp [pin, available]⟩
  · rintro ⟨s, outside, tight, used⟩ ⟨w, valid, rfl⟩
    rw [← matching_image D valid s tight] at used
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp used
    exact outside (valid.1 e ▸ hi)

/-- The strongest unary narrowing under injectivity keeps precisely
the offered values outside all pools reserved by other positions. -/
theorem projected_iff_unreserved (ok : m ∈ Solutions D) :
    v ∈ DomainProjection.project {w : Q → V | Function.Injective w} D q ↔
      v ∈ D q ∧ ∀ s : Finset Q, q ∉ s → (s.biUnion D).card = s.card → v ∉ s.biUnion D := by
  rw [DomainProjection.mem_project]
  change Supported D q v ↔ _
  constructor
  · intro h
    have available : v ∈ D q := by
      obtain ⟨w, hw, rfl⟩ := h
      exact hw.2 q
    exact ⟨available, fun s outside tight used =>
      (unsupported_iff_tight D ok available).mpr ⟨s, outside, tight, used⟩ h⟩
  · rintro ⟨available, free⟩
    by_contra blocked
    obtain ⟨s, outside, tight, used⟩ := (unsupported_iff_tight D ok available).mp blocked
    exact free s outside tight used

variable [Fintype Q]

omit [DecidableEq Q] in
/-- Menus large enough for every question cannot occur in a deficient
set. Feasibility can be decided on the remaining questions alone. -/
theorem small_shortage_iff :
    Solutions D = ∅ ↔ ∃ s : Finset Q, Shortage D s ∧
      ∀ i ∈ s, (D i).card < Fintype.card Q := by
  rw [impossible_iff]
  refine ⟨?_, fun ⟨s, h, _⟩ => ⟨s, h⟩⟩
  rintro ⟨s, short⟩
  refine ⟨s, short, ?_⟩
  intro i hi
  have sub : D i ⊆ s.biUnion D := fun _ h => Finset.mem_biUnion.mpr ⟨i, hi, h⟩
  exact ((Finset.card_le_card sub).trans_lt short).trans_le (Finset.card_le_univ s)

/-- Only small menus are needed to explain a deletion. A menu with
at least as many choices as there are questions can stay symbolic. -/
theorem small_reason (ok : m ∈ Solutions D) (available : v ∈ D q)
    (no : ¬ Supported D q v) :
    ∃ s : Finset Q, q ∉ s ∧ (s.biUnion D).card = s.card ∧ v ∈ s.biUnion D ∧
      ∀ i ∈ s, (D i).card < Fintype.card Q := by
  obtain ⟨s, outside, tight, used⟩ := (unsupported_iff_tight D ok available).mp no
  refine ⟨s, outside, tight, used, ?_⟩
  intro i hi
  have sub : D i ⊆ s.biUnion D := fun _ h => Finset.mem_biUnion.mpr ⟨i, hi, h⟩
  have strict : s ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _, ?_⟩
    exact fun h => outside (h (Finset.mem_univ _))
  exact (Finset.card_le_card sub).trans_lt
    (by rw [tight, ← Finset.card_univ]; exact Finset.card_lt_card strict)

/-- Starting at a proposed value, the replacements either reach a
spare value or return to the representative being released. Otherwise
all the reached values are reserved by other questions. -/
theorem supported_iff_replacement (ok : m ∈ Solutions D) (available : v ∈ D q) :
    Supported D q v ↔ ∃ z, Relation.ReflTransGen (Replacement D m) v z ∧
      (z = m q ∨ z ∉ Set.range m) := by
  classical
  constructor
  · intro yes
    by_contra stuck
    have held : ∀ z, Relation.ReflTransGen (Replacement D m) v z →
        z ≠ m q ∧ z ∈ Set.range m := by
      intro z path
      refine ⟨fun h => stuck ⟨z, path, .inl h⟩, ?_⟩
      by_contra free
      exact stuck ⟨z, path, .inr free⟩
    let s := Finset.univ.filter fun i => Relation.ReflTransGen (Replacement D m) v (m i)
    have mem (i : Q) : i ∈ s ↔ Relation.ReflTransGen (Replacement D m) v (m i) := by
      simp [s]
    have used (z : V) (path : Relation.ReflTransGen (Replacement D m) v z) :
        z ∈ s.image m := by
      obtain ⟨i, rfl⟩ := (held z path).2
      exact Finset.mem_image.mpr ⟨i, (mem i).mpr path, rfl⟩
    have full : s.biUnion D = s.image m := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp hz
        exact used z (((mem i).mp hi).tail ⟨i, rfl, h⟩)
      · intro hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_biUnion.mpr ⟨i, hi, ok.2 i⟩
    apply (unsupported_iff_tight D ok available).mpr _ yes
    exact ⟨s, fun h => (held _ ((mem q).mp h)).1 rfl,
      by rw [full, Finset.card_image_of_injective _ ok.1],
      by rw [full]; exact used v .refl⟩
  · rintro ⟨z, path, escape⟩
    by_contra no
    obtain ⟨s, outside, tight, used⟩ := (unsupported_iff_tight D ok available).mp no
    have equal := matching_image D ok s tight
    have reached : z ∈ s.biUnion D := by
      clear escape
      induction path with
      | refl => exact used
      | tail _ step ih =>
        rw [← equal] at ih
        obtain ⟨i, hi, e⟩ := Finset.mem_image.mp ih
        obtain ⟨j, h, choice⟩ := step
        exact Finset.mem_biUnion.mpr ⟨j, ok.1 (e.trans h.symm) ▸ hi, choice⟩
    rw [← equal] at reached
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp reached
    exact escape.elim (fun h => outside (ok.1 h ▸ hi)) (fun free => free ⟨i, rfl⟩)

omit [Fintype Q] [DecidableEq Q] in
/-- A value cannot be spared for an extra question exactly when some
tight set already consumes it. -/
theorem reserved_iff_tight (ok : m ∈ Solutions D) :
    (∀ w ∈ Solutions D, v ∈ Set.range w) ↔
      ∃ s : Finset Q, (s.biUnion D).card = s.card ∧ v ∈ s.biUnion D := by
  classical
  constructor
  · intro reserved
    let less := fun i => (D i).erase v
    have empty : Solutions less = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨inj, fits⟩
      have valid : w ∈ Solutions D :=
        ⟨inj, fun i => (Finset.mem_erase.mp (fits i)).2⟩
      obtain ⟨i, e⟩ := reserved w valid
      exact (Finset.mem_erase.mp (fits i)).1 e
    obtain ⟨s, short⟩ := (impossible_iff _).mp empty
    have sub : s.image m ⊆ s.biUnion D := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_biUnion.mpr ⟨i, hi, ok.2 i⟩
    have lower := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ ok.1] at lower
    have less_eq : s.biUnion less = (s.biUnion D).erase v := by
      ext a
      simp [less, and_left_comm, exists_and_left]
    unfold Shortage at short
    rw [less_eq] at short
    have has : v ∈ s.biUnion D := by
      by_contra absent
      rw [Finset.erase_eq_of_notMem absent] at short
      omega
    have card := Finset.card_erase_add_one has
    exact ⟨s, by omega, has⟩
  · rintro ⟨s, tight, used⟩ w valid
    rw [← matching_image D valid s tight] at used
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp used
    exact ⟨i, rfl⟩

namespace SupportExamples

def menus : Fin 3 → Finset ℕ := fun i => if i = 2 then {0, 1, 2, 3} else {0, 1}

private theorem example_fit : (fun i : Fin 3 => i.val) ∈ Solutions menus := by
  refine ⟨fun _ _ h => Fin.ext h, ?_⟩
  change ∀ i : Fin 3, i.val ∈ menus i
  decide

/-- A tight pair excludes two edges of the last row. Its matched
edge and its edge to an unused value both remain. -/
theorem alternatives :
    ¬ Supported menus 2 0 ∧ Supported menus 2 2 ∧ Supported menus 2 3 := by
  refine ⟨(unsupported_iff_tight menus example_fit (by decide)).mpr
            ⟨{0, 1}, by decide, by decide, by decide⟩,
          ⟨_, example_fit, rfl⟩, ?_⟩
  apply (supported_iff_replacement menus example_fit (by decide)).mpr
  refine ⟨3, .refl, .inr ?_⟩
  rintro ⟨i, hi⟩
  exact (Nat.ne_of_lt i.isLt) hi

/-- An edit to a blocker can invalidate an exclusion while the queried
menu remains untouched. Giving the first row 2 frees 0 for the last. -/
theorem released :
    let E := fun i : Fin 3 => if i = 0 then insert 2 (menus i) else menus i
    E 2 = menus 2 ∧ ¬ Supported menus 2 0 ∧ Supported E 2 0 := by
  refine ⟨by decide, alternatives.1, fun i => 2 - i.val, ⟨?_, ?_⟩, rfl⟩
  · intro i j h
    change 2 - i.val = 2 - j.val at h
    apply Fin.ext
    omega
  · decide

end SupportExamples

end Mettapedia.Machines.ConstraintPropagation.DistinctDomains
