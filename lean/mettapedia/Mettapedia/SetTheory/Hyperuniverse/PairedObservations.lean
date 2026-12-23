module

public import Mettapedia.SetTheory.Hyperuniverse.ContinuousFamily

/-!
# Keeping both coordinates of a compact observation

Kuratowski pairs implement a particular dependent-sum presentation in the
compact hyperuniverse. A relation has exactly this representation iff its
graph is closed. This is stronger than asking for a code of the right size.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PairedObservations

open Set Topology TopologicalSpace

noncomputable section

/-- Two points in the material reading. -/
def two (x y : N) : N := fixedHomeo.symm (({x} : Compacts N) ⊔ {y})

/-- The order matters even though neither brace has an order. -/
def pack (p : N × N) : N := two (two p.1 p.1) (two p.1 p.2)

theorem mem_two (x y z : N) : member z (two x y) ↔ z = x ∨ z = y := by
  simp [member, two, or_comm]

theorem continuous_two : Continuous (fun p : N × N => two p.1 p.2) :=
  fixedHomeo.symm.continuous.comp
    ((Compacts.continuous_singleton.comp continuous_fst).sup
      (Compacts.continuous_singleton.comp continuous_snd))

theorem continuous_pack : Continuous pack :=
  continuous_two.comp ((continuous_two.comp (continuous_fst.prodMk continuous_fst)).prodMk
    continuous_two)

theorem proj_two (n : ℕ) (x y : N) :
    (proj (n+1) (two x y) : Set (Stage n)) = {proj n x, proj n y} := by
  change (Compacts.map (proj n) (proj_continuous n)
    (({x} : Compacts N) ⊔ {y}) : Set (Stage n)) = _
  rw [Compacts.coe_map, Compacts.coe_sup, Compacts.coe_singleton, Compacts.coe_singleton,
    Set.image_union, Set.image_singleton, Set.image_singleton, Set.singleton_union]

private theorem two_eq (n : ℕ) (x y u v : N) :
    proj (n+1) (two x y) = proj (n+1) (two u v) ↔
      (proj n x = proj n u ∧ proj n y = proj n v) ∨
      (proj n x = proj n v ∧ proj n y = proj n u) := by
  rw [← Set.pair_eq_pair_iff, ← proj_two, ← proj_two]
  exact ⟨fun h => congrArg (fun t : Compacts (Stage n) => (t : Set (Stage n))) h,
    Compacts.ext⟩

/-- Two extra membership levels are sufficient to recover both reports,
and observing the encoding discloses nothing more at that resolution. -/
theorem proj_pack (n : ℕ) (p q : N × N) :
    proj (n+2) (pack p) = proj (n+2) (pack q) ↔
    proj n p.1 = proj n q.1 ∧ proj n p.2 = proj n q.2 := by
  rw [pack, pack, two_eq (n+1)]
  rw [two_eq n, two_eq n, two_eq n, two_eq n]
  grind

theorem pack_injective : Function.Injective pack := by
  intro p q hpq
  have eq (n : ℕ) := (proj_pack n p q).mp (congrArg (proj (n+2)) hpq)
  exact Prod.ext (N.ext (funext fun n => (eq n).1)) (N.ext (funext fun n => (eq n).2))

/-- Canonical material representation, with no unused members. -/
def relationCode {s : Set (N × N)} (hs : IsClosed s) : N :=
  codeOfClosed (hs.isCompact.image continuous_pack).isClosed

theorem mem_relationCode {s : Set (N × N)} (hs : IsClosed s) (p : N × N) :
    member (pack p) (relationCode hs) ↔ p ∈ s := by
  rw [relationCode, member_codeOfClosed]
  exact pack_injective.mem_set_image

/-- Even allowing unrelated members in a proposed code cannot recover a
nonclosed relation by exact pair lookups. -/
theorem representable_iff_closed (s : Set (N × N)) :
    (∃ c : N, ∀ p : N × N, member (pack p) c ↔ p ∈ s) ↔ IsClosed s := by
  constructor
  · rintro ⟨c, hc⟩
    have e : s = pack ⁻¹' {z | member z c} := Set.ext fun p => (hc p).symm
    rw [e]
    exact (isClosed_members c).preimage continuous_pack
  · exact fun hs => ⟨relationCode hs, mem_relationCode hs⟩

/-- The first coordinate chooses which second coordinates may occur. -/
def fiberGraph (a : N) (B : {x : N // member x a} → N) : Set (N × N) :=
  {p | ∃ h : member p.1 a, member p.2 (B ⟨p.1, h⟩)}

theorem closed_fiberGraph (a : N) (B : {x : N // member x a} → N) (hB : Continuous B) :
    IsClosed (fiberGraph a B) := by
  let D := {x : N // member x a}
  let inc : D × N → N × N := Prod.map Subtype.val id
  have hinc : IsClosedEmbedding inc :=
    (isClosed_members a).isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id
  have h : IsClosed {p : D × N | member p.2 (B p.1)} :=
    isClosed_member_rel.preimage (continuous_snd.prodMk (hB.comp continuous_fst))
  have e : fiberGraph a B = inc '' {p : D × N | member p.2 (B p.1)} := by
    ext p
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨(⟨p.1, hx⟩, p.2), hy, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.1.property, hq⟩
  rw [e]
  exact hinc.isClosedMap _ h

/-- A dependent sum with a prescribed encoding, not just some bijection. -/
def sigmaEquiv {a : N} {B : {x : N // member x a} → N}
    (h : IsClosed (fiberGraph a B)) :
    (Σ x : {x : N // member x a}, {y : N // member y (B x)}) ≃
      {z : N // member z (relationCode h)} :=
  Equiv.ofBijective
    (fun p => ⟨pack (p.1.val, p.2.val),
      (mem_relationCode h _).2 ⟨p.1.property, p.2.property⟩⟩) (by
        constructor
        · intro p q hpq
          have e : (p.1.val, p.2.val) = (q.1.val, q.2.val) :=
            pack_injective (congrArg Subtype.val hpq)
          exact depSum_ext (congrArg Prod.fst e) (congrArg Prod.snd e)
        · rintro ⟨z, hz⟩
          rw [relationCode, member_codeOfClosed] at hz
          obtain ⟨p, ⟨hx, hy⟩, rfl⟩ := hz
          exact ⟨⟨⟨p.1, hx⟩, p.2, hy⟩, rfl⟩)

theorem sigmaEquiv_apply {a : N} {B : {x : N // member x a} → N}
    (h : IsClosed (fiberGraph a B))
    (p : Σ x : {x : N // member x a}, {y : N // member y (B x)}) :
    (sigmaEquiv h p).val = pack (p.1.val, p.2.val) := rfl

/-- Continuity of the indexing map is sufficient but not necessary:
the jumping family has only one admissible pair. -/
theorem jump_graph : fiberGraph univSet jumpFamily = {(fullThread, quine)} := by
  ext ⟨x, y⟩
  simp only [fiberGraph, Set.mem_ofPred, Set.mem_singleton_iff, Prod.mk.injEq]
  by_cases hx : x = fullThread
  · simp [hx, jumpFamily, member_quine, member_univ]
  · simp [hx, jumpFamily, member_empty]

example : ¬ Continuous jumpFamily ∧ IsClosed (fiberGraph univSet jumpFamily) :=
  ⟨not_continuous_jumpFamily, by rw [jump_graph]; exact isClosed_singleton⟩

/-- Deleting the limit pair can destroy representability, even if the
second coordinate only ever takes a single value. -/
theorem missing_limit :
    ¬ ∃ c : N, ∀ p : N × N, member (pack p) c ↔ p.1 ≠ fullThread ∧ p.2 = quine := by
  intro h
  have hc := (representable_iff_closed {p | p.1 ≠ fullThread ∧ p.2 = quine}).mp h
  have hm : (fullThread, quine) ∈ {p : N × N | p.1 ≠ fullThread ∧ p.2 = quine} :=
    hc.mem_of_tendsto (tendsto_almostFull.prodMk_nhds tendsto_const_nhds)
      (Filter.Eventually.of_forall fun k => ⟨almostFull_ne_full k, rfl⟩)
  exact hm.1 rfl

/-- Two closed populations of possible runs. A sensor may hide state;
the coordinates retain the runs, rather than only the sensor readings. -/
def compatiblePairs (a b : N) (sensor : N → N) (n : ℕ) : Set (N × N) :=
  {p | member p.1 a ∧ member p.2 b ∧ proj n (sensor p.1) = proj n (sensor p.2)}

theorem closed_compatiblePairs (a b : N) {sensor : N → N} (hc : Continuous sensor) (n : ℕ) :
    IsClosed (compatiblePairs a b sensor n) :=
  ((isClosed_members a).preimage continuous_fst).inter
    (((isClosed_members b).preimage continuous_snd).inter
      (isClosed_eq ((proj_continuous n).comp (hc.comp continuous_fst))
                   ((proj_continuous n).comp (hc.comp continuous_snd))))

theorem compatiblePairs_decreasing (a b : N) (sensor : N → N) (n : ℕ) :
    compatiblePairs a b sensor (n+1) ⊆ compatiblePairs a b sensor n := by
  rintro p ⟨ha, hb, he⟩
  refine ⟨ha, hb, ?_⟩
  exact ((sensor p.1).compat n).symm.trans
    ((congrArg (bond n) he).trans ((sensor p.2).compat n))

/-- The order of quantifiers matters. Different pairs may witness each
depth; compactness gives one pair that works at every depth. -/
theorem ambiguous_iff (a b : N) {sensor : N → N} (hc : Continuous sensor) :
    (∀ n, (compatiblePairs a b sensor n).Nonempty) ↔
      ∃ x y, member x a ∧ member y b ∧ sensor x = sensor y := by
  constructor
  · intro hn
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      _ (compatiblePairs_decreasing a b sensor) hn (closed_compatiblePairs a b hc 0).isCompact
      (closed_compatiblePairs a b hc)
    have h := Set.mem_iInter.mp hp
    exact ⟨p.1, p.2, (h 0).1, (h 0).2.1, N.ext (funext fun n => (h n).2.2)⟩
  · rintro ⟨x, y, hx, hy, eq⟩ n
    exact ⟨(x, y), hx, hy, congrArg (proj n) eq⟩

/-- No shared full reading iff a *single* finite depth separates all
pairs, not just a possibly different depth for each individual pair. -/
theorem separates_iff (a b : N) {sensor : N → N} (hc : Continuous sensor) :
    (∀ x y, member x a → member y b → sensor x ≠ sensor y) ↔
      ∃ n, compatiblePairs a b sensor n = ∅ := by
  constructor
  · intro sep
    by_contra! h
    obtain ⟨x, y, hx, hy, e⟩ :=
      (ambiguous_iff a b hc).mp h
    exact sep x y hx hy e
  · rintro ⟨n, hn⟩ x y hx hy e
    have pair : (x,y) ∈ compatiblePairs a b sensor n := ⟨hx, hy, congrArg (proj n) e⟩
    exact Set.notMem_empty _ (hn ▸ pair)

/-- The compactness assumption cannot be dropped. A different truncated
run can agree at each horizon without any complete run in common. -/
theorem missing_run :
    (∀ n, ∃ x ∈ Set.range almostFull, proj n x = proj n fullThread) ∧
      fullThread ∉ Set.range almostFull := by
  constructor
  · intro n
    have h := ((proj_continuous n).tendsto _).comp tendsto_almostFull
    have hd : {proj n fullThread} ∈ 𝓝 (proj n fullThread) :=
      (isOpen_discrete _).mem_nhds rfl
    obtain ⟨k, hk⟩ := (h.eventually hd).exists
    exact ⟨_, ⟨k, rfl⟩, hk⟩
  · rintro ⟨k, hk⟩
    exact almostFull_ne_full k hk

end

end Mettapedia.SetTheory.Hyperuniverse.PairedObservations
