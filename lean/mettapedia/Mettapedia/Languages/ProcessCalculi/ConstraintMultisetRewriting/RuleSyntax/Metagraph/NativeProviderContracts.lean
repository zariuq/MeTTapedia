module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.StructuralBreadthFirst

/-! # Native provider, packed-word, projection-move, and canonical-order specifications

Formalizes three runtime-to-theory boundaries between a native term/space
provider and budgeted structural exploration (`StructuralBreadthFirst`):

1. **Packed-word and biased-ID sentinel domain (`PackedWord`):** exact unsigned
   32/64-bit pack/unpack laws and sentinel separation for biased `AtomId + 1`
   carriers (excluding both `0` empty/invalid and `0xFFFFFFFF` open-head),
   paired with negative controls for `0xFFFFFFFE`, `0xFFFFFFFF`, unbiased `0`,
   and unmasked 64-bit casts retaining upper words.
2. **Checked vs. unchecked native projection movers (`ProjectionMove`):** proves
   that status-checked additions with refusal invalidation preserve bag/hash
   synchronization and discharge the `cover` hypothesis of
   `StructuralBreadthFirst.stores_agree` and `metered_agree`, whereas an
   unchecked void add that advances ledger hashes on refused writes desynchronizes
   published rows from the matching ledger hash.
3. **Order-isomorphic exploration and allocator-order sensitivity (`CanonicalOrder`):**
   lifts order isomorphisms across `StructuralBreadthFirst.explore` and `tick`,
   proves raw-ID canonical selection is invariant under order-preserving
   providers, and formalizes the `edge(a,b)` / `edge(b,b)` counterexample
   showing that raw term-ID tie-breaking produces final states inequivalent
   even modulo bijective vertex renaming. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NativeProviderContracts
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.StructuralBreadthFirst

/-! ## 1. Packed-word and biased-ID sentinel domain -/

namespace PackedWord

def emptySlot : UInt32 := 0
def tcPlanOpen : UInt32 := UInt32.ofNat (2^32 - 1)
def maxBiasedAtomId : Nat := 2^32 - 3

/-- Biased `AtomId + 1` encoding that reserves both `emptySlot` (`0`) and
`tcPlanOpen` (`0xFFFFFFFF`). -/
def encodeBiased? (id : UInt32) : Option UInt32 :=
  if id.toNat ≤ maxBiasedAtomId then some (id + 1) else none

def decodeBiased? (w : UInt32) : Option UInt32 :=
  if w ≠ emptySlot ∧ w ≠ tcPlanOpen then some (w - 1) else none

/-- Explicit width-independent packing of two 32-bit unsigned fields into 64 bits. -/
def pack64 (hi lo : UInt32) : UInt64 :=
  (hi.toUInt64 <<< 32) ||| lo.toUInt64

def unpackLow32 (w : UInt64) : UInt32 :=
  (w &&& UInt64.ofNat (2^32 - 1)).toUInt32

def unpackHigh32 (w : UInt64) : UInt32 :=
  (w >>> 32).toUInt32

/-- Models a naive `(TcTerm)packed` cast after widening `TcTerm` to 64 bits
without masking off the upper 32-bit word. -/
def widenedNaiveCast (w : UInt64) : UInt64 := w

theorem encodeBiased?_disjoint_sentinels {id w : UInt32}
    (h : encodeBiased? id = some w) : w ≠ emptySlot ∧ w ≠ tcPlanOpen := by
  unfold encodeBiased? at h
  split_ifs at h with hle
  · injection h with hw
    subst hw
    have hNat : (id + 1).toNat = id.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one]
      have : id.toNat + 1 < 2^32 := by unfold maxBiasedAtomId at hle; omega
      exact Nat.mod_eq_of_lt this
    constructor
    · intro h0
      have := congrArg UInt32.toNat h0
      rw [hNat] at this
      change id.toNat + 1 = 0 at this
      omega
    · intro hmax
      have := congrArg UInt32.toNat hmax
      rw [hNat] at this
      change id.toNat + 1 = (UInt32.ofNat (2^32 - 1)).toNat at this
      have hOpen : (UInt32.ofNat (2^32 - 1)).toNat = 2^32 - 1 := by decide
      rw [hOpen] at this
      unfold maxBiasedAtomId at hle
      omega

theorem decodeBiased?_encodeBiased? {id w : UInt32}
    (h : encodeBiased? id = some w) : decodeBiased? w = some id := by
  have ⟨hne0, hneMax⟩ := encodeBiased?_disjoint_sentinels h
  unfold encodeBiased? at h
  split_ifs at h with hle
  · injection h with hw
    subst hw
    unfold decodeBiased?
    simp only [hne0, hneMax, and_self, ne_eq, not_false_eq_true, ite_true]
    congr 1
    apply UInt32.eq_of_toBitVec_eq
    have hNat : (id + 1).toNat = id.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one]
      unfold maxBiasedAtomId at hle
      exact Nat.mod_eq_of_lt (by omega)
    apply BitVec.eq_of_toNat_eq
    change ((id + 1) - 1).toNat = id.toNat
    rw [UInt32.toNat_sub_of_le]
    · rw [hNat, UInt32.toNat_one]; omega
    · show (1 : UInt32).toNat ≤ (id + 1).toNat
      rw [hNat, UInt32.toNat_one]; omega

theorem encodeBiased?_decodeBiased? {w id : UInt32}
    (h : decodeBiased? w = some id) : encodeBiased? id = some w := by
  unfold decodeBiased? at h
  split_ifs at h with hne
  · injection h with hid
    subst hid
    have hwLtSize : w.toNat < 2^32 := w.toBitVec.isLt
    have hwPos : 1 ≤ w.toNat := by
      have h0 : w.toNat ≠ 0 := fun hz =>
        hne.1 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa [emptySlot] using hz)))
      omega
    have hwLt : w.toNat < 2^32 - 1 := by
      have hneOpen : w.toNat ≠ 2^32 - 1 := fun hm =>
        hne.2 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa [tcPlanOpen] using hm)))
      omega
    have hSub : (w - 1).toNat = w.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le]
      · rfl
      · show (1 : UInt32).toNat ≤ w.toNat; simpa using hwPos
    have hLe : (w - 1).toNat ≤ maxBiasedAtomId := by unfold maxBiasedAtomId; omega
    unfold encodeBiased?
    simp only [hLe, ite_true]
    congr 1
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change ((w - 1) + 1).toNat = w.toNat
    rw [UInt32.toNat_add, hSub, UInt32.toNat_one]
    have : w.toNat - 1 + 1 = w.toNat := by omega
    rw [this, Nat.mod_eq_of_lt hwLtSize]

theorem encodeBiased?_injective {id₁ id₂ w : UInt32}
    (h₁ : encodeBiased? id₁ = some w) (h₂ : encodeBiased? id₂ = some w) : id₁ = id₂ := by
  have d₁ := decodeBiased?_encodeBiased? h₁
  have d₂ := decodeBiased?_encodeBiased? h₂
  rw [d₁] at d₂
  exact Option.some.inj d₂

private theorem mask32_getLsbD (i : Nat) :
    (UInt64.ofNat (2^32 - 1)).toBitVec.getLsbD i = decide (i < 32) := by
  change (BitVec.ofNat 64 (2^32 - 1)).getLsbD i = decide (i < 32)
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 32
  · have h64 : i < 64 := by omega
    simp [h, h64]
  · simp [h]

theorem unpackLow32_pack64 (hi lo : UInt32) : unpackLow32 (pack64 hi lo) = lo := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  unfold unpackLow32 pack64
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_and, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_or, mask32_getLsbD]
  have hi64 : i < 64 := by omega
  simp [hiLt, hi64]

theorem unpackHigh32_pack64 (hi lo : UInt32) : unpackHigh32 (pack64 hi lo) = hi := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  unfold unpackHigh32 pack64
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  have h1 : 32 + i < 64 := by omega
  have h2 : ¬ (32 + i < 32) := by omega
  have h3 : 32 + i - 32 = i := by omega
  simp [hiLt, h1, h2, h3]

theorem pack64_unpack (w : UInt64) : pack64 (unpackHigh32 w) (unpackLow32 w) = w := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  unfold pack64 unpackHigh32 unpackLow32
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_and,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask32_getLsbD]
  by_cases h32 : i < 32
  · simp [hi64, h32]
  · have hSub : i - 32 < 32 := by omega
    have hSub64 : i - 32 < 64 := by omega
    have hAdd : 32 + (i - 32) = i := by omega
    simp [hi64, h32, hSub, hSub64, hAdd]

/-- Negative control 1: the highest compact ID (`0xFFFFFFFE`) collides with
`tcPlanOpen` (`0xFFFFFFFF`) under `+ 1` bias and is rejected by `encodeBiased?`. -/
theorem max_compact_id_collides_with_open_sentinel :
    let rawMax : UInt32 := UInt32.ofNat (2^32 - 2)
    rawMax + 1 = tcPlanOpen ∧ encodeBiased? rawMax = none := by
  decide

/-- Negative control 2: `0xFFFFFFFF` wraps under `+ 1` to `emptySlot` (`0`)
and is rejected by `encodeBiased?`. -/
theorem max_uint32_wraps_to_empty_slot :
    let rawTop : UInt32 := UInt32.ofNat (2^32 - 1)
    rawTop + 1 = emptySlot ∧ encodeBiased? rawTop = none := by
  decide

/-- Negative control 3: unbiased `AtomId` `0` collides with `emptySlot`, whereas
biased encoding maps `0` safely to `1 ≠ emptySlot`. -/
theorem unbiased_zero_collides_with_empty_slot :
    (0 : UInt32) = emptySlot ∧ encodeBiased? 0 = some 1 ∧ (1 : UInt32) ≠ emptySlot := by
  decide

/-- Negative control 4: casting a 64-bit packed word without masking retains any
nonzero upper 32-bit field. -/
theorem widened_cast_retains_high_word (hi lo : UInt32) (hHi : hi ≠ 0) :
    widenedNaiveCast (pack64 hi lo) ≠ lo.toUInt64 := by
  intro heq
  have hHigh := congrArg unpackHigh32 heq
  rw [show widenedNaiveCast (pack64 hi lo) = pack64 hi lo from rfl, unpackHigh32_pack64] at hHigh
  have hZero : unpackHigh32 lo.toUInt64 = 0 := by
    apply UInt32.eq_of_toBitVec_eq
    unfold unpackHigh32
    ext i hi'
    simp [UInt64.toBitVec_toUInt32, UInt32.toBitVec_toUInt64]
  rw [hZero] at hHigh
  exact hHi hHigh

end PackedWord

/-! ## 2. Checked vs. unchecked native projection mover -/

namespace ProjectionMove

/-- Additive order-invariant checksum matching running-hash projection ledgers. -/
def bagHash {α : Type} (h : α → Nat) (xs : List α) : Nat :=
  (xs.map h).sum

theorem bagHash_perm {α : Type} (h : α → Nat) {xs ys : List α} (hp : List.Perm xs ys) :
    bagHash h xs = bagHash h ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [bagHash, List.map_cons, List.sum_cons] at ih ⊢; omega
  | swap x y l => simp only [bagHash, List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

structure Projection (α : Type) where
  published : List α
  ledgerHash : Nat
  valid : Bool
  deriving DecidableEq

/-- A storage add boundary returning `(committed, updatedRows)`. -/
abbrev AddOracle (α : Type) := List α → α → Bool × List α

def SoundOracle {α : Type} (oracle : AddOracle α) : Prop :=
  ∀ xs a,
    ((oracle xs a).1 = true → (oracle xs a).2 = a :: xs) ∧
    ((oracle xs a).1 = false → (oracle xs a).2 = xs)

/-- Buggy void-add mover: discards refusal status and still advances `ledgerHash`. -/
def uncheckedStep {α : Type} (h : α → Nat) (oracle : AddOracle α)
    (p : Projection α) (a : α) : Projection α :=
  let (_, pub') := oracle p.published a
  ⟨pub', p.ledgerHash + h a, p.valid⟩

def uncheckedMove {α : Type} (h : α → Nat) (oracle : AddOracle α)
    (p : Projection α) (adds : List α) : Projection α :=
  adds.foldl (uncheckedStep h oracle) p

/-- Checked mover: advances bookkeeping only on committed adds and invalidates
the projection immediately on any refusal. -/
def checkedStep {α : Type} (h : α → Nat) (oracle : AddOracle α)
    (p : Projection α) (a : α) : Projection α :=
  if !p.valid then p
  else
    let res := oracle p.published a
    if res.1 then ⟨res.2, p.ledgerHash + h a, true⟩
    else ⟨res.2, p.ledgerHash, false⟩

def checkedMove {α : Type} (h : α → Nat) (oracle : AddOracle α)
    (p : Projection α) (adds : List α) : Projection α :=
  adds.foldl (checkedStep h oracle) p

def Synced {α : Type} (h : α → Nat) (p : Projection α) (logical : List α) : Prop :=
  p.valid = true → List.Perm p.published logical ∧ p.ledgerHash = bagHash h logical

theorem checkedStep_preserves_synced {α : Type} (h : α → Nat) (oracle : AddOracle α)
    (hSound : SoundOracle oracle) (p : Projection α) (logical : List α) (a : α)
    (hSync : Synced h p logical) :
    Synced h (checkedStep h oracle p a) (a :: logical) := by
  intro hValid
  unfold checkedStep at hValid ⊢
  cases hp : p.valid with
  | false => simp [hp] at hValid
  | true =>
    simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false] at hValid ⊢
    cases hok : (oracle p.published a).1 with
    | false => simp [hok] at hValid
    | true =>
      simp only [ite_true]
      obtain ⟨hPerm, hHash⟩ := hSync hp
      have hPub := (hSound p.published a).1 hok
      rw [hPub]
      refine ⟨hPerm.cons a, ?_⟩
      simp only [bagHash, List.map_cons, List.sum_cons, hHash]
      omega

theorem checkedMove_preserves_synced {α : Type} (h : α → Nat) (oracle : AddOracle α)
    (hSound : SoundOracle oracle) (p : Projection α) (logical adds : List α)
    (hSync : Synced h p logical) :
    Synced h (checkedMove h oracle p adds) (adds.reverse ++ logical) := by
  induction adds generalizing p logical with
  | nil => simpa [checkedMove] using hSync
  | cons a rest ih =>
    simp only [checkedMove, List.foldl_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact ih (checkedStep h oracle p a) (a :: logical)
      (checkedStep_preserves_synced h oracle hSound p logical a hSync)

theorem checkedMove_preserves_invalid {α : Type} (h : α → Nat) (oracle : AddOracle α)
    (p : Projection α) (adds : List α) (hInv : p.valid = false) :
    (checkedMove h oracle p adds).valid = false := by
  induction adds generalizing p with
  | nil => exact hInv
  | cons a rest ih =>
    simp only [checkedMove, List.foldl_cons]
    apply ih
    simp [checkedStep, hInv]

/-- If any step along a prefix is refused, `checkedMove` cannot report `valid = true`. -/
theorem checkedMove_flags_refusal {α : Type} (h : α → Nat) (oracle : AddOracle α)
    (p : Projection α) (pre suf : List α) (a : α)
    (hRef : (oracle (checkedMove h oracle p pre).published a).1 = false) :
    (checkedMove h oracle p (pre ++ a :: suf)).valid = false := by
  rw [checkedMove, List.foldl_append, List.foldl_cons]
  apply checkedMove_preserves_invalid
  unfold checkedMove at hRef
  generalize hm : List.foldl (checkedStep h oracle) p pre = mid at hRef ⊢
  unfold checkedStep
  cases hval : mid.valid with
  | false => simp [hval]
  | true => simp [hRef]

/-- Authoritative projection read: probes the cached projection only when
`valid = true`, falling back to the authoritative logical bag on invalidation. -/
def readSyncedRows {α : Type} (p : Projection α) (authoritative : List α) : List α :=
  if p.valid then p.published else authoritative

theorem readSyncedRows_perm {α : Type} (h : α → Nat) (p : Projection α) (logical : List α)
    (hSync : Synced h p logical) :
    List.Perm (readSyncedRows p logical) logical := by
  unfold readSyncedRows
  cases hv : p.valid with
  | false => simp
  | true =>
    simp only [ite_true]
    exact (hSync hv).1

/-- Discharges `StructuralBreadthFirst.stores_agree` from a checked projection
mover plus permutation-invariant probing. -/
theorem checked_projection_stores_agree {K α : Type} [LinearOrder K]
    (h : α → Nat) (bagOf : K → List α)
    (projOf : K → Projection α) (hSynced : ∀ k, Synced h (projOf k) (bagOf k))
    (probe : List α → List K)
    (hPermInv : ∀ xs ys j, List.Perm xs ys → (j ∈ probe xs ↔ j ∈ probe ys))
    (root : K) (budget : Nat) :
    explore (fun k => probe (readSyncedRows (projOf k) (bagOf k))) budget (start root) =
      explore (fun k => probe (bagOf k)) budget (start root) := by
  apply same_frontier
  intro k j
  exact hPermInv _ _ j (readSyncedRows_perm h (projOf k) (bagOf k) (hSynced k))

/-- Discharges `StructuralBreadthFirst.metered_agree` when the tariff agrees as well. -/
theorem checked_projection_metered_agree {K α : Type} [LinearOrder K]
    (h : α → Nat) (bagOf : K → List α)
    (projOf : K → Projection α) (hSynced : ∀ k, Synced h (projOf k) (bagOf k))
    (probe : List α → List K)
    (hPermInv : ∀ xs ys j, List.Perm xs ys → (j ∈ probe xs ↔ j ∈ probe ys))
    (price : K → Nat) (root : K) (fuel : Nat) :
    (tick (fun k => probe (readSyncedRows (projOf k) (bagOf k))) price)^[fuel] ⟨start root, 0⟩ =
      (tick (fun k => probe (bagOf k)) price)^[fuel] ⟨start root, 0⟩ := by
  apply metered_agree
  · intro k j
    exact hPermInv _ _ j (readSyncedRows_perm h (projOf k) (bagOf k) (hSynced k))
  · intro _; rfl

/-- Oracle that commits all elements except `bad` (modeling `space_reserve_tail` failure). -/
def refuseValue (bad : Nat) : AddOracle Nat :=
  fun xs a => if a = bad then (false, xs) else (true, a :: xs)

theorem refuseValue_sound (bad : Nat) : SoundOracle (refuseValue bad) := by
  intro xs a
  unfold refuseValue
  split_ifs <;> simp

/-- Negative control: on a prefix `[10, 20]` where `20` is refused, `uncheckedMove`
reports `valid = true` and a ledger hash matching `bagHash id [10, 20] = 30`,
yet silently drops `20` from `published`; `checkedMove` catches the refusal
(`valid = false`) and `readSyncedRows` preserves exact membership. -/
theorem unchecked_add_desyncs_hash_from_rows :
    let init : Projection Nat := ⟨[], 0, true⟩
    let unc := uncheckedMove id (refuseValue 20) init [10, 20]
    let chk := checkedMove id (refuseValue 20) init [10, 20]
    unc.valid = true ∧
    unc.ledgerHash = bagHash id [10, 20] ∧
    (20 ∉ unc.published) ∧
    chk.valid = false ∧
    (20 ∈ readSyncedRows chk [10, 20]) := by
  decide

end ProjectionMove

/-! ## 3. Order-isomorphic exploration and allocator-order sensitivity -/

namespace CanonicalOrder

/-- Transport a `Frontier` along a map on keys. -/
def mapFrontier {K₁ K₂ : Type*} [DecidableEq K₂] (f : K₁ → K₂) (fr : Frontier K₁) : Frontier K₂ :=
  ⟨fr.queue.map f, fr.seen.image f,
   fr.edges.map fun p => (f p.1, p.2.map f),
   fr.terminals.map f⟩

def mapMeter {K₁ K₂ : Type*} [DecidableEq K₂] (f : K₁ → K₂) (m : Meter K₁) : Meter K₂ :=
  ⟨mapFrontier f m.frontier, m.paid⟩

private theorem finset_sort_image_order_iso {K₁ K₂ : Type*} [LinearOrder K₁] [LinearOrder K₂]
    (f : K₁ → K₂) (hMono : ∀ x y, x ≤ y ↔ f x ≤ f y) (s : Finset K₁) :
    (s.image f).sort (· ≤ ·) = (s.sort (· ≤ ·)).map f := by
  have hInj : Function.Injective f := fun x y hxy =>
    le_antisymm ((hMono x y).mpr (le_of_eq hxy)) ((hMono y x).mpr (le_of_eq hxy.symm))
  have hPerm : List.Perm ((s.image f).sort (· ≤ ·)) ((s.sort (· ≤ ·)).map f) := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((Finset.sort_nodup _ _).map hInj)]
    intro y
    simp only [Finset.mem_sort, Finset.mem_image, List.mem_map]
  exact hPerm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _)
    (List.pairwise_map.mpr ((Finset.pairwise_sort s (· ≤ ·)).imp fun h => (hMono _ _).mp h))

/-- An order-isomorphic term-ID provider preserves exact budgeted BFS exploration. -/
theorem explore_order_iso {K₁ K₂ : Type*} [LinearOrder K₁] [LinearOrder K₂]
    (f : K₁ → K₂) (g : K₂ → K₁)
    (hfg : Function.LeftInverse g f) (hgf : Function.RightInverse g f)
    (hMono : ∀ x y, x ≤ y ↔ f x ≤ f y)
    (raw₁ : K₁ → List K₁) (raw₂ : K₂ → List K₂)
    (hCov : ∀ k j, f j ∈ raw₂ (f k) ↔ j ∈ raw₁ k)
    (budget : Nat) (fr : Frontier K₁) :
    mapFrontier f (explore raw₁ budget fr) = explore raw₂ budget (mapFrontier f fr) := by
  have hInj : Function.Injective f := hfg.injective
  have hStep : ∀ a : Frontier K₁, mapFrontier f (expand raw₁ a) = expand raw₂ (mapFrontier f a) := by
    intro a
    unfold expand mapFrontier
    cases hq : a.queue with
    | nil => simp [hq]
    | cons k rest =>
      have hImg : (raw₂ (f k)).toFinset = (raw₁ k).toFinset.image f := by
        ext y
        rw [List.mem_toFinset, Finset.mem_image]
        constructor
        · intro hy
          refine ⟨g y, ?_, hgf y⟩
          rw [List.mem_toFinset]
          exact (hCov k (g y)).mp (by simpa [hgf y] using hy)
        · rintro ⟨x, hx, rfl⟩
          exact (hCov k x).mpr (List.mem_toFinset.mp hx)
      have hSort : ((raw₁ k).toFinset.image f).sort (· ≤ ·) = ((raw₁ k).toFinset.sort (· ≤ ·)).map f :=
        finset_sort_image_order_iso f hMono _
      have hFilter : (((raw₁ k).toFinset.sort (· ≤ ·)).filter (fun x => decide (x ∉ a.seen))).map f =
          (((raw₁ k).toFinset.sort (· ≤ ·)).map f).filter (fun y => decide (y ∉ a.seen.image f)) := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro x _
        simp only [Function.comp_apply, hInj.mem_finset_image]
      simp only [List.map_cons, hImg, hSort, ← hFilter, List.map_append, Finset.image_union,
        Frontier.mk.injEq, true_and]
      refine ⟨?_, ?_⟩
      · simp
      · cases hEmp : ((raw₁ k).toFinset.sort (· ≤ ·)).isEmpty <;> simp [hEmp]
  induction budget generalizing fr with
  | zero => rfl
  | succ n ih =>
    simp only [explore, Function.iterate_succ_apply']
    rw [hStep]
    exact congrArg (expand raw₂) (ih fr)

theorem metered_order_iso {K₁ K₂ : Type*} [LinearOrder K₁] [LinearOrder K₂]
    (f : K₁ → K₂) (g : K₂ → K₁)
    (hfg : Function.LeftInverse g f) (hgf : Function.RightInverse g f)
    (hMono : ∀ x y, x ≤ y ↔ f x ≤ f y)
    (raw₁ : K₁ → List K₁) (raw₂ : K₂ → List K₂)
    (hCov : ∀ k j, f j ∈ raw₂ (f k) ↔ j ∈ raw₁ k)
    (price₁ : K₁ → Nat) (price₂ : K₂ → Nat) (hPrice : ∀ k, price₂ (f k) = price₁ k)
    (fuel : Nat) (m : Meter K₁) :
    mapMeter f ((tick raw₁ price₁)^[fuel] m) = (tick raw₂ price₂)^[fuel] (mapMeter f m) := by
  have hStep : ∀ a : Meter K₁, mapMeter f (tick raw₁ price₁ a) = tick raw₂ price₂ (mapMeter f a) := by
    intro a
    unfold tick mapMeter
    cases hq : a.frontier.queue with
    | nil => simp [mapFrontier, hq]
    | cons k rest =>
      simp only [mapFrontier, hq, List.map_cons, hPrice k]
      split_ifs with hlt
      · simp [hq]
      · have hExp := explore_order_iso f g hfg hgf hMono raw₁ raw₂ hCov 1 a.frontier
        simpa [explore, mapFrontier, hq] using hExp
  induction fuel generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [hStep, ih]

/-! ### Exact formalization of the `edge(a,b)` / `edge(b,b)` allocation-order control -/

inductive GAtom where
  | start
  | edge (u v : Nat)
  | selected (u : Nat)
  deriving DecidableEq, Repr

def renameAtom (π : Nat → Nat) : GAtom → GAtom
  | .start => .start
  | .edge u v => .edge (π u) (π v)
  | .selected u => .selected (π u)

/-- Two states are renaming-equivalent when some bijective vertex renaming
maps one multiset to the other. -/
def RenamingEquiv (s₁ s₂ : List GAtom) : Prop :=
  ∃ π : Nat → Nat, Function.Bijective π ∧ List.Perm (s₁.map (renameAtom π)) s₂

/-- Observable structural property: the selected vertex has a self-loop edge. -/
def selectedHasSelfLoop (s : List GAtom) : Prop :=
  ∃ u, .selected u ∈ s ∧ .edge u u ∈ s

theorem selectedHasSelfLoop_invariant {s₁ s₂ : List GAtom} (h : RenamingEquiv s₁ s₂) :
    selectedHasSelfLoop s₁ ↔ selectedHasSelfLoop s₂ := by
  obtain ⟨π, hBij, hPerm⟩ := h
  constructor
  · rintro ⟨u, hSel, hLoop⟩
    refine ⟨π u, ?_, ?_⟩
    · exact hPerm.subset (List.mem_map.mpr ⟨.selected u, hSel, rfl⟩)
    · exact hPerm.subset (List.mem_map.mpr ⟨.edge u u, hLoop, rfl⟩)
  · rintro ⟨v, hSel, hLoop⟩
    have hSel' := List.mem_map.mp (hPerm.symm.subset hSel)
    have hLoop' := List.mem_map.mp (hPerm.symm.subset hLoop)
    obtain ⟨a, haMem, haEq⟩ := hSel'
    obtain ⟨b, hbMem, hbEq⟩ := hLoop'
    cases a with
    | start => cases haEq
    | edge _ _ => cases haEq
    | selected u =>
      injection haEq with hπu
      cases b with
      | start => cases hbEq
      | selected _ => cases hbEq
      | edge u₁ u₂ =>
        injection hbEq with h1 h2
        have hu1 : u₁ = u := hBij.1 (h1.trans hπu.symm)
        have hu2 : u₂ = u := hBij.1 (h2.trans hπu.symm)
        rcases hu1 with rfl
        rcases hu2 with rfl
        exact ⟨_, haMem, hbMem⟩

/-- Select the edge atom minimizing a raw `Nat` key (`intern`). -/
def pickMinBy (key : GAtom → Nat) : List GAtom → Option (Nat × Nat)
  | [] => none
  | .edge u v :: rest =>
    match pickMinBy key rest with
    | none => some (u, v)
    | some (u', v') =>
      if key (.edge u v) ≤ key (.edge u' v') then some (u, v) else some (u', v')
  | _ :: rest => pickMinBy key rest

/-- Single canonical firing of `start, read edge(u,v) ↦ selected(u)` breaking
identical-shape ties by raw provider term ID `intern`. -/
def stepRawId (intern : GAtom → Nat) (s : List GAtom) : Option (List GAtom) :=
  if .start ∈ s then
    (pickMinBy intern s).map fun uv => .selected uv.1 :: s.erase .start
  else none

/-- Intrinsic structural tie-breaker independent of raw term IDs: self-loops
(`u == v`) are distinguished structurally from non-self-loops before fallback. -/
def intrinsicEdgeKey : GAtom → Nat
  | .edge u v => (if u == v then 0 else 1) * 1000000 + u * 1000 + v
  | _ => 0

def stepIntrinsic (s : List GAtom) : Option (List GAtom) :=
  stepRawId intrinsicEdgeKey s

theorem pickMinBy_order_preserving (k₁ k₂ : GAtom → Nat) (s : List GAtom)
    (hOrd : ∀ a ∈ s, ∀ b ∈ s, (k₁ a ≤ k₁ b) ↔ (k₂ a ≤ k₂ b)) :
    pickMinBy k₁ s = pickMinBy k₂ s := by
  induction s with
  | nil => rfl
  | cons a rest ih =>
    have hRest := ih fun x hx y hy => hOrd x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    cases a with
    | start => exact hRest
    | selected _ => exact hRest
    | edge u v =>
      simp only [pickMinBy, hRest]
      cases hp : pickMinBy k₂ rest with
      | none => rfl
      | some uv' =>
        rcases uv' with ⟨u', v'⟩
        have hMem : ∀ l u' v', pickMinBy k₂ l = some (u', v') → .edge u' v' ∈ l := by
          intro l
          induction l with
          | nil => intro _ _ h; cases h
          | cons c cs ihc =>
            intro u' v' h
            cases c with
            | start => exact List.mem_cons_of_mem _ (ihc u' v' h)
            | selected _ => exact List.mem_cons_of_mem _ (ihc u' v' h)
            | edge x y =>
              simp only [pickMinBy] at h
              cases hcs : pickMinBy k₂ cs with
              | none =>
                rw [hcs] at h; injection h with hxy; injection hxy with hx hy
                rcases hx with rfl; rcases hy with rfl; exact List.mem_cons_self
              | some xy' =>
                rcases xy' with ⟨x', y'⟩
                rw [hcs] at h
                dsimp only at h
                split_ifs at h
                · injection h with hxy; injection hxy with hx hy
                  rcases hx with rfl; rcases hy with rfl; exact List.mem_cons_self
                · injection h with hxy; injection hxy with hx hy
                  rcases hx with rfl; rcases hy with rfl
                  exact List.mem_cons_of_mem _ (ihc x' y' hcs)
        have hIn := hMem rest u' v' hp
        have hIff := hOrd (.edge u v) List.mem_cons_self (.edge u' v') (List.mem_cons_of_mem _ hIn)
        dsimp only
        by_cases h1 : k₁ (.edge u v) ≤ k₁ (.edge u' v')
        · simp [h1, hIff.mp h1]
        · have h2 : ¬ k₂ (.edge u v) ≤ k₂ (.edge u' v') := fun h2 => h1 (hIff.mpr h2)
          simp [h1, h2]

/-- Positive control: two providers agreeing on relative ID order over active
edges choose the exact same canonical firing. -/
theorem stepRawId_order_preserving (k₁ k₂ : GAtom → Nat) (s : List GAtom)
    (hOrd : ∀ a ∈ s, ∀ b ∈ s, (k₁ a ≤ k₁ b) ↔ (k₂ a ≤ k₂ b)) :
    stepRawId k₁ s = stepRawId k₂ s := by
  simp only [stepRawId, pickMinBy_order_preserving k₁ k₂ s hOrd]

/-- Concrete injective intern tables differing ONLY in whether `edge(0,1)` or
`edge(1,1)` was interned first. -/
def baseIntern : GAtom → Nat
  | .start => 0
  | .edge u v => 3 * (Nat.pair u v) + 1
  | .selected u => 3 * u + 2

def swapTwo (x y z : Nat) : Nat :=
  if z = x then y else if z = y then x else z

def internAB : GAtom → Nat := baseIntern
def internBB : GAtom → Nat := fun a => swapTwo (baseIntern (.edge 0 1)) (baseIntern (.edge 1 1)) (baseIntern a)

private theorem baseIntern_injective : Function.Injective baseIntern := by
  intro a b h
  cases a with
  | start =>
    cases b with
    | start => rfl
    | edge _ _ => simp [baseIntern] at h
    | selected _ => simp [baseIntern] at h
  | edge u₁ v₁ =>
    cases b with
    | start => simp [baseIntern] at h
    | edge u₂ v₂ =>
      simp only [baseIntern] at h
      have hEq : Nat.pair u₁ v₁ = Nat.pair u₂ v₂ := by omega
      have hUn := congrArg Nat.unpair hEq
      simp only [Nat.unpair_pair] at hUn
      rcases Prod.mk.inj hUn with ⟨rfl, rfl⟩
      rfl
    | selected _ => simp [baseIntern] at h; omega
  | selected u₁ =>
    cases b with
    | start => simp [baseIntern] at h
    | edge _ _ => simp [baseIntern] at h; omega
    | selected u₂ =>
      simp only [baseIntern] at h
      have hu : u₁ = u₂ := by omega
      subst hu; rfl

private theorem swapTwo_involutive (x y z : Nat) : swapTwo x y (swapTwo x y z) = z := by
  unfold swapTwo
  split_ifs <;> omega

theorem internAB_injective : Function.Injective internAB := baseIntern_injective

theorem internBB_injective : Function.Injective internBB := by
  intro a b h
  have h1 := congrArg (swapTwo (baseIntern (.edge 0 1)) (baseIntern (.edge 1 1))) h
  simp only [internBB, swapTwo_involutive] at h1
  exact baseIntern_injective h1

def edgeOrderInit : List GAtom := [.start, .edge 0 1, .edge 1 1]
def finalAB : List GAtom := [.selected 0, .edge 0 1, .edge 1 1]
def finalBB : List GAtom := [.selected 1, .edge 0 1, .edge 1 1]

/-- Negative control: `internAB` and `internBB` are genuine injective providers
on the identical authored multiset `{start, edge(0,1), edge(1,1)}`, yet raw-ID
tie-breaking produces `finalAB` (no self-loop on selected vertex) vs. `finalBB`
(selected vertex has a self-loop), which are inequivalent even modulo bijective
vertex renaming. -/
theorem raw_id_tiebreak_breaks_canonical_run :
    stepRawId internAB edgeOrderInit = some finalAB ∧
    stepRawId internBB edgeOrderInit = some finalBB ∧
    ¬ selectedHasSelfLoop finalAB ∧
    selectedHasSelfLoop finalBB ∧
    ¬ RenamingEquiv finalAB finalBB := by
  have hAB : stepRawId internAB edgeOrderInit = some finalAB := by decide
  have hBB : stepRawId internBB edgeOrderInit = some finalBB := by decide
  have hNoLoop : ¬ selectedHasSelfLoop finalAB := by
    rintro ⟨u, hSel, hLoop⟩
    simp only [finalAB, List.mem_cons, List.not_mem_nil, or_false] at hSel hLoop
    rcases hSel with h | h | h
    · injection h with hu; subst hu
      rcases hLoop with h' | h' | h' <;> cases h'
    · cases h
    · cases h
  have hLoop : selectedHasSelfLoop finalBB := ⟨1, by simp [finalBB], by simp [finalBB]⟩
  have hNotEquiv : ¬ RenamingEquiv finalAB finalBB := fun hEq =>
    hNoLoop ((selectedHasSelfLoop_invariant hEq).mpr hLoop)
  exact ⟨hAB, hBB, hNoLoop, hLoop, hNotEquiv⟩

/-- Positive control: intrinsic structural tie-breaking gives a single canonical
result independent of provider allocation order. -/
theorem intrinsic_step_ignores_intern_order :
    stepIntrinsic edgeOrderInit = some finalBB := by
  decide

end CanonicalOrder

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NativeProviderContracts
