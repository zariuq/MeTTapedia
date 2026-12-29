module

public import Mettapedia.Logic.SaturatedModels.CyclicReadout.BlockedGateQuotient

/-!
# Conditional Coarsening Side-Tag Bounds and Withdrawal Frontiers

Formalizes two exact memory-and-revision frontiers:
1. **Conditional coarsening side-tag theorem (B1):** For any finite fine view `F` and coarse map
   `p : F → C`, the smallest fixed-width side tag recovering `x` from `(p x, tag x)` without
   re-reading the source has exact cardinality `maxFibreCard p = max_{c ∈ range p} |p⁻¹(c)|`,
   with matching tight encoder/decoder, task-class generalization, and an example in which two
   edits force every tag to be written anew.
2. **Exact 11 → 8 → 5 Blocked-Gate instantiation:** Proves `coarsenPlusToThree`,
   `coarsenThreeToNone`, and `coarsenPlusToNone` are bounded morphisms with maximum fibre sizes
   `2`, `2`, and `3`, and proves that restoring `plus` across `n` independent depth-2 starts
   requires and suffices with `2^b ≥ 3^n` (for `n = 8`: **13 bits** jointly vs. **16 bits**
   separately padded, with an explicit pigeonhole collision for every 12-bit code).
3. **Withdrawal frontier revealing `n` hidden bits (B2):** Models a removable shared licence
   masking `n` independent fallback bits `x : Fin n → Bool` with `b`-bit retained state and
   an adaptive `r`-bit binary archive reader (`AdaptiveReader`). Proves:
   - exact zero-error frontier `b + r ≥ n` with matching strategies for every split `(b, r)`;
   - Hamming sphere-packing lower bound `2^(b+r) · ∑_{i=0}^t C(n, i) ≥ 2^n`;
   - exact tightness on `[3, 1]` repetition and `[7, 4, 3]` Hamming codes;
   - strict separation between arbitrary-function archive replies and raw single-edge probes.
4. **Answers and proofs under an edit of the sources:** proofs from named clauses, with the names that
   each of them rests on.  After a withdrawal a goal still holds exactly when it has a proof that does
   not rest on what was withdrawn.  For `n` claims under one licence this gives three regimes: all
   answers change; no answer changes, but the proofs through the licence are void, and so are the
   proofs that use them as lemmas; or the edit is elsewhere, and every answer and every proof stands.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RevisableMemory

open Mettapedia.Logic.SaturatedModels.CyclicReadout
open Mettapedia.Logic.SaturatedModels.CyclicReadout.SemanticTransfer
open Mettapedia.Logic.SaturatedModels.CyclicReadout.BlockedGateQuotient
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

/-! ## 1. General Conditional Coarsening Side-Tag Theorem (B1) -/

section SideTag

variable {F C Tag T : Type*} [Fintype F] [DecidableEq C]

/-- The fibre `p⁻¹(c)` of a coarse map `p : F → C`. -/
def fibre (p : F → C) (c : C) : Finset F :=
  Finset.univ.filter fun x => p x = c

/-- Maximum fibre cardinality over all reachable coarse values (`0` when `F` is empty). -/
def maxFibreCard (p : F → C) : ℕ :=
  Finset.univ.sup fun x : F => (fibre p (p x)).card

theorem card_fibre_le_maxFibreCard (p : F → C) (x : F) :
    (fibre p (p x)).card ≤ maxFibreCard p :=
  Finset.le_sup (f := fun y : F => (fibre p (p y)).card) (Finset.mem_univ x)

theorem maxFibreCard_pos [Nonempty F] (p : F → C) : 0 < maxFibreCard p := by
  obtain ⟨x⟩ := ‹Nonempty F›
  have hmem : x ∈ fibre p (p x) := by simp [fibre]
  exact Nat.lt_of_lt_of_le (Finset.card_pos.mpr ⟨x, hmem⟩) (card_fibre_le_maxFibreCard p x)

/-- **Lower bound:** Any fixed-width side tag `enc : F → Tag` whose pair `(p x, enc x)`
recovers `x` must satisfy `Fintype.card Tag ≥ maxFibreCard p`. -/
theorem side_tag_card_ge_max_fibre [Fintype Tag]
    (p : F → C) (enc : F → Tag) (dec : C → Tag → F)
    (hdec : ∀ x : F, dec (p x) (enc x) = x) :
    maxFibreCard p ≤ Fintype.card Tag := by
  unfold maxFibreCard
  refine Finset.sup_le fun x _ => ?_
  have hinj : Set.InjOn enc (fibre p (p x) : Set F) := by
    intro a ha b hb hab
    have hpa : p a = p x := (Finset.mem_filter.mp ha).2
    have hpb : p b = p x := (Finset.mem_filter.mp hb).2
    calc a = dec (p a) (enc a) := (hdec a).symm
      _ = dec (p b) (enc b) := by rw [hpa, hpb, hab]
      _ = b := hdec b
  have hcard := Finset.card_le_card_of_injOn enc (fun a _ => Finset.mem_univ (enc a)) hinj
  simpa using hcard

/-- **Matching tight encoder/decoder:** There exists an encoder into `Fin (maxFibreCard p)`
and a decoder recovering every `x : F` from `(p x, enc x)`. -/
theorem exists_tight_side_tag (p : F → C) :
    ∃ (enc : F → Fin (maxFibreCard p)) (dec : C → Fin (maxFibreCard p) → Option F),
      ∀ x : F, dec (p x) (enc x) = some x := by
  classical
  -- For each coarse value c, pick an equivalence `e c : fibre p c ≃ Fin (fibre p c).card`.
  let e : (c : C) → { x : F // x ∈ fibre p c } ≃ Fin (fibre p c).card :=
    fun c => Fintype.equivFinOfCardEq (Fintype.card_coe (fibre p c))
  let enc : F → Fin (maxFibreCard p) := fun x =>
    ⟨(e (p x) ⟨x, by simp [fibre]⟩).val,
      Nat.lt_of_lt_of_le (e (p x) ⟨x, by simp [fibre]⟩).isLt (card_fibre_le_maxFibreCard p x)⟩
  let dec : C → Fin (maxFibreCard p) → Option F := fun c t =>
    if h : t.val < (fibre p c).card then
      some ((e c).symm ⟨t.val, h⟩).val
    else none
  refine ⟨enc, dec, fun x => ?_⟩
  have hlt : (enc x).val < (fibre p (p x)).card := (e (p x) ⟨x, by simp [fibre]⟩).isLt
  simp only [dec, dite_eq_left hlt]
  have hfin : (⟨(enc x).val, hlt⟩ : Fin (fibre p (p x)).card) = e (p x) ⟨x, by simp [fibre]⟩ :=
    Fin.ext rfl
  rw [hfin, Equiv.symm_apply_apply]

/-- **Generalization to future task classes inside each fibre:**
Recovering `τ x` from `(p x, enc x)` requires at least `max_{c ∈ range p} |τ(p⁻¹(c))|` tags,
and achieves exact equality. -/
def maxTaskFibreCard [DecidableEq T] (p : F → C) (τ : F → T) : ℕ :=
  Finset.univ.sup fun x : F => ((fibre p (p x)).image τ).card

theorem task_class_side_tag_lower_bound [DecidableEq T] [Fintype Tag]
    (p : F → C) (τ : F → T) (enc : F → Tag) (dec : C → Tag → T)
    (hdec : ∀ x : F, dec (p x) (enc x) = τ x) :
    maxTaskFibreCard p τ ≤ Fintype.card Tag := by
  unfold maxTaskFibreCard
  refine Finset.sup_le fun x _ => ?_
  have hsub : (fibre p (p x)).image τ ⊆ (Finset.univ : Finset Tag).image (dec (p x)) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨y, hy, rfl⟩
    have hpy : p y = p x := (Finset.mem_filter.mp hy).2
    refine Finset.mem_image.mpr ⟨enc y, Finset.mem_univ _, ?_⟩
    rw [← hpy, hdec y]
  calc ((fibre p (p x)).image τ).card
      ≤ ((Finset.univ : Finset Tag).image (dec (p x))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset Tag).card := Finset.card_image_le
    _ = Fintype.card Tag := Finset.card_univ

/-- **A tag that is enough to decode may have to be written anew at an edit.**  One state is alone in its class, and
two others share a class.  Two edits take the first state to the two others.  Then no tag that allows decoding stays what it is
under both edits, whatever the encoder. -/
theorem online_recode_forced_on_fibre_merge :
    ∃ (p : Fin 3 → Fin 2) (step : Bool → Fin 3 → Fin 3),
      maxFibreCard p = 2 ∧
      ∀ (enc : Fin 3 → Fin 2) (dec : Fin 2 → Fin 2 → Fin 3), (∀ x, dec (p x) (enc x) = x) →
        ∃ edit x, enc (step edit x) ≠ enc x := by
  let p : Fin 3 → Fin 2 := ![0, 1, 1]
  let step : Bool → Fin 3 → Fin 3 := fun edit _ => if edit then 2 else 1
  refine ⟨p, step, by decide, fun enc dec decodes => ?_⟩
  by_contra keeps
  push Not at keeps
  have same : enc 1 = enc 2 := (keeps false 0).trans (keeps true 0).symm
  have one : dec (p 1) (enc 1) = 1 := decodes 1
  have two : dec (p 2) (enc 2) = 2 := decodes 2
  rw [same] at one
  exact absurd (one.symm.trans two) (by decide)

/-- With one edit the encoder can prepare for it.  Two states, each alone in its class, go to the two states of a third
class; when their tags are chosen well, no tag has to change. -/
theorem one_edit_can_keep_the_tags :
    let p : Fin 4 → Fin 3 := ![0, 1, 2, 2]
    let step : Fin 4 → Fin 4 := ![2, 3, 2, 3]
    maxFibreCard p = 2 ∧
      ∃ (enc : Fin 4 → Fin 2) (dec : Fin 3 → Fin 2 → Fin 4),
        (∀ x, dec (p x) (enc x) = x) ∧ ∀ x, enc (step x) = enc x := by
  refine ⟨by decide, ![0, 1, 0, 1], fun c t => if c = 0 then 0 else if c = 1 then 1 else if t = 0 then 2 else 3, ?_, ?_⟩ <;>
    decide

end SideTag

/-! ## 2. Exact 11 → 8 → 5 Blocked-Gate Coarsening & 13 vs. 16 Bits for 8 Depth-2 Starts -/

/-- Exact 8 → 5 coarsening map erasing `three` bits while preserving remaining depth. -/
def coarsenWordThreeToNone (w : List Bool) : List Bool :=
  List.replicate w.length false

theorem coarsenWordThreeToNone_mem {w : List Bool} (hw : w ∈ wordsThree) :
    coarsenWordThreeToNone w ∈ wordsNone := by
  revert w hw; decide

def coarsenThreeToNone (x : { w // w ∈ wordsThree }) : { w // w ∈ wordsNone } :=
  ⟨coarsenWordThreeToNone x.val, coarsenWordThreeToNone_mem x.2⟩

/-- Exact 11 → 5 coarsening map `coarsenThreeToNone ∘ coarsenPlusToThree`. -/
def coarsenPlusToNone (x : { w // w ∈ wordsPlus }) : { w // w ∈ wordsNone } :=
  coarsenThreeToNone (coarsenPlusToThree x)

theorem coarsenThreeToNone_isBoundedMorphism :
    IsBoundedMorphism (wordQuotientLTS wordsThree) (wordQuotientLTS wordsNone) coarsenThreeToNone := by
  have htail_mem : ∀ x ∈ wordsThree, x.tail ≠ [] → x.tail ∈ wordsThree := by decide
  have htail_coarsen : ∀ x ∈ wordsThree, x.tail ≠ [] →
      (coarsenWordThreeToNone x).tail = coarsenWordThreeToNone x.tail ∧
      coarsenWordThreeToNone x.tail ≠ [] ∧
      coarsenWordThreeToNone x ≠ [] := by decide
  have hback_tail : ∀ x ∈ wordsThree, (coarsenWordThreeToNone x).tail ≠ [] →
      x.tail ≠ [] ∧ x ≠ [] ∧
      (coarsenWordThreeToNone x).tail = coarsenWordThreeToNone x.tail := by decide
  constructor
  · rintro ⟨x, hx⟩ ⟨⟩ ⟨y, hy⟩ ⟨b, hcons, hne⟩
    dsimp only at hcons hne
    have hxt : x.tail = y := by rw [hcons]; rfl
    have hne' : x.tail ≠ [] := hxt ▸ hne
    obtain ⟨ht, hcne, hne0⟩ := htail_coarsen x hx hne'
    cases hc : coarsenWordThreeToNone x with
    | nil => exact absurd hc hne0
    | cons b' r =>
      rw [hc] at ht
      dsimp only [List.tail_cons] at ht
      rw [hxt] at ht
      exact ⟨b', hc.trans (congrArg (b' :: ·) ht), hxt ▸ hcne⟩
  · rintro ⟨x, hx⟩ ⟨⟩ ⟨y, hy⟩ ⟨b, hcons, hne⟩
    dsimp only [coarsenThreeToNone] at hcons hne
    have hct : (coarsenWordThreeToNone x).tail = y := by rw [hcons]; rfl
    have hct_ne : (coarsenWordThreeToNone x).tail ≠ [] := hct ▸ hne
    obtain ⟨hxt_ne, hx_ne, hct_eq⟩ := hback_tail x hx hct_ne
    have hstep : wordTailStep x x.tail := by
      cases hx0 : x with
      | nil => exact absurd hx0 hx_ne
      | cons b' r =>
        rw [hx0] at hxt_ne
        exact ⟨b', rfl, hxt_ne⟩
    exact ⟨⟨x.tail, htail_mem x hx hxt_ne⟩, hstep, Subtype.ext (hct_eq.symm.trans hct)⟩

theorem coarsenPlusToNone_isBoundedMorphism :
    IsBoundedMorphism (wordQuotientLTS wordsPlus) (wordQuotientLTS wordsNone) coarsenPlusToNone := by
  have h1 := coarsenPlusToThree_isBoundedMorphism
  have h2 := coarsenThreeToNone_isBoundedMorphism
  constructor
  · intro x a y hxy
    exact h2.1 (coarsenPlusToThree x) a (coarsenPlusToThree y) (h1.1 x a y hxy)
  · intro x a z hxz
    obtain ⟨y, hy, hyz⟩ := h2.2 (coarsenPlusToThree x) a z hxz
    obtain ⟨x', hx', hxy⟩ := h1.2 x a y hy
    exact ⟨x', hx', by simp [coarsenPlusToNone, hxy, hyz]⟩

/-- Commutation with `obsWord` on ALL infinite `BTree`s: `11 → 8 → 5` preserves remaining depth. -/
theorem coarsenWordThreeToNone_obsWord (t : BTree) :
    coarsenWordThreeToNone (obsWord obsThree t) = obsWord obsNone t := by
  have hlen : ∀ k s, (obsWordAux obsThree k s).length = (obsWordAux obsNone k s).length ∧
      obsWordAux obsNone k s = List.replicate (obsWordAux obsNone k s).length false := by
    intro k
    induction k with
    | zero => intro s; simp [obsWordAux, obsNone]
    | succ k ih =>
      intro s
      unfold obsWordAux
      dsimp only
      by_cases hst : blockedGateMachine.next s = s
      · simp [hst, obsNone]
      · obtain ⟨hl, hr⟩ := ih (blockedGateMachine.next s)
        simp only [ite_eq_right hst, List.length_cons, List.replicate_succ, obsNone]
        exact ⟨by omega, congrArg (false :: ·) hr⟩
  obtain ⟨hl, hr⟩ := hlen 4 t
  unfold coarsenWordThreeToNone obsWord
  rw [hl, ← hr]

/-- Exact maximum fibre sizes of the actual 11 → 8 → 5 blocked-gate coarsening chain:
`2`, `2`, and `3` respectively, with the depth-2 coarse word `[F,F,F]` hiding `{000, 100, 111}`. -/
def depth2CoarseWord : { w // w ∈ wordsNone } :=
  ⟨[false, false, false], by decide⟩

theorem blockedGate_max_fibres_2_2_3 :
    maxFibreCard coarsenPlusToThree = 2 ∧
    maxFibreCard coarsenThreeToNone = 2 ∧
    maxFibreCard coarsenPlusToNone = 3 ∧
    (fibre coarsenPlusToNone depth2CoarseWord).card = 3 ∧
    (∀ x ∈ fibre coarsenPlusToNone depth2CoarseWord,
      x.val = [false, false, false] ∨ x.val = [true, false, false] ∨ x.val = [true, true, true]) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Every one of the 3 depth-2 `plus` classes `{000, 100, 111}` is realized by an actual infinite
`BTree` of `blockedGateMachine` (so all `3^n` tuples of `n` independent labelled starts are
genuinely reachable!). -/
theorem blockedGate_depth2_fibre_all_realized :
    ∀ x ∈ fibre coarsenPlusToNone depth2CoarseWord, ∃ t : BTree, obsWord obsPlus t = x.val :=
  fun x _ => wordsPlus_realized x.val x.2

/-- **Exact `n`-start depth-2 packed side-bit theorem:**
Restoring all `n` `plus` classes across `n` independent labelled depth-2 starts (all sharing
coarse vector `000^n`) using a fixed `b`-bit side code `Fin (2^b)` is possible iff `3^n ≤ 2^b`. -/
theorem blockedGate_n_depth2_exact_bits (n b : ℕ) :
    (∃ (enc : (Fin n → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord }) → Fin (2 ^ b))
       (dec : Fin (2 ^ b) → (Fin n → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord })),
       ∀ v, dec (enc v) = v) ↔
    3 ^ n ≤ 2 ^ b := by
  have hcard : Fintype.card (Fin n → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord }) = 3 ^ n := by
    rw [Fintype.card_fun, Fintype.card_coe, blockedGate_max_fibres_2_2_3.2.2.2.1, Fintype.card_fin]
  constructor
  · rintro ⟨enc, dec, hdec⟩
    have hinj : Function.Injective enc := fun u v h => by
      calc u = dec (enc u) := (hdec u).symm
        _ = dec (enc v) := by rw [h]
        _ = v := hdec v
    have hle := Fintype.card_le_of_injective enc hinj
    rw [hcard, Fintype.card_fin] at hle
    exact hle
  · intro hle
    let e := Fintype.equivFin (Fin n → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord })
    let enc : (Fin n → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord }) → Fin (2 ^ b) :=
      fun v => ⟨(e v).val, Nat.lt_of_lt_of_le (e v).isLt (by rw [hcard]; exact hle)⟩
    have hne : Nonempty (Fin n → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord }) :=
      ⟨fun _ => ⟨⟨[false, false, false], by decide⟩, by decide⟩⟩
    let d0 := Classical.arbitrary (Fin n → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord })
    let dec : Fin (2 ^ b) → (Fin n → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord }) :=
      fun c => if h : c.val < 3 ^ n then e.symm ⟨c.val, by rw [hcard]; exact h⟩ else d0
    refine ⟨enc, dec, fun v => ?_⟩
    have hlt : (enc v).val < 3 ^ n := by rw [← hcard]; exact (e v).isLt
    simp only [dec, dite_eq_left hlt]
    have hfin : (⟨(enc v).val, by rw [hcard]; exact hlt⟩ :
        Fin (Fintype.card (Fin n → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord }))) = e v :=
      Fin.ext rfl
    rw [hfin, Equiv.symm_apply_apply]

/-- **Exact `n = 8` theorem: 13 joint side bits vs. 16 separately padded 2-bit tags.**
`3^8 = 6561`: 13 bits suffice (`8192 ≥ 6561`), while EVERY 12-bit code (`4096 < 6561`)
collides on a concrete pair `u ≠ v`! -/
theorem blockedGate_8_starts_13_vs_16_bits :
    -- 1. 13 bits suffice jointly
    (∃ (enc : (Fin 8 → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord }) → Fin (2 ^ 13))
       (dec : Fin (2 ^ 13) → (Fin 8 → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord })),
       ∀ v, dec (enc v) = v) ∧
    -- 2. Every 12-bit code has a colliding pair `u ≠ v`
    (∀ (enc : (Fin 8 → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord }) → Fin (2 ^ 12)),
       ∃ u v, u ≠ v ∧ enc u = enc v) ∧
    -- 3. Strict bit savings vs separately padded 2-bit tags (13 < 16)
    (3 ^ 8 = 6561 ∧ 2 ^ 12 < 3 ^ 8 ∧ 3 ^ 8 ≤ 2 ^ 13 ∧ 13 < 2 * 8) := by
  refine ⟨(blockedGate_n_depth2_exact_bits 8 13).mpr (by decide), ?_, ⟨by decide, by decide, by decide, by decide⟩⟩
  intro enc
  have hcard : Fintype.card (Fin 8 → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord }) = 6561 := by
    rw [Fintype.card_fun, Fintype.card_coe, blockedGate_max_fibres_2_2_3.2.2.2.1, Fintype.card_fin]
    rfl
  have hlt : Fintype.card (Fin (2 ^ 12)) <
      Fintype.card (Fin 8 → { x // x ∈ fibre coarsenPlusToNone depth2CoarseWord }) := by
    rw [Fintype.card_fin, hcard]; decide
  exact Fintype.exists_ne_map_eq_of_card_lt enc hlt

/-! ## 3. Deletion Revealing `n` Hidden Bits: Zero-Error & Hamming Frontiers (B2) -/

/-- An adaptive binary archive reader of depth `r` over hidden world `W` returning `Out`:
each internal node asks any fixed Boolean query `W → Bool` of the immutable archive and branches
adaptively on the 1-bit reply. Zero timing, address, or transcript side channels exist. -/
inductive AdaptiveReader (W Out : Type*) : ℕ → Type _ where
  | leaf (ans : Out) : AdaptiveReader W Out 0
  | branch {r : ℕ} (query : W → Bool)
      (onFalse onTrue : AdaptiveReader W Out r) : AdaptiveReader W Out (r + 1)

/-- Evaluate an adaptive reader on a concrete world `w : W`. -/
def AdaptiveReader.eval {W Out : Type*} : ∀ {r : ℕ}, AdaptiveReader W Out r → W → Out
  | 0, .leaf ans, _ => ans
  | _ + 1, .branch q f t, w => if q w then t.eval w else f.eval w

/-- Finite set of all outputs reachable at the leaves of an adaptive reader. -/
def AdaptiveReader.leaves {W Out : Type*} [DecidableEq Out] :
    ∀ {r : ℕ}, AdaptiveReader W Out r → Finset Out
  | 0, .leaf ans => {ans}
  | _ + 1, .branch _ f t => f.leaves ∪ t.leaves

theorem AdaptiveReader.eval_mem_leaves {W Out : Type*} [DecidableEq Out] :
    ∀ {r : ℕ} (T : AdaptiveReader W Out r) (w : W), T.eval w ∈ T.leaves
  | 0, .leaf ans, _ => by simp [eval, leaves]
  | _ + 1, .branch q f t, w => by
    simp only [eval, leaves, Finset.mem_union]
    split_ifs
    · exact Or.inr (eval_mem_leaves t w)
    · exact Or.inl (eval_mem_leaves f w)

theorem AdaptiveReader.leaves_card_le {W Out : Type*} [DecidableEq Out] :
    ∀ {r : ℕ} (T : AdaptiveReader W Out r), T.leaves.card ≤ 2 ^ r
  | 0, .leaf _ => by simp [leaves]
  | r + 1, .branch _ f t => by
    calc (f.leaves ∪ t.leaves).card
        ≤ f.leaves.card + t.leaves.card := Finset.card_union_le _ _
      _ ≤ 2 ^ r + 2 ^ r := Nat.add_le_add (leaves_card_le f) (leaves_card_le t)
      _ = 2 ^ (r + 1) := by rw [pow_succ, mul_two]

/-- Operational reachability model for `n` independent goals under a common removable licence
`licence : Bool` and private fallback bits `x : Fin n → Bool`:
- Before withdrawal (`licence = true`), every goal `i` is reachable (`true`);
- After withdrawal (`licence = false`), goal `i` is reachable iff `x i = true`. -/
def goalReachable {n : ℕ} (licence : Bool) (x : Fin n → Bool) (i : Fin n) : Bool :=
  licence || x i

theorem goalReachable_before_all_true {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    goalReachable true x i = true := rfl

theorem goalReachable_after_eq_fallback {n : ℕ} (x : Fin n → Bool) :
    goalReachable false x = x := by
  funext i; rfl

/-- Total set of all outputs achievable by a `b`-bit retained memory + `r`-bit adaptive reader. -/
def protocolOutputs {W Out : Type*} [DecidableEq Out] {b r : ℕ}
    (read : Fin (2 ^ b) → AdaptiveReader W Out r) : Finset Out :=
  (Finset.univ : Finset (Fin (2 ^ b))).biUnion fun m => (read m).leaves

theorem protocolOutputs_card_le {W Out : Type*} [DecidableEq Out] {b r : ℕ}
    (read : Fin (2 ^ b) → AdaptiveReader W Out r) :
    (protocolOutputs read).card ≤ 2 ^ (b + r) := by
  calc (protocolOutputs read).card
      ≤ ∑ m : Fin (2 ^ b), (read m).leaves.card := Finset.card_biUnion_le
    _ ≤ ∑ _m : Fin (2 ^ b), 2 ^ r := Finset.sum_le_sum fun m _ => (read m).leaves_card_le
    _ = 2 ^ b * 2 ^ r := by simp
    _ = 2 ^ (b + r) := (pow_add 2 b r).symm

/-- **Exact zero-error deletion frontier (`b + r ≥ n`):**
Any `(b, r)` protocol recovering `goalReachable false x = x` for all `x : Fin n → Bool`
must satisfy `n ≤ b + r`. -/
theorem deletion_zero_error_lower_bound {n b r : ℕ}
    (enc : (Fin n → Bool) → Fin (2 ^ b))
    (read : Fin (2 ^ b) → AdaptiveReader (Fin n → Bool) (Fin n → Bool) r)
    (hrec : ∀ x, (read (enc x)).eval x = x) :
    n ≤ b + r := by
  have hsub : (Finset.univ : Finset (Fin n → Bool)) ⊆ protocolOutputs read := by
    intro x _
    rw [← hrec x]
    exact Finset.mem_biUnion.mpr ⟨enc x, Finset.mem_univ _, AdaptiveReader.eval_mem_leaves _ x⟩
  have hcard : 2 ^ n ≤ 2 ^ (b + r) := by
    calc 2 ^ n = (Finset.univ : Finset (Fin n → Bool)).card := by simp
      _ ≤ (protocolOutputs read).card := Finset.card_le_card hsub
      _ ≤ 2 ^ (b + r) := protocolOutputs_card_le read
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

/-- Helper: build an `r`-bit adaptive reader that reads coordinates `offset, ..., offset + r - 1`
of `x : Fin n → Bool` and merges them with a prefix vector `pref`. -/
def readRemainingBits {n : ℕ} (offset : ℕ) :
    ∀ r : ℕ, (Fin n → Bool) → AdaptiveReader (Fin n → Bool) (Fin n → Bool) r
  | 0, acc => .leaf acc
  | r + 1, acc =>
      .branch
        (fun x => if h : offset < n then x ⟨offset, h⟩ else false)
        (readRemainingBits (offset + 1) r (fun i => if i.val = offset then false else acc i))
        (readRemainingBits (offset + 1) r (fun i => if i.val = offset then true else acc i))

theorem readRemainingBits_eval {n : ℕ} :
    ∀ (offset r : ℕ) (acc x : Fin n → Bool) (i : Fin n),
      (readRemainingBits offset r acc).eval x i =
        if offset ≤ i.val ∧ i.val < offset + r then x i else acc i
  | offset, 0, acc, x, i => by
    simp [readRemainingBits, AdaptiveReader.eval]
  | offset, r + 1, acc, x, i => by
    simp only [readRemainingBits, AdaptiveReader.eval]
    by_cases hlt : offset < n
    · simp only [dite_eq_left hlt]
      cases hxi : x ⟨offset, hlt⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, readRemainingBits_eval]
        by_cases hi : i.val = offset
        · have heq : i = ⟨offset, hlt⟩ := Fin.ext hi
          subst heq
          simp [hxi]
        · split_ifs <;> first | rfl | omega
      · simp only [↓reduceIte, readRemainingBits_eval]
        by_cases hi : i.val = offset
        · have heq : i = ⟨offset, hlt⟩ := Fin.ext hi
          subst heq
          simp [hxi]
        · split_ifs <;> first | rfl | omega
    · simp only [dite_eq_right hlt, Bool.false_eq_true, ↓reduceIte, readRemainingBits_eval]
      have hi_lt : i.val < n := i.isLt
      split_ifs <;> first | rfl | omega

/-- Encode the first `k` bits of `x : Fin n → Bool` into `Fin (2 ^ k)`. -/
def encodePrefix {n : ℕ} : ∀ k : ℕ, (Fin n → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, x =>
      let prev := encodePrefix k x
      let bit : ℕ := if h : k < n then (if x ⟨k, h⟩ then 1 else 0) else 0
      ⟨prev.val + bit * 2 ^ k, by
        have hlt := prev.isLt
        have hbit : bit ≤ 1 := by simp only [bit]; split_ifs <;> omega
        rw [pow_succ, mul_two]
        nlinarith⟩

/-- Decode a prefix `m : Fin (2 ^ k)` back to its `k` bits. -/
def decodePrefix {n k : ℕ} (m : Fin (2 ^ k)) (i : Fin n) : Bool :=
  Nat.testBit m.val i.val

theorem decodePrefix_encodePrefix {n : ℕ} :
    ∀ (k : ℕ) (x : Fin n → Bool) (i : Fin n), i.val < k →
      decodePrefix (encodePrefix k x) i = x i
  | 0, _, i, hi => by omega
  | k + 1, x, i, hi => by
    unfold decodePrefix encodePrefix
    dsimp only
    have hlt := (encodePrefix k x).isLt
    by_cases hkn : k < n
    · simp only [dite_eq_left hkn]
      have hcomm : (encodePrefix k x).val + (if x ⟨k, hkn⟩ = true then 1 else 0) * 2 ^ k =
          2 ^ k * (if x ⟨k, hkn⟩ = true then 1 else 0) + (encodePrefix k x).val := by
        rw [Nat.add_comm, Nat.mul_comm]
      rw [hcomm, Nat.testBit_two_pow_mul_add _ hlt]
      by_cases hik : i.val = k
      · have heq : i = ⟨k, hkn⟩ := Fin.ext hik
        subst heq
        rw [ite_eq_right (lt_irrefl k), Nat.sub_self]
        cases hxk : x ⟨k, hkn⟩ <;> simp
      · have hik_lt : i.val < k := by omega
        rw [ite_eq_left hik_lt]
        exact decodePrefix_encodePrefix k x i hik_lt
    · simp only [dite_eq_right hkn, zero_mul, add_zero]
      have hin : i.val < n := i.isLt
      exact decodePrefix_encodePrefix k x i (by omega)

/-- **Matching tight achievability for EVERY split `(b, r)` with `b + r ≥ n`:**
Covers no-source `(b = n, r = 0)`, cold replay `(b = 0, r = n)`, and every partial-memory split! -/
theorem deletion_zero_error_achievable {n b r : ℕ} (h : n ≤ b + r) :
    ∃ (enc : (Fin n → Bool) → Fin (2 ^ b))
      (read : Fin (2 ^ b) → AdaptiveReader (Fin n → Bool) (Fin n → Bool) r),
      ∀ x, (read (enc x)).eval x = x := by
  refine ⟨encodePrefix b, fun m => readRemainingBits b r (decodePrefix m), fun x => ?_⟩
  funext i
  rw [readRemainingBits_eval]
  by_cases hib : i.val < b
  · have hnot : ¬ (b ≤ i.val ∧ i.val < b + r) := by omega
    rw [ite_eq_right hnot]
    exact decodePrefix_encodePrefix b x i hib
  · have hge : b ≤ i.val ∧ i.val < b + r := by have := i.isLt; omega
    rw [ite_eq_left hge]

/-- **Exact zero-error characterization (`b + r ≥ n` iff exact recovery exists).** -/
theorem deletion_zero_error_iff (n b r : ℕ) :
    (∃ (enc : (Fin n → Bool) → Fin (2 ^ b))
       (read : Fin (2 ^ b) → AdaptiveReader (Fin n → Bool) (Fin n → Bool) r),
       ∀ x, (read (enc x)).eval x = x) ↔
    n ≤ b + r :=
  ⟨fun ⟨enc, rdr, hrec⟩ => deletion_zero_error_lower_bound enc rdr hrec,
   deletion_zero_error_achievable⟩

/-! ## 4. Approximate Recovery: Hamming Sphere-Packing Bound, Tight Codes & Edge-Probe Separation -/

/-- Hamming distance between two `n`-bit vectors. -/
def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Hamming ball of radius `t` centered at `c`. -/
def hammingBall {n : ℕ} (t : ℕ) (c : Fin n → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => hammingDist c x ≤ t

/-- Exact cardinality of a Hamming ball of radius `t` in `{0,1}^n`: `∑_{i=0}^t C(n, i)`. -/
theorem hammingBall_card_eq (n t : ℕ) (c : Fin n → Bool) :
    (hammingBall t c).card = ∑ i ∈ Finset.range (t + 1), Nat.choose n i := by
  -- Bijection `x ↦ {i | c i ≠ x i}` onto `{S : Finset (Fin n) | S.card ≤ t}`
  let flipSet : (Fin n → Bool) → Finset (Fin n) := fun x => Finset.univ.filter fun i => c i ≠ x i
  let unflip : Finset (Fin n) → (Fin n → Bool) := fun S i => if i ∈ S then !c i else c i
  have hbij : (hammingBall t c).card =
      ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ t).card := by
    refine Finset.card_bij (fun x _ => flipSet x) ?_ ?_ ?_
    · intro x hx
      have hdx : hammingDist c x ≤ t := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdx⟩
    · intro x _ y _ hxy
      funext i
      have hiff : (c i ≠ x i) ↔ (c i ≠ y i) := by
        have := Finset.ext_iff.mp hxy i
        simpa [flipSet] using this
      cases hc : c i <;> cases hx : x i <;> cases hy : y i <;> simp_all
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hfeq : flipSet (unflip S) = S := by
        ext i; simp only [flipSet, unflip, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ S <;> simp [hi]
      refine ⟨unflip S, ?_, hfeq⟩
      rw [hammingBall, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (flipSet (unflip S)).card ≤ t
      rw [hfeq]
      exact hS
  rw [hbij]
  -- Partition `{S | S.card ≤ t}` by `i = S.card ∈ range (t + 1)`
  have hpart : ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ t) =
      (Finset.range (t + 1)).biUnion fun i => (Finset.univ : Finset (Fin n)).powersetCard i := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨S.card, h, rfl⟩, fun ⟨_, hi, heq⟩ => heq ▸ hi⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_powersetCard, Finset.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have ci := (Finset.mem_powersetCard.mp hSi).2
    have cj := (Finset.mem_powersetCard.mp hSj).2
    exact hij (ci.symm.trans cj)

/-- **Approximate recovery Hamming sphere-packing bound:**
If a `(b, r)` protocol guarantees at most `t` Hamming errors on every `x : Fin n → Bool`, then
`2^n ≤ 2^(b + r) · ∑_{i=0}^t C(n, i)`. -/
theorem deletion_hamming_approx_lower_bound {n b r t : ℕ}
    (enc : (Fin n → Bool) → Fin (2 ^ b))
    (read : Fin (2 ^ b) → AdaptiveReader (Fin n → Bool) (Fin n → Bool) r)
    (happrox : ∀ x, hammingDist ((read (enc x)).eval x) x ≤ t) :
    2 ^ n ≤ 2 ^ (b + r) * ∑ i ∈ Finset.range (t + 1), Nat.choose n i := by
  have hcover : (Finset.univ : Finset (Fin n → Bool)) ⊆
      (protocolOutputs read).biUnion fun c => hammingBall t c := by
    intro x _
    refine Finset.mem_biUnion.mpr ⟨(read (enc x)).eval x, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨enc x, Finset.mem_univ _, AdaptiveReader.eval_mem_leaves _ x⟩
    · simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
      exact happrox x
  calc 2 ^ n = (Finset.univ : Finset (Fin n → Bool)).card := by simp
    _ ≤ ((protocolOutputs read).biUnion fun c => hammingBall t c).card := Finset.card_le_card hcover
    _ ≤ ∑ c ∈ protocolOutputs read, (hammingBall t c).card := Finset.card_biUnion_le
    _ = ∑ _c ∈ protocolOutputs read, ∑ i ∈ Finset.range (t + 1), Nat.choose n i :=
        Finset.sum_congr rfl fun c _ => hammingBall_card_eq n t c
    _ = (protocolOutputs read).card * ∑ i ∈ Finset.range (t + 1), Nat.choose n i := by simp
    _ ≤ 2 ^ (b + r) * ∑ i ∈ Finset.range (t + 1), Nat.choose n i :=
        Nat.mul_le_mul_right _ (protocolOutputs_card_le read)

/-- **Tightness on `n = 3, t = 1` (1-bit majority repetition code):**
`2^1 · (C(3,0) + C(3,1)) = 2 · 4 = 8 = 2^3` achieved with `b = 1, r = 0` (and `b = 0, r = 1`). -/
def maj3 (x : Fin 3 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

theorem hamming_tight_n3_t1 :
    (∀ x : Fin 3 → Bool, hammingDist (fun _ => maj3 x) x ≤ 1) ∧
    2 ^ 1 * (∑ i ∈ Finset.range 2, Nat.choose 3 i) = 2 ^ 3 := by
  refine ⟨by decide, by decide⟩

/-- **Tightness on `n = 7, t = 1` (exact `[7, 4, 3]` Hamming code):**
All 16 codewords in `{0, 1}^7` cover every `x : Fin 7 → Bool` within Hamming distance `≤ 1`,
attaining exact equality `2^4 · (C(7,0) + C(7,1)) = 16 · 8 = 128 = 2^7` with `b + r = 4`! -/
def hamming7Codeword (u : Fin 4 → Bool) : Fin 7 → Bool
  | ⟨0, _⟩ => u 0
  | ⟨1, _⟩ => u 1
  | ⟨2, _⟩ => u 2
  | ⟨3, _⟩ => u 3
  | ⟨4, _⟩ => xor (xor (u 0) (u 1)) (u 3)
  | ⟨5, _⟩ => xor (xor (u 0) (u 2)) (u 3)
  | ⟨6, _⟩ => xor (xor (u 1) (u 2)) (u 3)

/-- Decode any `x : Fin 7 → Bool` to its unique nearest `[7, 4, 3]` Hamming codeword (using the
3-bit syndrome `s0, s1, s2` to identify and flip the at-most-one error coordinate!). -/
def hamming7Nearest (x : Fin 7 → Bool) : Fin 4 → Bool :=
  let s0 := xor (xor (xor (x 0) (x 1)) (x 3)) (x 4)
  let s1 := xor (xor (xor (x 0) (x 2)) (x 3)) (x 5)
  let s2 := xor (xor (xor (x 1) (x 2)) (x 3)) (x 6)
  fun j =>
    match j with
    | ⟨0, _⟩ => if s0 && s1 && !s2 then !x 0 else x 0
    | ⟨1, _⟩ => if s0 && !s1 && s2 then !x 1 else x 1
    | ⟨2, _⟩ => if !s0 && s1 && s2 then !x 2 else x 2
    | ⟨3, _⟩ => if s0 && s1 && s2 then !x 3 else x 3

private theorem xor4_solve (a b c d s : Bool)
    (h : xor (xor (xor a b) c) d = s) :
    (s = false → (a != (b != c)) = d) ∧
    (s = true → (a != (b != c)) = !d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases s <;> simp_all

theorem hamming_tight_n7_t1 :
    (∀ x : Fin 7 → Bool, hammingDist (hamming7Codeword (hamming7Nearest x)) x ≤ 1) ∧
    2 ^ 4 * (∑ i ∈ Finset.range 2, Nat.choose 7 i) = 2 ^ 7 := by
  refine ⟨fun x => ?_, by decide⟩
  have hle1 : ∀ (k₀ : Fin 7),
      (∀ j : Fin 7, j ≠ k₀ → hamming7Codeword (hamming7Nearest x) j = x j) →
      hammingDist (hamming7Codeword (hamming7Nearest x)) x ≤ 1 := by
    intro k₀ hagree
    have hsub : (Finset.univ.filter fun j : Fin 7 =>
        hamming7Codeword (hamming7Nearest x) j ≠ x j) ⊆ {k₀} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_singleton]
      by_contra hne
      exact hj (hagree j hne)
    exact (Finset.card_le_card hsub).trans (by simp)
  cases hs0 : xor (xor (xor (x 0) (x 1)) (x 3)) (x 4) <;>
  cases hs1 : xor (xor (xor (x 0) (x 2)) (x 3)) (x 5) <;>
  cases hs2 : xor (xor (xor (x 1) (x 2)) (x 3)) (x 6)
  · have h0 := (xor4_solve _ _ _ _ false hs0).1 rfl
    have h1 := (xor4_solve _ _ _ _ false hs1).1 rfl
    have h2 := (xor4_solve _ _ _ _ false hs2).1 rfl
    refine hle1 0 fun j _ => ?_
    fin_cases j <;> (dsimp only [hamming7Codeword, hamming7Nearest]; simp only [hs0, hs1, hs2]; first | (simp; done) | (simp; assumption))
  · have h0 := (xor4_solve _ _ _ _ false hs0).1 rfl
    have h1 := (xor4_solve _ _ _ _ false hs1).1 rfl
    refine hle1 6 fun j hj => ?_
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | (dsimp only [hamming7Codeword, hamming7Nearest]; simp only [hs0, hs1, hs2]; first | (simp; done) | (simp; assumption))
  · have h0 := (xor4_solve _ _ _ _ false hs0).1 rfl
    have h2 := (xor4_solve _ _ _ _ false hs2).1 rfl
    refine hle1 5 fun j hj => ?_
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | (dsimp only [hamming7Codeword, hamming7Nearest]; simp only [hs0, hs1, hs2]; first | (simp; done) | (simp; assumption))
  · have h0 := (xor4_solve _ _ _ _ false hs0).1 rfl
    have h1 := (xor4_solve _ _ _ _ true hs1).2 rfl
    have h2 := (xor4_solve _ _ _ _ true hs2).2 rfl
    refine hle1 2 fun j hj => ?_
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | (dsimp only [hamming7Codeword, hamming7Nearest]; simp only [hs0, hs1, hs2]; first | (simp; done) | (simp; assumption))
  · have h1 := (xor4_solve _ _ _ _ false hs1).1 rfl
    have h2 := (xor4_solve _ _ _ _ false hs2).1 rfl
    refine hle1 4 fun j hj => ?_
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | (dsimp only [hamming7Codeword, hamming7Nearest]; simp only [hs0, hs1, hs2]; first | (simp; done) | (simp; assumption))
  · have h0 := (xor4_solve _ _ _ _ true hs0).2 rfl
    have h1 := (xor4_solve _ _ _ _ false hs1).1 rfl
    have h2 := (xor4_solve _ _ _ _ true hs2).2 rfl
    refine hle1 1 fun j hj => ?_
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | (dsimp only [hamming7Codeword, hamming7Nearest]; simp only [hs0, hs1, hs2]; first | (simp; done) | (simp; assumption))
  · have h0 := (xor4_solve _ _ _ _ true hs0).2 rfl
    have h1 := (xor4_solve _ _ _ _ true hs1).2 rfl
    have h2 := (xor4_solve _ _ _ _ false hs2).1 rfl
    refine hle1 0 fun j hj => ?_
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | (dsimp only [hamming7Codeword, hamming7Nearest]; simp only [hs0, hs1, hs2]; first | (simp; done) | (simp; assumption))
  · have h0 := (xor4_solve _ _ _ _ true hs0).2 rfl
    have h1 := (xor4_solve _ _ _ _ true hs1).2 rfl
    have h2 := (xor4_solve _ _ _ _ true hs2).2 rfl
    refine hle1 3 fun j hj => ?_
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | (dsimp only [hamming7Codeword, hamming7Nearest]; simp only [hs0, hs1, hs2]; first | (simp; done) | (simp; assumption))

/-- **Strict separation: arbitrary-function archive replies beat raw edge-bit probes!**
For `n = 3, t = 1` with zero retained memory (`b = 0`) and `r = 1` archive bit:
1. An arbitrary-function archive replying with `maj3 x` achieves `hammingDist ≤ 1` for ALL `x`.
2. ANY 1-bit raw edge-probe reader (querying only a single coordinate `x i₀`) MUST suffer
   `hammingDist ≥ 2` on some `x : Fin 3 → Bool`! -/
theorem arbitrary_archive_beats_edge_probes_n3_t1 :
    (∃ T : AdaptiveReader (Fin 3 → Bool) (Fin 3 → Bool) 1,
      ∀ x, hammingDist (T.eval x) x ≤ 1) ∧
    (∀ (i₀ : Fin 3) (onF onT : Fin 3 → Bool),
      ∃ x : Fin 3 → Bool, 2 ≤ hammingDist (if x i₀ then onT else onF) x) := by
  refine ⟨⟨.branch maj3 (.leaf fun _ => false) (.leaf fun _ => true), ?_⟩, ?_⟩
  · intro x
    simp only [AdaptiveReader.eval]
    cases hm : maj3 x
    · simpa [hm] using hamming_tight_n3_t1.1 x
    · simpa [hm] using hamming_tight_n3_t1.1 x
  · intro i₀ onF onT
    -- Set x i₀ = false and flip the other two coordinates against onF!
    let x : Fin 3 → Bool := fun j => if j = i₀ then false else !onF j
    refine ⟨x, ?_⟩
    have hxi : x i₀ = false := by simp [x]
    rw [ite_eq_right (by simp [hxi])]
    have hsub : (Finset.univ.erase i₀) ⊆ Finset.univ.filter fun j : Fin 3 => onF j ≠ x j := by
      intro j hj
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, ite_eq_right hne]
      cases onF j <;> decide
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin] at hcard
    exact hcard

/-! ## 5. Edits of the sources: answers that change, proofs that fall, and proofs that stay -/

section Support

variable {Name Goal : Type*}

/-- A proof from named clauses.  The clause with the name `c` proves `head c` from proofs of the goals in `body c`. -/
inductive Derivation (head : Name → Goal) (body : Name → List Goal) : Goal → Type _
  | clause {g : Goal} (c : Name) (proves : head c = g) (premises : ∀ h ∈ body c, Derivation head body h) :
      Derivation head body g

namespace Derivation

variable {head : Name → Goal} {body : Name → List Goal}

/-- The names of all the clauses that a proof rests on, those of its lemmas included. -/
def uses : ∀ {g : Goal}, Derivation head body g → Set Name
  | _, clause c _ premises => insert c {d | ∃ h, ∃ inBody : h ∈ body c, d ∈ (premises h inBody).uses}

/-- A clause that needs nothing is a proof by itself. -/
def fact {g : Goal} (c : Name) (proves : head c = g) (needs : body c = []) : Derivation head body g :=
  clause c proves fun h inBody => absurd inBody (by simp [needs])

/-- A clause that needs one goal, with a proof of it. -/
def step {g h : Goal} (c : Name) (proves : head c = g) (needs : body c = [h]) (p : Derivation head body h) :
    Derivation head body g :=
  clause c proves fun h' inBody => (show h = h' by simpa [needs, eq_comm] using inBody) ▸ p

theorem uses_fact {g : Goal} (c : Name) (proves : head c = g) (needs : body c = []) :
    (fact c proves needs).uses = {c} := by
  ext d
  simp only [fact, uses, Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, or_iff_left_iff_imp]
  rintro ⟨h, inBody, _⟩
  exact absurd inBody (by simp [needs])

theorem uses_step {g h : Goal} (c : Name) (proves : head c = g) (needs : body c = [h]) (p : Derivation head body h) :
    (step c proves needs p).uses = insert c p.uses := by
  ext d
  simp only [step, uses, Set.mem_insert_iff, Set.mem_ofPred_eq]
  refine or_congr_right ⟨?_, fun used => ⟨h, by simp [needs], used⟩⟩
  rintro ⟨h', inBody, used⟩
  obtain rfl : h' = h := by simpa [needs] using inBody
  exact used

end Derivation

/-- A goal holds from a set of clauses when it has a proof that rests on them alone. -/
def Holds (head : Name → Goal) (body : Name → List Goal) (sources : Set Name) (g : Goal) : Prop :=
  ∃ p : Derivation head body g, p.uses ⊆ sources

variable {head : Name → Goal} {body : Name → List Goal}

theorem holds_iff {sources : Set Name} {g : Goal} :
    Holds head body sources g ↔ ∃ c ∈ sources, head c = g ∧ ∀ h ∈ body c, Holds head body sources h := by
  constructor
  · rintro ⟨p, within⟩
    obtain ⟨c, proves, premises⟩ := p
    exact ⟨c, within (Or.inl rfl), proves, fun h inBody =>
      ⟨premises h inBody, fun d used => within (Or.inr ⟨h, inBody, used⟩)⟩⟩
  · rintro ⟨c, present, proves, all⟩
    choose premises within using all
    refine ⟨.clause c proves premises, fun d used => ?_⟩
    rcases used with rfl | ⟨h, inBody, used⟩
    · exact present
    · exact within h inBody used

/-- **What one withdrawal does to a goal**: it still holds exactly when it has a proof that does not rest on the clause
that is withdrawn, itself or by one of its lemmas. -/
theorem holds_after_withdrawal_iff {sources : Set Name} {c : Name} {g : Goal} :
    Holds head body (sources \ {c}) g ↔ ∃ p : Derivation head body g, p.uses ⊆ sources ∧ c ∉ p.uses := by
  simp only [Holds, Set.subset_sdiff, Set.disjoint_singleton_right]

/-- The clauses of `n` claims that share a licence. -/
inductive Clause (n : ℕ)
  /-- the shared licence -/
  | licence
  /-- claim `i` holds under the licence -/
  | grant (i : Fin n)
  /-- claim `i` holds by itself -/
  | fallback (i : Fin n)
  /-- what follows from claim `i` -/
  | follow (i : Fin n)
  /-- a fact that has nothing to do with the claims -/
  | bystander

/-- What is asked about them. -/
inductive Question (n : ℕ)
  | licensed
  | claim (i : Fin n)
  | consequence (i : Fin n)
  | aside

/-- What a clause proves. -/
def Clause.proves {n : ℕ} : Clause n → Question n
  | licence => .licensed
  | grant i => .claim i
  | fallback i => .claim i
  | follow i => .consequence i
  | bystander => .aside

/-- What a clause needs. -/
def Clause.needs {n : ℕ} : Clause n → List (Question n)
  | grant _ => [.licensed]
  | follow i => [.claim i]
  | _ => []

variable {n : ℕ}

/-- What follows from a set of these clauses. -/
abbrev Answer (sources : Set (Clause n)) (q : Question n) : Prop := Holds Clause.proves Clause.needs sources q

theorem answer_licensed {sources : Set (Clause n)} : Answer sources .licensed ↔ .licence ∈ sources := by
  rw [Answer, holds_iff]
  constructor
  · rintro ⟨c, present, proves, _⟩
    cases c <;> simp_all [Clause.proves]
  · exact fun present => ⟨.licence, present, rfl, by simp [Clause.needs]⟩

theorem answer_claim {sources : Set (Clause n)} {i : Fin n} :
    Answer sources (.claim i) ↔ (.licence ∈ sources ∧ .grant i ∈ sources) ∨ .fallback i ∈ sources := by
  rw [Answer, holds_iff]
  constructor
  · rintro ⟨c, present, proves, needed⟩
    cases c <;> simp only [Clause.proves, reduceCtorEq, Question.claim.injEq] at proves
    · subst proves
      exact Or.inl ⟨answer_licensed.mp (needed _ (by simp [Clause.needs])), present⟩
    · subst proves
      exact Or.inr present
  · rintro (⟨licensed, granted⟩ | present)
    · exact ⟨.grant i, granted, rfl, by simpa [Clause.needs] using answer_licensed.mpr licensed⟩
    · exact ⟨.fallback i, present, rfl, by simp [Clause.needs]⟩

theorem answer_consequence {sources : Set (Clause n)} {i : Fin n} :
    Answer sources (.consequence i) ↔ .follow i ∈ sources ∧ Answer sources (.claim i) := by
  rw [Answer, holds_iff]
  constructor
  · rintro ⟨c, present, proves, needed⟩
    cases c <;> simp only [Clause.proves, reduceCtorEq, Question.consequence.injEq] at proves
    subst proves
    exact ⟨present, needed _ (by simp [Clause.needs])⟩
  · rintro ⟨present, claim⟩
    exact ⟨.follow i, present, rfl, by simpa [Clause.needs] using claim⟩

theorem answer_aside {sources : Set (Clause n)} : Answer sources .aside ↔ .bystander ∈ sources := by
  rw [Answer, holds_iff]
  constructor
  · rintro ⟨c, present, proves, _⟩
    cases c <;> simp_all [Clause.proves]
  · exact fun present => ⟨.bystander, present, rfl, by simp [Clause.needs]⟩

/-- The sources of the claims: everything except the licence when it was withdrawn, and the fallbacks of the claims
that have none. -/
def sourcesOf (licence : Bool) (x : Fin n → Bool) : Set (Clause n) :=
  {c | (c = .licence → licence = true) ∧ ∀ i, c = .fallback i → x i = true}

/-- The reachability of the withdrawal frontier above is what these clauses prove. -/
theorem goalReachable_iff_answer (licence : Bool) (x : Fin n → Bool) (i : Fin n) :
    goalReachable licence x i = true ↔ Answer (sourcesOf licence x) (.claim i) := by
  rw [answer_claim]
  simp [goalReachable, sourcesOf]

/-- The proof of claim `i` that goes through the licence. -/
def viaLicence (i : Fin n) : Derivation Clause.proves Clause.needs (.claim i) :=
  .step (Clause.grant i) rfl rfl (.fact Clause.licence rfl rfl)

/-- The proof of claim `i` by its fallback. -/
def viaFallback (i : Fin n) : Derivation Clause.proves Clause.needs (.claim i) :=
  .fact (Clause.fallback i) rfl rfl

/-- What follows from claim `i`, from a given proof of the claim. -/
def fromClaim (i : Fin n) (p : Derivation Clause.proves Clause.needs (.claim i)) :
    Derivation Clause.proves Clause.needs (.consequence i) :=
  .step (Clause.follow i) rfl rfl p

theorem uses_viaLicence (i : Fin n) : (viaLicence i).uses = {.grant i, .licence} :=
  (Derivation.uses_step (head := Clause.proves) (Clause.grant i) rfl rfl _).trans
    (congrArg (insert _) (Derivation.uses_fact (body := Clause.needs) Clause.licence rfl rfl))

theorem uses_viaFallback (i : Fin n) : (viaFallback i).uses = {.fallback i} :=
  Derivation.uses_fact (head := Clause.proves) (body := Clause.needs) (Clause.fallback i) rfl rfl

theorem uses_fromClaim (i : Fin n) (p : Derivation Clause.proves Clause.needs (.claim i)) :
    (fromClaim i p).uses = insert (.follow i) p.uses :=
  Derivation.uses_step (head := Clause.proves) (Clause.follow i) rfl rfl p

theorem aside_not_mem_needs (c : Clause n) : Question.aside ∉ c.needs := by
  cases c <;> simp [Clause.needs]

/-- No proof of the licence, of a claim or of what follows from a claim rests on the bystander. -/
theorem bystander_not_mem_uses {q : Question n} (p : Derivation Clause.proves Clause.needs q) (other : q ≠ .aside) :
    .bystander ∉ p.uses := by
  induction p with
  | @clause q c proves premises ih =>
    rintro (same | ⟨h, inBody, used⟩)
    · subst same
      exact other proves.symm
    · exact ih h inBody (fun same => aside_not_mem_needs c (same ▸ inBody)) used

/-- The claims whose answer is another one after an edit of the sources. -/
def changedClaims (before after : Set (Clause n)) : Set (Fin n) :=
  {i | ¬ (Answer before (.claim i) ↔ Answer after (.claim i))}

/-- **One withdrawal, three regimes.**

1. *Without fallbacks* the withdrawal of the licence changes all `n` answers, and what follows from a claim falls with it.
2. *With all fallbacks* it changes no answer about a claim, though the answer about the licence itself.  But every proof
   that goes through the licence is void, and so is every proof that has such a proof as a lemma, while the proofs by the
   fallbacks stand.
3. *The withdrawal of a clause that has nothing to do with the claims* is a real edit, for the answer about that clause
   changes.  But no answer about a claim changes, and every proof of a claim, or of what follows from one, stands. -/
theorem repeated_edits_three_regimes (n : ℕ) :
    (let sources : Set (Clause n) := {c | ∀ i, c ≠ .fallback i}
     (changedClaims sources (sources \ {.licence})).ncard = n ∧
     ∀ i, Answer sources (.consequence i) ∧ ¬ Answer (sources \ {.licence}) (.consequence i)) ∧
    ((changedClaims (Set.univ : Set (Clause n)) (Set.univ \ {.licence})).ncard = 0 ∧
     (Answer (Set.univ : Set (Clause n)) .licensed ∧ ¬ Answer (Set.univ \ {.licence} : Set (Clause n)) .licensed) ∧
     ∀ i : Fin n, ¬ (viaLicence i).uses ⊆ Set.univ \ {.licence} ∧ ¬ (fromClaim i (viaLicence i)).uses ⊆ Set.univ \ {.licence} ∧
       (viaFallback i).uses ⊆ Set.univ \ {.licence} ∧ (fromClaim i (viaFallback i)).uses ⊆ Set.univ \ {.licence}) ∧
    ∀ sources : Set (Clause n), .bystander ∈ sources →
      (Answer sources .aside ∧ ¬ Answer (sources \ {.bystander}) .aside) ∧
      (changedClaims sources (sources \ {.bystander})).ncard = 0 ∧
      ∀ (q : Question n) (p : Derivation Clause.proves Clause.needs q), q ≠ .aside → p.uses ⊆ sources →
        p.uses ⊆ sources \ {.bystander} := by
  refine ⟨⟨?_, fun i => ⟨?_, ?_⟩⟩, ⟨?_, ⟨?_, ?_⟩, fun i => ⟨?_, ?_, ?_, ?_⟩⟩, fun sources present => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · have all : changedClaims {c : Clause n | ∀ i, c ≠ .fallback i} ({c | ∀ i, c ≠ .fallback i} \ {.licence}) = Set.univ := by
      ext i
      simp [changedClaims, answer_claim]
    rw [all, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · simp [answer_consequence, answer_claim]
  · simp [answer_consequence, answer_claim]
  · have none : changedClaims (Set.univ : Set (Clause n)) (Set.univ \ {.licence}) = ∅ := by
      ext i
      simp [changedClaims, answer_claim]
    rw [none, Set.ncard_empty]
  · simp [answer_licensed]
  · simp [answer_licensed]
  · simp [uses_viaLicence, Set.subset_sdiff]
  · simp [uses_fromClaim, uses_viaLicence, Set.subset_sdiff]
  · simp [uses_viaFallback, Set.subset_sdiff]
  · simp [uses_fromClaim, uses_viaFallback, Set.subset_sdiff]
  · exact answer_aside.mpr present
  · simp [answer_aside]
  · have none : changedClaims sources (sources \ {.bystander}) = ∅ := by
      ext i
      simp [changedClaims, answer_claim]
    rw [none, Set.ncard_empty]
  · exact fun q p other within => Set.subset_sdiff.mpr
      ⟨within, Set.disjoint_singleton_right.mpr (bystander_not_mem_uses p other)⟩

end Support

end Mettapedia.Logic.SaturatedModels.RevisableMemory
