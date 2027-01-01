module

public import Mettapedia.Languages.MeTTa.Relay.LocatedChoices
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

/-!
# Observation stratification, single-spend conservation, and reflective separation

Builds directly on `Mettapedia.Languages.MeTTa.Relay.LocatedChoices` (which
establishes order-free `Pays`, `exact`, `once`, `reorder`, `located`,
`with_answers`, `funded`, and `recover_residual`).

This module establishes the complementary laws required when funded cost-rho
choices compose with a contained host-evaluation responder:

1. **Single-firing spend conservation and conflict invalidation**:
   committing one concrete funded triple `⟨r, answerIdx, val⟩` spends `1 × need`
   (never `answers.length × need` or `|offers| × need`), decreases total purse
   stack depth by `r.card`, preserves occurrence-ID uniqueness, and immediately
   invalidates any conflicting candidate sharing an exhausted occurrence ID.

2. **Strict four-tier observation stratification** (instantiating
   `LocatedChoices.funded` / `LocatedChoices.alternatives`):
   - Tier 0: pre-projection funded triples `⟨r, answerIdx, val⟩` (`4` on 2 covers × 2 equal answers),
   - Tier 1 (`obsSpend`): physical receipt `Finset ℕ` (`2` distinct spends),
   - Tier 2 (`obsSucc`): residual located-purse multiset + delivered host value
     (`2` on distinct residual tails vs. `1` on identical tails),
   - Tier 3 (`obsVal`): delivered host value alone (`1`).
   Explicit impossibility theorems prove that quotienting by visible host value
   is unsound for successor-bag and receipt observers, and quotienting by
   successor bag is unsound for receipt observers even when residual tails match.

3. **Single-message reflective substitution separation**:
   separates name equivalence `@(*n) = n` from COMM-time elimination of a
   substituted drop `*x[x := @q] = q` (derived from ONE message `q` together
   with `x[x := @q] = @q`), inert static `*(@P)`, nested shadowing, capture
   avoidance, and closed-quote scope sealing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.HostedObservationStratification

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost
open Mettapedia.Languages.MeTTa.Relay.LocatedChoices

section SpendConservation

/-- Spendable signatures stored across the head and remaining stack of a purse. -/
def storedSigs (p : Purse) : Multiset String :=
  p.head.toMultiset + (p.tail.map RawCostSig.toMultiset).sum

/-- Total stored signatures across an active located-purse pool. -/
def poolStoredSigs (pool : List Purse) : Multiset String :=
  (pool.map storedSigs).sum

/-- Total number of stacked token heads in one active purse (`1` for head + tail length). -/
def purseDepth (p : Purse) : ℕ :=
  1 + p.tail.length

/-- Total number of stacked token heads across an active located-purse pool. -/
def poolDepth (pool : List Purse) : ℕ :=
  (pool.map purseDepth).sum

/-- Expose the next token head after spending `p.head`, or `none` if `p` is now empty. -/
def popPurse (p : Purse) : Option Purse :=
  match p.tail with
  | [] => none
  | h :: t => some ⟨p.index, p.location, h, t⟩

/-- Active spendable purses remaining after committing receipt `r` against `pool`. -/
def spendActive (pool : List Purse) (r : Finset ℕ) : List Purse :=
  pool.filterMap fun p => if p.index ∈ r then popPurse p else some p

/-- Residual located-purse multiset (retaining depleted empty purses and tails,
erasing physical occurrence IDs). -/
def residualPurseBag (pool : List Purse) (r : Finset ℕ) : Multiset RawCostTerm :=
  Multiset.ofList <| pool.map fun p =>
    if p.index ∈ r then RawCostTerm.purse p.location p.tail
    else RawCostTerm.purse p.location (p.head :: p.tail)

private theorem popPurse_storedSigs (p : Purse) :
    storedSigs p =
      p.head.toMultiset +
        match popPurse p with
        | none => (0 : Multiset String)
        | some q => storedSigs q := by
  cases ht : p.tail with
  | nil => simp [storedSigs, popPurse, ht]
  | cons h t =>
      simp only [storedSigs, popPurse, ht, List.map_cons, List.sum_cons]

private theorem popPurse_depth (p : Purse) :
    purseDepth p =
      1 + match popPurse p with
        | none => 0
        | some q => purseDepth q := by
  cases ht : p.tail with
  | nil =>
      unfold purseDepth popPurse
      rw [ht]
      rfl
  | cons h t =>
      unfold purseDepth popPurse
      rw [ht]
      simp only [List.length_cons]
      omega

private theorem spendActive_storedSigs_aux (pool : List Purse) (r : Finset ℕ) :
    poolStoredSigs pool =
      poolStoredSigs (spendActive pool r) + rawSelectedSpend (choose pool r) := by
  induction pool with
  | nil => simp [poolStoredSigs, spendActive, choose, select, rawSelectedSpend]
  | cons p ps ih =>
      by_cases hmem : p.index ∈ r
      · simp only [poolStoredSigs, spendActive, List.map_cons, List.sum_cons,
          List.filterMap_cons, hmem, ↓reduceIte, choose, select, List.filter_cons,
          decide_true, rawSelectedSpend]
        have hpop := popPurse_storedSigs p
        cases hp : popPurse p with
        | none =>
            simp only [hp, add_zero] at hpop ⊢
            simp only [poolStoredSigs, spendActive, choose, select, rawSelectedSpend] at ih
            rw [hpop, ih]
            simp only [add_left_comm]
        | some q =>
            simp only [hp] at hpop ⊢
            simp only [List.map_cons, List.sum_cons]
            simp only [poolStoredSigs, spendActive, choose, select, rawSelectedSpend] at ih
            rw [hpop, ih]
            simp only [add_assoc, add_left_comm, add_comm]
      · simp only [poolStoredSigs, spendActive, List.map_cons, List.sum_cons,
          List.filterMap_cons, hmem, ↓reduceIte, choose, select, List.filter_cons,
          decide_false, Bool.false_eq_true, rawSelectedSpend]
        simp only [poolStoredSigs, spendActive, choose, select, rawSelectedSpend] at ih
        rw [ih]
        simp only [add_assoc]

private theorem spendActive_depth_aux (pool : List Purse) (r : Finset ℕ) :
    poolDepth pool = poolDepth (spendActive pool r) + (choose pool r).length := by
  induction pool with
  | nil => simp [poolDepth, spendActive, choose, select]
  | cons p ps ih =>
      by_cases hmem : p.index ∈ r
      · simp only [poolDepth, spendActive, List.map_cons, List.sum_cons,
          List.filterMap_cons, hmem, ↓reduceIte, choose, select, List.filter_cons,
          decide_true, List.length_cons]
        have hpop := popPurse_depth p
        cases hp : popPurse p with
        | none =>
            simp only [hp, add_zero] at hpop ⊢
            simp only [poolDepth, spendActive, choose, select] at ih
            omega
        | some q =>
            simp only [hp] at hpop ⊢
            simp only [List.map_cons, List.sum_cons]
            simp only [poolDepth, spendActive, choose, select] at ih
            omega
      · simp only [poolDepth, spendActive, List.map_cons, List.sum_cons,
          List.filterMap_cons, hmem, ↓reduceIte, choose, select, List.filter_cons,
          decide_false, Bool.false_eq_true]
        simp only [poolDepth, spendActive, choose, select] at ih
        omega

/-- Committing a receipt preserves physical occurrence-ID uniqueness on the
remaining active purse pool. -/
theorem spendActive_indices_sublist (pool : List Purse) (r : Finset ℕ) :
    ((spendActive pool r).map RawIndexedPurse.index).Sublist
      (pool.map RawIndexedPurse.index) := by
  induction pool with
  | nil => simp [spendActive]
  | cons p ps ih =>
      simp only [spendActive, List.filterMap_cons, List.map_cons]
      by_cases hmem : p.index ∈ r
      · simp only [hmem, ↓reduceIte]
        cases hp : popPurse p with
        | none => exact List.Sublist.cons _ ih
        | some q =>
            have hidx : q.index = p.index := by
              cases ht : p.tail <;> simp [popPurse, ht] at hp
              cases hp; rfl
            simp only [List.map_cons, hidx]
            exact List.Sublist.cons_cons _ ih
      · simp only [hmem, ↓reduceIte, List.map_cons]
        exact List.Sublist.cons_cons _ ih

theorem spendActive_nodup {pool : List Purse} (distinct : (pool.map RawIndexedPurse.index).Nodup)
    (r : Finset ℕ) :
    ((spendActive pool r).map RawIndexedPurse.index).Nodup :=
  distinct.sublist (spendActive_indices_sublist pool r)

/-- Single-firing signature conservation: committing any funded receipt `r`
spends exactly `1 × need`, never multiplied by the number of host answers
or competing receipts. -/
theorem single_firing_inventory_balance {pool : List Purse} {need : RawCostSig}
    (distinct : (pool.map RawIndexedPurse.index).Nodup)
    (valid : ∀ p ∈ pool, p.head.valid = true)
    {r : Finset ℕ} (hr : r ∈ offers pool need) :
    poolStoredSigs pool = poolStoredSigs (spendActive pool r) + need.toMultiset := by
  have hpays := (exact distinct valid r).mp hr
  have hcharge := (charge distinct r).mp hpays
  rw [spendActive_storedSigs_aux pool r, hcharge.2]

/-- Single-firing head-count conservation: committing any funded receipt `r`
removes exactly `r.card` token heads (for a singleton cover, exactly `1` head). -/
theorem single_firing_head_count {pool : List Purse} {need : RawCostSig}
    (distinct : (pool.map RawIndexedPurse.index).Nodup)
    (valid : ∀ p ∈ pool, p.head.valid = true)
    {r : Finset ℕ} (hr : r ∈ offers pool need) :
    poolDepth pool = poolDepth (spendActive pool r) + r.card := by
  have hpays := (exact distinct valid r).mp hr
  have hsub : r ⊆ receipt pool := ((charge distinct r).mp hpays).1
  have hlen : (choose pool r).length = r.card := by
    have hsel : receipt (choose pool r) = r := selected RawIndexedPurse.index r hsub
    have hnd : ((choose pool r).map RawIndexedPurse.index).Nodup :=
      distinct.sublist (List.filter_sublist.map RawIndexedPurse.index)
    have hcard : r.card = (choose pool r).length := by
      calc
        r.card = (receipt (choose pool r)).card := by rw [hsel]
        _ = ((choose pool r).map RawIndexedPurse.index).length := by
            unfold receipt keys
            exact List.toFinset_card_of_nodup hnd
        _ = (choose pool r).length := List.length_map _
    exact hcard.symm
  rw [spendActive_depth_aux pool r, hlen]

/-- If a spent purse `p ∈ pool` has an empty tail, its occurrence ID vanishes from
`spendActive pool r`. -/
theorem spent_empty_id_absent {pool : List Purse}
    (distinct : (pool.map RawIndexedPurse.index).Nodup)
    {r : Finset ℕ} {p : Purse} (hp : p ∈ pool) (hspent : p.index ∈ r) (hempty : p.tail = []) :
    p.index ∉ receipt (spendActive pool r) := by
  rw [mem_keys]
  rintro ⟨q, hq, hidx⟩
  unfold spendActive at hq
  rw [List.mem_filterMap] at hq
  obtain ⟨src, hsrc, hstep⟩ := hq
  have hsrcIdx : src.index = q.index := by
    by_cases hs : src.index ∈ r
    · simp only [hs, ↓reduceIte] at hstep
      cases ht : src.tail <;> simp [popPurse, ht] at hstep
      cases hstep; rfl
    · simp only [hs, ↓reduceIte, Option.some.injEq] at hstep
      cases hstep; rfl
  have hndPool := rawIndexedPurses_nodup_of_indices_nodup distinct
  have hEqSrc : src = p :=
    (List.nodup_map_iff_inj_on hndPool).mp distinct src hsrc p hp (hsrcIdx.trans hidx)
  subst hEqSrc
  simp [hspent, popPurse, hempty] at hstep

/-- Conflict invalidation: if a committed receipt `r` exhausts an occurrence `p`
(`p.tail = []`), then EVERY other receipt `r'` referencing `p.index` is
immediately invalidated in `spendActive pool r`. -/
theorem conflicting_exhausted_receipt_invalidated {pool : List Purse}
    (distinct : (pool.map RawIndexedPurse.index).Nodup)
    {r r' : Finset ℕ} {p : Purse} (hp : p ∈ pool)
    (hspent : p.index ∈ r) (hconflict : p.index ∈ r') (hempty : p.tail = [])
    (need' : Multiset String) :
    ¬ Pays (spendActive pool r).toFinset need' r' := by
  intro hpays
  have hsub := hpays.1
  have hmem : p.index ∈ (spendActive pool r).toFinset.image RawIndexedPurse.index := hsub hconflict
  have hkey : p.index ∈ receipt (spendActive pool r) := by
    simpa [receipt, keys] using hmem
  exact spent_empty_id_absent distinct hp hspent hempty hkey

end SpendConservation

section ObservationStratification

variable {Val : Type}

/-- Pre-projection funded choice triple `⟨receipt, answerIdx, val⟩`, instantiating
`LocatedChoices.alternatives` for receipt-dependent host replies of type `Val`. -/
abbrev FundedChoice (Val : Type) := Σ _ : Finset ℕ, ℕ × Val

/-- All pre-projection funded choices of one composed cost + host-eval transition
over a paused/resumed cover cursor. -/
def hostedChoices (budgets : List ℕ) (need : RawCostSig) (pool : List Purse)
    (reply : Finset ℕ → List Val) : List (FundedChoice Val) :=
  (receipts budgets need pool).flatMap (alternatives (A := fun _ => Val) reply)

/-- Exact membership and duplicate-free characterization of `hostedChoices`
directly instantiating `LocatedChoices.funded` (with no `DecidableEq` on `Val`
and allowing receipt-dependent host replies). -/
theorem hostedChoices_funded {config : RawCostConfig}
    (wf : config.Forall (fun term => term.wellFormed = true))
    (location : RawCostName) {pool : List Purse}
    (rows : pool.Perm (matchingPurses location config.purses))
    (budgets : List ℕ) (d : RawCostSig) (reply : Finset ℕ → List Val) :
    (hostedChoices budgets d pool reply).Nodup ∧
      ∀ (r : Finset ℕ) (i : ℕ) (value : Val),
        (⟨r, i, value⟩ : FundedChoice Val) ∈ hostedChoices budgets d pool reply ↔
          Pays (matchingPurses location config.purses).toFinset d.toMultiset r ∧
          (reply r)[i]? = some value :=
  funded (A := fun _ => Val) wf location rows budgets d reply

/-- Order, factor-permutation, and pause invariance of pre-projection
funded choice triples (direct corollary of `LocatedChoices.with_answers`). -/
theorem hostedChoices_perm_invariant {pool other : List Purse} {need target : RawCostSig}
    (distinct : (pool.map RawIndexedPurse.index).Nodup)
    (valid : ∀ p ∈ pool, p.head.valid = true)
    (rows : pool.Perm other) (factors : need.Perm target)
    (bs cs : List ℕ) (reply : Finset ℕ → List Val) :
    (hostedChoices bs need pool reply).Perm (hostedChoices cs target other reply) :=
  with_answers (alternatives (A := fun _ => Val) reply)
    distinct valid rows factors bs cs

/-- Exact pre-projection alternative count for a uniform reply stream `answers`:
`|offers| * answers.length`. -/
theorem hostedChoices_length_const (budgets : List ℕ) (need : RawCostSig) (pool : List Purse)
    (answers : List Val) :
    (hostedChoices budgets need pool (fun _ => answers)).length =
      (offers pool need).length * answers.length := by
  unfold hostedChoices alternatives
  rw [resumed, List.length_flatMap]
  have hconst :
      ((offers pool need).map fun r =>
        (answers.zipIdx.map fun x => (⟨r, x.2, x.1⟩ : FundedChoice Val)).length) =
      List.replicate (offers pool need).length answers.length := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp
  rw [hconst, List.sum_replicate, smul_eq_mul]

/-- Empty host answer list emits zero alternatives even on a funded pool. -/
theorem empty_answers_hostedChoices (budgets : List ℕ) (need : RawCostSig) (pool : List Purse) :
    hostedChoices budgets need pool (fun _ => ([] : List Val)) = [] := by
  simp [hostedChoices, alternatives]

/-- Tier 1 observer: erase host-answer index and value, retaining the physical receipt. -/
def obsSpend (x : FundedChoice Val) : Finset ℕ :=
  x.1

/-- Tier 2 observer: erase physical occurrence IDs and answer index, retaining
the residual located-purse multiset (with tails) and delivered host value. -/
def obsSucc (pool : List Purse) (x : FundedChoice Val) : Multiset RawCostTerm × Val :=
  (residualPurseBag pool x.1, x.2.2)

/-- Tier 3 observer: retain only the delivered host value. -/
def obsVal (x : FundedChoice Val) : Val :=
  x.2.2

theorem obsVal_eq_snd_obsSucc (pool : List Purse) :
    (obsVal : FundedChoice Val → Val) = Prod.snd ∘ obsSucc pool :=
  rfl

/-- Erasing the host-answer index and payload recovers the exact set of funded
receipts whenever every funded receipt receives at least one host answer. -/
theorem obsSpend_toFinset_eq (budgets : List ℕ) (need : RawCostSig) (pool : List Purse)
    (reply : Finset ℕ → List Val) (hne : ∀ r ∈ offers pool need, reply r ≠ []) :
    ((hostedChoices budgets need pool reply).map obsSpend).toFinset =
      (offers pool need).toFinset := by
  ext r
  simp only [List.mem_toFinset, List.mem_map, hostedChoices, resumed, List.mem_flatMap,
    obsSpend]
  constructor
  · rintro ⟨x, ⟨r0, hr0, hx⟩, rfl⟩
    rw [origin (A := fun _ => Val) reply hx]
    exact hr0
  · intro hr
    cases hrep : reply r with
    | nil => exact absurd hrep (hne r hr)
    | cons v vs =>
        refine ⟨⟨r, 0, v⟩, ⟨r, hr, ?_⟩, rfl⟩
        simp [alternatives, hrep]

/-- Tier 3 visible-value count never exceeds Tier 2 successor-bag count. -/
theorem card_obsVal_le_obsSucc [DecidableEq Val] (budgets : List ℕ) (need : RawCostSig)
    (pool : List Purse) (reply : Finset ℕ → List Val) :
    ((hostedChoices budgets need pool reply).map obsVal).toFinset.card ≤
      ((hostedChoices budgets need pool reply).map (obsSucc pool)).toFinset.card := by
  have hImg :
      ((hostedChoices budgets need pool reply).map obsVal).toFinset =
        ((hostedChoices budgets need pool reply).map (obsSucc pool)).toFinset.image
          Prod.snd := by
    ext v
    simp [obsVal, obsSucc]
  rw [hImg]
  exact Finset.card_image_le

end ObservationStratification

section ReflectiveSeparation

mutual
  private theorem rawCostName_lift_zero (cutoff : Nat) :
      ∀ n : RawCostName, n.lift 0 cutoff = n
    | .bvar index => by simp [RawCostName.lift]
    | .quote _ => rfl
    | .signature _ => rfl

  private theorem rawCostProc_lift_zero (cutoff : Nat) :
      ∀ p : RawCostProc, p.lift 0 cutoff = p
    | .nil => rfl
    | .par l r => by simp [RawCostProc.lift, rawCostProc_lift_zero cutoff l, rawCostProc_lift_zero cutoff r]
    | .send ch payload => by simp [RawCostProc.lift, rawCostName_lift_zero cutoff ch, rawCostTerm_lift_zero cutoff payload]
    | .recv ch body => by simp [RawCostProc.lift, rawCostName_lift_zero cutoff ch, rawCostTerm_lift_zero (cutoff + 1) body]

  private theorem rawCostTerm_lift_zero (cutoff : Nat) :
      ∀ t : RawCostTerm, t.lift 0 cutoff = t
    | .nil => rfl
    | .signed p _ => by simp [RawCostTerm.lift, rawCostProc_lift_zero cutoff p]
    | .par l r => by simp [RawCostTerm.lift, rawCostTerm_lift_zero cutoff l, rawCostTerm_lift_zero cutoff r]
    | .drop n => by simp [RawCostTerm.lift, rawCostName_lift_zero cutoff n]
    | .purse loc _ => by simp [RawCostTerm.lift, rawCostName_lift_zero cutoff loc]
end

/-- Law 1 — Name equivalence `@(*n) = n` normalizes a quote of a drop to the
normalized dropped name. -/
theorem quoteDrop_name_equiv (n : RawCostName) :
    (RawCostName.quote (.drop n)).normalize = n.normalize := by
  simp [RawCostName.normalize]

/-- Law 2 — For any non-drop process `P`, static `*(@P)` stays literally
`*(@P.normalize)` under structural normalization and unchanged under COMM
substitution, while a substituted drop `*x` alongside it eliminates to `q`
from the same single bound message `q` whose name projection is `@q`. -/
theorem single_message_reflective_separation
    (P q : RawCostTerm) (sig : RawCostSig)
    (hNotDrop : ∀ n, P.normalize ≠ .drop n) :
    (RawCostTerm.drop (.quote P)).normalize = .drop (.quote P.normalize) ∧
      (RawCostTerm.par
        (.par (.drop (.bvar 0)) (.signed (.send (.bvar 0) .nil) sig))
        (.drop (.quote P))).commSubst q =
      .par (.par q (.signed (.send (.quote q) .nil) sig)) (.drop (.quote P)) := by
  constructor
  · rw [RawCostTerm.normalize, RawCostName.normalize]
    cases h : P.normalize with
    | drop inner => exact absurd h (hNotDrop inner)
    | nil => rfl
    | signed _ _ => rfl
    | par _ _ => rfl
    | purse _ _ => rfl
  · simp [RawCostTerm.commSubst, RawCostTerm.substitute, RawCostProc.substitute,
      RawCostName.substitute, rawCostTerm_lift_zero]

/-- Unused binder, nested shadowing, and closed-quote scope sealing under
`RawCostTerm.commSubst` (matching `rhocalc_abt_substitution_correspondence_selftest`):
1. An unused binder drops `q` cleanly without altering the body.
2. An inner receive binder shadows `bvar 0` while exposing `bvar 1` to outer
   substitution (lifting `q` across the inner binder).
3. A literal quoted process seals scope so outer substitution does not enter it. -/
theorem reflective_scoping_controls (ch : RawCostName) (q : RawCostTerm) (sig : RawCostSig) :
    (RawCostTerm.nil).commSubst q = .nil ∧
      (RawCostTerm.signed (.recv ch (.par (.drop (.bvar 0)) (.drop (.bvar 1)))) sig).commSubst q =
        .signed (.recv (ch.substitute q 0) (.par (.drop (.bvar 0)) (q.lift 1 0))) sig ∧
      (RawCostTerm.signed (.send (.quote (.par (.drop (.bvar 0)) (.drop (.bvar 0)))) .nil) sig).commSubst q =
        .signed (.send (.quote (.par (.drop (.bvar 0)) (.drop (.bvar 0)))) .nil) sig := by
  refine ⟨rfl, ?_, rfl⟩
  simp [RawCostTerm.commSubst, RawCostTerm.substitute, RawCostProc.substitute]

/-- Capture-avoidance and shadowing under nested reflective receivers beside an
inert literal drop `*(@P)`:
1. Same-slot shadowing: inner `bvar 0` is untouched while outer `bvar 1` receives
   a message containing an outer free binder `bvar 0`, lifted to `bvar 1` so the
   inner receive does NOT capture it.
2. Static `*(@P)` beside both drops stays inert. -/
theorem reflective_capture_avoidance_control (ch : RawCostName) (P : RawCostTerm)
    (sig : RawCostSig) :
    let msg := RawCostTerm.signed (.send (.bvar 0) .nil) sig
    let body := RawCostTerm.signed
      (.recv ch (.par (.par (.drop (.bvar 0)) (.drop (.bvar 1))) (.drop (.quote P)))) sig
    body.commSubst msg =
      RawCostTerm.signed
        (.recv (ch.substitute msg 0)
          (.par (.par (.drop (.bvar 0))
            (.signed (.send (.bvar 1) .nil) sig))
          (.drop (.quote P)))) sig := by
  simp [RawCostTerm.commSubst, RawCostTerm.substitute, RawCostProc.substitute,
    RawCostTerm.lift, RawCostProc.lift, RawCostName.lift]

end ReflectiveSeparation

/-! ## Concrete separation controls built directly on `LocatedChoices.Controls` -/

namespace Controls

open Mettapedia.Languages.MeTTa.Relay.LocatedChoices.Controls

/-- Equal face signature `"credit"` with identical empty tails, distinct physical IDs `7` and `9`. -/
def bare (i : ℕ) : Purse :=
  ⟨i, .signature ["channel"], ["credit"], []⟩

def bareLeft : Purse := bare 7
def bareRight : Purse := bare 9

/-- Duplicate equal host answers `[7, 7]` at indices `0` and `1`
(aligned with the sibling-isolated `[7, 7]` payload contract). -/
def dupAnswers : List ℕ := [7, 7]

def dupReply : Finset ℕ → List ℕ := fun _ => dupAnswers

theorem distinctTails_pool_nodup :
    ([left, right].map RawIndexedPurse.index).Nodup := by decide

theorem distinctTails_pool_valid :
    ∀ p ∈ [left, right], p.head.valid = true := by decide

theorem identicalTails_pool_nodup :
    ([bareLeft, bareRight].map RawIndexedPurse.index).Nodup := by decide

theorem identicalTails_pool_valid :
    ∀ p ∈ [bareLeft, bareRight], p.head.valid = true := by decide

/-- Control 1 (distinct tails `left`, `right` + duplicate equal host answers `[7, 7]`):
- `4` pre-projection funded triples `⟨r, i, 7⟩` (invariant under reordering `[right, left]`);
- Committing `{9}` spends `1` head (`4 -> 3`), drops stored inventory by `{"credit"}`, leaves
  purse `7` untouched, and exposes `{7}` as the sole remaining `"credit"` offer;
- `2` distinct spends after erasing host answer index (`{7}` vs `{9}`);
- `2` distinct successor bags (tails `"left"` vs `"right"` distinguish `{7}` from `{9}`);
- `1` visible host value (`7`);
- Unsound-quotient proofs: neither Tier 2 (`obsSucc`) nor Tier 1 (`obsSpend`) factors
  through Tier 3 (`obsVal`). -/
theorem distinctTails_stratification_4_2_2_1 (bs : List ℕ) :
    let pool := [left, right]
    let alts := hostedChoices bs ["credit"] pool dupReply
    alts.length = 4 ∧
      (alts.map obsSpend).toFinset.card = 2 ∧
      (alts.map (obsSucc pool)).toFinset.card = 2 ∧
      (alts.map obsVal).toFinset.card = 1 ∧
      poolDepth pool = 4 ∧
      poolDepth (spendActive pool {9}) = 3 ∧
      offers (spendActive pool {9}) ["credit"] = [{7}] ∧
      left ∈ spendActive pool {9} ∧
      (¬ ∃ f : ℕ → Multiset RawCostTerm × ℕ,
          ∀ x ∈ alts, obsSucc pool x = f (obsVal x)) ∧
      (¬ ∃ g : ℕ → Finset ℕ,
          ∀ x ∈ alts, obsSpend x = g (obsVal x)) := by
  dsimp only
  have hAltsEq :
      hostedChoices bs ["credit"] [left, right] dupReply =
        [⟨{7}, 0, 7⟩, ⟨{7}, 1, 7⟩, ⟨{9}, 0, 7⟩, ⟨{9}, 1, 7⟩] := by
    unfold hostedChoices
    rw [resumed]
    decide
  have hLen4 : (hostedChoices bs ["credit"] [left, right] dupReply).length = 4 := by
    rw [hAltsEq]; rfl
  have hSpend2 :
      ((hostedChoices bs ["credit"] [left, right] dupReply).map obsSpend).toFinset.card = 2 := by
    rw [hAltsEq]; decide
  have hSucc2 :
      ((hostedChoices bs ["credit"] [left, right] dupReply).map
        (obsSucc [left, right])).toFinset.card = 2 := by
    rw [hAltsEq]; decide
  have hVal1 :
      ((hostedChoices bs ["credit"] [left, right] dupReply).map
        obsVal).toFinset.card = 1 := by
    rw [hAltsEq]; decide
  have hNoSuccFromVal :
      ¬ ∃ f : ℕ → Multiset RawCostTerm × ℕ,
          ∀ x ∈ hostedChoices bs ["credit"] [left, right] dupReply,
            obsSucc [left, right] x = f (obsVal x) := by
    rintro ⟨f, hf⟩
    rw [hAltsEq] at hf
    have h7 := hf ⟨{7}, 0, 7⟩ (by simp)
    have h9 := hf ⟨{9}, 0, 7⟩ (by simp)
    have hEqVal : obsVal (⟨{7}, 0, 7⟩ : FundedChoice ℕ) = obsVal (⟨{9}, 0, 7⟩ : FundedChoice ℕ) := rfl
    have hEqSucc :
        obsSucc [left, right] (⟨{7}, 0, 7⟩ : FundedChoice ℕ) =
          obsSucc [left, right] (⟨{9}, 0, 7⟩ : FundedChoice ℕ) := by
      rw [h7, h9, hEqVal]
    exact (by decide :
      obsSucc [left, right] (⟨{7}, 0, 7⟩ : FundedChoice ℕ) ≠
        obsSucc [left, right] (⟨{9}, 0, 7⟩ : FundedChoice ℕ)) hEqSucc
  have hNoSpendFromVal :
      ¬ ∃ g : ℕ → Finset ℕ,
          ∀ x ∈ hostedChoices bs ["credit"] [left, right] dupReply,
            obsSpend x = g (obsVal x) := by
    rintro ⟨g, hg⟩
    rw [hAltsEq] at hg
    have h7 := hg ⟨{7}, 0, 7⟩ (by simp)
    have h9 := hg ⟨{9}, 0, 7⟩ (by simp)
    have hEqVal : obsVal (⟨{7}, 0, 7⟩ : FundedChoice ℕ) = obsVal (⟨{9}, 0, 7⟩ : FundedChoice ℕ) := rfl
    have hEqSpend : ({7} : Finset ℕ) = {9} := by
      change obsSpend (⟨{7}, 0, 7⟩ : FundedChoice ℕ) = obsSpend (⟨{9}, 0, 7⟩ : FundedChoice ℕ)
      rw [h7, h9, hEqVal]
    exact (by decide : ({7} : Finset ℕ) ≠ {9}) hEqSpend
  exact ⟨hLen4, hSpend2, hSucc2, hVal1, by decide, by decide, by decide, by decide,
    hNoSuccFromVal, hNoSpendFromVal⟩

/-- Control 2 (identical empty tails `bareLeft`, `bareRight` + duplicate equal host answers):
- `4` pre-projection funded triples;
- Committing `{7}` spends `1` head (`2 -> 1`) and strictly invalidates `{7}`;
- `2` distinct physical spends (`{7} ≠ {9}`);
- `1` successor bag (identical tails collapse `{7}` and `{9}`);
- `1` visible host value (`7`);
- Unsound-quotient proof: Tier 1 (`obsSpend`) does NOT factor through Tier 2 (`obsSucc`). -/
theorem identicalTails_stratification_4_2_1_1 (bs : List ℕ) :
    let pool := [bareLeft, bareRight]
    let alts := hostedChoices bs ["credit"] pool dupReply
    alts.length = 4 ∧
      (alts.map obsSpend).toFinset.card = 2 ∧
      (alts.map (obsSucc pool)).toFinset.card = 1 ∧
      (alts.map obsVal).toFinset.card = 1 ∧
      poolDepth pool = 2 ∧
      poolDepth (spendActive pool {7}) = 1 ∧
      ¬ Pays (spendActive pool {7}).toFinset {"credit"} {7} ∧
      (¬ ∃ h : Multiset RawCostTerm × ℕ → Finset ℕ,
          ∀ x ∈ alts, obsSpend x = h (obsSucc pool x)) := by
  dsimp only
  have hAltsEq :
      hostedChoices bs ["credit"] [bareLeft, bareRight] dupReply =
        [⟨{7}, 0, 7⟩, ⟨{7}, 1, 7⟩, ⟨{9}, 0, 7⟩, ⟨{9}, 1, 7⟩] := by
    unfold hostedChoices
    rw [resumed]
    decide
  have hLen4 : (hostedChoices bs ["credit"] [bareLeft, bareRight] dupReply).length = 4 := by
    rw [hAltsEq]; rfl
  have hSpend2 :
      ((hostedChoices bs ["credit"] [bareLeft, bareRight] dupReply).map obsSpend).toFinset.card = 2 := by
    rw [hAltsEq]; decide
  have hSameSucc :
      obsSucc [bareLeft, bareRight] (⟨{7}, 0, 7⟩ : FundedChoice ℕ) =
        obsSucc [bareLeft, bareRight] (⟨{9}, 0, 7⟩ : FundedChoice ℕ) := by
    decide
  have hSucc1 :
      ((hostedChoices bs ["credit"] [bareLeft, bareRight] dupReply).map
        (obsSucc [bareLeft, bareRight])).toFinset.card = 1 := by
    rw [hAltsEq]
    have hEqImg :
        (([⟨{7}, 0, 7⟩, ⟨{7}, 1, 7⟩, ⟨{9}, 0, 7⟩, ⟨{9}, 1, 7⟩] : List (FundedChoice ℕ)).map
          (obsSucc [bareLeft, bareRight])).toFinset =
        {obsSucc [bareLeft, bareRight] (⟨{7}, 0, 7⟩ : FundedChoice ℕ)} := by
      ext y
      simp only [List.mem_toFinset, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
        · rfl
        · rfl
        · exact hSameSucc.symm
        · exact hSameSucc.symm
      · rintro rfl
        exact ⟨⟨{7}, 0, 7⟩, Or.inl rfl, rfl⟩
    rw [hEqImg, Finset.card_singleton]
  have hVal1 :
      ((hostedChoices bs ["credit"] [bareLeft, bareRight] dupReply).map
        obsVal).toFinset.card = 1 := by
    rw [hAltsEq]; decide
  have hInval7 : ¬ Pays (spendActive [bareLeft, bareRight] {7}).toFinset {"credit"} {7} :=
    conflicting_exhausted_receipt_invalidated identicalTails_pool_nodup
      (p := bareLeft) (by simp) (by decide) (by decide) rfl {"credit"}
  have hNoReceiptFromSucc :
      ¬ ∃ h : Multiset RawCostTerm × ℕ → Finset ℕ,
          ∀ x ∈ hostedChoices bs ["credit"] [bareLeft, bareRight] dupReply,
            obsSpend x = h (obsSucc [bareLeft, bareRight] x) := by
    rintro ⟨h, hh⟩
    rw [hAltsEq] at hh
    have h7 := hh ⟨{7}, 0, 7⟩ (by simp)
    have h9 := hh ⟨{9}, 0, 7⟩ (by simp)
    have hEqSpend : ({7} : Finset ℕ) = {9} := by
      change obsSpend (⟨{7}, 0, 7⟩ : FundedChoice ℕ) = obsSpend (⟨{9}, 0, 7⟩ : FundedChoice ℕ)
      rw [h7, h9, hSameSucc]
    exact (by decide : ({7} : Finset ℕ) ≠ {9}) hEqSpend
  exact ⟨hLen4, hSpend2, hSucc1, hVal1, by decide, by decide, hInval7, hNoReceiptFromSucc⟩

/-- Control 3: Conflicting multi-purse covers `{0, 1}` and `{0, 2}` sharing
exhausted purse `0`. Committing `{0, 1}` leaves purse `2` untouched while
immediately invalidating `{0, 2}`. -/
def purseP : Purse := ⟨0, .signature ["channel"], ["a"], []⟩
def purseQ : Purse := ⟨1, .signature ["channel"], ["b"], []⟩
def purseR : Purse := ⟨2, .signature ["channel"], ["b"], []⟩

theorem sharedConflict_invalidation :
    let pool := [purseP, purseQ, purseR]
    offers pool ["a", "b"] = [{0, 1}, {0, 2}] ∧
      purseR ∈ spendActive pool {0, 1} ∧
      ¬ Pays (spendActive pool {0, 1}).toFinset {"a", "b"} {0, 2} ∧
      offers (spendActive pool {0, 1}) ["a", "b"] = [] := by
  dsimp only
  have hnd : ([purseP, purseQ, purseR].map RawIndexedPurse.index).Nodup := by decide
  exact ⟨by decide, by decide,
    conflicting_exhausted_receipt_invalidated hnd (p := purseP)
      (by simp) (by decide) (by decide) rfl {"a", "b"},
    by decide⟩

/-- Control 4: Empty host answer list emits zero alternatives even on a funded pool. -/
theorem empty_host_answers_blocks_commit (bs : List ℕ) :
    (offers [left, right] ["credit"]).length = 2 ∧
      hostedChoices bs ["credit"] [left, right] (fun _ => ([] : List ℕ)) = [] :=
  ⟨by decide, empty_answers_hostedChoices bs ["credit"] [left, right]⟩

/-- Control 5 (symmetric split-cover 2-vs-4 contrast over `LocatedChoices.Controls.two_spends`):
For demand `["credit", "credit"]` over `[left, right]` with duplicate host answers `[7, 7]`:
- Both role assignments `(7 -> s1, 9 -> s2)` and `(9 -> s1, 7 -> s2)` induce ONE
  unordered receipt `{7, 9}` (invariant under reordering `[right, left]`),
- Pairing with `[7, 7]` yields exactly `2` pre-projection funded triples (contrasting
  directly with `4` on single-credit demand `["credit"]`),
- Committing `{7, 9}` spends `2` heads (`4 -> 2`), exposes both tails `left` and
  `right`, and leaves no further `["credit", "credit"]` cover,
- Removing purse `9` (`[left]` alone) yields `0` offers and `0` alternatives (no
  double-spending purse `7`). -/
theorem symmetricSplit_two_vs_four (bs : List ℕ) :
    let pool := [left, right]
    offers pool ["credit", "credit"] = [{7, 9}] ∧
      offers [right, left] ["credit", "credit"] = [{7, 9}] ∧
      (hostedChoices bs ["credit", "credit"] pool dupReply).length = 2 ∧
      (hostedChoices bs ["credit"] pool dupReply).length = 4 ∧
      poolDepth pool = 4 ∧
      poolDepth (spendActive pool {7, 9}) = 2 ∧
      offers (spendActive pool {7, 9}) ["credit", "credit"] = [] ∧
      offers [left] ["credit", "credit"] = [] ∧
      hostedChoices bs ["credit", "credit"] [left] dupReply = [] := by
  dsimp only
  have hLen2 : (hostedChoices bs ["credit", "credit"] [left, right] dupReply).length = 2 := by
    unfold dupReply
    rw [hostedChoices_length_const]; decide
  have hLen4 : (hostedChoices bs ["credit"] [left, right] dupReply).length = 4 := by
    unfold dupReply
    rw [hostedChoices_length_const]; decide
  have hNone : hostedChoices bs ["credit", "credit"] [left] dupReply = [] := by
    unfold hostedChoices
    rw [resumed]
    decide
  exact ⟨two_spends.2.2.1, by decide, hLen2, hLen4, by decide, by decide, by decide,
    two_spends.2.2.2, hNone⟩

end Controls

#print axioms single_firing_inventory_balance
#print axioms single_firing_head_count
#print axioms conflicting_exhausted_receipt_invalidated
#print axioms hostedChoices_funded
#print axioms hostedChoices_perm_invariant
#print axioms hostedChoices_length_const
#print axioms obsSpend_toFinset_eq
#print axioms card_obsVal_le_obsSucc
#print axioms quoteDrop_name_equiv
#print axioms single_message_reflective_separation
#print axioms reflective_scoping_controls
#print axioms reflective_capture_avoidance_control
#print axioms Controls.distinctTails_stratification_4_2_2_1
#print axioms Controls.identicalTails_stratification_4_2_1_1
#print axioms Controls.sharedConflict_invalidation
#print axioms Controls.empty_host_answers_blocks_commit
#print axioms Controls.symmetricSplit_two_vs_four

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.HostedObservationStratification
