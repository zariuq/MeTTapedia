module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.Gate
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.NonGroundSaturation
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Tree automata as certificates of computable models

This module establishes the constructive contrast alongside the impossibility and
`Σ⁰₃`-completeness theorems:

1. **Input-only certifying recognizer (`PartitionWitness`, `certifyPartition`)**:
   A `PartitionWitness` is a finite bottom-up tree automaton together with an accepting bitmask
   `in0 : List Bool` on its states. Given only the finite input system `S` and a candidate
   witness `w`, `certifyPartition S w : Bool` verifies:
   * `w.wf = true` (well-formed finite state table),
   * `w.sepBool S.out0 = true` and `w.sepBool S.out1 = false`,
   * for every rule `(lhs, rhs) ∈ S.rules`, `w.in0` is invariant across every substitution into the
     automaton states (via a fast sound abstract reachable-state check falling back to exact
     enumeration over the variables occurring in the rule).
2. **Soundness returning explicit computable data (`certifyPartition_sound`, `certifiedModel`)**:
   Whenever `certifyPartition S w = true` and `S.Deterministic`, `w.sepBool` is invariant under
   every root rewrite step `S.Step x y` (under arbitrary root substitutions, including non-linear
   rules), separates `S.out0` from `S.out1`, and yields an **explicit** `Computable` Boolean
   separator and an **explicit** `ComputableModel` (`data S (fun x => w.sepBool x = true)`).
3. **Verified positive coverage**:
   * `parity` (4-state witness),
   * the shared example `exampleGated (bNum 1)` (blocked) and `exampleGated (bNum 3)` (cycling)
     via one exact-subtree witness, while rejecting the witness for the open instance at `bNum 2`
     (and certifying the open `exampleGated (bNum 2)` with its own 12-state witness, since `exampleWork`
     itself is finite),
   * an **infinite family with arbitrarily long runs** (`modFamily k`, for every `k : ℕ`, with runs
     of unbounded length `r + 1` on `askMod (bNum ((k + 2) * r))`, all certified uniformly by
     `modWitness k` with `k + 5` states).
4. **Completeness counterexample (`compare_no_partitionWitness`)**:
   `compare` admits a computable model (`compare_computable`), yet no `PartitionWitness` of any
   finite state count is accepted by `certifyPartition compare` (by pigeonhole on numerals).
5. **A pair of systems indistinguishable by syntactic statistics (`openGateMachine`, `blockedGateMachine`)**:
   Two single-reset-site gated systems (`gateComposite1 twoTreeGate machine openingTree 8 9` vs. `blockingTree`)
   with **identical** rule count, clause count, per-rule LHS/RHS leaf/pair/node/depth/variable
   profiles, final-clause literal/polarity/symbol profiles, LPO order, and non-ground selection —
   yet `openGateMachine` has no computable model while `blockedGateMachine` is explicitly certified by
   `certifyPartition`.
6. **Typed Relay-replayable wire format (`encodeWitness`, `decodeWitness`, `replayWitness`)**:
   A self-contained `List ℕ` serialization with proved round-trip and independent replay soundness,
   decoupled from any witness-discovery procedure.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses
open Relation

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

/-! ## Finite bottom-up tree-automaton partition witnesses -/

/-- A finite bottom-up tree automaton paired with an accepting bitmask `in0` on states. -/
structure PartitionWitness where
  states : ℕ
  leafState : ℕ
  pairTable : List ℕ
  in0 : List Bool
  deriving DecidableEq, Repr

/-- Well-formedness of a `PartitionWitness`. -/
def PartitionWitness.wf (w : PartitionWitness) : Bool :=
  decide (0 < w.states) &&
  decide (w.leafState < w.states) &&
  decide (w.pairTable.length = w.states * w.states) &&
  decide (w.in0.length = w.states) &&
  w.pairTable.all (fun s => decide (s < w.states))

/-- Automaton pair transition `(a, b) ↦ state`. -/
def PartitionWitness.step (w : PartitionWitness) (a b : ℕ) : ℕ :=
  w.pairTable.getD (a * w.states + b) 0

/-- Bottom-up state of a binary tree. -/
def PartitionWitness.evalTree (w : PartitionWitness) : BTree → ℕ
  | .leaf => w.leafState
  | .pair a b => w.step (w.evalTree a) (w.evalTree b)

/-- Explicit Boolean separator defined by `w`. -/
def PartitionWitness.sepBool (w : PartitionWitness) (t : BTree) : Bool :=
  w.in0.getD (w.evalTree t) false

/-- State of a pattern under a variable-to-state environment `ρ`. -/
def PartitionWitness.evalPat (w : PartitionWitness) (ρ : ℕ → ℕ) : BPat → ℕ
  | .var v => ρ v
  | .leaf => w.leafState
  | .pair a b => w.step (w.evalPat ρ a) (w.evalPat ρ b)

theorem PartitionWitness.step_lt (w : PartitionWitness) (hwf : w.wf = true)
    {a b : ℕ} (ha : a < w.states) (hb : b < w.states) : w.step a b < w.states := by
  simp only [PartitionWitness.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
  obtain ⟨⟨⟨⟨_, _⟩, hlen⟩, _⟩, hall⟩ := hwf
  have hidx : a * w.states + b < w.pairTable.length := by
    rw [hlen]
    have h1 : (a + 1) * w.states ≤ w.states * w.states := Nat.mul_le_mul_right w.states ha
    have h2 : a * w.states + w.states = (a + 1) * w.states := by rw [Nat.succ_mul]
    omega
  simp only [PartitionWitness.step, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
    Option.getD_some]
  exact hall _ (List.getElem_mem hidx)

theorem PartitionWitness.evalTree_lt (w : PartitionWitness) (hwf : w.wf = true) :
    ∀ t : BTree, w.evalTree t < w.states
  | .leaf => by
    simp only [PartitionWitness.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hwf.1.1.1.2
  | .pair a b => w.step_lt hwf (w.evalTree_lt hwf a) (w.evalTree_lt hwf b)

theorem PartitionWitness.evalPat_lt (w : PartitionWitness) (hwf : w.wf = true)
    {ρ : ℕ → ℕ} (hρ : ∀ v, ρ v < w.states) : ∀ p : BPat, w.evalPat ρ p < w.states
  | .var v => hρ v
  | .leaf => by
    simp only [PartitionWitness.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hwf.1.1.1.2
  | .pair a b => w.step_lt hwf (w.evalPat_lt hwf hρ a) (w.evalPat_lt hwf hρ b)

theorem PartitionWitness.evalPat_subst (w : PartitionWitness) (θ : ℕ → BTree) :
    ∀ p : BPat, w.evalTree (p.subst θ) = w.evalPat (fun v => w.evalTree (θ v)) p
  | .var _ => rfl
  | .leaf => rfl
  | .pair a b => by
    simp only [BPat.subst, PartitionWitness.evalTree, PartitionWitness.evalPat,
      w.evalPat_subst θ a, w.evalPat_subst θ b]

theorem PartitionWitness.evalPat_congr (w : PartitionWitness) {ρ₁ ρ₂ : ℕ → ℕ} :
    ∀ (p : BPat), (∀ v, p.occurs v = true → ρ₁ v = ρ₂ v) → w.evalPat ρ₁ p = w.evalPat ρ₂ p
  | .var v, h => h v (by simp [BPat.occurs])
  | .leaf, _ => rfl
  | .pair a b, h => by
    simp only [PartitionWitness.evalPat]
    rw [w.evalPat_congr a (fun v hv => h v (by simp [BPat.occurs, hv])),
        w.evalPat_congr b (fun v hv => h v (by simp [BPat.occurs, hv]))]

/-! ## Input-only decidable certification checker -/

/-- Insert a state index into a list without duplicates (single linear pass, kernel-fast). -/
def insertState (s : ℕ) : List ℕ → List ℕ
  | [] => [s]
  | x :: xs => if x == s then x :: xs else x :: insertState s xs

theorem mem_insertState_self (s : ℕ) : ∀ xs : List ℕ, s ∈ insertState s xs
  | [] => List.mem_cons_self
  | x :: xs => by
    unfold insertState
    split
    · next h => exact (beq_iff_eq.mp h) ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem x (mem_insertState_self s xs)

theorem mem_insertState_of_mem (s : ℕ) {y : ℕ} : ∀ {xs : List ℕ}, y ∈ xs → y ∈ insertState s xs
  | [], h => by cases h
  | x :: xs, h => by
    unfold insertState
    split
    · exact h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (mem_insertState_of_mem s h')

/-- Deduplicate a list of state indices in a single pass. -/
def dedupStates : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertState x (dedupStates xs)

theorem mem_dedupStates {s : ℕ} : ∀ {xs : List ℕ}, s ∈ xs → s ∈ dedupStates xs
  | [], h => by cases h
  | x :: xs, h => by
    unfold dedupStates
    rcases List.mem_cons.mp h with rfl | h'
    · exact mem_insertState_self s _
    · exact mem_insertState_of_mem x (mem_dedupStates h')

/-- Fast bottom-up over-approximation of automaton states reachable by pattern `p`, short-circuiting
when the left child forces a unique sink state for every possible right child. -/
def PartitionWitness.reachStates (w : PartitionWitness) : BPat → List ℕ
  | .var _ => List.range w.states
  | .leaf => [w.leafState]
  | .pair a b =>
    match w.reachStates a with
    | [x] =>
      let allRow := dedupStates ((List.range w.states).map fun y => w.step x y)
      if allRow.length == 1 then
        allRow
      else
        dedupStates ((w.reachStates b).map fun y => w.step x y)
    | sa =>
      let sb := w.reachStates b
      dedupStates (sa.flatMap fun x => sb.map fun y => w.step x y)

theorem PartitionWitness.evalPat_mem_reachStates (w : PartitionWitness) (hwf : w.wf = true)
    {ρ : ℕ → ℕ} (hρ : ∀ v, ρ v < w.states) : ∀ p : BPat, w.evalPat ρ p ∈ w.reachStates p
  | .var v => List.mem_range.mpr (hρ v)
  | .leaf => List.mem_cons_self
  | .pair a b => by
    unfold PartitionWitness.reachStates
    have ha := w.evalPat_mem_reachStates hwf hρ a
    have hb := w.evalPat_mem_reachStates hwf hρ b
    dsimp only
    split
    · next x hx =>
      rw [hx] at ha
      have hxa : w.evalPat ρ a = x := List.mem_singleton.mp ha
      split
      · exact mem_dedupStates (List.mem_map.mpr ⟨w.evalPat ρ b, List.mem_range.mpr (w.evalPat_lt hwf hρ b),
          by simp [PartitionWitness.evalPat, hxa]⟩)
      · exact mem_dedupStates (List.mem_map.mpr ⟨w.evalPat ρ b, hb, by simp [PartitionWitness.evalPat, hxa]⟩)
    · exact mem_dedupStates (List.mem_flatMap.mpr ⟨w.evalPat ρ a, ha, List.mem_map.mpr ⟨w.evalPat ρ b, hb, rfl⟩⟩)

/-- Top-level reachable-state helper: also short-circuits when a singleton left child already
forces a uniform `in0` polarity for every possible right child. -/
def PartitionWitness.reachTopStates (w : PartitionWitness) : BPat → List ℕ
  | .pair a b =>
    match w.reachStates a with
    | [x] =>
      let allRow := dedupStates ((List.range w.states).map fun y => w.step x y)
      if allRow.all (fun s => decide (w.in0.getD s false = false)) ||
         allRow.all (fun s => decide (w.in0.getD s false = true)) then
        allRow
      else
        dedupStates ((w.reachStates b).map fun y => w.step x y)
    | sa =>
      let sb := w.reachStates b
      dedupStates (sa.flatMap fun x => sb.map fun y => w.step x y)
  | p => w.reachStates p

theorem PartitionWitness.evalPat_mem_reachTopStates (w : PartitionWitness) (hwf : w.wf = true)
    {ρ : ℕ → ℕ} (hρ : ∀ v, ρ v < w.states) : ∀ p : BPat, w.evalPat ρ p ∈ w.reachTopStates p
  | .var v => w.evalPat_mem_reachStates hwf hρ (.var v)
  | .leaf => w.evalPat_mem_reachStates hwf hρ .leaf
  | .pair a b => by
    unfold PartitionWitness.reachTopStates
    have ha := w.evalPat_mem_reachStates hwf hρ a
    have hb := w.evalPat_mem_reachStates hwf hρ b
    dsimp only
    split
    · next x hx =>
      rw [hx] at ha
      have hxa : w.evalPat ρ a = x := List.mem_singleton.mp ha
      split
      · exact mem_dedupStates (List.mem_map.mpr ⟨w.evalPat ρ b, List.mem_range.mpr (w.evalPat_lt hwf hρ b),
          by simp [PartitionWitness.evalPat, hxa]⟩)
      · exact mem_dedupStates (List.mem_map.mpr ⟨w.evalPat ρ b, hb, by simp [PartitionWitness.evalPat, hxa]⟩)
    · exact mem_dedupStates (List.mem_flatMap.mpr ⟨w.evalPat ρ a, ha, List.mem_map.mpr ⟨w.evalPat ρ b, hb, rfl⟩⟩)

/-- Distinct variables occurring in a pattern. -/
def patVars : BPat → List ℕ
  | .var v => [v]
  | .leaf => []
  | .pair a b => patVars a ++ patVars b

theorem mem_patVars_iff (v : ℕ) : ∀ p : BPat, v ∈ patVars p ↔ p.occurs v = true
  | .var u => by
    simp only [patVars, BPat.occurs, List.mem_singleton, beq_iff_eq]
    exact eq_comm
  | .leaf => by simp [patVars, BPat.occurs]
  | .pair a b => by
    simp [patVars, BPat.occurs, mem_patVars_iff v a, mem_patVars_iff v b]

/-- Association-list lookup with default `0`. -/
def lookupState : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (v, s) :: rest, u => if u = v then s else lookupState rest u

/-- Exact enumeration of all state assignments to remaining variables `vs`. -/
def checkAllAssign (w : PartitionWitness) (lhs rhs : BPat) : List ℕ → List (ℕ × ℕ) → Bool
  | [], env =>
    let ρ := lookupState env
    decide (w.in0.getD (w.evalPat ρ lhs) false = w.in0.getD (w.evalPat ρ rhs) false)
  | v :: rest, env =>
    (List.range w.states).all fun s => checkAllAssign w lhs rhs rest ((v, s) :: env)

theorem checkAllAssign_sound (w : PartitionWitness) (lhs rhs : BPat)
    {ρ : ℕ → ℕ} (hρ : ∀ v, ρ v < w.states) :
    ∀ (vs : List ℕ) (env : List (ℕ × ℕ)),
      checkAllAssign w lhs rhs vs env = true →
      (∀ v, (lhs.occurs v = true ∨ rhs.occurs v = true) → v ∈ vs ∨ lookupState env v = ρ v) →
      w.in0.getD (w.evalPat ρ lhs) false = w.in0.getD (w.evalPat ρ rhs) false
  | [], env, hchk, hcov => by
    simp only [checkAllAssign, decide_eq_true_eq] at hchk
    have hl : w.evalPat (lookupState env) lhs = w.evalPat ρ lhs :=
      w.evalPat_congr lhs fun v hv => (hcov v (Or.inl hv)).resolve_left (by simp)
    have hr : w.evalPat (lookupState env) rhs = w.evalPat ρ rhs :=
      w.evalPat_congr rhs fun v hv => (hcov v (Or.inr hv)).resolve_left (by simp)
    rwa [hl, hr] at hchk
  | v :: rest, env, hchk, hcov => by
    simp only [checkAllAssign, List.all_eq_true, List.mem_range] at hchk
    refine checkAllAssign_sound w lhs rhs hρ rest ((v, ρ v) :: env) (hchk (ρ v) (hρ v)) fun u hu => ?_
    by_cases huv : u = v
    · right; simp [lookupState, huv]
    · rcases hcov u hu with hmem | heq
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact absurd rfl huv
        · exact Or.inl hrest
      · right; simp [lookupState, huv, heq]

/-- Certify a single rewrite rule `(lhs, rhs)`: first tries the `O(|pat| · m²)` fast abstract
state-set check, falling back to exact variable enumeration when both `in0 = true` and `in0 = false`
states are reachable. -/
def certifyRule (w : PartitionWitness) (r : BPat × BPat) : Bool :=
  let sl := w.reachTopStates r.1
  let sr := w.reachTopStates r.2
  let allFalse := (sl.all fun s => decide (w.in0.getD s false = false)) &&
                  (sr.all fun s => decide (w.in0.getD s false = false))
  let allTrue  := (sl.all fun s => decide (w.in0.getD s false = true)) &&
                  (sr.all fun s => decide (w.in0.getD s false = true))
  if allFalse || allTrue then true
  else checkAllAssign w r.1 r.2 (patVars r.1 ++ patVars r.2).eraseDups []

theorem certifyRule_sound (w : PartitionWitness) (hwf : w.wf = true) (r : BPat × BPat)
    (h : certifyRule w r = true) {ρ : ℕ → ℕ} (hρ : ∀ v, ρ v < w.states) :
    w.in0.getD (w.evalPat ρ r.1) false = w.in0.getD (w.evalPat ρ r.2) false := by
  unfold certifyRule at h
  dsimp only at h
  split at h
  · next hfast =>
    have hl := w.evalPat_mem_reachTopStates hwf hρ r.1
    have hr := w.evalPat_mem_reachTopStates hwf hρ r.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfast
    rcases hfast with ⟨hf1, hf2⟩ | ⟨ht1, ht2⟩
    · rw [hf1 _ hl, hf2 _ hr]
    · rw [ht1 _ hl, ht2 _ hr]
  · refine checkAllAssign_sound w r.1 r.2 hρ _ [] h fun v hv => Or.inl ?_
    rw [List.mem_eraseDups, List.mem_append, mem_patVars_iff, mem_patVars_iff]
    exact hv

/-- **Input-only positive witness checker**: takes only the finite input system `S` and a candidate
`PartitionWitness` `w`. -/
def certifyPartition (S : System) (w : PartitionWitness) : Bool :=
  w.wf &&
  w.sepBool S.out0 &&
  !w.sepBool S.out1 &&
  S.rules.all (certifyRule w)

/-! ## Soundness returning explicit computable separator and explicit `ComputableModel` -/

theorem PartitionWitness.computable_evalTree (w : PartitionWitness) : Computable w.evalTree := by
  have hstep : Computable₂ w.step :=
    ((Primrec.list_getD 0).comp (Primrec.const w.pairTable)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.const w.states))
        Primrec.snd)).to_comp.to₂
  exact computable_treeRec (f := w.evalTree) hstep rfl (fun _ _ => rfl)

theorem PartitionWitness.computable_sepBool (w : PartitionWitness) : Computable w.sepBool :=
  ((Primrec.list_getD false).comp (Primrec.const w.in0) Primrec.id).to_comp.comp w.computable_evalTree

theorem PartitionWitness.computablePred_sep (w : PartitionWitness) :
    ComputablePred fun x : BTree => w.sepBool x = true :=
  ComputablePred.computable_iff.mpr ⟨w.sepBool, w.computable_sepBool, rfl⟩

/-- **Step invariance under arbitrary root substitutions**: every `S.Step x y` preserves `w.sepBool`. -/
theorem certifyPartition_step_invariant {S : System} {w : PartitionWitness}
    (hcert : certifyPartition S w = true) {x y : BTree} (hstep : S.Step x y) :
    w.sepBool x = w.sepBool y := by
  simp only [certifyPartition, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hcert
  obtain ⟨⟨⟨hwf, _⟩, _⟩, hrules⟩ := hcert
  obtain ⟨r, hr, θ, rfl, rfl⟩ := hstep
  simp only [PartitionWitness.sepBool, w.evalPat_subst θ r.1, w.evalPat_subst θ r.2]
  exact certifyRule_sound w hwf r (hrules r hr) (fun v => w.evalTree_lt hwf (θ v))

theorem certifyPartition_reach_invariant {S : System} {w : PartitionWitness}
    (hcert : certifyPartition S w = true) {x y : BTree} (hr : ReflTransGen S.Step x y) :
    w.sepBool x = w.sepBool y := by
  induction hr using ReflTransGen.head_induction_on with
  | refl => rfl
  | head hxy _ ih => exact (certifyPartition_step_invariant hcert hxy).trans ih

/-- **Explicit certified model constructed directly from `(S, w)`** (no existential choice). -/
abbrev certifiedModel (S : System) (w : PartitionWitness) : Structure :=
  data S fun x => w.sepBool x = true

/-- **Soundness**: if `certifyPartition S w = true` on a deterministic system `S`, then:
1. `w.sepBool` is a computable Boolean separator of `S` (returning `true` on every tree reaching
   `S.out0` and `false` on every tree reaching `S.out1`);
2. `certifiedModel S w` is an **explicit** `ComputableModel` of the full clocked theory
   `Theory S ⟨true, true, true⟩` (hence also of `Clauses.final S`). -/
theorem certifyPartition_sound {S : System} {w : PartitionWitness}
    (hS : S.Deterministic) (hcert : certifyPartition S w = true) :
    (∀ x, S.Reach x S.out0 → w.sepBool x = true) ∧
    (∀ x, S.Reach x S.out1 → w.sepBool x = false) ∧
    Theory S ⟨true, true, true⟩ (certifiedModel S w) ∧
    ComputableModel (certifiedModel S w) := by
  have hcert' := hcert
  simp only [certifyPartition, Bool.and_eq_true, Bool.not_eq_true'] at hcert'
  obtain ⟨⟨⟨_, h0⟩, h1⟩, _⟩ := hcert'
  have hr0 : ∀ x, S.Reach x S.out0 → w.sepBool x = true := fun x hx =>
    (certifyPartition_reach_invariant hcert (hS.reach_iff.mp hx)).trans h0
  have hr1 : ∀ x, S.Reach x S.out1 → w.sepBool x = false := fun x hx =>
    (certifyPartition_reach_invariant hcert (hS.reach_iff.mp hx)).trans h1
  refine ⟨hr0, hr1, ?_, data_computable w.computablePred_sep⟩
  exact (data_theory_iff hS ⟨true, true, true⟩ _).mpr
    ⟨fun _ x hx => hr0 x hx, fun _ x hx htrue => by rw [hr1 x hx] at htrue; cases htrue⟩

/-- Corollary: certification implies `Separable S`. -/
theorem certifyPartition_separable {S : System} {w : PartitionWitness}
    (hS : S.Deterministic) (hcert : certifyPartition S w = true) : Separable S := by
  obtain ⟨hr0, hr1, _, _⟩ := certifyPartition_sound hS hcert
  exact ⟨fun x => w.sepBool x = true, w.computablePred_sep, hr0,
    fun x hx htrue => by dsimp only at htrue; rw [hr1 x hx] at htrue; cases htrue⟩

/-! ## Relay-replayable typed wire format -/

/-- Encode a `PartitionWitness` as a plain `List ℕ` for language-independent replay. -/
def encodeWitness (w : PartitionWitness) : List ℕ :=
  w.states :: w.leafState :: (w.pairTable ++ w.in0.map fun (b : Bool) => if b then 1 else 0)

/-- Decode a plain `List ℕ` into a well-formed `PartitionWitness`. -/
def decodeWitness : List ℕ → Option PartitionWitness
  | m :: leaf :: rest =>
    if rest.length = m * m + m then
      let pt := rest.take (m * m)
      let in0 := (rest.drop (m * m)).map fun n => decide (n ≠ 0)
      let w : PartitionWitness := { states := m, leafState := leaf, pairTable := pt, in0 := in0 }
      if w.wf then some w else none
    else none
  | _ => none

theorem decodeWitness_encodeWitness {w : PartitionWitness} (hwf : w.wf = true) :
    decodeWitness (encodeWitness w) = some w := by
  have hwf' := hwf
  simp only [PartitionWitness.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf'
  obtain ⟨⟨⟨⟨_, _⟩, hpt⟩, hin⟩, _⟩ := hwf'
  have hlen : (w.pairTable ++ w.in0.map fun (b : Bool) => if b then 1 else 0).length = w.states * w.states + w.states := by
    simp [hpt, hin]
  have htake : (w.pairTable ++ w.in0.map fun (b : Bool) => if b then 1 else 0).take (w.states * w.states) = w.pairTable := by
    rw [← hpt]; exact List.take_left
  have hdrop : ((w.pairTable ++ w.in0.map fun (b : Bool) => if b then 1 else 0).drop (w.states * w.states)).map
      (fun n => decide (n ≠ 0)) = w.in0 := by
    rw [← hpt, List.drop_left, List.map_map]
    refine (List.map_congr_left fun b _ => ?_).trans (List.map_id' w.in0)
    cases b <;> rfl
  simp only [encodeWitness, decodeWitness, hlen, ↓reduceIte, htake, hdrop, hwf]

/-- Independent replay entry point: decode wire bytes and verify against input system `S`. -/
def replayWitness (S : System) (wire : List ℕ) : Option PartitionWitness :=
  match decodeWitness wire with
  | some w => if certifyPartition S w then some w else none
  | none => none

theorem replayWitness_sound {S : System} {wire : List ℕ} {w : PartitionWitness}
    (hS : S.Deterministic) (h : replayWitness S wire = some w) :
    Theory S ⟨true, true, true⟩ (certifiedModel S w) ∧ ComputableModel (certifiedModel S w) := by
  unfold replayWitness at h
  cases hd : decodeWitness wire with
  | none => rw [hd] at h; cases h
  | some w' =>
    rw [hd] at h
    cases hc : certifyPartition S w' with
    | false => simp [hc] at h
    | true =>
      simp only [hc, ↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨_, _, hth, hcomp⟩ := certifyPartition_sound hS hc
      exact ⟨hth, hcomp⟩

/-! ## Generic exact-subtree automaton constructor -/

/-- All subtrees of a closed binary tree. -/
def subtreesOf : BTree → List BTree
  | .leaf => [.leaf]
  | .pair a b => subtreesOf a ++ subtreesOf b ++ [.pair a b]

/-- Build the exact bottom-up tree automaton recognizing the finite closed set `targets`
(one state per distinct subtree of `targets`, plus one sink state). -/
def exactTreeAutomaton (targets : List BTree) : PartitionWitness :=
  let nodes := (.leaf :: targets.flatMap subtreesOf).eraseDups
  let m := nodes.length + 1
  let idx (t : BTree) : ℕ := (nodes.idxOf? t).getD nodes.length
  let pairTable := (List.range m).flatMap fun i =>
    (List.range m).map fun j =>
      match nodes[i]?, nodes[j]? with
      | some a, some b => idx (.pair a b)
      | _, _ => nodes.length
  let in0 := (List.range m).map fun i =>
    match nodes[i]? with
    | some t => targets.contains t
    | none => false
  { states := m, leafState := idx .leaf, pairTable := pairTable, in0 := in0 }

/-! ## Verified positive instances: `parity` and the shared `clocked-gate-v1` fixture -/

/-- 4-state witness certifying `parity`. -/
def parityWitness : PartitionWitness where
  states := 4
  leafState := 0
  pairTable :=
    [1, 0, 1, 0,
     2, 3, 2, 3,
     2, 2, 2, 2,
     3, 3, 3, 3]
  in0 := [false, false, true, false]

theorem certify_parity : certifyPartition parity parityWitness = true := by decide

/-- Exact-subtree witness (12 states) for the blocked (`t = 1`) and cycling (`t = 3`)
`clocked-gate-v1` instances: recognizes `{bNum 8, box (bNum 0) (bNum 4), box (bNum 2) (bNum 4)}`. -/
def exampleBlockedWitness : PartitionWitness where
  states := 12
  leafState := 0
  pairTable :=
    [1, 2, 3, 4, 5, 6, 7, 8, 11, 11, 11, 11,
     11, 11, 11, 11, 9, 11, 11, 11, 11, 11, 11, 11,
     11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
     11, 11, 11, 11, 10, 11, 11, 11, 11, 11, 11, 11,
     11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
     11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
     11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
     11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
     11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
     11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
     11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
     11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11]
  in0 := [false, false, false, false, false, false, false, false, true, true, true, false]

/-- Exact-subtree witness (14 states) for the open (`t = 2`) `clocked-gate-v1` instance:
recognizes `{bNum 8, box 0 4, box 2 4, box 0 6, box 2 6}`. -/
def exampleOpenWitness : PartitionWitness where
  states := 14
  leafState := 0
  pairTable :=
    [1, 2, 3, 4, 5, 6, 7, 8, 13, 13, 13, 13, 13, 13,
     13, 13, 13, 13, 9, 13, 11, 13, 13, 13, 13, 13, 13, 13,
     13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
     13, 13, 13, 13, 10, 13, 12, 13, 13, 13, 13, 13, 13, 13,
     13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
     13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
     13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
     13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
     13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
     13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
     13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
     13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
     13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
     13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13]
  in0 := [false, false, false, false, false, false, false, false, true, true, true, true, true, false]

theorem certify_exampleGated_blocked :
    certifyPartition (exampleGated (bNum 1)) exampleBlockedWitness = true := by decide +kernel

theorem certify_exampleGated_cycling :
    certifyPartition (exampleGated (bNum 3)) exampleBlockedWitness = true := by decide +kernel

/-- Negative control: the blocked witness is rejected on the open instance `t = 2` (since
`B(0, 6) → B(2, 4)` crosses from `in0 = false` to `in0 = true`). -/
theorem reject_blockedWitness_on_open :
    certifyPartition (exampleGated (bNum 2)) exampleBlockedWitness = false := by decide +kernel

/-- Positive control: `exampleGated (bNum 2)` is certified by `exampleOpenWitness`. -/
theorem certify_exampleGated_open :
    certifyPartition (exampleGated (bNum 2)) exampleOpenWitness = true := by decide +kernel

/-! ## Infinite certified family with arbitrarily long runs (`modFamily k`) -/

/-- Query wrapper `pair(pair(leaf, leaf), a)` ("is `a` divisible by `k + 2`?"). -/
def askMod (a : BTree) : BTree := .pair (.pair .leaf .leaf) a
def pAskMod (a : BPat) : BPat := .pair (.pair .leaf .leaf) a

/-- Add `m` successor layers around a pattern `p`. -/
def addSucPat : ℕ → BPat → BPat
  | 0, p => p
  | m + 1, p => .pair .leaf (addSucPat m p)

theorem addSucPat_subst (θ : ℕ → BTree) : ∀ (m : ℕ) (p : BPat),
    (addSucPat m p).subst θ = Nat.rec (p.subst θ) (fun _ acc => .pair .leaf acc) m
  | 0, _ => rfl
  | m + 1, p => by simp only [addSucPat, BPat.subst, addSucPat_subst θ m p]

theorem addSucPat_bNum (m n : ℕ) :
    (addSucPat m (.var 0)).subst (fun _ => bNum n) = bNum (m + n) := by
  induction m with
  | zero => simp [addSucPat, BPat.subst]
  | succ m ih =>
    simp only [addSucPat, BPat.subst, ih]
    have : m + 1 + n = (m + n) + 1 := by omega
    rw [this]; rfl

theorem addSucPat_varsLt (m : ℕ) : (addSucPat m (.var 0)).varsLt 1 = true := by
  induction m with
  | zero => rfl
  | succ m ih => simp [addSucPat, BPat.varsLt, ih]

theorem addSucPat_occurs0 (m : ℕ) : (addSucPat m (.var 0)).occurs 0 = true := by
  induction m with
  | zero => rfl
  | succ m ih => simp [addSucPat, BPat.occurs, ih]

theorem addSucPat_clash_bNum : ∀ {i m : ℕ}, i < m →
    (addSucPat m (.var 0)).clash (.ofTree (bNum i)) = true
  | 0, m + 1, _ => rfl
  | i + 1, m + 1, h => by
    simp only [addSucPat, bNum, BPat.ofTree, BPat.clash, Bool.false_or]
    exact addSucPat_clash_bNum (by omega)

theorem bNum_clash_ne : ∀ {i j : ℕ}, i ≠ j →
    (BPat.ofTree (bNum i)).clash (.ofTree (bNum j)) = true
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | i + 1, j + 1, h => by
    simp only [bNum, BPat.ofTree, BPat.clash, Bool.false_or]
    exact bNum_clash_ne (by omega)

/-- **Infinite certified family `modFamily k`**: tests divisibility of a numeral by `k + 2`
(`k + 3` rules; `k = 0` is `parity`). Every member has arbitrarily long accepting runs. -/
def modFamily (k : ℕ) : System where
  rules :=
    (pAskMod (.ofTree (bNum 0)), .ofTree (.pair (askMod .leaf) .leaf)) ::
    ((List.range (k + 1)).map fun j =>
      (pAskMod (.ofTree (bNum (j + 1))), .ofTree (.pair (askMod (.pair .leaf .leaf)) .leaf))) ++
    [(pAskMod (addSucPat (k + 2) (.var 0)), pAskMod (.var 0))]
  out0 := .pair (askMod .leaf) .leaf
  out1 := .pair (askMod (.pair .leaf .leaf)) .leaf

theorem modFamily_check (k : ℕ) : (modFamily k).check 1 = true := by
  have hmem : ∀ r ∈ (modFamily k).rules,
      r = (pAskMod (.ofTree (bNum 0)), .ofTree (modFamily k).out0) ∨
      (∃ j < k + 1, r = (pAskMod (.ofTree (bNum (j + 1))), .ofTree (modFamily k).out1)) ∨
      r = (pAskMod (addSucPat (k + 2) (.var 0)), pAskMod (.var 0)) := by
    intro r hr
    simp only [modFamily, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | ⟨j, hj, rfl⟩) | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  have hofTree_vars : ∀ t : BTree, (BPat.ofTree t).varsLt 1 = true ∧ (BPat.ofTree t).occurs 0 = false := by
    intro t; induction t with
    | leaf => exact ⟨rfl, rfl⟩
    | pair a b iha ihb => simp [BPat.ofTree, BPat.varsLt, BPat.occurs, iha.1, ihb.1, iha.2, ihb.2]
  have hclash_symm : ∀ p q : BPat, p.clash q = q.clash p := by
    intro p; induction p with
    | var _ => intro q; cases q <;> rfl
    | leaf => intro q; cases q <;> rfl
    | pair a b iha ihb =>
      intro q; cases q with
      | var _ | leaf => rfl
      | pair c d => simp only [BPat.clash, iha c, ihb d]
  have hclash_out : ∀ a : BPat,
      (pAskMod a).clash (.ofTree (modFamily k).out0) = true ∧
      (pAskMod a).clash (.ofTree (modFamily k).out1) = true := fun _ => ⟨rfl, rfl⟩
  simp only [System.check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨⟨fun r hr => ?_, fun r hr r' hr' => ?_⟩, fun r hr => ?_⟩, fun h => by cases h⟩
  · rcases hmem r hr with rfl | ⟨j, _, rfl⟩ | rfl
    · exact ⟨(hofTree_vars _).1, fun x hx => by
        have hx0 : x = 0 := by omega
        subst hx0; simp [(hofTree_vars _).2]⟩
    · exact ⟨(hofTree_vars _).1, fun x hx => by
        have hx0 : x = 0 := by omega
        subst hx0; simp [(hofTree_vars _).2]⟩
    · exact ⟨by simp [pAskMod, BPat.varsLt], fun x hx => by
        have hx0 : x = 0 := by omega
        subst hx0; right; simp [pAskMod, BPat.occurs, addSucPat_occurs0]⟩
  · rcases hmem r hr with rfl | ⟨j, hj, rfl⟩ | rfl <;>
    rcases hmem r' hr' with rfl | ⟨j', hj', rfl⟩ | rfl
    · exact Or.inl rfl
    · right; simp only [pAskMod, BPat.clash, Bool.false_or]; exact bNum_clash_ne (by omega)
    · right; simp only [pAskMod, BPat.clash, Bool.false_or]
      rw [hclash_symm]; exact addSucPat_clash_bNum (by omega)
    · right; simp only [pAskMod, BPat.clash, Bool.false_or]; exact bNum_clash_ne (by omega)
    · by_cases heq : j = j'
      · subst heq; exact Or.inl rfl
      · right; simp only [pAskMod, BPat.clash, Bool.false_or]; exact bNum_clash_ne (by omega)
    · right; simp only [pAskMod, BPat.clash, Bool.false_or]
      rw [hclash_symm]; exact addSucPat_clash_bNum (by omega)
    · right; simp only [pAskMod, BPat.clash, Bool.false_or]; exact addSucPat_clash_bNum (by omega)
    · right; simp only [pAskMod, BPat.clash, Bool.false_or]; exact addSucPat_clash_bNum (by omega)
    · exact Or.inl rfl
  · rcases hmem r hr with rfl | ⟨_, _, rfl⟩ | rfl <;> exact hclash_out _

/-- **Arbitrarily long runs in `modFamily k`**: `askMod (bNum ((k + 2) * r))` takes `r` reduction
steps to `askMod (bNum 0)` (and `r + 1` steps to `out0`), without reaching `out0` or `out1` earlier. -/
theorem modFamily_long_run (k r : ℕ) :
    (modFamily k).next^[r] (askMod (bNum ((k + 2) * r))) = askMod (bNum 0) ∧
    (modFamily k).next^[r + 1] (askMod (bNum ((k + 2) * r))) = (modFamily k).out0 ∧
    (∀ t ≤ r, (modFamily k).next^[t] (askMod (bNum ((k + 2) * r))) ≠ (modFamily k).out0) := by
  have hdet := System.deterministic_of_check (modFamily_check k)
  have hstep_dec : ∀ m : ℕ, (modFamily k).next (askMod (bNum (k + 2 + m))) = askMod (bNum m) := fun m => by
    apply hdet.next_of_step
    refine ⟨(pAskMod (addSucPat (k + 2) (.var 0)), pAskMod (.var 0)),
      by simp [modFamily], fun _ => bNum m, ?_, rfl⟩
    simp only [pAskMod, BPat.subst, addSucPat_bNum]; rfl
  have hstep_end : (modFamily k).next (askMod (bNum 0)) = (modFamily k).out0 := by
    apply hdet.next_of_step
    exact ⟨(pAskMod (.ofTree (bNum 0)), .ofTree (modFamily k).out0),
      by simp [modFamily], fun _ => .leaf, rfl, by simp [BPat.ofTree_subst]⟩
  have hiter : ∀ m : ℕ, (modFamily k).next^[m] (askMod (bNum ((k + 2) * m))) = askMod (bNum 0) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      have hmul : (k + 2) * (m + 1) = k + 2 + (k + 2) * m := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hmul, hstep_dec, ih]
  have hne_out0 : ∀ x : BTree, askMod x ≠ (modFamily k).out0 := fun x h => by
    cases h
  have hiter_sub : ∀ (m t : ℕ), t ≤ m →
      (modFamily k).next^[t] (askMod (bNum ((k + 2) * m))) = askMod (bNum ((k + 2) * (m - t))) := by
    intro m t; induction t generalizing m with
    | zero => intro _; simp
    | succ t ih =>
      intro htm
      have hm1 : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨m', rfl⟩ := hm1
      rw [Function.iterate_succ_apply]
      have hmul : (k + 2) * (m' + 1) = k + 2 + (k + 2) * m' := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hmul, hstep_dec, ih m' (by omega)]
      congr 3; omega
  refine ⟨hiter r, ?_, fun t ht => by rw [hiter_sub r t ht]; exact hne_out0 _⟩
  rw [Function.iterate_succ_apply', hiter r, hstep_end]

/-- Uniform `(k + 5)`-state witness certifying `modFamily k` for every `k : ℕ`. -/
def modWitness (k : ℕ) : PartitionWitness where
  states := k + 5
  leafState := 0
  pairTable := (List.range (k + 5)).flatMap fun a =>
    (List.range (k + 5)).map fun b =>
      if a = 0 ∧ b < k + 2 then (b + 1) % (k + 2)
      else if a = 1 ∧ b = 0 then k + 2
      else if a = 1 ∧ 0 < b ∧ b < k + 2 then k + 3
      else if a = k + 2 ∧ b = 0 then k + 2
      else if a = k + 3 ∧ b = 0 then k + 3
      else k + 4
  in0 := (List.range (k + 5)).map fun s => decide (s = k + 2)

private theorem flatMap_range_getElem {m : ℕ} (f : ℕ → ℕ → ℕ) {a b : ℕ} (ha : a < m) (hb : b < m) :
    ((List.range m).flatMap fun i => (List.range m).map fun j => f i j).getD (a * m + b) 0 = f a b := by
  have hlen : ∀ xs : List ℕ, (xs.flatMap fun i => (List.range m).map fun j => f i j).length = xs.length * m := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]
  have hget : ∀ (xs : List ℕ) (i : ℕ) (hi : i < xs.length),
      (xs.flatMap fun x => (List.range m).map fun j => f x j).getD (i * m + b) 0 = f (xs[i]'hi) b := by
    intro xs; induction xs with
    | nil => intro i hi; cases hi
    | cons x xs ih =>
      intro i hi
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp [hb]), List.getElem?_map, List.getElem?_range hb]
        rfl
      | succ i =>
        simp only [List.flatMap_cons, List.getD_eq_getElem?_getD]
        have hlen1 : ((List.range m).map fun j => f x j).length = m := by simp
        have hge : m ≤ (i + 1) * m + b := by rw [Nat.succ_mul]; omega
        rw [List.getElem?_append_right (by rw [hlen1]; exact hge), hlen1]
        have hsub : (i + 1) * m + b - m = i * m + b := by rw [Nat.succ_mul]; omega
        rw [hsub]
        exact ih i (by simp at hi; omega)
  have h := hget (List.range m) a (by simp [ha])
  simpa using h

/-- **Acceptance of the whole family**: `certifyPartition (modFamily k) (modWitness k) = true`
holds for all `k : ℕ`, certifying an infinite family with arbitrarily long runs. -/
theorem certify_modFamily (k : ℕ) : certifyPartition (modFamily k) (modWitness k) = true := by
  let w := modWitness k
  change certifyPartition (modFamily k) w = true
  have hstep : ∀ a b, a < k + 5 → b < k + 5 →
      w.step a b =
        if a = 0 ∧ b < k + 2 then (b + 1) % (k + 2)
        else if a = 1 ∧ b = 0 then k + 2
        else if a = 1 ∧ 0 < b ∧ b < k + 2 then k + 3
        else if a = k + 2 ∧ b = 0 then k + 2
        else if a = k + 3 ∧ b = 0 then k + 3
        else k + 4 := fun a b ha hb => flatMap_range_getElem _ ha hb
  have hin0 : ∀ s, s < k + 5 → w.in0.getD s false = decide (s = k + 2) := fun s hs => by
    simp [w, modWitness, List.getD_eq_getElem?_getD, hs]
  have hwf : w.wf = true := by
    have hpt_len : w.pairTable.length = (k + 5) * (k + 5) := by simp [w, modWitness]
    simp only [PartitionWitness.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨by simp [w, modWitness], by simp [w, modWitness]⟩, hpt_len⟩, by simp [w, modWitness]⟩, ?_⟩
    intro s hs
    simp only [w, modWitness, List.mem_flatMap, List.mem_map, List.mem_range] at hs ⊢
    obtain ⟨a, _, b, _, rfl⟩ := hs
    split_ifs
    · exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
    · omega
    · omega
    · omega
    · omega
    · omega
  have heval_bNum : ∀ n : ℕ, w.evalTree (bNum n) = n % (k + 2) := by
    intro n; induction n with
    | zero => simp [bNum, PartitionWitness.evalTree, w, modWitness]
    | succ n ih =>
      simp only [bNum, PartitionWitness.evalTree, ih]
      have hlt : n % (k + 2) < k + 2 := Nat.mod_lt n (by omega)
      have hl : w.leafState = 0 := rfl
      rw [hl, hstep 0 (n % (k + 2)) (by omega) (by omega)]
      simp only [true_and, hlt, ↓reduceIte]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have heval_askMod : ∀ n : ℕ, w.evalTree (askMod (bNum n)) = if n % (k + 2) = 0 then k + 2 else k + 3 := fun n => by
    have h1 : w.evalTree (.pair .leaf .leaf) = 1 := by
      have := heval_bNum 1
      simpa [bNum, Nat.mod_eq_of_lt (by omega : 1 < k + 2)] using this
    show w.step (w.evalTree (.pair .leaf .leaf)) (w.evalTree (bNum n)) = _
    rw [h1, heval_bNum]
    have hlt : n % (k + 2) < k + 2 := Nat.mod_lt n (by omega)
    rw [hstep 1 (n % (k + 2)) (by omega) (by omega)]
    by_cases hz : n % (k + 2) = 0
    · simp [hz]
    · have hpos : 0 < n % (k + 2) := Nat.pos_of_ne_zero hz
      simp [hz, hpos, hlt]
  have heval_out0 : w.evalTree (modFamily k).out0 = k + 2 := by
    simp only [modFamily, PartitionWitness.evalTree]
    have ha : w.evalTree (askMod .leaf) = k + 2 := by simpa [bNum] using heval_askMod 0
    rw [ha]
    have hl : w.leafState = 0 := rfl
    rw [hl, hstep (k + 2) 0 (by omega) (by omega)]
    simp
  have heval_out1 : w.evalTree (modFamily k).out1 = k + 3 := by
    simp only [modFamily, PartitionWitness.evalTree]
    have ha : w.evalTree (askMod (.pair .leaf .leaf)) = k + 3 := by
      have := heval_askMod 1
      have h1 : 1 % (k + 2) ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      simpa [bNum, h1] using this
    rw [ha]
    have hl : w.leafState = 0 := rfl
    rw [hl, hstep (k + 3) 0 (by omega) (by omega)]
    simp
  have hofTree_eval : ∀ (ρ : ℕ → ℕ) (t : BTree), w.evalPat ρ (.ofTree t) = w.evalTree t := by
    intro ρ t; induction t with
    | leaf => rfl
    | pair a b iha ihb => simp [BPat.ofTree, PartitionWitness.evalPat, PartitionWitness.evalTree, iha, ihb]
  have hofTree_varsList : ∀ t : BTree, patVars (BPat.ofTree t) = [] := by
    intro t; induction t with
    | leaf => rfl
    | pair a b iha ihb => simp [BPat.ofTree, patVars, iha, ihb]
  have haddSuc_varsList : ∀ m : ℕ, patVars (addSucPat m (.var 0)) = [0] := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [addSucPat, patVars, ih]
  have haddSuc_eval : ∀ (ρ : ℕ → ℕ) (m : ℕ), ρ 0 < k + 5 →
      w.evalPat ρ (addSucPat m (.var 0)) =
        if m = 0 then ρ 0
        else if ρ 0 < k + 2 then (ρ 0 + m) % (k + 2)
        else k + 4 := by
    intro ρ m hρ
    induction m with
    | zero => simp [addSucPat, PartitionWitness.evalPat]
    | succ m ih =>
      simp only [addSucPat, PartitionWitness.evalPat, ih, Nat.succ_ne_zero, ↓reduceIte]
      have hl : w.leafState = 0 := rfl
      rw [hl]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte]
        rw [hstep 0 (ρ 0) (by omega) hρ]
        by_cases hlt : ρ 0 < k + 2
        · simp [hlt]
        · simp [hlt]
      · simp only [hm0, ↓reduceIte]
        by_cases hlt : ρ 0 < k + 2
        · simp only [hlt, ↓reduceIte]
          have hmod : (ρ 0 + m) % (k + 2) < k + 2 := Nat.mod_lt _ (by omega)
          rw [hstep 0 ((ρ 0 + m) % (k + 2)) (by omega) (by omega)]
          simp only [true_and, hmod, ↓reduceIte]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        · simp only [hlt, ↓reduceIte]
          rw [hstep 0 (k + 4) (by omega) (by omega)]
          simp
  simp only [certifyPartition, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  refine ⟨⟨⟨hwf, by rw [PartitionWitness.sepBool, heval_out0, hin0 (k + 2) (by omega)]; simp⟩,
    by rw [PartitionWitness.sepBool, heval_out1, hin0 (k + 3) (by omega)]; simp⟩, ?_⟩
  intro r hr
  simp only [modFamily, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | ⟨j, hj, rfl⟩) | rfl
  · -- Rule `askMod 0 → out0` (0 vars)
    unfold certifyRule; dsimp only
    split
    · rfl
    · have hv : (patVars (pAskMod (.ofTree (bNum 0))) ++ patVars (BPat.ofTree (.pair (askMod .leaf) .leaf))).eraseDups = [] := by
        simp [pAskMod, patVars, hofTree_varsList]
      rw [hv]
      simp only [checkAllAssign, decide_eq_true_eq]
      have hL : w.evalPat (lookupState []) (pAskMod (.ofTree (bNum 0))) = k + 2 := by
        have := heval_askMod 0
        simpa [pAskMod, askMod, PartitionWitness.evalPat, PartitionWitness.evalTree, hofTree_eval] using this
      have hR : w.evalPat (lookupState []) (.ofTree (.pair (askMod .leaf) .leaf)) = k + 2 := by
        rw [hofTree_eval]; exact heval_out0
      rw [hL, hR]
  · -- Rule `askMod (j + 1) → out1` (0 vars, `j < k + 1`)
    unfold certifyRule; dsimp only
    split
    · rfl
    · have hv : (patVars (pAskMod (.ofTree (bNum (j + 1)))) ++ patVars (BPat.ofTree (.pair (askMod (.pair .leaf .leaf)) .leaf))).eraseDups = [] := by
        simp [pAskMod, patVars, hofTree_varsList]
      rw [hv]
      simp only [checkAllAssign, decide_eq_true_eq]
      have hjne : (j + 1) % (k + 2) ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hL : w.evalPat (lookupState []) (pAskMod (.ofTree (bNum (j + 1)))) = k + 3 := by
        have := heval_askMod (j + 1)
        simpa [pAskMod, askMod, PartitionWitness.evalPat, PartitionWitness.evalTree, hofTree_eval, hjne] using this
      have hR : w.evalPat (lookupState []) (.ofTree (.pair (askMod (.pair .leaf .leaf)) .leaf)) = k + 3 := by
        rw [hofTree_eval]; exact heval_out1
      rw [hL, hR]
  · -- Rule `askMod (addSucPat (k + 2) (var 0)) → askMod (var 0)` (1 var `0`)
    unfold certifyRule; dsimp only
    split
    · rfl
    · have hv : (patVars (pAskMod (addSucPat (k + 2) (.var 0))) ++ patVars (pAskMod (.var 0))).eraseDups = [0] := by
        simp [pAskMod, patVars, haddSuc_varsList]; decide
      rw [hv]
      simp only [checkAllAssign, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro s hs
      have hs5 : s < k + 5 := hs
      have h1 : w.step w.leafState w.leafState = 1 := by
        have hl : w.leafState = 0 := rfl
        rw [hl, hstep 0 0 (by omega) (by omega)]
        simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
      have hρ0 : lookupState [(0, s)] 0 = s := rfl
      have hL0 : w.evalPat (lookupState [(0, s)]) (addSucPat (k + 2) (.var 0)) =
          if s < k + 2 then s else k + 4 := by
        rw [haddSuc_eval (lookupState [(0, s)]) (k + 2) (by rw [hρ0]; exact hs5), hρ0]
        simp only [show k + 2 ≠ 0 by omega, ↓reduceIte]
        by_cases hlt : s < k + 2
        · simp [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        · simp [hlt]
      simp only [pAskMod, PartitionWitness.evalPat, h1, hL0, hρ0]
      by_cases hlt : s < k + 2
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        rw [hstep 1 (k + 4) (by omega) (by omega), hstep 1 s (by omega) hs5]
        have hs0 : s ≠ 0 := by omega
        simp [hlt, hs0]

/-! ## Completeness counterexample: `compare` admits a computable model but no `PartitionWitness` -/

/-- **Completeness counterexample**: `compare` has a computable model (`compare_computable`),
yet no finite `PartitionWitness` is accepted by `certifyPartition compare`. -/
theorem compare_no_partitionWitness (w : PartitionWitness) :
    certifyPartition compare w = false := by
  cases hcert : certifyPartition compare w with
  | false => rfl
  | true =>
    exfalso
    have hwf : w.wf = true := by
      simp only [certifyPartition, Bool.and_eq_true] at hcert; exact hcert.1.1.1
    obtain ⟨hr0, hr1, _, _⟩ := certifyPartition_sound compare_deterministic hcert
    let f : ℕ → Fin w.states := fun n => ⟨w.evalTree (bNum n), w.evalTree_lt hwf (bNum n)⟩
    obtain ⟨n, m, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hval : w.evalTree (bNum n) = w.evalTree (bNum m) := congrArg Fin.val heq
    have hlt : ∀ a b : ℕ, a < b → w.evalTree (bNum a) = w.evalTree (bNum b) → False := by
      intro a b hab he
      obtain ⟨k, rfl⟩ : ∃ k, b = a + k + 1 := ⟨b - a - 1, by omega⟩
      have h0 := hr0 (ask (bNum a) (bNum a)) (compare_deterministic.reach_iff.mpr (compare_equal a))
      have h1 := hr1 (ask (bNum a) (bNum (a + k + 1))) (compare_deterministic.reach_iff.mpr (compare_less a k))
      have hsame : w.sepBool (ask (bNum a) (bNum a)) = w.sepBool (ask (bNum a) (bNum (a + k + 1))) := by
        simp only [PartitionWitness.sepBool, ask, PartitionWitness.evalTree, he]
      rw [h0, h1] at hsame
      cases hsame
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hlt n m h hval
    · exact hlt m n h hval.symm

/-! ## Syntactically indistinguishable hard vs. easy pair (`openGateMachine`, `blockedGateMachine`) -/

/-- Two distinct closed trees with identical leaf count (`5`), pair count (`4`), node count (`9`),
and depth (`3`). -/
def openingTree : BTree := .pair (.pair .leaf .leaf) (.pair .leaf (.pair .leaf .leaf))
def blockingTree : BTree := .pair (.pair .leaf .leaf) (.pair (.pair .leaf .leaf) .leaf)

/-- Minimal 2-rule symmetric flip gate: `openingTree → 1` (`out0`), `blockingTree → 2` (`out1`). -/
def twoTreeGate : System where
  rules := [(.ofTree openingTree, .ofTree (bNum 1)), (.ofTree blockingTree, .ofTree (bNum 2))]
  out0 := bNum 1
  out1 := bNum 2

theorem twoTreeGate_check : twoTreeGate.check 0 = true := by decide

/-- The gate opens on `openingTree`, unlocking `machine` (no computable model). -/
def openGateMachine : System := gateComposite1 twoTreeGate machine openingTree 8 9

/-- The gate sends `blockingTree` to `out1` (blocked), certified by `PartitionWitness`. -/
def blockedGateMachine : System := gateComposite1 twoTreeGate machine blockingTree 8 9

private theorem machine_check7 : machine.check 7 = true := by decide

theorem openGateMachine_check : openGateMachine.check 7 = true :=
  gateComposite1_check twoTreeGate_check machine_check7 (by decide) openingTree

theorem blockedGateMachine_check : blockedGateMachine.check 7 = true :=
  gateComposite1_check twoTreeGate_check machine_check7 (by decide) blockingTree

/-- Both `openGateMachine` and `blockedGateMachine` satisfy the full saturation promise (`DataNSelSaturated` and
ground `SelSaturated` under `effectiveSel`). -/
theorem openAndBlocked_dataNSelSaturated (ord : StableOrder sig) :
    DataNSelSaturated ord clockedNSel (effectiveSel openGateMachine) {C | C ∈ outNClauses openGateMachine} ∧
    DataNSelSaturated ord clockedNSel (effectiveSel blockedGateMachine) {C | C ∈ outNClauses blockedGateMachine} :=
  ⟨outNClauses_dataNSelSaturated openGateMachine_check ord,
   outNClauses_dataNSelSaturated blockedGateMachine_check ord⟩

/-- `openGateMachine` has no computable model. -/
theorem openGateMachine_not_separable : ¬ Separable openGateMachine := by
  rw [openGateMachine, gateComposite1_separable_iff twoTreeGate_check machine_check7 (by decide)]
  rintro (hnot | hsep)
  · apply hnot
    have hd := System.deterministic_of_check twoTreeGate_check
    refine ⟨1, ?_⟩
    exact hd.next_of_step ⟨(.ofTree openingTree, .ofTree (bNum 1)), by simp [twoTreeGate], fun _ => .leaf,
      (BPat.ofTree_subst _ _).symm, (BPat.ofTree_subst _ _).symm⟩
  · exact machine_not_separable hsep

/-- Explicit finite witness (15 states) certifying `blockedGateMachine` (recognizes the 3 trees reaching
`bNum 8`: `bNum 8`, `box1 twoTreeGate.out0 machine.out0`, and `box1 openingTree machine.out0`). -/
def blockedGateWitness : PartitionWitness where
  states := 15
  leafState := 0
  pairTable :=
    [1, 2, 3, 4, 5, 6, 7, 8, 14, 11, 14, 12, 14, 14, 14,
     14, 14, 9, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
     14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
     14, 14, 14, 14, 14, 14, 14, 14, 14, 10, 14, 14, 14, 14, 14,
     14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
     14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
     14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
     14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
     14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
     14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
     14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
     14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
     14, 14, 14, 14, 14, 14, 14, 14, 14, 13, 14, 14, 14, 14, 14,
     14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
     14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14]
  in0 := [false, false, false, false, false, false, false, false, true, false, true, false, false, true, false]

/-- `blockedGateMachine` is accepted by `certifyPartition`, returning an explicit `ComputableModel`. -/
theorem blockedGateMachine_certified : certifyPartition blockedGateMachine blockedGateWitness = true := by decide +kernel

theorem blockedGateMachine_computable_model :
    Theory blockedGateMachine ⟨true, true, true⟩ (certifiedModel blockedGateMachine blockedGateWitness) ∧
    ComputableModel (certifiedModel blockedGateMachine blockedGateWitness) := by
  obtain ⟨_, _, hth, hcomp⟩ := certifyPartition_sound (System.deterministic_of_check blockedGateMachine_check) blockedGateMachine_certified
  exact ⟨hth, hcomp⟩

/-- Syntactic statistics on a pattern: `(leaves, pairs, vars, depth)`. -/
def patStats : BPat → ℕ × ℕ × ℕ × ℕ
  | .leaf => (1, 0, 0, 0)
  | .var _ => (0, 0, 1, 0)
  | .pair a b =>
    let (la, pa, va, da) := patStats a
    let (lb, pb, vb, db) := patStats b
    (la + lb, pa + pb + 1, va + vb, max da db + 1)

/-- Syntactic profile of an entire system: rule count, final clause count, per-rule
LHS/RHS leaf/pair/variable/depth statistics, output tree statistics, and clause-by-clause
non-ground selection mask. -/
structure SyntacticProfile where
  ruleCount : ℕ
  finalClauseCount : ℕ
  ruleStats : List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ))
  out0Stats : ℕ × ℕ × ℕ × ℕ
  out1Stats : ℕ × ℕ × ℕ × ℕ
  selectedMask : List Bool
  deriving DecidableEq, Repr

def syntacticProfile (S : System) : SyntacticProfile where
  ruleCount := S.rules.length
  finalClauseCount := (outNClauses S).length
  ruleStats := S.rules.map fun r => (patStats r.1, patStats r.2)
  out0Stats := patStats (.ofTree S.out0)
  out1Stats := patStats (.ofTree S.out1)
  selectedMask := (outNClauses S).map fun C => (clockedNSel.sel C).isSome

/-- **Indistinguishability**: `openGateMachine` and `blockedGateMachine` have the exact same syntactic
profile (rule count, final clause count, every single rule's LHS/RHS leaf/pair/var/depth stats,
output tree stats, and clause-by-clause selection mask), yet one has no computable model and the
other is explicitly certified. -/
theorem openAndBlocked_same_syntacticProfile :
    syntacticProfile openGateMachine = syntacticProfile blockedGateMachine := by
  have hlen : openGateMachine.rules.length = blockedGateMachine.rules.length := by
    simp [openGateMachine, blockedGateMachine, gateComposite1]
  have hrules :
      (openGateMachine.rules.map fun r => (patStats r.1, patStats r.2)) =
      (blockedGateMachine.rules.map fun r => (patStats r.1, patStats r.2)) := by
    simp only [openGateMachine, blockedGateMachine, gateComposite1, List.map_append, List.map_cons, List.map_nil]
    have hreset : patStats (pBox1 (.ofTree openingTree) (.var 0)) = patStats (pBox1 (.ofTree blockingTree) (.var 0)) := rfl
    rw [hreset]
  have hsel :
      ((outNClauses openGateMachine).map fun C => (clockedNSel.sel C).isSome) =
      ((outNClauses blockedGateMachine).map fun C => (clockedNSel.sel C).isSome) := by
    have hmask : ∀ S : System,
        ((outNClauses S).map fun C => (clockedNSel.sel C).isSome) =
        [false, false, false, false, false, false, false, false, false,
         true, true, true, true, true, true, true, true, true, true, true] ++
        List.replicate S.rules.length false := fun S => by
      simp only [outNClauses, List.map_append, List.map_cons, List.map_nil, List.map_map,
        clockedNSel, nEq, nNe, Option.isSome, Function.comp_def]
      congr 1
      induction S.rules with
      | nil => rfl
      | cons _ tl _ => simp [List.replicate_succ]
    rw [hmask openGateMachine, hmask blockedGateMachine, hlen]
  have hclen : (outNClauses openGateMachine).length = (outNClauses blockedGateMachine).length := by
    simp [outNClauses, hlen]
  simp only [syntacticProfile, SyntacticProfile.mk.injEq]
  exact ⟨hlen, hclen, hrules, rfl, rfl, hsel⟩

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.certifyPartition_sound
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.replayWitness_sound
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.certify_parity
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.certify_exampleGated_blocked
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.certify_exampleGated_cycling
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.reject_blockedWitness_on_open
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.certify_exampleGated_open
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.modFamily_check
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.modFamily_long_run
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.certify_modFamily
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.compare_no_partitionWitness
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.openGateMachine_not_separable
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.blockedGateMachine_certified
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.blockedGateMachine_computable_model
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.openAndBlocked_same_syntacticProfile
