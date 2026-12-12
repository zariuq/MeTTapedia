module

public import Mettapedia.GSLT.Amplitude.DualRail
public import Mettapedia.GSLT.Amplitude.HaltTagging

@[expose] public section

/-!
# The quantum-safe fragment, as predicates on configurations

Meredith, *Finding Mind*, Definition 39.5 and Conjecture 39.2: "Halt tagged, staged, dual-rail
and token-conserving implies pairwise orthogonal columns." This module states each condition as a
predicate on configurations with their candidates (`Site` over the atoms of `DualRail`), checks
the two-stage circuit of `DualRail` against all of them, and proves both the failure of the
conjecture on that circuit and the corrected statement on the same circuit.

## The conditions

* **Staged** (`Staged`, Definition 39.5): candidates of different receipts emit onto disjoint
  wires (`EmitApart`), and no spectator of a step (an occurrence the step does not consume) rests
  on a wire the step emits onto. Across the layers of a run, `EmitApart` relates the receipts of
  different layers.
* **Dual-rail** (`DualRailOn qs`): the tokens of the configuration are exactly one dual-rail qubit
  on each pair of rails in `qs`: one rail carries `one` and the other `zero`.
* **Token-conserving** (`TokenConserving`): every candidate emits exactly the tokens it consumes.
* **Linear** (`Linear`, the source note's linear binding): every candidate also uses each name it
  consumes exactly once, as a wire it emits onto; nothing is discarded or copied.
* **Halt tagged**: the run's operator is the halt-tagged step of `HaltTagging` (`haltTagged`),
  whose normal forms are the configurations with no enabled component (`nf_iff_absorbing`).

Controls: a gadget with a spectator on its output wire is not staged (`spectator_not_staged`); two
`one` tokens are not dual-rail (`not_dualRail_two_ones`); a candidate that discards a token is
neither token-conserving nor linear (`discarding_not_tokenConserving`).

## The circuit

`layer0 ψ₁ x` is stage one at input `x`, with stage two's names and receipt as spectators;
`layer1 ψ₂ o` is stage two at input `o`; `finalSite o` is the output qubit, a normal form. The
run's configurations are `cfg c` for `c : Fin 3 × Bool` (`cfg_injective`), and the step is closed
on them (`circuit_closed`): `circuitStep ψ₁ ψ₂` is the one-step operator restricted to the
configurations of the run, with entries read off the columns of the configurations.

* **Every configuration of the run lies in the fragment, for all clauses**
  (`circuit_in_fragment`).
* **Conjecture 39.2 fails on the fragment** (`quantum_safe_fragment_counterexample`): with the
  rotation at stage one and the unit-column matrix `(1, 0), (3/5, 4/5)` at stage two, every running
  configuration satisfies the completion condition, and the halt-tagged step at step `1` has two
  running configurations whose columns overlap by `3/5`; it is not an isometry on its layer.
* **The corrected statement holds on the fragment** (`quantum_safe_fragment_isometry`): if both
  stages' clause matrices are contractions and every configuration satisfies the completion
  condition, the halt-tagged step is an isometry on every layer of the run. Exactly, the
  halt-tagged step is an isometry on a layer iff both stages' transfer matrices are isometries
  (`isometryOn_haltTagged_circuit_iff`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude.QuantumSafe

open Mettapedia.GSLT.Amplitude
open Mettapedia.GSLT.Amplitude.DualRail
open Matrix
open Mettapedia.GSLT.Weighting (sqNorm)
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Ans)
open Mettapedia.Algebra.RationalComplexAmplitude (Amplitude born intoComplex)

/-! ## The conditions -/

section Predicates

variable {W G : Type*} [DecidableEq W] [DecidableEq G]

/-- The wire a message rests on. -/
def wiresOf : Atom W G → Finset W
  | .msg w _ => {w}
  | .rcpt _ => ∅

/-- The receipt an occurrence is. -/
def receiptsOf : Atom W G → Finset G
  | .rcpt g => {g}
  | .msg _ _ => ∅

/-- The token a message carries, with its wire. -/
def tokenOf : Atom W G → Option (W × Bool)
  | .msg w (.tok b) => some (w, b)
  | _ => none

/-- The token a message carries. -/
def bitOf : Atom W G → Option Bool
  | .msg _ (.tok b) => some b
  | _ => none

/-- The name a message carries. -/
def nameOf : Atom W G → Option W
  | .msg _ (.name w) => some w
  | _ => none

/-- The wire an emitted message is sent on. -/
def emittedWire : Atom W G → Option W
  | .msg w _ => some w
  | .rcpt _ => none

/-- The tokens of a bag, with their wires. -/
def tokens (m : Multiset (Atom W G)) : Multiset (W × Bool) := m.filterMap tokenOf

/-- The tokens of dual-rail qubits on the pairs of rails `qs` in the basis states `xs`. -/
def dualRailTokens (qs : List (W × W)) (xs : List Bool) : Multiset (W × Bool) :=
  ((qs.zip xs).map fun p => ({(p.1.1, !p.2), (p.1.2, p.2)} : Multiset (W × Bool))).sum

/-- **Dual-rail**: the tokens of the bag are exactly one dual-rail qubit on each pair of distinct
rails in `qs`. -/
def DualRailOn (qs : List (W × W)) (m : Multiset (Atom W G)) : Prop :=
  (qs.flatMap fun q => [q.1, q.2]).Nodup ∧
    ∃ xs : List Bool, xs.length = qs.length ∧ tokens m = dualRailTokens qs xs

variable {Occ Cand Occ' Cand' : Type*} [Fintype Occ] [DecidableEq Occ] [Fintype Cand]
  [DecidableEq Cand]

/-- The occurrences a candidate consumes. -/
def consumed (P : Site Occ Cand (Atom W G)) (σ : Cand) : Multiset (Atom W G) :=
  (P.uses σ).val.map P.atom

/-- The receipts a candidate consumes. -/
def receipts (P : Site Occ Cand (Atom W G)) (σ : Cand) : Finset G :=
  (P.uses σ).biUnion fun i => receiptsOf (P.atom i)

/-- The wires a candidate emits onto. -/
def emitWires {Occ Cand : Type*} (P : Site Occ Cand (Atom W G)) (σ : Cand) : Finset W :=
  (P.emits σ).toFinset.biUnion wiresOf

/-- The spectators of a step: the occurrences it does not consume. -/
def spectators (P : Site Occ Cand (Atom W G)) (M : Finset Cand) : Finset Occ :=
  Finset.univ.filter fun i => ∀ σ ∈ M, i ∉ P.uses σ

/-- **Receipts emit apart**: candidates of different receipts emit onto disjoint wires. -/
def EmitApart [Fintype Occ'] [DecidableEq Occ'] (P : Site Occ Cand (Atom W G))
    (Q : Site Occ' Cand' (Atom W G)) : Prop :=
  ∀ σ τ, Disjoint (receipts P σ) (receipts Q τ) → Disjoint (emitWires P σ) (emitWires Q τ)

/-- **Staged** (Definition 39.5): receipts emit apart, and no spectator of a step rests on a wire
the step emits onto. -/
def Staged (P : Site Occ Cand (Atom W G)) : Prop :=
  EmitApart P P ∧ ∀ M, IsMaximalMatching (conflict P.uses) M → ∀ i ∈ spectators P M, ∀ σ ∈ M,
    Disjoint (wiresOf (P.atom i)) (emitWires P σ)

/-- **Token-conserving**: every candidate emits exactly the tokens it consumes. -/
def TokenConserving (P : Site Occ Cand (Atom W G)) : Prop :=
  ∀ σ, (consumed P σ).filterMap bitOf = (P.emits σ).filterMap bitOf

/-- **Linear**: every candidate emits exactly the tokens it consumes, and sends on exactly the
wires named by the names it consumes, once each. -/
def Linear (P : Site Occ Cand (Atom W G)) : Prop :=
  ∀ σ, (consumed P σ).filterMap nameOf = (P.emits σ).filterMap emittedWire ∧
    (consumed P σ).filterMap bitOf = (P.emits σ).filterMap bitOf

end Predicates

/-! ## Controls for the conditions -/

section PredicateControls

/-- A one-qubit gadget's configuration with a spectator token on its output wire `2`. -/
def crowded : Site (Fin 5 ⊕ Fin 1) Bool (Atom (Fin 8) (Fin 2)) :=
  (stageOne.site (fun _ _ => 0) false).addIdle ![.msg 2 (.tok true)]

/-- **A spectator on an output wire breaks staging.** -/
theorem spectator_not_staged : ¬ Staged crowded := by
  unfold Staged EmitApart
  decide

/-- **Two `one` tokens are not dual-rail.** -/
theorem not_dualRail_two_ones :
    ¬ DualRailOn [((0 : Fin 8), (1 : Fin 8))]
      ({.msg 0 (.tok true), .msg 1 (.tok true)} : Multiset (Atom (Fin 8) (Fin 2))) := by
  rintro ⟨_, xs, hlen, htok⟩
  match xs, hlen with
  | [x], _ => cases x <;> revert htok <;> decide

/-- A receipt that consumes a token and emits nothing. -/
def discarding : Site (Fin 2) Unit (Atom (Fin 8) (Fin 2)) where
  atom := ![.msg 0 (.tok true), .rcpt 0]
  uses := fun _ => Finset.univ
  value := fun _ => 1
  emits := fun _ => 0

/-- **A candidate that discards a token is neither token-conserving nor linear.** -/
theorem discarding_not_tokenConserving : ¬ TokenConserving discarding ∧ ¬ Linear discarding := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h ()
    revert this
    decide
  · have := (h ()).2
    revert this
    decide

end PredicateControls

/-! ## The two-stage circuit -/

section Circuit

/-- The atoms of the circuit. -/
abbrev CAtom := Atom (Fin 8) (Fin 2)

/-- **Stage one at input `x`**, with stage two's names and receipt as spectators. -/
def layer0 (ψ : Bool → Bool → Amplitude) (x : Bool) : Site (Fin 5 ⊕ Fin 3) Bool CAtom :=
  (stageOne.site ψ x).addIdle stageTwoSpectators

/-- **Stage two at input `o`.** -/
def layer1 (ψ : Bool → Bool → Amplitude) (o : Bool) : Site (Fin 5) Bool CAtom :=
  stageTwo.site ψ o

/-- **The output qubit**: a normal form, with no candidates. -/
def finalSite (o : Bool) : Site (Fin 2) Empty CAtom where
  atom := ![.msg 4 (.tok !o), .msg 5 (.tok o)]
  uses := fun e => e.elim
  value := fun e => e.elim
  emits := fun e => e.elim

/-- **The configurations of the run**: stage one's inputs, stage two's inputs, the outputs. -/
def cfg (c : Fin 3 × Bool) : Multiset CAtom :=
  if c.1 = 0 then
    {.msg 0 (.tok !c.2), .msg 1 (.tok c.2), .msg 6 (.name 2), .msg 6 (.name 3), .rcpt 0,
      .msg 7 (.name 4), .msg 7 (.name 5), .rcpt 1}
  else if c.1 = 1 then
    {.msg 2 (.tok !c.2), .msg 3 (.tok c.2), .msg 7 (.name 4), .msg 7 (.name 5), .rcpt 1}
  else {.msg 4 (.tok !c.2), .msg 5 (.tok c.2)}

theorem cfg_injective : Function.Injective cfg := by decide

theorem term_layer0 (ψ : Bool → Bool → Amplitude) (x : Bool) :
    (layer0 ψ x).term = cfg (0, x) := by
  show (layer0 (fun _ _ => 0) x).term = cfg (0, x)
  cases x <;> decide

theorem term_layer1 (ψ : Bool → Bool → Amplitude) (o : Bool) :
    (layer1 ψ o).term = cfg (1, o) := by
  show (layer1 (fun _ _ => 0) o).term = cfg (1, o)
  cases o <;> decide

theorem term_finalSite (o : Bool) : (finalSite o).term = cfg (2, o) := by
  cases o <;> decide

theorem maximalMatchings_layer0 (ψ : Bool → Bool → Amplitude) (x : Bool) :
    maximalMatchings (conflict (layer0 ψ x).uses) = {{false}, {true}} :=
  show maximalMatchings (conflict fun _ : Bool =>
      (Finset.univ : Finset (Fin 5)).map (Function.Embedding.inl : Fin 5 ↪ Fin 5 ⊕ Fin 3)) =
    {{false}, {true}} by decide

theorem outcome_layer0 (ψ : Bool → Bool → Amplitude) (x b : Bool) :
    (layer0 ψ x).outcome {b} = cfg (1, xor x b) := by
  rw [layer0, Site.outcome_addIdle, Gadget.outcome_singleton]
  cases x <;> cases b <;> decide

/-- The column of stage one at input `x`. -/
theorem column_layer0 (ψ : Bool → Bool → Amplitude) (x : Bool) :
    (layer0 ψ x).column = Finsupp.single (cfg (1, x)) (ψ x false) +
      Finsupp.single (cfg (1, !x)) (ψ x true) := by
  rw [Site.column, columnState, maximalMatchings_layer0]
  simp only [Finset.insert_val, Finset.singleton_val, Multiset.ndinsert_of_notMem
    (show ({false} : Finset Bool) ∉ ({{true}} : Multiset (Finset Bool)) by decide),
    Multiset.map_cons, Multiset.map_singleton, Mettapedia.Languages.MeTTa.GradedWhere.annotate_cons,
    outcome_layer0, matchingWeight, Finset.prod_singleton, Bool.xor_false, Bool.xor_true]
  simp [Mettapedia.Languages.MeTTa.GradedWhere.annotate, layer0, Site.addIdle, Gadget.site]

/-- The column of stage two at input `o`. -/
theorem column_layer1 (ψ : Bool → Bool → Amplitude) (o : Bool) :
    (layer1 ψ o).column = Finsupp.single (cfg (2, o)) (ψ o false) +
      Finsupp.single (cfg (2, !o)) (ψ o true) := by
  rw [layer1, Gadget.column_site]
  cases o <;> rfl

/-- **The output is absorbing.** -/
theorem column_finalSite (o : Bool) : (finalSite o).column = Ans.pure (cfg (2, o)) := by
  rw [Site.column_of_isEmpty, term_finalSite]

/-- The column of a configuration of the run. -/
noncomputable def columnAt (ψ₁ ψ₂ : Bool → Bool → Amplitude) (c : Fin 3 × Bool) :
    Ans Amplitude (Multiset CAtom) :=
  if c.1 = 0 then (layer0 ψ₁ c.2).column
  else if c.1 = 1 then (layer1 ψ₂ c.2).column
  else (finalSite c.2).column

theorem single_cfg (c c' : Fin 3 × Bool) (a : Amplitude) :
    Finsupp.single (cfg c) a (cfg c') = if c = c' then a else 0 := by
  simp only [Finsupp.single_apply, cfg_injective.eq_iff]

/-- **The columns of the run, on its configurations.** -/
theorem columnAt_apply (ψ₁ ψ₂ : Bool → Bool → Amplitude) (c c' : Fin 3 × Bool) :
    columnAt ψ₁ ψ₂ c (cfg c') =
      if c.1 = 0 then (if c'.1 = 1 then ψ₁ c.2 (xor c.2 c'.2) else 0)
      else if c.1 = 1 then (if c'.1 = 2 then ψ₂ c.2 (xor c.2 c'.2) else 0)
      else if c' = c then 1 else 0 := by
  obtain ⟨i, b⟩ := c
  obtain ⟨j, b'⟩ := c'
  fin_cases i <;> fin_cases j <;> cases b <;> cases b' <;>
    simp [columnAt, column_layer0, column_layer1, column_finalSite, Ans.pure, single_cfg]

/-- **The step is closed on the configurations of the run**: every successor of a configuration
of the run is one. -/
theorem circuit_closed (ψ₁ ψ₂ : Bool → Bool → Amplitude) (c : Fin 3 × Bool)
    (e : Multiset CAtom) (h : columnAt ψ₁ ψ₂ c e ≠ 0) : ∃ c', e = cfg c' := by
  have one : ∀ (e₁ : Multiset CAtom) (a₁ : Amplitude), Finsupp.single e₁ a₁ e ≠ 0 → e = e₁ := by
    intro e₁ a₁ hne
    by_contra none
    rw [Finsupp.single_apply, ite_eq_right fun h => none h.symm] at hne
    exact hne rfl
  have two : ∀ (e₁ e₂ : Multiset CAtom) (a₁ a₂ : Amplitude),
      (Finsupp.single e₁ a₁ + Finsupp.single e₂ a₂) e ≠ 0 → e = e₁ ∨ e = e₂ := by
    intro e₁ e₂ a₁ a₂ hne
    by_contra none
    push Not at none
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right fun h => none.1 h.symm,
      Finsupp.single_apply, ite_eq_right fun h => none.2 h.symm, add_zero] at hne
    exact hne rfl
  obtain ⟨i, b⟩ := c
  fin_cases i
  · have h' : (Finsupp.single (cfg (1, b)) (ψ₁ b false) +
        Finsupp.single (cfg (1, !b)) (ψ₁ b true)) e ≠ 0 := by
      simpa [columnAt, column_layer0] using h
    rcases two _ _ _ _ h' with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · have h' : (Finsupp.single (cfg (2, b)) (ψ₂ b false) +
        Finsupp.single (cfg (2, !b)) (ψ₂ b true)) e ≠ 0 := by
      simpa [columnAt, column_layer1] using h
    rcases two _ _ _ _ h' with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · have h' : Finsupp.single (cfg (2, b)) (1 : Amplitude) e ≠ 0 := by
      simpa [columnAt, column_finalSite, Ans.pure] using h
    exact ⟨_, one _ _ h'⟩

/-- **The one-step operator of the run**, on its configurations. -/
noncomputable def circuitStep (ψ₁ ψ₂ : Bool → Bool → Amplitude) :
    Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ :=
  fun c' c => intoComplex (columnAt ψ₁ ψ₂ c (cfg c'))

/-- The normal forms of the run: the outputs. -/
def nf (c : Fin 3 × Bool) : Prop := c.1 = 2

instance : DecidablePred nf := fun c => inferInstanceAs (Decidable (c.1 = 2))

/-- **The normal forms are exactly the configurations that do not move**: the outputs, which have
no candidates (`finalSite`), are the configurations whose column is themselves. -/
theorem nf_iff_absorbing (ψ₁ ψ₂ : Bool → Bool → Amplitude) (c : Fin 3 × Bool) :
    nf c ↔ columnAt ψ₁ ψ₂ c = Ans.pure (cfg c) := by
  constructor
  · intro h
    obtain ⟨i, b⟩ := c
    simp only [nf] at h
    subst h
    simp [columnAt, column_finalSite]
  · intro h
    have := congrArg (fun A : Ans Amplitude (Multiset CAtom) => A (cfg c)) h
    simp only [columnAt_apply, Ans.pure, Finsupp.single_eq_same] at this
    obtain ⟨i, b⟩ := c
    fin_cases i <;> simp_all [nf]

theorem circuitStep_layer0 (ψ₁ ψ₂ : Bool → Bool → Amplitude) (c' : Fin 3 × Bool) (x : Bool) :
    circuitStep ψ₁ ψ₂ c' (0, x) =
      if c'.1 = 1 then intoComplex (ψ₁ x (xor x c'.2)) else 0 := by
  rw [circuitStep, columnAt_apply]
  simp only [ite_true]
  split_ifs <;> simp

theorem circuitStep_layer1 (ψ₁ ψ₂ : Bool → Bool → Amplitude) (c' : Fin 3 × Bool) (o : Bool) :
    circuitStep ψ₁ ψ₂ c' (1, o) =
      if c'.1 = 2 then intoComplex (ψ₂ o (xor o c'.2)) else 0 := by
  rw [circuitStep, columnAt_apply]
  split_ifs with h0 <;> simp_all

theorem circuitStep_final (ψ₁ ψ₂ : Bool → Bool → Amplitude) (c' : Fin 3 × Bool) (o : Bool) :
    circuitStep ψ₁ ψ₂ c' (2, o) = if c' = (2, o) then 1 else 0 := by
  rw [circuitStep, columnAt_apply]
  split_ifs <;> simp_all

/-- Stage one's transfer matrix entry, read off its clause. -/
theorem stageOne_transfer (ψ : Bool → Bool → Amplitude) (o x : Bool) :
    stageOne.transfer ψ o x = intoComplex (ψ x (xor x o)) := by
  rw [Gadget.transfer, stageOne.column_apply (by decide)]

theorem stageTwo_transfer (ψ : Bool → Bool → Amplitude) (o x : Bool) :
    stageTwo.transfer ψ o x = intoComplex (ψ x (xor x o)) := by
  rw [Gadget.transfer, stageTwo.column_apply (by decide)]

theorem overlap_circuit_00 (ψ₁ ψ₂ : Bool → Bool → Amplitude) (x y : Bool) :
    overlap (circuitStep ψ₁ ψ₂) (0, x) (0, y) = overlap (stageOne.transfer ψ₁) x y := by
  simp only [overlap, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
    circuitStep_layer0, stageOne_transfer]
  simp

theorem overlap_circuit_11 (ψ₁ ψ₂ : Bool → Bool → Amplitude) (x y : Bool) :
    overlap (circuitStep ψ₁ ψ₂) (1, x) (1, y) = overlap (stageTwo.transfer ψ₂) x y := by
  simp only [overlap, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
    circuitStep_layer1, stageTwo_transfer]
  simp

theorem overlap_circuit_01 (ψ₁ ψ₂ : Bool → Bool → Amplitude) (x y : Bool) :
    overlap (circuitStep ψ₁ ψ₂) (0, x) (1, y) = 0 := by
  simp only [overlap, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
    circuitStep_layer0, circuitStep_layer1]
  simp

/-- The running configurations of the run. -/
def running : Finset (Fin 3 × Bool) := Finset.univ.filter fun c => ¬ nf c

/-- **On the running configurations, the run is an isometry exactly when both stages are.** -/
theorem isometryOn_running_iff (ψ₁ ψ₂ : Bool → Bool → Amplitude) :
    IsometryOn (circuitStep ψ₁ ψ₂) running ↔
      IsometryOn (stageOne.transfer ψ₁) Finset.univ ∧
        IsometryOn (stageTwo.transfer ψ₂) Finset.univ := by
  have mem : ∀ c : Fin 3 × Bool, c ∈ running ↔ c.1 = 0 ∨ c.1 = 1 := by
    rintro ⟨i, b⟩
    rw [running, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, nf]
    fin_cases i <;> simp
  constructor
  · intro h
    refine ⟨fun x _ y _ => ?_, fun x _ y _ => ?_⟩
    · rw [← overlap_circuit_00 ψ₁ ψ₂, h (0, x) ((mem _).mpr (Or.inl rfl)) (0, y)
        ((mem _).mpr (Or.inl rfl))]
      simp
    · rw [← overlap_circuit_11 ψ₁ ψ₂, h (1, x) ((mem _).mpr (Or.inr rfl)) (1, y)
        ((mem _).mpr (Or.inr rfl))]
      simp
  · rintro ⟨h₁, h₂⟩ ⟨i, x⟩ hc ⟨j, y⟩ hd
    rcases (mem _).mp hc with hi | hi <;> rcases (mem _).mp hd with hj | hj <;>
      simp only at hi hj <;> subst hi <;> subst hj
    · rw [overlap_circuit_00, h₁ x (Finset.mem_univ x) y (Finset.mem_univ y)]
      simp
    · rw [overlap_circuit_01]
      simp
    · rw [overlap_swap, overlap_circuit_01, map_zero]
      simp
    · rw [overlap_circuit_11, h₂ x (Finset.mem_univ x) y (Finset.mem_univ y)]
      simp

/-- **The halt-tagged run is an isometry on a layer exactly when both stages are.** -/
theorem isometryOn_haltTagged_circuit_iff (ψ₁ ψ₂ : Bool → Bool → Amplitude) (k : Fin 3) :
    IsometryOn (haltTagged (β := 2) (circuitStep ψ₁ ψ₂) nf k) («layer» k) ↔
      IsometryOn (stageOne.transfer ψ₁) Finset.univ ∧
        IsometryOn (stageTwo.transfer ψ₂) Finset.univ := by
  rw [isometryOn_haltTagged_iff]
  exact isometryOn_running_iff ψ₁ ψ₂

/-- **Every configuration of the run lies in the quantum-safe fragment, for all clauses**: each
is staged and dual-rail; each stage is token-conserving and linear; the stages' receipts emit
apart; and the outputs are dual-rail. -/
theorem circuit_in_fragment (ψ₁ ψ₂ : Bool → Bool → Amplitude) :
    (∀ x, Staged (layer0 ψ₁ x) ∧ DualRailOn [((0 : Fin 8), (1 : Fin 8))] (layer0 ψ₁ x).term ∧
      TokenConserving (layer0 ψ₁ x) ∧ Linear (layer0 ψ₁ x)) ∧
    (∀ o, Staged (layer1 ψ₂ o) ∧ DualRailOn [((2 : Fin 8), (3 : Fin 8))] (layer1 ψ₂ o).term ∧
      TokenConserving (layer1 ψ₂ o) ∧ Linear (layer1 ψ₂ o)) ∧
    (∀ x o, EmitApart (layer0 ψ₁ x) (layer1 ψ₂ o)) ∧
    (∀ o, DualRailOn [((4 : Fin 8), (5 : Fin 8))] (finalSite o).term) := by
  refine ⟨fun x => ?_, fun o => ?_, fun x o => ?_, fun o => ?_⟩
  · show Staged (layer0 (fun _ _ => 0) x) ∧
      DualRailOn [((0 : Fin 8), (1 : Fin 8))] (layer0 (fun _ _ => 0) x).term ∧
      TokenConserving (layer0 (fun _ _ => 0) x) ∧ Linear (layer0 (fun _ _ => 0) x)
    unfold Staged EmitApart TokenConserving Linear
    refine ⟨?_, ⟨by decide, [x], rfl, ?_⟩, ?_⟩ <;> cases x <;> decide
  · show Staged (layer1 (fun _ _ => 0) o) ∧
      DualRailOn [((2 : Fin 8), (3 : Fin 8))] (layer1 (fun _ _ => 0) o).term ∧
      TokenConserving (layer1 (fun _ _ => 0) o) ∧ Linear (layer1 (fun _ _ => 0) o)
    unfold Staged EmitApart TokenConserving Linear
    refine ⟨?_, ⟨by decide, [o], rfl, ?_⟩, ?_⟩ <;> cases o <;> decide
  · show EmitApart (layer0 (fun _ _ => 0) x) (layer1 (fun _ _ => 0) o)
    unfold EmitApart
    cases x <;> cases o <;> decide
  · refine ⟨by decide, [o], rfl, ?_⟩
    cases o <;> decide

/-- **Conjecture 39.2 fails on the fragment.** With the rotation at stage one and the unit-column
matrix `(1, 0), (3/5, 4/5)` at stage two, the run lies in the fragment, every running
configuration satisfies the completion condition, and the halt-tagged step at step `1` has two
running configurations whose columns overlap by `3/5`: it is not an isometry on its layer. -/
theorem quantum_safe_fragment_counterexample :
    let ψ₁ := Gadget.realize rotationClause
    let ψ₂ := Gadget.realize skewClause
    ((∀ x, Staged (layer0 ψ₁ x) ∧ DualRailOn [((0 : Fin 8), (1 : Fin 8))] (layer0 ψ₁ x).term ∧
      TokenConserving (layer0 ψ₁ x) ∧ Linear (layer0 ψ₁ x)) ∧
    (∀ o, Staged (layer1 ψ₂ o) ∧ DualRailOn [((2 : Fin 8), (3 : Fin 8))] (layer1 ψ₂ o).term ∧
      TokenConserving (layer1 ψ₂ o) ∧ Linear (layer1 ψ₂ o)) ∧
    (∀ x o, EmitApart (layer0 ψ₁ x) (layer1 ψ₂ o)) ∧
    (∀ o, DualRailOn [((4 : Fin 8), (5 : Fin 8))] (finalSite o).term)) ∧
    (∀ x, bornNorm (layer0 ψ₁ x).column = 1) ∧ (∀ o, bornNorm (layer1 ψ₂ o).column = 1) ∧
    overlap (haltTagged (β := 2) (circuitStep ψ₁ ψ₂) nf 1) ((1, false), none) ((1, true), none) =
      3 / 5 ∧
    ¬ IsometryOn (haltTagged (β := 2) (circuitStep ψ₁ ψ₂) nf 1) («layer» 1) := by
  intro ψ₁ ψ₂
  have ov : overlap (haltTagged (β := 2) (circuitStep ψ₁ ψ₂) nf 1) ((1, false), none)
      ((1, true), none) = 3 / 5 := by
    rw [overlap_haltTagged_running (S := circuitStep ψ₁ ψ₂) 1 (by decide) (by decide),
      overlap_circuit_11]
    exact quantum_safe_counterexample.2.2.2.2.1
  refine ⟨circuit_in_fragment ψ₁ ψ₂, fun x => ?_, fun o => ?_, ov, fun iso => ?_⟩
  · rw [column_layer0, bornNorm_single_add_single (by cases x <;> decide),
      ← stageOne.completionReadout_site (by decide)]
    exact quantum_safe_counterexample.1 x
  · rw [layer1, Site.bornNorm_column]
    exact quantum_safe_counterexample.2.1 o
  · have := iso ((1, false), none) (by simp [«layer»]) ((1, true), none) (by simp [«layer»])
    rw [ite_eq_right (by decide), ov] at this
    norm_num at this

/-- **The corrected statement holds on the fragment.** If both stages' clause matrices are
contractions and every configuration satisfies the completion condition, the halt-tagged run is
an isometry on every layer. -/
theorem quantum_safe_fragment_isometry (ψ₁ ψ₂ : Bool → Bool → Amplitude)
    (contract₁ : ContractiveOn (stageOne.transfer ψ₁) Finset.univ)
    (contract₂ : ContractiveOn (stageTwo.transfer ψ₂) Finset.univ)
    (complete₁ : ∀ x, completionReadout (conflict (stageOne.site ψ₁ x).uses)
      (stageOne.site ψ₁ x).value (stageOne.site ψ₁ x).outcome = 1)
    (complete₂ : ∀ o, completionReadout (conflict (stageTwo.site ψ₂ o).uses)
      (stageTwo.site ψ₂ o).value (stageTwo.site ψ₂ o).outcome = 1) (k : Fin 3) :
    IsometryOn (haltTagged (β := 2) (circuitStep ψ₁ ψ₂) nf k) («layer» k) := by
  rw [isometryOn_haltTagged_circuit_iff]
  have u₁ := stageOne.transfer_unitary_of_contractive (by decide) ψ₁ contract₁ complete₁
  have u₂ := stageTwo.transfer_unitary_of_contractive (by decide) ψ₂ contract₂ complete₂
  exact ⟨(isometryOn_univ_iff _).mpr (Matrix.mem_unitaryGroup_iff'.mp u₁),
    (isometryOn_univ_iff _).mpr (Matrix.mem_unitaryGroup_iff'.mp u₂)⟩

/-- **Existence control for the corrected statement**: the rotation at both stages satisfies its
hypotheses, so the halt-tagged run is an isometry on every layer. -/
theorem rotation_circuit_isometry (k : Fin 3) :
    IsometryOn (haltTagged (β := 2)
      (circuitStep (Gadget.realize rotationClause) (Gadget.realize rotationClause)) nf k)
      («layer» k) := by
  rw [isometryOn_haltTagged_circuit_iff]
  have iso : ∀ γ : Gadget (Fin 8) (Fin 2), γ.o₀ ≠ γ.o₁ →
      IsometryOn (γ.transfer (Gadget.realize rotationClause)) Finset.univ := fun γ h c _ d _ => by
    simp only [overlap, Fintype.sum_bool, Gadget.transfer, γ.column_realize h]
    cases c <;> cases d <;> simp [rotationClause, intoComplex_realAmp, map_ofNat] <;> norm_num
  exact ⟨iso stageOne (by decide), iso stageTwo (by decide)⟩

end Circuit

end Mettapedia.GSLT.Amplitude.QuantumSafe

end
