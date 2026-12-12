module

public import Mettapedia.GSLT.Amplitude.Configurations

@[expose] public section

/-!
# The dual-rail fragment, and the quantum-safe conjecture

Meredith, *Finding Mind*, Section 39.4 and Conjecture 39.2: "Halt tagged, staged, dual-rail and
token-conserving implies pairwise orthogonal columns. Consequently, on such terms orthogonality
is automatic and isometry reduces to Proposition 39.2, which is local to a component."

## The one-qubit gadget

A qubit is two wires each carrying one of the tokens `one`, `zero` (`qubit`). The gadget

  `for(y ⊸ i₀ & z ⊸ i₁ & u₁ ⊸ anc & u₂ ⊸ anc where ψ) { u₁!(*y) | u₂!(*z) }`

consumes both input rails and both output-rail names resting on `anc`; its two candidates are
the two assignments of the names to `u₁`, `u₂` (`Gadget.site`). Every bound name is used once,
nothing is discarded, the tokens are conserved, and the gadget emits only onto its own fresh
output wires: it is linear, token-conserving, dual-rail and staged.

* The candidate `b` lands the input `x` on the output `x xor b` (`Gadget.outcome_singleton`), and
  the two candidates conflict, so they are the two maximal matchings (`Gadget.maximalMatchings`).
* **Every 2×2 matrix is realized** (`Gadget.column_realize`, the one-qubit gate lemma of the
  source working note): with the clause `ψ x b = A (x xor b) x` the column at input `x` has
  amplitude `A o x` at output `o`, so the gadget's transfer matrix on the dual-rail basis
  (`Gadget.transfer`) is `A` (`Gadget.transfer_realize`). Its column norms are the completion
  readouts (`Gadget.sqNorm_transfer_col`).

## Conjecture 39.2 is false as stated

* **A two-stage dual-rail circuit with unit columns everywhere lengthens a state**
  (`quantum_safe_counterexample`): stage one realizes a rotation, stage two the matrix with unit
  columns `(1, 0)` and `(3/5, 4/5)`. Every configuration of both stages satisfies the completion
  condition of Proposition 39.2; both configurations of the second stage lie in the superposition
  reached from `|0⟩`; their columns overlap by `3/5`; and the state reached from `|0⟩` has
  squared norm `985/625`. Columns are not automatically orthogonal, and isometry does not reduce
  to Proposition 39.2.
* The collision is forced by the encoding: in a basis-changing gadget both inputs reach both
  outputs, so orthogonality of its columns is a constraint on the weights
  (`gadget_collides`, `orthogonal_for_all_weights_iff`).

## The corrected statement

* **On contractive clauses, isometry reduces to Proposition 39.2**
  (`Gadget.transfer_unitary_of_contractive`): a gadget whose transfer matrix is a contraction
  (the well-formedness condition on clauses) and whose configurations satisfy the completion
  condition is unitary. The second stage of the counterexample is not a contraction
  (`secondLayer_not_contractive`), and contractivity without the completion condition does not
  give orthogonal columns either (`contractive_without_completion`).
* **Staged layers of such gadgets are unitary, and runs through them preserve the norm**
  (`staged_layer_unitary`, `staged_run_preserves`): a layer acting on disjoint wires is the
  tensor product of its gadgets (`Site.column_eq_prod`), a tensor product of unitaries is
  unitary, and unitaries compose. The locality claimed by the conjecture holds in this form: the
  condition is checked gadget by gadget, and it is contractivity together with unit columns.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude.DualRail

open Mettapedia.GSLT.Amplitude
open Matrix
open Mettapedia.GSLT.Weighting (sqNorm)
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Ans)
open Mettapedia.Algebra.RationalComplexAmplitude (Amplitude born intoComplex born_agrees_complex)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AnnotatedRuns.AmplitudeRuns
  (endReadout endReadout_of_injOn classicalWeight)

/-- What a message carries: a token (`tok true` is `one`, `tok false` is `zero`) or the name of a
wire. -/
inductive Payload (W : Type*) where
  | tok (b : Bool)
  | name (w : W)
  deriving DecidableEq

/-- An occurrence: a message on a wire, or the receipt of a gate. -/
inductive Atom (W G : Type*) where
  | msg (w : W) (p : Payload W)
  | rcpt (g : G)
  deriving DecidableEq

variable {W G : Type*} [DecidableEq W] [DecidableEq G]

/-- **A dual-rail qubit** on the wires `w₀`, `w₁` in the basis state `x`: `w₀` carries `one`
and `w₁` carries `zero` for `x = false`, and conversely. -/
def qubit (w₀ w₁ : W) (x : Bool) : Multiset (Atom W G) :=
  {.msg w₀ (.tok !x), .msg w₁ (.tok x)}

omit [DecidableEq W] [DecidableEq G] in
theorem qubit_injective {w₀ w₁ : W} (h : w₀ ≠ w₁) : Function.Injective (qubit (G := G) w₀ w₁) := by
  intro x y hxy
  have mem : (Atom.msg w₀ (.tok !x) : Atom W G) ∈ qubit (G := G) w₀ w₁ y := by
    rw [← hxy]
    simp [qubit]
  simp only [qubit, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
    Atom.msg.injEq, Payload.tok.injEq, h, false_and, or_false, true_and] at mem
  cases x <;> cases y <;> simp_all

/-- **A one-qubit gadget**: input rails, output rails, the wire carrying the output rails' names,
and the gate's receipt. -/
structure Gadget (W G : Type*) where
  /-- The input rails. -/
  i₀ : W
  i₁ : W
  /-- The output rails. -/
  o₀ : W
  o₁ : W
  /-- The wire carrying the output rails' names. -/
  anc : W
  /-- The gate's receipt. -/
  gate : G

namespace Gadget

variable (γ : Gadget W G)

/-- The rail bound to `u₁` by the candidate `b`. -/
def u₁ (b : Bool) : W := if b then γ.o₁ else γ.o₀

/-- The rail bound to `u₂` by the candidate `b`. -/
def u₂ (b : Bool) : W := if b then γ.o₀ else γ.o₁

/-- The occurrences of the gadget's configuration at input `x`. -/
def atomAt (x : Bool) : Fin 5 → Atom W G :=
  ![.msg γ.i₀ (.tok !x), .msg γ.i₁ (.tok x), .msg γ.anc (.name γ.o₀), .msg γ.anc (.name γ.o₁),
    .rcpt γ.gate]

/-- **The gadget's configuration at input `x`**, with the clause `ψ`, which reads the input datum
and the rail bound to `u₁`. Each candidate consumes everything and re-emits the two tokens onto
the rails it chose. -/
def site (ψ : Bool → Bool → Amplitude) (x : Bool) : Site (Fin 5) Bool (Atom W G) where
  atom := γ.atomAt x
  uses := fun _ => Finset.univ
  value := ψ x
  emits := fun b => {.msg (γ.u₁ b) (.tok !x), .msg (γ.u₂ b) (.tok x)}

omit [DecidableEq W] [DecidableEq G] in
/-- The configuration of the gadget at input `x`: the input qubit, the output rails' names on
the ancilla wire, and the receipt. -/
theorem term_site (ψ : Bool → Bool → Amplitude) (x : Bool) :
    (γ.site ψ x).term = .msg γ.i₀ (.tok !x) ::ₘ .msg γ.i₁ (.tok x) ::ₘ
      .msg γ.anc (.name γ.o₀) ::ₘ .msg γ.anc (.name γ.o₁) ::ₘ {.rcpt γ.gate} := by
  simp only [Site.term, site, atomAt, Fin.univ_val_map, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- Every pair of candidates that consume everything: the two maximal matchings are the two
singletons. -/
theorem maximalMatchings_full :
    Mettapedia.GSLT.Amplitude.maximalMatchings
      (conflict fun _ : Bool => (Finset.univ : Finset (Fin 5))) = {{false}, {true}} := by
  ext M
  simp only [Mettapedia.GSLT.Amplitude.maximalMatchings, Finset.mem_filter, Finset.mem_univ,
    true_and, isMaximalMatching_iff, conflict_adj]
  revert M
  decide

omit [DecidableEq W] [DecidableEq G] in
/-- The two candidates conflict: they are the two maximal matchings. -/
theorem maximalMatchings (ψ : Bool → Bool → Amplitude) (x : Bool) :
    Mettapedia.GSLT.Amplitude.maximalMatchings (conflict (γ.site ψ x).uses) = {{false}, {true}} :=
  maximalMatchings_full

omit [DecidableEq W] [DecidableEq G] in
/-- **The candidate `b` lands the input `x` on the output `x xor b`.** -/
theorem outcome_singleton (ψ : Bool → Bool → Amplitude) (x b : Bool) :
    (γ.site ψ x).outcome {b} = qubit γ.o₀ γ.o₁ (xor x b) := by
  cases x <;> cases b <;> simp [Site.outcome, site, u₁, u₂, qubit] <;>
    exact Multiset.cons_swap _ _ 0

omit [DecidableEq W] [DecidableEq G] in
/-- The column of the gadget at input `x`: the two outputs with the clause's values. -/
theorem column_site (ψ : Bool → Bool → Amplitude) (x : Bool) :
    (γ.site ψ x).column = Finsupp.single (qubit γ.o₀ γ.o₁ x) (ψ x false) +
      Finsupp.single (qubit γ.o₀ γ.o₁ !x) (ψ x true) := by
  rw [Site.column, columnState, maximalMatchings]
  simp only [Finset.insert_val, Finset.singleton_val, Multiset.ndinsert_of_notMem
    (show ({false} : Finset Bool) ∉ ({{true}} : Multiset (Finset Bool)) by decide),
    Multiset.map_cons, Multiset.map_singleton, Mettapedia.Languages.MeTTa.GradedWhere.annotate_cons,
    outcome_singleton, matchingWeight, Finset.prod_singleton, Bool.xor_false, Bool.xor_true,
    Multiset.map_singleton]
  simp [Mettapedia.Languages.MeTTa.GradedWhere.annotate, site]

/-- **Every 2×2 matrix is realized.** The clause reading the input and the rail bound to `u₁`. -/
def realize (A : Bool → Bool → Amplitude) : Bool → Bool → Amplitude := fun x b => A (xor x b) x

/-- The column of the gadget at `x` has amplitude `ψ x (x xor o)` at the output `o`. -/
theorem column_apply (h : γ.o₀ ≠ γ.o₁) (ψ : Bool → Bool → Amplitude) (x o : Bool) :
    (γ.site ψ x).column (qubit γ.o₀ γ.o₁ o) = ψ x (xor x o) := by
  rw [column_site, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  have inj := qubit_injective (G := G) h
  cases x <;> cases o <;> simp [inj.eq_iff]

/-- **The one-qubit gate lemma**: the gadget with clause `realize A` has amplitude `A o x` from
input `x` to output `o`. -/
theorem column_realize (h : γ.o₀ ≠ γ.o₁) (A : Bool → Bool → Amplitude) (x o : Bool) :
    (γ.site (realize A) x).column (qubit γ.o₀ γ.o₁ o) = A o x := by
  rw [column_apply γ h, realize]
  cases x <;> cases o <;> rfl

/-- **The transfer matrix of the gadget** on the dual-rail basis. -/
noncomputable def transfer (ψ : Bool → Bool → Amplitude) : Matrix Bool Bool ℂ :=
  fun o x => intoComplex ((γ.site ψ x).column (qubit γ.o₀ γ.o₁ o))

theorem transfer_realize (h : γ.o₀ ≠ γ.o₁) (A : Bool → Bool → Amplitude) (o x : Bool) :
    γ.transfer (realize A) o x = intoComplex (A o x) := by
  rw [transfer, column_realize γ h]

/-- **The column norms of the transfer matrix are the completion readouts.** -/
theorem sqNorm_transfer_col (h : γ.o₀ ≠ γ.o₁) (ψ : Bool → Bool → Amplitude) (x : Bool) :
    sqNorm ((γ.transfer ψ).col x) =
      (completionReadout (conflict (γ.site ψ x).uses) (γ.site ψ x).value
        (γ.site ψ x).outcome : ℝ) := by
  rw [← Site.bornNorm_column, column_site]
  have inj := qubit_injective (G := G) h
  have hne : qubit (G := G) γ.o₀ γ.o₁ x ≠ qubit γ.o₀ γ.o₁ !x := fun e => by
    cases x <;> exact absurd (inj e) (by decide)
  rw [bornNorm_single_add_single hne, Rat.cast_add, born_agrees_complex, born_agrees_complex]
  simp only [sqNorm, Fintype.sum_bool, Matrix.col_apply, transfer, column_apply γ h]
  cases x <;> simp [add_comm]

/-- **The completion readout of a gadget configuration**: the Born weights of its two
outputs. -/
theorem completionReadout_site (h : γ.o₀ ≠ γ.o₁) (ψ : Bool → Bool → Amplitude) (x : Bool) :
    completionReadout (conflict (γ.site ψ x).uses) (γ.site ψ x).value (γ.site ψ x).outcome =
      born (ψ x false) + born (ψ x true) := by
  rw [← Site.bornNorm_column, column_site]
  have inj := qubit_injective (G := G) h
  have hne : qubit (G := G) γ.o₀ γ.o₁ x ≠ qubit γ.o₀ γ.o₁ !x := fun e => by
    cases x <;> exact absurd (inj e) (by decide)
  exact bornNorm_single_add_single hne _ _

/-- **On contractive clauses, isometry reduces to Proposition 39.2.** A gadget whose transfer
matrix is a contraction and whose configurations satisfy the completion condition is
unitary. -/
theorem transfer_unitary_of_contractive (h : γ.o₀ ≠ γ.o₁) (ψ : Bool → Bool → Amplitude)
    (contract : ContractiveOn (γ.transfer ψ) Finset.univ)
    (complete : ∀ x, completionReadout (conflict (γ.site ψ x).uses) (γ.site ψ x).value
      (γ.site ψ x).outcome = 1) :
    γ.transfer ψ ∈ Matrix.unitaryGroup Bool ℂ := by
  refine mem_unitaryGroup_of_isometry (isometryOn_of_contractive contract fun x _ => ?_)
  rw [sqNorm_transfer_col γ h, complete x, Rat.cast_one]

end Gadget

/-! ## Conjecture 39.2: a counterexample -/

section Counterexample

/-- Stage one: input rails `0, 1`, output rails `2, 3`, names on wire `6`, gate `0`. -/
def stageOne : Gadget (Fin 8) (Fin 2) := ⟨0, 1, 2, 3, 6, 0⟩

/-- Stage two, on fresh wires: input rails `2, 3`, output rails `4, 5`, names on wire `7`,
gate `1`. -/
def stageTwo : Gadget (Fin 8) (Fin 2) := ⟨2, 3, 4, 5, 7, 1⟩

/-- A rotation with cosine `3/5`: columns `(3/5, 4/5)` and `(-4/5, 3/5)`. -/
def rotationClause : Bool → Bool → Amplitude := fun o x =>
  if x then (if o then realAmp (3 / 5) else realAmp (-(4 / 5)))
  else (if o then realAmp (4 / 5) else realAmp (3 / 5))

/-- Unit columns `(1, 0)` and `(3/5, 4/5)`, not orthogonal. -/
def skewClause : Bool → Bool → Amplitude := fun o x =>
  if x then (if o then realAmp (4 / 5) else realAmp (3 / 5)) else (if o then 0 else 1)

/-- The first layer's transfer matrix. -/
noncomputable def firstLayer : Matrix Bool Bool ℂ := stageOne.transfer (Gadget.realize rotationClause)

/-- The second layer's transfer matrix. -/
noncomputable def secondLayer : Matrix Bool Bool ℂ := stageTwo.transfer (Gadget.realize skewClause)

/-- The spectators of stage one: stage two's names and receipt. -/
def stageTwoSpectators : Fin 3 → Atom (Fin 8) (Fin 2) :=
  ![.msg 7 (.name 4), .msg 7 (.name 5), .rcpt 1]

/-- **The first layer reaches the second layer's configurations**: with stage two's names and
receipt riding along, the candidate `b` of stage one at input `x` produces the configuration of
stage two at input `x xor b`. -/
theorem stageOne_outcome (x b : Bool) :
    ((stageOne.site (Gadget.realize rotationClause) x).addIdle stageTwoSpectators).outcome {b} =
      (stageTwo.site (Gadget.realize skewClause) (xor x b)).term := by
  rw [Site.outcome_addIdle, Gadget.outcome_singleton, Gadget.term_site]
  cases x <;> cases b <;> decide

theorem intoComplex_realAmp (q : ℚ) : intoComplex (realAmp q) = (q : ℂ) := by
  apply Complex.ext
  · rw [Mettapedia.Algebra.RationalComplexAmplitude.intoComplex_re]
    simp [realAmp]
  · rw [Mettapedia.Algebra.RationalComplexAmplitude.intoComplex_im]
    simp [realAmp]

theorem firstLayer_apply (o x : Bool) : firstLayer o x = intoComplex (rotationClause o x) :=
  stageOne.transfer_realize (by decide) rotationClause o x

theorem secondLayer_apply (o x : Bool) : secondLayer o x = intoComplex (skewClause o x) :=
  stageTwo.transfer_realize (by decide) skewClause o x

theorem born_realAmp' (q : ℚ) : born (realAmp q) = q * q := born_realAmp q

/-- **Conjecture 39.2 is false as stated.** In a halt-tagged, staged, dual-rail,
token-conserving, linear two-stage circuit, every configuration of both stages satisfies the
completion condition of Proposition 39.2, both configurations of the second stage are reached
from `|0⟩`, their columns overlap by `3/5`, and the state reached from `|0⟩` has squared norm
`985/625`. -/
theorem quantum_safe_counterexample :
    (∀ x, completionReadout (conflict (stageOne.site (Gadget.realize rotationClause) x).uses)
      (stageOne.site (Gadget.realize rotationClause) x).value
      (stageOne.site (Gadget.realize rotationClause) x).outcome = 1) ∧
    (∀ x, completionReadout (conflict (stageTwo.site (Gadget.realize skewClause) x).uses)
      (stageTwo.site (Gadget.realize skewClause) x).value
      (stageTwo.site (Gadget.realize skewClause) x).outcome = 1) ∧
    (firstLayer *ᵥ Pi.single false 1) false ≠ 0 ∧ (firstLayer *ᵥ Pi.single false 1) true ≠ 0 ∧
    overlap secondLayer false true = 3 / 5 ∧
    sqNorm (secondLayer *ᵥ (firstLayer *ᵥ Pi.single false 1)) = 985 / 625 := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_, ?_, ?_⟩
  · rw [stageOne.completionReadout_site (by decide)]
    cases x <;> simp [Gadget.realize, rotationClause, born_realAmp'] <;> norm_num
  · rw [stageTwo.completionReadout_site (by decide)]
    cases x
    · simp [Gadget.realize, skewClause]
    · simp [Gadget.realize, skewClause, born_realAmp']
      norm_num
  · simp [Matrix.mulVec, dotProduct, firstLayer_apply, rotationClause, intoComplex_realAmp]
  · simp [Matrix.mulVec, dotProduct, firstLayer_apply, rotationClause, intoComplex_realAmp]
  · simp [overlap, secondLayer_apply, skewClause, intoComplex_realAmp]
  · simp [sqNorm, Matrix.mulVec, dotProduct, firstLayer_apply, secondLayer_apply, rotationClause,
      skewClause, intoComplex_realAmp, Complex.normSq_apply]
    norm_num

/-- The second layer is not a contraction: the well-formedness condition on clauses excludes
it. -/
theorem secondLayer_not_contractive : ¬ ContractiveOn secondLayer Finset.univ := by
  intro h
  have := h (firstLayer *ᵥ Pi.single false 1) fun c hc => absurd (Finset.mem_univ c) hc
  rw [quantum_safe_counterexample.2.2.2.2.2] at this
  have unit : sqNorm (firstLayer *ᵥ Pi.single false 1) = 1 := by
    simp [sqNorm, Matrix.mulVec, dotProduct, firstLayer_apply, rotationClause, intoComplex_realAmp,
      Complex.normSq_apply]
    norm_num
  rw [unit] at this
  norm_num at this

/-- **Positive control**: the rotation gadget is unitary. -/
theorem firstLayer_unitary : firstLayer ∈ Matrix.unitaryGroup Bool ℂ := by
  refine mem_unitaryGroup_of_isometry fun c _ d _ => ?_
  cases c <;> cases d <;>
    simp [overlap, firstLayer_apply, rotationClause, intoComplex_realAmp, map_ofNat, map_div₀] <;>
    norm_num

/-- Every clause value `1/2`. -/
def halfClause : Bool → Bool → Amplitude := fun _ _ => realAmp (1 / 2)

/-- The gadget with every clause value `1/2`. -/
noncomputable def halfLayer : Matrix Bool Bool ℂ := stageTwo.transfer (Gadget.realize halfClause)

theorem halfLayer_apply (o x : Bool) : halfLayer o x = ((1 / 2 : ℚ) : ℂ) := by
  rw [halfLayer, stageTwo.transfer_realize (by decide), halfClause, intoComplex_realAmp]

/-- **Contractivity alone does not give orthogonality**: the gadget with every value `1/2` is a
contraction and its columns overlap by `1/2`; it violates the completion condition. So the
corrected statement needs both contractivity and Proposition 39.2. -/
theorem contractive_without_completion :
    ContractiveOn halfLayer Finset.univ ∧ overlap halfLayer false true = 1 / 2 ∧
      sqNorm (halfLayer.col false) = 1 / 2 := by
  refine ⟨fun ψ _ => ?_, ?_, ?_⟩
  · simp only [sqNorm, Fintype.sum_bool, Matrix.mulVec, dotProduct, halfLayer_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
    push_cast
    norm_num
    nlinarith [sq_nonneg ((ψ true).re - (ψ false).re), sq_nonneg ((ψ true).im - (ψ false).im)]
  · simp only [overlap, Fintype.sum_bool, halfLayer_apply]
    push_cast
    simp [map_ofNat]
    norm_num
  · simp only [sqNorm, Fintype.sum_bool, Matrix.col_apply, halfLayer_apply]
    push_cast
    simp
    norm_num

end Counterexample

/-! ## The corrected statement: staged contractive layers -/

section Corrected

/-- **A staged layer of contractive gadgets with unit columns is unitary.** The layer acting on
disjoint wires is the tensor product of its gadgets (`Site.column_eq_prod`). -/
theorem staged_layer_unitary {k : ℕ} (M : Fin k → Matrix Bool Bool ℂ)
    (contract : ∀ j, ContractiveOn (M j) Finset.univ) (unit : ∀ j x, sqNorm ((M j).col x) = 1) :
    piKronecker M ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ :=
  mem_unitaryGroup_of_isometry
    (IsometryOn.piKronecker fun j => isometryOn_of_contractive (contract j) fun x _ => unit j x)

/-- **Runs through isometric layers preserve the norm.** -/
theorem staged_run_preserves {ι : Type*} [Fintype ι] [DecidableEq ι]
    (layers : List (Matrix ι ι ℂ)) (iso : ∀ L ∈ layers, IsometryOn L Finset.univ) (ψ : ι → ℂ) :
    sqNorm (layers.prod *ᵥ ψ) = sqNorm ψ := by
  have whole : IsometryOn layers.prod Finset.univ := by
    induction layers with
    | nil =>
        intro c _ d _
        rw [List.prod_nil, overlap_eq, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_apply]
    | cons L rest ih =>
        rw [List.prod_cons]
        exact (iso L (by simp)).mul (ih fun L' h => iso L' (by simp [h]))
  exact whole.sqNorm_mulVec fun c hc => absurd (Finset.mem_univ c) hc

end Corrected

end Mettapedia.GSLT.Amplitude.DualRail

end
