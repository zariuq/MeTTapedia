module

public import Mettapedia.Computability.PNP.V13FaithfulQuantitativeFrontiers

@[expose] public section

/-!
# PNP v15: linear CNF regression and obstruction carrier

This frozen regression module gives a CNF/SAT realization of the linear
single-message test surface.  For a public instance `Y = (A, b)`, the formula
has one concrete unit clause per witness coordinate, locking that coordinate
to the full public decoder `A⁻¹ b`.

It is **not** the manuscript M4 ensemble: it has no regioned buffer/lock
geometry and its full public formula syntax exposes the target.  Its positive
results are regression checks for generic SAT/readout and action machinery;
its load-bearing manuscript-facing result is the named full-syntax
no-public-tag obstruction below.  New M4 work is superseded by the faithful
Appendix-D/I specification layer; this carrier is retained, not promoted.
-/

namespace Mettapedia.Computability.PNP

set_option autoImplicit false

universe u

namespace ConcreteCNF

/-- Unit-clause equality is exactly equality of the addressed variable and
the forced Boolean value. -/
theorem unitClause_eq_unitClause_iff {Var : Type u} {v v' : Var}
    {value value' : Bool} :
    unitClause v value = unitClause v' value' ↔
      v = v' ∧ value = value' := by
  cases value <;> cases value' <;> simp [unitClause, unitLiteral]

end ConcreteCNF

/-- CNF variables for the real linear public instance are the witness
coordinates. -/
abbrev V13RealLinearCNFVar (m : Nat) :=
  Fin m

/-- CNF witnesses are Boolean assignments to the witness-coordinate variables. -/
abbrev V13RealLinearCNFWitness (m : Nat) :=
  ConcreteCNF.Assignment (V13RealLinearCNFVar m)

/-- The Boolean witness assignment decoded from the full real linear public
instance. -/
def v13RealLinearCNFDecodedAssignment {m : Nat}
    (Y : V13RealLinearPublic m) :
    V13RealLinearCNFWitness m :=
  fun j => v13RealLinearMessageOfPublic j Y

/-- Concrete CNF formula for the real linear public instance: one unit clause
locks each witness coordinate to the full public decoder `A⁻¹ b`. -/
def v13RealLinearCNFFormula {m : Nat}
    (Y : V13RealLinearPublic m) :
    ConcreteCNF.Formula (V13RealLinearCNFVar m) :=
  List.ofFn fun j : Fin m =>
    ConcreteCNF.unitClause j (v13RealLinearCNFDecodedAssignment Y j)

/-- The decoded public assignment satisfies the concrete real linear CNF. -/
theorem v13RealLinearCNFFormula_satisfied_decodedAssignment {m : Nat}
    (Y : V13RealLinearPublic m) :
    ConcreteCNF.IsSatFormula
      (v13RealLinearCNFFormula Y)
      (v13RealLinearCNFDecodedAssignment Y) := by
  intro clause hclause
  rcases List.mem_ofFn.mp hclause with ⟨j, rfl⟩
  exact
    (ConcreteCNF.isSatClause_unitClause_iff
      (v13RealLinearCNFDecodedAssignment Y) j
      (v13RealLinearCNFDecodedAssignment Y j)).mpr rfl

/-- Every satisfying assignment agrees with the full public decoder on each
witness coordinate. -/
theorem v13RealLinearCNFFormula_forces_decodedBit {m : Nat}
    {Y : V13RealLinearPublic m}
    {W : V13RealLinearCNFWitness m}
    (hW :
      ConcreteCNF.IsSatFormula
        (v13RealLinearCNFFormula Y) W)
    (j : Fin m) :
    W j = v13RealLinearCNFDecodedAssignment Y j := by
  have hclause :
      ConcreteCNF.unitClause j (v13RealLinearCNFDecodedAssignment Y j) ∈
        v13RealLinearCNFFormula Y := by
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  exact
    (ConcreteCNF.isSatClause_unitClause_iff
      W j (v13RealLinearCNFDecodedAssignment Y j)).mp
      (hW _ hclause)

/-- Satisfaction of the real linear CNF is exactly equality with the decoded
public assignment. -/
theorem v13RealLinearCNFFormula_sat_iff_decodedAssignment {m : Nat}
    {Y : V13RealLinearPublic m}
    {W : V13RealLinearCNFWitness m} :
    ConcreteCNF.IsSatFormula (v13RealLinearCNFFormula Y) W ↔
      ∀ j : Fin m, W j = v13RealLinearCNFDecodedAssignment Y j := by
  constructor
  · intro hW j
    exact v13RealLinearCNFFormula_forces_decodedBit hW j
  · intro hEq clause hclause
    rcases List.mem_ofFn.mp hclause with ⟨j, rfl⟩
    exact
      (ConcreteCNF.isSatClause_unitClause_iff
        W j (v13RealLinearCNFDecodedAssignment Y j)).mpr (hEq j)

/-- Semantic CNF verifier for the real linear SAT ensemble. -/
def v13RealLinearCNFVerifier {m : Nat}
    (Y : V13RealLinearPublic m)
    (W : V13RealLinearCNFWitness m) : Prop :=
  ConcreteCNF.IsSatFormula (v13RealLinearCNFFormula Y) W

/-- Executable verifier for the real linear CNF: check equality with the full
public decoded assignment. -/
def v13RealLinearCNFVerifierDecision {m : Nat}
    (Y : V13RealLinearPublic m)
    (W : V13RealLinearCNFWitness m) : Bool :=
  decide (∀ j : Fin m, W j = v13RealLinearCNFDecodedAssignment Y j)

/-- The executable verifier decides the semantic CNF verifier. -/
theorem v13RealLinearCNFVerifierDecision_correct {m : Nat}
    {Y : V13RealLinearPublic m}
    {W : V13RealLinearCNFWitness m} :
    v13RealLinearCNFVerifierDecision Y W = true ↔
      v13RealLinearCNFVerifier Y W := by
  rw [v13RealLinearCNFVerifierDecision, decide_eq_true_iff]
  exact
    (v13RealLinearCNFFormula_sat_iff_decodedAssignment
      (Y := Y) (W := W)).symm

/-- Fixed witness readout: read the selected witness coordinate. -/
def v13RealLinearCNFReadout {m : Nat}
    (i₀ : Fin m) (W : V13RealLinearCNFWitness m) : Bool :=
  W i₀

/-- Every verifier-valid real linear CNF witness reads the fixed public
message. -/
theorem v13RealLinearCNFReadout_eq_publicMessage_of_valid {m : Nat}
    (i₀ : Fin m) {Y : V13RealLinearPublic m}
    {W : V13RealLinearCNFWitness m}
    (hW : v13RealLinearCNFVerifier Y W) :
    v13RealLinearCNFReadout i₀ W =
      v13RealLinearMessageOfPublic i₀ Y := by
  exact v13RealLinearCNFFormula_forces_decodedBit hW i₀

/-- Public formula-syntax tag: whether the concrete CNF contains the positive
unit clause for the selected target coordinate. -/
def v13RealLinearCNFFormulaPositiveTargetTag {m : Nat}
    (i₀ : Fin m)
    (formula : ConcreteCNF.Formula (V13RealLinearCNFVar m)) : Bool :=
  decide (ConcreteCNF.unitClause i₀ true ∈ formula)

/-- In the all-bits-locking real linear CNF, the public target-unit tag is
exactly the fixed public message. -/
theorem v13RealLinearCNFFormulaPositiveTargetTag_eq_publicMessage {m : Nat}
    (i₀ : Fin m) (Y : V13RealLinearPublic m) :
    v13RealLinearCNFFormulaPositiveTargetTag i₀
        (v13RealLinearCNFFormula Y) =
      v13RealLinearMessageOfPublic i₀ Y := by
  by_cases hmsg : v13RealLinearMessageOfPublic i₀ Y = true
  · have hmem :
        ConcreteCNF.unitClause i₀ true ∈ v13RealLinearCNFFormula Y := by
      refine List.mem_ofFn.mpr ⟨i₀, ?_⟩
      simp [v13RealLinearCNFDecodedAssignment, hmsg]
    simp [v13RealLinearCNFFormulaPositiveTargetTag, hmem, hmsg]
  · have hfalse : v13RealLinearMessageOfPublic i₀ Y = false :=
      Bool.eq_false_iff.mpr hmsg
    have hnot :
        ConcreteCNF.unitClause i₀ true ∉ v13RealLinearCNFFormula Y := by
      intro hmem
      rcases List.mem_ofFn.mp hmem with ⟨j, hEq⟩
      have hparts := ConcreteCNF.unitClause_eq_unitClause_iff.mp hEq
      have hj : j = i₀ := hparts.1
      have hval : v13RealLinearCNFDecodedAssignment Y j = true := hparts.2
      subst i₀
      simp [v13RealLinearCNFDecodedAssignment, hfalse] at hval
    simp [v13RealLinearCNFFormulaPositiveTargetTag, hnot, hfalse]

/-- Formula-syntax-only message determination for the all-bits-locking real
linear CNF. -/
theorem v13RealLinearCNFFormula_publicSyntaxDeterminesMessage {m : Nat}
    (i₀ : Fin m) :
    ∃ f : ConcreteCNF.Formula (V13RealLinearCNFVar m) -> Bool,
      ∀ Y : V13RealLinearPublic m,
        v13RealLinearMessageOfPublic i₀ Y =
          f (v13RealLinearCNFFormula Y) := by
  exact
    ⟨v13RealLinearCNFFormulaPositiveTargetTag i₀,
      fun Y =>
        (v13RealLinearCNFFormulaPositiveTargetTag_eq_publicMessage
          i₀ Y).symm⟩

/-- No-public-target-tags shape for the formula syntax viewed as the public
skeleton: the public CNF formula alone should not determine the message. -/
def V13RealLinearCNFFormulaNoPublicTargetTags {m : Nat}
    (i₀ : Fin m) : Prop :=
  ¬ ∃ f : ConcreteCNF.Formula (V13RealLinearCNFVar m) -> Bool,
      ∀ Y : V13RealLinearPublic m,
        v13RealLinearMessageOfPublic i₀ Y =
          f (v13RealLinearCNFFormula Y)

/-- Named obstruction: the all-bits-locking real linear CNF exposes the target
message through the public target-coordinate unit clause, so this encoding
cannot supply `noPublicTargetTags` with formula syntax as the public skeleton. -/
theorem v13RealLinearCNFFormula_noPublicTargetTags_obstruction {m : Nat}
    (i₀ : Fin m) :
    ¬ V13RealLinearCNFFormulaNoPublicTargetTags i₀ := by
  intro hNoTags
  exact hNoTags (v13RealLinearCNFFormula_publicSyntaxDeterminesMessage i₀)

/-- No-public-readout-tags shape for verifier-valid CNF witnesses: the public
CNF formula alone should not determine every valid witness readout. -/
def V13RealLinearCNFFormulaNoPublicReadoutTags {m : Nat}
    (i₀ : Fin m) : Prop :=
  ¬ ∃ f : ConcreteCNF.Formula (V13RealLinearCNFVar m) -> Bool,
      ∀ {Y : V13RealLinearPublic m} {W : V13RealLinearCNFWitness m},
        v13RealLinearCNFVerifier Y W ->
          v13RealLinearCNFReadout i₀ W =
            f (v13RealLinearCNFFormula Y)

/-- The public formula syntax determines the readout of every verifier-valid
witness in the all-bits-locking real linear CNF. -/
theorem v13RealLinearCNFFormula_publicSyntaxDeterminesReadout {m : Nat}
    (i₀ : Fin m) :
    ∃ f : ConcreteCNF.Formula (V13RealLinearCNFVar m) -> Bool,
      ∀ {Y : V13RealLinearPublic m} {W : V13RealLinearCNFWitness m},
        v13RealLinearCNFVerifier Y W ->
          v13RealLinearCNFReadout i₀ W =
            f (v13RealLinearCNFFormula Y) := by
  refine ⟨v13RealLinearCNFFormulaPositiveTargetTag i₀, ?_⟩
  intro Y W hW
  calc
    v13RealLinearCNFReadout i₀ W =
        v13RealLinearMessageOfPublic i₀ Y :=
      v13RealLinearCNFReadout_eq_publicMessage_of_valid i₀ hW
    _ =
        v13RealLinearCNFFormulaPositiveTargetTag i₀
          (v13RealLinearCNFFormula Y) :=
      (v13RealLinearCNFFormulaPositiveTargetTag_eq_publicMessage
        i₀ Y).symm

/-- Named CNF-readout obstruction: every satisfying readout is fixed, but the
fixing is visible in the public formula syntax through the target unit clause. -/
theorem v13RealLinearCNFFormula_noPublicReadoutTags_obstruction {m : Nat}
    (i₀ : Fin m) :
    ¬ V13RealLinearCNFFormulaNoPublicReadoutTags i₀ := by
  intro hNoTags
  exact hNoTags (v13RealLinearCNFFormula_publicSyntaxDeterminesReadout i₀)

/-- A SAT world for the real linear CNF ensemble is a public instance together
with a satisfying CNF assignment. -/
structure V13RealLinearCNFWorld (m : Nat) where
  publicInput : V13RealLinearPublic m
  assignment : V13RealLinearCNFWitness m
  sat : v13RealLinearCNFVerifier publicInput assignment

/-- The real linear public surface as a concrete single-message CNF/SAT
spine. -/
def v13RealLinearCNFSingleMessageSATSpine {m : Nat} (i₀ : Fin m) :
    RealSingleMessageSATSpine
      (V13RealLinearCNFWorld m)
      (V13RealLinearPublic m)
      (V13RealLinearCNFWitness m) where
  publicInput := fun omega => omega.publicInput
  witnessOfWorld := fun omega => omega.assignment
  verifier := v13RealLinearCNFVerifier
  messageOfPublic := v13RealLinearMessageOfPublic i₀
  witnessReadout := v13RealLinearCNFReadout i₀
  target := fun omega => v13RealLinearCNFReadout i₀ omega.assignment
  worldWitnessValid := by
    intro omega
    exact omega.sat
  readout_eq_message_of_valid := by
    intro Y W hW
    exact v13RealLinearCNFReadout_eq_publicMessage_of_valid i₀ hW
  target_eq_message := by
    intro omega
    exact v13RealLinearCNFReadout_eq_publicMessage_of_valid i₀ omega.sat

/-- Structural `singleMessage` for the real linear CNF/SAT spine. -/
theorem v13RealLinearCNFSingleMessageSATSpine_singleMessage {m : Nat}
    (i₀ : Fin m) :
    ∀ w0 w1 : V13RealLinearCNFWorld m,
      w0.publicInput = w1.publicInput →
        v13RealLinearCNFReadout i₀ w0.assignment =
          v13RealLinearCNFReadout i₀ w1.assignment :=
  (v13RealLinearCNFSingleMessageSATSpine i₀).singleMessage

/-- The concrete real linear CNF instantiated in the manuscript CNF readout
interface. -/
def v13RealLinearCNFReadoutData {m : Nat} (i₀ : Fin m) :
    ManuscriptCNFReadoutData
      (V13RealLinearPublic m)
      (fun _Y => V13RealLinearCNFVar m)
      (fun _Y => V13RealLinearCNFWitness m)
      Bool where
  support := fun _Y => True
  formula := v13RealLinearCNFFormula
  validWitness := v13RealLinearCNFVerifier
  extract := fun _Y α => α
  witnessMessage := fun _Y W => v13RealLinearCNFReadout i₀ W
  projection := fun _Y α => v13RealLinearCNFReadout i₀ α
  cnfSound := by
    intro Y α hα
    exact hα
  projection_eq_witnessMessage := by
    intro Y α hα
    rfl

/-- The real linear CNF readout data has the semantic single-message promise. -/
theorem v13RealLinearCNFReadoutData_singleMessagePromise {m : Nat}
    (i₀ : Fin m) :
    (v13RealLinearCNFReadoutData i₀).SingleMessagePromise := by
  intro Y W W' _hY hW hW'
  calc
    v13RealLinearCNFReadout i₀ W =
        v13RealLinearMessageOfPublic i₀ Y :=
      v13RealLinearCNFReadout_eq_publicMessage_of_valid i₀ hW
    _ = v13RealLinearCNFReadout i₀ W' :=
      (v13RealLinearCNFReadout_eq_publicMessage_of_valid i₀ hW').symm

/-- Every supported real linear public instance has a satisfying CNF
assignment. -/
theorem v13RealLinearCNFReadoutData_supportedSatisfiable {m : Nat}
    (i₀ : Fin m) :
    (v13RealLinearCNFReadoutData i₀).SupportedCNFSatisfiable := by
  intro Y _hY
  exact
    ⟨v13RealLinearCNFDecodedAssignment Y,
      v13RealLinearCNFFormula_satisfied_decodedAssignment Y⟩

/-- Every verifier-valid semantic witness for the real linear CNF readout data
is represented by the same satisfying CNF assignment, because extraction is
the identity map from assignments. -/
theorem v13RealLinearCNFReadoutData_cnfExtractionComplete {m : Nat}
    (i₀ : Fin m) :
    (v13RealLinearCNFReadoutData i₀).CNFExtractionComplete := by
  intro Y W _hY hW
  exact ⟨W, hW, rfl⟩

/-- The arbitrary-output SAT-search readout obligation holds for the concrete
real linear CNF because every satisfying assignment has the same selected
witness-coordinate readout. -/
theorem
    v13RealLinearCNFReadoutData_supportedArbitraryOutputSATSearchCorrect
    {m : Nat} (i₀ : Fin m) :
    (v13RealLinearCNFReadoutData i₀).SupportedArbitraryOutputSATSearchCorrect := by
  exact
    (v13RealLinearCNFReadoutData i₀)
      |>.supportedArbitraryOutputSATSearchCorrect_of_singleMessagePromise
        (v13RealLinearCNFReadoutData_singleMessagePromise i₀)
        (v13RealLinearCNFReadoutData_supportedSatisfiable i₀)

/-! ## Gauge-buffered real linear CNF -/

/-- Gauge-buffered real linear CNF variables: `some j` is a locked witness
coordinate, and `none` is one free hidden gauge coordinate. -/
abbrev V13RealLinearGaugeCNFVar (m : Nat) :=
  Option (Fin m)

/-- Gauge-buffered real linear CNF witnesses are assignments to locked witness
coordinates plus one free hidden gauge coordinate. -/
abbrev V13RealLinearGaugeCNFWitness (m : Nat) :=
  ConcreteCNF.Assignment (V13RealLinearGaugeCNFVar m)

/-- The gauge-buffered CNF formula locks the real witness coordinates exactly
as before, and deliberately leaves the hidden gauge coordinate unconstrained. -/
def v13RealLinearGaugeCNFFormula {m : Nat}
    (Y : V13RealLinearPublic m) :
    ConcreteCNF.Formula (V13RealLinearGaugeCNFVar m) :=
  List.ofFn fun j : Fin m =>
    ConcreteCNF.unitClause (some j) (v13RealLinearCNFDecodedAssignment Y j)

/-- Canonical satisfying gauge-buffered assignment with an arbitrary hidden
gauge bit. -/
def v13RealLinearGaugeCNFAssignment {m : Nat}
    (Y : V13RealLinearPublic m) (gauge : Bool) :
    V13RealLinearGaugeCNFWitness m
  | some j => v13RealLinearCNFDecodedAssignment Y j
  | none => gauge

/-- Semantic verifier for the gauge-buffered real linear CNF. -/
def v13RealLinearGaugeCNFVerifier {m : Nat}
    (Y : V13RealLinearPublic m)
    (W : V13RealLinearGaugeCNFWitness m) : Prop :=
  ConcreteCNF.IsSatFormula (v13RealLinearGaugeCNFFormula Y) W

/-- Fixed readout for the gauge-buffered CNF reads the selected locked witness
coordinate, not the free hidden gauge coordinate. -/
def v13RealLinearGaugeCNFReadout {m : Nat}
    (i₀ : Fin m) (W : V13RealLinearGaugeCNFWitness m) : Bool :=
  W (some i₀)

/-- Read the free hidden gauge coordinate. -/
def v13RealLinearGaugeCNFHiddenGauge {m : Nat}
    (W : V13RealLinearGaugeCNFWitness m) : Bool :=
  W none

/-- The canonical gauge-buffered assignment satisfies the CNF for either
hidden gauge bit. -/
theorem v13RealLinearGaugeCNFFormula_satisfied_assignment {m : Nat}
    (Y : V13RealLinearPublic m) (gauge : Bool) :
    v13RealLinearGaugeCNFVerifier Y
      (v13RealLinearGaugeCNFAssignment Y gauge) := by
  intro clause hclause
  rcases List.mem_ofFn.mp hclause with ⟨j, rfl⟩
  exact
    (ConcreteCNF.isSatClause_unitClause_iff
      (v13RealLinearGaugeCNFAssignment Y gauge)
      (some j)
      (v13RealLinearCNFDecodedAssignment Y j)).mpr rfl

/-- Every satisfying gauge-buffered assignment agrees with the full public
decoder on every locked witness coordinate. -/
theorem v13RealLinearGaugeCNFFormula_forces_decodedBit {m : Nat}
    {Y : V13RealLinearPublic m}
    {W : V13RealLinearGaugeCNFWitness m}
    (hW : v13RealLinearGaugeCNFVerifier Y W)
    (j : Fin m) :
    W (some j) = v13RealLinearCNFDecodedAssignment Y j := by
  have hclause :
      ConcreteCNF.unitClause
          (some j) (v13RealLinearCNFDecodedAssignment Y j) ∈
        v13RealLinearGaugeCNFFormula Y := by
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  exact
    (ConcreteCNF.isSatClause_unitClause_iff
      W (some j) (v13RealLinearCNFDecodedAssignment Y j)).mp
      (hW _ hclause)

/-- Satisfaction of the gauge-buffered real linear CNF is exactly agreement
with the decoded public assignment on all locked witness coordinates. -/
theorem v13RealLinearGaugeCNFFormula_sat_iff_lockedAssignment {m : Nat}
    {Y : V13RealLinearPublic m}
    {W : V13RealLinearGaugeCNFWitness m} :
    v13RealLinearGaugeCNFVerifier Y W ↔
      ∀ j : Fin m, W (some j) = v13RealLinearCNFDecodedAssignment Y j := by
  constructor
  · intro hW j
    exact v13RealLinearGaugeCNFFormula_forces_decodedBit hW j
  · intro hEq clause hclause
    rcases List.mem_ofFn.mp hclause with ⟨j, rfl⟩
    exact
      (ConcreteCNF.isSatClause_unitClause_iff
        W (some j) (v13RealLinearCNFDecodedAssignment Y j)).mpr
        (hEq j)

/-- Executable verifier for the gauge-buffered real linear CNF: check the
locked witness coordinates and ignore the free hidden gauge coordinate. -/
def v13RealLinearGaugeCNFVerifierDecision {m : Nat}
    (Y : V13RealLinearPublic m)
    (W : V13RealLinearGaugeCNFWitness m) : Bool :=
  decide (∀ j : Fin m, W (some j) = v13RealLinearCNFDecodedAssignment Y j)

/-- The executable gauge-buffered verifier decides the semantic CNF verifier. -/
theorem v13RealLinearGaugeCNFVerifierDecision_correct {m : Nat}
    {Y : V13RealLinearPublic m}
    {W : V13RealLinearGaugeCNFWitness m} :
    v13RealLinearGaugeCNFVerifierDecision Y W = true ↔
      v13RealLinearGaugeCNFVerifier Y W := by
  rw [v13RealLinearGaugeCNFVerifierDecision, decide_eq_true_iff]
  exact
    (v13RealLinearGaugeCNFFormula_sat_iff_lockedAssignment
      (Y := Y) (W := W)).symm

/-- Every verifier-valid gauge-buffered assignment reads the fixed public
message. -/
theorem v13RealLinearGaugeCNFReadout_eq_publicMessage_of_valid
    {m : Nat} (i₀ : Fin m) {Y : V13RealLinearPublic m}
    {W : V13RealLinearGaugeCNFWitness m}
    (hW : v13RealLinearGaugeCNFVerifier Y W) :
    v13RealLinearGaugeCNFReadout i₀ W =
      v13RealLinearMessageOfPublic i₀ Y := by
  exact v13RealLinearGaugeCNFFormula_forces_decodedBit hW i₀

/-- Public formula-syntax tag for the gauge-buffered CNF: whether the
concrete CNF contains the positive unit clause for the selected locked target
coordinate. -/
def v13RealLinearGaugeCNFFormulaPositiveTargetTag {m : Nat}
    (i₀ : Fin m)
    (formula : ConcreteCNF.Formula (V13RealLinearGaugeCNFVar m)) : Bool :=
  decide (ConcreteCNF.unitClause (some i₀) true ∈ formula)

/-- In the gauge-buffered CNF, the public target-unit tag is still exactly the
fixed public message.  The extra hidden gauge coordinate does not remove the
formula-syntax leak. -/
theorem v13RealLinearGaugeCNFFormulaPositiveTargetTag_eq_publicMessage
    {m : Nat} (i₀ : Fin m) (Y : V13RealLinearPublic m) :
    v13RealLinearGaugeCNFFormulaPositiveTargetTag i₀
        (v13RealLinearGaugeCNFFormula Y) =
      v13RealLinearMessageOfPublic i₀ Y := by
  by_cases hmsg : v13RealLinearMessageOfPublic i₀ Y = true
  · have hmem :
        ConcreteCNF.unitClause (some i₀) true ∈
          v13RealLinearGaugeCNFFormula Y := by
      refine List.mem_ofFn.mpr ⟨i₀, ?_⟩
      simp [v13RealLinearCNFDecodedAssignment, hmsg]
    simp [v13RealLinearGaugeCNFFormulaPositiveTargetTag, hmem, hmsg]
  · have hfalse : v13RealLinearMessageOfPublic i₀ Y = false :=
      Bool.eq_false_iff.mpr hmsg
    have hnot :
        ConcreteCNF.unitClause (some i₀) true ∉
          v13RealLinearGaugeCNFFormula Y := by
      intro hmem
      rcases List.mem_ofFn.mp hmem with ⟨j, hEq⟩
      have hparts := ConcreteCNF.unitClause_eq_unitClause_iff.mp hEq
      have hj : j = i₀ := Option.some.inj hparts.1
      have hval : v13RealLinearCNFDecodedAssignment Y j = true := hparts.2
      subst i₀
      simp [v13RealLinearCNFDecodedAssignment, hfalse] at hval
    simp [v13RealLinearGaugeCNFFormulaPositiveTargetTag, hnot, hfalse]

/-- Formula-syntax-only message determination for the gauge-buffered real
linear CNF. -/
theorem v13RealLinearGaugeCNFFormula_publicSyntaxDeterminesMessage
    {m : Nat} (i₀ : Fin m) :
    ∃ f : ConcreteCNF.Formula (V13RealLinearGaugeCNFVar m) -> Bool,
      ∀ Y : V13RealLinearPublic m,
        v13RealLinearMessageOfPublic i₀ Y =
          f (v13RealLinearGaugeCNFFormula Y) := by
  exact
    ⟨v13RealLinearGaugeCNFFormulaPositiveTargetTag i₀,
      fun Y =>
        (v13RealLinearGaugeCNFFormulaPositiveTargetTag_eq_publicMessage
          i₀ Y).symm⟩

/-- No-public-target-tags shape for the full gauge-buffered CNF formula syntax
viewed as the public skeleton. -/
def V13RealLinearGaugeCNFFormulaNoPublicTargetTags {m : Nat}
    (i₀ : Fin m) : Prop :=
  ¬ ∃ f : ConcreteCNF.Formula (V13RealLinearGaugeCNFVar m) -> Bool,
      ∀ Y : V13RealLinearPublic m,
        v13RealLinearMessageOfPublic i₀ Y =
          f (v13RealLinearGaugeCNFFormula Y)

/-- Named obstruction: the gauge-buffered CNF still exposes the target message
through the public target-coordinate unit clause when the full formula syntax
is used as the public skeleton.  The transferred `noPublicTargetTags` theorem
therefore has to use the no-target-rows neutral skeleton instead. -/
theorem v13RealLinearGaugeCNFFormula_noPublicTargetTags_obstruction
    {m : Nat} (i₀ : Fin m) :
    ¬ V13RealLinearGaugeCNFFormulaNoPublicTargetTags i₀ := by
  intro hNoTags
  exact hNoTags
    (v13RealLinearGaugeCNFFormula_publicSyntaxDeterminesMessage i₀)

/-- No-public-readout-tags shape for verifier-valid gauge-CNF witnesses when
the full gauge-buffered formula syntax is viewed as public. -/
def V13RealLinearGaugeCNFFormulaNoPublicReadoutTags {m : Nat}
    (i₀ : Fin m) : Prop :=
  ¬ ∃ f : ConcreteCNF.Formula (V13RealLinearGaugeCNFVar m) -> Bool,
      ∀ {Y : V13RealLinearPublic m}
        {W : V13RealLinearGaugeCNFWitness m},
        v13RealLinearGaugeCNFVerifier Y W →
          v13RealLinearGaugeCNFReadout i₀ W =
            f (v13RealLinearGaugeCNFFormula Y)

/-- The full gauge-buffered formula syntax determines the readout of every
verifier-valid gauge-CNF witness through the target-coordinate unit tag. -/
theorem v13RealLinearGaugeCNFFormula_publicSyntaxDeterminesReadout
    {m : Nat} (i₀ : Fin m) :
    ∃ f : ConcreteCNF.Formula (V13RealLinearGaugeCNFVar m) -> Bool,
      ∀ {Y : V13RealLinearPublic m}
        {W : V13RealLinearGaugeCNFWitness m},
        v13RealLinearGaugeCNFVerifier Y W →
          v13RealLinearGaugeCNFReadout i₀ W =
            f (v13RealLinearGaugeCNFFormula Y) := by
  refine ⟨v13RealLinearGaugeCNFFormulaPositiveTargetTag i₀, ?_⟩
  intro Y W hW
  calc
    v13RealLinearGaugeCNFReadout i₀ W =
        v13RealLinearMessageOfPublic i₀ Y :=
      v13RealLinearGaugeCNFReadout_eq_publicMessage_of_valid i₀ hW
    _ =
        v13RealLinearGaugeCNFFormulaPositiveTargetTag i₀
          (v13RealLinearGaugeCNFFormula Y) :=
      (v13RealLinearGaugeCNFFormulaPositiveTargetTag_eq_publicMessage
        i₀ Y).symm

/-- Named gauge-CNF readout obstruction: every verifier-valid readout is
fixed, but the fixing is visible in the full public formula syntax through
the target-coordinate unit clause. -/
theorem v13RealLinearGaugeCNFFormula_noPublicReadoutTags_obstruction
    {m : Nat} (i₀ : Fin m) :
    ¬ V13RealLinearGaugeCNFFormulaNoPublicReadoutTags i₀ := by
  intro hNoTags
  exact hNoTags
    (v13RealLinearGaugeCNFFormula_publicSyntaxDeterminesReadout i₀)

/-- Flip the free hidden gauge coordinate when `gamma = true`; leave every
locked witness coordinate unchanged. -/
def v13RealLinearGaugeCNFGaugeAction {m : Nat}
    (gamma : Bool) (W : V13RealLinearGaugeCNFWitness m) :
    V13RealLinearGaugeCNFWitness m
  | some j => W (some j)
  | none => if gamma then !W none else W none

@[simp] theorem v13RealLinearGaugeCNFGaugeAction_locked {m : Nat}
    (gamma : Bool) (W : V13RealLinearGaugeCNFWitness m) (j : Fin m) :
    v13RealLinearGaugeCNFGaugeAction gamma W (some j) = W (some j) :=
  rfl

@[simp] theorem v13RealLinearGaugeCNFGaugeAction_false {m : Nat}
    (W : V13RealLinearGaugeCNFWitness m) :
    v13RealLinearGaugeCNFGaugeAction false W = W := by
  funext v
  cases v with
  | some j => rfl
  | none => rfl

/-- Boolean hidden-gauge actions compose by xor on the free hidden
coordinate. -/
@[simp] theorem v13RealLinearGaugeCNFGaugeAction_xor {m : Nat}
    (gamma delta : Bool) (W : V13RealLinearGaugeCNFWitness m) :
    v13RealLinearGaugeCNFGaugeAction gamma
        (v13RealLinearGaugeCNFGaugeAction delta W) =
      v13RealLinearGaugeCNFGaugeAction (gamma ^^ delta) W := by
  funext v
  cases v with
  | some j => rfl
  | none =>
      cases gamma <;> cases delta <;>
        simp [v13RealLinearGaugeCNFGaugeAction]

/-- The hidden-gauge coordinate transforms by xor under the Boolean
hidden-gauge action. -/
@[simp] theorem v13RealLinearGaugeCNFGaugeAction_hiddenGauge {m : Nat}
    (gamma : Bool) (W : V13RealLinearGaugeCNFWitness m) :
    v13RealLinearGaugeCNFHiddenGauge
        (v13RealLinearGaugeCNFGaugeAction gamma W) =
      (gamma ^^ v13RealLinearGaugeCNFHiddenGauge W) := by
  cases gamma <;>
    simp [v13RealLinearGaugeCNFHiddenGauge,
      v13RealLinearGaugeCNFGaugeAction]

/-- The hidden gauge action preserves verifier validity because the formula
does not mention the hidden gauge coordinate. -/
theorem v13RealLinearGaugeCNFGaugeAction_preserves_verifier {m : Nat}
    (gamma : Bool) {Y : V13RealLinearPublic m}
    {W : V13RealLinearGaugeCNFWitness m}
    (hW : v13RealLinearGaugeCNFVerifier Y W) :
    v13RealLinearGaugeCNFVerifier Y
      (v13RealLinearGaugeCNFGaugeAction gamma W) := by
  intro clause hclause
  rcases List.mem_ofFn.mp hclause with ⟨j, rfl⟩
  have hbit := v13RealLinearGaugeCNFFormula_forces_decodedBit hW j
  exact
    (ConcreteCNF.isSatClause_unitClause_iff
      (v13RealLinearGaugeCNFGaugeAction gamma W)
      (some j)
      (v13RealLinearCNFDecodedAssignment Y j)).mpr hbit

/-- The hidden gauge action preserves the message readout. -/
theorem v13RealLinearGaugeCNFGaugeAction_preserves_readout {m : Nat}
    (gamma : Bool) (i₀ : Fin m) (W : V13RealLinearGaugeCNFWitness m) :
    v13RealLinearGaugeCNFReadout i₀
        (v13RealLinearGaugeCNFGaugeAction gamma W) =
      v13RealLinearGaugeCNFReadout i₀ W :=
  rfl

/-- The hidden gauge action is nontrivial on satisfying assignments for every
public instance. -/
theorem v13RealLinearGaugeCNFGaugeAction_nontrivial {m : Nat}
    (Y : V13RealLinearPublic m) :
    ∃ W : V13RealLinearGaugeCNFWitness m,
      v13RealLinearGaugeCNFVerifier Y W ∧
        v13RealLinearGaugeCNFGaugeAction true W ≠ W := by
  let W := v13RealLinearGaugeCNFAssignment Y false
  refine
    ⟨W, v13RealLinearGaugeCNFFormula_satisfied_assignment Y false, ?_⟩
  intro hfixed
  have hcoord := congrFun hfixed none
  simp [W, v13RealLinearGaugeCNFGaugeAction,
    v13RealLinearGaugeCNFAssignment] at hcoord

/-- A SAT world for the gauge-buffered real linear CNF ensemble. -/
structure V13RealLinearGaugeCNFWorld (m : Nat) where
  publicInput : V13RealLinearPublic m
  assignment : V13RealLinearGaugeCNFWitness m
  sat : v13RealLinearGaugeCNFVerifier publicInput assignment

/-- The gauge-buffered real linear CNF as a concrete single-message SAT
spine. -/
def v13RealLinearGaugeCNFSingleMessageSATSpine {m : Nat} (i₀ : Fin m) :
    RealSingleMessageSATSpine
      (V13RealLinearGaugeCNFWorld m)
      (V13RealLinearPublic m)
      (V13RealLinearGaugeCNFWitness m) where
  publicInput := fun omega => omega.publicInput
  witnessOfWorld := fun omega => omega.assignment
  verifier := v13RealLinearGaugeCNFVerifier
  messageOfPublic := v13RealLinearMessageOfPublic i₀
  witnessReadout := v13RealLinearGaugeCNFReadout i₀
  target := fun omega => v13RealLinearGaugeCNFReadout i₀ omega.assignment
  worldWitnessValid := by
    intro omega
    exact omega.sat
  readout_eq_message_of_valid := by
    intro Y W hW
    exact v13RealLinearGaugeCNFReadout_eq_publicMessage_of_valid i₀ hW
  target_eq_message := by
    intro omega
    exact v13RealLinearGaugeCNFReadout_eq_publicMessage_of_valid i₀ omega.sat

/-- Structural `singleMessage` for the gauge-buffered real linear CNF/SAT
spine. -/
theorem v13RealLinearGaugeCNFSingleMessageSATSpine_singleMessage
    {m : Nat} (i₀ : Fin m) :
    ∀ w0 w1 : V13RealLinearGaugeCNFWorld m,
      w0.publicInput = w1.publicInput →
        v13RealLinearGaugeCNFReadout i₀ w0.assignment =
          v13RealLinearGaugeCNFReadout i₀ w1.assignment :=
  (v13RealLinearGaugeCNFSingleMessageSATSpine i₀).singleMessage

/-- Gauge-buffered real linear CNF instantiated in the manuscript CNF readout
interface.  The extra hidden gauge variable is not locked by the public
instance, while the selected message coordinate is forced for every satisfying
witness. -/
def v13RealLinearGaugeCNFReadoutData {m : Nat} (i₀ : Fin m) :
    ManuscriptCNFReadoutData
      (V13RealLinearPublic m)
      (fun _Y => V13RealLinearGaugeCNFVar m)
      (fun _Y => V13RealLinearGaugeCNFWitness m)
      Bool where
  support := fun _Y => True
  formula := v13RealLinearGaugeCNFFormula
  validWitness := v13RealLinearGaugeCNFVerifier
  extract := fun _Y α => α
  witnessMessage := fun _Y W => v13RealLinearGaugeCNFReadout i₀ W
  projection := fun _Y α => v13RealLinearGaugeCNFReadout i₀ α
  cnfSound := by
    intro Y α hα
    exact hα
  projection_eq_witnessMessage := by
    intro Y α hα
    rfl

/-- The gauge-buffered real linear CNF readout data has the semantic
single-message promise: hidden gauge choices may vary, but valid witnesses
agree on the selected public message bit. -/
theorem v13RealLinearGaugeCNFReadoutData_singleMessagePromise
    {m : Nat} (i₀ : Fin m) :
    (v13RealLinearGaugeCNFReadoutData i₀).SingleMessagePromise := by
  intro Y W W' _hY hW hW'
  calc
    v13RealLinearGaugeCNFReadout i₀ W =
        v13RealLinearMessageOfPublic i₀ Y :=
      v13RealLinearGaugeCNFReadout_eq_publicMessage_of_valid i₀ hW
    _ = v13RealLinearGaugeCNFReadout i₀ W' :=
      (v13RealLinearGaugeCNFReadout_eq_publicMessage_of_valid
        i₀ hW').symm

/-- Every supported gauge-buffered real linear public instance has satisfying
CNF witnesses, one for each hidden-gauge choice. -/
theorem v13RealLinearGaugeCNFReadoutData_supportedSatisfiable
    {m : Nat} (i₀ : Fin m) :
    (v13RealLinearGaugeCNFReadoutData i₀).SupportedCNFSatisfiable := by
  intro Y _hY
  exact
    ⟨v13RealLinearGaugeCNFAssignment Y false,
      v13RealLinearGaugeCNFFormula_satisfied_assignment Y false⟩

/-- Every verifier-valid semantic witness for the gauge-buffered real linear
CNF readout data is represented by the same satisfying CNF assignment, because
extraction is the identity map. -/
theorem v13RealLinearGaugeCNFReadoutData_cnfExtractionComplete
    {m : Nat} (i₀ : Fin m) :
    (v13RealLinearGaugeCNFReadoutData i₀).CNFExtractionComplete := by
  intro Y W _hY hW
  exact ⟨W, hW, rfl⟩

/-- Any satisfying SAT-search output for the gauge-buffered CNF reads the
fixed public message coordinate. -/
theorem v13RealLinearGaugeCNFReadoutData_projection_eq_publicMessage
    {m : Nat} (i₀ : Fin m) {Y : V13RealLinearPublic m}
    (_hY : (v13RealLinearGaugeCNFReadoutData i₀).support Y)
    {W : V13RealLinearGaugeCNFWitness m}
    (hW :
      ConcreteCNF.IsSatFormula
        ((v13RealLinearGaugeCNFReadoutData i₀).formula Y) W) :
    (v13RealLinearGaugeCNFReadoutData i₀).projection Y W =
      v13RealLinearMessageOfPublic i₀ Y := by
  exact v13RealLinearGaugeCNFReadout_eq_publicMessage_of_valid i₀ hW

/-- The arbitrary-output SAT-search readout obligation holds for the
gauge-buffered CNF: the search may return either hidden-gauge choice, but the
message coordinate is fixed. -/
theorem
    v13RealLinearGaugeCNFReadoutData_supportedArbitraryOutputSATSearchCorrect
    {m : Nat} (i₀ : Fin m) :
    (v13RealLinearGaugeCNFReadoutData i₀)
      |>.SupportedArbitraryOutputSATSearchCorrect := by
  exact
    (v13RealLinearGaugeCNFReadoutData i₀)
      |>.supportedArbitraryOutputSATSearchCorrect_of_singleMessagePromise
        (v13RealLinearGaugeCNFReadoutData_singleMessagePromise i₀)
        (v13RealLinearGaugeCNFReadoutData_supportedSatisfiable i₀)

/-! ## Concrete small real-linear gauge-CNF instance -/

/-- The selected message coordinate in the concrete two-coordinate real-linear
gauge-CNF instance. -/
def v13RealLinearSmallGaugeCNFMessageIndex : Fin 2 :=
  0

/-- The spare locked coordinate in the concrete two-coordinate real-linear
gauge-CNF instance. -/
def v13RealLinearSmallGaugeCNFSpareIndex : Fin 2 :=
  1

/-- Two-coordinate public right-hand side: the selected coordinate stores the
message bit and the spare coordinate is fixed to zero. -/
def v13RealLinearSmallGaugeCNFRhs (msg : Bool) : F2Vec 2 :=
  fun j =>
    if j = v13RealLinearSmallGaugeCNFMessageIndex then
      if msg then (1 : ZMod 2) else 0
    else
      0

/-- Concrete public instance in the real linear family: identity map with the
chosen two-coordinate right-hand side. -/
def v13RealLinearSmallGaugeCNFPublic (msg : Bool) :
    V13RealLinearPublic 2 where
  A := v13RealLinearIdentity 2
  b := v13RealLinearSmallGaugeCNFRhs msg

/-- The real public decoder reads back the selected message bit of the small
instance. -/
theorem v13RealLinearSmallGaugeCNFPublic_message
    (msg : Bool) :
    v13RealLinearMessageOfPublic
      v13RealLinearSmallGaugeCNFMessageIndex
      (v13RealLinearSmallGaugeCNFPublic msg) = msg := by
  cases msg <;>
    simp [v13RealLinearMessageOfPublic, v13RealLinearBit,
      v13RealLinearSmallGaugeCNFPublic, v13RealLinearSmallGaugeCNFRhs,
      v13RealLinearSmallGaugeCNFMessageIndex, v13RealLinearIdentity]

/-- Variables of the concrete small gauge-CNF instance: two locked coordinates
plus the free hidden gauge coordinate `none`. -/
abbrev V13RealLinearSmallGaugeCNFVar :=
  V13RealLinearGaugeCNFVar 2

/-- Witness assignments for the concrete small gauge-CNF instance. -/
abbrev V13RealLinearSmallGaugeCNFWitness :=
  V13RealLinearGaugeCNFWitness 2

/-- The concrete two-clause CNF: lock the selected coordinate to `msg`, lock
the spare coordinate to `false`, and leave `none` as hidden gauge state. -/
def v13RealLinearSmallGaugeCNFFormula
    (msg : Bool) : ConcreteCNF.Formula V13RealLinearSmallGaugeCNFVar :=
  [ConcreteCNF.unitClause
      (some v13RealLinearSmallGaugeCNFMessageIndex) msg,
    ConcreteCNF.unitClause
      (some v13RealLinearSmallGaugeCNFSpareIndex) false]

/-- The explicit two-clause formula is exactly the generic real-linear
gauge-CNF formula at the corresponding concrete public instance. -/
theorem v13RealLinearSmallGaugeCNFFormula_eq_realGaugeCNFFormula
    (msg : Bool) :
    v13RealLinearSmallGaugeCNFFormula msg =
      v13RealLinearGaugeCNFFormula
        (v13RealLinearSmallGaugeCNFPublic msg) := by
  cases msg <;>
    simp [v13RealLinearSmallGaugeCNFFormula,
      v13RealLinearGaugeCNFFormula, v13RealLinearCNFDecodedAssignment,
      v13RealLinearMessageOfPublic, v13RealLinearBit,
      v13RealLinearSmallGaugeCNFPublic, v13RealLinearSmallGaugeCNFRhs,
      v13RealLinearSmallGaugeCNFMessageIndex,
      v13RealLinearSmallGaugeCNFSpareIndex, v13RealLinearIdentity]

/-- Public message readout `M(Y)` for the explicit small instance. -/
def v13RealLinearSmallGaugeCNFMessage (msg : Bool) : Bool :=
  msg

/-- Public formula-syntax tag for the explicit small CNF: whether the public
formula contains the positive unit clause for the locked message coordinate. -/
def v13RealLinearSmallGaugeCNFFormulaPositiveTargetTag
    (formula : ConcreteCNF.Formula V13RealLinearSmallGaugeCNFVar) : Bool :=
  decide
    (ConcreteCNF.unitClause
        (some v13RealLinearSmallGaugeCNFMessageIndex) true ∈ formula)

/-- In the explicit small CNF, the public formula-syntax target tag is exactly
the message bit. -/
theorem v13RealLinearSmallGaugeCNFFormulaPositiveTargetTag_eq_message
    (msg : Bool) :
    v13RealLinearSmallGaugeCNFFormulaPositiveTargetTag
        (v13RealLinearSmallGaugeCNFFormula msg) =
      msg := by
  cases msg <;>
    simp [v13RealLinearSmallGaugeCNFFormulaPositiveTargetTag,
      v13RealLinearSmallGaugeCNFFormula,
      v13RealLinearSmallGaugeCNFMessageIndex,
      v13RealLinearSmallGaugeCNFSpareIndex,
      ConcreteCNF.unitClause, ConcreteCNF.unitLiteral]

/-- Formula-syntax-only message determination for the explicit small
gauge-CNF. -/
theorem v13RealLinearSmallGaugeCNFFormula_publicSyntaxDeterminesMessage :
    ∃ f : ConcreteCNF.Formula V13RealLinearSmallGaugeCNFVar -> Bool,
      ∀ msg : Bool,
        v13RealLinearSmallGaugeCNFMessage msg =
          f (v13RealLinearSmallGaugeCNFFormula msg) := by
  exact
    ⟨v13RealLinearSmallGaugeCNFFormulaPositiveTargetTag,
      fun msg =>
        (v13RealLinearSmallGaugeCNFFormulaPositiveTargetTag_eq_message
          msg).symm⟩

/-- No-public-target-tags shape for the explicit small CNF when the full
public formula syntax is taken as the public skeleton. -/
def V13RealLinearSmallGaugeCNFFormulaNoPublicTargetTags : Prop :=
  ¬ ∃ f : ConcreteCNF.Formula V13RealLinearSmallGaugeCNFVar -> Bool,
      ∀ msg : Bool,
        v13RealLinearSmallGaugeCNFMessage msg =
          f (v13RealLinearSmallGaugeCNFFormula msg)

/-- Named obstruction: the explicit small CNF is single-message and has a
hidden gauge coordinate, but its full public formula syntax still exposes the
message through the target unit clause.  Therefore this concrete syntax cannot
provide `noPublicTargetTags` unless the public skeleton is restricted away from
the target row. -/
theorem v13RealLinearSmallGaugeCNFFormula_noPublicTargetTags_obstruction :
    ¬ V13RealLinearSmallGaugeCNFFormulaNoPublicTargetTags := by
  intro hNoTags
  exact hNoTags
    v13RealLinearSmallGaugeCNFFormula_publicSyntaxDeterminesMessage

/-! ## Concrete small no-target-row CNF instance -/

/-- Public data for the concrete no-target-row CNF: the fixed message bit and
one public non-target row bit.  The formula below contains no unit clause for
the selected target coordinate; the target is forced through row equations. -/
structure V13RealLinearSmallNoTargetRowsCNFPublic where
  msg : Bool
  spare : Bool
  deriving DecidableEq

/-- Variables of the concrete no-target-row CNF: two witness coordinates plus
the free hidden gauge coordinate. -/
abbrev V13RealLinearSmallNoTargetRowsCNFVar :=
  V13RealLinearSmallGaugeCNFVar

/-- Witness assignments for the concrete no-target-row CNF. -/
abbrev V13RealLinearSmallNoTargetRowsCNFWitness :=
  V13RealLinearSmallGaugeCNFWitness

/-- Public message readout `M(Y)` for the no-target-row CNF instance. -/
def v13RealLinearSmallNoTargetRowsCNFMessage
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) : Bool :=
  Y.msg

/-- CNF clauses enforcing `x0 xor x1 = rhs` over the selected message
coordinate `x0` and the public spare coordinate `x1`. -/
def v13RealLinearSmallNoTargetRowsCNFXorClauses
    (rhs : Bool) :
    ConcreteCNF.Formula V13RealLinearSmallNoTargetRowsCNFVar :=
  let x0 := some v13RealLinearSmallGaugeCNFMessageIndex
  let x1 := some v13RealLinearSmallGaugeCNFSpareIndex
  if rhs then
    [[ConcreteCNF.Literal.pos x0, ConcreteCNF.Literal.pos x1],
      [ConcreteCNF.Literal.neg x0, ConcreteCNF.Literal.neg x1]]
  else
    [[ConcreteCNF.Literal.pos x0, ConcreteCNF.Literal.neg x1],
      [ConcreteCNF.Literal.neg x0, ConcreteCNF.Literal.pos x1]]

/-- Concrete no-target-row CNF.  It publicly fixes the non-target spare
coordinate and includes two row-equation clauses forcing
`x0 xor x1 = msg xor spare`, without publishing a target-coordinate unit
clause. -/
def v13RealLinearSmallNoTargetRowsCNFFormula
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    ConcreteCNF.Formula V13RealLinearSmallNoTargetRowsCNFVar :=
  [ConcreteCNF.unitClause
    (some v13RealLinearSmallGaugeCNFSpareIndex) Y.spare] ++
    v13RealLinearSmallNoTargetRowsCNFXorClauses
      (Bool.xor Y.msg Y.spare)

/-- The concrete row-equation formula contains no unit clause for the target
coordinate. -/
theorem v13RealLinearSmallNoTargetRowsCNFFormula_no_target_unit
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    ConcreteCNF.unitClause
        (some v13RealLinearSmallGaugeCNFMessageIndex) true ∉
      v13RealLinearSmallNoTargetRowsCNFFormula Y ∧
    ConcreteCNF.unitClause
        (some v13RealLinearSmallGaugeCNFMessageIndex) false ∉
      v13RealLinearSmallNoTargetRowsCNFFormula Y := by
  cases Y with
  | mk msg spare =>
      cases msg <;> cases spare <;>
        simp [v13RealLinearSmallNoTargetRowsCNFFormula,
          v13RealLinearSmallNoTargetRowsCNFXorClauses,
          v13RealLinearSmallGaugeCNFMessageIndex,
          v13RealLinearSmallGaugeCNFSpareIndex,
          ConcreteCNF.unitClause, ConcreteCNF.unitLiteral]

/-- Public formula-syntax tag for the concrete no-target-row CNF: whether the
formula contains the positive unit clause for the public spare coordinate. -/
def v13RealLinearSmallNoTargetRowsCNFFormulaSpareTag
    (formula : ConcreteCNF.Formula V13RealLinearSmallNoTargetRowsCNFVar) :
    Bool :=
  decide
    (ConcreteCNF.unitClause
      (some v13RealLinearSmallGaugeCNFSpareIndex) true ∈ formula)

/-- The spare-coordinate formula tag recovers the public spare bit. -/
theorem v13RealLinearSmallNoTargetRowsCNFFormulaSpareTag_eq_spare
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    v13RealLinearSmallNoTargetRowsCNFFormulaSpareTag
        (v13RealLinearSmallNoTargetRowsCNFFormula Y) =
      Y.spare := by
  cases Y with
  | mk msg spare =>
      cases msg <;> cases spare <;>
        simp [v13RealLinearSmallNoTargetRowsCNFFormulaSpareTag,
          v13RealLinearSmallNoTargetRowsCNFFormula,
          v13RealLinearSmallNoTargetRowsCNFXorClauses,
          v13RealLinearSmallGaugeCNFMessageIndex,
          v13RealLinearSmallGaugeCNFSpareIndex,
          ConcreteCNF.unitClause, ConcreteCNF.unitLiteral]

/-- Public formula-syntax tag for the concrete no-target-row CNF: whether the
formula contains the positive-positive xor clause, which is exactly the
`x0 xor x1 = true` row-equation branch. -/
def v13RealLinearSmallNoTargetRowsCNFFormulaXorTag
    (formula : ConcreteCNF.Formula V13RealLinearSmallNoTargetRowsCNFVar) :
    Bool :=
  let x0 := some v13RealLinearSmallGaugeCNFMessageIndex
  let x1 := some v13RealLinearSmallGaugeCNFSpareIndex
  decide ([ConcreteCNF.Literal.pos x0, ConcreteCNF.Literal.pos x1] ∈ formula)

/-- The xor-branch formula tag recovers the public row-equation right-hand
side `msg xor spare`. -/
theorem v13RealLinearSmallNoTargetRowsCNFFormulaXorTag_eq_rhs
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    v13RealLinearSmallNoTargetRowsCNFFormulaXorTag
        (v13RealLinearSmallNoTargetRowsCNFFormula Y) =
      Bool.xor Y.msg Y.spare := by
  cases Y with
  | mk msg spare =>
      cases msg <;> cases spare <;>
        simp [v13RealLinearSmallNoTargetRowsCNFFormulaXorTag,
          v13RealLinearSmallNoTargetRowsCNFFormula,
          v13RealLinearSmallNoTargetRowsCNFXorClauses,
          v13RealLinearSmallGaugeCNFMessageIndex,
          v13RealLinearSmallGaugeCNFSpareIndex,
          ConcreteCNF.unitClause, ConcreteCNF.unitLiteral, Bool.xor]

/-- Formula-syntax-only message determination for the concrete no-target-row
CNF: even without a target unit clause, the public spare unit plus the xor
row-equation branch determine the hidden message bit. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFFormula_publicSyntaxDeterminesMessage :
    ∃ f : ConcreteCNF.Formula V13RealLinearSmallNoTargetRowsCNFVar -> Bool,
      ∀ Y : V13RealLinearSmallNoTargetRowsCNFPublic,
        v13RealLinearSmallNoTargetRowsCNFMessage Y =
          f (v13RealLinearSmallNoTargetRowsCNFFormula Y) := by
  refine
    ⟨fun formula =>
      Bool.xor
        (v13RealLinearSmallNoTargetRowsCNFFormulaXorTag formula)
        (v13RealLinearSmallNoTargetRowsCNFFormulaSpareTag formula), ?_⟩
  intro Y
  cases Y with
  | mk msg spare =>
      cases msg <;> cases spare <;>
        simp [v13RealLinearSmallNoTargetRowsCNFMessage,
          v13RealLinearSmallNoTargetRowsCNFFormulaSpareTag_eq_spare,
          v13RealLinearSmallNoTargetRowsCNFFormulaXorTag_eq_rhs,
          Bool.xor]

/-- No-public-target-tags shape for the concrete no-target-row CNF when the
full public formula syntax is taken as the public skeleton. -/
def V13RealLinearSmallNoTargetRowsCNFFormulaNoPublicTargetTags : Prop :=
  ¬ ∃ f : ConcreteCNF.Formula V13RealLinearSmallNoTargetRowsCNFVar -> Bool,
      ∀ Y : V13RealLinearSmallNoTargetRowsCNFPublic,
        v13RealLinearSmallNoTargetRowsCNFMessage Y =
          f (v13RealLinearSmallNoTargetRowsCNFFormula Y)

/-- Named obstruction: removing the target-coordinate unit clause is not
enough to hide the message from full concrete formula syntax.  The spare unit
and xor row-equation branch together determine the message, so this concrete
syntax cannot provide formula-level `noPublicTargetTags` without restricting
the public skeleton. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFFormula_noPublicTargetTags_obstruction :
    ¬ V13RealLinearSmallNoTargetRowsCNFFormulaNoPublicTargetTags := by
  intro hNoTags
  exact hNoTags
    v13RealLinearSmallNoTargetRowsCNFFormula_publicSyntaxDeterminesMessage

/-- Semantic verifier for the concrete no-target-row CNF. -/
def v13RealLinearSmallNoTargetRowsCNFVerifier
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic)
    (W : V13RealLinearSmallNoTargetRowsCNFWitness) : Prop :=
  ConcreteCNF.IsSatFormula
    (v13RealLinearSmallNoTargetRowsCNFFormula Y) W

/-- Executable verifier for the concrete no-target-row CNF. -/
def v13RealLinearSmallNoTargetRowsCNFVerifierDecision
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic)
    (W : V13RealLinearSmallNoTargetRowsCNFWitness) : Bool :=
  decide
    (W (some v13RealLinearSmallGaugeCNFSpareIndex) = Y.spare ∧
      Bool.xor (W (some v13RealLinearSmallGaugeCNFMessageIndex))
          (W (some v13RealLinearSmallGaugeCNFSpareIndex)) =
        Bool.xor Y.msg Y.spare)

/-- The two explicit row-equation clauses are satisfied exactly when the
selected two witness coordinates have the prescribed xor. -/
theorem v13RealLinearSmallNoTargetRowsCNFXorClauses_sat_iff
    {rhs : Bool} {W : V13RealLinearSmallNoTargetRowsCNFWitness} :
    ConcreteCNF.IsSatFormula
        (v13RealLinearSmallNoTargetRowsCNFXorClauses rhs) W ↔
      Bool.xor (W (some v13RealLinearSmallGaugeCNFMessageIndex))
        (W (some v13RealLinearSmallGaugeCNFSpareIndex)) = rhs := by
  cases rhs <;>
    cases hmsg :
      W (some v13RealLinearSmallGaugeCNFMessageIndex) <;>
    cases hspare :
      W (some v13RealLinearSmallGaugeCNFSpareIndex)
  all_goals
    simp [v13RealLinearSmallNoTargetRowsCNFXorClauses,
      v13RealLinearSmallGaugeCNFMessageIndex,
      v13RealLinearSmallGaugeCNFSpareIndex,
      ConcreteCNF.IsSatFormula, ConcreteCNF.IsSatClause,
      ConcreteCNF.Literal.eval, Bool.xor] at hmsg hspare ⊢
    simp [hmsg, hspare]

/-- Satisfaction of the concrete no-target-row CNF is exactly the public
spare-coordinate equation plus the row-equation xor. -/
theorem v13RealLinearSmallNoTargetRowsCNFFormula_sat_iff
    {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
    {W : V13RealLinearSmallNoTargetRowsCNFWitness} :
    v13RealLinearSmallNoTargetRowsCNFVerifier Y W ↔
      W (some v13RealLinearSmallGaugeCNFSpareIndex) = Y.spare ∧
        Bool.xor (W (some v13RealLinearSmallGaugeCNFMessageIndex))
            (W (some v13RealLinearSmallGaugeCNFSpareIndex)) =
          Bool.xor Y.msg Y.spare := by
  rw [v13RealLinearSmallNoTargetRowsCNFVerifier,
    v13RealLinearSmallNoTargetRowsCNFFormula,
    ConcreteCNF.isSatFormula_append_iff]
  have hunit :
      ConcreteCNF.IsSatFormula
          [ConcreteCNF.unitClause
            (some v13RealLinearSmallGaugeCNFSpareIndex) Y.spare] W ↔
        W (some v13RealLinearSmallGaugeCNFSpareIndex) = Y.spare := by
    constructor
    · intro hW
      have hclause :
          ConcreteCNF.IsSatClause
            (ConcreteCNF.unitClause
              (some v13RealLinearSmallGaugeCNFSpareIndex) Y.spare) W := by
        exact hW _ (by simp)
      exact
        (ConcreteCNF.isSatClause_unitClause_iff W
          (some v13RealLinearSmallGaugeCNFSpareIndex) Y.spare).mp hclause
    · intro hspare clause hclause
      have hclauseEq :
          clause =
            ConcreteCNF.unitClause
              (some v13RealLinearSmallGaugeCNFSpareIndex) Y.spare := by
        simpa using hclause
      rw [hclauseEq]
      exact
        (ConcreteCNF.isSatClause_unitClause_iff W
          (some v13RealLinearSmallGaugeCNFSpareIndex) Y.spare).mpr hspare
  rw [hunit, v13RealLinearSmallNoTargetRowsCNFXorClauses_sat_iff]

/-- The executable verifier decides the semantic no-target-row verifier. -/
theorem v13RealLinearSmallNoTargetRowsCNFVerifierDecision_correct
    {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
    {W : V13RealLinearSmallNoTargetRowsCNFWitness} :
    v13RealLinearSmallNoTargetRowsCNFVerifierDecision Y W = true ↔
      v13RealLinearSmallNoTargetRowsCNFVerifier Y W := by
  rw [v13RealLinearSmallNoTargetRowsCNFVerifierDecision,
    decide_eq_true_iff]
  exact v13RealLinearSmallNoTargetRowsCNFFormula_sat_iff.symm

/-- Canonical satisfying assignment for the concrete no-target-row CNF with
an arbitrary hidden gauge bit. -/
def v13RealLinearSmallNoTargetRowsCNFAssignment
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) (gauge : Bool) :
    V13RealLinearSmallNoTargetRowsCNFWitness
  | some j =>
      if j = v13RealLinearSmallGaugeCNFMessageIndex then
        Y.msg
      else
        Y.spare
  | none => gauge

@[simp] theorem v13RealLinearSmallNoTargetRowsCNFAssignment_message
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) (gauge : Bool) :
    v13RealLinearSmallNoTargetRowsCNFAssignment Y gauge
        (some v13RealLinearSmallGaugeCNFMessageIndex) = Y.msg := by
  simp [v13RealLinearSmallNoTargetRowsCNFAssignment]

@[simp] theorem v13RealLinearSmallNoTargetRowsCNFAssignment_spare
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) (gauge : Bool) :
    v13RealLinearSmallNoTargetRowsCNFAssignment Y gauge
        (some v13RealLinearSmallGaugeCNFSpareIndex) = Y.spare := by
  simp [v13RealLinearSmallNoTargetRowsCNFAssignment,
    v13RealLinearSmallGaugeCNFMessageIndex,
    v13RealLinearSmallGaugeCNFSpareIndex]

@[simp] theorem v13RealLinearSmallNoTargetRowsCNFAssignment_hiddenGauge
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) (gauge : Bool) :
    v13RealLinearSmallNoTargetRowsCNFAssignment Y gauge none = gauge :=
  rfl

/-- The canonical assignment satisfies the concrete no-target-row CNF for
either hidden gauge bit. -/
theorem v13RealLinearSmallNoTargetRowsCNFFormula_satisfied_assignment
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) (gauge : Bool) :
    v13RealLinearSmallNoTargetRowsCNFVerifier Y
      (v13RealLinearSmallNoTargetRowsCNFAssignment Y gauge) := by
  exact v13RealLinearSmallNoTargetRowsCNFFormula_sat_iff.mpr
    ⟨v13RealLinearSmallNoTargetRowsCNFAssignment_spare Y gauge, by simp⟩

/-- Fixed readout for the concrete no-target-row CNF: read the selected
target witness coordinate. -/
def v13RealLinearSmallNoTargetRowsCNFReadout
    (W : V13RealLinearSmallNoTargetRowsCNFWitness) : Bool :=
  W (some v13RealLinearSmallGaugeCNFMessageIndex)

/-- Every verifier-valid witness for the concrete no-target-row CNF reads the
fixed public message, even though the formula contains no target unit clause. -/
theorem v13RealLinearSmallNoTargetRowsCNFReadout_eq_message_of_valid
    {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
    {W : V13RealLinearSmallNoTargetRowsCNFWitness}
    (hW : v13RealLinearSmallNoTargetRowsCNFVerifier Y W) :
    v13RealLinearSmallNoTargetRowsCNFReadout W =
      v13RealLinearSmallNoTargetRowsCNFMessage Y := by
  rcases v13RealLinearSmallNoTargetRowsCNFFormula_sat_iff.mp hW with
    ⟨hspare, hxor⟩
  cases hmsgY : Y.msg <;>
    cases hspareY : Y.spare <;>
    cases hmsgW :
      W (some v13RealLinearSmallGaugeCNFMessageIndex) <;>
    cases hspareW :
      W (some v13RealLinearSmallGaugeCNFSpareIndex) <;>
    simp [v13RealLinearSmallNoTargetRowsCNFReadout,
      v13RealLinearSmallNoTargetRowsCNFMessage, Bool.xor, hmsgY,
      hspareY, hmsgW, hspareW] at hspare hxor ⊢

/-- Formula-syntax no-public-readout-tags shape for the concrete
no-target-row CNF.  It asks whether the full concrete formula syntax alone
hides the fixed readout of every verifier-valid witness. -/
def V13RealLinearSmallNoTargetRowsCNFFormulaNoPublicReadoutTags : Prop :=
  ¬ ∃ f : ConcreteCNF.Formula V13RealLinearSmallNoTargetRowsCNFVar -> Bool,
      ∀ {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
        {W : V13RealLinearSmallNoTargetRowsCNFWitness},
        v13RealLinearSmallNoTargetRowsCNFVerifier Y W →
          v13RealLinearSmallNoTargetRowsCNFReadout W =
            f (v13RealLinearSmallNoTargetRowsCNFFormula Y)

/-- Full formula syntax determines the readout of every verifier-valid
witness for the concrete no-target-row CNF, because valid witnesses read the
single public message and the formula's spare/xor tags determine that
message. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFFormula_publicSyntaxDeterminesReadout :
    ∃ f : ConcreteCNF.Formula V13RealLinearSmallNoTargetRowsCNFVar -> Bool,
      ∀ {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
        {W : V13RealLinearSmallNoTargetRowsCNFWitness},
        v13RealLinearSmallNoTargetRowsCNFVerifier Y W →
          v13RealLinearSmallNoTargetRowsCNFReadout W =
            f (v13RealLinearSmallNoTargetRowsCNFFormula Y) := by
  rcases
    v13RealLinearSmallNoTargetRowsCNFFormula_publicSyntaxDeterminesMessage
    with ⟨f, hf⟩
  refine ⟨f, ?_⟩
  intro Y W hW
  calc
    v13RealLinearSmallNoTargetRowsCNFReadout W =
        v13RealLinearSmallNoTargetRowsCNFMessage Y :=
      v13RealLinearSmallNoTargetRowsCNFReadout_eq_message_of_valid hW
    _ = f (v13RealLinearSmallNoTargetRowsCNFFormula Y) := hf Y

/-- Named readout obstruction: with the full concrete formula syntax public,
no-public-readout-tags fails for verifier-valid witnesses in the small
no-target-row CNF. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFFormula_noPublicReadoutTags_obstruction :
    ¬ V13RealLinearSmallNoTargetRowsCNFFormulaNoPublicReadoutTags := by
  intro hNoTags
  exact hNoTags
    v13RealLinearSmallNoTargetRowsCNFFormula_publicSyntaxDeterminesReadout

/-- The concrete no-target-row CNF is single-message: all satisfying
witnesses read the same fixed public message. -/
theorem v13RealLinearSmallNoTargetRowsCNF_singleMessage
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    SingleMessageReadout
      (v13RealLinearSmallNoTargetRowsCNFVerifier Y)
      v13RealLinearSmallNoTargetRowsCNFReadout := by
  intro W W' hW hW'
  calc
    v13RealLinearSmallNoTargetRowsCNFReadout W =
        v13RealLinearSmallNoTargetRowsCNFMessage Y :=
      v13RealLinearSmallNoTargetRowsCNFReadout_eq_message_of_valid hW
    _ = v13RealLinearSmallNoTargetRowsCNFReadout W' :=
      (v13RealLinearSmallNoTargetRowsCNFReadout_eq_message_of_valid hW').symm

/-- The concrete small no-target-row CNF instantiated in the manuscript CNF
readout interface.  The formula is the explicit spare-unit plus two
row-equation clauses, the verifier is the concrete CNF verifier, extraction is
identity, and the fixed projection reads the selected witness coordinate. -/
def v13RealLinearSmallNoTargetRowsCNFReadoutData :
    ManuscriptCNFReadoutData
      V13RealLinearSmallNoTargetRowsCNFPublic
      (fun _Y => V13RealLinearSmallNoTargetRowsCNFVar)
      (fun _Y => V13RealLinearSmallNoTargetRowsCNFWitness)
      Bool where
  support := fun _Y => True
  formula := v13RealLinearSmallNoTargetRowsCNFFormula
  validWitness := v13RealLinearSmallNoTargetRowsCNFVerifier
  extract := fun _Y α => α
  witnessMessage := fun _Y W => v13RealLinearSmallNoTargetRowsCNFReadout W
  projection := fun _Y α => v13RealLinearSmallNoTargetRowsCNFReadout α
  cnfSound := by
    intro Y α hα
    exact hα
  projection_eq_witnessMessage := by
    intro Y α hα
    rfl

/-- The executable verifier decides the verifier carried by the concrete
small no-target-row CNF readout data. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFReadoutData_verifierDecision_correct
    {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
    {W : V13RealLinearSmallNoTargetRowsCNFWitness} :
    v13RealLinearSmallNoTargetRowsCNFVerifierDecision Y W = true ↔
      v13RealLinearSmallNoTargetRowsCNFReadoutData.validWitness Y W :=
  v13RealLinearSmallNoTargetRowsCNFVerifierDecision_correct

/-- The concrete small no-target-row CNF readout data has the semantic
single-message promise. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFReadoutData_singleMessagePromise :
    v13RealLinearSmallNoTargetRowsCNFReadoutData.SingleMessagePromise := by
  intro Y W W' _hY hW hW'
  calc
    v13RealLinearSmallNoTargetRowsCNFReadout W =
        v13RealLinearSmallNoTargetRowsCNFMessage Y :=
      v13RealLinearSmallNoTargetRowsCNFReadout_eq_message_of_valid hW
    _ = v13RealLinearSmallNoTargetRowsCNFReadout W' :=
      (v13RealLinearSmallNoTargetRowsCNFReadout_eq_message_of_valid hW').symm

/-- Every supported public instance of the concrete small no-target-row CNF
has a satisfying assignment. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFReadoutData_supportedSatisfiable :
    v13RealLinearSmallNoTargetRowsCNFReadoutData.SupportedCNFSatisfiable := by
  intro Y _hY
  exact
    ⟨v13RealLinearSmallNoTargetRowsCNFAssignment Y false,
      v13RealLinearSmallNoTargetRowsCNFFormula_satisfied_assignment Y
        false⟩

/-- Every verifier-valid witness for the concrete small no-target-row CNF
readout data is represented by the same satisfying CNF assignment, because
extraction is identity. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFReadoutData_cnfExtractionComplete :
    v13RealLinearSmallNoTargetRowsCNFReadoutData.CNFExtractionComplete := by
  intro Y W _hY hW
  exact ⟨W, hW, rfl⟩

/-- Every satisfying SAT-search output for the concrete small no-target-row
CNF reads the fixed public message. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFReadoutData_projection_eq_message
    {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
    (_hY : v13RealLinearSmallNoTargetRowsCNFReadoutData.support Y)
    {W : V13RealLinearSmallNoTargetRowsCNFWitness}
    (hW :
      ConcreteCNF.IsSatFormula
        (v13RealLinearSmallNoTargetRowsCNFReadoutData.formula Y) W) :
    v13RealLinearSmallNoTargetRowsCNFReadoutData.projection Y W =
      v13RealLinearSmallNoTargetRowsCNFMessage Y :=
  v13RealLinearSmallNoTargetRowsCNFReadout_eq_message_of_valid hW

/-- The arbitrary-output SAT-search readout obligation holds for the concrete
small no-target-row CNF: every satisfying assignment returned by SAT search
projects to the fixed public message. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFReadoutData_supportedArbitraryOutputSATSearchCorrect :
    v13RealLinearSmallNoTargetRowsCNFReadoutData
      |>.SupportedArbitraryOutputSATSearchCorrect := by
  exact
    v13RealLinearSmallNoTargetRowsCNFReadoutData
      |>.supportedArbitraryOutputSATSearchCorrect_of_singleMessagePromise
        v13RealLinearSmallNoTargetRowsCNFReadoutData_singleMessagePromise
        v13RealLinearSmallNoTargetRowsCNFReadoutData_supportedSatisfiable

/-! ## Global small no-target-row CNF SAT-world surface -/

/-- Global SAT worlds for the concrete no-target-row CNF ensemble: the public
row data varies, and the witness is any verifier-valid satisfying assignment,
not just the canonical representative. -/
structure V13RealLinearSmallNoTargetRowsCNFSATWorld where
  publicInput : V13RealLinearSmallNoTargetRowsCNFPublic
  assignment : V13RealLinearSmallNoTargetRowsCNFWitness
  sat : v13RealLinearSmallNoTargetRowsCNFVerifier publicInput assignment

/-- Public input for the global no-target-row SAT-world surface. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldPublicInput
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    V13RealLinearSmallNoTargetRowsCNFPublic :=
  omega.publicInput

/-- Target readout on global no-target-row SAT worlds, computed from the
carried satisfying witness. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldTarget
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) : Bool :=
  v13RealLinearSmallNoTargetRowsCNFReadout omega.assignment

/-- Every global no-target-row SAT world reads the fixed public message of
its CNF instance. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorldTarget_eq_message
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega =
      v13RealLinearSmallNoTargetRowsCNFMessage omega.publicInput :=
  v13RealLinearSmallNoTargetRowsCNFReadout_eq_message_of_valid omega.sat

/-- The concrete small no-target-row CNF SAT surface instantiated as a real
single-message SAT spine: public instances are the row payloads, hidden
witnesses are satisfying assignments, and every valid witness reads the
fixed public message. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldRealSingleMessageSATSpine :
    RealSingleMessageSATSpine
      V13RealLinearSmallNoTargetRowsCNFSATWorld
      V13RealLinearSmallNoTargetRowsCNFPublic
      V13RealLinearSmallNoTargetRowsCNFWitness where
  publicInput := v13RealLinearSmallNoTargetRowsCNFSATWorldPublicInput
  witnessOfWorld := fun omega => omega.assignment
  verifier := v13RealLinearSmallNoTargetRowsCNFVerifier
  messageOfPublic := v13RealLinearSmallNoTargetRowsCNFMessage
  witnessReadout := v13RealLinearSmallNoTargetRowsCNFReadout
  target := v13RealLinearSmallNoTargetRowsCNFSATWorldTarget
  worldWitnessValid := by
    intro omega
    exact omega.sat
  readout_eq_message_of_valid := by
    intro Y W hW
    exact v13RealLinearSmallNoTargetRowsCNFReadout_eq_message_of_valid hW
  target_eq_message := by
    intro omega
    exact v13RealLinearSmallNoTargetRowsCNFSATWorldTarget_eq_message omega

/-- Structural `singleMessage` transfer for the global no-target-row SAT
surface: inside one public row-equation CNF instance, all verifier-valid
satisfying witnesses have the same fixed message readout. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorld_singleMessage :
    ∀ omega₀ omega₁ : V13RealLinearSmallNoTargetRowsCNFSATWorld,
      v13RealLinearSmallNoTargetRowsCNFSATWorldPublicInput omega₀ =
        v13RealLinearSmallNoTargetRowsCNFSATWorldPublicInput omega₁ ->
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega₀ =
          v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega₁ := by
  intro omega₀ omega₁ hPublic
  rw [v13RealLinearSmallNoTargetRowsCNFSATWorldTarget_eq_message omega₀,
    v13RealLinearSmallNoTargetRowsCNFSATWorldTarget_eq_message omega₁]
  exact congrArg v13RealLinearSmallNoTargetRowsCNFMessage hPublic

/-- Structural `singleMessage` obtained from the concrete small no-target-row
real single-message SAT spine. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFSATWorldRealSingleMessageSATSpine_singleMessage :
    ∀ omega₀ omega₁ : V13RealLinearSmallNoTargetRowsCNFSATWorld,
      v13RealLinearSmallNoTargetRowsCNFSATWorldPublicInput omega₀ =
        v13RealLinearSmallNoTargetRowsCNFSATWorldPublicInput omega₁ ->
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega₀ =
          v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega₁ :=
  v13RealLinearSmallNoTargetRowsCNFSATWorldRealSingleMessageSATSpine
    |>.singleMessage

/-- Any two verifier-valid concrete small no-target-row witnesses over one
public instance have the same fixed readout. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFSATWorldRealSingleMessageSATSpine_readout_eq_of_valid
    {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
    {W W' : V13RealLinearSmallNoTargetRowsCNFWitness}
    (hW : v13RealLinearSmallNoTargetRowsCNFVerifier Y W)
    (hW' : v13RealLinearSmallNoTargetRowsCNFVerifier Y W') :
    v13RealLinearSmallNoTargetRowsCNFReadout W =
      v13RealLinearSmallNoTargetRowsCNFReadout W' :=
  v13RealLinearSmallNoTargetRowsCNFSATWorldRealSingleMessageSATSpine
    |>.readout_eq_of_valid hW hW'

/-- The witness carried by a concrete small no-target-row SAT world reads
exactly that world's target bit. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFSATWorldRealSingleMessageSATSpine_worldWitness_readout_eq_target
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    v13RealLinearSmallNoTargetRowsCNFReadout omega.assignment =
      v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega :=
  v13RealLinearSmallNoTargetRowsCNFSATWorldRealSingleMessageSATSpine
    |>.worldWitness_readout_eq_target omega

/-- Target-blind neutral skeleton for the no-target-row SAT world: retain the
public non-target row bit and the hidden gauge bit, but omit the public
message bit. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) : Bool × Bool :=
  (omega.publicInput.spare, omega.assignment none)

/-- Opposite support for no-target-row SAT worlds pairs verifier-valid worlds
with opposite public messages but the same non-target row and hidden gauge
bits. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldOppositeSupport
    (omega₀ omega₁ : V13RealLinearSmallNoTargetRowsCNFSATWorld) : Prop :=
  v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton omega₀ =
      v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton omega₁ ∧
    omega₀.publicInput.msg = false ∧ omega₁.publicInput.msg = true

/-- The non-target-row plus hidden-gauge neutral skeleton is pair-neutral
across supported opposite-message SAT-world pairs. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorld_pairNeutral :
    PairNeutral
      v13RealLinearSmallNoTargetRowsCNFSATWorldOppositeSupport
      v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton := by
  intro omega₀ omega₁ hSupport
  exact hSupport.1

/-- Canonical no-target-row SAT world with a chosen public row payload and
hidden gauge bit. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) (gauge : Bool) :
    V13RealLinearSmallNoTargetRowsCNFSATWorld where
  publicInput := Y
  assignment := v13RealLinearSmallNoTargetRowsCNFAssignment Y gauge
  sat := v13RealLinearSmallNoTargetRowsCNFFormula_satisfied_assignment Y gauge

/-- The concrete no-target-row SAT-world surface has an explicit
opposite-message pair in the same neutral-skeleton fiber. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorld_hasMessageOppositePair :
    HasMessageOppositePair
      v13RealLinearSmallNoTargetRowsCNFSATWorldOppositeSupport
      v13RealLinearSmallNoTargetRowsCNFSATWorldTarget := by
  let YFalse : V13RealLinearSmallNoTargetRowsCNFPublic :=
    { msg := false, spare := false }
  let YTrue : V13RealLinearSmallNoTargetRowsCNFPublic :=
    { msg := true, spare := false }
  let omegaFalse :
      V13RealLinearSmallNoTargetRowsCNFSATWorld :=
    v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge YFalse false
  let omegaTrue :
      V13RealLinearSmallNoTargetRowsCNFSATWorld :=
    v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge YTrue false
  refine ⟨omegaFalse, omegaTrue, ?_, ?_, ?_⟩
  · simp [omegaFalse, omegaTrue, YFalse, YTrue,
      v13RealLinearSmallNoTargetRowsCNFSATWorldOppositeSupport,
      v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton,
      v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge]
  · calc
      v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omegaFalse =
          v13RealLinearSmallNoTargetRowsCNFMessage
            omegaFalse.publicInput :=
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget_eq_message
          omegaFalse
      _ = false := by
        simp [omegaFalse, YFalse,
          v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge,
          v13RealLinearSmallNoTargetRowsCNFMessage]
  · calc
      v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omegaTrue =
          v13RealLinearSmallNoTargetRowsCNFMessage omegaTrue.publicInput :=
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget_eq_message
          omegaTrue
      _ = true := by
        simp [omegaTrue, YTrue,
          v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge,
          v13RealLinearSmallNoTargetRowsCNFMessage]

/-- Structural `noPublicTargetTags` transfer for the concrete small
no-target-row SAT world: the retained public non-target row and hidden gauge
bits are target-blind, yet the surface contains same-skeleton worlds with
opposite fixed message readouts. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorld_noPublicTargetTags :
    PairNeutral
        v13RealLinearSmallNoTargetRowsCNFSATWorldOppositeSupport
        v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton ∧
      HasMessageOppositePair
        v13RealLinearSmallNoTargetRowsCNFSATWorldOppositeSupport
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget ∧
        ¬ ∃ f : Bool × Bool -> Bool,
          ∀ omega : V13RealLinearSmallNoTargetRowsCNFSATWorld,
            v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega =
              f
                (v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton
                  omega) := by
  have hPair :
      PairNeutral
        v13RealLinearSmallNoTargetRowsCNFSATWorldOppositeSupport
        v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton :=
    v13RealLinearSmallNoTargetRowsCNFSATWorld_pairNeutral
  have hOpp :
      HasMessageOppositePair
        v13RealLinearSmallNoTargetRowsCNFSATWorldOppositeSupport
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget :=
    v13RealLinearSmallNoTargetRowsCNFSATWorld_hasMessageOppositePair
  exact
    ⟨hPair, hOpp,
      neutralSkeleton_not_sufficient
        v13RealLinearSmallNoTargetRowsCNFSATWorldOppositeSupport
        v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget
        hPair hOpp⟩

/-- Readout-level no-public-tags transfer for the concrete small no-target-row
CNF/SAT surface: no function of the target-blind neutral skeleton can predict
the fixed readout of every verifier-valid witness. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorld_noPublicReadoutTags :
    ¬ ∃ f : Bool × Bool -> Bool,
      ∀ {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
        {W : V13RealLinearSmallNoTargetRowsCNFWitness},
        v13RealLinearSmallNoTargetRowsCNFVerifier Y W →
          v13RealLinearSmallNoTargetRowsCNFReadout W =
            f (Y.spare, W none) := by
  intro htag
  rcases htag with ⟨f, hf⟩
  have hNoTarget :
      ¬ ∃ f : Bool × Bool -> Bool,
        ∀ omega : V13RealLinearSmallNoTargetRowsCNFSATWorld,
          v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega =
            f
              (v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton
                omega) :=
    (v13RealLinearSmallNoTargetRowsCNFSATWorld_noPublicTargetTags).2.2
  exact hNoTarget
    ⟨f, by
      intro omega
      exact
        hf (Y := omega.publicInput) (W := omega.assignment) omega.sat⟩

/-- Hidden gauge readout for the concrete no-target-row CNF. -/
def v13RealLinearSmallNoTargetRowsCNFHiddenGauge
    (W : V13RealLinearSmallNoTargetRowsCNFWitness) : Bool :=
  W none

/-- Hidden-gauge action for the concrete no-target-row CNF: flip only the
free hidden coordinate and leave both row-equation coordinates unchanged. -/
def v13RealLinearSmallNoTargetRowsCNFGaugeAction
    (gamma : Bool) (W : V13RealLinearSmallNoTargetRowsCNFWitness) :
    V13RealLinearSmallNoTargetRowsCNFWitness :=
  v13RealLinearGaugeCNFGaugeAction gamma W

/-- The hidden-gauge action preserves the concrete no-target-row CNF
verifier. -/
theorem v13RealLinearSmallNoTargetRowsCNFGaugeAction_preserves_verifier
    (gamma : Bool) {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
    {W : V13RealLinearSmallNoTargetRowsCNFWitness}
    (hW : v13RealLinearSmallNoTargetRowsCNFVerifier Y W) :
    v13RealLinearSmallNoTargetRowsCNFVerifier Y
      (v13RealLinearSmallNoTargetRowsCNFGaugeAction gamma W) := by
  rcases v13RealLinearSmallNoTargetRowsCNFFormula_sat_iff.mp hW with
    ⟨hspare, hxor⟩
  exact v13RealLinearSmallNoTargetRowsCNFFormula_sat_iff.mpr
    ⟨by
      simpa [v13RealLinearSmallNoTargetRowsCNFGaugeAction] using hspare,
     by
      simpa [v13RealLinearSmallNoTargetRowsCNFGaugeAction] using hxor⟩

/-- The hidden-gauge action preserves the fixed message readout. -/
theorem v13RealLinearSmallNoTargetRowsCNFGaugeAction_preserves_readout
    (gamma : Bool) (W : V13RealLinearSmallNoTargetRowsCNFWitness) :
    v13RealLinearSmallNoTargetRowsCNFReadout
        (v13RealLinearSmallNoTargetRowsCNFGaugeAction gamma W) =
      v13RealLinearSmallNoTargetRowsCNFReadout W :=
  rfl

/-- Acting by `true` flips the hidden gauge coordinate. -/
theorem v13RealLinearSmallNoTargetRowsCNFGaugeAction_hidden_true
    (W : V13RealLinearSmallNoTargetRowsCNFWitness) :
    v13RealLinearSmallNoTargetRowsCNFHiddenGauge
        (v13RealLinearSmallNoTargetRowsCNFGaugeAction true W) =
      !v13RealLinearSmallNoTargetRowsCNFHiddenGauge W :=
  rfl

/-- Every verifier-valid concrete small no-target-row witness is the
canonical assignment for its public input and its hidden-gauge bit. -/
theorem v13RealLinearSmallNoTargetRowsCNFValidWitness_eq_assignment
    {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
    {W : V13RealLinearSmallNoTargetRowsCNFWitness}
    (hW : v13RealLinearSmallNoTargetRowsCNFVerifier Y W) :
    W =
      v13RealLinearSmallNoTargetRowsCNFAssignment Y
        (v13RealLinearSmallNoTargetRowsCNFHiddenGauge W) := by
  funext v
  cases v with
  | none =>
      rfl
  | some j =>
      fin_cases j
      · exact
          v13RealLinearSmallNoTargetRowsCNFReadout_eq_message_of_valid hW
      · rcases v13RealLinearSmallNoTargetRowsCNFFormula_sat_iff.mp hW with
          ⟨hspare, _hxor⟩
        exact hspare

/-- For a fixed concrete small no-target-row public instance, verifier-valid
witnesses are exactly the two choices of the free hidden-gauge bit. -/
noncomputable def v13RealLinearSmallNoTargetRowsCNFWitnessFiberEquivBool
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    {W : V13RealLinearSmallNoTargetRowsCNFWitness //
      v13RealLinearSmallNoTargetRowsCNFVerifier Y W} ≃ Bool where
  toFun := fun W =>
    v13RealLinearSmallNoTargetRowsCNFHiddenGauge W.val
  invFun := fun gamma =>
    ⟨v13RealLinearSmallNoTargetRowsCNFAssignment Y gamma,
      v13RealLinearSmallNoTargetRowsCNFFormula_satisfied_assignment Y
        gamma⟩
  left_inv := by
    intro W
    apply Subtype.ext
    exact
      (v13RealLinearSmallNoTargetRowsCNFValidWitness_eq_assignment
        W.property).symm
  right_inv := by
    intro gamma
    rfl

/-- Finite witness-fiber instance induced by the hidden-gauge coordinate. -/
noncomputable instance v13RealLinearSmallNoTargetRowsCNFWitnessFiberFintype
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    Fintype
      {W : V13RealLinearSmallNoTargetRowsCNFWitness //
        v13RealLinearSmallNoTargetRowsCNFVerifier Y W} :=
  Fintype.ofEquiv Bool
    (v13RealLinearSmallNoTargetRowsCNFWitnessFiberEquivBool Y).symm

/-- The verifier-valid concrete small no-target-row witness fiber over a
fixed public instance has cardinality exactly two. -/
theorem v13RealLinearSmallNoTargetRowsCNFWitnessFiber_card_eq_two
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    Fintype.card
      {W : V13RealLinearSmallNoTargetRowsCNFWitness //
        v13RealLinearSmallNoTargetRowsCNFVerifier Y W} = 2 := by
  have hCard :=
    Fintype.card_congr
      (v13RealLinearSmallNoTargetRowsCNFWitnessFiberEquivBool Y)
  simpa using hCard

/-- Both hidden-gauge values occur among verifier-valid concrete small
no-target-row witnesses over any fixed public instance. -/
theorem v13RealLinearSmallNoTargetRowsCNFWitnessFiber_exists_hiddenGauge
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic)
    (gamma : Bool) :
    ∃ W : V13RealLinearSmallNoTargetRowsCNFWitness,
      v13RealLinearSmallNoTargetRowsCNFVerifier Y W ∧
        v13RealLinearSmallNoTargetRowsCNFHiddenGauge W = gamma := by
  let W :=
    (v13RealLinearSmallNoTargetRowsCNFWitnessFiberEquivBool Y).symm
      gamma
  have hHidden :
      v13RealLinearSmallNoTargetRowsCNFHiddenGauge W.val = gamma :=
    (v13RealLinearSmallNoTargetRowsCNFWitnessFiberEquivBool Y).right_inv
      gamma
  exact ⟨W.val, W.property, hHidden⟩

/-- The concrete witness-level hidden-gauge action changes the free
coordinate by xor with the acting Boolean gauge element. -/
theorem v13RealLinearSmallNoTargetRowsCNFGaugeAction_hiddenGauge
    (gamma : Bool) (W : V13RealLinearSmallNoTargetRowsCNFWitness) :
    v13RealLinearSmallNoTargetRowsCNFHiddenGauge
        (v13RealLinearSmallNoTargetRowsCNFGaugeAction gamma W) =
      (gamma ^^ v13RealLinearSmallNoTargetRowsCNFHiddenGauge W) := by
  cases gamma <;>
    simp [v13RealLinearSmallNoTargetRowsCNFHiddenGauge,
      v13RealLinearSmallNoTargetRowsCNFGaugeAction,
      v13RealLinearGaugeCNFGaugeAction]

@[simp] theorem v13RealLinearSmallNoTargetRowsCNFGaugeAction_false
    (W : V13RealLinearSmallNoTargetRowsCNFWitness) :
    v13RealLinearSmallNoTargetRowsCNFGaugeAction false W = W := by
  simp [v13RealLinearSmallNoTargetRowsCNFGaugeAction]

/-- Concrete witness-level hidden-gauge actions compose by xor. -/
@[simp] theorem v13RealLinearSmallNoTargetRowsCNFGaugeAction_xor
    (gamma delta : Bool) (W : V13RealLinearSmallNoTargetRowsCNFWitness) :
    v13RealLinearSmallNoTargetRowsCNFGaugeAction gamma
        (v13RealLinearSmallNoTargetRowsCNFGaugeAction delta W) =
      v13RealLinearSmallNoTargetRowsCNFGaugeAction
        (gamma ^^ delta) W := by
  simp [v13RealLinearSmallNoTargetRowsCNFGaugeAction]

/-- The nontrivial witness-level gauge element changes every concrete small
no-target-row witness by flipping its free hidden coordinate. -/
theorem v13RealLinearSmallNoTargetRowsCNFGaugeAction_true_ne
    (W : V13RealLinearSmallNoTargetRowsCNFWitness) :
    v13RealLinearSmallNoTargetRowsCNFGaugeAction true W ≠ W := by
  intro hfixed
  have hhidden :=
    congrArg v13RealLinearSmallNoTargetRowsCNFHiddenGauge hfixed
  rw [v13RealLinearSmallNoTargetRowsCNFGaugeAction_hiddenGauge] at hhidden
  cases h : v13RealLinearSmallNoTargetRowsCNFHiddenGauge W <;>
    simp [h] at hhidden

/-- Exact orbit characterization for verifier-valid concrete small
no-target-row witnesses over a fixed public instance: acting by `gamma`
reaches `W'` exactly when the hidden-gauge coordinate is xor-shifted by
`gamma`. -/
theorem v13RealLinearSmallNoTargetRowsCNFGaugeAction_eq_iff_of_valid
    (gamma : Bool)
    {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
    {W W' : V13RealLinearSmallNoTargetRowsCNFWitness}
    (hW : v13RealLinearSmallNoTargetRowsCNFVerifier Y W)
    (hW' : v13RealLinearSmallNoTargetRowsCNFVerifier Y W') :
    v13RealLinearSmallNoTargetRowsCNFGaugeAction gamma W = W' ↔
      (gamma ^^ v13RealLinearSmallNoTargetRowsCNFHiddenGauge W) =
        v13RealLinearSmallNoTargetRowsCNFHiddenGauge W' := by
  constructor
  · intro hAction
    have hHidden :=
      congrArg v13RealLinearSmallNoTargetRowsCNFHiddenGauge hAction
    simpa [v13RealLinearSmallNoTargetRowsCNFGaugeAction_hiddenGauge]
      using hHidden
  · intro hGauge
    have hActionValid :
        v13RealLinearSmallNoTargetRowsCNFVerifier Y
          (v13RealLinearSmallNoTargetRowsCNFGaugeAction gamma W) :=
      v13RealLinearSmallNoTargetRowsCNFGaugeAction_preserves_verifier
        gamma hW
    calc
      v13RealLinearSmallNoTargetRowsCNFGaugeAction gamma W =
          v13RealLinearSmallNoTargetRowsCNFAssignment Y
            (v13RealLinearSmallNoTargetRowsCNFHiddenGauge
              (v13RealLinearSmallNoTargetRowsCNFGaugeAction gamma W)) :=
        v13RealLinearSmallNoTargetRowsCNFValidWitness_eq_assignment
          hActionValid
      _ = v13RealLinearSmallNoTargetRowsCNFAssignment Y
            (v13RealLinearSmallNoTargetRowsCNFHiddenGauge W') := by
        rw [v13RealLinearSmallNoTargetRowsCNFGaugeAction_hiddenGauge,
          hGauge]
      _ = W' :=
        (v13RealLinearSmallNoTargetRowsCNFValidWitness_eq_assignment
          hW').symm

/-- Under the exact valid-witness fiber equivalence, the concrete
witness-level hidden-gauge action is the Boolean xor action. -/
theorem v13RealLinearSmallNoTargetRowsCNFWitnessFiberEquivBool_action
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic)
    (gamma : Bool)
    (W :
      {W : V13RealLinearSmallNoTargetRowsCNFWitness //
        v13RealLinearSmallNoTargetRowsCNFVerifier Y W}) :
    v13RealLinearSmallNoTargetRowsCNFWitnessFiberEquivBool
        Y
        ⟨v13RealLinearSmallNoTargetRowsCNFGaugeAction gamma W.val,
          v13RealLinearSmallNoTargetRowsCNFGaugeAction_preserves_verifier
            gamma W.property⟩ =
      (gamma ^^
        v13RealLinearSmallNoTargetRowsCNFWitnessFiberEquivBool Y W) := by
  change
    v13RealLinearSmallNoTargetRowsCNFHiddenGauge
        (v13RealLinearSmallNoTargetRowsCNFGaugeAction gamma W.val) =
      (gamma ^^ v13RealLinearSmallNoTargetRowsCNFHiddenGauge W.val)
  exact v13RealLinearSmallNoTargetRowsCNFGaugeAction_hiddenGauge
    gamma W.val

/-- Over a fixed public instance, verifier-valid concrete small
no-target-row witnesses are transitive under the witness-level hidden-gauge
action. -/
theorem v13RealLinearSmallNoTargetRowsCNFGaugeAction_transitive_of_valid
    {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
    (W W' : V13RealLinearSmallNoTargetRowsCNFWitness)
    (hW : v13RealLinearSmallNoTargetRowsCNFVerifier Y W)
    (hW' : v13RealLinearSmallNoTargetRowsCNFVerifier Y W') :
    ∃ gamma : Bool,
      v13RealLinearSmallNoTargetRowsCNFGaugeAction gamma W = W' := by
  let gamma :=
    v13RealLinearSmallNoTargetRowsCNFHiddenGauge W ^^
      v13RealLinearSmallNoTargetRowsCNFHiddenGauge W'
  refine ⟨gamma, ?_⟩
  exact
    (v13RealLinearSmallNoTargetRowsCNFGaugeAction_eq_iff_of_valid
      gamma hW hW').mpr
      (by
        dsimp [gamma]
        cases h₀ : v13RealLinearSmallNoTargetRowsCNFHiddenGauge W <;>
          cases h₁ :
            v13RealLinearSmallNoTargetRowsCNFHiddenGauge W' <;>
          simp)

/-- The witness-level hidden-gauge action is simply transitive on the
verifier-valid concrete small no-target-row witness fiber over a fixed public
instance: there is a unique Boolean gauge element sending one valid witness
to another. -/
theorem v13RealLinearSmallNoTargetRowsCNFGaugeAction_unique_of_valid
    {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
    (W W' : V13RealLinearSmallNoTargetRowsCNFWitness)
    (hW : v13RealLinearSmallNoTargetRowsCNFVerifier Y W)
    (hW' : v13RealLinearSmallNoTargetRowsCNFVerifier Y W') :
    ∃! gamma : Bool,
      v13RealLinearSmallNoTargetRowsCNFGaugeAction gamma W = W' := by
  let gamma :=
    v13RealLinearSmallNoTargetRowsCNFHiddenGauge W ^^
      v13RealLinearSmallNoTargetRowsCNFHiddenGauge W'
  refine ⟨gamma, ?_, ?_⟩
  · exact
      (v13RealLinearSmallNoTargetRowsCNFGaugeAction_eq_iff_of_valid
        gamma hW hW').mpr
        (by
          dsimp [gamma]
          cases h₀ : v13RealLinearSmallNoTargetRowsCNFHiddenGauge W <;>
            cases h₁ :
              v13RealLinearSmallNoTargetRowsCNFHiddenGauge W' <;>
            simp)
  · intro delta hdelta
    have hHidden :
        (delta ^^ v13RealLinearSmallNoTargetRowsCNFHiddenGauge W) =
          v13RealLinearSmallNoTargetRowsCNFHiddenGauge W' :=
      (v13RealLinearSmallNoTargetRowsCNFGaugeAction_eq_iff_of_valid
        delta hW hW').mp hdelta
    dsimp [gamma]
    cases h₀ : v13RealLinearSmallNoTargetRowsCNFHiddenGauge W <;>
      cases h₁ : v13RealLinearSmallNoTargetRowsCNFHiddenGauge W' <;>
      cases delta <;>
      simp [h₀, h₁] at hHidden ⊢

/-- A verifier-valid concrete small no-target-row witness has a nontrivial
hidden-gauge fiber over the same public instance: flipping the free
coordinate preserves verifier validity and readout while changing the
witness. -/
theorem v13RealLinearSmallNoTargetRowsCNF_nontrivialHiddenGaugeFiber
    {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
    (W : V13RealLinearSmallNoTargetRowsCNFWitness)
    (hW : v13RealLinearSmallNoTargetRowsCNFVerifier Y W) :
    ∃ W' : V13RealLinearSmallNoTargetRowsCNFWitness,
      v13RealLinearSmallNoTargetRowsCNFVerifier Y W' ∧
        v13RealLinearSmallNoTargetRowsCNFReadout W' =
          v13RealLinearSmallNoTargetRowsCNFReadout W ∧
        W' ≠ W := by
  refine
    ⟨v13RealLinearSmallNoTargetRowsCNFGaugeAction true W,
      ?_, ?_, ?_⟩
  · exact
      v13RealLinearSmallNoTargetRowsCNFGaugeAction_preserves_verifier
        true hW
  · exact
      v13RealLinearSmallNoTargetRowsCNFGaugeAction_preserves_readout
        true W
  · exact v13RealLinearSmallNoTargetRowsCNFGaugeAction_true_ne W

/-- Neutral evidence atoms for the concrete no-target-row SAT-world
surface. -/
abbrev V13RealLinearSmallNoTargetRowsCNFNeutral :=
  Unit

/-- Safe evidence atoms for the concrete no-target-row SAT-world surface. -/
abbrev V13RealLinearSmallNoTargetRowsCNFSafe :=
  Unit

/-- The concrete hidden-gauge family is the Boolean flip. -/
abbrev V13RealLinearSmallNoTargetRowsCNFGauge :=
  Bool

/-- Hidden-gauge action on concrete no-target-row SAT worlds: preserve the
public CNF instance and flip only the free hidden coordinate of the satisfying
witness. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction
    (gamma : V13RealLinearSmallNoTargetRowsCNFGauge)
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    V13RealLinearSmallNoTargetRowsCNFSATWorld where
  publicInput := omega.publicInput
  assignment :=
    v13RealLinearSmallNoTargetRowsCNFGaugeAction gamma omega.assignment
  sat :=
    v13RealLinearSmallNoTargetRowsCNFGaugeAction_preserves_verifier
      gamma omega.sat

/-- The SAT-world hidden-gauge action preserves the public no-target-row CNF
instance. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction_publicInput
    (gamma : V13RealLinearSmallNoTargetRowsCNFGauge)
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldPublicInput
        (v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction gamma omega) =
      v13RealLinearSmallNoTargetRowsCNFSATWorldPublicInput omega :=
  rfl

/-- The SAT-world hidden-gauge action preserves the message readout. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction_preserves_target
    (gamma : V13RealLinearSmallNoTargetRowsCNFGauge)
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldTarget
        (v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction gamma omega) =
      v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega :=
  v13RealLinearSmallNoTargetRowsCNFGaugeAction_preserves_readout
    gamma omega.assignment

/-- Gauge satisfaction for the concrete no-target-row SAT-world surface:
the action preserves both the public CNF instance and the fixed message
readout. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeSat
    (gamma : V13RealLinearSmallNoTargetRowsCNFGauge)
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) : Prop :=
  v13RealLinearSmallNoTargetRowsCNFSATWorldPublicInput
      (v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction gamma omega) =
    v13RealLinearSmallNoTargetRowsCNFSATWorldPublicInput omega ∧
  v13RealLinearSmallNoTargetRowsCNFSATWorldTarget
      (v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction gamma omega) =
    v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega

/-- Evidence semantics for the concrete no-target-row SAT-world surface. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldSemantics :
    EvidenceSemantics
      V13RealLinearSmallNoTargetRowsCNFSATWorld
      V13RealLinearSmallNoTargetRowsCNFNeutral
      V13RealLinearSmallNoTargetRowsCNFSafe
      V13RealLinearSmallNoTargetRowsCNFGauge where
  neutralSat := fun _ _ => True
  safeSat := fun _ _ => True
  gaugeSat := v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeSat

/-- Structural `atomCompleteness` transfer for the concrete no-target-row
SAT-world surface: CD-ENF normalization preserves the concrete evidence
semantics. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorld_atomCompleteness :
    ∀ E :
      RawEvidence
        V13RealLinearSmallNoTargetRowsCNFNeutral
        V13RealLinearSmallNoTargetRowsCNFSafe
        V13RealLinearSmallNoTargetRowsCNFGauge,
      v13RealLinearSmallNoTargetRowsCNFSATWorldSemantics.SatNormal
          (CDENF E) =
        v13RealLinearSmallNoTargetRowsCNFSATWorldSemantics.SatRaw E := by
  intro E
  exact
    CDENF_semantics
      v13RealLinearSmallNoTargetRowsCNFSATWorldSemantics E

/-- Structural `gaugeFaithfulness` transfer for the concrete no-target-row
SAT-world surface: a raw gauge atom normalizes to exactly the concrete
hidden-gauge predicate on satisfying SAT worlds. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorld_gaugeFaithfulness :
    ∀ gamma : V13RealLinearSmallNoTargetRowsCNFGauge,
      v13RealLinearSmallNoTargetRowsCNFSATWorldSemantics.SatNormal
          (CDENF (.gauge gamma)) =
        v13RealLinearSmallNoTargetRowsCNFSATWorldSemantics.gaugeSat
          gamma := by
  intro gamma
  rfl

/-- Structural `gaugePredicateTotal` transfer for the concrete no-target-row
SAT-world surface.  Every hidden-gauge action is satisfied because it
preserves verifier validity, public input, and fixed message readout. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorld_gaugePredicateTotal :
    ∀ gamma omega,
      v13RealLinearSmallNoTargetRowsCNFSATWorldSemantics.gaugeSat
        gamma omega := by
  intro gamma omega
  exact
    ⟨v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction_publicInput
        gamma omega,
      v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction_preserves_target
        gamma omega⟩

/-- Hidden-gauge coordinate on concrete no-target-row SAT worlds. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) : Bool :=
  v13RealLinearSmallNoTargetRowsCNFHiddenGauge omega.assignment

/-- Acting on a concrete no-target-row SAT world changes the hidden-gauge
coordinate by xor with the acting gauge element. -/
@[simp] theorem
    v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction_hiddenGauge
    (gamma : V13RealLinearSmallNoTargetRowsCNFGauge)
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge
        (v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction gamma omega) =
      (gamma ^^
        v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge omega) := by
  simpa [v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge,
    v13RealLinearSmallNoTargetRowsCNFHiddenGauge,
    v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction,
    v13RealLinearSmallNoTargetRowsCNFGaugeAction,
    v13RealLinearGaugeCNFHiddenGauge] using
    v13RealLinearGaugeCNFGaugeAction_hiddenGauge gamma omega.assignment

/-- The false gauge element acts as the identity on concrete no-target-row SAT
worlds. -/
@[simp] theorem
    v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction_false
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction false omega =
      omega := by
  cases omega with
  | mk publicInput assignment sat =>
      simp [v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction,
        v13RealLinearSmallNoTargetRowsCNFGaugeAction]

/-- Concrete no-target-row SAT-world gauge actions compose by xor. -/
@[simp] theorem
    v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction_xor
    (gamma delta : V13RealLinearSmallNoTargetRowsCNFGauge)
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction gamma
        (v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction
          delta omega) =
      v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction
        (gamma ^^ delta) omega := by
  cases omega with
  | mk publicInput assignment sat =>
      simp [v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction,
        v13RealLinearSmallNoTargetRowsCNFGaugeAction]

/-- The nontrivial gauge element changes every concrete no-target-row SAT
world by flipping its free hidden-gauge coordinate. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction_true_ne
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction true omega ≠
      omega := by
  intro hfixed
  have hhidden :=
    congrArg v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge hfixed
  rw [v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction_hiddenGauge]
    at hhidden
  cases h :
      v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge omega <;>
    simp [h] at hhidden

/-- The concrete no-target-row SAT-world hidden-gauge action is free: the only
gauge element fixing a world is `false`. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction_eq_self_iff
    (gamma : V13RealLinearSmallNoTargetRowsCNFGauge)
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction gamma omega =
      omega ↔ gamma = false := by
  cases gamma
  · simp
  · constructor
    · intro hfixed
      exact False.elim
        (v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction_true_ne
          omega hfixed)
    · intro hfalse
      cases hfalse

/-- Every verifier-valid no-target-row SAT world is the canonical world with
the same public row payload and hidden-gauge coordinate. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorld_eq_worldOfPublicGauge
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
        omega.publicInput (omega.assignment none) = omega := by
  cases omega with
  | mk Y assignment sat =>
  simp [v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge]
  funext v
  cases v with
  | none =>
      rfl
  | some j =>
      rcases v13RealLinearSmallNoTargetRowsCNFFormula_sat_iff.mp sat with
        ⟨hspare, _hxor⟩
      have hmsg :
          assignment (some v13RealLinearSmallGaugeCNFMessageIndex) =
            Y.msg := by
        simpa [v13RealLinearSmallNoTargetRowsCNFReadout,
          v13RealLinearSmallNoTargetRowsCNFMessage] using
          v13RealLinearSmallNoTargetRowsCNFReadout_eq_message_of_valid sat
      fin_cases j
      · simpa [v13RealLinearSmallNoTargetRowsCNFAssignment,
          v13RealLinearSmallGaugeCNFMessageIndex] using hmsg.symm
      · simpa [v13RealLinearSmallNoTargetRowsCNFAssignment,
          v13RealLinearSmallGaugeCNFMessageIndex,
          v13RealLinearSmallGaugeCNFSpareIndex] using hspare.symm

/-- The no-target-row SAT-world surface is exactly a public message bit,
a public non-target row bit, and a hidden gauge bit. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple :
    V13RealLinearSmallNoTargetRowsCNFSATWorld ≃ Bool × (Bool × Bool) where
  toFun := fun omega =>
    (omega.publicInput.msg,
      (omega.publicInput.spare, omega.assignment none))
  invFun := fun data =>
    v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
      { msg := data.1, spare := data.2.1 } data.2.2
  left_inv := by
    intro omega
    exact v13RealLinearSmallNoTargetRowsCNFSATWorld_eq_worldOfPublicGauge
      omega
  right_inv := by
    intro data
    rcases data with ⟨msg, spare, gauge⟩
    rfl

/-- The concrete carrier equivalence exposes exactly the public message bit,
public spare-row bit, and free hidden-gauge bit. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple_apply
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple omega =
      (omega.publicInput.msg,
        (omega.publicInput.spare, omega.assignment none)) :=
  rfl

/-- Under the concrete carrier equivalence, the hidden-gauge action preserves
both public row bits and xors the free hidden-gauge coordinate. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple_action
    (gamma : V13RealLinearSmallNoTargetRowsCNFGauge)
    (omega : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple
        (v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction
          gamma omega) =
      (omega.publicInput.msg,
        (omega.publicInput.spare,
          gamma ^^
            v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge omega)) := by
  cases gamma <;>
    simp [v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple_apply,
      v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction,
      v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge,
      v13RealLinearSmallNoTargetRowsCNFHiddenGauge,
      v13RealLinearSmallNoTargetRowsCNFGaugeAction,
      v13RealLinearGaugeCNFGaugeAction]

/-- Over a fixed public no-target-row CNF instance, any two verifier-valid
SAT worlds differ by one Boolean hidden-gauge action. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction_transitive_of_publicInput_eq
    (omega₀ omega₁ : V13RealLinearSmallNoTargetRowsCNFSATWorld)
    (hPublic : omega₀.publicInput = omega₁.publicInput) :
    ∃ gamma : V13RealLinearSmallNoTargetRowsCNFGauge,
      v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction gamma omega₀ =
        omega₁ := by
  refine
    ⟨v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge omega₀ ^^
      v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge omega₁,
      ?_⟩
  apply v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple.injective
  rw [v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple_action,
    v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple_apply]
  cases h₀ : omega₀.assignment none <;>
    cases h₁ : omega₁.assignment none <;>
    simp [hPublic, h₀, h₁,
      v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge,
      v13RealLinearSmallNoTargetRowsCNFHiddenGauge]

/-- Exact orbit characterization for the concrete no-target-row SAT-world
hidden-gauge action. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction_eq_iff
    (gamma : V13RealLinearSmallNoTargetRowsCNFGauge)
    (omega₀ omega₁ : V13RealLinearSmallNoTargetRowsCNFSATWorld) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction gamma omega₀ =
      omega₁ ↔
      omega₀.publicInput = omega₁.publicInput ∧
        (gamma ^^
          v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge omega₀) =
          v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge omega₁ := by
  constructor
  · intro hAction
    have hEquiv :=
      congrArg v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple
        hAction
    rw [v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple_action,
      v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple_apply]
      at hEquiv
    constructor
    · cases omega₀ with
      | mk Y₀ assignment₀ sat₀ =>
          cases omega₁ with
          | mk Y₁ assignment₁ sat₁ =>
              cases Y₀ with
              | mk msg₀ spare₀ =>
                  cases Y₁ with
                  | mk msg₁ spare₁ =>
                      simp at hEquiv ⊢
                      exact ⟨hEquiv.1, hEquiv.2.1⟩
    · simpa [v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge,
        v13RealLinearSmallNoTargetRowsCNFHiddenGauge] using
        congrArg Prod.snd (congrArg Prod.snd hEquiv)
  · rintro ⟨hPublic, hGauge⟩
    apply v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple.injective
    calc
      v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple
          (v13RealLinearSmallNoTargetRowsCNFSATWorldGaugeAction
            gamma omega₀) =
        (omega₀.publicInput.msg,
          (omega₀.publicInput.spare,
            gamma ^^
              v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge
                omega₀)) :=
        v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple_action
          gamma omega₀
      _ =
        (omega₁.publicInput.msg,
          (omega₁.publicInput.spare,
            v13RealLinearSmallNoTargetRowsCNFSATWorldHiddenGauge
              omega₁)) := by
        rw [hPublic, hGauge]
      _ =
        v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple
          omega₁ := by
        rw [v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple_apply]
        rfl

instance v13RealLinearSmallNoTargetRowsCNFSATWorldFintype :
    Fintype V13RealLinearSmallNoTargetRowsCNFSATWorld :=
  Fintype.ofEquiv (Bool × (Bool × Bool))
    v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple.symm

/-- History field for no-target-row SAT worlds: observe the public non-target
row and hidden gauge bit, but not the public message bit. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldHistoryField :
    FiniteSigmaField V13RealLinearSmallNoTargetRowsCNFSATWorld where
  Atom := Bool × Bool
  atomDecidable := inferInstance
  atom := v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton

/-- The global no-target-row SAT-world surface has eight states. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorld_card :
    Fintype.card V13RealLinearSmallNoTargetRowsCNFSATWorld = 8 := by
  calc
    Fintype.card V13RealLinearSmallNoTargetRowsCNFSATWorld =
        Fintype.card (Bool × (Bool × Bool)) :=
      Fintype.card_congr
        v13RealLinearSmallNoTargetRowsCNFSATWorldEquivBoolTriple
    _ = 8 := by
      norm_num

/-- Target-true no-target-row SAT worlds are exactly the two public spare-row
choices times the two hidden gauge choices over the true public message. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldTargetTrueEquivSpareGauge :
    {omega : V13RealLinearSmallNoTargetRowsCNFSATWorld //
      v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega = true} ≃
      Bool × Bool where
  toFun := fun omega =>
    v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton omega.val
  invFun := fun data =>
    ⟨v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
        { msg := true, spare := data.1 } data.2, by
      simp [v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge,
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget,
        v13RealLinearSmallNoTargetRowsCNFReadout,
        v13RealLinearSmallNoTargetRowsCNFAssignment]⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    have hmsg : omega.val.publicInput.msg = true := by
      have htarget :=
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget_eq_message omega.val
      rw [omega.property] at htarget
      simpa [v13RealLinearSmallNoTargetRowsCNFMessage] using htarget.symm
    have hpublic :
        { msg := true
          spare := omega.val.publicInput.spare } =
          omega.val.publicInput := by
      cases hY : omega.val.publicInput with
      | mk msg spare =>
          have hmsg' : msg = true := by
            simpa [hY] using hmsg
          simp [hmsg']
    calc
      v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
          { msg := true
            spare := omega.val.publicInput.spare }
          (omega.val.assignment none) =
          v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
            omega.val.publicInput (omega.val.assignment none) := by
            exact congrArg
              (fun Y =>
                v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
                  Y (omega.val.assignment none))
              hpublic
      _ = omega.val :=
          v13RealLinearSmallNoTargetRowsCNFSATWorld_eq_worldOfPublicGauge
            omega.val
  right_inv := by
    intro data
    cases data
    rfl

/-- Correct no-target-row SAT worlds for the constant-true decoder are
target-true worlds. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldCorrectTrueEquivTargetTrue :
    {omega : V13RealLinearSmallNoTargetRowsCNFSATWorld //
      (fun _ : V13RealLinearSmallNoTargetRowsCNFSATWorld => true) omega =
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega} ≃
      {omega : V13RealLinearSmallNoTargetRowsCNFSATWorld //
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega = true} where
  toFun := fun omega => ⟨omega.val, omega.property.symm⟩
  invFun := fun omega => ⟨omega.val, omega.property.symm⟩
  left_inv := by
    intro omega
    cases omega
    rfl
  right_inv := by
    intro omega
    cases omega
    rfl

/-- There are four target-true no-target-row SAT worlds. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorldTarget_true_card :
    Fintype.card
        {omega : V13RealLinearSmallNoTargetRowsCNFSATWorld //
          v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega = true} = 4 := by
  calc
    Fintype.card
        {omega : V13RealLinearSmallNoTargetRowsCNFSATWorld //
          v13RealLinearSmallNoTargetRowsCNFSATWorldTarget omega = true} =
        Fintype.card (Bool × Bool) :=
      Fintype.card_congr
        v13RealLinearSmallNoTargetRowsCNFSATWorldTargetTrueEquivSpareGauge
    _ = 4 := by
      norm_num

/-- The no-target-row SAT-world target is balanced across the two public
message bits, with public spare-row and hidden-gauge bits held as neutral
coordinates. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorld_target_balanced :
    BalancedBit v13RealLinearSmallNoTargetRowsCNFSATWorldTarget := by
  unfold BalancedBit globalDecoderSuccess
  rw [Fintype.card_congr
    v13RealLinearSmallNoTargetRowsCNFSATWorldCorrectTrueEquivTargetTrue,
    v13RealLinearSmallNoTargetRowsCNFSATWorldTarget_true_card,
    v13RealLinearSmallNoTargetRowsCNFSATWorld_card]
  norm_num

/-- In a fixed spare-row/hidden-gauge fiber, the target-true no-target-row SAT
world is unique. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldFiberTrueEquivUnit
    (skeleton : Bool × Bool) :
    FiberTrue
        v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget skeleton ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ =>
    ⟨v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
        { msg := true, spare := skeleton.1 } skeleton.2, by
      simp [v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge,
        v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton,
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget,
        v13RealLinearSmallNoTargetRowsCNFReadout,
        v13RealLinearSmallNoTargetRowsCNFAssignment]⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    rcases omega.property with ⟨hskeleton, htarget⟩
    have hmsg : omega.val.publicInput.msg = true := by
      have htargetMsg :=
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget_eq_message omega.val
      rw [htarget] at htargetMsg
      simpa [v13RealLinearSmallNoTargetRowsCNFMessage] using
        htargetMsg.symm
    have hspare : skeleton.1 = omega.val.publicInput.spare := by
      simpa [v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton]
        using congrArg Prod.fst hskeleton.symm
    have hgauge : skeleton.2 = omega.val.assignment none := by
      simpa [v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton]
        using congrArg Prod.snd hskeleton.symm
    have hpublic :
        { msg := true, spare := skeleton.1 } =
          omega.val.publicInput := by
      cases hY : omega.val.publicInput with
      | mk msg spare =>
          have hmsg' : msg = true := by
            simpa [hY] using hmsg
          have hspare' : skeleton.1 = spare := by
            simpa [hY] using hspare
          simp [hmsg', hspare']
    calc
      v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
          { msg := true, spare := skeleton.1 } skeleton.2 =
          v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
            omega.val.publicInput (omega.val.assignment none) := by
            exact
              Eq.trans
                (congrArg
                  (fun Y =>
                    v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
                      Y skeleton.2)
                  hpublic)
                (congrArg
                  (v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
                    omega.val.publicInput)
                  hgauge)
      _ = omega.val :=
          v13RealLinearSmallNoTargetRowsCNFSATWorld_eq_worldOfPublicGauge
            omega.val
  right_inv := by
    intro unitValue
    cases unitValue
    rfl

/-- In a fixed spare-row/hidden-gauge fiber, the target-false no-target-row SAT
world is unique. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldFiberFalseEquivUnit
    (skeleton : Bool × Bool) :
    FiberFalse
        v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget skeleton ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ =>
    ⟨v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
        { msg := false, spare := skeleton.1 } skeleton.2, by
      simp [v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge,
        v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton,
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget,
        v13RealLinearSmallNoTargetRowsCNFReadout,
        v13RealLinearSmallNoTargetRowsCNFAssignment]⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    rcases omega.property with ⟨hskeleton, htarget⟩
    have hmsg : omega.val.publicInput.msg = false := by
      have htargetMsg :=
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget_eq_message omega.val
      rw [htarget] at htargetMsg
      simpa [v13RealLinearSmallNoTargetRowsCNFMessage] using
        htargetMsg.symm
    have hspare : skeleton.1 = omega.val.publicInput.spare := by
      simpa [v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton]
        using congrArg Prod.fst hskeleton.symm
    have hgauge : skeleton.2 = omega.val.assignment none := by
      simpa [v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton]
        using congrArg Prod.snd hskeleton.symm
    have hpublic :
        { msg := false, spare := skeleton.1 } =
          omega.val.publicInput := by
      cases hY : omega.val.publicInput with
      | mk msg spare =>
          have hmsg' : msg = false := by
            simpa [hY] using hmsg
          have hspare' : skeleton.1 = spare := by
            simpa [hY] using hspare
          simp [hmsg', hspare']
    calc
      v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
          { msg := false, spare := skeleton.1 } skeleton.2 =
          v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
            omega.val.publicInput (omega.val.assignment none) := by
            exact
              Eq.trans
                (congrArg
                  (fun Y =>
                    v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
                      Y skeleton.2)
                  hpublic)
                (congrArg
                  (v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge
                    omega.val.publicInput)
                  hgauge)
      _ = omega.val :=
          v13RealLinearSmallNoTargetRowsCNFSATWorld_eq_worldOfPublicGauge
            omega.val
  right_inv := by
    intro unitValue
    cases unitValue
    rfl

/-- The no-target-row SAT-world history field is balanced: conditioning on
the public non-target row and hidden gauge leaves one false-message and one
true-message world. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFSATWorld_historyField_balancedConditioning :
    BalancedConditioning
      v13RealLinearSmallNoTargetRowsCNFSATWorldHistoryField
      v13RealLinearSmallNoTargetRowsCNFSATWorldTarget := by
  change Neutral
    v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton
    v13RealLinearSmallNoTargetRowsCNFSATWorldTarget
  intro skeleton
  calc
    Fintype.card
        (FiberTrue
          v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton
          v13RealLinearSmallNoTargetRowsCNFSATWorldTarget skeleton) =
        Fintype.card Unit :=
      Fintype.card_congr
        (v13RealLinearSmallNoTargetRowsCNFSATWorldFiberTrueEquivUnit skeleton)
    _ = Fintype.card Unit := rfl
    _ =
        Fintype.card
          (FiberFalse
            v13RealLinearSmallNoTargetRowsCNFSATWorldNeutralSkeleton
            v13RealLinearSmallNoTargetRowsCNFSATWorldTarget skeleton) :=
      (Fintype.card_congr
        (v13RealLinearSmallNoTargetRowsCNFSATWorldFiberFalseEquivUnit
          skeleton)).symm

/-- Structural `admissibleHistories` transfer for the concrete no-target-row
SAT world.  The balanced surface uses both public message values, while the
history field observes only the public non-target row and hidden gauge. -/
theorem v13RealLinearSmallNoTargetRowsCNFSATWorld_admissibleHistories :
    BalancedBit v13RealLinearSmallNoTargetRowsCNFSATWorldTarget ∧
      BalancedConditioning
        v13RealLinearSmallNoTargetRowsCNFSATWorldHistoryField
        v13RealLinearSmallNoTargetRowsCNFSATWorldTarget :=
  ⟨v13RealLinearSmallNoTargetRowsCNFSATWorld_target_balanced,
    v13RealLinearSmallNoTargetRowsCNFSATWorld_historyField_balancedConditioning⟩

/-! ## Concrete no-target-row CNF self-reduction -/

/-- Explicit P=NP-side SAT decider object for the concrete no-target-row CNF
variable type.  The theorems below remain conditional on this object; they do
not construct an unconditional SAT solver. -/
abbrev V13RealLinearSmallNoTargetRowsCNFPNPSATDecider :=
  RealCNFPNPSATDecider V13RealLinearSmallNoTargetRowsCNFVar

/-- Bit-fixing variable order for a concrete no-target-row CNF, computed from
the variables that actually occur in the finite formula.  The free hidden
gauge coordinate is absent from the formula and need not be fixed. -/
def v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    List V13RealLinearSmallNoTargetRowsCNFVar :=
  ConcreteCNF.formulaVarCover
    (v13RealLinearSmallNoTargetRowsCNFFormula Y)

/-- The formula-syntax variable cover for the concrete no-target-row CNF has
no duplicate variables. -/
theorem v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder_nodup
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    (v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder Y).Nodup := by
  unfold v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder
  exact
    ConcreteCNF.formulaVarCover_nodup
      (v13RealLinearSmallNoTargetRowsCNFFormula Y)

/-- The bit-fixing variable order covers every variable used by the concrete
no-target-row CNF formula. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFFormula_usesOnly_bitFixVarOrder
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    ConcreteCNF.FormulaUsesOnly
      (v13RealLinearSmallNoTargetRowsCNFFormula Y)
      (v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder Y) := by
  unfold v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder
  exact
    ConcreteCNF.formulaUsesOnly_formulaVarCover
      (v13RealLinearSmallNoTargetRowsCNFFormula Y)

/-- Every concrete no-target-row public instance has a satisfying assignment,
for either choice of the free hidden gauge coordinate. -/
theorem v13RealLinearSmallNoTargetRowsCNFFormula_satisfiable
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    ∃ σ : V13RealLinearSmallNoTargetRowsCNFWitness,
      v13RealLinearSmallNoTargetRowsCNFVerifier Y σ :=
  ⟨v13RealLinearSmallNoTargetRowsCNFAssignment Y false,
    v13RealLinearSmallNoTargetRowsCNFFormula_satisfied_assignment Y false⟩

/-- Standard bit-fixing search-to-decision assignment for the concrete
no-target-row CNF, conditional on the explicit SAT decider object. -/
def v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment
    (D : V13RealLinearSmallNoTargetRowsCNFPNPSATDecider)
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    V13RealLinearSmallNoTargetRowsCNFWitness :=
  realCNFBitFixAssignment D
    (v13RealLinearSmallNoTargetRowsCNFFormula Y)
    (v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder Y)

/-- Bit-fixing with the explicit SAT decider returns a satisfying assignment
for the concrete no-target-row CNF. -/
theorem v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment_satisfies
    (D : V13RealLinearSmallNoTargetRowsCNFPNPSATDecider)
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    v13RealLinearSmallNoTargetRowsCNFVerifier Y
      (v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment D Y) := by
  exact
    realCNFBitFixAssignment_satisfies
      D
      (v13RealLinearSmallNoTargetRowsCNFFormula_usesOnly_bitFixVarOrder Y)
      (v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder_nodup Y)
      (v13RealLinearSmallNoTargetRowsCNFFormula_satisfiable Y)

/-- The recovered bit-fixing witness reads the fixed public message.  This is
the P=NP-conditional upper side: the hidden gauge coordinate may be chosen by
search, but the no-target-row equations force the message readout. -/
theorem v13RealLinearSmallNoTargetRowsCNFSelfReduction_readout_eq_message
    (D : V13RealLinearSmallNoTargetRowsCNFPNPSATDecider)
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    v13RealLinearSmallNoTargetRowsCNFReadout
        (v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment D Y) =
      v13RealLinearSmallNoTargetRowsCNFMessage Y :=
  v13RealLinearSmallNoTargetRowsCNFReadout_eq_message_of_valid
    (v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment_satisfies
      D Y)

/-- Any verifier-valid witness has the same readout as the bit-fixing witness
returned by the explicit P=NP-side search-to-decision decoder. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFSelfReduction_readout_eq_validWitness_readout
    (D : V13RealLinearSmallNoTargetRowsCNFPNPSATDecider)
    {Y : V13RealLinearSmallNoTargetRowsCNFPublic}
    {W : V13RealLinearSmallNoTargetRowsCNFWitness}
    (hW : v13RealLinearSmallNoTargetRowsCNFVerifier Y W) :
    v13RealLinearSmallNoTargetRowsCNFReadout
        (v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment D Y) =
      v13RealLinearSmallNoTargetRowsCNFReadout W := by
  calc
    v13RealLinearSmallNoTargetRowsCNFReadout
        (v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment D Y) =
        v13RealLinearSmallNoTargetRowsCNFMessage Y :=
      v13RealLinearSmallNoTargetRowsCNFSelfReduction_readout_eq_message D Y
    _ = v13RealLinearSmallNoTargetRowsCNFReadout W :=
      (v13RealLinearSmallNoTargetRowsCNFReadout_eq_message_of_valid hW).symm

/-- The concrete no-target-row formula variable cover omits the free hidden
gauge coordinate. -/
theorem v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder_no_hiddenGauge
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    (none : V13RealLinearSmallNoTargetRowsCNFVar) ∉
      v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder Y := by
  cases Y with
  | mk msg spare =>
      cases msg <;> cases spare <;>
        simp [v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder,
          v13RealLinearSmallNoTargetRowsCNFFormula,
          v13RealLinearSmallNoTargetRowsCNFXorClauses,
          ConcreteCNF.formulaVarCover, ConcreteCNF.formulaVars,
          ConcreteCNF.clauseVars, ConcreteCNF.dedupVars,
          ConcreteCNF.Literal.var,
          v13RealLinearSmallGaugeCNFMessageIndex,
          v13RealLinearSmallGaugeCNFSpareIndex,
          ConcreteCNF.unitClause, ConcreteCNF.unitLiteral]

/-- The explicit P=NP-side bit-fixing assignment leaves the unmentioned
hidden-gauge coordinate at the prefix-assignment default `false`. -/
theorem v13RealLinearSmallNoTargetRowsCNFSelfReduction_hiddenGauge_false
    (D : V13RealLinearSmallNoTargetRowsCNFPNPSATDecider)
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    v13RealLinearSmallNoTargetRowsCNFHiddenGauge
        (v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment D Y) =
      false := by
  unfold v13RealLinearSmallNoTargetRowsCNFHiddenGauge
  unfold v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment
  unfold realCNFBitFixAssignment
  apply CNFPrefix.assignment_eq_false_of_not_mem_keys
  have hkeys :
      (realCNFBitFixPrefix D
          (v13RealLinearSmallNoTargetRowsCNFFormula Y)
          (v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder Y)).map
          Prod.fst =
        v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder Y := by
    simpa [realCNFBitFixPrefix] using
      (realCNFBitFixPrefixAux_keys D
        (v13RealLinearSmallNoTargetRowsCNFFormula Y)
        ([] : List (V13RealLinearSmallNoTargetRowsCNFVar × Bool))
        (v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder Y))
  intro hmem
  exact
    v13RealLinearSmallNoTargetRowsCNFBitFixVarOrder_no_hiddenGauge Y
      (by simpa [hkeys] using hmem)

/-- The explicit P=NP-side bit-fixing assignment for the concrete
no-target-row CNF is exactly the canonical satisfying witness with hidden
gauge `false`. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment_eq_base_false
    (D : V13RealLinearSmallNoTargetRowsCNFPNPSATDecider)
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment D Y =
      v13RealLinearSmallNoTargetRowsCNFAssignment Y false := by
  funext v
  cases v with
  | none =>
      exact
        v13RealLinearSmallNoTargetRowsCNFSelfReduction_hiddenGauge_false
          D Y
  | some j =>
      fin_cases j
      · simpa [v13RealLinearSmallNoTargetRowsCNFReadout,
          v13RealLinearSmallNoTargetRowsCNFAssignment,
          v13RealLinearSmallNoTargetRowsCNFMessage,
          v13RealLinearSmallGaugeCNFMessageIndex] using
          v13RealLinearSmallNoTargetRowsCNFSelfReduction_readout_eq_message
            D Y
      · have hsat :=
          v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment_satisfies
            D Y
        rcases v13RealLinearSmallNoTargetRowsCNFFormula_sat_iff.mp hsat with
          ⟨hspare, _hxor⟩
        simpa [v13RealLinearSmallNoTargetRowsCNFAssignment,
          v13RealLinearSmallGaugeCNFMessageIndex,
          v13RealLinearSmallGaugeCNFSpareIndex] using hspare

/-- SAT world recovered by bit-fixing under the explicit P=NP-side SAT
decider. -/
def v13RealLinearSmallNoTargetRowsCNFSATWorldOfSelfReduction
    (D : V13RealLinearSmallNoTargetRowsCNFPNPSATDecider)
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    V13RealLinearSmallNoTargetRowsCNFSATWorld where
  publicInput := Y
  assignment := v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment D Y
  sat :=
    v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment_satisfies D Y

/-- The self-reduction SAT world reads out exactly the fixed public message
of its no-target-row CNF instance. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFSATWorldOfSelfReduction_target_eq_message
    (D : V13RealLinearSmallNoTargetRowsCNFPNPSATDecider)
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldTarget
        (v13RealLinearSmallNoTargetRowsCNFSATWorldOfSelfReduction D Y) =
      v13RealLinearSmallNoTargetRowsCNFMessage Y := by
  simpa [v13RealLinearSmallNoTargetRowsCNFSATWorldOfSelfReduction,
    v13RealLinearSmallNoTargetRowsCNFSATWorldTarget] using
    v13RealLinearSmallNoTargetRowsCNFSelfReduction_readout_eq_message D Y

/-- Reifying the explicit P=NP-side bit-fixing witness gives exactly the
canonical small no-target-row SAT world with hidden gauge `false`. -/
theorem
    v13RealLinearSmallNoTargetRowsCNFSATWorldOfSelfReduction_eq_base_false
    (D : V13RealLinearSmallNoTargetRowsCNFPNPSATDecider)
    (Y : V13RealLinearSmallNoTargetRowsCNFPublic) :
    v13RealLinearSmallNoTargetRowsCNFSATWorldOfSelfReduction D Y =
      v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge Y false := by
  cases Y with
  | mk msg spare =>
      simp [v13RealLinearSmallNoTargetRowsCNFSATWorldOfSelfReduction,
        v13RealLinearSmallNoTargetRowsCNFSATWorldOfPublicGauge,
        v13RealLinearSmallNoTargetRowsCNFSelfReductionAssignment_eq_base_false]

/-- The concrete no-target-row self-reduction uses a fixed program skeleton
around the explicit SAT decider, so the associated `kpolyAt` model is constant
in the target-block count. -/
theorem v13RealLinearSmallNoTargetRowsCNFConstantDecoderKpolyAt_const
    (D : V13RealLinearSmallNoTargetRowsCNFPNPSATDecider)
    (targetBlocks targetBlocks' : Nat) :
    realCNFConstantDecoderKpolyAt D targetBlocks =
      realCNFConstantDecoderKpolyAt D targetBlocks' :=
  realCNFConstantDecoderKpolyAt_const D targetBlocks targetBlocks'

/-- Conditional upper-bound discharge for the concrete no-target-row CNF:
given the explicit P=NP-side SAT decider and a lower-framework regime
identifying `kpolyAt` with the fixed self-reduction decoder and `etaTimes t`
with a linear floor, the self-reduction upper inequality follows. -/
theorem v13RealLinearSmallNoTargetRowsCNF_selfReductionUpperHypothesis_givenPNP
    {F : CompressionLowerFramework}
    (D : V13RealLinearSmallNoTargetRowsCNFPNPSATDecider)
    (R : RealCNFConstantDecoderRegime F D) :
    SelfReductionUpperHypothesis F :=
  realCNF_selfReductionUpperHypothesis_givenPNP D R

/-- Semantic verifier for the explicit small gauge-CNF instance. -/
def v13RealLinearSmallGaugeCNFVerifier
    (msg : Bool) (W : V13RealLinearSmallGaugeCNFWitness) : Prop :=
  ConcreteCNF.IsSatFormula (v13RealLinearSmallGaugeCNFFormula msg) W

/-- Executable verifier for the explicit small gauge-CNF instance. -/
def v13RealLinearSmallGaugeCNFVerifierDecision
    (msg : Bool) (W : V13RealLinearSmallGaugeCNFWitness) : Bool :=
  decide
    (W (some v13RealLinearSmallGaugeCNFMessageIndex) = msg ∧
      W (some v13RealLinearSmallGaugeCNFSpareIndex) = false)

/-- Satisfaction of the explicit two-clause CNF is exactly the two locked
coordinate equalities. -/
theorem v13RealLinearSmallGaugeCNFFormula_sat_iff
    {msg : Bool} {W : V13RealLinearSmallGaugeCNFWitness} :
    v13RealLinearSmallGaugeCNFVerifier msg W ↔
      W (some v13RealLinearSmallGaugeCNFMessageIndex) = msg ∧
        W (some v13RealLinearSmallGaugeCNFSpareIndex) = false := by
  constructor
  · intro hW
    constructor
    · have hclause :
          ConcreteCNF.IsSatClause
            (ConcreteCNF.unitClause
              (some v13RealLinearSmallGaugeCNFMessageIndex) msg) W := by
        exact hW _ (by simp [v13RealLinearSmallGaugeCNFFormula])
      exact
        (ConcreteCNF.isSatClause_unitClause_iff W
          (some v13RealLinearSmallGaugeCNFMessageIndex) msg).mp hclause
    · have hclause :
          ConcreteCNF.IsSatClause
            (ConcreteCNF.unitClause
              (some v13RealLinearSmallGaugeCNFSpareIndex) false) W := by
        exact hW _ (by simp [v13RealLinearSmallGaugeCNFFormula])
      exact
        (ConcreteCNF.isSatClause_unitClause_iff W
          (some v13RealLinearSmallGaugeCNFSpareIndex) false).mp hclause
  · intro hLocked clause hclause
    simp [v13RealLinearSmallGaugeCNFFormula] at hclause
    rcases hclause with hclause | hclause
    · rw [hclause]
      exact
        (ConcreteCNF.isSatClause_unitClause_iff W
          (some v13RealLinearSmallGaugeCNFMessageIndex) msg).mpr
          hLocked.1
    · rw [hclause]
      exact
        (ConcreteCNF.isSatClause_unitClause_iff W
          (some v13RealLinearSmallGaugeCNFSpareIndex) false).mpr
          hLocked.2

/-- The executable verifier decides the semantic verifier. -/
theorem v13RealLinearSmallGaugeCNFVerifierDecision_correct
    {msg : Bool} {W : V13RealLinearSmallGaugeCNFWitness} :
    v13RealLinearSmallGaugeCNFVerifierDecision msg W = true ↔
      v13RealLinearSmallGaugeCNFVerifier msg W := by
  rw [v13RealLinearSmallGaugeCNFVerifierDecision, decide_eq_true_iff]
  exact v13RealLinearSmallGaugeCNFFormula_sat_iff.symm

/-- Canonical satisfying assignment with an arbitrary hidden gauge bit. -/
def v13RealLinearSmallGaugeCNFAssignment
    (msg gauge : Bool) : V13RealLinearSmallGaugeCNFWitness
  | some j =>
      if j = v13RealLinearSmallGaugeCNFMessageIndex then
        msg
      else
        false
  | none => gauge

@[simp] theorem v13RealLinearSmallGaugeCNFAssignment_message
    (msg gauge : Bool) :
    v13RealLinearSmallGaugeCNFAssignment msg gauge
        (some v13RealLinearSmallGaugeCNFMessageIndex) = msg := by
  simp [v13RealLinearSmallGaugeCNFAssignment]

@[simp] theorem v13RealLinearSmallGaugeCNFAssignment_spare
    (msg gauge : Bool) :
    v13RealLinearSmallGaugeCNFAssignment msg gauge
        (some v13RealLinearSmallGaugeCNFSpareIndex) = false := by
  simp [v13RealLinearSmallGaugeCNFAssignment,
    v13RealLinearSmallGaugeCNFMessageIndex,
    v13RealLinearSmallGaugeCNFSpareIndex]

@[simp] theorem v13RealLinearSmallGaugeCNFAssignment_hiddenGauge
    (msg gauge : Bool) :
    v13RealLinearSmallGaugeCNFAssignment msg gauge none = gauge :=
  rfl

/-- The canonical assignment satisfies the explicit small CNF for either
hidden gauge bit. -/
theorem v13RealLinearSmallGaugeCNFFormula_satisfied_assignment
    (msg gauge : Bool) :
    v13RealLinearSmallGaugeCNFVerifier msg
      (v13RealLinearSmallGaugeCNFAssignment msg gauge) := by
  exact v13RealLinearSmallGaugeCNFFormula_sat_iff.mpr
    ⟨v13RealLinearSmallGaugeCNFAssignment_message msg gauge,
      v13RealLinearSmallGaugeCNFAssignment_spare msg gauge⟩

/-- Fixed readout for the explicit small CNF: read the selected locked
coordinate. -/
def v13RealLinearSmallGaugeCNFReadout
    (W : V13RealLinearSmallGaugeCNFWitness) : Bool :=
  W (some v13RealLinearSmallGaugeCNFMessageIndex)

/-- Any verifier-valid witness for the small concrete CNF reads the public
message. -/
theorem v13RealLinearSmallGaugeCNFReadout_eq_message_of_valid
    {msg : Bool} {W : V13RealLinearSmallGaugeCNFWitness}
    (hW : v13RealLinearSmallGaugeCNFVerifier msg W) :
    v13RealLinearSmallGaugeCNFReadout W =
      v13RealLinearSmallGaugeCNFMessage msg :=
  (v13RealLinearSmallGaugeCNFFormula_sat_iff.mp hW).1

/-- The explicit small real-linear gauge-CNF instance is single-message:
hidden gauge assignments may vary, but all satisfying witnesses have the same
readout. -/
theorem v13RealLinearSmallGaugeCNF_singleMessage
    (msg : Bool) :
    SingleMessageReadout
      (v13RealLinearSmallGaugeCNFVerifier msg)
      v13RealLinearSmallGaugeCNFReadout := by
  intro W W' hW hW'
  calc
    v13RealLinearSmallGaugeCNFReadout W =
        v13RealLinearSmallGaugeCNFMessage msg :=
      v13RealLinearSmallGaugeCNFReadout_eq_message_of_valid hW
    _ = v13RealLinearSmallGaugeCNFReadout W' :=
      (v13RealLinearSmallGaugeCNFReadout_eq_message_of_valid hW').symm

/-! ## Global small real-linear gauge-CNF SAT-world surface -/

/-- Global SAT worlds for the explicit small real-linear gauge-CNF ensemble:
the public message bit varies, and the witness is any verifier-valid
satisfying assignment, not just the canonical representative. -/
structure V13RealLinearSmallGaugeCNFSATWorld where
  msg : Bool
  assignment : V13RealLinearSmallGaugeCNFWitness
  sat : v13RealLinearSmallGaugeCNFVerifier msg assignment

/-- Public input for the global SAT-world surface: the concrete public
message bit selecting the small CNF instance. -/
def v13RealLinearSmallGaugeCNFSATWorldPublicInput
    (omega : V13RealLinearSmallGaugeCNFSATWorld) : Bool :=
  omega.msg

/-- Target readout on global SAT worlds, computed from the carried satisfying
witness. -/
def v13RealLinearSmallGaugeCNFSATWorldTarget
    (omega : V13RealLinearSmallGaugeCNFSATWorld) : Bool :=
  v13RealLinearSmallGaugeCNFReadout omega.assignment

/-- Every global SAT world reads the fixed public message of its CNF
instance. -/
theorem v13RealLinearSmallGaugeCNFSATWorldTarget_eq_message
    (omega : V13RealLinearSmallGaugeCNFSATWorld) :
    v13RealLinearSmallGaugeCNFSATWorldTarget omega =
      v13RealLinearSmallGaugeCNFMessage omega.msg :=
  v13RealLinearSmallGaugeCNFReadout_eq_message_of_valid omega.sat

/-- Structural `singleMessage` transfer for the global SAT-world surface:
inside one public small CNF instance, all verifier-valid satisfying witnesses
have the same fixed message readout. -/
theorem v13RealLinearSmallGaugeCNFSATWorld_singleMessage :
    ∀ omega₀ omega₁ : V13RealLinearSmallGaugeCNFSATWorld,
      v13RealLinearSmallGaugeCNFSATWorldPublicInput omega₀ =
        v13RealLinearSmallGaugeCNFSATWorldPublicInput omega₁ ->
        v13RealLinearSmallGaugeCNFSATWorldTarget omega₀ =
          v13RealLinearSmallGaugeCNFSATWorldTarget omega₁ := by
  intro omega₀ omega₁ hPublic
  rw [v13RealLinearSmallGaugeCNFSATWorldTarget_eq_message omega₀,
    v13RealLinearSmallGaugeCNFSATWorldTarget_eq_message omega₁]
  exact congrArg v13RealLinearSmallGaugeCNFMessage hPublic

/-- Target-blind neutral skeleton for global SAT worlds: retain the hidden
gauge bit carried by the satisfying witness and omit the public message. -/
def v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton
    (omega : V13RealLinearSmallGaugeCNFSATWorld) : Bool :=
  omega.assignment none

/-- Opposite support for SAT worlds pairs verifier-valid worlds with opposite
public messages but the same hidden gauge bit. -/
def v13RealLinearSmallGaugeCNFSATWorldOppositeSupport
    (omega₀ omega₁ : V13RealLinearSmallGaugeCNFSATWorld) : Prop :=
  v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton omega₀ =
      v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton omega₁ ∧
    omega₀.msg = false ∧ omega₁.msg = true

/-- The hidden-gauge neutral skeleton is pair-neutral across supported
opposite-message SAT-world pairs. -/
theorem v13RealLinearSmallGaugeCNFSATWorld_pairNeutral :
    PairNeutral
      v13RealLinearSmallGaugeCNFSATWorldOppositeSupport
      v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton := by
  intro omega₀ omega₁ hSupport
  exact hSupport.1

/-- The SAT-world surface has an explicit opposite-message pair in the same
hidden-gauge fiber. -/
theorem v13RealLinearSmallGaugeCNFSATWorld_hasMessageOppositePair :
    HasMessageOppositePair
      v13RealLinearSmallGaugeCNFSATWorldOppositeSupport
      v13RealLinearSmallGaugeCNFSATWorldTarget := by
  let omegaFalse : V13RealLinearSmallGaugeCNFSATWorld :=
    { msg := false
      assignment := v13RealLinearSmallGaugeCNFAssignment false false
      sat := v13RealLinearSmallGaugeCNFFormula_satisfied_assignment
        false false }
  let omegaTrue : V13RealLinearSmallGaugeCNFSATWorld :=
    { msg := true
      assignment := v13RealLinearSmallGaugeCNFAssignment true false
      sat := v13RealLinearSmallGaugeCNFFormula_satisfied_assignment
        true false }
  refine ⟨omegaFalse, omegaTrue, ?_, ?_, ?_⟩
  · simp [omegaFalse, omegaTrue,
      v13RealLinearSmallGaugeCNFSATWorldOppositeSupport,
      v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton,
      v13RealLinearSmallGaugeCNFAssignment]
  · simp [omegaFalse, v13RealLinearSmallGaugeCNFSATWorldTarget,
      v13RealLinearSmallGaugeCNFReadout,
      v13RealLinearSmallGaugeCNFAssignment]
  · simp [omegaTrue, v13RealLinearSmallGaugeCNFSATWorldTarget,
      v13RealLinearSmallGaugeCNFReadout,
      v13RealLinearSmallGaugeCNFAssignment]

/-- Structural `noPublicTargetTags` transfer for global SAT worlds: the hidden
gauge skeleton is target-blind, yet the surface contains same-skeleton worlds
with opposite fixed message readouts. -/
theorem v13RealLinearSmallGaugeCNFSATWorld_noPublicTargetTags :
    PairNeutral
        v13RealLinearSmallGaugeCNFSATWorldOppositeSupport
        v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton ∧
      HasMessageOppositePair
        v13RealLinearSmallGaugeCNFSATWorldOppositeSupport
        v13RealLinearSmallGaugeCNFSATWorldTarget ∧
        ¬ ∃ f : Bool -> Bool,
          ∀ omega : V13RealLinearSmallGaugeCNFSATWorld,
            v13RealLinearSmallGaugeCNFSATWorldTarget omega =
              f (v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton omega) := by
  have hPair :
      PairNeutral
        v13RealLinearSmallGaugeCNFSATWorldOppositeSupport
        v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton :=
    v13RealLinearSmallGaugeCNFSATWorld_pairNeutral
  have hOpp :
      HasMessageOppositePair
        v13RealLinearSmallGaugeCNFSATWorldOppositeSupport
        v13RealLinearSmallGaugeCNFSATWorldTarget :=
    v13RealLinearSmallGaugeCNFSATWorld_hasMessageOppositePair
  exact
    ⟨hPair, hOpp,
      neutralSkeleton_not_sufficient
        v13RealLinearSmallGaugeCNFSATWorldOppositeSupport
        v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton
        v13RealLinearSmallGaugeCNFSATWorldTarget
        hPair hOpp⟩

/-- Readout-level `noPublicReadoutTags` transfer for global SAT worlds:
no function of the target-blind hidden-gauge skeleton can predict the fixed
readout of every verifier-valid witness. -/
theorem v13RealLinearSmallGaugeCNFSATWorld_noPublicReadoutTags :
    ¬ ∃ f : Bool -> Bool,
      ∀ {msg : Bool} {W : V13RealLinearSmallGaugeCNFWitness},
        v13RealLinearSmallGaugeCNFVerifier msg W →
          v13RealLinearSmallGaugeCNFReadout W =
            f (W none) := by
  intro htag
  rcases htag with ⟨f, hf⟩
  have hNoTarget :
      ¬ ∃ f : Bool -> Bool,
        ∀ omega : V13RealLinearSmallGaugeCNFSATWorld,
          v13RealLinearSmallGaugeCNFSATWorldTarget omega =
            f
              (v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton omega) :=
    (v13RealLinearSmallGaugeCNFSATWorld_noPublicTargetTags).2.2
  exact hNoTarget
    ⟨f, by
      intro omega
      exact
        hf (msg := omega.msg) (W := omega.assignment) omega.sat⟩

/-- Canonical SAT world with a chosen public message and hidden gauge bit. -/
def v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge
    (msg gauge : Bool) : V13RealLinearSmallGaugeCNFSATWorld where
  msg := msg
  assignment := v13RealLinearSmallGaugeCNFAssignment msg gauge
  sat := v13RealLinearSmallGaugeCNFFormula_satisfied_assignment msg gauge

/-- Every verifier-valid SAT world is the canonical world with the same public
message and hidden-gauge coordinate. -/
theorem v13RealLinearSmallGaugeCNFSATWorld_eq_worldOfMessageGauge
    (omega : V13RealLinearSmallGaugeCNFSATWorld) :
    v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge
        omega.msg (omega.assignment none) = omega := by
  cases omega with
  | mk msg assignment sat =>
  simp [v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge]
  funext v
  cases v with
  | none =>
      rfl
  | some j =>
      rcases v13RealLinearSmallGaugeCNFFormula_sat_iff.mp sat with
        ⟨hmsg, hspare⟩
      fin_cases j
      · simpa [v13RealLinearSmallGaugeCNFAssignment,
          v13RealLinearSmallGaugeCNFMessageIndex] using hmsg.symm
      · simpa [v13RealLinearSmallGaugeCNFAssignment,
          v13RealLinearSmallGaugeCNFMessageIndex,
          v13RealLinearSmallGaugeCNFSpareIndex] using hspare.symm

/-- The SAT-world surface is exactly a public message bit together with a
hidden gauge bit. -/
def v13RealLinearSmallGaugeCNFSATWorldEquivBoolProd :
    V13RealLinearSmallGaugeCNFSATWorld ≃ Bool × Bool where
  toFun := fun omega => (omega.msg, omega.assignment none)
  invFun := fun data =>
    v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge data.1 data.2
  left_inv := by
    intro omega
    exact v13RealLinearSmallGaugeCNFSATWorld_eq_worldOfMessageGauge omega
  right_inv := by
    intro data
    cases data
    rfl

instance v13RealLinearSmallGaugeCNFSATWorldFintype :
    Fintype V13RealLinearSmallGaugeCNFSATWorld :=
  Fintype.ofEquiv (Bool × Bool)
    v13RealLinearSmallGaugeCNFSATWorldEquivBoolProd.symm

/-- History field for SAT worlds: observe only the hidden gauge bit, not the
public message bit. -/
def v13RealLinearSmallGaugeCNFSATWorldHistoryField :
    FiniteSigmaField V13RealLinearSmallGaugeCNFSATWorld where
  Atom := Bool
  atomDecidable := inferInstance
  atom := v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton

/-- The global SAT-world surface has four states. -/
theorem v13RealLinearSmallGaugeCNFSATWorld_card :
    Fintype.card V13RealLinearSmallGaugeCNFSATWorld = 4 := by
  calc
    Fintype.card V13RealLinearSmallGaugeCNFSATWorld =
        Fintype.card (Bool × Bool) :=
      Fintype.card_congr
        v13RealLinearSmallGaugeCNFSATWorldEquivBoolProd
    _ = 4 := by
      norm_num

/-- Target-true SAT worlds are exactly the two hidden gauge choices over the
true public message. -/
def v13RealLinearSmallGaugeCNFSATWorldTargetTrueEquivGauge :
    {omega : V13RealLinearSmallGaugeCNFSATWorld //
      v13RealLinearSmallGaugeCNFSATWorldTarget omega = true} ≃ Bool where
  toFun := fun omega =>
    v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton omega.val
  invFun := fun gauge =>
    ⟨v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge true gauge, by
      simp [v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge,
        v13RealLinearSmallGaugeCNFSATWorldTarget,
        v13RealLinearSmallGaugeCNFReadout,
        v13RealLinearSmallGaugeCNFAssignment]⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    have hmsg : omega.val.msg = true := by
      have htarget :=
        v13RealLinearSmallGaugeCNFSATWorldTarget_eq_message omega.val
      rw [omega.property] at htarget
      simpa [v13RealLinearSmallGaugeCNFMessage] using htarget.symm
    calc
      v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge true
          (v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton omega.val) =
          v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge
            omega.val.msg (omega.val.assignment none) := by
            simp [v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton, hmsg]
      _ = omega.val :=
          v13RealLinearSmallGaugeCNFSATWorld_eq_worldOfMessageGauge omega.val
  right_inv := by
    intro gauge
    rfl

/-- Correct SAT worlds for the constant-true decoder are target-true worlds. -/
def v13RealLinearSmallGaugeCNFSATWorldCorrectTrueEquivTargetTrue :
    {omega : V13RealLinearSmallGaugeCNFSATWorld //
      (fun _ : V13RealLinearSmallGaugeCNFSATWorld => true) omega =
        v13RealLinearSmallGaugeCNFSATWorldTarget omega} ≃
      {omega : V13RealLinearSmallGaugeCNFSATWorld //
        v13RealLinearSmallGaugeCNFSATWorldTarget omega = true} where
  toFun := fun omega => ⟨omega.val, omega.property.symm⟩
  invFun := fun omega => ⟨omega.val, omega.property.symm⟩
  left_inv := by
    intro omega
    cases omega
    rfl
  right_inv := by
    intro omega
    cases omega
    rfl

/-- There are two target-true SAT worlds. -/
theorem v13RealLinearSmallGaugeCNFSATWorldTarget_true_card :
    Fintype.card
        {omega : V13RealLinearSmallGaugeCNFSATWorld //
          v13RealLinearSmallGaugeCNFSATWorldTarget omega = true} = 2 := by
  calc
    Fintype.card
        {omega : V13RealLinearSmallGaugeCNFSATWorld //
          v13RealLinearSmallGaugeCNFSATWorldTarget omega = true} =
        Fintype.card Bool :=
      Fintype.card_congr
        v13RealLinearSmallGaugeCNFSATWorldTargetTrueEquivGauge
    _ = 2 := by
      norm_num

/-- The SAT-world target is balanced across the two public message bits and
the two hidden gauge states. -/
theorem v13RealLinearSmallGaugeCNFSATWorld_target_balanced :
    BalancedBit v13RealLinearSmallGaugeCNFSATWorldTarget := by
  unfold BalancedBit globalDecoderSuccess
  rw [Fintype.card_congr
    v13RealLinearSmallGaugeCNFSATWorldCorrectTrueEquivTargetTrue,
    v13RealLinearSmallGaugeCNFSATWorldTarget_true_card,
    v13RealLinearSmallGaugeCNFSATWorld_card]
  norm_num

/-- In a fixed hidden-gauge fiber, the target-true SAT world is unique. -/
def v13RealLinearSmallGaugeCNFSATWorldFiberTrueEquivUnit
    (gauge : Bool) :
    FiberTrue
        v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton
        v13RealLinearSmallGaugeCNFSATWorldTarget gauge ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ =>
    ⟨v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge true gauge, by
      simp [v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge,
        v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton,
        v13RealLinearSmallGaugeCNFSATWorldTarget,
        v13RealLinearSmallGaugeCNFReadout,
        v13RealLinearSmallGaugeCNFAssignment]⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    rcases omega.property with ⟨hgauge, htarget⟩
    have hmsg : omega.val.msg = true := by
      have htargetMsg :=
        v13RealLinearSmallGaugeCNFSATWorldTarget_eq_message omega.val
      rw [htarget] at htargetMsg
      simpa [v13RealLinearSmallGaugeCNFMessage] using htargetMsg.symm
    have hgauge' : gauge = omega.val.assignment none := by
      simpa [v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton] using hgauge.symm
    calc
      v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge true gauge =
          v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge
            omega.val.msg (omega.val.assignment none) := by
            simp [hmsg, hgauge']
      _ = omega.val :=
          v13RealLinearSmallGaugeCNFSATWorld_eq_worldOfMessageGauge omega.val
  right_inv := by
    intro unitValue
    cases unitValue
    rfl

/-- In a fixed hidden-gauge fiber, the target-false SAT world is unique. -/
def v13RealLinearSmallGaugeCNFSATWorldFiberFalseEquivUnit
    (gauge : Bool) :
    FiberFalse
        v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton
        v13RealLinearSmallGaugeCNFSATWorldTarget gauge ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ =>
    ⟨v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge false gauge, by
      simp [v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge,
        v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton,
        v13RealLinearSmallGaugeCNFSATWorldTarget,
        v13RealLinearSmallGaugeCNFReadout,
        v13RealLinearSmallGaugeCNFAssignment]⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    rcases omega.property with ⟨hgauge, htarget⟩
    have hmsg : omega.val.msg = false := by
      have htargetMsg :=
        v13RealLinearSmallGaugeCNFSATWorldTarget_eq_message omega.val
      rw [htarget] at htargetMsg
      simpa [v13RealLinearSmallGaugeCNFMessage] using htargetMsg.symm
    have hgauge' : gauge = omega.val.assignment none := by
      simpa [v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton] using hgauge.symm
    calc
      v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge false gauge =
          v13RealLinearSmallGaugeCNFSATWorldOfMessageGauge
            omega.val.msg (omega.val.assignment none) := by
            simp [hmsg, hgauge']
      _ = omega.val :=
          v13RealLinearSmallGaugeCNFSATWorld_eq_worldOfMessageGauge omega.val
  right_inv := by
    intro unitValue
    cases unitValue
    rfl

/-- The hidden-gauge SAT-world history field is balanced: conditioning on
either hidden-gauge value leaves one false-message and one true-message world. -/
theorem
    v13RealLinearSmallGaugeCNFSATWorld_historyField_balancedConditioning :
    BalancedConditioning
      v13RealLinearSmallGaugeCNFSATWorldHistoryField
      v13RealLinearSmallGaugeCNFSATWorldTarget := by
  change Neutral
    v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton
    v13RealLinearSmallGaugeCNFSATWorldTarget
  intro gauge
  calc
    Fintype.card
        (FiberTrue
          v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton
          v13RealLinearSmallGaugeCNFSATWorldTarget gauge) =
        Fintype.card Unit :=
      Fintype.card_congr
        (v13RealLinearSmallGaugeCNFSATWorldFiberTrueEquivUnit gauge)
    _ = Fintype.card Unit := rfl
    _ =
        Fintype.card
          (FiberFalse
            v13RealLinearSmallGaugeCNFSATWorldNeutralSkeleton
            v13RealLinearSmallGaugeCNFSATWorldTarget gauge) :=
      (Fintype.card_congr
        (v13RealLinearSmallGaugeCNFSATWorldFiberFalseEquivUnit gauge)).symm

/-- Structural `admissibleHistories` transfer for global SAT worlds.  The
surface over both public message bits is balanced, and the hidden-gauge history
field is target-neutral. -/
theorem v13RealLinearSmallGaugeCNFSATWorld_admissibleHistories :
    BalancedBit v13RealLinearSmallGaugeCNFSATWorldTarget ∧
      BalancedConditioning
        v13RealLinearSmallGaugeCNFSATWorldHistoryField
        v13RealLinearSmallGaugeCNFSATWorldTarget :=
  ⟨v13RealLinearSmallGaugeCNFSATWorld_target_balanced,
    v13RealLinearSmallGaugeCNFSATWorld_historyField_balancedConditioning⟩

/-- Hidden gauge readout for the explicit small real-linear gauge-CNF
instance. -/
def v13RealLinearSmallGaugeCNFHiddenGauge
    (W : V13RealLinearSmallGaugeCNFWitness) : Bool :=
  W none

/-- The explicit small instance uses the same hidden-gauge flip as the general
real-linear gauge-CNF family. -/
def v13RealLinearSmallGaugeCNFGaugeAction
    (gamma : Bool) (W : V13RealLinearSmallGaugeCNFWitness) :
    V13RealLinearSmallGaugeCNFWitness :=
  v13RealLinearGaugeCNFGaugeAction gamma W

/-- The hidden-gauge action preserves the two locked clauses of the explicit
small CNF. -/
theorem v13RealLinearSmallGaugeCNFGaugeAction_preserves_verifier
    (gamma : Bool) {msg : Bool} {W : V13RealLinearSmallGaugeCNFWitness}
    (hW : v13RealLinearSmallGaugeCNFVerifier msg W) :
    v13RealLinearSmallGaugeCNFVerifier msg
      (v13RealLinearSmallGaugeCNFGaugeAction gamma W) := by
  rcases v13RealLinearSmallGaugeCNFFormula_sat_iff.mp hW with
    ⟨hmsg, hspare⟩
  exact v13RealLinearSmallGaugeCNFFormula_sat_iff.mpr
    ⟨by
      simpa [v13RealLinearSmallGaugeCNFGaugeAction] using hmsg,
     by
      simpa [v13RealLinearSmallGaugeCNFGaugeAction] using hspare⟩

/-- The hidden-gauge action preserves the fixed message readout. -/
theorem v13RealLinearSmallGaugeCNFGaugeAction_preserves_readout
    (gamma : Bool) (W : V13RealLinearSmallGaugeCNFWitness) :
    v13RealLinearSmallGaugeCNFReadout
        (v13RealLinearSmallGaugeCNFGaugeAction gamma W) =
      v13RealLinearSmallGaugeCNFReadout W :=
  rfl

/-- Acting by `true` flips the hidden gauge coordinate. -/
theorem v13RealLinearSmallGaugeCNFGaugeAction_hidden_true
    (W : V13RealLinearSmallGaugeCNFWitness) :
    v13RealLinearSmallGaugeCNFHiddenGauge
        (v13RealLinearSmallGaugeCNFGaugeAction true W) =
      !v13RealLinearSmallGaugeCNFHiddenGauge W :=
  rfl

/-- The concrete hidden-gauge action changes the free coordinate by xor with
the acting Boolean gauge element. -/
theorem v13RealLinearSmallGaugeCNFGaugeAction_hiddenGauge
    (gamma : Bool) (W : V13RealLinearSmallGaugeCNFWitness) :
    v13RealLinearSmallGaugeCNFHiddenGauge
        (v13RealLinearSmallGaugeCNFGaugeAction gamma W) =
      (gamma ^^ v13RealLinearSmallGaugeCNFHiddenGauge W) := by
  simpa [v13RealLinearSmallGaugeCNFHiddenGauge,
    v13RealLinearSmallGaugeCNFGaugeAction,
    v13RealLinearGaugeCNFHiddenGauge] using
    v13RealLinearGaugeCNFGaugeAction_hiddenGauge gamma W

@[simp] theorem v13RealLinearSmallGaugeCNFGaugeAction_false
    (W : V13RealLinearSmallGaugeCNFWitness) :
    v13RealLinearSmallGaugeCNFGaugeAction false W = W := by
  simp [v13RealLinearSmallGaugeCNFGaugeAction]

/-- Concrete small-gauge witness actions compose by xor. -/
@[simp] theorem v13RealLinearSmallGaugeCNFGaugeAction_xor
    (gamma delta : Bool) (W : V13RealLinearSmallGaugeCNFWitness) :
    v13RealLinearSmallGaugeCNFGaugeAction gamma
        (v13RealLinearSmallGaugeCNFGaugeAction delta W) =
      v13RealLinearSmallGaugeCNFGaugeAction (gamma ^^ delta) W := by
  simp [v13RealLinearSmallGaugeCNFGaugeAction]

/-- The nontrivial witness-level gauge element changes every concrete small
gauge-CNF witness by flipping its free hidden coordinate. -/
theorem v13RealLinearSmallGaugeCNFGaugeAction_true_ne
    (W : V13RealLinearSmallGaugeCNFWitness) :
    v13RealLinearSmallGaugeCNFGaugeAction true W ≠ W := by
  intro hfixed
  have hhidden :=
    congrArg v13RealLinearSmallGaugeCNFHiddenGauge hfixed
  rw [v13RealLinearSmallGaugeCNFGaugeAction_hiddenGauge] at hhidden
  cases h : v13RealLinearSmallGaugeCNFHiddenGauge W <;>
    simp [h] at hhidden

/-- The concrete small-gauge witness action is free: only `false` fixes a
witness. -/
theorem v13RealLinearSmallGaugeCNFGaugeAction_eq_self_iff
    (gamma : Bool) (W : V13RealLinearSmallGaugeCNFWitness) :
    v13RealLinearSmallGaugeCNFGaugeAction gamma W = W ↔
      gamma = false := by
  cases gamma
  · simp
  · constructor
    · intro hfixed
      exact False.elim
        (v13RealLinearSmallGaugeCNFGaugeAction_true_ne W hfixed)
    · intro hfalse
      cases hfalse

/-- The hidden-gauge action is nontrivial on satisfying witnesses for either
public message bit. -/
theorem v13RealLinearSmallGaugeCNFGaugeAction_nontrivial
    (msg : Bool) :
    ∃ W : V13RealLinearSmallGaugeCNFWitness,
      v13RealLinearSmallGaugeCNFVerifier msg W ∧
        v13RealLinearSmallGaugeCNFGaugeAction true W ≠ W := by
  let W := v13RealLinearSmallGaugeCNFAssignment msg false
  refine
    ⟨W, v13RealLinearSmallGaugeCNFFormula_satisfied_assignment msg false,
      ?_⟩
  intro hfixed
  have hcoord := congrFun hfixed none
  simp [W, v13RealLinearSmallGaugeCNFGaugeAction,
    v13RealLinearGaugeCNFGaugeAction] at hcoord

/-- A valid world for the explicit small real-linear gauge-CNF instance is a
satisfying assignment for the chosen public message bit. -/
structure V13RealLinearSmallGaugeCNFWorld (msg : Bool) where
  assignment : V13RealLinearSmallGaugeCNFWitness
  sat : v13RealLinearSmallGaugeCNFVerifier msg assignment

/-- Canonical valid world with a chosen hidden gauge bit. -/
def v13RealLinearSmallGaugeCNFWorldOfGauge
    (msg gauge : Bool) : V13RealLinearSmallGaugeCNFWorld msg where
  assignment := v13RealLinearSmallGaugeCNFAssignment msg gauge
  sat := v13RealLinearSmallGaugeCNFFormula_satisfied_assignment msg gauge

/-- Target readout on valid small gauge-CNF worlds. -/
def v13RealLinearSmallGaugeCNFTarget {msg : Bool}
    (omega : V13RealLinearSmallGaugeCNFWorld msg) : Bool :=
  v13RealLinearSmallGaugeCNFReadout omega.assignment

/-- Hidden gauge readout on valid small gauge-CNF worlds. -/
def v13RealLinearSmallGaugeCNFWorldHiddenGauge {msg : Bool}
    (omega : V13RealLinearSmallGaugeCNFWorld msg) : Bool :=
  v13RealLinearSmallGaugeCNFHiddenGauge omega.assignment

/-- Hidden-gauge action on valid small gauge-CNF worlds. -/
def v13RealLinearSmallGaugeCNFWorldGaugeAction {msg : Bool}
    (gamma : Bool) (omega : V13RealLinearSmallGaugeCNFWorld msg) :
    V13RealLinearSmallGaugeCNFWorld msg where
  assignment := v13RealLinearSmallGaugeCNFGaugeAction gamma omega.assignment
  sat := v13RealLinearSmallGaugeCNFGaugeAction_preserves_verifier
    gamma omega.sat

/-- The world-level hidden-gauge action preserves target readout. -/
theorem v13RealLinearSmallGaugeCNFWorldGaugeAction_preserves_target
    {msg : Bool} (gamma : Bool)
    (omega : V13RealLinearSmallGaugeCNFWorld msg) :
    v13RealLinearSmallGaugeCNFTarget
        (v13RealLinearSmallGaugeCNFWorldGaugeAction gamma omega) =
      v13RealLinearSmallGaugeCNFTarget omega :=
  v13RealLinearSmallGaugeCNFGaugeAction_preserves_readout
    gamma omega.assignment

/-- Acting by `true` flips the world-level hidden gauge coordinate. -/
theorem v13RealLinearSmallGaugeCNFWorldGaugeAction_hidden_true
    {msg : Bool} (omega : V13RealLinearSmallGaugeCNFWorld msg) :
    v13RealLinearSmallGaugeCNFWorldHiddenGauge
        (v13RealLinearSmallGaugeCNFWorldGaugeAction true omega) =
      !v13RealLinearSmallGaugeCNFWorldHiddenGauge omega :=
  rfl

/-- Acting on a valid small gauge-CNF world xors the hidden-gauge coordinate
with the acting Boolean gauge element. -/
theorem v13RealLinearSmallGaugeCNFWorldGaugeAction_hiddenGauge
    {msg : Bool} (gamma : Bool)
    (omega : V13RealLinearSmallGaugeCNFWorld msg) :
    v13RealLinearSmallGaugeCNFWorldHiddenGauge
        (v13RealLinearSmallGaugeCNFWorldGaugeAction gamma omega) =
      (gamma ^^
        v13RealLinearSmallGaugeCNFWorldHiddenGauge omega) := by
  exact
    v13RealLinearSmallGaugeCNFGaugeAction_hiddenGauge
      gamma omega.assignment

@[simp] theorem v13RealLinearSmallGaugeCNFWorldGaugeAction_false
    {msg : Bool} (omega : V13RealLinearSmallGaugeCNFWorld msg) :
    v13RealLinearSmallGaugeCNFWorldGaugeAction false omega = omega := by
  cases omega with
  | mk assignment sat =>
      simp [v13RealLinearSmallGaugeCNFWorldGaugeAction,
        v13RealLinearSmallGaugeCNFGaugeAction]

/-- Valid small gauge-CNF world actions compose by xor. -/
@[simp] theorem v13RealLinearSmallGaugeCNFWorldGaugeAction_xor
    {msg : Bool} (gamma delta : Bool)
    (omega : V13RealLinearSmallGaugeCNFWorld msg) :
    v13RealLinearSmallGaugeCNFWorldGaugeAction gamma
        (v13RealLinearSmallGaugeCNFWorldGaugeAction delta omega) =
      v13RealLinearSmallGaugeCNFWorldGaugeAction
        (gamma ^^ delta) omega := by
  cases omega with
  | mk assignment sat =>
      simp [v13RealLinearSmallGaugeCNFWorldGaugeAction,
        v13RealLinearSmallGaugeCNFGaugeAction]

/-- The nontrivial gauge element changes every valid small gauge-CNF world by
flipping its free hidden coordinate. -/
theorem v13RealLinearSmallGaugeCNFWorldGaugeAction_true_ne
    {msg : Bool} (omega : V13RealLinearSmallGaugeCNFWorld msg) :
    v13RealLinearSmallGaugeCNFWorldGaugeAction true omega ≠
      omega := by
  intro hfixed
  have hhidden :=
    congrArg v13RealLinearSmallGaugeCNFWorldHiddenGauge hfixed
  rw [v13RealLinearSmallGaugeCNFWorldGaugeAction_hiddenGauge] at hhidden
  cases h :
      v13RealLinearSmallGaugeCNFWorldHiddenGauge omega <;>
    simp [h] at hhidden

/-- The valid-world small gauge-CNF action is free: only `false` fixes a
world. -/
theorem v13RealLinearSmallGaugeCNFWorldGaugeAction_eq_self_iff
    {msg : Bool} (gamma : Bool)
    (omega : V13RealLinearSmallGaugeCNFWorld msg) :
    v13RealLinearSmallGaugeCNFWorldGaugeAction gamma omega = omega ↔
      gamma = false := by
  cases gamma
  · simp
  · constructor
    · intro hfixed
      exact False.elim
        (v13RealLinearSmallGaugeCNFWorldGaugeAction_true_ne omega hfixed)
    · intro hfalse
      cases hfalse

/-- Neutral evidence atoms for the explicit small gauge-CNF surface. -/
abbrev V13RealLinearSmallGaugeCNFNeutral :=
  Unit

/-- Safe evidence atoms for the explicit small gauge-CNF surface. -/
abbrev V13RealLinearSmallGaugeCNFSafe :=
  Unit

/-- The concrete gauge family is the Boolean hidden-gauge flip. -/
abbrev V13RealLinearSmallGaugeCNFGauge :=
  Bool

/-! ## Global small real-linear gauge-CNF SAT-world hidden-gauge product -/

/-- Hidden-gauge action on global SAT worlds: preserve the public small CNF
instance and apply the concrete verifier-preserving hidden-gauge flip to the
carried satisfying witness. -/
def v13RealLinearSmallGaugeCNFSATWorldGaugeAction
    (gamma : Bool) (omega : V13RealLinearSmallGaugeCNFSATWorld) :
    V13RealLinearSmallGaugeCNFSATWorld where
  msg := omega.msg
  assignment := v13RealLinearSmallGaugeCNFGaugeAction gamma omega.assignment
  sat := v13RealLinearSmallGaugeCNFGaugeAction_preserves_verifier
    gamma omega.sat

/-- The SAT-world hidden-gauge action preserves the public CNF instance. -/
theorem v13RealLinearSmallGaugeCNFSATWorldGaugeAction_publicInput
    (gamma : Bool) (omega : V13RealLinearSmallGaugeCNFSATWorld) :
    v13RealLinearSmallGaugeCNFSATWorldPublicInput
        (v13RealLinearSmallGaugeCNFSATWorldGaugeAction gamma omega) =
      v13RealLinearSmallGaugeCNFSATWorldPublicInput omega :=
  rfl

/-- The SAT-world hidden-gauge action preserves the message readout. -/
theorem v13RealLinearSmallGaugeCNFSATWorldGaugeAction_preserves_target
    (gamma : Bool) (omega : V13RealLinearSmallGaugeCNFSATWorld) :
    v13RealLinearSmallGaugeCNFSATWorldTarget
        (v13RealLinearSmallGaugeCNFSATWorldGaugeAction gamma omega) =
      v13RealLinearSmallGaugeCNFSATWorldTarget omega :=
  v13RealLinearSmallGaugeCNFGaugeAction_preserves_readout
    gamma omega.assignment

/-- Gauge satisfaction for the SAT-world surface is target preservation under
the concrete hidden-gauge action on satisfying witnesses. -/
def v13RealLinearSmallGaugeCNFSATWorldGaugeSat
    (gamma : V13RealLinearSmallGaugeCNFGauge)
    (omega : V13RealLinearSmallGaugeCNFSATWorld) : Prop :=
  v13RealLinearSmallGaugeCNFSATWorldTarget
      (v13RealLinearSmallGaugeCNFSATWorldGaugeAction gamma omega) =
    v13RealLinearSmallGaugeCNFSATWorldTarget omega

/-- Evidence semantics for the global small real-linear gauge-CNF SAT-world
surface. -/
def v13RealLinearSmallGaugeCNFSATWorldSemantics :
    EvidenceSemantics
      V13RealLinearSmallGaugeCNFSATWorld
      V13RealLinearSmallGaugeCNFNeutral
      V13RealLinearSmallGaugeCNFSafe
      V13RealLinearSmallGaugeCNFGauge where
  neutralSat := fun _ _ => True
  safeSat := fun _ _ => True
  gaugeSat := v13RealLinearSmallGaugeCNFSATWorldGaugeSat

/-- Structural `atomCompleteness` transfer for the global SAT-world small
real-linear gauge-CNF surface: CD-ENF normalization preserves the concrete
SAT-world evidence semantics. -/
theorem v13RealLinearSmallGaugeCNFSATWorld_atomCompleteness :
    ∀ E :
      RawEvidence
        V13RealLinearSmallGaugeCNFNeutral
        V13RealLinearSmallGaugeCNFSafe
        V13RealLinearSmallGaugeCNFGauge,
      v13RealLinearSmallGaugeCNFSATWorldSemantics.SatNormal (CDENF E) =
        v13RealLinearSmallGaugeCNFSATWorldSemantics.SatRaw E := by
  intro E
  exact CDENF_semantics v13RealLinearSmallGaugeCNFSATWorldSemantics E

/-- Structural `gaugeFaithfulness` transfer for the global SAT-world small
real-linear gauge-CNF surface: a raw gauge atom normalizes to exactly the
concrete hidden-gauge predicate on satisfying SAT worlds. -/
theorem v13RealLinearSmallGaugeCNFSATWorld_gaugeFaithfulness :
    ∀ gamma : V13RealLinearSmallGaugeCNFGauge,
      v13RealLinearSmallGaugeCNFSATWorldSemantics.SatNormal
          (CDENF (.gauge gamma)) =
        v13RealLinearSmallGaugeCNFSATWorldSemantics.gaugeSat gamma := by
  intro gamma
  rfl

/-- Structural `gaugePredicateTotal` transfer for the global SAT-world small
real-linear gauge-CNF surface.  Every hidden-gauge action is satisfied because
the action preserves verifier validity and the fixed message readout. -/
theorem v13RealLinearSmallGaugeCNFSATWorld_gaugePredicateTotal :
    ∀ gamma omega,
      v13RealLinearSmallGaugeCNFSATWorldSemantics.gaugeSat gamma omega := by
  intro gamma omega
  exact
    v13RealLinearSmallGaugeCNFSATWorldGaugeAction_preserves_target
      gamma omega

/-- Hidden-gauge coordinate on global small gauge-CNF SAT worlds. -/
def v13RealLinearSmallGaugeCNFSATWorldHiddenGauge
    (omega : V13RealLinearSmallGaugeCNFSATWorld) : Bool :=
  v13RealLinearSmallGaugeCNFHiddenGauge omega.assignment

/-- Acting on a global small gauge-CNF SAT world xors the hidden-gauge
coordinate with the acting Boolean gauge element. -/
@[simp] theorem v13RealLinearSmallGaugeCNFSATWorldGaugeAction_hiddenGauge
    (gamma : Bool) (omega : V13RealLinearSmallGaugeCNFSATWorld) :
    v13RealLinearSmallGaugeCNFSATWorldHiddenGauge
        (v13RealLinearSmallGaugeCNFSATWorldGaugeAction gamma omega) =
      (gamma ^^
        v13RealLinearSmallGaugeCNFSATWorldHiddenGauge omega) := by
  exact
    v13RealLinearSmallGaugeCNFGaugeAction_hiddenGauge
      gamma omega.assignment

/-- The false gauge element acts as the identity on global small gauge-CNF
SAT worlds. -/
@[simp] theorem v13RealLinearSmallGaugeCNFSATWorldGaugeAction_false
    (omega : V13RealLinearSmallGaugeCNFSATWorld) :
    v13RealLinearSmallGaugeCNFSATWorldGaugeAction false omega =
      omega := by
  cases omega with
  | mk msg assignment sat =>
      simp [v13RealLinearSmallGaugeCNFSATWorldGaugeAction,
        v13RealLinearSmallGaugeCNFGaugeAction]

/-- Global small gauge-CNF SAT-world actions compose by xor. -/
@[simp] theorem v13RealLinearSmallGaugeCNFSATWorldGaugeAction_xor
    (gamma delta : Bool)
    (omega : V13RealLinearSmallGaugeCNFSATWorld) :
    v13RealLinearSmallGaugeCNFSATWorldGaugeAction gamma
        (v13RealLinearSmallGaugeCNFSATWorldGaugeAction delta omega) =
      v13RealLinearSmallGaugeCNFSATWorldGaugeAction
        (gamma ^^ delta) omega := by
  cases omega with
  | mk msg assignment sat =>
      simp [v13RealLinearSmallGaugeCNFSATWorldGaugeAction,
        v13RealLinearSmallGaugeCNFGaugeAction]

/-- The nontrivial gauge element changes every global small gauge-CNF SAT
world by flipping its free hidden coordinate. -/
theorem v13RealLinearSmallGaugeCNFSATWorldGaugeAction_true_ne
    (omega : V13RealLinearSmallGaugeCNFSATWorld) :
    v13RealLinearSmallGaugeCNFSATWorldGaugeAction true omega ≠
      omega := by
  intro hfixed
  have hhidden :=
    congrArg v13RealLinearSmallGaugeCNFSATWorldHiddenGauge hfixed
  rw [v13RealLinearSmallGaugeCNFSATWorldGaugeAction_hiddenGauge]
    at hhidden
  cases h :
      v13RealLinearSmallGaugeCNFSATWorldHiddenGauge omega <;>
    simp [h] at hhidden

/-- The global small gauge-CNF SAT-world action is free: only `false` fixes a
world. -/
theorem v13RealLinearSmallGaugeCNFSATWorldGaugeAction_eq_self_iff
    (gamma : Bool) (omega : V13RealLinearSmallGaugeCNFSATWorld) :
    v13RealLinearSmallGaugeCNFSATWorldGaugeAction gamma omega =
      omega ↔ gamma = false := by
  cases gamma
  · simp
  · constructor
    · intro hfixed
      exact False.elim
        (v13RealLinearSmallGaugeCNFSATWorldGaugeAction_true_ne
          omega hfixed)
    · intro hfalse
      cases hfalse

/-- Explicit gauge-action data for the global small gauge-CNF SAT-world
surface. -/
def v13RealLinearSmallGaugeCNFSATWorldGaugeActionData :
    RealM4GaugeActionData
      V13RealLinearSmallGaugeCNFSATWorld
      Bool
      V13RealLinearSmallGaugeCNFNeutral
      V13RealLinearSmallGaugeCNFSafe
      V13RealLinearSmallGaugeCNFGauge
      v13RealLinearSmallGaugeCNFSATWorldTarget
      v13RealLinearSmallGaugeCNFSATWorldPublicInput
      v13RealLinearSmallGaugeCNFSATWorldSemantics where
  act := v13RealLinearSmallGaugeCNFSATWorldGaugeAction
  publicInvariant := by
    intro gamma omega
    exact
      v13RealLinearSmallGaugeCNFSATWorldGaugeAction_publicInput
        gamma omega
  targetInvariant := by
    intro gamma omega
    exact
      v13RealLinearSmallGaugeCNFSATWorldGaugeAction_preserves_target
        gamma omega
  gaugeSatisfied := v13RealLinearSmallGaugeCNFSATWorld_gaugePredicateTotal

/-- The explicit small gauge-CNF SAT-world action data projects the
`gaugePredicateTotal` structural field. -/
theorem
    v13RealLinearSmallGaugeCNFSATWorld_gaugePredicateTotal_fromActionData :
    ∀ gamma omega,
      v13RealLinearSmallGaugeCNFSATWorldSemantics.gaugeSat
        gamma omega :=
  RealM4GaugeActionData.gaugePredicateTotal
    v13RealLinearSmallGaugeCNFSATWorldGaugeActionData

/-- Gauge satisfaction for the explicit small surface is target preservation
under the concrete hidden-gauge action. -/
def v13RealLinearSmallGaugeCNFGaugeSat
    (msg : Bool) (gamma : V13RealLinearSmallGaugeCNFGauge)
    (omega : V13RealLinearSmallGaugeCNFWorld msg) : Prop :=
  v13RealLinearSmallGaugeCNFTarget
      (v13RealLinearSmallGaugeCNFWorldGaugeAction gamma omega) =
    v13RealLinearSmallGaugeCNFTarget omega

/-- Evidence semantics for the explicit small gauge-CNF surface. -/
def v13RealLinearSmallGaugeCNFSemantics
    (msg : Bool) :
    EvidenceSemantics
      (V13RealLinearSmallGaugeCNFWorld msg)
      V13RealLinearSmallGaugeCNFNeutral
      V13RealLinearSmallGaugeCNFSafe
      V13RealLinearSmallGaugeCNFGauge where
  neutralSat := fun _ _ => True
  safeSat := fun _ _ => True
  gaugeSat := v13RealLinearSmallGaugeCNFGaugeSat msg

/-- Structural `atomCompleteness` transfer for the explicit small
real-linear gauge-CNF surface: CD-ENF normalization preserves the concrete
evidence semantics. -/
theorem v13RealLinearSmallGaugeCNF_atomCompleteness
    (msg : Bool) :
    ∀ E :
      RawEvidence
        V13RealLinearSmallGaugeCNFNeutral
        V13RealLinearSmallGaugeCNFSafe
        V13RealLinearSmallGaugeCNFGauge,
      (v13RealLinearSmallGaugeCNFSemantics msg).SatNormal (CDENF E) =
        (v13RealLinearSmallGaugeCNFSemantics msg).SatRaw E := by
  intro E
  exact CDENF_semantics (v13RealLinearSmallGaugeCNFSemantics msg) E

/-- Structural `gaugeFaithfulness` transfer for the explicit small
real-linear gauge-CNF surface: a raw gauge atom normalizes to exactly the
concrete hidden-gauge predicate. -/
theorem v13RealLinearSmallGaugeCNF_gaugeFaithfulness
    (msg : Bool) :
    ∀ gamma : V13RealLinearSmallGaugeCNFGauge,
      (v13RealLinearSmallGaugeCNFSemantics msg).SatNormal
          (CDENF (.gauge gamma)) =
        (v13RealLinearSmallGaugeCNFSemantics msg).gaugeSat gamma := by
  intro gamma
  rfl

/-- Structural `gaugePredicateTotal` transfer for the explicit small
real-linear gauge-CNF instance: every Boolean gauge action is satisfied at
every verifier-valid world because it only flips the hidden gauge coordinate
and preserves the locked message readout. -/
theorem v13RealLinearSmallGaugeCNF_gaugePredicateTotal
    (msg : Bool) :
    ∀ gamma omega,
      (v13RealLinearSmallGaugeCNFSemantics msg).gaugeSat gamma omega := by
  intro gamma omega
  exact
    v13RealLinearSmallGaugeCNFWorldGaugeAction_preserves_target
      gamma omega

/-! ## Global two-message small real-linear gauge-CNF ensemble -/

/-- Global valid worlds for the explicit small real-linear gauge-CNF ensemble:
the public message bit varies, and the hidden gauge bit remains free.  The CNF
assignment attached below is the canonical satisfying assignment for this
public message and gauge bit. -/
structure V13RealLinearSmallGaugeCNFEnsembleWorld where
  msg : Bool
  gauge : Bool
deriving DecidableEq, Fintype

/-- Public input for the global small real-linear gauge-CNF ensemble: the
locked message bit selecting the concrete public CNF instance. -/
def v13RealLinearSmallGaugeCNFEnsemblePublicInput
    (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) : Bool :=
  omega.msg

/-- The satisfying CNF assignment represented by a global small-ensemble
world. -/
def v13RealLinearSmallGaugeCNFEnsembleAssignment
    (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) :
    V13RealLinearSmallGaugeCNFWitness :=
  v13RealLinearSmallGaugeCNFAssignment omega.msg omega.gauge

/-- Each global small-ensemble world carries a real satisfying assignment for
the corresponding concrete public message. -/
theorem v13RealLinearSmallGaugeCNFEnsembleAssignment_valid
    (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) :
    v13RealLinearSmallGaugeCNFVerifier omega.msg
      (v13RealLinearSmallGaugeCNFEnsembleAssignment omega) :=
  v13RealLinearSmallGaugeCNFFormula_satisfied_assignment
    omega.msg omega.gauge

/-- Target readout for the global small-ensemble world. -/
def v13RealLinearSmallGaugeCNFEnsembleTarget
    (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) : Bool :=
  v13RealLinearSmallGaugeCNFReadout
    (v13RealLinearSmallGaugeCNFEnsembleAssignment omega)

/-- The global target readout is the public message bit of the represented
small CNF instance. -/
theorem v13RealLinearSmallGaugeCNFEnsembleTarget_eq_message
    (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) :
    v13RealLinearSmallGaugeCNFEnsembleTarget omega =
      v13RealLinearSmallGaugeCNFMessage omega.msg := by
  cases omega
  simp [v13RealLinearSmallGaugeCNFEnsembleTarget,
    v13RealLinearSmallGaugeCNFEnsembleAssignment,
    v13RealLinearSmallGaugeCNFReadout,
    v13RealLinearSmallGaugeCNFMessage]

/-! ## Global small real-linear gauge-CNF single-message transfer -/

/-- Structural `singleMessage` transfer for the global two-message small
real-linear gauge-CNF ensemble.  Inside a fixed public CNF instance, varying
the hidden gauge bit does not change the target readout. -/
theorem v13RealLinearSmallGaugeCNFEnsemble_singleMessage :
    ∀ omega₀ omega₁ : V13RealLinearSmallGaugeCNFEnsembleWorld,
      v13RealLinearSmallGaugeCNFEnsemblePublicInput omega₀ =
        v13RealLinearSmallGaugeCNFEnsemblePublicInput omega₁ ->
        v13RealLinearSmallGaugeCNFEnsembleTarget omega₀ =
          v13RealLinearSmallGaugeCNFEnsembleTarget omega₁ := by
  intro omega₀ omega₁ hPublic
  rw [v13RealLinearSmallGaugeCNFEnsembleTarget_eq_message omega₀,
    v13RealLinearSmallGaugeCNFEnsembleTarget_eq_message omega₁]
  exact congrArg v13RealLinearSmallGaugeCNFMessage hPublic

/-! ## Global small real-linear gauge-CNF hidden-gauge-product transfer -/

/-- Hidden-gauge action on the global small real-linear gauge-CNF ensemble.
It preserves the public message bit and applies the concrete SAT-level
hidden-gauge flip to the represented witness assignment. -/
def v13RealLinearSmallGaugeCNFEnsembleGaugeAction
    (gamma : Bool) (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) :
    V13RealLinearSmallGaugeCNFEnsembleWorld where
  msg := omega.msg
  gauge := if gamma then !omega.gauge else omega.gauge

/-- Hidden-gauge coordinate on the global small real-linear gauge-CNF
ensemble. -/
def v13RealLinearSmallGaugeCNFEnsembleHiddenGauge
    (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) : Bool :=
  omega.gauge

/-- The global hidden-gauge action preserves the public message bit. -/
theorem v13RealLinearSmallGaugeCNFEnsembleGaugeAction_publicInput
    (gamma : Bool) (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) :
    v13RealLinearSmallGaugeCNFEnsemblePublicInput
        (v13RealLinearSmallGaugeCNFEnsembleGaugeAction gamma omega) =
      v13RealLinearSmallGaugeCNFEnsemblePublicInput omega :=
  rfl

/-- The global hidden-gauge action xors the hidden coordinate with the acting
Boolean gauge element. -/
theorem v13RealLinearSmallGaugeCNFEnsembleGaugeAction_hiddenGauge
    (gamma : Bool) (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) :
    v13RealLinearSmallGaugeCNFEnsembleHiddenGauge
        (v13RealLinearSmallGaugeCNFEnsembleGaugeAction gamma omega) =
      (gamma ^^
        v13RealLinearSmallGaugeCNFEnsembleHiddenGauge omega) := by
  cases gamma <;> cases omega <;>
    simp [v13RealLinearSmallGaugeCNFEnsembleHiddenGauge,
      v13RealLinearSmallGaugeCNFEnsembleGaugeAction]

/-- The false gauge element acts as the identity on the global small
real-linear gauge-CNF ensemble. -/
@[simp] theorem v13RealLinearSmallGaugeCNFEnsembleGaugeAction_false
    (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) :
    v13RealLinearSmallGaugeCNFEnsembleGaugeAction false omega = omega := by
  cases omega
  rfl

/-- Global small-ensemble hidden-gauge actions compose by xor. -/
@[simp] theorem v13RealLinearSmallGaugeCNFEnsembleGaugeAction_xor
    (gamma delta : Bool)
    (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) :
    v13RealLinearSmallGaugeCNFEnsembleGaugeAction gamma
        (v13RealLinearSmallGaugeCNFEnsembleGaugeAction delta omega) =
      v13RealLinearSmallGaugeCNFEnsembleGaugeAction
        (gamma ^^ delta) omega := by
  cases gamma <;> cases delta <;> cases omega <;>
    simp [v13RealLinearSmallGaugeCNFEnsembleGaugeAction]

/-- The nontrivial gauge element changes every global small-ensemble world by
flipping its hidden coordinate. -/
theorem v13RealLinearSmallGaugeCNFEnsembleGaugeAction_true_ne
    (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) :
    v13RealLinearSmallGaugeCNFEnsembleGaugeAction true omega ≠
      omega := by
  intro hfixed
  have hhidden :=
    congrArg v13RealLinearSmallGaugeCNFEnsembleHiddenGauge hfixed
  rw [v13RealLinearSmallGaugeCNFEnsembleGaugeAction_hiddenGauge]
    at hhidden
  cases h :
      v13RealLinearSmallGaugeCNFEnsembleHiddenGauge omega <;>
    simp [h] at hhidden

/-- The global small-ensemble hidden-gauge action is free: only `false` fixes
a world. -/
theorem v13RealLinearSmallGaugeCNFEnsembleGaugeAction_eq_self_iff
    (gamma : Bool) (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) :
    v13RealLinearSmallGaugeCNFEnsembleGaugeAction gamma omega =
      omega ↔ gamma = false := by
  cases gamma
  · simp
  · constructor
    · intro hfixed
      exact False.elim
        (v13RealLinearSmallGaugeCNFEnsembleGaugeAction_true_ne
          omega hfixed)
    · intro hfalse
      cases hfalse

/-- The global hidden-gauge action is exactly the SAT-level hidden-gauge
action on the represented concrete witness assignment. -/
theorem v13RealLinearSmallGaugeCNFEnsembleGaugeAction_assignment
    (gamma : Bool) (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) :
    v13RealLinearSmallGaugeCNFEnsembleAssignment
        (v13RealLinearSmallGaugeCNFEnsembleGaugeAction gamma omega) =
      v13RealLinearSmallGaugeCNFGaugeAction gamma
        (v13RealLinearSmallGaugeCNFEnsembleAssignment omega) := by
  funext v
  cases v with
  | some j =>
      rfl
  | none =>
      rfl

/-- The global hidden-gauge action preserves target readout because it is the
concrete SAT-level hidden-gauge action on the represented witness. -/
theorem v13RealLinearSmallGaugeCNFEnsembleGaugeAction_preserves_target
    (gamma : Bool) (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) :
    v13RealLinearSmallGaugeCNFEnsembleTarget
        (v13RealLinearSmallGaugeCNFEnsembleGaugeAction gamma omega) =
      v13RealLinearSmallGaugeCNFEnsembleTarget omega := by
  unfold v13RealLinearSmallGaugeCNFEnsembleTarget
  rw [v13RealLinearSmallGaugeCNFEnsembleGaugeAction_assignment]
  exact
    v13RealLinearSmallGaugeCNFGaugeAction_preserves_readout
      gamma (v13RealLinearSmallGaugeCNFEnsembleAssignment omega)

/-- Gauge satisfaction for the global small ensemble is target preservation
under the concrete hidden-gauge action. -/
def v13RealLinearSmallGaugeCNFEnsembleGaugeSat
    (gamma : V13RealLinearSmallGaugeCNFGauge)
    (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) : Prop :=
  v13RealLinearSmallGaugeCNFEnsembleTarget
      (v13RealLinearSmallGaugeCNFEnsembleGaugeAction gamma omega) =
    v13RealLinearSmallGaugeCNFEnsembleTarget omega

/-- Evidence semantics for the global small real-linear gauge-CNF ensemble. -/
def v13RealLinearSmallGaugeCNFEnsembleSemantics :
    EvidenceSemantics
      V13RealLinearSmallGaugeCNFEnsembleWorld
      V13RealLinearSmallGaugeCNFNeutral
      V13RealLinearSmallGaugeCNFSafe
      V13RealLinearSmallGaugeCNFGauge where
  neutralSat := fun _ _ => True
  safeSat := fun _ _ => True
  gaugeSat := v13RealLinearSmallGaugeCNFEnsembleGaugeSat

/-- Structural `atomCompleteness` transfer for the global two-message small
real-linear gauge-CNF ensemble: CD-ENF normalization preserves the concrete
global evidence semantics. -/
theorem v13RealLinearSmallGaugeCNFEnsemble_atomCompleteness :
    ∀ E :
      RawEvidence
        V13RealLinearSmallGaugeCNFNeutral
        V13RealLinearSmallGaugeCNFSafe
        V13RealLinearSmallGaugeCNFGauge,
      v13RealLinearSmallGaugeCNFEnsembleSemantics.SatNormal (CDENF E) =
        v13RealLinearSmallGaugeCNFEnsembleSemantics.SatRaw E := by
  intro E
  exact CDENF_semantics v13RealLinearSmallGaugeCNFEnsembleSemantics E

/-- Structural `gaugeFaithfulness` transfer for the global two-message small
real-linear gauge-CNF ensemble: a normalized gauge atom is exactly the
concrete global hidden-gauge target-preservation predicate. -/
theorem v13RealLinearSmallGaugeCNFEnsemble_gaugeFaithfulness :
    ∀ gamma : V13RealLinearSmallGaugeCNFGauge,
      v13RealLinearSmallGaugeCNFEnsembleSemantics.SatNormal
          (CDENF (.gauge gamma)) =
        v13RealLinearSmallGaugeCNFEnsembleSemantics.gaugeSat gamma := by
  intro gamma
  rfl

/-- Structural `gaugePredicateTotal` transfer for the global two-message small
real-linear gauge-CNF ensemble.  Every Boolean hidden-gauge action is
satisfied at every global world because the action only flips the hidden
coordinate and preserves the represented SAT witness readout. -/
theorem v13RealLinearSmallGaugeCNFEnsemble_gaugePredicateTotal :
    ∀ gamma omega,
      v13RealLinearSmallGaugeCNFEnsembleSemantics.gaugeSat gamma omega := by
  intro gamma omega
  exact
    v13RealLinearSmallGaugeCNFEnsembleGaugeAction_preserves_target
      gamma omega

/-- Explicit gauge-action data for the global small real-linear gauge-CNF
ensemble. -/
def v13RealLinearSmallGaugeCNFEnsembleGaugeActionData :
    RealM4GaugeActionData
      V13RealLinearSmallGaugeCNFEnsembleWorld
      Bool
      V13RealLinearSmallGaugeCNFNeutral
      V13RealLinearSmallGaugeCNFSafe
      V13RealLinearSmallGaugeCNFGauge
      v13RealLinearSmallGaugeCNFEnsembleTarget
      v13RealLinearSmallGaugeCNFEnsemblePublicInput
      v13RealLinearSmallGaugeCNFEnsembleSemantics where
  act := v13RealLinearSmallGaugeCNFEnsembleGaugeAction
  publicInvariant := by
    intro gamma omega
    exact
      v13RealLinearSmallGaugeCNFEnsembleGaugeAction_publicInput
        gamma omega
  targetInvariant := by
    intro gamma omega
    exact
      v13RealLinearSmallGaugeCNFEnsembleGaugeAction_preserves_target
        gamma omega
  gaugeSatisfied := v13RealLinearSmallGaugeCNFEnsemble_gaugePredicateTotal

/-- The explicit small-ensemble action data projects the
`gaugePredicateTotal` structural field. -/
theorem v13RealLinearSmallGaugeCNFEnsemble_gaugePredicateTotal_fromActionData :
    ∀ gamma omega,
      v13RealLinearSmallGaugeCNFEnsembleSemantics.gaugeSat
        gamma omega :=
  RealM4GaugeActionData.gaugePredicateTotal
    v13RealLinearSmallGaugeCNFEnsembleGaugeActionData

/-- History field for the global small ensemble: observe only the hidden gauge
bit, not the public message bit. -/
def v13RealLinearSmallGaugeCNFEnsembleHistoryField :
    FiniteSigmaField V13RealLinearSmallGaugeCNFEnsembleWorld where
  Atom := Bool
  atomDecidable := inferInstance
  atom := fun omega => omega.gauge

/-- The global small-ensemble world is exactly a public message bit together
with a hidden gauge bit. -/
def v13RealLinearSmallGaugeCNFEnsembleWorldEquivBoolProd :
    V13RealLinearSmallGaugeCNFEnsembleWorld ≃ Bool × Bool where
  toFun := fun omega => (omega.msg, omega.gauge)
  invFun := fun data => { msg := data.1, gauge := data.2 }
  left_inv := by
    intro omega
    cases omega
    rfl
  right_inv := by
    intro data
    cases data
    rfl

/-- The global small-ensemble world has four states. -/
theorem v13RealLinearSmallGaugeCNFEnsembleWorld_card :
    Fintype.card V13RealLinearSmallGaugeCNFEnsembleWorld = 4 := by
  calc
    Fintype.card V13RealLinearSmallGaugeCNFEnsembleWorld =
        Fintype.card (Bool × Bool) :=
      Fintype.card_congr
        v13RealLinearSmallGaugeCNFEnsembleWorldEquivBoolProd
    _ = 4 := by
      norm_num

/-- Target-true global small-ensemble worlds are exactly the two choices of
hidden gauge bit over the true public message. -/
def v13RealLinearSmallGaugeCNFEnsembleTargetTrueEquivGauge :
    {omega : V13RealLinearSmallGaugeCNFEnsembleWorld //
      v13RealLinearSmallGaugeCNFEnsembleTarget omega = true} ≃ Bool where
  toFun := fun omega => omega.val.gauge
  invFun := fun gauge =>
    ⟨{ msg := true, gauge := gauge }, by
      simp [v13RealLinearSmallGaugeCNFEnsembleTarget,
        v13RealLinearSmallGaugeCNFEnsembleAssignment,
        v13RealLinearSmallGaugeCNFReadout]⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    cases omega with
    | mk omega htarget =>
        cases omega with
        | mk msg gauge =>
            cases msg
            · simp [v13RealLinearSmallGaugeCNFEnsembleTarget,
                v13RealLinearSmallGaugeCNFEnsembleAssignment,
                v13RealLinearSmallGaugeCNFReadout] at htarget
            · rfl
  right_inv := by
    intro gauge
    rfl

/-- Correct worlds for the constant-true decoder are the target-true worlds. -/
def v13RealLinearSmallGaugeCNFEnsembleCorrectTrueEquivTargetTrue :
    {omega : V13RealLinearSmallGaugeCNFEnsembleWorld //
      (fun _ : V13RealLinearSmallGaugeCNFEnsembleWorld => true) omega =
        v13RealLinearSmallGaugeCNFEnsembleTarget omega} ≃
      {omega : V13RealLinearSmallGaugeCNFEnsembleWorld //
        v13RealLinearSmallGaugeCNFEnsembleTarget omega = true} where
  toFun := fun omega => ⟨omega.val, omega.property.symm⟩
  invFun := fun omega => ⟨omega.val, omega.property.symm⟩
  left_inv := by
    intro omega
    cases omega
    rfl
  right_inv := by
    intro omega
    cases omega
    rfl

/-- There are two target-true global small-ensemble worlds. -/
theorem v13RealLinearSmallGaugeCNFEnsembleTarget_true_card :
    Fintype.card
        {omega : V13RealLinearSmallGaugeCNFEnsembleWorld //
          v13RealLinearSmallGaugeCNFEnsembleTarget omega = true} = 2 := by
  calc
    Fintype.card
        {omega : V13RealLinearSmallGaugeCNFEnsembleWorld //
          v13RealLinearSmallGaugeCNFEnsembleTarget omega = true} =
        Fintype.card Bool :=
      Fintype.card_congr
        v13RealLinearSmallGaugeCNFEnsembleTargetTrueEquivGauge
    _ = 2 := by
      norm_num

/-- The global small real-linear gauge-CNF target is balanced across the two
public messages and the two hidden gauge states. -/
theorem v13RealLinearSmallGaugeCNFEnsemble_target_balanced :
    BalancedBit v13RealLinearSmallGaugeCNFEnsembleTarget := by
  unfold BalancedBit globalDecoderSuccess
  rw [Fintype.card_congr
    v13RealLinearSmallGaugeCNFEnsembleCorrectTrueEquivTargetTrue,
    v13RealLinearSmallGaugeCNFEnsembleTarget_true_card,
    v13RealLinearSmallGaugeCNFEnsembleWorld_card]
  norm_num

/-- In a fixed hidden-gauge fiber, the target-true global world is unique. -/
def v13RealLinearSmallGaugeCNFEnsembleFiberTrueEquivUnit
    (gauge : Bool) :
    FiberTrue
        (fun omega : V13RealLinearSmallGaugeCNFEnsembleWorld =>
          omega.gauge)
        v13RealLinearSmallGaugeCNFEnsembleTarget gauge ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ =>
    ⟨{ msg := true, gauge := gauge }, by
      simp [v13RealLinearSmallGaugeCNFEnsembleTarget,
        v13RealLinearSmallGaugeCNFEnsembleAssignment,
        v13RealLinearSmallGaugeCNFReadout]⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    cases omega with
    | mk omega hprops =>
        cases omega with
        | mk msg gauge' =>
            rcases hprops with ⟨hgauge, htarget⟩
            cases msg
            · simp [v13RealLinearSmallGaugeCNFEnsembleTarget,
                v13RealLinearSmallGaugeCNFEnsembleAssignment,
                v13RealLinearSmallGaugeCNFReadout] at htarget
            · cases hgauge
              rfl
  right_inv := by
    intro unitValue
    cases unitValue
    rfl

/-- In a fixed hidden-gauge fiber, the target-false global world is unique. -/
def v13RealLinearSmallGaugeCNFEnsembleFiberFalseEquivUnit
    (gauge : Bool) :
    FiberFalse
        (fun omega : V13RealLinearSmallGaugeCNFEnsembleWorld =>
          omega.gauge)
        v13RealLinearSmallGaugeCNFEnsembleTarget gauge ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ =>
    ⟨{ msg := false, gauge := gauge }, by
      simp [v13RealLinearSmallGaugeCNFEnsembleTarget,
        v13RealLinearSmallGaugeCNFEnsembleAssignment,
        v13RealLinearSmallGaugeCNFReadout]⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    cases omega with
    | mk omega hprops =>
        cases omega with
        | mk msg gauge' =>
            rcases hprops with ⟨hgauge, htarget⟩
            cases msg
            · cases hgauge
              rfl
            · simp [v13RealLinearSmallGaugeCNFEnsembleTarget,
                v13RealLinearSmallGaugeCNFEnsembleAssignment,
                v13RealLinearSmallGaugeCNFReadout] at htarget
  right_inv := by
    intro unitValue
    cases unitValue
    rfl

/-- The hidden-gauge history field is balanced: conditioning on either hidden
gauge value leaves one false-message and one true-message world. -/
theorem
    v13RealLinearSmallGaugeCNFEnsemble_historyField_balancedConditioning :
    BalancedConditioning
      v13RealLinearSmallGaugeCNFEnsembleHistoryField
      v13RealLinearSmallGaugeCNFEnsembleTarget := by
  change Neutral
    (fun omega : V13RealLinearSmallGaugeCNFEnsembleWorld =>
      omega.gauge)
    v13RealLinearSmallGaugeCNFEnsembleTarget
  intro gauge
  calc
    Fintype.card
        (FiberTrue
          (fun omega : V13RealLinearSmallGaugeCNFEnsembleWorld =>
            omega.gauge)
          v13RealLinearSmallGaugeCNFEnsembleTarget gauge) =
        Fintype.card Unit :=
      Fintype.card_congr
        (v13RealLinearSmallGaugeCNFEnsembleFiberTrueEquivUnit gauge)
    _ = Fintype.card Unit := rfl
    _ =
        Fintype.card
          (FiberFalse
            (fun omega : V13RealLinearSmallGaugeCNFEnsembleWorld =>
              omega.gauge)
            v13RealLinearSmallGaugeCNFEnsembleTarget gauge) :=
      (Fintype.card_congr
        (v13RealLinearSmallGaugeCNFEnsembleFiberFalseEquivUnit gauge)).symm

/-- Structural `admissibleHistories` transfer for the global two-message
small real-linear gauge-CNF ensemble.  The fixed-message slices are constant,
but the ensemble over both public message bits is balanced, and the hidden
gauge history field is target-neutral. -/
theorem v13RealLinearSmallGaugeCNFEnsemble_admissibleHistories :
    BalancedBit v13RealLinearSmallGaugeCNFEnsembleTarget ∧
      BalancedConditioning
        v13RealLinearSmallGaugeCNFEnsembleHistoryField
        v13RealLinearSmallGaugeCNFEnsembleTarget :=
  ⟨v13RealLinearSmallGaugeCNFEnsemble_target_balanced,
    v13RealLinearSmallGaugeCNFEnsemble_historyField_balancedConditioning⟩

/-! ## Global small real-linear gauge-CNF no-public-target-tags transfer -/

/-- Target-blind neutral skeleton for the global small real-linear gauge-CNF
ensemble.  It records only the hidden gauge bit and deliberately omits the
public message bit and full formula syntax. -/
def v13RealLinearSmallGaugeCNFEnsembleNeutralSkeleton
    (omega : V13RealLinearSmallGaugeCNFEnsembleWorld) : Bool :=
  omega.gauge

/-- Opposite support for the global small ensemble pairs the two public
message phases within the same hidden-gauge fiber. -/
def v13RealLinearSmallGaugeCNFEnsembleOppositeSupport
    (omega₀ omega₁ : V13RealLinearSmallGaugeCNFEnsembleWorld) : Prop :=
  omega₀.gauge = omega₁.gauge ∧
    omega₀.msg = false ∧ omega₁.msg = true

/-- The target-blind neutral skeleton is pair-neutral across the supported
opposite-message pairs. -/
theorem v13RealLinearSmallGaugeCNFEnsemble_pairNeutral :
    PairNeutral
      v13RealLinearSmallGaugeCNFEnsembleOppositeSupport
      v13RealLinearSmallGaugeCNFEnsembleNeutralSkeleton := by
  intro omega₀ omega₁ hSupport
  exact hSupport.1

/-- The global small ensemble has an explicit opposite-message pair for the
same hidden gauge bit. -/
theorem v13RealLinearSmallGaugeCNFEnsemble_hasMessageOppositePair :
    HasMessageOppositePair
      v13RealLinearSmallGaugeCNFEnsembleOppositeSupport
      v13RealLinearSmallGaugeCNFEnsembleTarget := by
  refine
    ⟨{ msg := false, gauge := false },
      { msg := true, gauge := false },
      ?_, ?_, ?_⟩
  · simp [v13RealLinearSmallGaugeCNFEnsembleOppositeSupport]
  · simp [v13RealLinearSmallGaugeCNFEnsembleTarget,
      v13RealLinearSmallGaugeCNFEnsembleAssignment,
      v13RealLinearSmallGaugeCNFReadout]
  · simp [v13RealLinearSmallGaugeCNFEnsembleTarget,
      v13RealLinearSmallGaugeCNFEnsembleAssignment,
      v13RealLinearSmallGaugeCNFReadout]

/-- Structural `noPublicTargetTags` transfer for the global small real-linear
gauge-CNF ensemble, using the target-blind neutral skeleton.  This is separate
from the full-formula-syntax obstruction: the full two-clause formula exposes
the target unit clause, while this neutral skeleton does not include that row. -/
theorem v13RealLinearSmallGaugeCNFEnsemble_noPublicTargetTags :
    PairNeutral
        v13RealLinearSmallGaugeCNFEnsembleOppositeSupport
        v13RealLinearSmallGaugeCNFEnsembleNeutralSkeleton ∧
      HasMessageOppositePair
        v13RealLinearSmallGaugeCNFEnsembleOppositeSupport
        v13RealLinearSmallGaugeCNFEnsembleTarget ∧
        ¬ ∃ f : Bool -> Bool,
          ∀ omega : V13RealLinearSmallGaugeCNFEnsembleWorld,
            v13RealLinearSmallGaugeCNFEnsembleTarget omega =
              f (v13RealLinearSmallGaugeCNFEnsembleNeutralSkeleton omega) := by
  have hPair :
      PairNeutral
        v13RealLinearSmallGaugeCNFEnsembleOppositeSupport
        v13RealLinearSmallGaugeCNFEnsembleNeutralSkeleton :=
    v13RealLinearSmallGaugeCNFEnsemble_pairNeutral
  have hOpp :
      HasMessageOppositePair
        v13RealLinearSmallGaugeCNFEnsembleOppositeSupport
        v13RealLinearSmallGaugeCNFEnsembleTarget :=
    v13RealLinearSmallGaugeCNFEnsemble_hasMessageOppositePair
  exact
    ⟨hPair, hOpp,
      neutralSkeleton_not_sufficient
        v13RealLinearSmallGaugeCNFEnsembleOppositeSupport
        v13RealLinearSmallGaugeCNFEnsembleNeutralSkeleton
        v13RealLinearSmallGaugeCNFEnsembleTarget
        hPair hOpp⟩

/-- Readout-level `noPublicReadoutTags` transfer for the global small
real-linear gauge-CNF ensemble: no function of the target-blind hidden-gauge
skeleton can predict the represented satisfying assignment's readout in every
global world. -/
theorem v13RealLinearSmallGaugeCNFEnsemble_noPublicReadoutTags :
    ¬ ∃ f : Bool -> Bool,
      ∀ omega : V13RealLinearSmallGaugeCNFEnsembleWorld,
        v13RealLinearSmallGaugeCNFReadout
            (v13RealLinearSmallGaugeCNFEnsembleAssignment omega) =
          f (v13RealLinearSmallGaugeCNFEnsembleNeutralSkeleton omega) := by
  intro htag
  rcases htag with ⟨f, hf⟩
  have hNoTarget :
      ¬ ∃ f : Bool -> Bool,
        ∀ omega : V13RealLinearSmallGaugeCNFEnsembleWorld,
          v13RealLinearSmallGaugeCNFEnsembleTarget omega =
            f (v13RealLinearSmallGaugeCNFEnsembleNeutralSkeleton omega) :=
    (v13RealLinearSmallGaugeCNFEnsemble_noPublicTargetTags).2.2
  exact hNoTarget
    ⟨f, by
      intro omega
      simpa [v13RealLinearSmallGaugeCNFEnsembleTarget]
        using hf omega⟩

/-! ## Gauge-buffered real linear CNF self-reduction -/

/-- Explicit P=NP-side SAT decider object for the gauge-buffered real linear
CNF variable type.  The theorems below remain conditional on this object; they
do not construct an unconditional SAT solver. -/
abbrev V13RealLinearGaugeCNFPNPSATDecider (m : Nat) :=
  RealCNFPNPSATDecider (V13RealLinearGaugeCNFVar m)

/-- Bit-fixing variable order for a concrete gauge-buffered real linear CNF,
computed from the variables that actually occur in the finite formula.  The
free hidden gauge coordinate is absent from the formula and need not be
fixed. -/
def v13RealLinearGaugeCNFBitFixVarOrder {m : Nat}
    (Y : V13RealLinearPublic m) :
    List (V13RealLinearGaugeCNFVar m) :=
  ConcreteCNF.formulaVarCover (v13RealLinearGaugeCNFFormula Y)

/-- The formula-syntax variable cover has no duplicate variables. -/
theorem v13RealLinearGaugeCNFBitFixVarOrder_nodup {m : Nat}
    (Y : V13RealLinearPublic m) :
    (v13RealLinearGaugeCNFBitFixVarOrder Y).Nodup := by
  unfold v13RealLinearGaugeCNFBitFixVarOrder
  exact ConcreteCNF.formulaVarCover_nodup (v13RealLinearGaugeCNFFormula Y)

/-- The bit-fixing variable order covers every variable used by the concrete
gauge-buffered CNF formula. -/
theorem v13RealLinearGaugeCNFFormula_usesOnly_bitFixVarOrder
    {m : Nat} (Y : V13RealLinearPublic m) :
    ConcreteCNF.FormulaUsesOnly
      (v13RealLinearGaugeCNFFormula Y)
      (v13RealLinearGaugeCNFBitFixVarOrder Y) := by
  unfold v13RealLinearGaugeCNFBitFixVarOrder
  exact
    ConcreteCNF.formulaUsesOnly_formulaVarCover
      (v13RealLinearGaugeCNFFormula Y)

/-- The self-reduction variable cover contains only locked witness
coordinates; the free hidden-gauge coordinate is absent from the real CNF
clauses. -/
theorem v13RealLinearGaugeCNFBitFixVarOrder_hiddenGauge_not_mem
    {m : Nat} (Y : V13RealLinearPublic m) :
    (none : V13RealLinearGaugeCNFVar m) ∉
      v13RealLinearGaugeCNFBitFixVarOrder Y := by
  intro hmem
  have hvars :
      (none : V13RealLinearGaugeCNFVar m) ∈
        ConcreteCNF.formulaVars (v13RealLinearGaugeCNFFormula Y) := by
    exact
      (ConcreteCNF.mem_dedupVars
        (v := (none : V13RealLinearGaugeCNFVar m))
        (vars :=
          ConcreteCNF.formulaVars
            (v13RealLinearGaugeCNFFormula Y))).mp
        (by
          simpa [v13RealLinearGaugeCNFBitFixVarOrder,
            ConcreteCNF.formulaVarCover] using hmem)
  rcases
      List.mem_flatMap.mp
        (by simpa [ConcreteCNF.formulaVars] using hvars) with
    ⟨clause, hclause, hnoneClause⟩
  have hclause' :
      clause ∈
        List.ofFn fun j : Fin m =>
          ConcreteCNF.unitClause (some j)
            (v13RealLinearCNFDecodedAssignment Y j) := by
    simpa [v13RealLinearGaugeCNFFormula] using hclause
  rcases List.mem_ofFn.mp hclause' with ⟨j, rfl⟩
  cases hbit : v13RealLinearCNFDecodedAssignment Y j <;>
    simp [ConcreteCNF.clauseVars, ConcreteCNF.unitClause,
      ConcreteCNF.unitLiteral, ConcreteCNF.Literal.var, hbit] at hnoneClause

/-- Every concrete gauge-buffered real linear public instance has a satisfying
assignment, for either choice of the free hidden gauge coordinate. -/
theorem v13RealLinearGaugeCNFFormula_satisfiable {m : Nat}
    (Y : V13RealLinearPublic m) :
    ∃ σ : V13RealLinearGaugeCNFWitness m,
      v13RealLinearGaugeCNFVerifier Y σ :=
  ⟨v13RealLinearGaugeCNFAssignment Y false,
    v13RealLinearGaugeCNFFormula_satisfied_assignment Y false⟩

/-- Standard bit-fixing search-to-decision assignment for the concrete
gauge-buffered real linear CNF, conditional on the explicit SAT decider
object. -/
def v13RealLinearGaugeCNFSelfReductionAssignment {m : Nat}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearPublic m) :
    V13RealLinearGaugeCNFWitness m :=
  realCNFBitFixAssignment D
    (v13RealLinearGaugeCNFFormula Y)
    (v13RealLinearGaugeCNFBitFixVarOrder Y)

/-- Bit-fixing with the explicit SAT decider returns a satisfying assignment
for the concrete gauge-buffered CNF. -/
theorem v13RealLinearGaugeCNFSelfReductionAssignment_satisfies
    {m : Nat} (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearPublic m) :
    v13RealLinearGaugeCNFVerifier Y
      (v13RealLinearGaugeCNFSelfReductionAssignment D Y) := by
  exact
    realCNFBitFixAssignment_satisfies
      D
      (v13RealLinearGaugeCNFFormula_usesOnly_bitFixVarOrder Y)
      (v13RealLinearGaugeCNFBitFixVarOrder_nodup Y)
      (v13RealLinearGaugeCNFFormula_satisfiable Y)

/-- Because the real gauge coordinate is absent from the bit-fixing variable
cover, the P=NP-side self-reduction returns the canonical `false` element of
the hidden-gauge fiber. -/
theorem v13RealLinearGaugeCNFSelfReductionAssignment_hiddenGauge_false
    {m : Nat} (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearPublic m) :
    v13RealLinearGaugeCNFHiddenGauge
        (v13RealLinearGaugeCNFSelfReductionAssignment D Y) =
      false := by
  let pre :=
    realCNFBitFixPrefix D
      (v13RealLinearGaugeCNFFormula Y)
      (v13RealLinearGaugeCNFBitFixVarOrder Y)
  have hkeys :
      pre.map Prod.fst = v13RealLinearGaugeCNFBitFixVarOrder Y := by
    simpa [pre, realCNFBitFixPrefix] using
      (realCNFBitFixPrefixAux_keys
        D (v13RealLinearGaugeCNFFormula Y)
        ([] : List (V13RealLinearGaugeCNFVar m × Bool))
        (v13RealLinearGaugeCNFBitFixVarOrder Y))
  have hnot : (none : V13RealLinearGaugeCNFVar m) ∉ pre.map Prod.fst := by
    intro hmem
    exact v13RealLinearGaugeCNFBitFixVarOrder_hiddenGauge_not_mem Y
      (by simpa [hkeys] using hmem)
  simpa [v13RealLinearGaugeCNFHiddenGauge,
    v13RealLinearGaugeCNFSelfReductionAssignment,
    realCNFBitFixAssignment, pre] using
    (CNFPrefix.assignment_eq_false_of_not_mem_keys hnot)

/-- The bit-fixing self-reduction returns the canonical gauge-buffered
assignment with hidden gauge `false`: locked coordinates are forced by the
real CNF clauses, and the free coordinate defaults to `false`. -/
theorem v13RealLinearGaugeCNFSelfReductionAssignment_eq_canonical_false
    {m : Nat} (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearPublic m) :
    v13RealLinearGaugeCNFSelfReductionAssignment D Y =
      v13RealLinearGaugeCNFAssignment Y false := by
  funext v
  cases v with
  | none =>
      simpa [v13RealLinearGaugeCNFHiddenGauge,
        v13RealLinearGaugeCNFAssignment] using
        v13RealLinearGaugeCNFSelfReductionAssignment_hiddenGauge_false D Y
  | some j =>
      simpa [v13RealLinearGaugeCNFAssignment] using
        v13RealLinearGaugeCNFFormula_forces_decodedBit
          (v13RealLinearGaugeCNFSelfReductionAssignment_satisfies D Y) j

/-- The recovered bit-fixing witness reads the fixed public message.  This is
the P=NP-conditional upper side: the selected locked coordinate is forced by
the CNF, and the free hidden-gauge coordinate defaults to the canonical
`false` representative because it is not in the variable cover. -/
theorem v13RealLinearGaugeCNFSelfReduction_readout_eq_publicMessage
    {m : Nat} (i₀ : Fin m)
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearPublic m) :
    v13RealLinearGaugeCNFReadout i₀
        (v13RealLinearGaugeCNFSelfReductionAssignment D Y) =
      v13RealLinearMessageOfPublic i₀ Y :=
  v13RealLinearGaugeCNFReadout_eq_publicMessage_of_valid i₀
    (v13RealLinearGaugeCNFSelfReductionAssignment_satisfies D Y)

/-- Any verifier-valid witness has the same readout as the bit-fixing witness
returned by the explicit P=NP-side search-to-decision decoder. -/
theorem
    v13RealLinearGaugeCNFSelfReduction_readout_eq_validWitness_readout
    {m : Nat} (i₀ : Fin m)
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    {Y : V13RealLinearPublic m} {W : V13RealLinearGaugeCNFWitness m}
    (hW : v13RealLinearGaugeCNFVerifier Y W) :
    v13RealLinearGaugeCNFReadout i₀
        (v13RealLinearGaugeCNFSelfReductionAssignment D Y) =
      v13RealLinearGaugeCNFReadout i₀ W := by
  calc
    v13RealLinearGaugeCNFReadout i₀
        (v13RealLinearGaugeCNFSelfReductionAssignment D Y) =
        v13RealLinearMessageOfPublic i₀ Y :=
      v13RealLinearGaugeCNFSelfReduction_readout_eq_publicMessage i₀ D Y
    _ = v13RealLinearGaugeCNFReadout i₀ W :=
      (v13RealLinearGaugeCNFReadout_eq_publicMessage_of_valid i₀ hW).symm

/-- The concrete self-reduction uses a fixed program skeleton around the
explicit SAT decider, so the associated `kpolyAt` model is constant in the
target-block count. -/
theorem v13RealLinearGaugeCNFConstantDecoderKpolyAt_const {m : Nat}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (targetBlocks targetBlocks' : Nat) :
    realCNFConstantDecoderKpolyAt D targetBlocks =
      realCNFConstantDecoderKpolyAt D targetBlocks' :=
  realCNFConstantDecoderKpolyAt_const D targetBlocks targetBlocks'

/-- Conditional upper-bound discharge for the concrete gauge-buffered real
linear CNF: given the explicit P=NP-side SAT decider and a lower-framework
regime identifying `kpolyAt` with the fixed self-reduction decoder and
`etaTimes t` with a linear floor, the self-reduction upper inequality follows.
-/
theorem v13RealLinearGaugeCNF_selfReductionUpperHypothesis_givenPNP
    {m : Nat} {F : CompressionLowerFramework}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (R : RealCNFConstantDecoderRegime F D) :
    SelfReductionUpperHypothesis F :=
  realCNF_selfReductionUpperHypothesis_givenPNP D R

/-! ## No-target-rows CNF structural transfer -/

/-- The full public instance decoded from a no-target-rows world carries the
hidden target bit as its selected public message. -/
theorem v13RealLinearNoTargetRowsTargetBit_eq_publicMessage
    {m : Nat} (i₀ : Fin m)
    (omega : V13RealLinearNoTargetRowsWorld m i₀) :
    v13RealLinearNoTargetRowsTargetBit omega =
      v13RealLinearMessageOfPublic i₀
        (v13RealLinearNoTargetRowsPublicInput omega) := by
  have hdecode :=
    v13RealLinearNoTargetRows_fullPublic_decodes_target i₀ omega
  simpa [v13RealLinearMessageOfPublic,
    v13RealLinearNoTargetRowsTargetBit, v13RealLinearFullDecoder]
    using (congrArg v13RealLinearBit hdecode).symm

/-- CNF world over the adjusted no-target-rows real linear surface: a base
no-target-rows world together with a satisfying assignment for its concrete
CNF public instance. -/
structure V13RealLinearNoTargetRowsCNFWorld (m : Nat) (i₀ : Fin m) where
  base : V13RealLinearNoTargetRowsWorld m i₀
  assignment : V13RealLinearCNFWitness m
  sat :
    v13RealLinearCNFVerifier
      (v13RealLinearNoTargetRowsPublicInput base) assignment

/-- Canonical satisfying CNF world over a no-target-rows base world. -/
def v13RealLinearNoTargetRowsCNFWorldOfBase {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsWorld m i₀) :
    V13RealLinearNoTargetRowsCNFWorld m i₀ where
  base := omega
  assignment :=
    v13RealLinearCNFDecodedAssignment
      (v13RealLinearNoTargetRowsPublicInput omega)
  sat :=
    v13RealLinearCNFFormula_satisfied_decodedAssignment
      (v13RealLinearNoTargetRowsPublicInput omega)

/-- The no-target-rows CNF world has exactly one satisfying assignment over
each base no-target-rows world. -/
noncomputable def v13RealLinearNoTargetRowsCNFWorldBaseEquiv
    {m : Nat} {i₀ : Fin m} :
    V13RealLinearNoTargetRowsCNFWorld m i₀ ≃
      V13RealLinearNoTargetRowsWorld m i₀ where
  toFun := fun omega => omega.base
  invFun := v13RealLinearNoTargetRowsCNFWorldOfBase
  left_inv := by
    intro omega
    cases omega with
    | mk base assignment sat =>
        have hassign :
            assignment =
              v13RealLinearCNFDecodedAssignment
                (v13RealLinearNoTargetRowsPublicInput base) := by
          funext j
          exact v13RealLinearCNFFormula_forces_decodedBit sat j
        cases hassign
        rfl
  right_inv := by
    intro omega
    rfl

noncomputable instance v13RealLinearNoTargetRowsCNFWorldFintype
    {m : Nat} {i₀ : Fin m} :
    Fintype (V13RealLinearNoTargetRowsCNFWorld m i₀) :=
  Fintype.ofEquiv (V13RealLinearNoTargetRowsWorld m i₀)
    v13RealLinearNoTargetRowsCNFWorldBaseEquiv.symm

/-- The neutral skeleton of a no-target-rows CNF world is the same map
skeleton as the base public-surface world.  It deliberately does not include
the full formula syntax, whose target-unit leak is recorded separately. -/
def v13RealLinearNoTargetRowsCNFNeutralSkeleton {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsCNFWorld m i₀) :
    V13RealLinearNoTargetRowsMap m i₀ :=
  v13RealLinearNoTargetRowsNeutralSkeleton omega.base

/-- Opposite support for the no-target-rows CNF world is inherited from the
base public-surface opposite support. -/
def v13RealLinearNoTargetRowsCNFOppositeSupport {m : Nat} {i₀ : Fin m}
    (omega₀ omega₁ : V13RealLinearNoTargetRowsCNFWorld m i₀) : Prop :=
  v13RealLinearNoTargetRowsOppositeSupport omega₀.base omega₁.base

/-- CNF-world target: read the selected coordinate from the satisfying CNF
assignment. -/
def v13RealLinearNoTargetRowsCNFTarget {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsCNFWorld m i₀) : Bool :=
  v13RealLinearCNFReadout i₀ omega.assignment

/-- The CNF target readout over a no-target-rows world is the fixed public
message of its concrete public instance. -/
theorem v13RealLinearNoTargetRowsCNFReadout_eq_publicMessage {m : Nat}
    {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsCNFWorld m i₀) :
    v13RealLinearNoTargetRowsCNFTarget omega =
      v13RealLinearMessageOfPublic i₀
        (v13RealLinearNoTargetRowsPublicInput omega.base) :=
  v13RealLinearCNFReadout_eq_publicMessage_of_valid i₀ omega.sat

/-- Structural `singleMessage` transfer for the concrete real linear CNF
world over the adjusted no-target-rows public surface. -/
theorem v13RealLinearNoTargetRowsCNF_singleMessage {m : Nat}
    (i₀ : Fin m) :
    ∀ omega₀ omega₁ : V13RealLinearNoTargetRowsCNFWorld m i₀,
      v13RealLinearNoTargetRowsPublicInput omega₀.base =
        v13RealLinearNoTargetRowsPublicInput omega₁.base ->
      v13RealLinearNoTargetRowsCNFTarget omega₀ =
        v13RealLinearNoTargetRowsCNFTarget omega₁ := by
  intro omega₀ omega₁ hPublic
  calc
    v13RealLinearNoTargetRowsCNFTarget omega₀ =
        v13RealLinearMessageOfPublic i₀
          (v13RealLinearNoTargetRowsPublicInput omega₀.base) :=
      v13RealLinearNoTargetRowsCNFReadout_eq_publicMessage omega₀
    _ =
        v13RealLinearMessageOfPublic i₀
          (v13RealLinearNoTargetRowsPublicInput omega₁.base) := by
      rw [hPublic]
    _ = v13RealLinearNoTargetRowsCNFTarget omega₁ :=
      (v13RealLinearNoTargetRowsCNFReadout_eq_publicMessage omega₁).symm

/-- A manuscript-facing hidden gauge action should be able to move the hidden
witness while preserving the public instance.  This shape asks only for that
witness-changing part over the concrete no-target-rows CNF world. -/
def V13RealLinearNoTargetRowsCNFWitnessChangingGaugeAction {m : Nat}
    (i₀ : Fin m) : Prop :=
  ∃ act :
      Bool ->
        V13RealLinearNoTargetRowsCNFWorld m i₀ ->
          V13RealLinearNoTargetRowsCNFWorld m i₀,
    (∀ omega,
      v13RealLinearNoTargetRowsPublicInput (act true omega).base =
        v13RealLinearNoTargetRowsPublicInput omega.base) ∧
      ∃ omega,
        (act true omega).assignment ≠ omega.assignment

/-- In the ungauged no-target-rows CNF surface, public CNF input equality
already fixes the satisfying witness assignment. -/
theorem v13RealLinearNoTargetRowsCNF_assignment_eq_of_publicInput_eq
    {m : Nat} {i₀ : Fin m}
    {omega₀ omega₁ : V13RealLinearNoTargetRowsCNFWorld m i₀}
    (hPublic :
      v13RealLinearNoTargetRowsPublicInput omega₀.base =
        v13RealLinearNoTargetRowsPublicInput omega₁.base) :
    omega₀.assignment = omega₁.assignment := by
  have hOmega₀ :
      omega₀.assignment =
        v13RealLinearCNFDecodedAssignment
          (v13RealLinearNoTargetRowsPublicInput omega₀.base) := by
    funext j
    exact v13RealLinearCNFFormula_forces_decodedBit omega₀.sat j
  have hOmega₁ :
      omega₁.assignment =
        v13RealLinearCNFDecodedAssignment
          (v13RealLinearNoTargetRowsPublicInput omega₁.base) := by
    funext j
    exact v13RealLinearCNFFormula_forces_decodedBit omega₁.sat j
  calc
    omega₀.assignment =
        v13RealLinearCNFDecodedAssignment
          (v13RealLinearNoTargetRowsPublicInput omega₀.base) := hOmega₀
    _ =
        v13RealLinearCNFDecodedAssignment
          (v13RealLinearNoTargetRowsPublicInput omega₁.base) := by
      rw [hPublic]
    _ = omega₁.assignment := hOmega₁.symm

/-- A nontrivial hidden public fiber for the ungauged no-target-rows CNF
surface would be two verifier-valid worlds over the same public CNF input
with distinct satisfying assignments. -/
def V13RealLinearNoTargetRowsCNFNontrivialPublicFiber {m : Nat}
    (i₀ : Fin m) : Prop :=
  ∃ omega₀ omega₁ : V13RealLinearNoTargetRowsCNFWorld m i₀,
    v13RealLinearNoTargetRowsPublicInput omega₀.base =
      v13RealLinearNoTargetRowsPublicInput omega₁.base ∧
    omega₀.assignment ≠ omega₁.assignment

/-- Named singleton-fiber obstruction for the ungauged no-target-rows CNF
surface: there is no hidden witness degree of freedom over fixed public CNF
syntax before adding the gauge buffer. -/
theorem v13RealLinearNoTargetRowsCNF_nontrivialPublicFiber_obstruction
    {m : Nat} (i₀ : Fin m) :
    ¬ V13RealLinearNoTargetRowsCNFNontrivialPublicFiber i₀ := by
  rintro ⟨omega₀, omega₁, hPublic, hDifferent⟩
  exact hDifferent
    (v13RealLinearNoTargetRowsCNF_assignment_eq_of_publicInput_eq hPublic)

/-- Named hidden-gauge obstruction for the all-bits-locking real linear CNF:
because every public instance has a unique satisfying assignment, no
public-preserving action can change a satisfying witness assignment.  The
current CNF therefore lacks the free hidden witness coordinate needed for a
nontrivial manuscript-style gauge action. -/
theorem
    v13RealLinearNoTargetRowsCNF_hiddenWitnessGaugeAction_obstruction
    {m : Nat} (i₀ : Fin m) :
    ¬ V13RealLinearNoTargetRowsCNFWitnessChangingGaugeAction i₀ := by
  rintro ⟨act, hPublic, omega, hchanges⟩
  exact hchanges
    (v13RealLinearNoTargetRowsCNF_assignment_eq_of_publicInput_eq
      (hPublic omega))

/-- Public-coordinate history field lifted from the base no-target-rows
surface to the concrete CNF world. -/
noncomputable def v13RealLinearNoTargetRowsCNFPublicCoordinateField
    {m : Nat} {i₀ : Fin m}
    (coordinate : V13RealLinearPublicCoordinate m) :
    FiniteSigmaField (V13RealLinearNoTargetRowsCNFWorld m i₀) where
  Atom := ZMod 2
  atomDecidable := inferInstance
  atom := fun omega =>
    v13RealLinearCoordinateValue coordinate
      (v13RealLinearNoTargetRowsPublicInput omega.base)

/-- The CNF readout target agrees with the base no-target-rows target bit. -/
theorem v13RealLinearNoTargetRowsCNFReadout_eq_targetBit {m : Nat}
    {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsCNFWorld m i₀) :
    v13RealLinearNoTargetRowsCNFTarget omega =
      v13RealLinearNoTargetRowsTargetBit omega.base := by
  calc
    v13RealLinearNoTargetRowsCNFTarget omega =
        v13RealLinearMessageOfPublic i₀
          (v13RealLinearNoTargetRowsPublicInput omega.base) :=
      v13RealLinearCNFReadout_eq_publicMessage_of_valid i₀ omega.sat
    _ = v13RealLinearNoTargetRowsTargetBit omega.base := by
      have hdecode :=
        v13RealLinearNoTargetRows_fullPublic_decodes_target i₀ omega.base
      simpa [v13RealLinearMessageOfPublic,
        v13RealLinearNoTargetRowsTargetBit, v13RealLinearFullDecoder]
        using congrArg v13RealLinearBit hdecode

/-- Target-true public-coordinate fibers in the CNF world are the corresponding
base no-target-rows fibers. -/
noncomputable def v13RealLinearNoTargetRowsCNFFiberTrueEquivBase
    {m : Nat} {i₀ : Fin m}
    (coordinate : V13RealLinearPublicCoordinate m) (value : ZMod 2) :
    FiberTrue
        (fun omega : V13RealLinearNoTargetRowsCNFWorld m i₀ =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega.base))
        (@v13RealLinearNoTargetRowsCNFTarget m i₀) value ≃
      FiberTrue
        (fun omega : V13RealLinearNoTargetRowsWorld m i₀ =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega))
        (@v13RealLinearNoTargetRowsTargetBit m i₀) value where
  toFun := fun omega =>
    ⟨omega.val.base, by
      exact ⟨omega.property.1,
        by
          have htarget :=
            v13RealLinearNoTargetRowsCNFReadout_eq_targetBit omega.val
          exact htarget ▸ omega.property.2⟩⟩
  invFun := fun omega =>
    ⟨v13RealLinearNoTargetRowsCNFWorldOfBase omega.val, by
      constructor
      · exact omega.property.1
      · rw [v13RealLinearNoTargetRowsCNFReadout_eq_targetBit]
        exact omega.property.2⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    exact v13RealLinearNoTargetRowsCNFWorldBaseEquiv.left_inv omega.val
  right_inv := by
    intro omega
    rfl

/-- Target-false public-coordinate fibers in the CNF world are the
corresponding base no-target-rows fibers. -/
noncomputable def v13RealLinearNoTargetRowsCNFFiberFalseEquivBase
    {m : Nat} {i₀ : Fin m}
    (coordinate : V13RealLinearPublicCoordinate m) (value : ZMod 2) :
    FiberFalse
        (fun omega : V13RealLinearNoTargetRowsCNFWorld m i₀ =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega.base))
        (@v13RealLinearNoTargetRowsCNFTarget m i₀) value ≃
      FiberFalse
        (fun omega : V13RealLinearNoTargetRowsWorld m i₀ =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega))
        (@v13RealLinearNoTargetRowsTargetBit m i₀) value where
  toFun := fun omega =>
    ⟨omega.val.base, by
      exact ⟨omega.property.1,
        by
          have htarget :=
            v13RealLinearNoTargetRowsCNFReadout_eq_targetBit omega.val
          exact htarget ▸ omega.property.2⟩⟩
  invFun := fun omega =>
    ⟨v13RealLinearNoTargetRowsCNFWorldOfBase omega.val, by
      constructor
      · exact omega.property.1
      · rw [v13RealLinearNoTargetRowsCNFReadout_eq_targetBit]
        exact omega.property.2⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    exact v13RealLinearNoTargetRowsCNFWorldBaseEquiv.left_inv omega.val
  right_inv := by
    intro omega
    rfl

/-- Public-coordinate conditioning balance transfers from the base
no-target-rows surface to the concrete CNF world. -/
theorem v13RealLinearNoTargetRowsCNF_publicCoordinate_balancedConditioning
    {m : Nat} (i₀ : Fin m)
    (coordinate : V13RealLinearPublicCoordinate m) :
    BalancedConditioning
      (v13RealLinearNoTargetRowsCNFPublicCoordinateField (i₀ := i₀)
        coordinate)
      (@v13RealLinearNoTargetRowsCNFTarget m i₀) := by
  classical
  change Neutral
    (fun omega : V13RealLinearNoTargetRowsCNFWorld m i₀ =>
      v13RealLinearCoordinateValue coordinate
        (v13RealLinearNoTargetRowsPublicInput omega.base))
    (@v13RealLinearNoTargetRowsCNFTarget m i₀)
  intro value
  calc
    Fintype.card
        (FiberTrue
          (fun omega : V13RealLinearNoTargetRowsCNFWorld m i₀ =>
            v13RealLinearCoordinateValue coordinate
              (v13RealLinearNoTargetRowsPublicInput omega.base))
          (@v13RealLinearNoTargetRowsCNFTarget m i₀) value) =
        Fintype.card
          (FiberTrue
            (fun omega : V13RealLinearNoTargetRowsWorld m i₀ =>
              v13RealLinearCoordinateValue coordinate
                (v13RealLinearNoTargetRowsPublicInput omega))
            (@v13RealLinearNoTargetRowsTargetBit m i₀) value) :=
      Fintype.card_congr
        (v13RealLinearNoTargetRowsCNFFiberTrueEquivBase coordinate value)
    _ =
        Fintype.card
          (FiberFalse
            (fun omega : V13RealLinearNoTargetRowsWorld m i₀ =>
              v13RealLinearCoordinateValue coordinate
                (v13RealLinearNoTargetRowsPublicInput omega))
            (@v13RealLinearNoTargetRowsTargetBit m i₀) value) := by
      have h :=
        v13RealLinearNoTargetRows_publicCoordinate_balancedConditioning
          i₀ coordinate
      change Neutral
        (fun omega : V13RealLinearNoTargetRowsWorld m i₀ =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega))
        (@v13RealLinearNoTargetRowsTargetBit m i₀) at h
      exact h value
    _ =
        Fintype.card
          (FiberFalse
            (fun omega : V13RealLinearNoTargetRowsCNFWorld m i₀ =>
              v13RealLinearCoordinateValue coordinate
                (v13RealLinearNoTargetRowsPublicInput omega.base))
            (@v13RealLinearNoTargetRowsCNFTarget m i₀) value) :=
      (Fintype.card_congr
        (v13RealLinearNoTargetRowsCNFFiberFalseEquivBase
          coordinate value)).symm

/-- Constant-true correct fibers in the CNF world are the corresponding base
no-target-rows fibers. -/
noncomputable def v13RealLinearNoTargetRowsCNFCorrectTrueEquivBase
    {m : Nat} {i₀ : Fin m} :
    {omega : V13RealLinearNoTargetRowsCNFWorld m i₀ //
      (fun _ : V13RealLinearNoTargetRowsCNFWorld m i₀ => true) omega =
        v13RealLinearNoTargetRowsCNFTarget omega} ≃
      {omega : V13RealLinearNoTargetRowsWorld m i₀ //
        (fun _ : V13RealLinearNoTargetRowsWorld m i₀ => true) omega =
          v13RealLinearNoTargetRowsTargetBit omega} where
  toFun := fun omega =>
    ⟨omega.val.base, by
      have htarget :=
        v13RealLinearNoTargetRowsCNFReadout_eq_targetBit omega.val
      exact htarget ▸ omega.property⟩
  invFun := fun omega =>
    ⟨v13RealLinearNoTargetRowsCNFWorldOfBase omega.val, by
      rw [v13RealLinearNoTargetRowsCNFReadout_eq_targetBit]
      exact omega.property⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    exact v13RealLinearNoTargetRowsCNFWorldBaseEquiv.left_inv omega.val
  right_inv := by
    intro omega
    rfl

/-- Global target balance transfers from the base no-target-rows surface to
the concrete CNF world. -/
theorem v13RealLinearNoTargetRowsCNF_target_balanced {m : Nat}
    (i₀ : Fin m) (hm : 1 < m) :
    BalancedBit (@v13RealLinearNoTargetRowsCNFTarget m i₀) := by
  unfold BalancedBit globalDecoderSuccess
  have hcorrect :
      Fintype.card
        {omega : V13RealLinearNoTargetRowsCNFWorld m i₀ //
          (fun _ : V13RealLinearNoTargetRowsCNFWorld m i₀ => true) omega =
            v13RealLinearNoTargetRowsCNFTarget omega} =
        Fintype.card
        {omega : V13RealLinearNoTargetRowsWorld m i₀ //
          (fun _ : V13RealLinearNoTargetRowsWorld m i₀ => true) omega =
            v13RealLinearNoTargetRowsTargetBit omega} :=
    Fintype.card_congr v13RealLinearNoTargetRowsCNFCorrectTrueEquivBase
  have hall :
      Fintype.card (V13RealLinearNoTargetRowsCNFWorld m i₀) =
        Fintype.card (V13RealLinearNoTargetRowsWorld m i₀) :=
    Fintype.card_congr v13RealLinearNoTargetRowsCNFWorldBaseEquiv
  rw [hcorrect, hall]
  exact v13RealLinearNoTargetRows_target_balanced i₀ hm

/-- Structural `admissibleHistories` transfer for the concrete no-target-rows
CNF world using a single public-coordinate history field. -/
theorem v13RealLinearNoTargetRowsCNF_admissibleHistories {m : Nat}
    (i₀ : Fin m) (coordinate : V13RealLinearPublicCoordinate m)
    (hm : 1 < m) :
    BalancedBit (@v13RealLinearNoTargetRowsCNFTarget m i₀) ∧
      BalancedConditioning
        (v13RealLinearNoTargetRowsCNFPublicCoordinateField (i₀ := i₀)
          coordinate)
        (@v13RealLinearNoTargetRowsCNFTarget m i₀) :=
  ⟨v13RealLinearNoTargetRowsCNF_target_balanced i₀ hm,
    v13RealLinearNoTargetRowsCNF_publicCoordinate_balancedConditioning
      i₀ coordinate⟩

/-- Pair-neutrality transfers from the no-target-rows public surface to the
CNF world when the neutral skeleton is the base no-target-rows map skeleton. -/
theorem v13RealLinearNoTargetRowsCNF_pairNeutral {m : Nat}
    {i₀ : Fin m} :
    PairNeutral
      (@v13RealLinearNoTargetRowsCNFOppositeSupport m i₀)
      (@v13RealLinearNoTargetRowsCNFNeutralSkeleton m i₀) := by
  intro omega₀ omega₁ hSupport
  exact
    v13RealLinearNoTargetRows_pairNeutral omega₀.base omega₁.base hSupport

/-- The opposite-message pair transfers through canonical satisfying CNF
assignments. -/
theorem v13RealLinearNoTargetRowsCNF_hasMessageOppositePair {m : Nat}
    (i₀ : Fin m) (hm : 1 < m) :
    HasMessageOppositePair
      (@v13RealLinearNoTargetRowsCNFOppositeSupport m i₀)
      (@v13RealLinearNoTargetRowsCNFTarget m i₀) := by
  rcases v13RealLinearNoTargetRows_hasMessageOppositePair i₀ hm with
    ⟨omega₀, omega₁, hSupport, h0, h1⟩
  refine
    ⟨v13RealLinearNoTargetRowsCNFWorldOfBase omega₀,
      v13RealLinearNoTargetRowsCNFWorldOfBase omega₁,
      hSupport, ?_, ?_⟩
  · rw [v13RealLinearNoTargetRowsCNFReadout_eq_targetBit]
    exact h0
  · rw [v13RealLinearNoTargetRowsCNFReadout_eq_targetBit]
    exact h1

/-- Structural `noPublicTargetTags` transfer for the concrete real linear CNF
world over the adjusted no-target-rows surface.  This transfers the
manuscript-shaped neutral-skeleton field; it does not erase the separate fact
that the full all-bits-locking formula syntax exposes the target-unit tag. -/
theorem v13RealLinearNoTargetRowsCNF_noPublicTargetTags {m : Nat}
    (i₀ : Fin m) (hm : 1 < m) :
    PairNeutral
        (@v13RealLinearNoTargetRowsCNFOppositeSupport m i₀)
        (@v13RealLinearNoTargetRowsCNFNeutralSkeleton m i₀) ∧
      HasMessageOppositePair
        (@v13RealLinearNoTargetRowsCNFOppositeSupport m i₀)
        (@v13RealLinearNoTargetRowsCNFTarget m i₀) ∧
        ¬ ∃ f : V13RealLinearNoTargetRowsMap m i₀ -> Bool,
          ∀ omega : V13RealLinearNoTargetRowsCNFWorld m i₀,
            v13RealLinearNoTargetRowsCNFTarget omega =
              f (v13RealLinearNoTargetRowsCNFNeutralSkeleton omega) := by
  have hPair :
      PairNeutral
        (@v13RealLinearNoTargetRowsCNFOppositeSupport m i₀)
        (@v13RealLinearNoTargetRowsCNFNeutralSkeleton m i₀) :=
    v13RealLinearNoTargetRowsCNF_pairNeutral
  have hOpp :
      HasMessageOppositePair
        (@v13RealLinearNoTargetRowsCNFOppositeSupport m i₀)
        (@v13RealLinearNoTargetRowsCNFTarget m i₀) :=
    v13RealLinearNoTargetRowsCNF_hasMessageOppositePair i₀ hm
  exact
    ⟨hPair, hOpp,
      neutralSkeleton_not_sufficient
        (@v13RealLinearNoTargetRowsCNFOppositeSupport m i₀)
        (@v13RealLinearNoTargetRowsCNFNeutralSkeleton m i₀)
        (@v13RealLinearNoTargetRowsCNFTarget m i₀)
        hPair hOpp⟩

/-- Readout-level `noPublicReadoutTags` transfer for the concrete real
linear CNF world over the adjusted no-target-rows surface: no function of the
neutral no-target-row skeleton can predict the selected-coordinate readout
for every verifier-valid CNF witness. -/
theorem v13RealLinearNoTargetRowsCNF_noPublicReadoutTags {m : Nat}
    (i₀ : Fin m) (hm : 1 < m) :
    ¬ ∃ f : V13RealLinearNoTargetRowsMap m i₀ -> Bool,
      ∀ {Y : V13RealLinearNoTargetRowsWorld m i₀}
        {W : V13RealLinearCNFWitness m},
        v13RealLinearCNFVerifier
            (v13RealLinearNoTargetRowsPublicInput Y) W →
          v13RealLinearCNFReadout i₀ W =
            f (v13RealLinearNoTargetRowsNeutralSkeleton Y) := by
  intro htag
  rcases htag with ⟨f, hf⟩
  have hNoTarget :
      ¬ ∃ f : V13RealLinearNoTargetRowsMap m i₀ -> Bool,
        ∀ omega : V13RealLinearNoTargetRowsCNFWorld m i₀,
          v13RealLinearNoTargetRowsCNFTarget omega =
            f (v13RealLinearNoTargetRowsCNFNeutralSkeleton omega) :=
    (v13RealLinearNoTargetRowsCNF_noPublicTargetTags i₀ hm).2.2
  exact hNoTarget
    ⟨f, by
      intro omega
      have hReadout :=
        hf (Y := omega.base) (W := omega.assignment) omega.sat
      simpa [v13RealLinearNoTargetRowsCNFTarget,
        v13RealLinearNoTargetRowsCNFNeutralSkeleton] using hReadout⟩

/-! ## No-target-rows gauge-buffered CNF construction -/

/-- Gauge-buffered CNF world over the adjusted no-target-rows real linear
surface.  The locked witness coordinates satisfy the public instance, while
one extra hidden gauge coordinate remains free. -/
structure V13RealLinearNoTargetRowsGaugeCNFWorld
    (m : Nat) (i₀ : Fin m) where
  base : V13RealLinearNoTargetRowsWorld m i₀
  assignment : V13RealLinearGaugeCNFWitness m
  sat :
    v13RealLinearGaugeCNFVerifier
      (v13RealLinearNoTargetRowsPublicInput base) assignment

/-- Canonical no-target-rows gauge-buffered CNF world with a chosen hidden
gauge bit. -/
def v13RealLinearNoTargetRowsGaugeCNFWorldOfBase {m : Nat}
    {i₀ : Fin m} (omega : V13RealLinearNoTargetRowsWorld m i₀)
    (gauge : Bool) :
    V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ where
  base := omega
  assignment :=
    v13RealLinearGaugeCNFAssignment
      (v13RealLinearNoTargetRowsPublicInput omega) gauge
  sat :=
    v13RealLinearGaugeCNFFormula_satisfied_assignment
      (v13RealLinearNoTargetRowsPublicInput omega) gauge

/-- No-target-rows gauge-buffered CNF world whose satisfying assignment is
recovered by the explicit P=NP-side bit-fixing self-reduction. -/
def v13RealLinearNoTargetRowsGaugeCNFWorldOfSelfReduction
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (omega : V13RealLinearNoTargetRowsWorld m i₀) :
    V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ where
  base := omega
  assignment :=
    v13RealLinearGaugeCNFSelfReductionAssignment D
      (v13RealLinearNoTargetRowsPublicInput omega)
  sat :=
    v13RealLinearGaugeCNFSelfReductionAssignment_satisfies D
      (v13RealLinearNoTargetRowsPublicInput omega)

/-- Target readout for the no-target-rows gauge-buffered CNF world. -/
def v13RealLinearNoTargetRowsGaugeCNFTarget {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) : Bool :=
  v13RealLinearGaugeCNFReadout i₀ omega.assignment

/-- Hidden-gauge readout for the no-target-rows gauge-buffered CNF world. -/
def v13RealLinearNoTargetRowsGaugeCNFHiddenGauge {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) : Bool :=
  v13RealLinearGaugeCNFHiddenGauge omega.assignment

/-- The no-target-rows gauge-buffered CNF target readout is the fixed public
message of its concrete public instance. -/
theorem v13RealLinearNoTargetRowsGaugeCNFReadout_eq_publicMessage
    {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFTarget omega =
      v13RealLinearMessageOfPublic i₀
        (v13RealLinearNoTargetRowsPublicInput omega.base) :=
  v13RealLinearGaugeCNFReadout_eq_publicMessage_of_valid i₀ omega.sat

/-- The no-target-rows gauge-buffered CNF world as a concrete
single-message SAT spine: public input is the adjusted no-target-rows real
linear instance, hidden witness is the gauge-buffered CNF assignment, and
readout is the selected message coordinate. -/
def v13RealLinearNoTargetRowsGaugeCNFSingleMessageSATSpine
    {m : Nat} (i₀ : Fin m) :
    RealSingleMessageSATSpine
      (V13RealLinearNoTargetRowsGaugeCNFWorld m i₀)
      (V13RealLinearPublic m)
      (V13RealLinearGaugeCNFWitness m) where
  publicInput := fun omega =>
    v13RealLinearNoTargetRowsPublicInput omega.base
  witnessOfWorld := fun omega => omega.assignment
  verifier := v13RealLinearGaugeCNFVerifier
  messageOfPublic := v13RealLinearMessageOfPublic i₀
  witnessReadout := v13RealLinearGaugeCNFReadout i₀
  target := v13RealLinearNoTargetRowsGaugeCNFTarget
  worldWitnessValid := by
    intro omega
    exact omega.sat
  readout_eq_message_of_valid := by
    intro Y W hW
    exact v13RealLinearGaugeCNFReadout_eq_publicMessage_of_valid i₀ hW
  target_eq_message := by
    intro omega
    exact v13RealLinearNoTargetRowsGaugeCNFReadout_eq_publicMessage omega

/-- Structural `singleMessage` projected from the concrete no-target-rows
gauge-CNF SAT spine. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFSingleMessageSATSpine_singleMessage
    {m : Nat} (i₀ : Fin m) :
    ∀ omega₀ omega₁ : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀,
      v13RealLinearNoTargetRowsPublicInput omega₀.base =
        v13RealLinearNoTargetRowsPublicInput omega₁.base ->
      v13RealLinearNoTargetRowsGaugeCNFTarget omega₀ =
        v13RealLinearNoTargetRowsGaugeCNFTarget omega₁ :=
  (v13RealLinearNoTargetRowsGaugeCNFSingleMessageSATSpine i₀).singleMessage

/-- Any verifier-valid gauge-CNF witness over the same no-target-rows public
instance reads the fixed public message coordinate. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFSingleMessageSATSpine_readout_eq_publicMessage
    {m : Nat} (i₀ : Fin m) {Y : V13RealLinearPublic m}
    {W : V13RealLinearGaugeCNFWitness m}
    (hW : v13RealLinearGaugeCNFVerifier Y W) :
    v13RealLinearGaugeCNFReadout i₀ W =
      v13RealLinearMessageOfPublic i₀ Y :=
  (v13RealLinearNoTargetRowsGaugeCNFSingleMessageSATSpine i₀)
    |>.readout_eq_message_of_valid hW

/-- Structural `singleMessage` transfer for the no-target-rows
gauge-buffered CNF world. -/
theorem v13RealLinearNoTargetRowsGaugeCNF_singleMessage {m : Nat}
    (i₀ : Fin m) :
    ∀ omega₀ omega₁ : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀,
      v13RealLinearNoTargetRowsPublicInput omega₀.base =
        v13RealLinearNoTargetRowsPublicInput omega₁.base ->
      v13RealLinearNoTargetRowsGaugeCNFTarget omega₀ =
        v13RealLinearNoTargetRowsGaugeCNFTarget omega₁ := by
  intro omega₀ omega₁ hPublic
  calc
    v13RealLinearNoTargetRowsGaugeCNFTarget omega₀ =
        v13RealLinearMessageOfPublic i₀
          (v13RealLinearNoTargetRowsPublicInput omega₀.base) :=
      v13RealLinearNoTargetRowsGaugeCNFReadout_eq_publicMessage omega₀
    _ =
        v13RealLinearMessageOfPublic i₀
          (v13RealLinearNoTargetRowsPublicInput omega₁.base) := by
      rw [hPublic]
    _ = v13RealLinearNoTargetRowsGaugeCNFTarget omega₁ :=
      (v13RealLinearNoTargetRowsGaugeCNFReadout_eq_publicMessage
        omega₁).symm

/-- The neutral skeleton of a no-target-rows gauge-buffered CNF world is the
same map skeleton as the base no-target-rows world. -/
def v13RealLinearNoTargetRowsGaugeCNFNeutralSkeleton
    {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    V13RealLinearNoTargetRowsMap m i₀ :=
  v13RealLinearNoTargetRowsNeutralSkeleton omega.base

/-- Opposite support for the no-target-rows gauge-buffered CNF world is
inherited from the base no-target-rows world. -/
def v13RealLinearNoTargetRowsGaugeCNFOppositeSupport
    {m : Nat} {i₀ : Fin m}
    (omega₀ omega₁ : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    Prop :=
  v13RealLinearNoTargetRowsOppositeSupport omega₀.base omega₁.base

/-- The gauge-buffered CNF readout target agrees with the base
no-target-rows target bit. -/
theorem v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit
    {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFTarget omega =
      v13RealLinearNoTargetRowsTargetBit omega.base := by
  calc
    v13RealLinearNoTargetRowsGaugeCNFTarget omega =
        v13RealLinearMessageOfPublic i₀
          (v13RealLinearNoTargetRowsPublicInput omega.base) :=
      v13RealLinearNoTargetRowsGaugeCNFReadout_eq_publicMessage omega
    _ = v13RealLinearNoTargetRowsTargetBit omega.base := by
      have hdecode :=
        v13RealLinearNoTargetRows_fullPublic_decodes_target i₀ omega.base
      simpa [v13RealLinearMessageOfPublic,
        v13RealLinearNoTargetRowsTargetBit, v13RealLinearFullDecoder]
        using congrArg v13RealLinearBit hdecode

/-- In the no-target-rows gauge-buffered CNF surface, bit-fixing under the
explicit P=NP-side SAT decider recovers a satisfying witness whose readout is
the hidden target bit of the base world. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFSelfReduction_target_eq_targetBit
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (omega : V13RealLinearNoTargetRowsWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFTarget
        (v13RealLinearNoTargetRowsGaugeCNFWorldOfSelfReduction D omega) =
      v13RealLinearNoTargetRowsTargetBit omega := by
  calc
    v13RealLinearNoTargetRowsGaugeCNFTarget
        (v13RealLinearNoTargetRowsGaugeCNFWorldOfSelfReduction D omega) =
        v13RealLinearMessageOfPublic i₀
          (v13RealLinearNoTargetRowsPublicInput omega) := by
      simpa [v13RealLinearNoTargetRowsGaugeCNFTarget,
        v13RealLinearNoTargetRowsGaugeCNFWorldOfSelfReduction] using
        v13RealLinearGaugeCNFSelfReduction_readout_eq_publicMessage
          i₀ D (v13RealLinearNoTargetRowsPublicInput omega)
    _ = v13RealLinearNoTargetRowsTargetBit omega := by
      have hdecode :=
        v13RealLinearNoTargetRows_fullPublic_decodes_target i₀ omega
      simpa [v13RealLinearMessageOfPublic,
        v13RealLinearNoTargetRowsTargetBit, v13RealLinearFullDecoder]
        using congrArg v13RealLinearBit hdecode

/-- The P=NP-side bit-fixing witness for a no-target-rows gauge-CNF public
instance has the same locked-coordinate readout as any verifier-valid witness
for that same public instance. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFSelfReduction_readout_eq_validWitness_readout
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    {omega : V13RealLinearNoTargetRowsWorld m i₀}
    {W : V13RealLinearGaugeCNFWitness m}
    (hW :
      v13RealLinearGaugeCNFVerifier
        (v13RealLinearNoTargetRowsPublicInput omega) W) :
    v13RealLinearGaugeCNFReadout i₀
        (v13RealLinearGaugeCNFSelfReductionAssignment D
          (v13RealLinearNoTargetRowsPublicInput omega)) =
      v13RealLinearGaugeCNFReadout i₀ W :=
  v13RealLinearGaugeCNFSelfReduction_readout_eq_validWitness_readout
    i₀ D hW

/-- World-level readout form of the raw no-target-rows gauge-CNF
self-reduction theorem: the explicit P=NP-side bit-fixing world has the same
target readout as any verifier-valid world over the same base instance. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFSelfReduction_target_eq_validWorld_target
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFTarget
        (v13RealLinearNoTargetRowsGaugeCNFWorldOfSelfReduction
          D omega.base) =
      v13RealLinearNoTargetRowsGaugeCNFTarget omega := by
  calc
    v13RealLinearNoTargetRowsGaugeCNFTarget
        (v13RealLinearNoTargetRowsGaugeCNFWorldOfSelfReduction
          D omega.base) =
        v13RealLinearNoTargetRowsTargetBit omega.base :=
      v13RealLinearNoTargetRowsGaugeCNFSelfReduction_target_eq_targetBit
        D omega.base
    _ = v13RealLinearNoTargetRowsGaugeCNFTarget omega :=
      (v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit omega).symm

/-- On the concrete no-target-rows gauge-CNF carrier, the explicit P=NP-side
self-reduction chooses the canonical `false` representative of the free
hidden-gauge fiber. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFWorldOfSelfReduction_hiddenGauge_false
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (omega : V13RealLinearNoTargetRowsWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFHiddenGauge
        (v13RealLinearNoTargetRowsGaugeCNFWorldOfSelfReduction D omega) =
      false := by
  simpa [v13RealLinearNoTargetRowsGaugeCNFHiddenGauge,
    v13RealLinearNoTargetRowsGaugeCNFWorldOfSelfReduction] using
    v13RealLinearGaugeCNFSelfReductionAssignment_hiddenGauge_false
      D (v13RealLinearNoTargetRowsPublicInput omega)

/-- The no-target-rows self-reduction world has exactly the canonical
`false` hidden-gauge assignment over the same base public instance. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFWorldOfSelfReduction_assignment_eq_base_false
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (omega : V13RealLinearNoTargetRowsWorld m i₀) :
    (v13RealLinearNoTargetRowsGaugeCNFWorldOfSelfReduction
        D omega).assignment =
      (v13RealLinearNoTargetRowsGaugeCNFWorldOfBase
        omega false).assignment := by
  simpa [v13RealLinearNoTargetRowsGaugeCNFWorldOfSelfReduction,
    v13RealLinearNoTargetRowsGaugeCNFWorldOfBase] using
    v13RealLinearGaugeCNFSelfReductionAssignment_eq_canonical_false
      D (v13RealLinearNoTargetRowsPublicInput omega)

/-! ## No-target-rows gauge CNF Appendix-D/I readout construction -/

/-- Regression-only Appendix-D-shaped locked core.  Its definition
`readPredicate := (message = targetBit omega)` bakes the desired global message
directly into acceptance.  Therefore its `PublicMessageInvariant` proof below
is premise-baking and is explicitly excluded from evidence that D.8 has been
constructed from a bounded-arity lock/readout layer. -/
noncomputable def v13RealLinearNoTargetRowsGaugeCNFAppendixDLockedCore
    {m : Nat} (i₀ : Fin m) :
    AppendixDLockedCore
      (V13RealLinearNoTargetRowsWorld m i₀)
      (V13RealLinearGaugeCNFWitness m)
      Unit
      Bool where
  publicLockFinite := inferInstance
  quotientFinite := inferInstance
  lockAuxFinite := inferInstance
  messageFinite := inferInstance
  support := fun _omega => True
  lockPredicate := fun omega W _unit _message =>
    v13RealLinearGaugeCNFVerifier
      (v13RealLinearNoTargetRowsPublicInput omega) W
  readPredicate := fun omega _W _unit message =>
    message = v13RealLinearNoTargetRowsTargetBit omega

/-- A verifier-valid no-target-rows gauge-CNF witness determines an
Appendix-D locked completion whose message is the forced base target bit. -/
noncomputable def v13RealLinearNoTargetRowsGaugeCNFLockedCompletionOfWitness
    {m : Nat} {i₀ : Fin m}
    {omega : V13RealLinearNoTargetRowsWorld m i₀}
    (W : V13RealLinearGaugeCNFWitness m)
    (hW :
      v13RealLinearGaugeCNFVerifier
        (v13RealLinearNoTargetRowsPublicInput omega) W) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixDLockedCore i₀)
      |>.LockedCompletion omega where
  quotient := W
  lockAux := ()
  message := v13RealLinearNoTargetRowsTargetBit omega
  lock_ok := by
    simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixDLockedCore]
      using hW
  read_ok := by
    simp [v13RealLinearNoTargetRowsGaugeCNFAppendixDLockedCore]

/-- Premise-baking regression: the public-message invariant follows because
the read predicate was defined to assert `message = targetBit omega`.  This is
not construction evidence for Appendix D.8. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixD_publicMessageInvariant
    {m : Nat} (i₀ : Fin m) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixDLockedCore i₀)
      |>.PublicMessageInvariant
        (@v13RealLinearNoTargetRowsTargetBit m i₀) := by
  intro omega _hSupport L
  simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixDLockedCore]
    using L.read_ok

/-- Therefore the concrete no-target-rows gauge-CNF locked core satisfies
Appendix-D locked-message rigidity. -/
theorem v13RealLinearNoTargetRowsGaugeCNFAppendixD_lockedMessageRigidity
    {m : Nat} (i₀ : Fin m) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixDLockedCore i₀)
      |>.LockedMessageRigidity :=
  AppendixDLockedCore.lockedMessageRigidity_of_publicMessageInvariant
    (v13RealLinearNoTargetRowsGaugeCNFAppendixDLockedCore i₀)
    (v13RealLinearNoTargetRowsGaugeCNFAppendixD_publicMessageInvariant
      i₀)

/-- No-target-rows gauge-buffered CNF instantiated in the stronger
Appendix-I readout interface over its real Appendix-D locked core.  The CNF
is the existing concrete gauge-buffered formula over the adjusted public
input, extraction is identity, and the fixed projection is the selected
locked coordinate. -/
noncomputable def v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
    {m : Nat} (i₀ : Fin m) :
    AppendixICNFReadoutData
      (V13RealLinearNoTargetRowsWorld m i₀)
      (V13RealLinearGaugeCNFWitness m)
      Unit
      Bool
      (V13RealLinearNoTargetRowsWorld m i₀)
      (fun _omega => V13RealLinearGaugeCNFVar m)
      (fun _omega => V13RealLinearGaugeCNFWitness m) where
  core := v13RealLinearNoTargetRowsGaugeCNFAppendixDLockedCore i₀
  support := fun _omega => True
  publicLock := fun omega => omega
  validWitness := fun omega W =>
    v13RealLinearGaugeCNFVerifier
      (v13RealLinearNoTargetRowsPublicInput omega) W
  witnessMessage := fun _omega W =>
    v13RealLinearGaugeCNFReadout i₀ W
  witnessCompletion := by
    intro omega W hW
    exact
      v13RealLinearNoTargetRowsGaugeCNFLockedCompletionOfWitness
        (i₀ := i₀) W hW
  support_publicLock := by
    intro omega hSupport
    trivial
  witnessMessage_eq_completionMessage := by
    intro omega W hW
    have hReadout :
        v13RealLinearGaugeCNFReadout i₀ W =
          v13RealLinearNoTargetRowsTargetBit omega := by
      calc
        v13RealLinearGaugeCNFReadout i₀ W =
            v13RealLinearMessageOfPublic i₀
              (v13RealLinearNoTargetRowsPublicInput omega) :=
          v13RealLinearGaugeCNFReadout_eq_publicMessage_of_valid i₀ hW
        _ = v13RealLinearNoTargetRowsTargetBit omega := by
          have hdecode :=
            v13RealLinearNoTargetRows_fullPublic_decodes_target i₀ omega
          simpa [v13RealLinearMessageOfPublic,
            v13RealLinearNoTargetRowsTargetBit, v13RealLinearFullDecoder]
            using congrArg v13RealLinearBit hdecode
    simpa [v13RealLinearNoTargetRowsGaugeCNFLockedCompletionOfWitness]
      using hReadout
  formula := fun omega =>
    v13RealLinearGaugeCNFFormula
      (v13RealLinearNoTargetRowsPublicInput omega)
  extract := fun _omega α => α
  projection := fun _omega α =>
    v13RealLinearGaugeCNFReadout i₀ α
  cnfSound := by
    intro omega α hα
    exact hα
  projection_eq_witnessMessage := by
    intro omega α hα
    rfl
  satOnSupport := by
    intro omega _hSupport
    exact
      ⟨v13RealLinearGaugeCNFAssignment
          (v13RealLinearNoTargetRowsPublicInput omega) false,
        v13RealLinearGaugeCNFFormula_satisfied_assignment
          (v13RealLinearNoTargetRowsPublicInput omega) false⟩

/-- The concrete no-target-rows gauge-CNF Appendix-I readout has the
single-message readout property for every supported public instance. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixI_singleMessageReadout
    {m : Nat} (i₀ : Fin m)
    (omega : V13RealLinearNoTargetRowsWorld m i₀) :
    SingleMessageReadout
      (ConcreteCNF.IsSatFormula
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀
          |>.formula omega))
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀
        |>.projection omega) :=
  (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
    |>.singleMessageReadout_of_lockedMessageRigidity
      (v13RealLinearNoTargetRowsGaugeCNFAppendixD_lockedMessageRigidity
        i₀)
      trivial

/-- Structural `singleMessage` transfer at the manuscript CNF-readout layer:
for the concrete no-target-rows Appendix-I CNF data, any two verifier-valid
witness assignments over one supported public instance read the same message. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData_singleMessagePromise
    {m : Nat} (i₀ : Fin m) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
      |>.toManuscriptCNFReadoutData
      |>.SingleMessagePromise := by
  intro Y W W' hY hW hW'
  exact
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
      |>.toAppendixDWitnessData
      |>.singleMessagePromise_of_lockedMessageRigidity
        (v13RealLinearNoTargetRowsGaugeCNFAppendixD_lockedMessageRigidity
          i₀)
        hY hW hW'

/-- Every supported concrete no-target-rows Appendix-I CNF public instance has
a satisfying assignment. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData_supportedSatisfiable
    {m : Nat} (i₀ : Fin m) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
      |>.toManuscriptCNFReadoutData
      |>.SupportedCNFSatisfiable := by
  intro Y hY
  exact
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
      |>.satOnSupport hY

/-- Every verifier-valid semantic witness for the concrete no-target-rows
Appendix-I CNF readout data is represented by the same satisfying CNF
assignment, because extraction is the identity map. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData_cnfExtractionComplete
    {m : Nat} (i₀ : Fin m) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
      |>.toManuscriptCNFReadoutData
      |>.CNFExtractionComplete := by
  intro Y W _hY hW
  exact ⟨W, hW, rfl⟩

/-- The no-target-rows gauge-CNF Appendix-I data supplies the semantic
I.26(i)--(iii) items: satisfiability on support, sound extraction, and fixed
projection readout. -/
theorem v13RealLinearNoTargetRowsGaugeCNFAppendixI_semantic_i26_items
    {m : Nat} (i₀ : Fin m)
    (omega : V13RealLinearNoTargetRowsWorld m i₀) :
    (∃ α : ConcreteCNF.Assignment (V13RealLinearGaugeCNFVar m),
      ConcreteCNF.IsSatFormula
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀
          |>.formula omega) α) ∧
    (∀ α : ConcreteCNF.Assignment (V13RealLinearGaugeCNFVar m),
      ConcreteCNF.IsSatFormula
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀
          |>.formula omega) α →
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀
          |>.validWitness omega α)) ∧
    SingleMessageReadout
      (ConcreteCNF.IsSatFormula
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀
          |>.formula omega))
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀
        |>.projection omega) :=
  (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
    |>.semantic_i26_items_of_lockedMessageRigidity
      (v13RealLinearNoTargetRowsGaugeCNFAppendixD_lockedMessageRigidity
        i₀)
      trivial

/-- The no-target-rows Appendix-I CNF assignments form the concrete real
single-message SAT spine: public instances are adjusted no-target-row worlds,
hidden witnesses are satisfying gauge-CNF assignments, and the public message
is the base target bit. -/
noncomputable def
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSingleMessageSATSpine
    {m : Nat} (i₀ : Fin m) :
    RealSingleMessageSATSpine
      (RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
      (V13RealLinearNoTargetRowsWorld m i₀)
      (RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :=
  realM4CNFSingleMessageSATSpine
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
    (@v13RealLinearNoTargetRowsTargetBit m i₀)
    (fun bit => bit)
    (v13RealLinearNoTargetRowsGaugeCNFAppendixD_publicMessageInvariant
      i₀)

/-- Target bit on the no-target-rows Appendix-I CNF world spine. -/
noncomputable def v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    Bool :=
  realM4CNFMessageOfPublic
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
    (@v13RealLinearNoTargetRowsTargetBit m i₀)
    (fun bit => bit)
    omega.publicInstance

/-- Every verifier-valid witness in the no-target-rows Appendix-I CNF spine
reads the fixed base target bit of its public instance. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessReadout_eq_targetBit
    {m : Nat} (i₀ : Fin m)
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    {W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)}
    (hW :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W) :
    realM4CNFWitnessReadout (fun bit => bit) W =
      v13RealLinearNoTargetRowsTargetBit Y :=
  realM4CNFWitness_readout_eq_publicMessage
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
    (@v13RealLinearNoTargetRowsTargetBit m i₀)
    (fun bit => bit)
    (v13RealLinearNoTargetRowsGaugeCNFAppendixD_publicMessageInvariant
      i₀)
    hW

/-- The satisfying assignment carried by a no-target-rows Appendix-I CNF
world projects to that world's fixed target bit. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorld_projection_eq_target
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀).projection
        omega.publicInstance omega.assignment =
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget omega := by
  have hReadout :
      realM4CNFWitnessReadout (fun bit => bit) omega.toWitness =
        v13RealLinearNoTargetRowsTargetBit omega.publicInstance :=
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessReadout_eq_targetBit
      i₀ (by
        exact ⟨omega.support, ⟨rfl, omega.sat⟩⟩)
  simpa [RealM4CNFWorld.toWitness, realM4CNFWitnessReadout,
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget,
    realM4CNFMessageOfPublic,
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData] using
    hReadout

/-- The hidden witness extracted from a no-target-rows Appendix-I CNF world
reads the same fixed target as the world itself. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorld_toWitness_readout_eq_target
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    realM4CNFWitnessReadout (fun bit => bit) omega.toWitness =
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget omega := by
  simpa [RealM4CNFWorld.toWitness, realM4CNFWitnessReadout]
    using
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorld_projection_eq_target
        omega

/-- Every satisfying assignment returned by SAT search for the concrete
no-target-rows Appendix-I CNF data projects to the fixed target bit of its
public instance. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData_projection_eq_targetBit
    {m : Nat} (i₀ : Fin m)
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    (hY :
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        |>.support Y)
    {α : ConcreteCNF.Assignment (V13RealLinearGaugeCNFVar m)}
    (hα :
      ConcreteCNF.IsSatFormula
        ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          |>.formula Y) α) :
    ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        |>.projection Y α) =
      v13RealLinearNoTargetRowsTargetBit Y := by
  let W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) :=
    { publicInstance := Y
      assignment := α }
  have hValid :
      realM4CNFVerifier
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          Y W := by
    exact ⟨hY, ⟨rfl, hα⟩⟩
  simpa [W, realM4CNFWitnessReadout] using
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessReadout_eq_targetBit
      i₀ hValid

/-- Clause-level witness characterization for the concrete no-target-rows
Appendix-I CNF: every satisfying assignment is the canonical locked
assignment for its public instance, with exactly its own hidden-gauge bit left
free. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSatAssignment_eq_canonical
    {m : Nat} {i₀ : Fin m}
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    {α : ConcreteCNF.Assignment (V13RealLinearGaugeCNFVar m)}
    (hα :
      ConcreteCNF.IsSatFormula
        ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          |>.formula Y) α) :
    α =
      v13RealLinearGaugeCNFAssignment
        (v13RealLinearNoTargetRowsPublicInput Y)
        (v13RealLinearGaugeCNFHiddenGauge α) := by
  have hVerifier :
      v13RealLinearGaugeCNFVerifier
        (v13RealLinearNoTargetRowsPublicInput Y) α := by
    simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData,
      v13RealLinearGaugeCNFVerifier] using hα
  funext v
  cases v with
  | some j =>
      calc
        α (some j) =
            v13RealLinearCNFDecodedAssignment
              (v13RealLinearNoTargetRowsPublicInput Y) j :=
          v13RealLinearGaugeCNFFormula_forces_decodedBit hVerifier j
        _ =
            v13RealLinearGaugeCNFAssignment
              (v13RealLinearNoTargetRowsPublicInput Y)
              (v13RealLinearGaugeCNFHiddenGauge α) (some j) := by
          rfl
  | none =>
      rfl

/-- Two satisfying assignments for the same no-target-rows Appendix-I CNF
instance are equal exactly when their free hidden-gauge bits are equal. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSatAssignment_eq_iff_hiddenGauge_eq
    {m : Nat} {i₀ : Fin m}
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    {α β : ConcreteCNF.Assignment (V13RealLinearGaugeCNFVar m)}
    (hα :
      ConcreteCNF.IsSatFormula
        ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          |>.formula Y) α)
    (hβ :
      ConcreteCNF.IsSatFormula
        ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          |>.formula Y) β) :
    α = β ↔
      v13RealLinearGaugeCNFHiddenGauge α =
        v13RealLinearGaugeCNFHiddenGauge β := by
  constructor
  · intro h
    rw [h]
  · intro hGauge
    rw [
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSatAssignment_eq_canonical
        hα,
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSatAssignment_eq_canonical
        hβ,
      hGauge]

/-- Any two satisfying assignments for the same no-target-rows Appendix-I CNF
instance agree on every locked witness coordinate.  Only the hidden-gauge
coordinate can vary. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSatAssignments_agree_on_lockedCoordinate
    {m : Nat} {i₀ : Fin m}
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    {α β : ConcreteCNF.Assignment (V13RealLinearGaugeCNFVar m)}
    (hα :
      ConcreteCNF.IsSatFormula
        ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          |>.formula Y) α)
    (hβ :
      ConcreteCNF.IsSatFormula
        ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          |>.formula Y) β)
    (j : Fin m) :
    α (some j) = β (some j) := by
  have hVerifierα :
      v13RealLinearGaugeCNFVerifier
        (v13RealLinearNoTargetRowsPublicInput Y) α := by
    simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData,
      v13RealLinearGaugeCNFVerifier] using hα
  have hVerifierβ :
      v13RealLinearGaugeCNFVerifier
        (v13RealLinearNoTargetRowsPublicInput Y) β := by
    simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData,
      v13RealLinearGaugeCNFVerifier] using hβ
  calc
    α (some j) =
        v13RealLinearCNFDecodedAssignment
          (v13RealLinearNoTargetRowsPublicInput Y) j :=
      v13RealLinearGaugeCNFFormula_forces_decodedBit hVerifierα j
    _ = β (some j) :=
      (v13RealLinearGaugeCNFFormula_forces_decodedBit hVerifierβ j).symm

/-- Clause-level `singleMessage` for the concrete no-target-rows Appendix-I
CNF: all satisfying assignments for one public instance project to the same
fixed target bit. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSatAssignments_same_readout
    {m : Nat} {i₀ : Fin m}
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    {α β : ConcreteCNF.Assignment (V13RealLinearGaugeCNFVar m)}
    (hα :
      ConcreteCNF.IsSatFormula
        ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          |>.formula Y) α)
    (hβ :
      ConcreteCNF.IsSatFormula
        ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          |>.formula Y) β) :
    ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        |>.projection Y α) =
      ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        |>.projection Y β) := by
  calc
    ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        |>.projection Y α) =
        v13RealLinearNoTargetRowsTargetBit Y :=
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData_projection_eq_targetBit
        i₀ trivial hα
    _ =
      ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        |>.projection Y β) :=
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData_projection_eq_targetBit
        i₀ trivial hβ).symm

/-- The concrete no-target-rows Appendix-I CNF data satisfies the manuscript
arbitrary-output SAT-search readout contract: every satisfying assignment
returned by SAT search projects to the same fixed target bit. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData_supportedArbitraryOutputSATSearchCorrect
    {m : Nat} (i₀ : Fin m) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
      |>.toManuscriptCNFReadoutData
      |>.SupportedArbitraryOutputSATSearchCorrect := by
  intro Y hY
  refine ⟨v13RealLinearNoTargetRowsTargetBit Y, ?_⟩
  intro out
  simpa [AppendixICNFReadoutData.toManuscriptCNFReadoutData] using
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData_projection_eq_targetBit
      (Y := Y) (α := out.witness) i₀ hY out.isSat

/-- Concrete `singleMessage` transfer for the no-target-rows Appendix-I CNF:
complete identity extraction and arbitrary-output SAT-search readout
correctness force the semantic single-message promise for the real CNF
readout data. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData_singleMessagePromise_fromSATSearchContracts
    {m : Nat} (i₀ : Fin m) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
      |>.toManuscriptCNFReadoutData
      |>.SingleMessagePromise := by
  exact
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
      |>.toManuscriptCNFReadoutData
      |>.singleMessagePromise_of_cnfExtractionComplete_of_supportedArbitraryOutputSATSearchCorrect
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData_cnfExtractionComplete
          i₀)
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData_supportedArbitraryOutputSATSearchCorrect
          i₀)

/-- Witness-level `singleMessage` transfer for the no-target-rows
Appendix-I CNF spine: any two verifier-valid CNF witnesses over the same
public instance have the same fixed readout. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_singleMessageReadout_eq_of_validWitnesses
    {m : Nat} (i₀ : Fin m)
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    {W W' :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)}
    (hW :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W)
    (hW' :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W') :
    realM4CNFWitnessReadout (fun bit => bit) W =
      realM4CNFWitnessReadout (fun bit => bit) W' := by
  calc
    realM4CNFWitnessReadout (fun bit => bit) W =
        v13RealLinearNoTargetRowsTargetBit Y :=
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessReadout_eq_targetBit
        i₀ hW
    _ = realM4CNFWitnessReadout (fun bit => bit) W' :=
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessReadout_eq_targetBit
        i₀ hW').symm

/-- Appendix-I CNF witness returned by the explicit P=NP-side bit-fixing
self-reduction for the no-target-rows gauge-CNF formula. -/
def v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    RealM4CNFWitness
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) where
  publicInstance := Y
  assignment :=
    v13RealLinearGaugeCNFSelfReductionAssignment D
      (v13RealLinearNoTargetRowsPublicInput Y)

/-- The explicit P=NP-side bit-fixing witness satisfies the Appendix-I CNF
verifier for the same no-target-rows public instance. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness_verifier
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    realM4CNFVerifier
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
      Y
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness
        D Y) := by
  constructor
  · trivial
  · refine ⟨rfl, ?_⟩
    simpa
      [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness,
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData,
        v13RealLinearGaugeCNFVerifier]
      using
        v13RealLinearGaugeCNFSelfReductionAssignment_satisfies D
          (v13RealLinearNoTargetRowsPublicInput Y)

/-- The Appendix-I CNF witness recovered by explicit P=NP-side bit-fixing reads
the fixed base target bit. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReduction_readout_eq_targetBit
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    realM4CNFWitnessReadout (fun bit => bit)
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness
          D Y) =
      v13RealLinearNoTargetRowsTargetBit Y :=
  v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessReadout_eq_targetBit
    i₀
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness_verifier
      D Y)

/-- Witness-level self-reduction form of `singleMessage`: the explicit
P=NP-side bit-fixing witness has the same readout as any verifier-valid
Appendix-I CNF witness over the same public instance. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReduction_readout_eq_validWitness_readout
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    {W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)}
    (hW :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W) :
    realM4CNFWitnessReadout (fun bit => bit)
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness
          D Y) =
      realM4CNFWitnessReadout (fun bit => bit) W :=
  v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_singleMessageReadout_eq_of_validWitnesses
    i₀
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness_verifier
      D Y)
    hW

/-- The Appendix-I CNF self-reduction witness exposes the same canonical
hidden-gauge representative as the raw gauge-CNF decoder: the free `none`
coordinate is `false`. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness_hiddenGauge_false
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    v13RealLinearGaugeCNFHiddenGauge
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness
          D Y).assignment =
      false := by
  simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness]
    using
      v13RealLinearGaugeCNFSelfReductionAssignment_hiddenGauge_false
        D (v13RealLinearNoTargetRowsPublicInput Y)

/-- Witness-level hidden-gauge action for the no-target-rows Appendix-I CNF
spine: keep the public instance fixed and flip only the free `none`
coordinate of the CNF assignment. -/
def v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    RealM4CNFWitness
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) where
  publicInstance := W.publicInstance
  assignment := v13RealLinearGaugeCNFGaugeAction gamma W.assignment

/-- Hidden-gauge coordinate of an Appendix-I CNF witness assignment. -/
def v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
    {m : Nat} {i₀ : Fin m}
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    Bool :=
  v13RealLinearGaugeCNFHiddenGauge W.assignment

@[simp] theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_publicInstance
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
        gamma W).publicInstance =
      W.publicInstance :=
  rfl

/-- The witness-level hidden-gauge action preserves Appendix-I CNF verifier
validity. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_preserves_verifier
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    {W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)}
    (hW :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W) :
    realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
          gamma W) := by
  rcases hW with ⟨hSupport, hSat⟩
  rcases hSat with ⟨hPublic, hFormula⟩
  refine ⟨hSupport, ⟨hPublic, ?_⟩⟩
  have hVerifier :
      v13RealLinearGaugeCNFVerifier
        (v13RealLinearNoTargetRowsPublicInput W.publicInstance)
        W.assignment := by
    simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData,
      v13RealLinearGaugeCNFVerifier] using hFormula
  have hAction :
      v13RealLinearGaugeCNFVerifier
        (v13RealLinearNoTargetRowsPublicInput W.publicInstance)
        (v13RealLinearGaugeCNFGaugeAction gamma W.assignment) :=
    v13RealLinearGaugeCNFGaugeAction_preserves_verifier gamma hVerifier
  simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction,
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData,
    v13RealLinearGaugeCNFVerifier] using hAction

/-- The witness-level hidden-gauge action preserves the fixed Appendix-I CNF
witness readout. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_preserves_readout
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    realM4CNFWitnessReadout (fun bit => bit)
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
          gamma W) =
      realM4CNFWitnessReadout (fun bit => bit) W := by
  simpa [realM4CNFWitnessReadout,
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction,
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData]
    using v13RealLinearGaugeCNFGaugeAction_preserves_readout
      gamma i₀ W.assignment

/-- The witness-level hidden-gauge action changes the free coordinate by xor
with the Boolean gauge element. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_hiddenGauge
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
          gamma W) =
      (gamma ^^
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
          W) := by
  simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge,
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction,
    v13RealLinearGaugeCNFGaugeAction_hiddenGauge]

@[simp] theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_false
    {m : Nat} {i₀ : Fin m}
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
        false W =
      W := by
  cases W with
  | mk publicInstance assignment =>
      simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction]

@[simp] theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_xor
    {m : Nat} {i₀ : Fin m} (gamma delta : Bool)
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction gamma
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
          delta W) =
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
        (gamma ^^ delta) W := by
  cases W with
  | mk publicInstance assignment =>
      simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction]

/-- The nontrivial witness-level gauge element changes every Appendix-I CNF
witness by flipping its free hidden-gauge coordinate. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_true_ne
    {m : Nat} {i₀ : Fin m}
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction true W ≠
      W := by
  intro hfixed
  have hhidden :=
    congrArg
      (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
        m i₀) hfixed
  simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_hiddenGauge]
    at hhidden

/-- The witness-level Appendix-I CNF hidden-gauge action is free: the only
Boolean gauge element fixing a concrete hidden witness is `false`. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_eq_self_iff
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
        gamma W =
      W ↔ gamma = false := by
  cases gamma
  · simp
  · constructor
    · intro hfixed
      exact False.elim
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_true_ne
          W hfixed)
    · intro hfalse
      cases hfalse

/-- Exact orbit characterization for verifier-valid Appendix-I CNF witnesses
over a fixed public instance: acting by `gamma` reaches `W'` exactly when
the hidden-gauge coordinate is xor-shifted by `gamma`. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_eq_iff_of_valid
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    {W W' :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)}
    (hW :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W)
    (hW' :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W') :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
        gamma W = W' ↔
      (gamma ^^
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
            W) =
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
          W' := by
  constructor
  · intro hAction
    have hHidden :=
      congrArg
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
          m i₀) hAction
    simpa
      [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_hiddenGauge]
      using hHidden
  · intro hGauge
    rcases W with ⟨YW, α⟩
    rcases W' with ⟨YW', β⟩
    change True ∧
      ∃ hPublic : YW = Y,
        ConcreteCNF.IsSatFormula
          ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
            i₀).formula YW) α at hW
    change True ∧
      ∃ hPublic : YW' = Y,
        ConcreteCNF.IsSatFormula
          ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
            i₀).formula YW') β at hW'
    rcases hW with ⟨_hSupport, ⟨hPublic, hα⟩⟩
    rcases hW' with ⟨_hSupport', ⟨hPublic', hβ⟩⟩
    subst YW
    subst YW'
    have hαVerifier :
        v13RealLinearGaugeCNFVerifier
          (v13RealLinearNoTargetRowsPublicInput Y) α := by
      simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData,
        v13RealLinearGaugeCNFVerifier] using hα
    have hActionSat :
        ConcreteCNF.IsSatFormula
          ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
            i₀).formula Y)
          (v13RealLinearGaugeCNFGaugeAction gamma α) := by
      simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData,
        v13RealLinearGaugeCNFVerifier] using
        v13RealLinearGaugeCNFGaugeAction_preserves_verifier
          gamma hαVerifier
    have hHidden :
        v13RealLinearGaugeCNFHiddenGauge
            (v13RealLinearGaugeCNFGaugeAction gamma α) =
          v13RealLinearGaugeCNFHiddenGauge β := by
      simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge,
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction]
        using hGauge
    have hAssignment :
        v13RealLinearGaugeCNFGaugeAction gamma α = β :=
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSatAssignment_eq_iff_hiddenGauge_eq
        hActionSat hβ).mpr hHidden
    simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction,
      hAssignment]

/-- Over a fixed public instance, verifier-valid Appendix-I CNF witnesses are
transitive under the witness-level hidden-gauge action. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_transitive_of_valid
    {m : Nat} {i₀ : Fin m}
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    (W W' :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
    (hW :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W)
    (hW' :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W') :
    ∃ gamma : Bool,
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
          gamma W =
        W' := by
  let gamma :=
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge W ^^
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge W'
  refine ⟨gamma, ?_⟩
  rw [
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_eq_iff_of_valid
      gamma hW hW']
  dsimp [gamma]
  cases h₀ :
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
        W <;>
    cases h₁ :
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
        W' <;>
    simp

/-- A verifier-valid Appendix-I CNF witness has a nontrivial hidden-gauge
fiber over the same public instance: flipping the free coordinate preserves
validity and readout while changing the witness. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitness_nontrivialHiddenGaugeFiber
    {m : Nat} {i₀ : Fin m}
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
    (hW :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W) :
    ∃ W' :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀),
      realM4CNFVerifier
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          Y W' ∧
        W'.publicInstance = W.publicInstance ∧
        realM4CNFWitnessReadout (fun bit => bit) W' =
          realM4CNFWitnessReadout (fun bit => bit) W ∧
        W' ≠ W := by
  refine
    ⟨v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
        true W,
      ?_, ?_, ?_, ?_⟩
  · exact
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_preserves_verifier
        true hW
  · rfl
  · exact
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_preserves_readout
        true W
  · exact
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_true_ne
        W

/-- For a fixed no-target-rows public instance, verifier-valid Appendix-I CNF
witnesses are exactly the two choices of the free hidden-gauge bit. -/
noncomputable def
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiberEquivBool
    {m : Nat} {i₀ : Fin m}
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    {W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) //
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W} ≃ Bool where
  toFun := fun W =>
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
      W.val
  invFun := fun gamma =>
    ⟨{ publicInstance := Y
       assignment :=
        v13RealLinearGaugeCNFAssignment
          (v13RealLinearNoTargetRowsPublicInput Y) gamma },
      by
        refine ⟨trivial, ⟨rfl, ?_⟩⟩
        simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData,
          v13RealLinearGaugeCNFVerifier] using
          v13RealLinearGaugeCNFFormula_satisfied_assignment
            (v13RealLinearNoTargetRowsPublicInput Y) gamma⟩
  left_inv := by
    intro W
    rcases W with ⟨⟨YW, α⟩, hW⟩
    apply Subtype.ext
    change
      ({ publicInstance := Y
         assignment :=
          v13RealLinearGaugeCNFAssignment
            (v13RealLinearNoTargetRowsPublicInput Y)
            (v13RealLinearGaugeCNFHiddenGauge α) } :
        RealM4CNFWitness
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) =
        { publicInstance := YW
          assignment := α }
    change True ∧
      ∃ hPublic : YW = Y,
        ConcreteCNF.IsSatFormula
          ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
            i₀).formula YW) α at hW
    rcases hW with ⟨_hSupport, ⟨hPublic, hα⟩⟩
    subst YW
    let gauge : Bool := v13RealLinearGaugeCNFHiddenGauge α
    change
      ({ publicInstance := Y
         assignment :=
          v13RealLinearGaugeCNFAssignment
            (v13RealLinearNoTargetRowsPublicInput Y) gauge } :
        RealM4CNFWitness
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) =
        { publicInstance := Y
          assignment := α }
    have hCanonical :
        α =
          v13RealLinearGaugeCNFAssignment
            (v13RealLinearNoTargetRowsPublicInput Y)
            gauge := by
      dsimp [gauge]
      exact
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSatAssignment_eq_canonical
          hα
    rw [RealM4CNFWitness.mk.injEq]
    exact ⟨rfl, heq_of_eq hCanonical.symm⟩
  right_inv := by
    intro gamma
    simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge,
      v13RealLinearGaugeCNFHiddenGauge, v13RealLinearGaugeCNFAssignment]

/-- Finite witness-fiber instance induced by the hidden-gauge coordinate. -/
noncomputable instance
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiberFintype
    {m : Nat} {i₀ : Fin m}
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    Fintype
      {W :
        RealM4CNFWitness
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) //
        realM4CNFVerifier
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          Y W} :=
  Fintype.ofEquiv Bool
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiberEquivBool
      Y).symm

/-- The verifier-valid Appendix-I CNF witness fiber over a fixed public
instance has cardinality exactly two. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiber_card_eq_two
    {m : Nat} {i₀ : Fin m}
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    Fintype.card
      {W :
        RealM4CNFWitness
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) //
        realM4CNFVerifier
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          Y W} = 2 := by
  have hCard :=
    Fintype.card_congr
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiberEquivBool
        Y)
  simpa using hCard

/-- Both hidden-gauge values occur among verifier-valid Appendix-I CNF
witnesses over any fixed public instance. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiber_exists_hiddenGauge
    {m : Nat} {i₀ : Fin m}
    (Y : V13RealLinearNoTargetRowsWorld m i₀)
    (gamma : Bool) :
    ∃ W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀),
      realM4CNFVerifier
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          Y W ∧
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge W =
          gamma := by
  let W :=
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiberEquivBool
      Y).symm gamma
  have hHidden :
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
          W.val =
        gamma :=
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiberEquivBool
      Y).right_inv gamma
  exact ⟨W.val, W.property, hHidden⟩

/-- Under the exact valid-witness fiber equivalence, the concrete witness
hidden-gauge action is the Boolean xor action. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiberEquivBool_action
    {m : Nat} {i₀ : Fin m}
    (Y : V13RealLinearNoTargetRowsWorld m i₀)
    (gamma : Bool)
    (W :
      {W :
        RealM4CNFWitness
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) //
        realM4CNFVerifier
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
          Y W}) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiberEquivBool
        Y
        ⟨v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
            gamma W.val,
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_preserves_verifier
            gamma W.property⟩ =
      (gamma ^^
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiberEquivBool
            Y W) := by
  change
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
          gamma W.val) =
      (gamma ^^
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
            W.val)
  exact
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_hiddenGauge
      gamma W.val

/-- The witness-level hidden-gauge action is simply transitive on the
verifier-valid Appendix-I CNF witness fiber over a fixed public instance:
there is a unique Boolean gauge element sending one valid witness to another. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_unique_of_valid
    {m : Nat} {i₀ : Fin m}
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    (W W' :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
    (hW :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W)
    (hW' :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W') :
    ∃! gamma : Bool,
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
          gamma W =
        W' := by
  let gamma :=
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge W ^^
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge W'
  refine ⟨gamma, ?_, ?_⟩
  · change
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
          gamma W =
        W'
    rw [
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_eq_iff_of_valid
        gamma hW hW']
    dsimp [gamma]
    cases h₀ :
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
          W <;>
      cases h₁ :
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
          W' <;>
      simp
  · intro delta hdelta
    have hHidden :
        (delta ^^
            v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
              W) =
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
            W' :=
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_eq_iff_of_valid
        delta hW hW').mp hdelta
    dsimp [gamma]
    cases h₀ :
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
          W <;>
      cases h₁ :
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
          W' <;>
      cases delta <;>
      simp [h₀, h₁] at hHidden ⊢

/-- Uniform bit-fixing data for the no-target-rows Appendix-I CNF spine.  The
variable order is the concrete formula-syntax cover, and the explicit SAT
decider is the P=NP-side hypothesis object. -/
def v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
    {m : Nat} (i₀ : Fin m)
    (D : V13RealLinearGaugeCNFPNPSATDecider m) :
    RealM4CNFUniformBitFixingData
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) where
  varDecidable := fun _Y => inferInstance
  varOrder := fun Y =>
    v13RealLinearGaugeCNFBitFixVarOrder
      (v13RealLinearNoTargetRowsPublicInput Y)
  varOrder_nodup := by
    intro Y
    exact
      v13RealLinearGaugeCNFBitFixVarOrder_nodup
        (v13RealLinearNoTargetRowsPublicInput Y)
  formulaUsesOnly := by
    intro Y _hY clause hclause lit hlit
    exact
      v13RealLinearGaugeCNFFormula_usesOnly_bitFixVarOrder
        (v13RealLinearNoTargetRowsPublicInput Y)
        (by
          simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData]
            using hclause)
        hlit
  satDecider := fun _Y => D
  programLengthBound := D.programLength
  satDecider_programLength_le := by
    intro _Y
    rfl

/-- The uniform Appendix-I bit-fixing package computes the same assignment as
the concrete self-reduction witness construction. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingAssignment_eq_selfReduction
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
      i₀ D).bitFixingAssignment Y =
      v13RealLinearGaugeCNFSelfReductionAssignment D
        (v13RealLinearNoTargetRowsPublicInput Y) := by
  rfl

/-- The uniform P=NP-side bit-fixing assignment satisfies the actual concrete
Appendix-I CNF formula for the same no-target-rows public instance. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingAssignment_satisfies
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    ConcreteCNF.IsSatFormula
      ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
        i₀).formula Y)
      ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
        i₀ D).bitFixingAssignment Y) :=
  realM4_uniformBitFixingAssignment_satisfies
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
      i₀ D)
    trivial

/-- Concrete Appendix-I CNF world produced by uniform P=NP-side bit-fixing:
the public instance is unchanged, and the carried assignment is the satisfying
assignment returned by the uniform self-reduction decoder. -/
noncomputable def
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfUniformBitFixing
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    RealM4CNFWorld
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) where
  publicInstance := Y
  support := trivial
  assignment :=
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
      i₀ D).bitFixingAssignment Y
  sat :=
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingAssignment_satisfies
      D Y

/-- Uniform bit-fixing also selects the canonical `false` representative of
the free hidden-gauge fiber. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixing_hiddenGauge_false
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    v13RealLinearGaugeCNFHiddenGauge
        ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
          i₀ D).bitFixingAssignment Y) =
      false := by
  rw [
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingAssignment_eq_selfReduction]
  exact
    v13RealLinearGaugeCNFSelfReductionAssignment_hiddenGauge_false
      D (v13RealLinearNoTargetRowsPublicInput Y)

/-- Uniform P=NP-side bit-fixing for the Appendix-I CNF spine reads the fixed
base target bit. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixing_readout_eq_targetBit
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀).projection
        Y
        ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
          i₀ D).bitFixingAssignment Y) =
      v13RealLinearNoTargetRowsTargetBit Y :=
  realM4_uniformBitFixingReadout_eq_publicMessage_of_publicMessageInvariant
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
      i₀ D)
    (v13RealLinearNoTargetRowsGaugeCNFAppendixD_publicMessageInvariant
      i₀)
    trivial

/-- The uniform Appendix-I self-reduction decoder has constant `kpolyAt` cost
in the target-block count. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformConstantDecoderKpolyAt_const
    {m : Nat} (i₀ : Fin m)
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (targetBlocks targetBlocks' : Nat) :
    realM4UniformConstantDecoderKpolyAt
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
          i₀ D) targetBlocks =
      realM4UniformConstantDecoderKpolyAt
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
          i₀ D) targetBlocks' :=
  realM4UniformConstantDecoderKpolyAt_const
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
      i₀ D) targetBlocks targetBlocks'

/-- Conditional upper-bound discharge for the no-target-rows Appendix-I CNF
spine: given the explicit P=NP-side SAT decider and a real lower-framework
regime identifying `kpolyAt` with the fixed uniform self-reduction decoder, the
self-reduction upper inequality follows. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_selfReductionUpperHypothesis_givenPNP
    {m : Nat} (i₀ : Fin m) {F : CompressionLowerFramework}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (R : RealM4UniformConstantDecoderRegime F
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
        i₀ D)) :
    SelfReductionUpperHypothesis F :=
  realM4_uniformSelfReductionUpperHypothesis_givenPNP
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
      i₀ D) R

/-- Structural `singleMessage` transferred to the concrete no-target-rows
Appendix-I CNF SAT spine. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSingleMessageSATSpine_singleMessage
    {m : Nat} (i₀ : Fin m) :
    ∀ omega₀ omega₁ :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀),
      omega₀.publicInstance = omega₁.publicInstance →
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
            omega₀ =
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
            omega₁ :=
  (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSingleMessageSATSpine
    i₀).singleMessage

/-- Structural `singleMessage` transferred directly to the concrete
no-target-rows Appendix-I CNF world carrier: the target bit is fixed by the
public instance, independent of which satisfying assignment is carried. -/
theorem v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_singleMessage
    {m : Nat} (i₀ : Fin m) :
    ∀ omega₀ omega₁ :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀),
      omega₀.publicInstance = omega₁.publicInstance →
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
            omega₀ =
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
            omega₁ := by
  intro omega₀ omega₁ hPublic
  simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget,
    realM4CNFMessageOfPublic, hPublic]

/-- Structural `singleMessage` at the concrete Appendix-I CNF readout
boundary: for two satisfying CNF worlds over the same public instance, the
actual fixed projection of the carried CNF assignment is identical. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_projection_singleMessage
    {m : Nat} (i₀ : Fin m) :
    ∀ omega₀ omega₁ :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀),
      omega₀.publicInstance = omega₁.publicInstance →
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀).projection
            omega₀.publicInstance omega₀.assignment =
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
              i₀).projection omega₁.publicInstance omega₁.assignment := by
  intro omega₀ omega₁ hPublic
  calc
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀).projection
        omega₀.publicInstance omega₀.assignment =
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget omega₀ :=
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorld_projection_eq_target
        omega₀
    _ =
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget omega₁ :=
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_singleMessage
        i₀ omega₀ omega₁ hPublic
    _ =
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀).projection
          omega₁.publicInstance omega₁.assignment :=
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorld_projection_eq_target
        omega₁).symm

/-- Neutral skeleton for no-target-rows Appendix-I CNF worlds: keep the base
no-target-rows map skeleton and ignore the satisfying assignment. -/
noncomputable def
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFNeutralSkeleton
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    V13RealLinearNoTargetRowsMap m i₀ :=
  v13RealLinearNoTargetRowsNeutralSkeleton omega.publicInstance

/-- Opposite support for no-target-rows Appendix-I CNF worlds is inherited
from the base no-target-rows public surface. -/
def v13RealLinearNoTargetRowsGaugeCNFAppendixICNFOppositeSupport
    {m : Nat} {i₀ : Fin m}
    (omega₀ omega₁ :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    Prop :=
  v13RealLinearNoTargetRowsOppositeSupport omega₀.publicInstance
    omega₁.publicInstance

/-- Build a no-target-rows Appendix-I CNF world from a base public instance
and the free hidden gauge bit. -/
noncomputable def v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfBase
    {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsWorld m i₀) (gauge : Bool) :
    RealM4CNFWorld
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) where
  publicInstance := omega
  support := trivial
  assignment :=
    v13RealLinearGaugeCNFAssignment
      (v13RealLinearNoTargetRowsPublicInput omega) gauge
  sat :=
    v13RealLinearGaugeCNFFormula_satisfied_assignment
      (v13RealLinearNoTargetRowsPublicInput omega) gauge

/-- The target of the canonical Appendix-I CNF world is the base
no-target-rows target bit. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfBase_target
    {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsWorld m i₀) (gauge : Bool) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfBase
          omega gauge) =
      v13RealLinearNoTargetRowsTargetBit omega := by
  rfl

/-- The Appendix-I CNF self-reduction witness uses exactly the canonical
`false` hidden-gauge assignment over the same no-target-rows public instance.
-/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness_assignment_eq_base_false
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness
        D Y).assignment =
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfBase
        Y false).assignment := by
  simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness,
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfBase] using
    v13RealLinearGaugeCNFSelfReductionAssignment_eq_canonical_false
      D (v13RealLinearNoTargetRowsPublicInput Y)

/-- Uniform bit-fixing returns the same assignment as the canonical
Appendix-I CNF world with hidden gauge `false`. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixing_assignment_eq_base_false
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingData
        i₀ D).bitFixingAssignment Y =
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfBase
        Y false).assignment := by
  rw [
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFUniformBitFixingAssignment_eq_selfReduction]
  simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfBase] using
    v13RealLinearGaugeCNFSelfReductionAssignment_eq_canonical_false
      D (v13RealLinearNoTargetRowsPublicInput Y)

/-- Pair-neutrality transfers to the no-target-rows Appendix-I CNF world. -/
theorem v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_pairNeutral
    {m : Nat} {i₀ : Fin m} :
    PairNeutral
      (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFOppositeSupport
        m i₀)
      (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFNeutralSkeleton
        m i₀) := by
  intro omega₀ omega₁ hSupport
  exact
    v13RealLinearNoTargetRows_pairNeutral omega₀.publicInstance
      omega₁.publicInstance hSupport

/-- Opposite-message pairs transfer to the no-target-rows Appendix-I CNF
world by using canonical satisfying assignments with a fixed hidden gauge
bit. -/
theorem v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_hasMessageOppositePair
    {m : Nat} (i₀ : Fin m) (hm : 1 < m) :
    HasMessageOppositePair
      (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFOppositeSupport
        m i₀)
      (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
        m i₀) := by
  rcases v13RealLinearNoTargetRows_hasMessageOppositePair i₀ hm with
    ⟨omega₀, omega₁, hSupport, h0, h1⟩
  refine
    ⟨v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfBase
        omega₀ false,
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfBase
        omega₁ false,
      hSupport, ?_, ?_⟩
  · rw [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfBase_target]
    exact h0
  · rw [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfBase_target]
    exact h1

/-- Structural `noPublicTargetTags` transferred to the no-target-rows
Appendix-I CNF world.  The neutral skeleton is the manuscript-shaped
no-target-rows public map skeleton; the CNF assignment and hidden gauge bit do
not become public target tags. -/
theorem v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_noPublicTargetTags
    {m : Nat} (i₀ : Fin m) (hm : 1 < m) :
    PairNeutral
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFOppositeSupport
          m i₀)
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFNeutralSkeleton
          m i₀) ∧
      HasMessageOppositePair
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFOppositeSupport
          m i₀)
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
          m i₀) ∧
        ¬ ∃ f : V13RealLinearNoTargetRowsMap m i₀ -> Bool,
          ∀ omega :
            RealM4CNFWorld
              (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
                i₀),
            v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
                omega =
              f
                (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFNeutralSkeleton
                  omega) := by
  have hPair :
      PairNeutral
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFOppositeSupport
          m i₀)
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFNeutralSkeleton
          m i₀) :=
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_pairNeutral
  have hOpp :
      HasMessageOppositePair
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFOppositeSupport
          m i₀)
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
          m i₀) :=
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_hasMessageOppositePair
      i₀ hm
  exact
    ⟨hPair, hOpp,
      neutralSkeleton_not_sufficient
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFOppositeSupport
          m i₀)
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFNeutralSkeleton
          m i₀)
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
          m i₀)
        hPair hOpp⟩

/-- Readout-level `noPublicTargetTags` transfer for the concrete
no-target-rows Appendix-I CNF spine: no function of the neutral public
skeleton can predict the fixed readout for every verifier-valid CNF witness. -/
theorem v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_noPublicReadoutTags
    {m : Nat} (i₀ : Fin m) (hm : 1 < m) :
    ¬ ∃ f : V13RealLinearNoTargetRowsMap m i₀ -> Bool,
      ∀ {Y : V13RealLinearNoTargetRowsWorld m i₀}
        {W :
          RealM4CNFWitness
            (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
              i₀)},
          realM4CNFVerifier
              (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
                i₀)
              Y W →
            realM4CNFWitnessReadout (fun bit => bit) W =
              f (v13RealLinearNoTargetRowsNeutralSkeleton Y) := by
  intro htag
  rcases htag with ⟨f, hf⟩
  have hNoTarget :
      ¬ ∃ f : V13RealLinearNoTargetRowsMap m i₀ -> Bool,
        ∀ omega :
          RealM4CNFWorld
            (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
              i₀),
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
              omega =
            f
              (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFNeutralSkeleton
                omega) :=
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_noPublicTargetTags
      i₀ hm).2.2
  exact hNoTarget
    ⟨f, by
      intro omega
      let W :
          RealM4CNFWitness
            (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
              i₀) :=
        omega.toWitness
      have hValid :
          realM4CNFVerifier
              (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
                i₀)
              omega.publicInstance W := by
        exact ⟨omega.support, ⟨rfl, omega.sat⟩⟩
      have hReadout := hf (Y := omega.publicInstance) (W := W) hValid
      have hReadoutTarget :=
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessReadout_eq_targetBit
          i₀ hValid
      calc
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
            omega =
          v13RealLinearNoTargetRowsTargetBit omega.publicInstance := rfl
        _ = realM4CNFWitnessReadout (fun bit => bit) W :=
          hReadoutTarget.symm
        _ =
            f
              (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFNeutralSkeleton
                omega) := by
          simpa [W,
            v13RealLinearNoTargetRowsGaugeCNFAppendixICNFNeutralSkeleton]
            using hReadout⟩

/-- Formula-syntax no-public-target-tags shape for the no-target-rows
Appendix-I CNF data.  This is deliberately stronger than the transferred
neutral-skeleton field: it asks whether the full concrete CNF formula syntax
alone hides the target bit. -/
def V13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormulaNoPublicTargetTags
    {m : Nat} (i₀ : Fin m) : Prop :=
  ¬ ∃ f : ConcreteCNF.Formula (V13RealLinearGaugeCNFVar m) -> Bool,
      ∀ Y : V13RealLinearNoTargetRowsWorld m i₀,
        v13RealLinearNoTargetRowsTargetBit Y =
          f ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
            i₀).formula Y)

/-- The full Appendix-I concrete CNF formula syntax still determines the
target bit: the gauge-buffered formula contains the selected target-coordinate
unit tag once the no-target-row public instance has been expanded to its full
CNF input. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormula_publicSyntaxDeterminesTarget
    {m : Nat} (i₀ : Fin m) :
    ∃ f : ConcreteCNF.Formula (V13RealLinearGaugeCNFVar m) -> Bool,
      ∀ Y : V13RealLinearNoTargetRowsWorld m i₀,
        v13RealLinearNoTargetRowsTargetBit Y =
          f ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
            i₀).formula Y) := by
  refine ⟨v13RealLinearGaugeCNFFormulaPositiveTargetTag i₀, ?_⟩
  intro Y
  calc
    v13RealLinearNoTargetRowsTargetBit Y =
        v13RealLinearMessageOfPublic i₀
          (v13RealLinearNoTargetRowsPublicInput Y) :=
      v13RealLinearNoTargetRowsTargetBit_eq_publicMessage i₀ Y
    _ =
        v13RealLinearGaugeCNFFormulaPositiveTargetTag i₀
          ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
            i₀).formula Y) := by
      simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData]
        using
          (v13RealLinearGaugeCNFFormulaPositiveTargetTag_eq_publicMessage
            i₀ (v13RealLinearNoTargetRowsPublicInput Y)).symm

/-- **Failure theorem.** If the full concrete Appendix-I CNF formula syntax is
public, the no-public-target-tag discipline fails on this regression carrier.
The formula exposes the target through its selected unit clause.  Passing a
property of the deliberately smaller neutral skeleton does not repair this
full-public-syntax obstruction. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormula_noPublicTargetTags_obstruction
    {m : Nat} (i₀ : Fin m) :
    ¬ V13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormulaNoPublicTargetTags
      i₀ := by
  intro hNoTags
  exact hNoTags
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormula_publicSyntaxDeterminesTarget
      i₀)

/-- The full-formula failure above is the named obstruction to the faithful
full-public-syntax target-hiding target.  It cannot be repaired by selecting a
smaller neutral skeleton. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormula_obstructs_fullPublicSyntaxTargetHiding
    {m : Nat} (i₀ : Fin m) :
    ¬ V13FullPublicSyntaxTargetHiding
      (@v13RealLinearNoTargetRowsTargetBit m i₀)
      (fun Y =>
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀).formula Y) := by
  simpa [V13FullPublicSyntaxTargetHiding,
    V13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormulaNoPublicTargetTags]
    using
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormula_noPublicTargetTags_obstruction
        i₀)

/-- Formula-syntax no-public-readout-tags shape for the no-target-rows
Appendix-I CNF data.  It asks whether the full concrete CNF formula syntax
alone hides the fixed readout of every verifier-valid witness. -/
def V13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormulaNoPublicReadoutTags
    {m : Nat} (i₀ : Fin m) : Prop :=
  ¬ ∃ f : ConcreteCNF.Formula (V13RealLinearGaugeCNFVar m) -> Bool,
      ∀ {Y : V13RealLinearNoTargetRowsWorld m i₀}
        {W :
          RealM4CNFWitness
            (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
              i₀)},
          realM4CNFVerifier
              (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
                i₀)
              Y W →
            realM4CNFWitnessReadout (fun bit => bit) W =
              f ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
                i₀).formula Y)

/-- The full Appendix-I concrete CNF formula syntax determines the readout of
every verifier-valid witness, again via the selected target-coordinate unit
tag in the full locking formula. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormula_publicSyntaxDeterminesReadout
    {m : Nat} (i₀ : Fin m) :
    ∃ f : ConcreteCNF.Formula (V13RealLinearGaugeCNFVar m) -> Bool,
      ∀ {Y : V13RealLinearNoTargetRowsWorld m i₀}
        {W :
          RealM4CNFWitness
            (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
              i₀)},
          realM4CNFVerifier
              (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
                i₀)
              Y W →
            realM4CNFWitnessReadout (fun bit => bit) W =
              f ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
                i₀).formula Y) := by
  refine ⟨v13RealLinearGaugeCNFFormulaPositiveTargetTag i₀, ?_⟩
  intro Y W hW
  calc
    realM4CNFWitnessReadout (fun bit => bit) W =
        v13RealLinearNoTargetRowsTargetBit Y :=
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessReadout_eq_targetBit
        i₀ hW
    _ =
        v13RealLinearMessageOfPublic i₀
          (v13RealLinearNoTargetRowsPublicInput Y) :=
      v13RealLinearNoTargetRowsTargetBit_eq_publicMessage i₀ Y
    _ =
        v13RealLinearGaugeCNFFormulaPositiveTargetTag i₀
          ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
            i₀).formula Y) := by
      simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData]
        using
          (v13RealLinearGaugeCNFFormulaPositiveTargetTag_eq_publicMessage
            i₀ (v13RealLinearNoTargetRowsPublicInput Y)).symm

/-- **Failure theorem.** With the full concrete Appendix-I CNF formula syntax
public, the no-public-readout-tag discipline fails on this regression carrier.
The same target-unit clause that exposes the target also exposes the readout
of every verifier-valid witness. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormula_noPublicReadoutTags_obstruction
    {m : Nat} (i₀ : Fin m) :
    ¬ V13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormulaNoPublicReadoutTags
      i₀ := by
  intro hNoTags
  exact hNoTags
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormula_publicSyntaxDeterminesReadout
      i₀)

/-- The full-formula readout failure is the named obstruction to faithful
full-public-syntax readout hiding on this carrier. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormula_obstructs_fullPublicSyntaxReadoutHiding
    {m : Nat} (i₀ : Fin m) :
    ¬ V13FullPublicSyntaxReadoutHiding
      (realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
      (realM4CNFWitnessReadout (fun bit => bit))
      (fun Y =>
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀).formula Y) := by
  simpa [V13FullPublicSyntaxReadoutHiding,
    V13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormulaNoPublicReadoutTags]
    using
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFormula_noPublicReadoutTags_obstruction
        i₀)

/-- Pair-neutrality transfers to the gauge-buffered CNF world when the public
neutral skeleton is the base no-target-rows map skeleton. -/
theorem v13RealLinearNoTargetRowsGaugeCNF_pairNeutral
    {m : Nat} {i₀ : Fin m} :
    PairNeutral
      (@v13RealLinearNoTargetRowsGaugeCNFOppositeSupport m i₀)
      (@v13RealLinearNoTargetRowsGaugeCNFNeutralSkeleton m i₀) := by
  intro omega₀ omega₁ hSupport
  exact
    v13RealLinearNoTargetRows_pairNeutral omega₀.base omega₁.base
      hSupport

/-- Opposite-message pairs transfer to the gauge-buffered CNF world by using
canonical satisfying assignments with a fixed hidden gauge bit. -/
theorem v13RealLinearNoTargetRowsGaugeCNF_hasMessageOppositePair
    {m : Nat} (i₀ : Fin m) (hm : 1 < m) :
    HasMessageOppositePair
      (@v13RealLinearNoTargetRowsGaugeCNFOppositeSupport m i₀)
      (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) := by
  rcases v13RealLinearNoTargetRows_hasMessageOppositePair i₀ hm with
    ⟨omega₀, omega₁, hSupport, h0, h1⟩
  refine
    ⟨v13RealLinearNoTargetRowsGaugeCNFWorldOfBase omega₀ false,
      v13RealLinearNoTargetRowsGaugeCNFWorldOfBase omega₁ false,
      hSupport, ?_, ?_⟩
  · rw [v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit]
    exact h0
  · rw [v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit]
    exact h1

/-- Structural `noPublicTargetTags` transfer for the no-target-rows
gauge-buffered CNF world.  The transferred public skeleton is the
manuscript-shaped no-target-rows map skeleton; the hidden gauge coordinate is
not public data and the full locking formula-syntax leak remains recorded by
the separate obstruction theorem above. -/
theorem v13RealLinearNoTargetRowsGaugeCNF_noPublicTargetTags
    {m : Nat} (i₀ : Fin m) (hm : 1 < m) :
    PairNeutral
        (@v13RealLinearNoTargetRowsGaugeCNFOppositeSupport m i₀)
        (@v13RealLinearNoTargetRowsGaugeCNFNeutralSkeleton m i₀) ∧
      HasMessageOppositePair
        (@v13RealLinearNoTargetRowsGaugeCNFOppositeSupport m i₀)
        (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) ∧
        ¬ ∃ f : V13RealLinearNoTargetRowsMap m i₀ -> Bool,
          ∀ omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀,
            v13RealLinearNoTargetRowsGaugeCNFTarget omega =
              f (v13RealLinearNoTargetRowsGaugeCNFNeutralSkeleton
                omega) := by
  have hPair :
      PairNeutral
        (@v13RealLinearNoTargetRowsGaugeCNFOppositeSupport m i₀)
        (@v13RealLinearNoTargetRowsGaugeCNFNeutralSkeleton m i₀) :=
    v13RealLinearNoTargetRowsGaugeCNF_pairNeutral
  have hOpp :
      HasMessageOppositePair
        (@v13RealLinearNoTargetRowsGaugeCNFOppositeSupport m i₀)
        (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) :=
    v13RealLinearNoTargetRowsGaugeCNF_hasMessageOppositePair i₀ hm
  exact
    ⟨hPair, hOpp,
      neutralSkeleton_not_sufficient
        (@v13RealLinearNoTargetRowsGaugeCNFOppositeSupport m i₀)
        (@v13RealLinearNoTargetRowsGaugeCNFNeutralSkeleton m i₀)
        (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀)
        hPair hOpp⟩

/-- Readout-level `noPublicReadoutTags` transfer for the no-target-rows
gauge-buffered CNF world: no function of the neutral no-target-row skeleton
can predict the selected-coordinate readout for every verifier-valid
gauge-CNF witness. -/
theorem v13RealLinearNoTargetRowsGaugeCNF_noPublicReadoutTags
    {m : Nat} (i₀ : Fin m) (hm : 1 < m) :
    ¬ ∃ f : V13RealLinearNoTargetRowsMap m i₀ -> Bool,
      ∀ {Y : V13RealLinearNoTargetRowsWorld m i₀}
        {W : V13RealLinearGaugeCNFWitness m},
        v13RealLinearGaugeCNFVerifier
            (v13RealLinearNoTargetRowsPublicInput Y) W →
          v13RealLinearGaugeCNFReadout i₀ W =
            f (v13RealLinearNoTargetRowsNeutralSkeleton Y) := by
  intro htag
  rcases htag with ⟨f, hf⟩
  have hNoTarget :
      ¬ ∃ f : V13RealLinearNoTargetRowsMap m i₀ -> Bool,
        ∀ omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀,
          v13RealLinearNoTargetRowsGaugeCNFTarget omega =
            f (v13RealLinearNoTargetRowsGaugeCNFNeutralSkeleton
              omega) :=
    (v13RealLinearNoTargetRowsGaugeCNF_noPublicTargetTags i₀ hm).2.2
  exact hNoTarget
    ⟨f, by
      intro omega
      have hReadout :=
        hf (Y := omega.base) (W := omega.assignment) omega.sat
      simpa [v13RealLinearNoTargetRowsGaugeCNFTarget,
        v13RealLinearNoTargetRowsGaugeCNFNeutralSkeleton] using
          hReadout⟩

/-- A gauge-buffered no-target-rows CNF world is exactly a base no-target-rows
world together with the free hidden gauge bit. -/
noncomputable def v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv
    {m : Nat} {i₀ : Fin m} :
    V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ ≃
      V13RealLinearNoTargetRowsWorld m i₀ × Bool where
  toFun := fun omega =>
    (omega.base, v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega)
  invFun := fun data =>
    v13RealLinearNoTargetRowsGaugeCNFWorldOfBase data.1 data.2
  left_inv := by
    intro omega
    cases omega with
    | mk base assignment sat =>
        let publicInput := v13RealLinearNoTargetRowsPublicInput base
        let gauge := v13RealLinearGaugeCNFHiddenGauge assignment
        let canonical := v13RealLinearGaugeCNFAssignment publicInput gauge
        have hassign :
            assignment = canonical := by
          funext v
          cases v with
          | some j =>
              exact v13RealLinearGaugeCNFFormula_forces_decodedBit sat j
          | none => rfl
        change
          v13RealLinearNoTargetRowsGaugeCNFWorldOfBase base gauge =
            { base := base, assignment := assignment, sat := sat }
        exact
          Eq.ndrec
            (motive := fun assignment' =>
              ∀ sat' : v13RealLinearGaugeCNFVerifier publicInput
                  assignment',
                v13RealLinearNoTargetRowsGaugeCNFWorldOfBase base gauge =
                  { base := base, assignment := assignment', sat := sat' })
            (by
              intro sat'
              have hs :
                  v13RealLinearGaugeCNFFormula_satisfied_assignment
                      publicInput gauge =
                    sat' := Subsingleton.elim _ _
              cases hs
              rfl)
            hassign.symm sat
  right_inv := by
    intro data
    cases data with
    | mk base gauge => rfl

/-- The base/gauge equivalence projects a no-target-rows gauge-CNF world to
its base world and free hidden gauge bit. -/
theorem v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv_apply
    {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv omega =
      (omega.base, v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega) :=
  rfl

/-- The inverse base/gauge equivalence is the canonical world with that base
and hidden gauge bit. -/
theorem v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv_symm_apply
    {m : Nat} {i₀ : Fin m}
    (base : V13RealLinearNoTargetRowsWorld m i₀) (gauge : Bool) :
    (v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv).symm
        (base, gauge) =
      v13RealLinearNoTargetRowsGaugeCNFWorldOfBase base gauge :=
  rfl

noncomputable instance v13RealLinearNoTargetRowsGaugeCNFWorldFintype
    {m : Nat} {i₀ : Fin m} :
    Fintype (V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :=
  Fintype.ofEquiv (V13RealLinearNoTargetRowsWorld m i₀ × Bool)
    v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv.symm

/-- Public-coordinate history field lifted to the gauge-buffered CNF world. -/
noncomputable def v13RealLinearNoTargetRowsGaugeCNFPublicCoordinateField
    {m : Nat} {i₀ : Fin m}
    (coordinate : V13RealLinearPublicCoordinate m) :
    FiniteSigmaField (V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) where
  Atom := ZMod 2
  atomDecidable := inferInstance
  atom := fun omega =>
    v13RealLinearCoordinateValue coordinate
      (v13RealLinearNoTargetRowsPublicInput omega.base)

/-- Target-true worlds in the gauge-buffered CNF world are target-true base
worlds with an arbitrary hidden gauge bit. -/
noncomputable def v13RealLinearNoTargetRowsGaugeCNFTargetTrueEquivBaseProd
    {m : Nat} {i₀ : Fin m} :
    {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
      v13RealLinearNoTargetRowsGaugeCNFTarget omega = true} ≃
      {omega : V13RealLinearNoTargetRowsWorld m i₀ //
        v13RealLinearNoTargetRowsTargetBit omega = true} × Bool where
  toFun := fun omega =>
    (⟨omega.val.base, by
      have htarget :=
        v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit omega.val
      exact htarget ▸ omega.property⟩,
      v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega.val)
  invFun := fun data =>
    ⟨v13RealLinearNoTargetRowsGaugeCNFWorldOfBase data.1.val data.2, by
      rw [v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit]
      exact data.1.property⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    exact v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv.left_inv
      omega.val
  right_inv := by
    intro data
    cases data with
    | mk omega gauge =>
        apply Prod.ext
        · apply Subtype.ext
          rfl
        · rfl

/-- Target-false worlds in the gauge-buffered CNF world are target-false base
worlds with an arbitrary hidden gauge bit. -/
noncomputable def v13RealLinearNoTargetRowsGaugeCNFTargetFalseEquivBaseProd
    {m : Nat} {i₀ : Fin m} :
    {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
      v13RealLinearNoTargetRowsGaugeCNFTarget omega = false} ≃
      {omega : V13RealLinearNoTargetRowsWorld m i₀ //
        v13RealLinearNoTargetRowsTargetBit omega = false} × Bool where
  toFun := fun omega =>
    (⟨omega.val.base, by
      have htarget :=
        v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit omega.val
      exact htarget ▸ omega.property⟩,
      v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega.val)
  invFun := fun data =>
    ⟨v13RealLinearNoTargetRowsGaugeCNFWorldOfBase data.1.val data.2, by
      rw [v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit]
      exact data.1.property⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    exact v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv.left_inv
      omega.val
  right_inv := by
    intro data
    cases data with
    | mk omega gauge =>
        apply Prod.ext
        · apply Subtype.ext
          rfl
        · rfl

theorem v13RealLinearNoTargetRowsGaugeCNFTarget_false_card_eq_true
    {m : Nat} {i₀ : Fin m} :
    Fintype.card
        {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
          v13RealLinearNoTargetRowsGaugeCNFTarget omega = false} =
      Fintype.card
        {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
          v13RealLinearNoTargetRowsGaugeCNFTarget omega = true} := by
  calc
    Fintype.card
        {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
          v13RealLinearNoTargetRowsGaugeCNFTarget omega = false} =
        Fintype.card
          ({omega : V13RealLinearNoTargetRowsWorld m i₀ //
            v13RealLinearNoTargetRowsTargetBit omega = false} × Bool) :=
      Fintype.card_congr
        v13RealLinearNoTargetRowsGaugeCNFTargetFalseEquivBaseProd
    _ =
        Fintype.card
          ({omega : V13RealLinearNoTargetRowsWorld m i₀ //
            v13RealLinearNoTargetRowsTargetBit omega = true} × Bool) := by
      rw [Fintype.card_prod, Fintype.card_prod,
        v13RealLinearNoTargetRowsTarget_false_card_eq_true]
    _ =
        Fintype.card
          {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
            v13RealLinearNoTargetRowsGaugeCNFTarget omega = true} :=
      (Fintype.card_congr
        v13RealLinearNoTargetRowsGaugeCNFTargetTrueEquivBaseProd).symm

theorem
    v13RealLinearNoTargetRowsGaugeCNF_constantTrue_correct_card_eq_true
    {m : Nat} {i₀ : Fin m} :
    Fintype.card
        {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
          (fun _ : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
            true) omega =
            v13RealLinearNoTargetRowsGaugeCNFTarget omega} =
      Fintype.card
        {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
          v13RealLinearNoTargetRowsGaugeCNFTarget omega = true} := by
  let e :
      {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
        (fun _ : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
          true) omega =
          v13RealLinearNoTargetRowsGaugeCNFTarget omega} ≃
        {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
          v13RealLinearNoTargetRowsGaugeCNFTarget omega = true} :=
    { toFun := fun omega => ⟨omega.val, omega.property.symm⟩
      invFun := fun omega => ⟨omega.val, omega.property.symm⟩
      left_inv := by
        intro omega
        cases omega
        rfl
      right_inv := by
        intro omega
        cases omega
        rfl }
  exact Fintype.card_congr e

theorem
    v13RealLinearNoTargetRowsGaugeCNF_world_card_eq_two_mul_target_true
    {m : Nat} (i₀ : Fin m) :
    Fintype.card (V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) =
      2 * Fintype.card
        {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
          v13RealLinearNoTargetRowsGaugeCNFTarget omega = true} := by
  set a : Nat :=
    Fintype.card
      {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
        v13RealLinearNoTargetRowsGaugeCNFTarget omega = true}
  have hcomp :
      Fintype.card
          {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
            v13RealLinearNoTargetRowsGaugeCNFTarget omega = false} =
        Fintype.card (V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) -
          a := by
    simpa [a] using
      (Fintype.card_subtype_compl
        (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
          v13RealLinearNoTargetRowsGaugeCNFTarget omega = true))
  have heq :
      a =
        Fintype.card
          {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
            v13RealLinearNoTargetRowsGaugeCNFTarget omega = false} := by
    simpa [a] using
      (@v13RealLinearNoTargetRowsGaugeCNFTarget_false_card_eq_true
        m i₀).symm
  have hsub :
      Fintype.card (V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) -
          a =
        a := by
    simpa [heq] using hcomp.symm
  have hle :
      a ≤
        Fintype.card (V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) := by
    simpa [a] using
      Fintype.card_subtype_le
        (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
          v13RealLinearNoTargetRowsGaugeCNFTarget omega = true)
  have hsum :
      Fintype.card (V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) =
        a + a :=
    Nat.eq_add_of_sub_eq hle hsub
  simpa [a, two_mul, Nat.add_comm] using hsum

theorem v13RealLinearNoTargetRowsGaugeCNFTarget_true_card_pos
    {m : Nat} (i₀ : Fin m) (hm : 1 < m) :
    0 <
      Fintype.card
        {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
          v13RealLinearNoTargetRowsGaugeCNFTarget omega = true} := by
  rcases Fintype.card_pos_iff.mp
      (v13RealLinearNoTargetRowsTarget_true_card_pos i₀ hm) with
    ⟨omega⟩
  apply Fintype.card_pos_iff.mpr
  exact
    ⟨⟨v13RealLinearNoTargetRowsGaugeCNFWorldOfBase omega.val false, by
      rw [v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit]
      exact omega.property⟩⟩

/-- Global target balance transfers to the gauge-buffered CNF world. -/
theorem v13RealLinearNoTargetRowsGaugeCNF_target_balanced
    {m : Nat} (i₀ : Fin m) (hm : 1 < m) :
    BalancedBit (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) := by
  unfold BalancedBit globalDecoderSuccess
  rw [v13RealLinearNoTargetRowsGaugeCNF_constantTrue_correct_card_eq_true]
  rw [v13RealLinearNoTargetRowsGaugeCNF_world_card_eq_two_mul_target_true
    i₀]
  set a : Nat :=
    Fintype.card
      {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
        v13RealLinearNoTargetRowsGaugeCNFTarget omega = true}
  have hpos : 0 < a := by
    simpa [a] using
      v13RealLinearNoTargetRowsGaugeCNFTarget_true_card_pos i₀ hm
  have hne : (a : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hpos)
  rw [Nat.cast_mul]
  field_simp [hne]
  norm_num

/-- Target-true public-coordinate fibers in the gauge-buffered CNF world are
base target-true fibers times the hidden gauge bit. -/
noncomputable def v13RealLinearNoTargetRowsGaugeCNFFiberTrueEquivBaseProd
    {m : Nat} {i₀ : Fin m}
    (coordinate : V13RealLinearPublicCoordinate m) (value : ZMod 2) :
    FiberTrue
        (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega.base))
        (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) value ≃
      FiberTrue
        (fun omega : V13RealLinearNoTargetRowsWorld m i₀ =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega))
        (@v13RealLinearNoTargetRowsTargetBit m i₀) value × Bool where
  toFun := fun omega =>
    (⟨omega.val.base, by
      exact ⟨omega.property.1, by
        have htarget :=
          v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit
            omega.val
        exact htarget ▸ omega.property.2⟩⟩,
      v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega.val)
  invFun := fun data =>
    ⟨v13RealLinearNoTargetRowsGaugeCNFWorldOfBase data.1.val data.2, by
      constructor
      · exact data.1.property.1
      · rw [v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit]
        exact data.1.property.2⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    exact v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv.left_inv
      omega.val
  right_inv := by
    intro data
    cases data with
    | mk omega gauge =>
        apply Prod.ext
        · apply Subtype.ext
          rfl
        · rfl

/-- Target-false public-coordinate fibers in the gauge-buffered CNF world are
base target-false fibers times the hidden gauge bit. -/
noncomputable def v13RealLinearNoTargetRowsGaugeCNFFiberFalseEquivBaseProd
    {m : Nat} {i₀ : Fin m}
    (coordinate : V13RealLinearPublicCoordinate m) (value : ZMod 2) :
    FiberFalse
        (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega.base))
        (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) value ≃
      FiberFalse
        (fun omega : V13RealLinearNoTargetRowsWorld m i₀ =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega))
        (@v13RealLinearNoTargetRowsTargetBit m i₀) value × Bool where
  toFun := fun omega =>
    (⟨omega.val.base, by
      exact ⟨omega.property.1, by
        have htarget :=
          v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit
            omega.val
        exact htarget ▸ omega.property.2⟩⟩,
      v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega.val)
  invFun := fun data =>
    ⟨v13RealLinearNoTargetRowsGaugeCNFWorldOfBase data.1.val data.2, by
      constructor
      · exact data.1.property.1
      · rw [v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit]
        exact data.1.property.2⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    exact v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv.left_inv
      omega.val
  right_inv := by
    intro data
    cases data with
    | mk omega gauge =>
        apply Prod.ext
        · apply Subtype.ext
          rfl
        · rfl

/-- Public-coordinate conditioning balance transfers to the gauge-buffered
CNF world. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNF_publicCoordinate_balancedConditioning
    {m : Nat} (i₀ : Fin m)
    (coordinate : V13RealLinearPublicCoordinate m) :
    BalancedConditioning
      (v13RealLinearNoTargetRowsGaugeCNFPublicCoordinateField
        (i₀ := i₀) coordinate)
      (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) := by
  classical
  change Neutral
    (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
      v13RealLinearCoordinateValue coordinate
        (v13RealLinearNoTargetRowsPublicInput omega.base))
    (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀)
  intro value
  calc
    Fintype.card
        (FiberTrue
          (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
            v13RealLinearCoordinateValue coordinate
              (v13RealLinearNoTargetRowsPublicInput omega.base))
          (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) value) =
        Fintype.card
          (FiberTrue
            (fun omega : V13RealLinearNoTargetRowsWorld m i₀ =>
              v13RealLinearCoordinateValue coordinate
                (v13RealLinearNoTargetRowsPublicInput omega))
            (@v13RealLinearNoTargetRowsTargetBit m i₀) value × Bool) :=
      Fintype.card_congr
        (v13RealLinearNoTargetRowsGaugeCNFFiberTrueEquivBaseProd
          coordinate value)
    _ =
        Fintype.card
          (FiberFalse
            (fun omega : V13RealLinearNoTargetRowsWorld m i₀ =>
              v13RealLinearCoordinateValue coordinate
                (v13RealLinearNoTargetRowsPublicInput omega))
            (@v13RealLinearNoTargetRowsTargetBit m i₀) value × Bool) := by
      have h :=
        v13RealLinearNoTargetRows_publicCoordinate_balancedConditioning
          i₀ coordinate
      change Neutral
        (fun omega : V13RealLinearNoTargetRowsWorld m i₀ =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega))
        (@v13RealLinearNoTargetRowsTargetBit m i₀) at h
      rw [Fintype.card_prod, Fintype.card_prod, h value]
    _ =
        Fintype.card
          (FiberFalse
            (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
              v13RealLinearCoordinateValue coordinate
                (v13RealLinearNoTargetRowsPublicInput omega.base))
            (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) value) :=
      (Fintype.card_congr
        (v13RealLinearNoTargetRowsGaugeCNFFiberFalseEquivBaseProd
          coordinate value)).symm

/-- Structural `admissibleHistories` transfer for the gauge-buffered
no-target-rows CNF world using a public-coordinate history field. -/
theorem v13RealLinearNoTargetRowsGaugeCNF_admissibleHistories
    {m : Nat} (i₀ : Fin m)
    (coordinate : V13RealLinearPublicCoordinate m) (hm : 1 < m) :
    BalancedBit (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) ∧
      BalancedConditioning
        (v13RealLinearNoTargetRowsGaugeCNFPublicCoordinateField
          (i₀ := i₀) coordinate)
        (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) :=
  ⟨v13RealLinearNoTargetRowsGaugeCNF_target_balanced i₀ hm,
    v13RealLinearNoTargetRowsGaugeCNF_publicCoordinate_balancedConditioning
      i₀ coordinate⟩

/-- Forget the Appendix-I packaging and view a no-target-rows Appendix-I CNF
world as the underlying no-target-rows gauge-CNF world. -/
noncomputable def
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ where
  base := omega.publicInstance
  assignment := omega.assignment
  sat := omega.sat

/-- Add the Appendix-I packaging to an underlying no-target-rows
gauge-CNF world. -/
noncomputable def
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfGaugeCNFWorld
    {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    RealM4CNFWorld
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) where
  publicInstance := omega.base
  support := trivial
  assignment := omega.assignment
  sat := omega.sat

/-- The no-target-rows Appendix-I CNF world carrier is the same concrete
carrier as the no-target-rows gauge-CNF SAT world. -/
noncomputable def
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldGaugeCNFEquiv
    {m : Nat} {i₀ : Fin m} :
    RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) ≃
      V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ where
  toFun :=
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld
  invFun :=
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfGaugeCNFWorld
  left_inv := by
    intro omega
    cases omega with
    | mk publicInstance support assignment sat =>
        simp
          [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld,
            v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfGaugeCNFWorld]
  right_inv := by
    intro omega
    cases omega with
    | mk base assignment sat =>
        simp
          [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld,
            v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfGaugeCNFWorld]

noncomputable instance
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldFintype
    {m : Nat} {i₀ : Fin m} :
    Fintype
      (RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :=
  Fintype.ofEquiv (V13RealLinearNoTargetRowsGaugeCNFWorld m i₀)
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldGaugeCNFEquiv.symm

/-- Public-coordinate history field lifted to the no-target-rows Appendix-I
CNF world. -/
noncomputable def
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFPublicCoordinateField
    {m : Nat} {i₀ : Fin m}
    (coordinate : V13RealLinearPublicCoordinate m) :
    FiniteSigmaField
      (RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) where
  Atom := ZMod 2
  atomDecidable := inferInstance
  atom := fun omega =>
    v13RealLinearCoordinateValue coordinate
      (v13RealLinearNoTargetRowsPublicInput omega.publicInstance)

/-- The Appendix-I CNF world target agrees with the target of the underlying
no-target-rows gauge-CNF world. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget_eq_gaugeCNFTarget
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget omega =
      v13RealLinearNoTargetRowsGaugeCNFTarget
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld
          omega) := by
  calc
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget omega =
        v13RealLinearNoTargetRowsTargetBit omega.publicInstance := by
      rfl
    _ =
        v13RealLinearNoTargetRowsGaugeCNFTarget
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld
            omega) :=
      (v13RealLinearNoTargetRowsGaugeCNFReadout_eq_targetBit
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld
          omega)).symm

/-- Constant-true correct fibers transfer from the Appendix-I CNF world to the
underlying no-target-rows gauge-CNF world. -/
noncomputable def
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFCorrectTrueEquivGaugeCNF
    {m : Nat} {i₀ : Fin m} :
    {omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) //
      (fun _ :
        RealM4CNFWorld
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) =>
        true) omega =
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget omega} ≃
      {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
        (fun _ : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ => true)
          omega =
          v13RealLinearNoTargetRowsGaugeCNFTarget omega} where
  toFun := fun omega =>
    ⟨v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld
        omega.val, by
      calc
        true =
            v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
              omega.val :=
          omega.property
        _ =
            v13RealLinearNoTargetRowsGaugeCNFTarget
              (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld
                omega.val) :=
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget_eq_gaugeCNFTarget
            omega.val⟩
  invFun := fun omega =>
    ⟨v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfGaugeCNFWorld
        omega.val, by
      calc
        true =
            v13RealLinearNoTargetRowsGaugeCNFTarget omega.val :=
          omega.property
        _ =
            v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
              (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfGaugeCNFWorld
                omega.val) := by
          rw [
            v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget_eq_gaugeCNFTarget]
          simp
            [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld,
              v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfGaugeCNFWorld]⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    exact
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldGaugeCNFEquiv.left_inv
        omega.val
  right_inv := by
    intro omega
    apply Subtype.ext
    exact
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldGaugeCNFEquiv.right_inv
        omega.val

/-- Global target balance transfers to the no-target-rows Appendix-I CNF
world. -/
theorem v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_target_balanced
    {m : Nat} (i₀ : Fin m) (hm : 1 < m) :
    BalancedBit
      (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
        m i₀) := by
  unfold BalancedBit globalDecoderSuccess
  have hcorrect :
      Fintype.card
          {omega :
            RealM4CNFWorld
              (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
                i₀) //
            (fun _ :
              RealM4CNFWorld
                (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
                  i₀) => true) omega =
              v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
                omega} =
        Fintype.card
          {omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ //
            (fun _ : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
              true) omega =
              v13RealLinearNoTargetRowsGaugeCNFTarget omega} :=
    Fintype.card_congr
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFCorrectTrueEquivGaugeCNF
  have hall :
      Fintype.card
          (RealM4CNFWorld
            (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
              i₀)) =
        Fintype.card (V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :=
    Fintype.card_congr
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldGaugeCNFEquiv
  rw [hcorrect, hall]
  have hbalanced :=
    v13RealLinearNoTargetRowsGaugeCNF_target_balanced i₀ hm
  unfold BalancedBit globalDecoderSuccess at hbalanced
  exact hbalanced

/-- Target-true public-coordinate fibers transfer from the Appendix-I CNF
world to the underlying no-target-rows gauge-CNF world. -/
noncomputable def
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFiberTrueEquivGaugeCNF
    {m : Nat} {i₀ : Fin m}
    (coordinate : V13RealLinearPublicCoordinate m) (value : ZMod 2) :
    FiberTrue
        (fun omega :
          RealM4CNFWorld
            (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega.publicInstance))
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget m i₀)
        value ≃
      FiberTrue
        (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega.base))
        (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) value where
  toFun := fun omega =>
    ⟨v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld
        omega.val, by
      rcases omega.property with ⟨hatom, htarget⟩
      exact
        ⟨hatom, by
          rw [
            (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget_eq_gaugeCNFTarget
              omega.val).symm]
          exact htarget⟩⟩
  invFun := fun omega =>
    ⟨v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfGaugeCNFWorld
        omega.val, by
      rcases omega.property with ⟨hatom, htarget⟩
      constructor
      · exact hatom
      · rw [
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget_eq_gaugeCNFTarget]
        simp
          [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld,
            v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfGaugeCNFWorld]
        exact htarget⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    exact
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldGaugeCNFEquiv.left_inv
        omega.val
  right_inv := by
    intro omega
    apply Subtype.ext
    exact
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldGaugeCNFEquiv.right_inv
        omega.val

/-- Target-false public-coordinate fibers transfer from the Appendix-I CNF
world to the underlying no-target-rows gauge-CNF world. -/
noncomputable def
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFiberFalseEquivGaugeCNF
    {m : Nat} {i₀ : Fin m}
    (coordinate : V13RealLinearPublicCoordinate m) (value : ZMod 2) :
    FiberFalse
        (fun omega :
          RealM4CNFWorld
            (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega.publicInstance))
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget m i₀)
        value ≃
      FiberFalse
        (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega.base))
        (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) value where
  toFun := fun omega =>
    ⟨v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld
        omega.val, by
      rcases omega.property with ⟨hatom, htarget⟩
      exact
        ⟨hatom, by
          rw [
            (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget_eq_gaugeCNFTarget
              omega.val).symm]
          exact htarget⟩⟩
  invFun := fun omega =>
    ⟨v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfGaugeCNFWorld
        omega.val, by
      rcases omega.property with ⟨hatom, htarget⟩
      constructor
      · exact hatom
      · rw [
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget_eq_gaugeCNFTarget]
        simp
          [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld,
            v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfGaugeCNFWorld]
        exact htarget⟩
  left_inv := by
    intro omega
    apply Subtype.ext
    exact
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldGaugeCNFEquiv.left_inv
        omega.val
  right_inv := by
    intro omega
    apply Subtype.ext
    exact
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldGaugeCNFEquiv.right_inv
        omega.val

/-- Public-coordinate conditioning balance transfers to the no-target-rows
Appendix-I CNF world. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_publicCoordinate_balancedConditioning
    {m : Nat} (i₀ : Fin m)
    (coordinate : V13RealLinearPublicCoordinate m) :
    BalancedConditioning
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFPublicCoordinateField
        (i₀ := i₀) coordinate)
      (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
        m i₀) := by
  classical
  change Neutral
    (fun omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) =>
      v13RealLinearCoordinateValue coordinate
        (v13RealLinearNoTargetRowsPublicInput omega.publicInstance))
    (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget m i₀)
  intro value
  calc
    Fintype.card
        (FiberTrue
          (fun omega :
            RealM4CNFWorld
              (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
                i₀) =>
            v13RealLinearCoordinateValue coordinate
              (v13RealLinearNoTargetRowsPublicInput
                omega.publicInstance))
          (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
            m i₀) value) =
        Fintype.card
          (FiberTrue
            (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
              v13RealLinearCoordinateValue coordinate
                (v13RealLinearNoTargetRowsPublicInput omega.base))
            (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) value) :=
      Fintype.card_congr
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFiberTrueEquivGaugeCNF
          coordinate value)
    _ =
        Fintype.card
          (FiberFalse
            (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
              v13RealLinearCoordinateValue coordinate
                (v13RealLinearNoTargetRowsPublicInput omega.base))
            (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) value) := by
      have h :=
        v13RealLinearNoTargetRowsGaugeCNF_publicCoordinate_balancedConditioning
          i₀ coordinate
      change Neutral
        (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
          v13RealLinearCoordinateValue coordinate
            (v13RealLinearNoTargetRowsPublicInput omega.base))
        (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀) at h
      exact h value
    _ =
        Fintype.card
          (FiberFalse
            (fun omega :
              RealM4CNFWorld
                (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
                  i₀) =>
              v13RealLinearCoordinateValue coordinate
                (v13RealLinearNoTargetRowsPublicInput
                  omega.publicInstance))
            (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
              m i₀) value) :=
      (Fintype.card_congr
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFFiberFalseEquivGaugeCNF
          coordinate value)).symm

/-- Structural `admissibleHistories` transferred to the no-target-rows
Appendix-I CNF world using a public-coordinate history field. -/
theorem v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_admissibleHistories
    {m : Nat} (i₀ : Fin m)
    (coordinate : V13RealLinearPublicCoordinate m) (hm : 1 < m) :
    BalancedBit
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
          m i₀) ∧
      BalancedConditioning
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFPublicCoordinateField
          (i₀ := i₀) coordinate)
        (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
          m i₀) :=
  ⟨v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_target_balanced
      i₀ hm,
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_publicCoordinate_balancedConditioning
      i₀ coordinate⟩

/-- Flip the hidden gauge coordinate of a no-target-rows gauge-buffered CNF
world, preserving the base public instance and verifier validity. -/
def v13RealLinearNoTargetRowsGaugeCNFGaugeAction {m : Nat}
    {i₀ : Fin m} (gamma : Bool)
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ where
  base := omega.base
  assignment := v13RealLinearGaugeCNFGaugeAction gamma omega.assignment
  sat :=
    v13RealLinearGaugeCNFGaugeAction_preserves_verifier gamma omega.sat

@[simp] theorem v13RealLinearNoTargetRowsGaugeCNFGaugeAction_public
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    (v13RealLinearNoTargetRowsGaugeCNFGaugeAction gamma omega).base =
      omega.base :=
  rfl

/-- The no-target-rows gauge action preserves the target readout. -/
theorem v13RealLinearNoTargetRowsGaugeCNFGaugeAction_preserves_target
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFTarget
        (v13RealLinearNoTargetRowsGaugeCNFGaugeAction gamma omega) =
      v13RealLinearNoTargetRowsGaugeCNFTarget omega :=
  v13RealLinearGaugeCNFGaugeAction_preserves_readout
    gamma i₀ omega.assignment

/-- The no-target-rows gauge action flips the hidden gauge coordinate when
`gamma = true`. -/
theorem v13RealLinearNoTargetRowsGaugeCNFGaugeAction_hidden_true
    {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFHiddenGauge
        (v13RealLinearNoTargetRowsGaugeCNFGaugeAction true omega) =
      !v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega :=
  rfl

/-- The false gauge element acts as the identity on no-target-rows
gauge-buffered CNF worlds. -/
@[simp] theorem v13RealLinearNoTargetRowsGaugeCNFGaugeAction_false
    {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFGaugeAction false omega = omega := by
  cases omega with
  | mk base assignment sat =>
      simp [v13RealLinearNoTargetRowsGaugeCNFGaugeAction]

/-- The concrete no-target-rows hidden-gauge action composes by xor. -/
@[simp] theorem v13RealLinearNoTargetRowsGaugeCNFGaugeAction_xor
    {m : Nat} {i₀ : Fin m} (gamma delta : Bool)
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFGaugeAction gamma
        (v13RealLinearNoTargetRowsGaugeCNFGaugeAction delta omega) =
      v13RealLinearNoTargetRowsGaugeCNFGaugeAction
        (gamma ^^ delta) omega := by
  cases omega with
  | mk base assignment sat =>
      simp [v13RealLinearNoTargetRowsGaugeCNFGaugeAction]

/-- Under the base/gauge equivalence, the concrete hidden-gauge action is
identity on the base world and xor on the free hidden-gauge bit. -/
theorem v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv_action
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv
        (v13RealLinearNoTargetRowsGaugeCNFGaugeAction gamma omega) =
      (omega.base,
        gamma ^^ v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega) := by
  rw [v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv_apply]
  apply Prod.ext
  · rfl
  · simp [v13RealLinearNoTargetRowsGaugeCNFGaugeAction,
      v13RealLinearNoTargetRowsGaugeCNFHiddenGauge,
      v13RealLinearGaugeCNFGaugeAction_hiddenGauge]

/-- Over a fixed base world, the no-target-rows gauge-CNF hidden-gauge
action is transitive: any two satisfying worlds over that base differ by one
Boolean gauge element. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFGaugeAction_transitive_of_base_eq
    {m : Nat} {i₀ : Fin m}
    (omega₀ omega₁ : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀)
    (hBase : omega₀.base = omega₁.base) :
    ∃ gamma : Bool,
      v13RealLinearNoTargetRowsGaugeCNFGaugeAction gamma omega₀ =
        omega₁ := by
  refine
    ⟨v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₀ ^^
      v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₁, ?_⟩
  apply v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv.injective
  rw [v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv_action,
    v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv_apply]
  cases h₀ :
      v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₀ <;>
    cases h₁ :
      v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₁ <;>
    simp [hBase]

/-- Exact fixed-base orbit characterization for the no-target-rows
gauge-CNF hidden-gauge action. -/
theorem v13RealLinearNoTargetRowsGaugeCNFGaugeAction_eq_iff
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega₀ omega₁ : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFGaugeAction gamma omega₀ =
      omega₁ ↔
      omega₀.base = omega₁.base ∧
        (gamma ^^ v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₀) =
            v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₁ := by
  constructor
  · intro hAction
    have hEquiv :=
      congrArg v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv
        hAction
    rw [v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv_action,
      v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv_apply]
      at hEquiv
    exact ⟨congrArg Prod.fst hEquiv, congrArg Prod.snd hEquiv⟩
  · rintro ⟨hBase, hGauge⟩
    apply v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv.injective
    calc
      v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv
          (v13RealLinearNoTargetRowsGaugeCNFGaugeAction gamma omega₀) =
        (omega₀.base,
          gamma ^^
            v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₀) :=
        v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv_action
          gamma omega₀
      _ =
        (omega₁.base,
          v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₁) := by
        rw [hBase, hGauge]
      _ =
        v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv omega₁ :=
        (v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv_apply
          omega₁).symm

/-- Over a fixed base world, the no-target-rows gauge-CNF hidden-gauge
action is simply transitive: there is a unique Boolean gauge element sending
one concrete satisfying world to another. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFGaugeAction_unique_of_base_eq
    {m : Nat} {i₀ : Fin m}
    (omega₀ omega₁ : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀)
    (hBase : omega₀.base = omega₁.base) :
    ∃! gamma : Bool,
      v13RealLinearNoTargetRowsGaugeCNFGaugeAction gamma omega₀ =
        omega₁ := by
  let gamma :=
    v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₀ ^^
      v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₁
  refine ⟨gamma, ?_, ?_⟩
  · change
      v13RealLinearNoTargetRowsGaugeCNFGaugeAction gamma omega₀ =
        omega₁
    rw [v13RealLinearNoTargetRowsGaugeCNFGaugeAction_eq_iff]
    constructor
    · exact hBase
    · dsimp [gamma]
      cases h₀ :
          v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₀ <;>
        cases h₁ :
          v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₁ <;>
        simp
  · intro delta hdelta
    have hHidden :
        (delta ^^ v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₀) =
          v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₁ :=
      (v13RealLinearNoTargetRowsGaugeCNFGaugeAction_eq_iff
        delta omega₀ omega₁).mp hdelta |>.2
    dsimp [gamma]
    cases h₀ :
        v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₀ <;>
      cases h₁ :
        v13RealLinearNoTargetRowsGaugeCNFHiddenGauge omega₁ <;>
      cases delta <;>
      simp [h₀, h₁] at hHidden ⊢

/-- The no-target-rows gauge action is nontrivial over every base world:
choosing hidden gauge `false` and acting by `true` changes the satisfying
assignment while preserving the public instance. -/
theorem v13RealLinearNoTargetRowsGaugeCNFGaugeAction_nontrivial
    {m : Nat} {i₀ : Fin m}
    (base : V13RealLinearNoTargetRowsWorld m i₀) :
    ∃ omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀,
      v13RealLinearNoTargetRowsGaugeCNFGaugeAction true omega ≠ omega := by
  let omega :=
    v13RealLinearNoTargetRowsGaugeCNFWorldOfBase base false
  refine ⟨omega, ?_⟩
  intro hfixed
  have hcoord := congrFun (congrArg
    (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
      omega.assignment) hfixed) none
  simp [omega,
    v13RealLinearNoTargetRowsGaugeCNFWorldOfBase,
    v13RealLinearGaugeCNFAssignment,
    v13RealLinearNoTargetRowsGaugeCNFGaugeAction,
    v13RealLinearGaugeCNFGaugeAction] at hcoord

/-- The nontrivial gauge element changes every no-target-rows gauge-buffered
CNF world by flipping the free hidden-gauge coordinate. -/
theorem v13RealLinearNoTargetRowsGaugeCNFGaugeAction_true_ne
    {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFGaugeAction true omega ≠
      omega := by
  intro hfixed
  have hcoord :=
    congrFun
      (congrArg
        (fun omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀ =>
          omega.assignment) hfixed) none
  simp [v13RealLinearNoTargetRowsGaugeCNFGaugeAction,
    v13RealLinearGaugeCNFGaugeAction] at hcoord

/-- The no-target-rows gauge-CNF hidden-gauge action is free: the only gauge
element fixing a concrete world is `false`. -/
theorem v13RealLinearNoTargetRowsGaugeCNFGaugeAction_eq_self_iff
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFGaugeAction gamma omega =
      omega ↔ gamma = false := by
  cases gamma
  · simp
  · constructor
    · intro hfixed
      exact False.elim
        (v13RealLinearNoTargetRowsGaugeCNFGaugeAction_true_ne
          omega hfixed)
    · intro hfalse
      cases hfalse

/-- The concrete no-target-rows gauge-CNF hidden-gauge fiber over every world
is nontrivial: flipping the free gauge bit preserves the base public instance
and target readout while changing the satisfying witness assignment. -/
theorem v13RealLinearNoTargetRowsGaugeCNF_nontrivialHiddenGaugeFiber
    {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) :
    ∃ omega' : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀,
      omega'.base = omega.base ∧
        v13RealLinearNoTargetRowsPublicInput omega'.base =
          v13RealLinearNoTargetRowsPublicInput omega.base ∧
        v13RealLinearNoTargetRowsGaugeCNFTarget omega' =
          v13RealLinearNoTargetRowsGaugeCNFTarget omega ∧
        omega'.assignment ≠ omega.assignment := by
  refine
    ⟨v13RealLinearNoTargetRowsGaugeCNFGaugeAction true omega,
      rfl, rfl,
      v13RealLinearNoTargetRowsGaugeCNFGaugeAction_preserves_target
        true omega, ?_⟩
  intro hassign
  have hcoord := congrFun hassign none
  simp [v13RealLinearNoTargetRowsGaugeCNFGaugeAction,
    v13RealLinearGaugeCNFGaugeAction] at hcoord

/-- A nontrivial hidden public fiber for the gauge-buffered no-target-rows
CNF surface is a pair of verifier-valid worlds over the same public CNF input
with distinct satisfying assignments. -/
def V13RealLinearNoTargetRowsGaugeCNFNontrivialPublicFiber {m : Nat}
    (i₀ : Fin m) : Prop :=
  ∃ omega₀ omega₁ : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀,
    v13RealLinearNoTargetRowsPublicInput omega₀.base =
      v13RealLinearNoTargetRowsPublicInput omega₁.base ∧
    omega₀.assignment ≠ omega₁.assignment

/-- Positive hidden-fiber construction for the gauge-buffered no-target-rows
CNF surface: once the free gauge coordinate is added, every base world has two
verifier-valid witnesses over the same public CNF input. -/
theorem v13RealLinearNoTargetRowsGaugeCNF_nontrivialPublicFiber
    {m : Nat} {i₀ : Fin m}
    (base : V13RealLinearNoTargetRowsWorld m i₀) :
    V13RealLinearNoTargetRowsGaugeCNFNontrivialPublicFiber i₀ := by
  let omega₀ :=
    v13RealLinearNoTargetRowsGaugeCNFWorldOfBase base false
  let omega₁ :=
    v13RealLinearNoTargetRowsGaugeCNFWorldOfBase base true
  refine ⟨omega₀, omega₁, rfl, ?_⟩
  intro hAssignment
  have hNone := congrFun hAssignment none
  simp [omega₀, omega₁,
    v13RealLinearNoTargetRowsGaugeCNFWorldOfBase,
    v13RealLinearGaugeCNFAssignment] at hNone

/-! ## Gauge-buffered CNF evidence semantics -/

/-- Neutral evidence atoms for the gauge-buffered real linear CNF surface. -/
abbrev V13RealLinearNoTargetRowsGaugeCNFNeutral :=
  Unit

/-- Safe evidence atoms for the gauge-buffered real linear CNF surface. -/
abbrev V13RealLinearNoTargetRowsGaugeCNFSafe :=
  Unit

/-- The concrete gauge family is the Boolean hidden-gauge flip. -/
abbrev V13RealLinearNoTargetRowsGaugeCNFGauge :=
  Bool

/-- Gauge satisfaction says the explicit gauge action preserves the public
instance and the target readout. -/
def v13RealLinearNoTargetRowsGaugeCNFGaugeSat {m : Nat}
    {i₀ : Fin m}
    (gamma : V13RealLinearNoTargetRowsGaugeCNFGauge)
    (omega : V13RealLinearNoTargetRowsGaugeCNFWorld m i₀) : Prop :=
  v13RealLinearNoTargetRowsPublicInput
      (v13RealLinearNoTargetRowsGaugeCNFGaugeAction gamma omega).base =
    v13RealLinearNoTargetRowsPublicInput omega.base ∧
    v13RealLinearNoTargetRowsGaugeCNFTarget
        (v13RealLinearNoTargetRowsGaugeCNFGaugeAction gamma omega) =
      v13RealLinearNoTargetRowsGaugeCNFTarget omega

/-- Evidence semantics for the gauge-buffered CNF surface.  The gauge atom is
interpreted by the concrete hidden-gauge action invariants. -/
def v13RealLinearNoTargetRowsGaugeCNFSemantics {m : Nat}
    (i₀ : Fin m) :
    EvidenceSemantics
      (V13RealLinearNoTargetRowsGaugeCNFWorld m i₀)
      V13RealLinearNoTargetRowsGaugeCNFNeutral
      V13RealLinearNoTargetRowsGaugeCNFSafe
      V13RealLinearNoTargetRowsGaugeCNFGauge where
  neutralSat := fun _ _ => True
  safeSat := fun _ _ => True
  gaugeSat := v13RealLinearNoTargetRowsGaugeCNFGaugeSat

/-- Structural `atomCompleteness` for the gauge-buffered CNF surface: CD-ENF
normalization preserves the concrete evidence semantics. -/
theorem v13RealLinearNoTargetRowsGaugeCNF_atomCompleteness
    {m : Nat} (i₀ : Fin m) :
    ∀ E :
      RawEvidence
        V13RealLinearNoTargetRowsGaugeCNFNeutral
        V13RealLinearNoTargetRowsGaugeCNFSafe
        V13RealLinearNoTargetRowsGaugeCNFGauge,
      (v13RealLinearNoTargetRowsGaugeCNFSemantics i₀).SatNormal
          (CDENF E) =
        (v13RealLinearNoTargetRowsGaugeCNFSemantics i₀).SatRaw E := by
  intro E
  exact CDENF_semantics (v13RealLinearNoTargetRowsGaugeCNFSemantics i₀) E

/-- Structural `gaugeFaithfulness` for the gauge-buffered CNF surface: a raw
gauge atom normalizes to exactly the concrete hidden-gauge predicate. -/
theorem v13RealLinearNoTargetRowsGaugeCNF_gaugeFaithfulness
    {m : Nat} (i₀ : Fin m) :
    ∀ gamma : V13RealLinearNoTargetRowsGaugeCNFGauge,
      (v13RealLinearNoTargetRowsGaugeCNFSemantics i₀).SatNormal
          (CDENF (.gauge gamma)) =
        (v13RealLinearNoTargetRowsGaugeCNFSemantics i₀).gaugeSat gamma := by
  intro gamma
  rfl

/-- The concrete hidden-gauge action satisfies the gauge predicate at every
world.  This is the `gaugePredicateTotal` structural field for the
gauge-buffered no-target-rows CNF surface. -/
theorem v13RealLinearNoTargetRowsGaugeCNF_gaugePredicateTotal
    {m : Nat} (i₀ : Fin m) :
    ∀ gamma omega,
      (v13RealLinearNoTargetRowsGaugeCNFSemantics i₀).gaugeSat
        gamma omega := by
  intro gamma omega
  exact
    ⟨rfl,
      v13RealLinearNoTargetRowsGaugeCNFGaugeAction_preserves_target
        gamma omega⟩

/-- Explicit manuscript-facing gauge-action data for the gauge-buffered CNF
surface. -/
def v13RealLinearNoTargetRowsGaugeCNFGaugeActionData {m : Nat}
    (i₀ : Fin m) :
    RealM4GaugeActionData
      (V13RealLinearNoTargetRowsGaugeCNFWorld m i₀)
      (V13RealLinearPublic m)
      V13RealLinearNoTargetRowsGaugeCNFNeutral
      V13RealLinearNoTargetRowsGaugeCNFSafe
      V13RealLinearNoTargetRowsGaugeCNFGauge
      (@v13RealLinearNoTargetRowsGaugeCNFTarget m i₀)
      (fun omega =>
        v13RealLinearNoTargetRowsPublicInput omega.base)
      (v13RealLinearNoTargetRowsGaugeCNFSemantics i₀) where
  act := v13RealLinearNoTargetRowsGaugeCNFGaugeAction
  publicInvariant := by
    intro gamma omega
    simp [v13RealLinearNoTargetRowsGaugeCNFGaugeAction]
  targetInvariant := by
    intro gamma omega
    exact
      v13RealLinearNoTargetRowsGaugeCNFGaugeAction_preserves_target
        gamma omega
  gaugeSatisfied :=
    v13RealLinearNoTargetRowsGaugeCNF_gaugePredicateTotal i₀

/-- The action-data projection recovers the same concrete
`gaugePredicateTotal` field. -/
theorem v13RealLinearNoTargetRowsGaugeCNF_gaugePredicateTotal_fromActionData
    {m : Nat} (i₀ : Fin m) :
    ∀ gamma omega,
      (v13RealLinearNoTargetRowsGaugeCNFSemantics i₀).gaugeSat
        gamma omega :=
  RealM4GaugeActionData.gaugePredicateTotal
    (v13RealLinearNoTargetRowsGaugeCNFGaugeActionData i₀)

/-! ## Appendix-I CNF gauge action -/

/-- Flip the hidden gauge coordinate of a no-target-rows Appendix-I CNF
world, preserving the supported public instance and CNF satisfiability. -/
def v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    RealM4CNFWorld
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) where
  publicInstance := omega.publicInstance
  support := omega.support
  assignment := v13RealLinearGaugeCNFGaugeAction gamma omega.assignment
  sat := by
    simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData,
      v13RealLinearGaugeCNFVerifier]
      using v13RealLinearGaugeCNFGaugeAction_preserves_verifier
        gamma omega.sat

@[simp] theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_publicInstance
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
        gamma omega).publicInstance =
      omega.publicInstance :=
  rfl

/-- The lifted Appendix-I hidden-gauge action preserves the CNF readout
projection. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_preserves_projection
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀).projection
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
            gamma omega).publicInstance
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
            gamma omega).assignment =
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀).projection
        omega.publicInstance omega.assignment := by
  simpa [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction,
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData]
    using v13RealLinearGaugeCNFGaugeAction_preserves_readout
      gamma i₀ omega.assignment

/-- The lifted Appendix-I hidden-gauge action preserves the world target. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_preserves_target
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
          gamma omega) =
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget omega :=
  rfl

/-- The hidden-gauge coordinate visible in the Appendix-I CNF assignment. -/
def v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    Bool :=
  v13RealLinearGaugeCNFHiddenGauge omega.assignment

/-- The satisfying assignment carried by an Appendix-I CNF world is a valid
hidden witness over that same public instance. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorld_toWitness_verifier
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        omega.publicInstance omega.toWitness := by
  exact ⟨omega.support, ⟨rfl, omega.sat⟩⟩

/-- Reify any verifier-valid Appendix-I CNF hidden witness as a satisfying
Appendix-I CNF world carrying the same public instance and assignment. -/
def v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness
    {m : Nat} {i₀ : Fin m}
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
    (hW :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W) :
    RealM4CNFWorld
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) where
  publicInstance := W.publicInstance
  support := by
    rcases hW with ⟨hSupport, ⟨hPublic, _hSat⟩⟩
    rw [hPublic]
    exact hSupport
  assignment := W.assignment
  sat := by
    rcases hW with ⟨_hSupport, ⟨_hPublic, hSat⟩⟩
    exact hSat

/-- The world reified from a verifier-valid witness lies over the verifier's
public instance. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness_publicInstance_eq
    {m : Nat} {i₀ : Fin m}
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
    (hW :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness
        W hW).publicInstance =
      Y := by
  rcases hW with ⟨_hSupport, ⟨hPublic, _hSat⟩⟩
  exact hPublic

/-- Reifying a verifier-valid witness as a world and projecting back with
`toWitness` recovers exactly the original witness. -/
@[simp] theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness_toWitness
    {m : Nat} {i₀ : Fin m}
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
    (hW :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness
        W hW).toWitness =
      W :=
  rfl

/-- Reifying a verifier-valid witness as a world preserves the free
hidden-gauge coordinate. -/
@[simp] theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness_hiddenGauge
    {m : Nat} {i₀ : Fin m}
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
    (hW :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness
          W hW) =
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge W :=
  rfl

/-- Reifying the `toWitness` projection of a satisfying Appendix-I CNF world
recovers the original world. -/
@[simp] theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness_toWitnessWorld
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness
        omega.toWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorld_toWitness_verifier
          omega) =
      omega := by
  cases omega with
  | mk Y support assignment sat =>
      simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness,
        RealM4CNFWorld.toWitness]

/-- Reifying a witness after the witness-level hidden-gauge action agrees
with acting on the reified Appendix-I CNF world. -/
@[simp] theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness_gaugeAction
    {m : Nat} {i₀ : Fin m}
    {Y : V13RealLinearNoTargetRowsWorld m i₀}
    (gamma : Bool)
    (W :
      RealM4CNFWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
    (hW :
      realM4CNFVerifier
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)
        Y W) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
          gamma W)
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_preserves_verifier
          gamma hW) =
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction gamma
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness
          W hW) := by
  cases W with
  | mk publicInstance assignment =>
      simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness,
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction,
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction]

/-- Reifying the explicit P=NP-side Appendix-I CNF self-reduction witness
produces exactly the canonical world with hidden gauge `false`. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWorld_eq_base_false
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness
          D Y)
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness_verifier
          D Y) =
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfBase
        Y false := by
  rw [RealM4CNFWorld.mk.injEq]
  exact
    ⟨rfl, heq_of_eq
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness_assignment_eq_base_false
        D Y)⟩

/-- The Appendix-I CNF world reified from the explicit P=NP-side
self-reduction witness is the canonical `false` hidden-gauge representative.
-/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWorld_hiddenGauge_false
    {m : Nat} {i₀ : Fin m}
    (D : V13RealLinearGaugeCNFPNPSATDecider m)
    (Y : V13RealLinearNoTargetRowsWorld m i₀) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfValidWitness
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness
            D Y)
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWitness_verifier
            D Y)) =
      false := by
  rw [
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSelfReductionWorld_eq_base_false
      D Y]
  rfl

/-- Projecting the world-level Appendix-I CNF hidden-gauge action to a witness
is exactly the witness-level hidden-gauge action. -/
@[simp] theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_toWitness
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
        gamma omega).toWitness =
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction
        gamma omega.toWitness :=
  rfl

/-- The witness-level and world-level Appendix-I CNF hidden-gauge coordinates
agree under `toWitness`. -/
@[simp] theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge_toWitness
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
        omega.toWitness =
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge omega :=
  rfl

/-- The valid-witness Boolean fiber coordinate of a world witness is exactly
the world's free hidden-gauge coordinate. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorld_toWitnessFiberEquivBool
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiberEquivBool
        omega.publicInstance
        ⟨omega.toWitness,
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorld_toWitness_verifier
            omega⟩ =
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge omega :=
  rfl

/-- The world-level action induces Boolean xor on the valid-witness fiber
coordinate after projecting through `toWitness`. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorld_toWitnessFiberEquivBool_action
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiberEquivBool
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
          gamma omega).publicInstance
        ⟨(v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
            gamma omega).toWitness,
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorld_toWitness_verifier
            (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
              gamma omega)⟩ =
      (gamma ^^
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessFiberEquivBool
          omega.publicInstance
          ⟨omega.toWitness,
            v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorld_toWitness_verifier
              omega⟩) := by
  change
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
          gamma omega).toWitness =
      (gamma ^^
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessHiddenGauge
          omega.toWitness)
  simpa [
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_toWitness]
    using
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWitnessGaugeAction_hiddenGauge
        gamma omega.toWitness

/-- Direct carrier characterization: a no-target-rows Appendix-I CNF world
is exactly a base no-target-rows public instance plus the free hidden gauge
bit. -/
noncomputable def
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv
    {m : Nat} {i₀ : Fin m} :
    RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀) ≃
      V13RealLinearNoTargetRowsWorld m i₀ × Bool :=
  v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldGaugeCNFEquiv.trans
    v13RealLinearNoTargetRowsGaugeCNFWorldBaseGaugeEquiv

/-- The direct carrier equivalence exposes exactly the public instance and
the Appendix-I hidden-gauge coordinate. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv_apply
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv
        omega =
      (omega.publicInstance,
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge omega) :=
  rfl

/-- The inverse direct carrier equivalence rebuilds the canonical
Appendix-I CNF world from a base public instance and hidden-gauge bit. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv_symm_apply
    {m : Nat} {i₀ : Fin m}
    (omega : V13RealLinearNoTargetRowsWorld m i₀) (gauge : Bool) :
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv).symm
        (omega, gauge) =
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldOfBase
        omega gauge :=
  rfl

/-- Under the direct carrier equivalence, the concrete hidden-gauge action is
identity on the base public instance and xor on the free hidden-gauge bit. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv_action
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
          gamma omega) =
      (omega.publicInstance,
        (gamma ^^
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
            omega)) := by
  calc
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
          gamma omega) =
      ((v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
          gamma omega).publicInstance,
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
            gamma omega)) :=
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv_apply
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
          gamma omega)
    _ =
      (omega.publicInstance,
        (gamma ^^
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
            omega)) := by
      cases gamma <;>
        simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction,
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge]

/-- Over a fixed public instance, the Appendix-I CNF hidden-gauge action is
transitive: any two satisfying worlds with the same public instance differ by
one Boolean gauge element. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_transitive_of_publicInstance_eq
    {m : Nat} {i₀ : Fin m}
    (omega₀ omega₁ :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
    (hPublic : omega₀.publicInstance = omega₁.publicInstance) :
    ∃ gamma : Bool,
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
          gamma omega₀ =
        omega₁ := by
  refine
    ⟨v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge omega₀ ^^
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge omega₁,
      ?_⟩
  apply
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv
      |>.injective
  rw [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv_action,
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv_apply]
  cases h₀ :
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
        omega₀ <;>
    cases h₁ :
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
        omega₁ <;>
    simp [hPublic]

/-- Exact orbit characterization for the Appendix-I CNF hidden-gauge action:
acting by `gamma` sends `omega₀` to `omega₁` exactly when the public instance
is unchanged and the hidden-gauge coordinate is xor-shifted by `gamma`. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_eq_iff
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega₀ omega₁ :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
        gamma omega₀ =
      omega₁ ↔
      omega₀.publicInstance = omega₁.publicInstance ∧
        (gamma ^^
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
            omega₀) =
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
            omega₁ := by
  constructor
  · intro hAction
    have hEquiv :=
      congrArg
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv
        hAction
    rw [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv_action,
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv_apply]
      at hEquiv
    exact ⟨congrArg Prod.fst hEquiv, congrArg Prod.snd hEquiv⟩
  · rintro ⟨hPublic, hGauge⟩
    apply
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv
        |>.injective
    calc
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
            gamma omega₀) =
        (omega₀.publicInstance,
          gamma ^^
            v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
              omega₀) :=
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv_action
          gamma omega₀
      _ =
        (omega₁.publicInstance,
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
            omega₁) := by
        rw [hPublic, hGauge]
      _ =
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv
          omega₁ :=
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldBaseGaugeEquiv_apply
          omega₁).symm

/-- Over a fixed Appendix-I CNF public instance, the concrete hidden-gauge
action is simply transitive: there is a unique Boolean gauge element sending
one satisfying Appendix-I CNF world to another. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_unique_of_publicInstance_eq
    {m : Nat} {i₀ : Fin m}
    (omega₀ omega₁ :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
    (hPublic : omega₀.publicInstance = omega₁.publicInstance) :
    ∃! gamma : Bool,
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
          gamma omega₀ =
        omega₁ := by
  let gamma :=
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge omega₀ ^^
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge omega₁
  refine ⟨gamma, ?_, ?_⟩
  · change
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
          gamma omega₀ =
        omega₁
    rw [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_eq_iff]
    constructor
    · exact hPublic
    · dsimp [gamma]
      cases h₀ :
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
            omega₀ <;>
        cases h₁ :
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
            omega₁ <;>
        simp
  · intro delta hdelta
    have hHidden :
        (delta ^^
            v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
              omega₀) =
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
            omega₁ :=
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_eq_iff
        delta omega₀ omega₁).mp hdelta |>.2
    dsimp [gamma]
    cases h₀ :
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
          omega₀ <;>
      cases h₁ :
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
          omega₁ <;>
      cases delta <;>
      simp [h₀, h₁] at hHidden ⊢

/-- Acting by the nontrivial gauge element flips the free hidden-gauge
coordinate in the Appendix-I CNF world. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_hidden_true
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
          true omega) =
      !v13RealLinearNoTargetRowsGaugeCNFAppendixICNFHiddenGauge omega :=
  rfl

/-- The false gauge element acts as the identity on Appendix-I CNF worlds. -/
@[simp] theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_false
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction false omega =
      omega := by
  cases omega with
  | mk publicInstance support assignment sat =>
      simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction]

/-- The lifted Appendix-I CNF hidden-gauge action composes by xor, matching
the concrete Boolean gauge family. -/
@[simp] theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_xor
    {m : Nat} {i₀ : Fin m} (gamma delta : Bool)
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction gamma
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
          delta omega) =
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
        (gamma ^^ delta) omega := by
  cases omega with
  | mk publicInstance support assignment sat =>
      simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction]

/-- The nontrivial gauge element really changes every Appendix-I CNF world by
flipping the free hidden-gauge coordinate. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_true_ne
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction true omega ≠
      omega := by
  intro hfixed
  have hcoord :=
    congrFun
      (congrArg
        (fun omega :
          RealM4CNFWorld
            (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData
              i₀) =>
          omega.assignment) hfixed) none
  simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction,
    v13RealLinearGaugeCNFGaugeAction] at hcoord

/-- The concrete Appendix-I CNF hidden-gauge fiber over every public instance
is nontrivial: flipping the free gauge bit gives another satisfying witness
with the same public instance, same projection readout, and same world target. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_nontrivialHiddenGaugeFiber
    {m : Nat} {i₀ : Fin m}
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    ∃ omega' :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀),
      omega'.publicInstance = omega.publicInstance ∧
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀).projection
            omega'.publicInstance omega'.assignment =
          (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀).projection
            omega.publicInstance omega.assignment ∧
        v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget omega' =
          v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget omega ∧
        omega'.assignment ≠ omega.assignment := by
  refine
    ⟨v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction true omega,
      ?_, ?_, ?_, ?_⟩
  · exact
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_publicInstance
        true omega
  · exact
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_preserves_projection
        true omega
  · exact
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_preserves_target
        true omega
  · intro hassign
    have hcoord := congrFun hassign none
    simp [v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction,
      v13RealLinearGaugeCNFGaugeAction] at hcoord

/-- The Appendix-I CNF hidden-gauge action is free: the only gauge element
fixing a concrete world is `false`. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_eq_self_iff
    {m : Nat} {i₀ : Fin m} (gamma : Bool)
    (omega :
      RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀)) :
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction gamma omega =
      omega ↔ gamma = false := by
  cases gamma
  · simp
  · constructor
    · intro hfixed
      exact False.elim
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_true_ne
          omega hfixed)
    · intro hfalse
      cases hfalse

/-! ## Appendix-I CNF CD-ENF structural fields -/

/-- Evidence semantics transported from the no-target-rows gauge-CNF world to
the concrete Appendix-I CNF world carrier. -/
noncomputable def v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSemantics
    {m : Nat} (i₀ : Fin m) :
    EvidenceSemantics
      (RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
      V13RealLinearNoTargetRowsGaugeCNFNeutral
      V13RealLinearNoTargetRowsGaugeCNFSafe
      V13RealLinearNoTargetRowsGaugeCNFGauge where
  neutralSat := fun n omega =>
    (v13RealLinearNoTargetRowsGaugeCNFSemantics i₀).neutralSat n
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld
        omega)
  safeSat := fun q omega =>
    (v13RealLinearNoTargetRowsGaugeCNFSemantics i₀).safeSat q
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld
        omega)
  gaugeSat := fun gamma omega =>
    (v13RealLinearNoTargetRowsGaugeCNFSemantics i₀).gaugeSat gamma
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld
        omega)

/-- Structural `atomCompleteness` transferred to the no-target-rows Appendix-I
CNF world carrier: CD-ENF normalization preserves the transported evidence
semantics on concrete Appendix-I CNF worlds. -/
theorem v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_atomCompleteness
    {m : Nat} (i₀ : Fin m) :
    ∀ E :
      RawEvidence
        V13RealLinearNoTargetRowsGaugeCNFNeutral
        V13RealLinearNoTargetRowsGaugeCNFSafe
        V13RealLinearNoTargetRowsGaugeCNFGauge,
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSemantics
          i₀).SatNormal (CDENF E) =
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSemantics
          i₀).SatRaw E := by
  intro E
  exact
    CDENF_semantics
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSemantics i₀) E

/-- Structural `gaugeFaithfulness` transferred to the no-target-rows Appendix-I
CNF world carrier: a normalized hidden-gauge leaf denotes the transported
hidden-gauge predicate. -/
theorem v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_gaugeFaithfulness
    {m : Nat} (i₀ : Fin m) :
    ∀ gamma : V13RealLinearNoTargetRowsGaugeCNFGauge,
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSemantics
          i₀).SatNormal (CDENF (.gauge gamma)) =
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSemantics
          i₀).gaugeSat gamma := by
  intro gamma
  rfl

/-- Structural `gaugePredicateTotal` transferred to the no-target-rows
Appendix-I CNF world carrier: every transported hidden-gauge predicate is
satisfied on every concrete Appendix-I CNF world. -/
theorem v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_gaugePredicateTotal
    {m : Nat} (i₀ : Fin m) :
    ∀ gamma omega,
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSemantics
          i₀).gaugeSat gamma omega := by
  intro gamma omega
  exact
    v13RealLinearNoTargetRowsGaugeCNF_gaugePredicateTotal i₀ gamma
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldAsGaugeCNFWorld
        omega)

/-- Explicit gauge-action data on the concrete no-target-rows Appendix-I CNF
world carrier.  The action flips only the free hidden gauge bit, while
preserving the supported public instance and fixed target readout. -/
def v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeActionData
    {m : Nat} (i₀ : Fin m) :
    RealM4GaugeActionData
      (RealM4CNFWorld
        (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFReadoutData i₀))
      (V13RealLinearNoTargetRowsWorld m i₀)
      V13RealLinearNoTargetRowsGaugeCNFNeutral
      V13RealLinearNoTargetRowsGaugeCNFSafe
      V13RealLinearNoTargetRowsGaugeCNFGauge
      (@v13RealLinearNoTargetRowsGaugeCNFAppendixICNFWorldTarget
        m i₀)
      (fun omega => omega.publicInstance)
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSemantics i₀) where
  act := v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction
  publicInvariant := by
    intro gamma omega
    rfl
  targetInvariant := by
    intro gamma omega
    exact
      v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeAction_preserves_target
        gamma omega
  gaugeSatisfied :=
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_gaugePredicateTotal i₀

/-- The explicit Appendix-I CNF action data projects the transported
`gaugePredicateTotal` structural field. -/
theorem
    v13RealLinearNoTargetRowsGaugeCNFAppendixICNF_gaugePredicateTotal_fromActionData
    {m : Nat} (i₀ : Fin m) :
    ∀ gamma omega,
      (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFSemantics
          i₀).gaugeSat gamma omega :=
  RealM4GaugeActionData.gaugePredicateTotal
    (v13RealLinearNoTargetRowsGaugeCNFAppendixICNFGaugeActionData i₀)

end Mettapedia.Computability.PNP

end
