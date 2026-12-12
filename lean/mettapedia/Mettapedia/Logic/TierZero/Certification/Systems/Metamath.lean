module

public import Mettapedia.Logic.TierZero.Certification.Signature
public import Mettapedia.GSLT.LanguageDef.KernelAuthority
public import Metamath.KernelCorrectness
public import Metamath.Spec.FixedFrameCounterexample

/-!
# Metamath judged on its own terms: its proofs are certificates its checker rechecks

Metamath's inference rules (Metamath book, Appendix C.2.5) close a pre-statement, made of
hypotheses, disjoint-variable conditions and a set of typed variables, over a set of axiomatic
statements. The closure contains every hypothesis and the variable-type hypothesis of every typed
variable, and it contains the conclusion of an axiomatic statement under a substitution that
carries the statement's disjoint-variable conditions into the pre-statement's once it contains the
statement's hypotheses and the types of its variables under that substitution. `Step` lists these
inference steps, each with its premises in order; `signature` is the judgment signature they
present.

## Results

* **The signature presents the closure** (`provable_iff`): provability in `signature` is
  `Metamath.Derivable`, by induction in both directions through `Logic.Derives`. Mario Carneiro's
  `Metamath.Provable` is the case where every variable is typed (`provable_iff_provable`).
* **Metamath's checker** (`checker`) takes the claim of a `$p` statement and a certificate, the
  label list of a normal proof, against a database state with the invariants of an error-free
  parse (`ParsedDatabase`; `ParsedDatabase.ofBytes` is the state at the end of a parse). It runs
  one verifier step per label from the empty stack in the active frame, and accepts when the run
  succeeds with exactly one formula on the stack, whose expression is the claim's.
* **The checker is an exact authority for Metamath's own rules in the active frame**
  (`checker_authority`): the hypotheses and disjoint-variable conditions are the active frame's,
  and the typed variables are those with an active floating hypothesis. Acceptance is the
  operational specification (`Metamath.Kernel.verify_impl_sound_declarative`,
  `Metamath.Kernel.verify_impl_complete`), which is derivability in the frame
  (`Metamath.Spec.Equivalence.operational_to_frameDerivable`,
  `Metamath.Spec.Equivalence.frameDerivable_to_proofValid`), which is provability in the signature.

## Frames

Mario Carneiro's semantics types every variable. At one fixed frame the checker is sound for it
(`checker_sound_declarative`) and not complete: in the empty frame of a database with one axiom
`|- c`, whose hypothesis `wff x` needs a variable of typecode `wff`, his rules prove `|- c` and
Metamath's rules do not (`Controls.counterexample_declarative`,
`Controls.counterexample_not_frame`); one optional floating hypothesis restores the proof
(`Controls.counterexample_dummy`). A stored statement is read in its untrimmed context: every
variable is typed, and every variable outside the statement is disjoint from all others. It is
provable exactly when
some extended frame of its frame (Metamath book §4.2.7: added optional floating hypotheses and
disjoint-variable conditions) has a proof of its conclusion
(`statementSignature_provable_iff_exists_extendedFrame`, through
`Metamath.Spec.Completeness.statementProvable_iff_exists_extendedFrame`). An accepted certificate
in an active frame that extends the statement's frame proves the statement (`statement_of_accepts`).
The converse needs a database state whose active frame declares the extra variables; it is not
stated here.

## The Poincaré axis

Metamath has no conversion: the checker compares formulas only by syntactic equality. A
certificate records no substitution; at an assertion step the checker computes it from the stack.
It sends the variable of each floating hypothesis to the stack entry in that hypothesis's
position, and each essential hypothesis under the substitution must be its stack entry exactly
(`Metamath.Kernel.checkHyp_stack_alignment`).
The operational specification records the substitution of every assertion step
(`Metamath.Spec.ProofStep.useAssertion`); the label list of a proof forgets it
(`Metamath.Kernel.proofStepToLabel`), and completeness for label lists
(`Metamath.Kernel.verify_impl_complete`) is the theorem that the checker recomputes it.

## Scope

Acceptance compares the expression of the remaining formula with the claim's
(`Metamath.Kernel.toExpr`), as the operational specification does. The verifier's final check of
a `$p` statement compares formulas literally; the two agree on well-formed formulas whose symbols
respect a common frame (`Metamath.Kernel.toExpr_injective_of_wf_respects_frame`). Compressed
proofs are not covered.

## Controls

On the checker, for every parsed database: the one-label proof citing an active essential
hypothesis is accepted (`Controls.accepts_activeHypothesis`), the empty proof is refused for every
claim (`Controls.refuses_emptyProof`), a certificate citing a label absent from the database is
refused for every claim (`Controls.refuses_unknownLabel`), and in a database state holding the
counterexample's axiom
with an empty active frame no certificate of `|- c` is accepted, although its stored statement is
provable (`Controls.refuses_without_dummy`). On the signature: the counterexample above.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.JudgmentDerivation (Signature)
open Metamath.Spec.Equivalence (FrameDeclared FrameDerivable frameToContext dbToAxioms
  varMapOfFrame exprToFormula WellFormedDatabaseStrong FloatVarNoDup FrameWellFormed DVWellFormed
  operational_to_frameDerivable frameDerivable_to_proofValid)
open Metamath.Spec.StoredStatement (statementOfFrame)
open Metamath.Spec.Completeness (ExtendedFrame statementProvable_of_extendedFrame
  statementProvable_iff_exists_extendedFrame)

namespace Mettapedia.Logic.TierZero.Certification.Systems.Metamath

/-! ## Metamath's rules as a judgment signature -/

/-- **Metamath's inference steps** over the axiomatic statements `axioms`, in the pre-statement
with hypotheses and disjoint-variable conditions `context` and typed variables `typed` (Metamath
book, Appendix C.2.5). A step lists its premises in order, then its conclusion. -/
inductive Step (axioms : Metamath.Statement → Prop) (typed : Metamath.VR → Prop)
    (context : Metamath.Context) : List Metamath.Formula → Metamath.Formula → Prop
  /-- A hypothesis of the context, with no premise. -/
  | hypothesis {formula : Metamath.Formula} :
      formula ∈ context.hyps → Step axioms typed context [] formula
  /-- The variable-type hypothesis of a typed variable, with no premise. -/
  | variableType {v : Metamath.VR} : typed v → Step axioms typed context [] v.vhyp
  /-- An axiomatic statement under a substitution `σ` that carries its disjoint-variable
  conditions into those of the context. Its premises are its hypotheses under `σ`, in order, then
  the types of its variables under `σ`, in order. -/
  | assertion (σ : Metamath.VR → Metamath.Expr) {statement : Metamath.Statement} :
      axioms statement → statement.ctx.dj.subst σ context.dj →
      Step axioms typed context
        (statement.ctx.hyps.map (Metamath.Formula.subst σ) ++
          statement.vars.map (β := Metamath.Formula) fun v => (v.type, σ v))
        (statement.fmla.subst σ)

/-- **Metamath's own rules as a judgment signature**: a rule is a `Step` with its ordered
premises. -/
abbrev signature (axioms : Metamath.Statement → Prop) (typed : Metamath.VR → Prop)
    (context : Metamath.Context) : Signature :=
  (ofRules (Step axioms typed context)).signature

/-- The steps derive exactly Metamath's closure. -/
theorem derives_iff_derivable (axioms : Metamath.Statement → Prop) (typed : Metamath.VR → Prop)
    (context : Metamath.Context) (formula : Metamath.Formula) :
    Mettapedia.Logic.Derives (Step axioms typed context) formula ↔
      Metamath.Derivable axioms typed context formula := by
  constructor
  · intro derives
    induction derives with
    | node premises conclusion step _ ih =>
        cases step with
        | hypothesis mem => exact .hyp _ mem
        | variableType isTyped => exact .var _ isTyped
        | assertion σ isAxiom disjoint =>
            exact .ax σ isAxiom disjoint
              (fun hypothesis mem => ih _ (List.mem_append_left _ (List.mem_map_of_mem mem)))
              (fun v mem => ih _ (List.mem_append_right _
                (List.mem_map_of_mem (f := fun v => ((v.type, σ v) : Metamath.Formula)) mem)))
  · intro derivable
    induction derivable with
    | hyp formula mem =>
        exact .node [] formula (.hypothesis mem) fun _ absurd => nomatch absurd
    | var v isTyped =>
        exact .node [] _ (.variableType isTyped) fun _ absurd => nomatch absurd
    | ax σ isAxiom disjoint _ _ ihHypotheses ihVariables =>
        refine .node _ _ (.assertion σ isAxiom disjoint) fun premise mem => ?_
        rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨hypothesis, isHypothesis, rfl⟩ := List.mem_map.mp mem
          exact ihHypotheses hypothesis isHypothesis
        · obtain ⟨v, isVariable, rfl⟩ := List.mem_map.mp mem
          exact ihVariables v isVariable

/-- **Provability in the signature is Metamath's closure.** -/
theorem provable_iff (axioms : Metamath.Statement → Prop) (typed : Metamath.VR → Prop)
    (context : Metamath.Context) (formula : Metamath.Formula) :
    (signature axioms typed context).Provable formula ↔
      Metamath.Derivable axioms typed context formula :=
  (derives_iff (Step axioms typed context) formula).symm.trans
    (derives_iff_derivable axioms typed context formula)

/-- Mario Carneiro's declarative provability is provability with every variable typed. -/
theorem provable_iff_provable (axioms : Metamath.Statement → Prop) (context : Metamath.Context)
    (formula : Metamath.Formula) :
    (signature axioms (fun _ => True) context).Provable formula ↔
      Metamath.Provable axioms context formula :=
  (provable_iff axioms _ context formula).trans Metamath.provable_iff_derivable.symm

/-- Typing more variables only adds theorems. -/
theorem provable_mono {axioms : Metamath.Statement → Prop} {typed typed' : Metamath.VR → Prop}
    {context : Metamath.Context} {formula : Metamath.Formula} (more : ∀ v, typed v → typed' v)
    (provable : (signature axioms typed context).Provable formula) :
    (signature axioms typed' context).Provable formula :=
  (provable_iff _ _ _ _).mpr
    (((provable_iff _ _ _ _).mp provable).mono (fun _ isAxiom => isAxiom) more
      (Metamath.Context.refl _))

/-! ## Stored statements -/

/-- Mario Carneiro's semantics of the stored statement with frame `frame` and conclusion
`conclusion`: the signature of its untrimmed context with every variable typed. -/
noncomputable abbrev statementSignature (database : Metamath.Spec.Database)
    (frame : Metamath.Spec.Frame) (conclusion : Metamath.Spec.Expr) : Signature :=
  signature (dbToAxioms database) (fun _ => True) (statementOfFrame frame conclusion).untrim.ctx

theorem statementSignature_provable_iff (database : Metamath.Spec.Database)
    (frame : Metamath.Spec.Frame) (conclusion : Metamath.Spec.Expr) :
    (statementSignature database frame conclusion).Provable
        (statementOfFrame frame conclusion).fmla ↔
      (statementOfFrame frame conclusion).Provable (dbToAxioms database) :=
  provable_iff_provable _ _ _

/-- **A stored statement is provable iff some extended frame has a proof of its conclusion**, over
a well-formed database with finitely many constants. -/
theorem statementSignature_provable_iff_exists_extendedFrame {database : Metamath.Spec.Database}
    {constants : Metamath.Spec.ConstSet} {frame : Metamath.Spec.Frame}
    {conclusion : Metamath.Spec.Expr}
    (wellFormed : WellFormedDatabaseStrong database constants)
    (finite : ∃ names : List String, ∀ s, constants s → s ∈ names)
    (frameWellFormed : FrameWellFormed frame)
    (disjoint : Metamath.Spec.FrameVarsDisjointConsts constants frame)
    (scope : Metamath.Spec.FrameExprsInScope constants frame conclusion) :
    (statementSignature database frame conclusion).Provable
        (statementOfFrame frame conclusion).fmla ↔
      ∃ extended, ExtendedFrame constants frame extended ∧
        Metamath.Spec.Provable database extended conclusion :=
  (statementSignature_provable_iff database frame conclusion).trans
    (statementProvable_iff_exists_extendedFrame wellFormed finite frameWellFormed disjoint scope)

/-! ## Metamath's checker on its own certificates -/

/-- A database state of Metamath's verifier with the invariants that an error-free parse
establishes (`ParsedDatabase.ofBytes`): no error, a well-formed and well-scoped database, and a
floating hypothesis in its own frame for each variable of a disjoint-variable condition of a
stored assertion. -/
structure ParsedDatabase where
  database : Metamath.Verify.DB
  noError : database.error? = none
  wellFormed : Metamath.WF.WellFormedDB database
  wellScoped : Metamath.WF.WellScopedDB database
  disjointVariablesFloating : ∀ (label : String) (formula : Metamath.Verify.Formula)
      (frame : Metamath.Verify.Frame) (name : String),
    database.find? label = some (.assert formula frame name) →
    ∀ v w, (v, w) ∈ frame.dj.toList →
      v ∈ database.frameFloatVars frame ∧ w ∈ database.frameFloatVars frame

/-- The claim of a `$p` statement: its label and its formula. -/
structure Claim where
  label : String
  formula : Metamath.Verify.Formula

/-- The verifier's state at the start of a normal proof of a claim: the empty stack, in the active
frame of the database. -/
def initialState (database : Metamath.Verify.DB) (claim : Claim) : Metamath.Verify.ProofState :=
  ⟨⟨0, 0⟩, claim.label, claim.formula, database.frame, #[], #[], .normal, false⟩

/-- The verifier's run of a normal proof: one step per label. -/
def run (database : Metamath.Verify.DB) (claim : Claim) (proof : Array String) :
    Except Metamath.Verify.ProofCheckFail Metamath.Verify.ProofState :=
  proof.foldlM (fun state label => database.stepNormal state label) (initialState database claim)

/-- **Metamath's own check**: the run succeeds with exactly one formula on the stack, whose
expression is the claim's. -/
def accepts (database : Metamath.Verify.DB) (claim : Claim) (proof : Array String) : Bool :=
  match run database claim proof with
  | .ok final => decide (final.stack.size = 1 ∧
      final.stack[0]?.map Metamath.Kernel.toExpr = some (Metamath.Kernel.toExpr claim.formula))
  | .error _ => false

theorem accepts_eq_true_iff (database : Metamath.Verify.DB) (claim : Claim)
    (proof : Array String) :
    accepts database claim proof = true ↔
      ∃ final formula, run database claim proof = .ok final ∧ final.stack.size = 1 ∧
        final.stack[0]? = some formula ∧
          Metamath.Kernel.toExpr formula = Metamath.Kernel.toExpr claim.formula := by
  unfold accepts
  cases ran : run database claim proof with
  | error failure =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro final _ failed
      cases failed
  | ok final =>
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨size, top⟩
        obtain ⟨formula, found, same⟩ := Option.map_eq_some_iff.mp top
        exact ⟨final, formula, rfl, size, found, same⟩
      · rintro ⟨final', formula, succeeded, size, found, same⟩
        cases succeeded
        exact ⟨size, by rw [found]; exact congrArg some same⟩

/-- A run fails once it cites a label absent from the database. -/
theorem run_ne_ok_of_unknownLabel {database : Metamath.Verify.DB} {label : String}
    (missing : database.find? label = none) (claim : Claim) {proof : Array String}
    (cited : label ∈ proof) (final : Metamath.Verify.ProofState) :
    run database claim proof ≠ .ok final := by
  unfold run
  rw [← Array.foldlM_toList]
  replace cited : label ∈ proof.toList := Array.mem_toList_iff.mpr cited
  generalize proof.toList = labels at cited ⊢
  generalize initialState database claim = state
  induction labels generalizing state with
  | nil => nomatch cited
  | cons head tail ih =>
      rw [List.foldlM_cons]
      cases stepped : database.stepNormal state head with
      | error failure => intro failed; cases failed
      | ok next =>
          rcases List.mem_cons.mp cited with rfl | cited
          · simp [Metamath.Verify.DB.stepNormal, missing] at stepped
          · exact ih cited next

/-- **Metamath's checker against a parsed database**: a claim is the claim of a `$p` statement,
a certificate is the label list of a normal proof. -/
def checker (D : ParsedDatabase) :
    Mettapedia.GSLT.LanguageDef.KernelAuthority.Checker Claim (Array String) :=
  ⟨accepts D.database⟩

namespace ParsedDatabase

/-- The database state at the end of an error-free parse of `bytes`. -/
def ofBytes (bytes : ByteArray) (success : (Metamath.Verify.checkBytes bytes).error? = none) :
    ParsedDatabase where
  database := Metamath.Verify.checkBytes bytes
  noError := success
  wellFormed := (Metamath.Kernel.parser_construction_wf_scoped bytes success).1
  wellScoped := (Metamath.Kernel.parser_construction_wf_scoped bytes success).2
  disjointVariablesFloating := Metamath.Kernel.parser_construction_assert_dv_vars bytes success

variable (D : ParsedDatabase)

/-- The active frame, as a frame of the operational specification. -/
def activeFrame : Metamath.Spec.Frame :=
  (Metamath.Kernel.toFrame D.database D.database.frame).get
    (Option.isSome_iff_exists.mpr
      (Metamath.Kernel.toFrame_some_of_wfFrame D.database D.wellFormed.1))

theorem toFrame_eq : Metamath.Kernel.toFrame D.database D.database.frame = some D.activeFrame :=
  (Option.some_get _).symm

/-- The stored assertions, as the database of the operational specification. -/
def assertions : Metamath.Spec.Database := Metamath.Kernel.toDatabaseTotal D.database

/-- The declared constants. -/
def constants : Metamath.Spec.ConstSet := Metamath.Kernel.toConsts D.database

theorem wellFormedStrong : WellFormedDatabaseStrong D.assertions D.constants :=
  Metamath.Kernel.toDatabase_wellFormed_strong D.database D.wellFormed D.wellScoped
    D.disjointVariablesFloating D.assertions rfl

theorem activeFrame_floatVarNoDup : FloatVarNoDup D.activeFrame :=
  Metamath.Kernel.floatVarNoDup_of_uniqueFloatVars D.database D.database.frame D.activeFrame
    D.toFrame_eq D.wellFormed.1 D.wellFormed.1.2

theorem activeFrame_varsDisjointConsts :
    Metamath.Spec.FrameVarsDisjointConsts D.constants D.activeFrame :=
  Metamath.Kernel.frameVarsDisjointConsts_of_toFrame D.database D.database.frame D.activeFrame
    D.toFrame_eq D.wellFormed.1 D.wellScoped

/-- **Metamath's own rules in the active frame**: the hypotheses and disjoint-variable conditions
of the active frame, its variables typed, over the stored assertions. -/
noncomputable abbrev frameSignature : Signature :=
  signature (dbToAxioms D.assertions) (FrameDeclared D.activeFrame) (frameToContext D.activeFrame)

/-- Mario Carneiro's rules in the active frame: every variable typed. -/
noncomputable abbrev declarativeSignature : Signature :=
  signature (dbToAxioms D.assertions) (fun _ => True) (frameToContext D.activeFrame)

/-- The judgment of a verifier formula: its expression, read in the active frame's variables. -/
def judgment (formula : Metamath.Verify.Formula) : Metamath.Formula :=
  exprToFormula (varMapOfFrame D.activeFrame) (Metamath.Kernel.toExpr formula)

/-- Operational provability in the active frame is provability by Metamath's rules in it. -/
theorem specProvable_iff (formula : Metamath.Verify.Formula) :
    Metamath.Spec.Provable D.assertions D.activeFrame (Metamath.Kernel.toExpr formula) ↔
      D.frameSignature.Provable (D.judgment formula) :=
  ⟨fun provable => (provable_iff _ _ _ _).mpr
      (operational_to_frameDerivable D.wellFormedStrong D.activeFrame_varsDisjointConsts provable),
    fun provable => frameDerivable_to_proofValid D.wellFormedStrong D.activeFrame_floatVarNoDup
      D.activeFrame_varsDisjointConsts ((provable_iff _ _ _ _).mp provable)⟩

/-- Some certificate of a claim is accepted iff its expression is operationally provable in the
active frame. -/
theorem exists_accepted_iff (claim : Claim) :
    (∃ proof, (checker D).check claim proof = true) ↔
      Metamath.Spec.Provable D.assertions D.activeFrame (Metamath.Kernel.toExpr claim.formula) := by
  constructor
  · rintro ⟨proof, accepted⟩
    obtain ⟨final, formula, ran, size, top, same⟩ := (accepts_eq_true_iff _ _ _).mp accepted
    obtain ⟨database, frame, databaseEq, frameEq, provable⟩ :=
      Metamath.Kernel.verify_impl_sound_declarative D.database claim.label claim.formula final
        formula proof D.noError D.wellFormed ran size top
    have sameDatabase : Metamath.Kernel.toDatabaseTotal D.database = database :=
      Option.some.inj databaseEq
    rw [D.toFrame_eq] at frameEq
    cases sameDatabase
    cases Option.some.inj frameEq
    rw [← same]
    exact provable
  · intro provable
    obtain ⟨proof, final, formula, ran, size, top, same⟩ :=
      Metamath.Kernel.verify_impl_complete D.database claim.label claim.formula D.noError
        D.wellFormed (Metamath.Kernel.completenessScopedFacts_of_wellScopedDB D.database
          D.wellScoped) D.assertions D.activeFrame rfl D.toFrame_eq
        (fun label frame conclusion found => (D.wellFormedStrong.2 label frame conclusion found).2)
        provable
    exact ⟨proof, (accepts_eq_true_iff _ _ _).mpr ⟨final, formula, ran, size, top, same⟩⟩

/-- **Metamath's checker is an exact authority for Metamath's own rules in the active frame**: it
accepts only certificates of claims provable in `frameSignature`, and it accepts some certificate
of each such claim. -/
theorem checker_authority :
    (checker D).Authority fun claim => D.frameSignature.Provable (D.judgment claim.formula) where
  sound claim proof accepted :=
    (D.specProvable_iff claim.formula).mp ((D.exists_accepted_iff claim).mp ⟨proof, accepted⟩)
  complete claim provable :=
    (D.exists_accepted_iff claim).mpr ((D.specProvable_iff claim.formula).mpr provable)

/-- **Soundness for Mario Carneiro's rules in the active frame.** Completeness fails at a fixed
frame (`Controls.counterexample_declarative`, `Controls.counterexample_not_frame`). -/
theorem checker_sound_declarative :
    (checker D).Sound fun claim => D.declarativeSignature.Provable (D.judgment claim.formula) :=
  fun claim proof accepted =>
    provable_mono (fun _ _ => trivial) (D.checker_authority.sound claim proof accepted)

/-- **Soundness for stored statements.** A certificate accepted in an active frame that extends
the frame of a stored statement proves the statement in Mario Carneiro's semantics. -/
theorem statement_of_accepts {frame : Metamath.Spec.Frame} (frameWellFormed : FrameWellFormed frame)
    (disjoint : Metamath.Spec.FrameVarsDisjointConsts D.constants frame)
    (extended : ExtendedFrame D.constants frame D.activeFrame) {claim : Claim}
    (scope : Metamath.Spec.FrameExprsInScope D.constants frame
      (Metamath.Kernel.toExpr claim.formula))
    {proof : Array String} (accepted : (checker D).check claim proof = true) :
    (statementSignature D.assertions frame (Metamath.Kernel.toExpr claim.formula)).Provable
      (statementOfFrame frame (Metamath.Kernel.toExpr claim.formula)).fmla :=
  (statementSignature_provable_iff _ _ _).mpr
    (statementProvable_of_extendedFrame D.wellFormedStrong frameWellFormed disjoint scope extended
      ((D.exists_accepted_iff claim).mp ⟨proof, accepted⟩))

end ParsedDatabase

/-! ## Controls -/

namespace Controls

open Metamath.Spec.FixedFrameCounterexample

/-- **Positive control**: the one-label proof that cites an active essential hypothesis is
accepted, and its claim is provable. -/
theorem accepts_activeHypothesis (D : ParsedDatabase) {hypothesis name : String}
    {formula : Metamath.Verify.Formula}
    (found : D.database.find? hypothesis = some (.hyp true formula name))
    (active : hypothesis ∈ D.database.frame.hyps.toList) (label : String) :
    (checker D).check ⟨label, formula⟩ #[hypothesis] = true ∧
      D.frameSignature.Provable (D.judgment formula) := by
  have head : formula.hasConstHead = true :=
    Metamath.WF.hasConstHead_of_wellFormedFormula (D.wellFormed.2 hypothesis _ found)
  have active' : hypothesis ∈ D.database.frame.hyps := by simpa using active
  have ran : run D.database ⟨label, formula⟩ #[hypothesis] =
      .ok { initialState D.database ⟨label, formula⟩ with stack := #[formula] } := by
    simp [run, Metamath.Verify.DB.stepNormal, found, active', head,
      Metamath.Verify.ProofState.push, initialState]
    rfl
  have accepted : (checker D).check ⟨label, formula⟩ #[hypothesis] = true :=
    (accepts_eq_true_iff _ _ _).mpr ⟨_, formula, ran, rfl, rfl, rfl⟩
  exact ⟨accepted, D.checker_authority.sound _ _ accepted⟩

/-- **Negative control**: the empty proof is refused, for every claim. -/
theorem refuses_emptyProof (D : ParsedDatabase) (claim : Claim) :
    (checker D).check claim #[] = false :=
  rfl

/-- **Negative control**: a certificate that cites a label absent from the database is refused,
for every claim. -/
theorem refuses_unknownLabel (D : ParsedDatabase) {label : String}
    (missing : D.database.find? label = none) (claim : Claim) {proof : Array String}
    (cited : label ∈ proof) : (checker D).check claim proof = false := by
  cases accepted : (checker D).check claim proof with
  | false => rfl
  | true =>
      obtain ⟨final, _, ran, _⟩ := (accepts_eq_true_iff _ _ _).mp accepted
      exact absurd ran (run_ne_ok_of_unknownLabel missing claim cited final)

/-- **Control on the signature**: over the database whose one assertion is the axiom `ax-A`,
`|- c` with the hypotheses `wff x` (floating and essential), Mario Carneiro's rules prove `|- c`
in the empty frame, substituting a fresh variable for `x`. -/
theorem counterexample_declarative :
    (signature (dbToAxioms counterexampleDatabase) (fun _ => True)
      (frameToContext emptyFrame)).Provable target :=
  (provable_iff_provable _ _ _).mpr declarative_provable_target

/-- **Negative control on the signature**: Metamath's rules in the empty frame do not prove
`|- c`: no variable of typecode `wff` is typed. -/
theorem counterexample_not_frame :
    ¬ (signature (dbToAxioms counterexampleDatabase) (FrameDeclared emptyFrame)
      (frameToContext emptyFrame)).Provable target :=
  fun provable => not_frameDerivable_target ((provable_iff _ _ _ _).mp provable)

/-- **Positive control on the signature**: Metamath's rules in the frame with one optional
floating hypothesis `wff y` prove `|- c`. -/
theorem counterexample_dummy :
    (signature (dbToAxioms counterexampleDatabase) (FrameDeclared dummyFrame)
      (frameToContext dummyFrame)).Provable target :=
  (provable_iff _ _ _ _).mpr frameDerivable_target_with_dummy

/-- **Negative control on the checker**: in a database state whose stored assertions are the
counterexample's and whose active frame is empty, no certificate of a claim `|- c` is accepted,
although the stored statement with the empty frame and conclusion `|- c` is provable in Mario
Carneiro's semantics. -/
theorem refuses_without_dummy (D : ParsedDatabase)
    (storedAssertions : D.assertions = counterexampleDatabase)
    (emptyActiveFrame : D.activeFrame = emptyFrame) (claim : Claim)
    (claimConclusion : Metamath.Kernel.toExpr claim.formula = conclusionC) :
    (∀ proof, (checker D).check claim proof = false) ∧
      (statementSignature counterexampleDatabase emptyFrame conclusionC).Provable
        (statementOfFrame emptyFrame conclusionC).fmla := by
  refine ⟨fun proof => ?_, (statementSignature_provable_iff _ _ _).mpr statementProvable_thm⟩
  cases accepted : (checker D).check claim proof with
  | false => rfl
  | true =>
      have derivable : FrameDerivable D.assertions D.activeFrame
          (exprToFormula (varMapOfFrame D.activeFrame) (Metamath.Kernel.toExpr claim.formula)) :=
        (provable_iff _ _ _ _).mp (D.checker_authority.sound claim proof accepted)
      rw [storedAssertions, emptyActiveFrame, claimConclusion,
        exprToFormula_conclusionC_emptyFrame] at derivable
      exact absurd derivable not_frameDerivable_target

end Controls

end Mettapedia.Logic.TierZero.Certification.Systems.Metamath
