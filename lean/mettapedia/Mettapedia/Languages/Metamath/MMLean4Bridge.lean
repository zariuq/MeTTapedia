module

meta import Mettapedia.Tools.ExposedRepr
public import Metamath.DeclarativeSpec
public import Metamath.Verify
public import Metamath.KernelCorrectness
public import Metamath.RunEmissionKernel
public import Metamath.Spec.Operational

/-!
# Metamath Bridge to `mm-lean4`

This is the new ground floor for Metamath inside `mettapedia`.

Positive example:
- the bridge names the actual verified carriers from `mm-lean4`
- kernel-facing conversions are the proved `Metamath.Kernel.toExpr`,
  `toFrame`, and `toDatabase`, not opaque stand-ins

Negative example:
- this file does not define a shadow Metamath `LanguageDef.Source`
- this file does not hide semantics behind opaque relation declarations
-/

@[expose] public section

namespace Mettapedia.Languages.Metamath.MMLean4Bridge

abbrev SpecConst := Metamath.CN
abbrev SpecVar := Metamath.VR
abbrev SpecSym := Metamath.Sym
abbrev SpecExpr := Metamath.Expr
abbrev SpecFormula := Metamath.Formula
abbrev SpecContext := Metamath.Context
abbrev SpecStatement := Metamath.Statement
abbrev SpecProvable := Metamath.Provable

abbrev RuntimeSym := Metamath.Verify.Sym
abbrev RuntimeFormula := Metamath.Verify.Formula
abbrev RuntimeFrame := Metamath.Verify.Frame
abbrev RuntimeProofState := Metamath.Verify.ProofState
abbrev RuntimeDB := Metamath.Verify.DB
abbrev RuntimeError := Metamath.Verify.ProofCheckFail
abbrev RuntimeMode := Metamath.Verify.ModeConfig

abbrev OperationalDatabase := Metamath.Spec.Database
abbrev OperationalFrame := Metamath.Spec.Frame
abbrev OperationalExpr := Metamath.Spec.Expr
abbrev OperationalProvable := Metamath.Spec.Provable

/-- Verified parser entrypoint from `mm-lean4`. -/
abbrev checkBytes := Metamath.Verify.checkBytes

/-- Verified one-step proof transition used by the runtime checker. -/
abbrev stepNormal := Metamath.Verify.DB.stepNormal

/-- Kernel-clean bridge from runtime formulas to operational/spec expressions. -/
abbrev toOperationalExpr := Metamath.Kernel.toExpr

/-- Kernel-clean bridge from runtime frames to operational/spec frames. -/
abbrev toOperationalFrame := Metamath.Kernel.toFrame

/-- Kernel-clean bridge from runtime databases to operational/spec databases. -/
abbrev toOperationalDatabase := Metamath.Kernel.toDatabase

/-- Totalized database bridge used by existing `mm-lean4` theorems. -/
abbrev toOperationalDatabaseTotal := Metamath.Kernel.toDatabaseTotal

/-- Fixed-parsed-database checker adequacy proved in `mm-lean4`. -/
abbrev proofCheckerNormalAcceptance_iff_specProvable_inParsedDB :=
  Metamath.Kernel.proofChecker_normal_acceptance_iff_specProvable_in_parsedDB

/-- Execution evidence emitted by one concrete single-pass invocation. -/
abbrev SinglePassEmission := Metamath.RunEmission.SinglePassEmission
abbrev ExecutionInsertionHistory := Metamath.RunEmission.ExecutionInsertionHistory

/-- Every successful sound run has its uniquely emitted insertion history. -/
abbrev checkExecutionInsertionHistoryExactlyOne :=
  Metamath.RunEmission.check_execution_insertionHistory_exactly_one

/-- Every stored theorem is derivable from the run's axiom events. -/
abbrev checkEveryTheoremProvableFromRunAxiomEvents :=
  Metamath.RunEmission.check_every_theorem_provable_from_run_axiom_events

/-- Sound-mode specialization of the insertion-history theorem. -/
abbrev checkSoundExecutionInsertionHistory :=
  Metamath.RunEmission.check_sound_execution_insertionHistory

/-- Knife-mode specialization of the insertion-history theorem. -/
abbrev checkKnifeExecutionInsertionHistory :=
  Metamath.RunEmission.check_knife_execution_insertionHistory

/-- Explicit carrier table for the new Metamath bridge.
This is intentionally small and type-directed: it tells us which verified
`mm-lean4` types future Metamath `languageDef!` carriers must correspond to. -/
structure TypeBridge where
  label : Type := String
  specConst : Type := SpecConst
  specVar : Type := SpecVar
  specSym : Type := SpecSym
  specExpr : Type := SpecExpr
  specFormula : Type := SpecFormula
  specContext : Type := SpecContext
  specStatement : Type := SpecStatement
  runtimeSym : Type := RuntimeSym
  runtimeFormula : Type := RuntimeFormula
  runtimeFrame : Type := RuntimeFrame
  runtimeProofState : Type := RuntimeProofState
  runtimeDB : Type := RuntimeDB
  runtimeError : Type := RuntimeError
  operationalDatabase : Type := OperationalDatabase
  operationalFrame : Type := OperationalFrame
  operationalExpr : Type := OperationalExpr

def typeBridge : TypeBridge := {}

/-- Canonical carrier keys for the Metamath bridge boundary. -/
inductive CarrierKey where
  | label
  | specConst
  | specVar
  | specSym
  | specExpr
  | specFormula
  | specContext
  | specStatement
  | runtimeSym
  | runtimeFormula
  | runtimeFrame
  | runtimeProofState
  | runtimeDB
  | runtimeError
  | runtimeMode
  | proofTok
  | includePath
  | operationalDatabase
  | operationalFrame
  | operationalExpr
  deriving DecidableEq

derive_exposed_repr CarrierKey

/-- Type-level correspondence table used by future authored `languageDef!` carriers. -/
def carrierType : CarrierKey → Type
  | .label => String
  | .specConst => SpecConst
  | .specVar => SpecVar
  | .specSym => SpecSym
  | .specExpr => SpecExpr
  | .specFormula => SpecFormula
  | .specContext => SpecContext
  | .specStatement => SpecStatement
  | .runtimeSym => RuntimeSym
  | .runtimeFormula => RuntimeFormula
  | .runtimeFrame => RuntimeFrame
  | .runtimeProofState => RuntimeProofState
  | .runtimeDB => RuntimeDB
  | .runtimeError => RuntimeError
  | .runtimeMode => RuntimeMode
  | .proofTok => String
  | .includePath => String
  | .operationalDatabase => OperationalDatabase
  | .operationalFrame => OperationalFrame
  | .operationalExpr => OperationalExpr

/-- Runtime-side state for Metamath checking. -/
structure RuntimeState where
  db : RuntimeDB
  proof : RuntimeProofState

/-- Operational/spec-side state image used for correspondence proofs. -/
structure SpecState where
  Γ : OperationalDatabase
  frame : OperationalFrame
  goal : OperationalExpr

/-- Explicit state correspondence between runtime and operational/spec images. -/
def StateCorresponds (rt : RuntimeState) (sp : SpecState) : Prop :=
  toOperationalDatabase rt.db = some sp.Γ ∧
    toOperationalFrame rt.db rt.proof.frame = some sp.frame ∧
    sp.goal = toOperationalExpr rt.proof.fmla

/-- Compute the operational/spec image of a runtime state when bridges succeed. -/
def RuntimeState.toSpecState? (rt : RuntimeState) : Option SpecState :=
  match toOperationalDatabase rt.db with
  | none => none
  | some Γ =>
      match toOperationalFrame rt.db rt.proof.frame with
      | none => none
      | some frame =>
          some { Γ := Γ, frame := frame, goal := toOperationalExpr rt.proof.fmla }

/-- Runtime small-step wrapper over the verified `mm-lean4` step transition. -/
def RuntimeState.stepNormal (rt : RuntimeState) (label : String) :
    Except RuntimeError RuntimeState := do
  let proof' ← Metamath.Verify.DB.stepNormal rt.db rt.proof label
  pure { rt with proof := proof' }

theorem RuntimeState.toSpecState?_sound
    (rt : RuntimeState) (sp : SpecState) :
    rt.toSpecState? = some sp → StateCorresponds rt sp := by
  intro h
  unfold RuntimeState.toSpecState? at h
  unfold StateCorresponds
  split at h
  · simp at h
  · rename_i Γ hdb
    split at h
    · simp at h
    · rename_i frame hfr
      cases h
      exact ⟨hdb, hfr, rfl⟩

theorem RuntimeState.toSpecState?_complete
    (rt : RuntimeState) (sp : SpecState) :
    StateCorresponds rt sp → rt.toSpecState? = some sp := by
  cases sp with
  | mk Γ frame goal =>
      intro h
      rcases h with ⟨hdb, hfr, hgoal⟩
      have hgoal' : toOperationalExpr rt.proof.fmla = goal := hgoal.symm
      unfold RuntimeState.toSpecState?
      simp [hdb, hfr, hgoal']

/-- Runtime/kernel state paired with its proved operational/spec image. -/
structure KernelStateWitness (db : RuntimeDB) (pr : RuntimeProofState) where
  Γ : OperationalDatabase
  fr : OperationalFrame
  expr : OperationalExpr
  h_db : toOperationalDatabase db = some Γ
  h_frame : toOperationalFrame db pr.frame = some fr
  h_expr : expr = toOperationalExpr pr.fmla

def mkKernelStateWitness? (db : RuntimeDB) (pr : RuntimeProofState) :
    Option (KernelStateWitness db pr) :=
  match hdb : toOperationalDatabase db with
  | none => none
  | some Γ =>
      match hfr : toOperationalFrame db pr.frame with
      | none => none
      | some fr =>
          some
            { Γ := Γ
              fr := fr
              expr := toOperationalExpr pr.fmla
              h_db := hdb
              h_frame := hfr
              h_expr := rfl }

/-- Operational carrier profile exposed at the Mettapedia bridge boundary.
The older upstream `OperationalBridge.stateCarriers` helper is no longer present
in the current `mm-lean4` layout; this table keeps the same boundary explicit,
using the verified runtime/spec carriers named above. -/
structure OperationalStateCarriers where
  runtimeState : Type := RuntimeState
  specState : Type := SpecState
  runtimeDB : Type := RuntimeDB
  runtimeProofState : Type := RuntimeProofState
  operationalDatabase : Type := OperationalDatabase
  operationalFrame : Type := OperationalFrame
  operationalExpr : Type := OperationalExpr

def operationalStateCarriers : OperationalStateCarriers := {}

end Mettapedia.Languages.Metamath.MMLean4Bridge
