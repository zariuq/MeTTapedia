module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SelectedPrograms
public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Agreement
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonComputationSource.Files
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Files
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Execution
public import Mettapedia.Logic.TierZero.Adequacy.LeanPages.Agreement

/-!
# Selections of the translated kernels

For an explicit proof the whole program is available, but a search may
use a much smaller part. The statement of soundness permits an arbitrary
selection. The converse, where it is available, asks that the selected
positions cover the source. These are mathematical evaluations, with
no assertion that an implementation enumerates them exhaustively.

For Lean the corresponding construction on complete articles, including
the erasure of theorem bodies, is in `LeanComputationSource.Execution`.
-/

@[expose] public section

set_option autoImplicit false
set_option smartUnfolding false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (Instances EqualityLaw DerivesWith reconstructed)
open CodedDerivations.Selection (Runs)
open JudgmentsWithProofs (Lines)

namespace HOLLogicSource

open Mettapedia.Languages.OpenTheory

variable [DecidableEq AtomicTy] (S : Constants standard) (C : GuardedPremises.Interpretation S.frame)
  {Γ : List (Srt standard)} (naming : Naming Γ) (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool)
  (plain : ∀ q ∈ p :: hs, Plain S q) {places : List Nat}
  (inside : ∀ i ∈ places, i < (signature standard).rules.length)

include plain inside naming in
theorem proves_of_selection (ran : CodedDerivations.Selection.Plain (signature standard) C places
    ⟨Γ, hs.map «theorem», «theorem» p⟩) :
    Proves Standard (hs.map (naming.term S)).toFinset (naming.term S p) :=
  (agreement S C naming hs p plain).mp
    (CodedDerivations.Selection.plain_sound (by rw [inferences_read]; rfl) inside ran)

include plain inside naming in
theorem selection_agreement (cover : ∀ i < (signature standard).rules.length, i ∈ places) :
    CodedDerivations.Selection.Plain (signature standard) C places ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
      Proves Standard (hs.map (naming.term S)).toFinset (naming.term S p) :=
  (CodedDerivations.Selection.plain_agreement (by rw [inferences_read]; rfl) inside cover).trans
    (agreement S C naming hs p plain)

/-- The standard theory supplies eta, even if the order of every
inference is reversed. -/
theorem reversed_eta {B : Frame (Constructor.signature (Terms standard) AtomicTy)}
    (tests : GuardedPremises.Interpretation B) (a b : Srt standard) :
    CodedDerivations.Selection.Plain (signature standard) tests
      (List.range (signature standard).rules.length).reverse ⟨[fn a b], [], eta B a b⟩ :=
  (CodedDerivations.Selection.plain_agreement (by rw [inferences_read]; rfl)
    (fun _ m => List.mem_range.mp (List.mem_reverse.mp m))
    (fun _ h => List.mem_reverse.mpr (List.mem_range.mpr h))).mpr (eta_derived tests a b)

/-- Changing the search order, using only some inferences, or repeating
inferences cannot supply the missing axiom in the primitive theory. -/
theorem Primitive.no_eta_selection (P : Constants primitive) (tests : GuardedPremises.Interpretation P.frame)
    {a b : Srt primitive} (plainA : PlainSort a) (plainB : PlainSort b)
    {pick : List Nat} (within : ∀ i ∈ pick, i < (signature primitive).rules.length) :
    ¬ CodedDerivations.Selection.Plain (signature primitive) tests pick ⟨[fn a b], [], eta P.frame a b⟩ :=
  fun ran => Primitive.eta_not_derived P tests plainA plainB
    (CodedDerivations.Selection.plain_sound (by rw [Primitive.inferences_read]; rfl) within ran)

end HOLLogicSource

namespace MM0LogicSource

open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (GroundRegular)

variable {H : Sorts} {V : Type} [DecidableEq V] {T : Kernel.Theory} {cs : List (Scheme H Constructor)}
  (L : Layout T.termSignature cs V) (P : Specification T.termSignature) {ctx : Context} {hyps : List Preterm}
  {C : GuardedPremises.Interpretation (contextNames L ctx)}
  (admitted : Admitted T) (states : P.States T)
  (wellFormed : Context.WellFormed T.sortSignature ctx) (ground : GroundRegular ctx)
  {t : Statement T.termSignature ctx} {e : Preterm} (said : t.States T.definitions hyps e)
  {places : List Nat} (inside : ∀ i ∈ places, i < (page cs).rules.length)

include admitted states wellFormed ground said inside in
/-- A proof may consult just part of the definitions and axioms. The
direction from answers to provability does not require closed hypotheses. -/
theorem provable_of_selection {I : Instances (ParametricSource.relations (page cs)) (contextNames L ctx)}
    (subset : I ≤ P.Added L (contextNames L ctx))
    (ran : Runs (page cs) C places (EqualityLaw ⊔ I) (t.sequent L)) :
    Provable T ctx hyps e :=
  provable_of_derives L P admitted states (inside_of_wellFormed wellFormed) ground said
    (CodedDerivations.Selection.sound (by rw [core_readings]; rfl) inside (sup_le_sup_left subset _) ran)

include admitted states wellFormed ground said inside in
theorem selection_agreement (closed : ∀ h ∈ hyps, FreeVars T.termSignature ctx h ∅)
    (cover : ∀ i < (page cs).rules.length, i ∈ places) :
    Runs (page cs) C places (EqualityLaw ⊔ P.Added L (contextNames L ctx)) (t.sequent L) ↔ Provable T ctx hyps e :=
  (CodedDerivations.Selection.agreement (by rw [core_readings]; rfl) inside cover).trans
    (agreement L P admitted states wellFormed ground said closed)

end MM0LogicSource

namespace MegalodonComputationSource.Declared

open FamilyFormation.WrittenOut (T)

/-- A selection may change at each theorem, and each theorem can
use a different sublibrary. The well-founded order prevents proofs
which depend on their own publication. -/
theorem file_of_selections (F : Declared) [∀ d, DecidableEq (F.constants.Parameters (F.name d))]
    [∀ k, DecidableEq (F.Parameters k)] (assumed : F.Known → Prop) {before : F.file.Line → F.file.Line → Prop}
    (order : WellFounded before) (checked : ∀ k, assumed k ∨
      ∃ (C : GuardedPremises.Interpretation ((F.taking (before · (.inr k))).kernelFrame (F.Parameters k)))
        (d : T ((F.taking (before · (.inr k))).kernelFrame (F.Parameters k)) [] proofs)
        (places : List Nat) (I : Instances Judged ((F.taking (before · (.inr k))).kernelFrame (F.Parameters k))),
        (∀ i ∈ places, i < kernel.rules.length) ∧
        I ≤ Lines ((F.taking (before · (.inr k))).Told (F.Parameters k)) ∧
        Runs kernel C places (EqualityLaw ⊔ I)
          ⟨[], [], checks d (read (F := F.taking (before · (.inr k))) Ty.param (F.formula k))⟩)
    {V : Type} [DecidableEq V] (C : GuardedPremises.Interpretation (F.frame V)) (k : F.Known)
    (σ : F.Parameters k → Ty MegalodonLogicSource.H V) :
    DerivesWith (reconstructed MegalodonLogicSource.signature) (F.frame V) C
      (EqualityLaw ⊔ Lines ((F.taking (Sum.elim (fun _ => True) assumed)).Says V))
      ⟨[], [], MegalodonLogicSource.«theorem» (F.constants.term σ (F.formula k))⟩ := by
  refine file_proved F assumed order (fun j => ?_) C k σ
  rcases checked j with ax | ⟨tests, d, places, I, inside, allowed, ran⟩
  · exact Or.inl ax
  · exact Or.inr ⟨tests, d, CodedDerivations.Selection.sound kernel_accepted inside
      (sup_le_sup_left allowed _) ran⟩

end MegalodonComputationSource.Declared

namespace DeduktiComputationSource

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Dedukti (Theory Conv LambdaPiModulo)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Query Facts)
open FamilyFormation.WrittenOut (T)
open DeduktiLogicSource (InScope)

variable {V : Type} [DecidableEq V] {Θ : Theory} {C : GuardedPremises.Interpretation (names (V := V))}

/-- Each call may choose its own inferences and any part of the current
theory. A rewrite rule outside this theory gives no authority. -/
def Selected (C : GuardedPremises.Interpretation (names (V := V))) (Θ : Theory)
    (q : Query Judged (names (V := V))) : Prop :=
  ∃ (places : List Nat) (I : Instances Judged (names (V := V))),
    (∀ i ∈ places, i < kernel.rules.length) ∧ I ≤ Tells Θ ∧ Runs kernel C places (EqualityLaw ⊔ I) q

theorem Selected.answered {q : Query Judged (names (V := V))} (ran : Selected C Θ q) :
    Answered C Θ q := by
  obtain ⟨places, I, inside, allowed, done⟩ := ran
  exact CodedDerivations.Selection.sound inferences_read.1 inside (sup_le_sup_left allowed _) done

/-- Checking an explicit type and inferring a type have the same
soundness requirement, including under local assumptions. -/
theorem typed_of_selection (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
    {Δ : Ctx} {hs : Facts Judged (names (V := V)) (scopeIn Δ)}
    (declared : HasContext Δ hs) (context : InScope Δ) {u A : LF.Term}
    (term : LF.WellScoped Δ.length u) (type : LF.WellScoped Δ.length A)
    {t : T names (scopeIn Δ) expr}
    (ran : Selected C Θ ⟨scopeIn Δ, hs, checks t (expression Δ A) (expression Δ u)⟩ ∨
      Selected C Θ ⟨scopeIn Δ, hs, typeOf t (expression Δ u) (expression Δ A)⟩) :
    LambdaPiModulo Θ Δ u A := by
  rcases ran with check | computed
  · exact typed_of_file bodies types (fun _ _ h => h) declared context term type check.answered
  · exact computed_of_file bodies types (fun _ _ h => h) declared context term type computed.answered

theorem convertible_of_selection (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
    {Δ : Ctx} {hs : Facts Judged (names (V := V)) (scopeIn Δ)}
    (declared : HasContext Δ hs) (context : InScope Δ) {u v : LF.Term}
    (left : LF.WellScoped Δ.length u) (right : LF.WellScoped Δ.length v)
    (ran : Selected C Θ ⟨scopeIn Δ, hs, same (expression Δ u) (expression Δ v)⟩) :
    Conv Θ u v :=
  convertible_of_file bodies types (fun _ _ h => h) declared context left right ran.answered

end DeduktiComputationSource

namespace LeanPages.Core

open Lean4Lean (VExpr VEnv CtxClosed)
open LeanCore (EnvClosed)

variable {V : Type} [DecidableEq V] {C : GuardedPremises.Interpretation (names (V := V))}
  {env : VEnv} {U : Nat} {Δ : List VExpr} {e f A : VExpr}
  (closed : EnvClosed env) (context : CtxClosed Δ)
  (left : e.ClosedN Δ.length) (right : f.ClosedN Δ.length) (type : A.ClosedN Δ.length)
  {places : List Nat} (inside : ∀ i ∈ places, i < signature.rules.length)

include closed context left right type inside in
/-- Under dependent binders the typed comparison uses only the
constants and equations that remain available in the environment. -/
theorem equal_of_selection {I : Instances (ParametricSource.relations signature) (names (V := V))}
    (subset : I ≤ Lines (Line env U))
    (ran : Runs signature C places I ⟨scopeOf Δ, hypotheses Δ,
      equal (encode (variableAt Δ) e) (encode (variableAt Δ) f) (encode (variableAt Δ) A)⟩) :
    env.IsDefEq U Δ e f A :=
  (agreement C closed context left right type).mp
    (CodedDerivations.Selection.sound (by rw [inferences_read]; rfl) inside subset ran)

include closed context left right type inside in
theorem selection_agreement (cover : ∀ i < signature.rules.length, i ∈ places) :
    Runs signature C places (Lines (Line env U)) ⟨scopeOf Δ, hypotheses Δ,
      equal (encode (variableAt Δ) e) (encode (variableAt Δ) f) (encode (variableAt Δ) A)⟩ ↔
    env.IsDefEq U Δ e f A :=
  (CodedDerivations.Selection.agreement (by rw [inferences_read]; rfl) inside cover).trans
    (agreement C closed context left right type)

end LeanPages.Core

end Mettapedia.Logic.TierZero.Adequacy
