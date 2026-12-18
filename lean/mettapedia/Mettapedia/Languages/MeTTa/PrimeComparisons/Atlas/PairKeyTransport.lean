module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeRigidConversion
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ConversionKeys

/-!
# Comparing a neutral pair and its reconstruction in a ledger

A scope contains an unknown pair and a function accepting pairs.
The two applications to the pair and to its reconstruction are
different ground terms even up to conversion. Giving the pair two
explicit components identifies the addresses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.PairKeyTransport

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeIndexedFamilies
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Presentation ScopedComputation NativeExamples
open SharedJudgmentFragment LedgerService
open Mettapedia.GSLT.Dynamics ContextualEffectHandlers IsolatedExecution
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open ConvertedLedgerMemory LedgerReindexing ValueKeys ConversionKeys

/-
A typed context specific to the experiment:
  p : Σ G G, f : (Σ G G) → G
  a : G, b : G, f : (Σ G G) → G.
The substitution fixes f and replaces p by (a,b).
-/

def pairTy {n : ℕ} : Tower.Tm n := .sigma ground ground
def funTy {n : ℕ} : Tower.Tm n := .pi pairTy ground

def sourceCtx : Tower.Ctx 2 := .snoc onePair funTy
def targetCtx : Tower.Ctx 3 := .snoc NativeExamples.context funTy

theorem fun_formed {n : ℕ} {Γ : Tower.Ctx n} :
    FormationSensitive.Typing Tower.rules Γ funTy
      (.head (.sort (.max (.max Tower.zero Tower.zero) Tower.zero))) :=
  .piForm pairType_formed (.sort _) (.headType .legacyGround) (.sort Tower.zero)
    (.sorts _ Tower.zero)

theorem source_formed : FormationSensitive.ContextFormation Tower.rules sourceCtx :=
  .snoc onePair_formed fun_formed (.sort _)

theorem target_formed : FormationSensitive.ContextFormation Tower.rules targetCtx :=
  .snoc context_formed fun_formed (.sort _)

def fill : Sub Tower.Head 2 3 := liftSub pairing

theorem fill_typed : FormationSensitive.CtxMor Tower.rules sourceCtx targetCtx fill :=
  pairing_typed.lift funTy

def pairVar : Tower.Tm 2 := .var 1
def rebuild : Tower.Tm 2 := .pair pairVar.fst pairVar.snd
def raw : Tower.Tm 2 := .app (.var 0) pairVar
def rebuilt : Tower.Tm 2 := .app (.var 0) rebuild
def other : Tower.Tm 2 := pairVar.fst

theorem raw_ground : FormationSensitive.Typing Tower.rules sourceCtx raw ground :=
  .appElim (A := pairTy) (B := ground) (.var 0) (.var 1)

theorem rebuilt_ground : FormationSensitive.Typing Tower.rules sourceCtx rebuilt ground :=
  .appElim (A := pairTy) (B := ground) (.var 0) (.pairIntro pairType_formed (.sort _)
    (.fstElim (B := ground) (.var 1)) (.sndElim (A := ground) (B := ground) (.var 1)))

theorem other_ground : FormationSensitive.Typing Tower.rules sourceCtx other ground :=
  .fstElim (B := ground) (.var 1)

theorem collide : converts (subst fill raw) (subst fill rebuilt) := by
  apply Conv.congApp (.refl _)
  exact .symm _ _ (Conv.congPair (.rel _ _ (.betaSigmaFst _ _)) (.rel _ _ (.betaSigmaSnd _ _)))

theorem different : ¬ converts raw rebuilt := by
  intro conv
  have wrong := (OpaqueRelatorExtension.conversion_iff HOLNativeRelatorCompatibility.opacity).mp conv
  exact (by decide : raw ≠ rebuilt) ((NativeRigidConversion.conversion_iff rfl rfl).mp wrong)

theorem not_injective : ¬ Function.Injective (transport fill) :=
  fun inj => different ((injective_iff fill).mp inj raw rebuilt collide)

/-- The fallback after transport is the first target variable.
    It cannot be the result of applying the neutral function. -/
theorem separates : ¬ converts (subst fill raw) (subst fill other) := by
  intro conv
  have wrong : converts (Tm.app (.var 0) (.pair (.var 2) (.var 1)) : Tower.Tm 3) (.var 2) :=
    .trans _ _ _ conv (.rel _ _ (.betaSigmaFst _ _))
  have native := (OpaqueRelatorExtension.conversion_iff HOLNativeRelatorCompatibility.opacity).mp wrong
  have absurd := (NativeRigidConversion.conversion_iff rfl rfl).mp native
  cases absurd

def witness : Code Tower.Head ServiceOp 2 :=
  .sequence (.call (.inr .add) raw)
    (.call (.inr .read) (.pair (rename wk rebuilt) (rename wk other)))

theorem original : Judgment Tower.rules serviceSignature sourceCtx witness ground :=
    ⟨source_formed,.sequence (.headType .legacyGround) (.sort Tower.zero)
      (.headType .legacyGround) (.sort Tower.zero)
      (.call (ledger_formation .add) raw_ground)
      (.call (ledger_formation .read)
        (.pairIntro pairType_formed (.sort _) rebuilt_ground.weaken other_ground.weaken))⟩

theorem admitted : Judgment common.rules serviceSignature sourceCtx witness ground := by
  exact (original.includeSignature IntrinsicRelator.rawSignature).includeSignature common.declarations

theorem after_fill :
    Judgment common.rules serviceSignature targetCtx (witness.substitute fill) ground := by
  exact ((original.substitute target_formed fill_typed).includeSignature
    IntrinsicRelator.rawSignature).includeSignature common.declarations

theorem evaluate {n : ℕ} [DecidableEq (Key n)] (σ : Sub Tower.Head 2 n) :
    results (op address) σ witness (false,0) [] =
      [if address (subst σ rebuilt) = address (subst σ raw)
       then (Tm.pair (subst σ rebuilt) (subst σ other)).fst
       else (Tm.pair (subst σ rebuilt) (subst σ other)).snd] := by
  simp [results,witness,Code.worlds,op,ValueKeys.read,subst,subst_consSub_rename_wk,address_pair]

/-- The observations disagree even modulo conversion. The statement
    works for every decision procedure; existence of an effective one
    is not a premise disguised as a theorem. -/
theorem mismatch [DecidableEq (Key 2)] [DecidableEq (Key 3)] :
    ¬ List.Forall₂ converts
      (results (op address) fill witness (false,0) [])
      ((results (op address) ids witness (false,0) []).map (subst fill)) := by
  rw [evaluate,evaluate,ite_eq_left (same.mpr (.symm _ _ collide))]
  simp only [subst_ids,ite_eq_right (mt same.mp (fun h => different (.symm _ _ h))),
    List.map_cons,List.forall₂_cons]
  intro eq
  exact separates (.trans _ _ _ collide
    (.trans _ _ _ (.symm _ _ (.rel _ _ (.betaSigmaFst _ _)))
      (.trans _ _ _ eq.1 (.rel _ _ (.betaSigmaSnd _ _)))))

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.PairKeyTransport
