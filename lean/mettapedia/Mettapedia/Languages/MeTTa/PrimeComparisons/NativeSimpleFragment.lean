module

public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.FormationEmbedding
public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.MaterialIteration
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeLambdaConservativity
public import Mettapedia.Languages.MeTTa.PrimeComparisons.NativeResultConversion

/-!
# Open simple functions in the common native declarations

Run a scoped return at its embedded dependent type. Compare the
machine graph up to native conversion with independently interpreted
material graphs. The result is a partial interpretation of actual
machine readings, not a model of every dependent judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.NativeSimpleFragment

open _root_.CategoryTheory Opposite
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId SingleBaseSTLC
open Presentation IntrinsicSTT TowerDTT
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased NativeResultTrinity
open ScopedComputation (Answers)
open Mettapedia.CategoryTheory.OccurrenceGraphs

universe u

variable {Γ Δ : List Ty} {A : Ty}

theorem heads : TypedEqualityEmbedding.HeadRules common.rules :=
  ⟨.legacyGround,fun _ => .sort _,fun _ _ => .sorts _ _⟩

abbrev ctx (Γ : List Ty) := FormationEmbedding.context heads Γ

def submit (t : Term Γ A) : Inputs (ctx Γ) where
  code := .returnValue (eraseTerm t)
  type := eraseTypeAt Γ.length A
  typed := .returnValue (FormationEmbedding.typed heads t)

theorem pure_image (t : Term Γ A) : NativeLambdaConservativity.Lambda (eraseTerm t) := by
  induction t with
  | var => exact .var _
  | app _ _ f x => exact .app f x
  | lam _ b => exact .lam b

theorem reflects (p q : Term Γ A) :
    Conv common.rules.headEq (eraseTerm p) (eraseTerm q) common.rules.computation ↔
      BetaConv p q :=
  (NativeLambdaConservativity.extension_iff HOLNativeRelatorCompatibility.opacity
    (pure_image p) (pure_image q)).trans
      (ConversionDecision.towerConv_iff_betaConv p q)

def entry (p : Term Γ A) : Answers.PairAt (ctx Γ) := (eraseTypeAt Γ.length A,eraseTerm p)

theorem collected (p : Term Γ A) :
    (Answers.collect handler false [] safe (submit p)).entries = [entry p] := by
  change [(eraseTypeAt Γ.length A,subst ids (eraseTerm p))] = [entry p]
  rw [subst_ids]
  rfl

def classes (p : Term Γ A) :=
  Answers.meaning (ctx Γ) (byExecution (submit p))

theorem executed (p : Term Γ A) :
    byExecution (submit p) = graph [entry p] := by
  rw [agrees,collected]

theorem record (p : Term Γ A) :
    ∃ cut, ∀ n ≥ cut, observed (submit p) n = [some (entry p)] := by
  obtain ⟨cut,h⟩ := settle (submit p)
  refine ⟨cut,fun n le => ?_⟩
  rw [h n le,collected]
  rfl

theorem covers_iff (p q : Term Γ A) :
    Answers.Covered (ctx Γ) (graph [entry p]) (graph [entry q]) ↔ BetaConv p q := by
  rw [← reflects]
  constructor
  · intro test
    obtain ⟨a,ha,rel⟩ := test 0 (entry p) rfl
    have same : a = entry q := (Option.some.inj (show some (entry q) = some a from ha)).symm
    rw [same] at rel
    exact rel.2
  · intro conv i a ha
    cases i with
    | zero =>
      have same : entry p = a := Option.some.inj (show some (entry p) = some a from ha)
      rw [← same]
      exact ⟨entry q,rfl,.refl _,conv⟩
    | succ i => simp [graph] at ha

theorem classes_iff (p q : Term Γ A) :
    classes p = classes q ↔ BetaConv p q := by
  have law := Answers.equality_iff NativeResultConversion.regular
    (Answers.collect handler false [] safe (submit p)) (Answers.collect handler false [] safe (submit q))
  rw [collected,collected,covers_iff,covers_iff] at law
  rw [classes,classes,executed,executed,law]
  exact ⟨And.left,fun h => ⟨h,.symm _ _ h⟩⟩

open FormationSensitiveContextual (QTerm)
open ScopedComputation (Admitted)

theorem submit_substitute (σ : Substitution Γ Δ) (p : Term Γ A) :
    Admitted.reindex (FormationEmbedding.map heads σ) (submit p) = submit (p.substitute σ) := by
  apply Admitted.ext
  · exact congrArg ScopedComputation.Code.returnValue (FormationEmbedding.square heads σ p).1.symm
  · exact eraseTypeAt_subst ..

def rebase (σ : Substitution Γ Δ) :=
  push (fun q => QTerm.reindex q (FormationEmbedding.map heads σ))

theorem classes_substitute (σ : Substitution Γ Δ) (p : Term Γ A) :
    rebase σ (classes p) = classes (p.substitute σ) := by
  have law : rebase σ (classes p) =
      Answers.meaning (ctx Δ) (byExecution
        (Admitted.reindex (FormationEmbedding.map heads σ) (submit p))) :=
    (NatTrans.naturality_apply NativeResultConversion.byRun (FormationEmbedding.map heads σ).op
      (submit p)).symm
  rw [law,submit_substitute]
  rfl

noncomputable section

open Mettapedia.Logic.HOL.Embedding
open MaterialIteration (Member Assignment Bases read decodeEnv emit agree)

variable (D : ZFSet.{u+1})

def pull (σ : Substitution Γ Δ) (ρ : Assignment D Δ) : Assignment D Γ :=
  ZFSetSimpleTypeInterpretation.substValuation (Const := fun _ => Empty)
    (Bases D) (fun c => nomatch c) (HOLComparison.substitution () σ) ρ

theorem pull_env (σ : Substitution Γ Δ) (ρ : Assignment D Δ) :
    decodeEnv D (pull D σ ρ) = substitutionEnvironment σ (decodeEnv D ρ) := by
  apply Environment.ext
  intro B i
  simp only [decodeEnv,pull,ZFSetSimpleTypeInterpretation.substValuation,
    HOLComparison.substitution_variable,substitutionEnvironment]
  exact agree D (σ i) ρ

theorem material_substitute (σ : Substitution Γ Δ) (p : Term Γ A) (ρ : Assignment D Δ) :
    emit D (p.substitute σ) ρ = emit D p (pull D σ ρ) := by
  apply (read D A).injective
  rw [agree,agree,pull_env,Term.denote_substitute]

theorem material_sound {p q : Term Γ A} (h : classes p = classes q)
    (ρ : Assignment D Γ) : emit D p ρ = emit D q ρ := by
  apply (read D A).injective
  rw [agree,agree]
  exact ((classes_iff _ _).mp h).denote _

/-- The subspace reached at the indicated simple type. -/
def Readings (Γ : List Ty) (A : Ty) := Set.range fun p : Term Γ A => classes p

def reading (p : Term Γ A) : Readings Γ A := ⟨classes p,p,rfl⟩

theorem onto : Function.Surjective (reading (Γ := Γ) (A := A)) := by
  rintro ⟨g,p,rfl⟩
  exact ⟨p,rfl⟩

theorem reading_iff (p q : Term Γ A) :
    reading p = reading q ↔ BetaConv p q := by
  rw [← classes_iff]
  exact ⟨fun h => congrArg Subtype.val h,fun e => Subtype.ext e⟩

def restrictTo (σ : Substitution Γ Δ) (r : Readings Γ A) : Readings Δ A :=
  ⟨rebase σ r.val,by
    obtain ⟨p,hp⟩ := r.property
    exact ⟨p.substitute σ, (classes_substitute σ p).symm.trans (congrArg (rebase σ) hp)⟩⟩

theorem restrict_reading (σ : Substitution Γ Δ) (p : Term Γ A) :
    restrictTo σ (reading p) = reading (p.substitute σ) :=
  Subtype.ext (classes_substitute σ p)

def interpret (r : Readings Γ A) (ρ : Assignment D Γ) : Member D A :=
  emit D r.property.choose ρ

theorem interpret_reading (p : Term Γ A) (ρ : Assignment D Γ) :
    interpret D (reading p) ρ = emit D p ρ :=
  material_sound D (reading p).property.choose_spec ρ

theorem interprets_uniquely :
    ∃! k : Readings Γ A → Assignment D Γ → Member D A,
      ∀ p : Term Γ A, ∀ ρ, k (reading p) ρ = emit D p ρ := by
  refine ⟨interpret D,interpret_reading D,?_⟩
  intro k h
  funext r ρ
  obtain ⟨p,rfl⟩ := onto r
  exact (h p ρ).trans (interpret_reading D p ρ).symm

theorem natural (σ : Substitution Γ Δ) (r : Readings Γ A) (ρ : Assignment D Δ) :
    interpret D (restrictTo σ r) ρ = interpret D r (pull D σ ρ) := by
  obtain ⟨p,rfl⟩ := onto r
  rw [restrict_reading,interpret_reading,interpret_reading,material_substitute]

theorem interpret_application {B : Ty} (p : Term Γ (.arr A B)) (a : Term Γ A)
    (ρ : Assignment D Γ) :
    interpret D (reading (.app p a)) ρ =
      ZFSetDependentProducts.graphValue (a := MaterialIteration.code D A)
        (b := fun _ => MaterialIteration.code D B) (interpret D (reading p) ρ)
        (interpret D (reading a) ρ) := by
  rw [interpret_reading,interpret_reading,interpret_reading]
  rfl

theorem eta_distinction :
    reading Iteration.identity ≠ reading (ProofByReflection.numeral 1) ∧
    ∀ D : ZFSet.{u+1}, interpret D (reading Iteration.identity) (MaterialIteration.vacant D) =
      interpret D (reading (ProofByReflection.numeral 1)) (MaterialIteration.vacant D) := by
  refine ⟨fun h => Iteration.intensional_boundary.2 ((reading_iff _ _).mp h),?_⟩
  intro B
  rw [interpret_reading,interpret_reading]
  apply (read B _).injective
  rw [agree,agree]
  rfl

end

end Mettapedia.Languages.MeTTa.PrimeComparisons.NativeSimpleFragment
