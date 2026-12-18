module

public import Mettapedia.CategoryTheory.ObservationTranslations
public import Mettapedia.Computability.ComputationalTrinity
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.TwoLedgerReadings

/-!
# An exact comparison of three observations of a ledger

The contexts order the number of withdrawals an experiment can use.
Each face records observations made at this and all smaller budgets.
The program observer keeps actual typed program replies, the logic
observer answers all allowed post-edit entailments, and the space
observer counts multiplicities up to the visible ceiling.

This is exact on realized records, not on all functions on natural
numbers, all source programs, or arbitrary judgment derivations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerTrinity

open _root_.CategoryTheory Opposite
open Mettapedia.CategoryTheory.ObservationPresheaf
open Mettapedia.Computability.ComputationalTrinity
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation ScopedComputation
open Mettapedia.Languages.MeTTa.PrimeCandidates SharedJudgmentFragment
open Mettapedia.TypeTheory Mettapedia.Logic.WorldModel Mettapedia.Logic.TheoryModel
open LedgerService LedgerBudget TypedLedgerMemory TwoLedgerReadings

open scoped Classical

variable {m : ℕ} (Δ : SharedJudgmentInterpretation.Context common m)

/-- The input type, well-formed environment, and cost are part of
    the admissibility test, not of the ledger's public answer. -/
structure Request (b : ℕ) where
  n : ℕ
  source : Tower.Ctx n
  result : Tower.Tm n
  code : Code Tower.Head ServiceOp n
  env : Sub Tower.Head n m
  typed : Judgment common.rules serviceSignature source code result
  subst : FormationSensitive.CtxMor common.rules source Δ.raw env
  fits : Budget.charge price code ≤ b

abbrev Script (b : ℕ) :=
  {l : List (LedgerWithdrawal.Edit BubbleCatalogueCapacity.Formula) //
    (∀ a ∈ l, a.Permitted (Set.range BubbleQuestionLedger.fact)) ∧ LedgerWithdrawal.withdrawals l ≤ b}

abbrev histories : Face ℕ := (Functor.const ℕᵒᵖ).obj Stock

abbrev Read (A : ℕ → Type) := (Mettapedia.CategoryTheory.ObservationPresheaf.forget ℕ).obj histories ⟶ A

variable {Δ} (a : Alphabet Δ)

def program : Read (fun b => Request Δ b → List (ConvertedLedgerMemory.Letter m)) :=
  fun _ => TypeCat.ofHom fun x p =>
    (p.code.worlds servicePrimitive p.env (state a x) []).map Budget.record

def logic : Read (fun b => Set (Script b)) :=
  fun _ => TypeCat.ofHom fun x =>
    {l | Entails BubbleWeakness.strictSat
      (CommitmentLedger.support (LedgerWithdrawal.run l.1 (BubbleQuestionLedger.ledger x)))
      BubbleCatalogueCapacity.question}

def space : Read (fun _ => ℕ → ℕ) :=
  fun b => TypeCat.ofHom (QuestionLedger.capped b)

variable (b : ℕ) (x y : Stock)

theorem program_iff :
    program a b x = program a b y ↔ Same Δ b (state a x) (state a y) := by
  constructor
  · intro eq n Γ A p σ ok good fits
    exact congrFun eq ⟨n,Γ,A,p,σ,ok,good,fits⟩
  intro same
  funext p
  exact same p.code p.env p.typed p.subst p.fits

theorem logic_iff : logic b x = logic b y ↔ logical b x y := by
  constructor
  · intro eq script ok fits
    exact Set.ext_iff.mp eq ⟨script,ok,fits⟩
  intro same
  ext s
  exact same s.val s.property.1 s.property.2

theorem kernelP : program a b x = program a b y ↔ space b x = space b y := by
  rw [program_iff,full,logical,BubbleQuestionLedger.sharp_cap]
  rfl

theorem kernelL : logic b x = logic b y ↔ space b x = space b y := by
  rw [logic_iff,logical,BubbleQuestionLedger.sharp_cap]
  rfl

theorem restriction {k : ℕ} (le : k ≤ b) (same : space b x = space b y) :
    space k x = space k y := by
  funext i
  have eq := congrFun same i
  change min (x.count i) (b+1) = min (y.count i) (b+1) at eq
  change min (x.count i) (k+1) = min (y.count i) (k+1)
  omega

section General

variable {A B : ℕ → Type} {p : Read A} {q : Read B}

theorem descends (same : ∀ i (x y : Stock), p i x = p i y → q i x = q i y) :
    Preserves p q (𝟙 histories) := by
  intro c x y eq
  obtain ⟨i⟩ := c
  apply (same_iff ..).mpr
  intro j u
  exact same j x y ((same_iff ..).mp eq j u)

theorem exact_at (axes : ∀ i (x y : Stock), p i x = p i y ↔ space i x = space i y) :
    (represent p).app (op b) x = (represent p).app (op b) y ↔ space b x = space b y := by
  rw [same_iff]
  constructor
  · intro test
    exact (axes ..).mp (test b (𝟙 _))
  intro e i u
  exact (axes i x y).mpr (restriction b x y (leOfHom u) e)

end General

theorem submits : Preserves (program a) logic (𝟙 histories) :=
  descends fun b x y h => (logic_iff ..).mpr ((full ..).mp ((program_iff a b x y).mp h))

theorem reads : Preserves logic space (𝟙 histories) :=
  descends fun _ _ _ => (kernelL ..).mp

theorem executes : Preserves (program a) space (𝟙 histories) :=
  descends fun _ _ _ => (kernelP a ..).mp

theorem reconstructs : Preserves logic (program a) (𝟙 histories) :=
  descends fun _ _ _ h => (kernelP a ..).mpr ((kernelL ..).mp h)

theorem declares : Preserves space logic (𝟙 histories) :=
  descends fun _ _ _ => (kernelL ..).mpr

noncomputable def comparison : Comparison ℕ where
  program := (records (program a)).toFunctor
  logic := (records logic).toFunctor
  space := (records space).toFunctor
  programToLogic := translate (submits a)
  logicToSpace := translate reads
  programToSpace := translate (executes a)
  coherence := coherent _ _ _

noncomputable def exactModel : Exact ℕ where
  program := (records (program a)).toFunctor
  logic := (records logic).toFunctor
  space := (records space).toFunctor
  programLogic := presentationIso (submits a) (reconstructs a)
  logicSpace := presentationIso reads declares

theorem exact_agrees :
    (exactModel a).programSpace.hom = (comparison a).programToSpace :=
  (comparison a).coherence

/-- Recover a spatial coordinate from actual program outputs alone,
    running only the admitted probes. -/
def request (i k : ℕ) (fits : k ≤ b) : Request Δ b :=
  ⟨2,NativeExamples.context,LedgerPublication.response,experiment k,submitted a i,
    experiment_typed k,submission a i,(charges k).le.trans fits⟩

def executableCount (out : Request Δ b → List (ConvertedLedgerMemory.Letter m)) (i : ℕ) :=
  ((Finset.range (b+1)).filter fun k =>
    if h : k ≤ b then (out (request a b i k h)).any
      (fun z => decide (z.2.1 = payload (submitted a i) true)) else false).card

/-- Recover the same coordinate from the extension of a single query
    under authorized logical edits, without invoking the program. -/
noncomputable def logicalCount (out : Set (Script b)) (i : ℕ) :=
  ((Finset.range (b+1)).filter fun k => ∃ s ∈ out,
    s.val = BubbleQuestionLedger.experiment i k).card

theorem computed (i : ℕ) :
    executableCount a b (program a b x) i = space b x i := by
  let t := min (x.count i) (b+1)
  change Finset.card _ = t
  rw [← Finset.card_range t]
  congr 1
  ext k
  rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
  by_cases le : k ≤ b
  · rw [dite_eq_left le]
    change (k < b+1 ∧ TwoLedgerReadings.selected a x i k = true) ↔ _
    rw [selected_iff]
    unfold t
    omega
  unfold t
  exact iff_of_false (fun h => le (by omega)) (by omega)

theorem entailed (i : ℕ) :
    logicalCount b (logic b x) i = space b x i := by
  let t := min (x.count i) (b+1)
  change Finset.card _ = t
  rw [← Finset.card_range t]
  congr 1
  ext k
  rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
  unfold t
  constructor
  · rintro ⟨le,⟨l,ok⟩,yes,eq⟩
    change l = _ at eq
    subst l
    have low := (BubbleQuestionLedger.experiment_iff x i k).mp yes
    omega
  intro small
  have fits : k ≤ b := by omega
  exact ⟨by omega,⟨_,BubbleQuestionLedger.can_probe i k,
    (BubbleQuestionLedger.experiment_cost i k).le.trans fits⟩,
    (BubbleQuestionLedger.experiment_iff x i k).mpr (by omega),rfl⟩

def present {A : ℕ → Type} (p : Read A) (b : ℕ)
    (u : (records p).toFunctor.obj (op b)) : A b := u.val b (𝟙 b)

theorem present_mk {A : ℕ → Type} (p : Read A) :
    present p b ((represent p).app (op b) x) = p b x :=
  at_identity p b x

/-- Identify the independent direct arrow of the comparison at
    every spatial coordinate, not just up to some choice of isomorphism. -/
theorem direct_readback (z : (comparison a).program.obj (op b)) (i : ℕ) :
    present space b ((comparison a).programToSpace.app (op b) z) i =
      executableCount a b (present (program a) b z) i := by
  obtain ⟨x,rfl⟩ := onto (program a) (op b) z
  change present space b ((translate (executes a)).app _ _) i = _
  rw [translated,present_mk]
  exact (computed a b x i).symm.trans
    (congrArg (fun z => executableCount a b z i) (present_mk b x (program a)).symm)

theorem logical_readback (z : (records logic).toFunctor.obj (op b)) (i : ℕ) :
    present space b ((translate reads).app (op b) z) i =
      logicalCount b (present logic b z) i := by
  obtain ⟨x,rfl⟩ := onto logic (op b) z
  rw [translated,present_mk]
  exact (entailed b x i).symm.trans
    (congrArg (fun z => logicalCount b z i) (present_mk b x logic).symm)

theorem represented_program :
    (represent (program a)).app (op b) x = (represent (program a)).app (op b) y ↔
      QuestionLedger.capped b x = QuestionLedger.capped b y :=
  exact_at b x y (kernelP a)

theorem represented_logic :
    (represent logic).app (op b) x = (represent logic).app (op b) y ↔
      QuestionLedger.capped b x = QuestionLedger.capped b y :=
  exact_at b x y kernelL

theorem represented_space :
    (represent space).app (op b) x = (represent space).app (op b) y ↔
      QuestionLedger.capped b x = QuestionLedger.capped b y :=
  exact_at b x y (fun _ _ _ => Iff.rfl)

/-- Every fixed horizon hides a genuine distinction that becomes
    visible at the next one. This is about the original stocks, not
    about the comparison of their realized records at one horizon. -/
theorem next_stage (i : ℕ) :
    let l := Multiset.replicate (b+1) i
    let r := Multiset.replicate (b+2) i
    (represent (program a)).app (op b) l = (represent (program a)).app (op b) r ∧
    (represent (program a)).app (op (b+1)) l ≠ (represent (program a)).app (op (b+1)) r := by
  dsimp only
  rw [represented_program,ne_eq,represented_program]
  constructor
  · funext j
    rw [QuestionLedger.capped,QuestionLedger.capped,Multiset.count_replicate,Multiset.count_replicate]
    split <;> omega
  intro eq
  have cmp := congrFun eq i
  simp only [QuestionLedger.capped,Multiset.count_replicate_self] at cmp
  omega

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerTrinity
