module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerPublication
public import Mettapedia.Logic.WorldModel.SaturatedLedger
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationBudget

/-!
# An exact bounded implementation of the scoped ledger service

The bounded implementation saturates *only* its addition primitive.
The private multiset can differ from the reference state. We compare
the entire ordered list of branch addresses, native answers and intents,
including sequencing under binders, not internal representation equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerBudget

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeIndexedFamilies
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Presentation ScopedComputation NativeExamples
open SharedJudgmentFragment LedgerService
open Mettapedia.GSLT.Dynamics ContextualEffectHandlers IsolatedExecution

open Mettapedia.Logic.WorldModel SaturatedLedger
open Budget

variable {m n : ℕ}

def price : ServiceOp → ℕ
  | .inr .withdraw => 1
  | _ => 0

def compressed (B : ℕ) (s : ServiceState m) : ServiceState m := (s.1,clip B s.2)

def tracks (B b : ℕ) (s t : ServiceState m) := s.1 = t.1 ∧ Tracks B b s.2 t.2

def bounded (B : ℕ) : Worlds Tower.Head ServiceOp (ServiceState m) ℕ m
  | .inr .add, x, s, p => [⟨p,x,(s.1,SaturatedLedger.insert B x s.2),[]⟩]
  | op, x, s, p => servicePrimitive op x s p

def backend (B m : ℕ) : ImplementationStudy.Implementation Tower.Head ServiceOp (ServiceState m) ℕ m where
  primitive := bounded B
  handler
    | .inr .add, x =>
      .read fun s => .write (s.1,SaturatedLedger.insert B x s.2) (.pure x)
    | op, x => (serviceImplementation m).handler op x

theorem qualified (B m : ℕ) :
    (ImplementationStudy.specification common.rules serviceSignature).Satisfies (backend B m) := by
  intro requirement included
  have original := service_qualified_common m requirement included
  cases requirement with
  | exactWorlds =>
    intro op x s p
    cases op with
    | inl o => exact service_realizes m (.inl o) x s p
    | inr o => cases o <;> rfl
  | nativeResults =>
    intro Δ op x s p w ok typed appears
    cases op with
    | inl o => exact original Δ (.inl o) x s p w ok typed appears
    | inr o =>
      cases o with
      | add => rw [List.mem_singleton.mp appears]; exact typed
      | withdraw => exact original Δ (.inr .withdraw) x s p w ok typed appears
      | read => exact original Δ (.inr .read) x s p w ok typed appears

theorem decreases (B : ℕ) : Decreases (tracks (m := m) B) := by
  intro k b s t le h
  exact ⟨h.1,h.2.restrict le⟩

theorem one_step (B : ℕ) :
    Budget.Preserves price (tracks (m := m) B) servicePrimitive (bounded B) := by
  intro op x s t p b paid h
  rcases s with ⟨i,X⟩
  rcases t with ⟨j,Y⟩
  obtain ⟨rfl : i = j,h⟩ := h
  cases op with
  | inl o =>
    cases o <;> exact .cons ⟨rfl,rfl,rfl,rfl,h⟩ .nil
  | inr o =>
    cases o with
    | add => exact .cons ⟨rfl,rfl,rfl,rfl,h.add x⟩ .nil
    | withdraw => exact .cons ⟨rfl,rfl,rfl,rfl,h.withdraw x paid⟩ .nil
    | read =>
      refine .cons ⟨rfl,?_,rfl,rfl,h⟩ .nil
      change readAnswer X x = readAnswer Y x
      simp only [readAnswer,h.mem]

theorem simulation (B : ℕ) :
    Simulates price (tracks (m := m) B) servicePrimitive (bounded B) :=
  Budget.lift _ _ _ _ (decreases B) (one_step B)

variable (B : ℕ) (p : Code Tower.Head ServiceOp n) (σ : Sub Tower.Head n m)
    (s : ServiceState m) (path : BranchTrace)

theorem ordered (fits : charge price p ≤ B) :
    (p.worlds servicePrimitive σ s path).map Budget.record =
      (p.worlds (bounded B) σ (compressed B s) path).map Budget.record :=
  public_eq (simulation B p σ _ _ path B fits ⟨rfl,SaturatedLedger.init B s.2⟩)

theorem same_public (fits : charge price p ≤ B) (t : ServiceState m)
    (same : compressed B s = compressed B t) :
    (p.worlds servicePrimitive σ s path).map Budget.record =
      (p.worlds servicePrimitive σ t path).map Budget.record := by
  rw [ordered B p σ s path fits,ordered B p σ t path fits,same]

theorem complete {M N : Type} (fits : charge price p ≤ B)
    (c : Control (ServiceState m) (Tower.Tm m) ℕ M)
    (d : Control (ServiceState m) (Tower.Tm m) ℕ N)
    {u v : ℕ}
    (finishedC : (ScopedPublication.atCut (serviceImplementation m) σ p s path c u).search.frontier = [])
    (finishedD : (ScopedPublication.atCut (backend B m) σ p (compressed B s) path d v).search.frontier = []) :
    ((published (ScopedPublication.atCut (serviceImplementation m) σ p s path c u)).map Budget.record).Perm
      ((published (ScopedPublication.atCut (backend B m) σ p (compressed B s) path d v)).map Budget.record) := by
  have ref := (ScopedPublication.complete _ (service_qualified_common m) σ p s path c finishedC).map Budget.record
  have opt := (ScopedPublication.complete _ (qualified B m) σ p (compressed B s) path d finishedD).map Budget.record
  exact ref.trans ((List.Perm.of_eq (ordered B p σ s path fits)).trans opt.symm)

/-- The different controllers may publish at different times. This
    corollary compares only the answers released at completion. -/
theorem dependent {M N : Type} (bit : Bool) (ledger : Multiset (Tower.Tm 2))
    (c : LedgerPublication.Controller M) (d : LedgerPublication.Controller N)
    {u v : ℕ} (finishedC : 11 ≤ u)
    (finishedD : (ScopedPublication.atCut (backend 0 2) ids LedgerPublication.trial
      (compressed 0 (bit,ledger)) path d v).search.frontier = []) :
    ((published (LedgerPublication.checkpoint c (bit,ledger) path u)).map Budget.record).Perm
      ((published (ScopedPublication.atCut (backend 0 2) ids LedgerPublication.trial
        (compressed 0 (bit,ledger)) path d v)).map Budget.record) :=
  complete 0 _ ids _ path (by decide) c d
    ((LedgerPublication.coverage ..).mpr finishedC) finishedD

/-- At the exact cost, two additions and one withdrawal need two
    slots. A saturation at one slot would silently change the read. -/
theorem insufficient :
    charge price copyProgram = 1 ∧
    results servicePrimitive ids copyProgram (false,0) [] =
      results (bounded 1) ids copyProgram (false,0) [] ∧
    results servicePrimitive ids copyProgram (false,0) [] ≠
      results (bounded 0) ids copyProgram (false,0) [] := by
  decide

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerBudget
