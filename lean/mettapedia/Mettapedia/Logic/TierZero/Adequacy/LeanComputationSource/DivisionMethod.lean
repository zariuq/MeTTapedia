module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DivisionCycle
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DivisionEntry
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# From a repeated-subtraction judgment to division and remainder

The auxiliary induction hypothesis keeps the two return operations
open. Their actual instantiation at the consumer determines whether
the reference proof counts the iterations or keeps the final value.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open FamilyFormation
open FamilyFormation.WrittenOut (noSorts T)
open Articles (Judged)
open UnseenValues (expr head)
open GuardedPremises (Query Facts)
open Files (Names Issued)
open Ordinary (From)
open FieldIndices (Scope)
open SelectedSpine (TermAt)
open CoreReadback (Book)
open ValueWords (Word Route reading)
open ValueNumbers (Family)
open Spec (Expr LocalDecl Revision)
open Spec.NatLitArith (natE)
open Spec.Revision.RepeatedSubtraction (View)
open Arithmetic (Operation)
open DivisionWorker (Observe)
open LoopJudgments (takes)
open LoopTerms (openThree)
open NumeralHeader (named)
open CodedDerivations
open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace ValueOperations

noncomputable section

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {h : T (Names N) Ω head}
    {f : TermAt N Ω} {W K : TermAt N (expr :: Ω)}

def observation : View → Operation
  | .count => .div
  | .rest => .mod

def ComputesBy (R : Book N U) (other : Nat) (i : N)
    (hs : Facts Judged (Names N) Ω) (h : T (Names N) Ω head) (f : TermAt N Ω)
    (W K : TermAt N (expr :: Ω)) :=
  ∀ ⦃env : Scope (Names N) Ω⦄ ⦃Γ⦄,
    Route R.places other U R.names R.root env hs Γ → R.Context env hs Γ (reading R other) →
    ∀ ⦃v⦄, Observe R other env v W K →
      h = named i ∧ ∃ F, Word R.places other U R.names env f F ∧
        Algorithm R.theory U R.safety Γ (observation v) F

def Takes (R : Book N U) (other : Nat) (i : N) (q : Query Judged (Names N)) :=
  ∀ h f W K, q.conclusion = takes h f W K → ComputesBy R other i q.hypotheses h f W K

abbrev Repeated (R : Book N U) (other : Nat) (i : N) (q : Query Judged (Names N)) :=
  Evidence R other i q ∧ Takes R other i q

theorem takes_elsewhere (q : Query Judged (Names N))
    (different : q.conclusion.head.index ≠ .inl (judgment% "takes")) : Takes R other i q := by
  intro h f W K eq
  exact (different (by rw [eq];rfl)).elim

theorem takes_given {j : Articles.J (Names N) Ω} (mem : j ∈ hs) : Takes R other i ⟨Ω,hs,j⟩ := by
  intro h f W K eq env Γ path ctx
  cases ctx.locals _ mem <;> cases eq

theorem repeated (source : From (Issued R.old) ⟨Ω,hs,takes h f W K⟩)
    (law : ComputesBy R other i hs h f W K) :
    Repeated R other i ⟨Ω,hs,takes h f W K⟩ := by
  refine ⟨⟨⟨source,R.elsewhere _ (by nofun)⟩,unrelated _ (by nofun)⟩,?_⟩
  intro k g l r eq
  cases eq
  exact law

variable (ok : Family R i) (stable : Stable R) (C : GuardedPremises.Interpretation (Names N))

include ok stable in
theorem repetition :
    ∀ r ∈ part (found logicText) RepetitionReading.sites, r.Holds (Names N) C (Repeated R other i) := by
  have holds := LocalBinding.included RepetitionReading.read (by kernel_reflexivity) R.closed C
    RepetitionReading.clause List.mem_cons_self
  rw [Introductions.selected RepetitionReading.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (RepetitionReading.use hs σ θ).mpr
    fun ⟨header,test,sub,typed,outside,positive,bound,entry,finish,recursive,again⟩ => repeated ?_ ?_
  · exact (RepetitionReading.use hs σ θ).mp (holds _ _ _ hs)
      ⟨header.1.1.1,test.1.1.1,sub.1.1.1,typed.1.1.1,outside.1.1.1,positive.1.1.1,bound.1.1.1,
        entry.1.1.1,finish.1.1.1,recursive.1.1.1,again.1.1.1⟩
  intro env Γ path ctx v choice
  have display := ok.resolve path ctx.locals header.1.1.1
  obtain ⟨key,E,compare,check⟩ := resolve path ctx test.1
  obtain ⟨A,yes,no,ty,on,off,order⟩ := check.decision rfl
  obtain ⟨D,subtract,helper⟩ := methodAt path ctx .sub sub.1
  obtain ⟨G,P,Q,worker⟩ := DivisionWorker.worker ctx display (R.use typed.1.1 path ctx)
  obtain ⟨F,fn⟩ := DivisionWorker.wrapper ok stable path ctx display compare ty off order outside.1.1
  have law : ConditionalNumbers.Repetition R.theory U R.safety Γ v F G E D A yes no
      (fun a => P.inst a) (openThree 0 Q) := by
    refine ⟨stable.binary ok ctx F natE,order,helper.function ok.installed,?_,?_,?_,?_⟩
    · exact fun div arg valid =>
        DivisionWorker.outside ok stable path ctx display compare ty off choice fn outside.1.1 div arg valid
    · exact fun div arg valid =>
        DivisionWorker.enter ok stable path ctx display compare ty on worker fn
          positive.1.1 bound.1.1 entry.1.1 div arg valid
    · exact fun div arg prior count proof valid =>
        DivisionWorker.finish ok stable path ctx display compare ty off worker choice finish.1.1
          div arg prior count proof valid
    · exact fun div arg prior count proof valid =>
        DivisionWorker.again ok stable path ctx display compare ty on worker choice subtract
          recursive.1.1 again.1.1 div arg prior count proof valid
  refine ⟨key,F,fn,?_⟩
  cases v with
  | count => exact .division law
  | rest => exact .remainder law

include ok in
theorem division :
    ∀ r ∈ part (found logicText) LoopJudgments.sites, r.Holds (Names N) C (Repeated R other i) := by
  have holds := LocalBinding.included LoopJudgments.read (by kernel_reflexivity) R.closed C
  rw [Introductions.selected LoopJudgments.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · intro Ω σ θ hs
    refine (LoopJudgments.divide hs σ θ).mpr fun ⟨header,argument⟩ =>
      ⟨issued ?_ ?_,takes_elsewhere _ (by nofun)⟩
    · exact (LoopJudgments.divide hs σ θ).mp (holds _ List.mem_cons_self _ _ _ hs)
        ⟨header.1.1.1,argument.1.1.1⟩
    intro env Γ path ctx
    have display := ok.resolve path ctx.locals header.1.1.1
    obtain ⟨key,F,fn,alg⟩ := argument.2 _ _ _ _ rfl path ctx (.count display.zero display.succ)
    exact ⟨key,F,fn,.binary (o := .div) alg⟩
  · intro Ω σ θ hs
    refine (LoopJudgments.remain hs σ θ).mpr fun argument =>
      ⟨issued ?_ ?_,takes_elsewhere _ (by nofun)⟩
    · exact (LoopJudgments.remain hs σ θ).mp (holds _ (List.mem_cons_of_mem _ List.mem_cons_self) _ _ _ hs)
        argument.1.1.1
    intro env Γ path ctx
    obtain ⟨key,F,fn,alg⟩ := argument.2 _ _ _ _ rfl path ctx .rest
    exact ⟨key,F,fn,.binary (o := .mod) alg⟩

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
