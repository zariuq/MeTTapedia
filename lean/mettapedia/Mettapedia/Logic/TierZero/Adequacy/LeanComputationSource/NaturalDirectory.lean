module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalEntries
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a natural recursor row below local declarations

A row is issued once, then used below the ambient telescope.
The open-context computation theorem forces any proposed answer
on the same slot and target level to have exactly the three
expressions of this issued row.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged)
open UnseenValues (expr level head)
open Mettapedia.Languages.Lean
open GuardedPremises (Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec Spec.Revision
open Spec.Revision.HistoryControls (largeNat)
open Files (Issued)
open FieldIndices (Scope)
open ThreeFamilies (Symbol Base)
open NaturalEquations (page library theory zeroSlot succSlot)
open Lean4Lean (VLevel)

open NumeralHeader (named)

namespace NaturalNames

noncomputable section

open Mettapedia.GSLT.LanguageDef
open NaturalPublication (mode)
open Elimination (block under)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}
    {D : ReadbackScope.Reader Symbol U (book U).names}

open ConstructorOrder (Slot)
open SpecializedOutput (ruleQuestion)
open ContainerInstance (shift)

variable {env : Scope Base Ω} {Γ : List LocalDecl} {u : VLevel}
    {s : Slot} {i : Nat}

open IssuedVocabulary (Stack Preserves)
open ReadbackScope (Reads)
open RecursorConclusions (demand)
open RecursorRanges (ruleGoal)

theorem interchange {k : Ty H Empty} (term : T Base Ω k) :
    reopenUnder expr (shift head term) = shift head (under term) := by
  simp only [reopenUnder,shift,under,weaken,rename_comp]
  rfl

theorem shifted (h : T Base Ω head) (m : T Base Ω level) (r : T Base Ω DeclaredFeatures.recTy)
    (b : T Base Ω block) (g : T Base Ω InductiveAdmission.goal) (x y t : T Base Ω expr) :
    (demand h m r b g x y t).weaken (S := Constructor.signature Terms Empty) [expr] =
      demand (under h) (under m) (under r) (under b) (under g) (under x) (under y) (under t) := by
  change RecursorConclusions.startAt noSorts (under h) (under m) (under r)
    (reopenUnder expr (shift head m)) (reopenUnder expr (shift head b))
    (under b) (under g) (under x) (under y) (under t) = _
  rw [interchange,interchange]

theorem shifted_question (env : Scope Base Ω) (u : VLevel) (s : Slot) (q : EquationSteps.Equation Base Ω) :
    (ruleQuestion (named 0) (env.universeAt u) natDecl contents s q).weaken
      (S := Constructor.signature Terms Empty) [expr] =
    ruleQuestion (named 0) (env.push.universeAt u) natDecl contents s
      ⟨under q.left,under q.right,under q.type⟩ := by
  refine (shifted (named 0) (env.universeAt u) (NumeralHeader.recursiveAt noSorts)
    contents (ruleGoal (named 0) s.family s.ordinal) q.left q.right q.type).trans ?_
  rw [RecursorRanges.move_rule]
  rfl

def Packet (U : Nat) (env : Scope Base Ω) (hs : Facts Judged Base Ω)
    (u : VLevel) (s : Slot) (df : Spec.Equation) :=
  ∃ out : EquationSteps.Equation Base Ω,
    From (Issued library) ⟨Ω,hs,ruleQuestion (named 0) (env.universeAt u) natDecl contents s out⟩ ∧
    Reads U active env out.left (df.lhs.instL [u]) ∧
    Reads U active env out.right (df.rhs.instL [u]) ∧
    Reads U active env out.type (df.type.instL [u])

theorem row_license (hit : (ConstructorOrder.table natDecl)[i]? = some s)
    (group : s.family = 0) :
    let df := EquationRegistration.row largeNat page.policy i s
    theory.equations df ∧ theory.RuleTyped df :=
  EquationRegistration.checked page NaturalEquations.release hit rfl
    (EquationRegistration.original page NaturalEquations.release rfl
      (by rw [group]; decide +kernel))

theorem packet (stack : Stack (vocabulary U) env hs)
    (hit : (ConstructorOrder.table natDecl)[i]? = some s)
    (group : s.family = 0) (wf : u.WF U) :
    Packet U env hs u s (EquationRegistration.row largeNat page.policy i s) := by
  obtain ⟨out,answer,writtenL,writtenR,writtenT⟩ := at_caller U u hit
  obtain ⟨left,right,ty⟩ := supported (ls := [u]) (row_license hit group).1 rfl
  have valid : ∀ l ∈ [u], l.WF U := List.forall_mem_singleton.mpr wf
  have scope {x : Expr} {w : T Base (params U) expr} (written : (vocabulary U).write x = some w) :
      x.ClosedN 0 :=
    (ScopedConstructors.write_iff (ConversionLibrary.width (OpenContributions.aligned (initial U))) _).mp
      (Option.isSome_iff_exists.mpr ⟨_,written⟩)
  induction stack with
  | start =>
    exact ⟨out,answer,⟨Expr.LevelWF.instL valid _,left.names,writtenL⟩,
      ⟨Expr.LevelWF.instL valid _,right.names,writtenR⟩,
      ⟨Expr.LevelWF.instL valid _,ty.names,writtenT⟩⟩
  | @push Δ env facts next _ keep ih =>
    obtain ⟨q,proof,first,second,third⟩ := ih
    refine ⟨⟨under q.left,under q.right,under q.type⟩,?_,?_,?_,?_⟩
    · have raised := Substitutive.more (MixedTransport.move library)
        (Substitutive.weaken (MixedTransport.move library) [expr] proof) (fun _ h => keep h)
      exact (congrArg (fun j => From (Issued library) ⟨expr :: Δ,next,j⟩)
        (shifted_question env u s q)).mp raised
    · simpa only [Expr.lift,(scope writtenL).liftN_eq (Nat.zero_le _)] using first.lift
    · simpa only [Expr.lift,(scope writtenR).liftN_eq (Nat.zero_le _)] using second.lift
    · simpa only [Expr.lift,(scope writtenT).liftN_eq (Nat.zero_le _)] using third.lift

theorem registered (ctx : (book U).Context env hs Γ D) (stack : Stack (vocabulary U) env hs)
    (hit : (ConstructorOrder.table natDecl)[i]? = some s)
    (group : s.family = 0) (wf : u.WF U) (out : EquationSteps.Equation Base Ω)
    (seen : From (Issued library) ⟨Ω,hs,ruleQuestion (named 0) (env.universeAt u) natDecl contents s out⟩) :
    ReadbackEntries.Registered (book U) env Γ out.left out.right out.type (EquationRegistration.row largeNat page.policy i s) [u] := by
  obtain ⟨actual,proof,l,r,t⟩ := packet stack hit group wf
  obtain rfl := determined ctx hit seen proof
  obtain ⟨authorized,typed⟩ := row_license hit group
  exact ⟨authorized,by nofun,typed.levels,List.forall_mem_singleton.mpr wf,rfl,l,r,.exact t⟩

theorem indices {j i m : Nat} (found : [2][j]? = some m) (lt : i < m) :
    j = 0 ∧ (i = 0 ∨ i = 1) := by
  cases j with
  | zero =>
    obtain rfl := Option.some.inj found
    exact ⟨rfl,by omega⟩
  | succ => simp at found

theorem plan (ctx : (book U).Context env hs Γ D) (stack : Stack (vocabulary U) env hs) :
    RecursorRanges.Plan (book U) env hs Γ (named 0) (mode .large) (NumeralHeader.recursiveAt noSorts)
      contents 1 [2] [2] where
  slots := slots
  bounds := bounds
  named j lt := by
    obtain rfl : j = 0 := by omega
    exact family_at U env
  constructorAt j i m found lt := by
    obtain ⟨rfl,rfl | rfl⟩ := indices found lt
    · exact zero_at U env
    · exact succ_at U env
  recursor j lt level wf _ := by
    obtain rfl : j = 0 := by simp at lt; exact lt
    exact elimination_at U env level wf
  row j i m found lt level wf x y t _ seen _ _ := by
    obtain ⟨rfl,rfl | rfl⟩ := indices found lt
    · exact ⟨_,_,registered (i := 0) (s := zeroSlot) ctx stack
        (by rw [NaturalEquations.table]; rfl) rfl wf ⟨x,y,t⟩ seen⟩
    · exact ⟨_,_,registered (i := 1) (s := succSlot) ctx stack
        (by rw [NaturalEquations.table]; rfl) rfl wf ⟨x,y,t⟩ seen⟩

theorem families [Preserves D] : MixedDirectory.Families (book U) D := by
  intro Ω env hs Γ h l e r B path ctx parent
  obtain ⟨rfl,eq⟩ := isolated parent
  cases eq
  exact (plan ctx (Preserves.stack (D := D) path)).family ctx

theorem directory [Preserves D] : MixedDirectory.Table (book U) D :=
  ⟨inferInstance,lines U,families,no_classes⟩

end
end NaturalNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
