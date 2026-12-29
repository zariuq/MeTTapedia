module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleCoverage

/-!
# Recovering the inputs of conversion from the published schedule

Each active equation is either the quotient computation or one
of the generated family equations. Ordinary assumptions introduce
no bodies. A visible natural type locates precisely the declaration
which controls the printing of literals.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open CallerLevels (Registered Receives)
open ThreeFamilies (Symbol)
open Revision.Layout (Request)
open Revision.Core (Event result)
open Revision
open CanonicalFamilies (Group)
open MutualBranches (Graph canonical options)
open LeanDeclarations.Revised (Admits)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open CanonicalSchedule (Item)
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open NumeralHeader (named)
open MotiveReading (reindex)
open UnseenValues (head sameHead sameLevel atLevel headSays saying primitive)
open QuotientMembers (eqHead quotHead classHead liftHead indHead member constructorOf)
open ConstructorLookup (first)
open HeadLevels (spine)
open CodedDerivations
open JudgmentsWithProofs (exists_interpretation pageOf)

open DeclarationOrder (after)
open MixedArticleAgreement (publications)
open StandardInstallation (propRecord soundRecord choiceRecord)
open MixedAnswers (Imported)

open IndependentFamilies (Sequence)
open PrimitiveEquation (Row)

variable {xs : List Command} {large : Bool} {n : Name} {ci : ConstInfo} {df : Mettapedia.Languages.Lean.Spec.Equation}
    {U : Nat} {ls ms : List VLevel} {ys : List Event} {p : AxiomPolicy} {t : Theory}

theorem laws (valid : t.Valid) (run : Sequence p t ys) (active : (result t ys).equations df) :
    t.equations df ∨ (.quotient ∈ ys ∧ df = quotEqn) ∨ ∃ r, Event.family r ∈ ys ∧ df ∈ r.computations := by
  induction run with
  | empty => exact .inl active
  | @next t e es here rest ih =>
    rw [result,List.foldl_cons,Event.next_eq] at active
    rcases ih (here.step.preserves valid).2 active with early | ⟨hit,rfl⟩ | ⟨r,hit,used⟩
    · rcases (here.equations_iff valid).mp early with added | before
      · cases e with
        | constant | simultaneous => cases added
        | quotient => exact .inr (.inl ⟨List.mem_cons_self,List.mem_singleton.mp added⟩)
        | family r =>
          obtain ⟨pair,member,rfl⟩ := List.mem_map.mp added
          exact .inr (.inr ⟨r,List.mem_cons_self,Request.member member⟩)
      · exact .inl before
    · exact .inr (.inl ⟨.tail _ hit,rfl⟩)
    · exact .inr (.inr ⟨r,.tail _ hit,used⟩)

theorem natural_entry (large : Bool) (good : ordered [] xs = true)
    (visible : (finalTheory large xs).visible.lookup natName = some ci) :
    Entry.standard .natural ∈ published xs := by
  obtain ⟨e,used,member,label⟩ := lookup_source good large visible
  have map : owner (.inl .natural) ∈ exports e := by
    rw [← exported large .empty e]
    exact List.mem_map.mpr ⟨ci,member,label⟩
  have same := exclusive map
  cases e with
  | family => cases same
  | standard => cases same; exact used

theorem no_value (large : Bool) (good : ordered [] xs = true)
    (hit : (finalTheory large xs).visible.lookup n = some ci) : ci.deltaValue? = none := by
  obtain ⟨e,_,member,_⟩ := lookup_source good large hit
  exact (stationary large e member).2

variable {N : Type} [DecidableEq N] {f : Key → N}
    (M : Places N) (D : Index N) (one : Distinct f xs) (good : ordered [] xs = true)
include one good

theorem signature (large : Bool)
    (entry : IndependentWitnesses.Entry (finalTheory large xs) U .safe n ls ms ci) :
    Imported (after [] (article f large xs)) ((directory f large xs D).book.scope M U)
      (context N U) n ls ms (ci.type.instL ls) := by
  obtain ⟨e,used,member,rfl⟩ := lookup_source good large entry.seen
  exact provides M D one good (ordered_lines large one good) used member
    entry.left entry.right entry.arity entry.same

theorem numerals (large : Bool) (U : Nat)
    (visible : (finalTheory large xs).visible.lookup natName = some natInductInfo) :
    NumericImport.Family (after [] (article f large xs)) ((directory f large xs D).book.scope M U)
      (context N U) (named (f (.inl .natural))) := by
  have used := natural_entry large good visible
  exact natural_header M U (ordered_lines large one good) (listed large D [] one good used)
    (numbers f D large used)

theorem rows (large : Bool) (active : (finalTheory large xs).equations df)
    (wf : HeadDirectory.Good U ls) (size : ls.length = df.uvars) :
    (.quotient ∈ publications (actions large xs) ∧ df = quotEqn) ∨
      Row (after [] (article f large xs)) ((directory f large xs D).book.scope M U) (context N U) df ls := by
  rcases laws Theory.init ((reference large).mpr good).1 active with before | quotient | ⟨r,hit,rule⟩
  · obtain ⟨_,bad,_⟩ := before
    cases bad
  · exact .inl quotient
  exact .inr ((receives M D one good large hit).primitive rule wf size)

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
