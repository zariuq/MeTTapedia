module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleComparison

/-!
# Comparing a submitted library and its terminal question

The input scope is calculated from the list of public names. Both
sides check the entire preceding article, including earlier requests.
For an article of public graphs, equality, nonemptiness and choice,
the term comparison has no remaining hypotheses about typing.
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
open Revision
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open DeclarationOrder (after)
open Files (Names Issued)
open Ordinary (params context)
open FieldIndices (Scope)
open NameCoverage (Active)
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {a : N} {e : Entry} {g : Subject} {ci : ConstInfo} {U : Nat}
    {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {h : T (Names N) Ω head}

open ReadbackScope (Reads)
open SelectedSpine (TermAt Host)
open UnseenValues (convert)
open ContextualAnswer (Selected)
open CodedDerivations

variable {P : Name → Prop} {x y A : Expr} {w : TermAt N Ω} {F : Host N}

open Execution (Checks)

variable {ys : List Command}

def exportedNames (xs : List Command) (n : Name) := n ∈ (published xs).flatMap exports

theorem exported_names (large : Bool) (good : ordered [] xs = true) :
    exportedNames xs = Active (finalTheory large xs) := by
  funext n
  apply propext
  refine ⟨?_,mentioned large good⟩
  intro used
  obtain ⟨e,member,hit⟩ := List.mem_flatMap.mp used
  rw [← exported large .empty] at hit
  obtain ⟨ci,found,rfl⟩ := List.mem_map.mp hit
  exact ⟨ci,stored large good member found,allowed large e found⟩

theorem SpineConditions.without (large : Bool) (U : Nat)
    (numbers : Entry.standard .natural ∉ published xs)
    (quotient : Entry.standard .quotient ∉ published xs)
    (records : Entry.standard .equivalence ∉ published xs) : SpineConditions large xs U :=
  ⟨fun h => (numbers h).elim,fun h => (quotient h).elim,fun h => (records h).elim⟩

theorem SpineConditions.reorder (left : ordered [] xs = true) (right : ordered [] ys = true)
    (permuted : (published xs).Perm (published ys)) (first : SpineConditions large xs U) :
    SpineConditions large ys U := by
  obtain ⟨nat,quot,record⟩ := first
  rw [(same_outcome large left right permuted).1] at nat quot record
  exact ⟨fun h => nat (permuted.mem_iff.mpr h),fun h => quot (permuted.mem_iff.mpr h),
    fun h => record (permuted.mem_iff.mpr h)⟩

variable [DecidableEq N]

def Question (M : Places N) (D : Index N) (f : Key → N)
    (large : Bool) (xs : List Command) (U : Nat) (x y A : Expr) (F : Host N) :=
  let env := (directory f large xs D).book.scope M U
  ∃ a b w, Reads U (exportedNames xs) env a x ∧ Reads U (exportedNames xs) env b y ∧
    Reads U (exportedNames xs) env w A ∧
    Selected F (Issued (after [] (article f large xs))) ⟨params U,context N U,convert a b w⟩

variable (M : Places N) (D : Index N) (labels : Labels D f xs)
include labels

theorem question (large : Bool) (good : ordered [] xs = true)
    (coherent : SpineConditions large xs U) (x y A : Expr) (F : Host N) :
    Question M D f large xs U x y A F ↔
      Revision.Derives (finalTheory large xs) U .safe [] x y A := by
  rw [Question,exported_names large good]
  exact named_query M D labels good large (.start (fun _ => rfl)) (P := Active (finalTheory large xs))
    .initial coherent F

theorem submitted (large : Bool) (coherent : ordered [] xs = true → SpineConditions large xs U)
    (x y A : Expr) (F : Host N) :
    Checks F .open [] (article f large xs) ∧ Question M D f large xs U x y A F ↔
      Accepted .empty large xs ∧ Revision.Derives (finalTheory large xs) U .safe [] x y A := by
  rw [agreement M labels.distinct large F]
  exact and_congr_right fun accepted =>
    let good := (reference large).mp accepted
    question M D labels large good (coherent good) x y A F

theorem same_question {K : Type} [DecidableEq K] {g : Key → K}
    (L : Places K) (E : Index K) (assigned : Labels E g ys)
    (large : Bool) (left : ordered [] xs = true) (right : ordered [] ys = true)
    (permuted : (published xs).Perm (published ys)) (first : SpineConditions large xs U)
    (x y A : Expr) (F : Host N) (G : Host K) :
    Question M D f large xs U x y A F ↔ Question L E g large ys U x y A G := by
  have second := first.reorder left right permuted
  rw [question M D labels large left first,question L E assigned large right second,
    (same_outcome large left right permuted).1]

omit labels [DecidableEq N] in
theorem independent (large : Bool) (xs : List Command)
    (numbers : Entry.standard .natural ∉ published xs)
    (quotient : Entry.standard .quotient ∉ published xs)
    (records : Entry.standard .equivalence ∉ published xs)
    (U : Nat) (x y A : Expr) (F : Host (Alphabet xs)) :
    let M := Places.fin ((vocabulary xs).length + 1)
    Checks F .open [] (article (addressesOf xs) large xs) ∧
      Question M (alphabet_index xs) (addressesOf xs) large xs U x y A F ↔
      Accepted .empty large xs ∧ Revision.Derives (finalTheory large xs) U .safe [] x y A :=
  submitted _ _ (BranchSchedule.labels xs) large
    (fun _ => .without large U numbers quotient records) x y A F

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
