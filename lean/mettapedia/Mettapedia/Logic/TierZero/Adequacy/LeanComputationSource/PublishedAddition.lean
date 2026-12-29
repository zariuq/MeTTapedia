module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DefinitionLink
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalSignature
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Publishing addition under a fresh name

A sealed source article introduces the natural numbers and the definition in that order. The comparison at its public name follows from the actual body and the same two argument judgments under both interpretations.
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
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace PublishedAddition

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert const saying defined headSays)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open MixedAnswers (Compared Spelled Aligned)
open Spec Spec.Revision
open Spec.Revision.HistoryControls (admitted largeNat)
open NaturalPublication (line header family oneLevel mode)
open ThreeFamilies (Symbol M Base Host)
open Spec.NatLitArith (litE natE zeroE succE succC)
open Spec.CheckControls (motive succMinor tNat tZ tS)
open NaturalEquations (page release scope library theory zeroSlot succSlot)
open IndependentWitnesses (Piece)
open NaturalMembers (Proof aligned closed)
open OpenContributions (Extension)
open Elimination (inside)
open Lean4Lean (VLevel)

open Spec.NatLitArith (binTy)
open Spec.CheckControls (addVal)
open Spec.Revision.LiteralFunctions (apply₂ call)
open NaturalRecursion

open NaturalSignature (write_statement write_value statement lineAt)
open _root_.Lean (Name)

noncomputable section

/-- Distinct names on the two sides. No name in this request may
have determined either the submitted body or its type. -/
structure Fresh (i : Symbol) (c : Name) : Prop where
  slot : i ∉ library.map Prod.fst
  absent : theory.env.lookup c = none
  ordinary : isQuotFamily c = false
  domain : natE.mentions [c] = false
  body : addVal.mentions [c] = false

variable {i : Symbol} {c : Name}

abbrev file (i : Symbol) := DefinitionLink.add library i statement NaturalSignature.value
abbrev destination (i : Symbol) (c : Name) := DefinitionLink.bind scope c i
abbrev resultOf (c : Name) := DefinitionLink.later theory c (binTy natE) addVal
abbrev published (F : Host) (i : Symbol) :=
  Execution.Checks F .sealed [] [.publish 0 (line .large),.publish i lineAt]

theorem issue (F : Host) (new : Fresh i c) :
    published F i ∧ History .standard (resultOf c) ∧
    Piece M (file i) (resultOf c) 0 .safe (destination i c) [] [] (.const c []) addVal (binTy natE) := by
  have clean : (binTy natE).mentions [c] = false := by
    change (natE.mentions [c] || (natE.mentions [c] || natE.mentions [c])) = false
    rw [new.domain]
    rfl
  obtain ⟨step,history,body⟩ := DefinitionLink.publish (NaturalSignature.request F)
    write_statement write_value NaturalMembers.ordered new.slot new.absent new.ordinary clean new.body
    (HistoryControls.first HistoryControls.natural.1) .sealed (NaturalSignature.ready .sealed)
  have tail := step F
  rw [NaturalEquations.same_library] at tail
  have start := NaturalPublication.publishes .large F 0
  cases start with
  | publish fresh ready task _ _ =>
    exact ⟨.publish fresh ready task (.same _) tail,history,body⟩

theorem numeral (new : Fresh i c) (k : Nat) :
    Compared (file i) (destination i c) [] (litE k) (litE k) natE ∧
    Revision.Derives (resultOf c) 0 .safe [] (litE k) (litE k) natE := by
  obtain ⟨opened,typed⟩ := NaturalSession.both (U := 0) (s := .safe) (Γ := []) M
    aligned.locals NaturalAddition.numerals NumericOwner.large_installed k
  exact DefinitionLink.transfer i statement NaturalSignature.value new.absent new.domain
    (MixedTransport.transitive opened (MixedTransport.symmetric opened)) (.trans typed (.symm typed))

theorem reuse (new : Fresh i c) (m n : Nat)
    (source : Compared library scope [] (call addVal m n) (litE (m+n)) natE)
    (target : Revision.Derives theory 0 .safe [] (call addVal m n) (litE (m+n)) natE) :
    Compared (file i) (destination i c) [] (call addVal m n) (litE (m+n)) natE ∧
    Revision.Derives (resultOf c) 0 .safe [] (call addVal m n) (litE (m+n)) natE := by
  refine DefinitionLink.transfer i statement NaturalSignature.value new.absent ?_ source target
  change ((((addVal.mentions [c] || false) || false) || false) || natE.mentions [c]) = false
  rw [new.body,new.domain]
  rfl

/-- Arithmetic on the new name is obtained by unfolding, with no
appeal to how the name is spelled and no preassigned arithmetic
interpretation of a constant. -/
theorem sum (F : Host) (new : Fresh i c) {m n r : Nat} (digits : NaturalAddition.proposed m n r) :
    r = m+n ∧ published F i ∧ History .standard (resultOf c) ∧
    Compared (file i) (destination i c) [] (call (.const c []) m n) (litE r) natE ∧
    Revision.Derives (resultOf c) 0 .safe [] (call (.const c []) m n) (litE r) natE := by
  obtain ⟨rfl,page,checked⟩ := NaturalAddition.compute F digits
  obtain ⟨sent,proof,head⟩ := issue F new
  obtain ⟨equal,delta⟩ := head.assemble (.start (n := 0) (base := destination i c) (fun _ => rfl))
  obtain ⟨left,x⟩ := numeral new m
  obtain ⟨right,y⟩ := numeral new n
  obtain ⟨body,total⟩ := reuse new m n page checked
  exact ⟨rfl,sent,proof,MixedTransport.transitive ((equal.app left).app right) body,
    .trans (.appDF (.appDF delta x) y) total⟩

theorem checked (F : Host) (new : Fresh i c) (m n : Nat) :
    published F i ∧
    Spelled (destination i c) (call (.const c []) m n) (litE (m+n)) natE
      (fun a b T => ContextualAnswer.Selected F (Issued (file i)) ⟨[],[],convert a b T⟩) ∧
    TypedDefEq true (resultOf c).guard (resultOf c).visible (resultOf c).equations 0 .safe []
      (call (.const c []) m n) (litE (m+n)) natE := by
  obtain ⟨_,sent,history,selected,typed⟩ := sum F new ((NaturalAddition.digits m n (m+n)).mpr rfl)
  exact ⟨sent,selected.receive M F,history.typed typed⟩

theorem occupied (c : Name) : ¬ Fresh 0 c := fun p =>
  p.slot (List.mem_map_of_mem NaturalMembers.present)

theorem reserved (i : Symbol) : ¬ Fresh i quotName := fun p =>
  Bool.false_ne_true (p.ordinary.symm.trans (by rw [Check.isQuotFamily_eq]; decide +kernel))

theorem usual : Fresh 1 `Nat.add := by
  constructor
  · rw [NaturalEquations.same_library]
    decide +kernel
  · change (largeNat.records.foldl Env.extend Env.empty).lookup `Nat.add = none
    rw [← Check.extendN_eq]
    rfl
  · rw [Check.isQuotFamily_eq]
    decide +kernel
  all_goals decide +kernel

theorem renamed : Fresh 4 `otherPlus := by
  constructor
  · rw [NaturalEquations.same_library]
    decide +kernel
  · change (largeNat.records.foldl Env.extend Env.empty).lookup `otherPlus = none
    rw [← Check.extendN_eq]
    rfl
  · rw [Check.isQuotFamily_eq]
    decide +kernel
  all_goals decide +kernel

end

end PublishedAddition
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
