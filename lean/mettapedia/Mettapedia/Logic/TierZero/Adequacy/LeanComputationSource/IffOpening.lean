module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleFields

/-!
# Opening the two parameters of the equivalence record

The two implications use the parameters in opposite orders. Their
result refers to the same family variable supplied by the receiver.
Both substitutions are carried through the native field binders.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open UnseenValues (expr level head sortAt convert prop const)
open Elimination (inside under)
open GuardedPremises (Facts)
open CodedDerivations (Places)
open JudgmentsWithProofs (exists_interpretation pageOf)
open LogicRange (Judged)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open OpenContributions (Extension aligned)
open MixedAnswers (Compared Imported Spelled)
open AppliedFamily (field appAt)
open QuotientMembers (member constructorOf)
open ConstructorLookup (first flag)
open _root_.Lean (Name)

namespace EquivalenceRecord

noncomputable section

open RecursorSubstitution (Map apply under_apply)
open Elimination (paramAt formerAt whereAt block)
open ConstructorLookup (seqTy marker ctor done stop)
open ContainerInstance (Consumes substitute underHead)
open Mettapedia.OSLF.Binding (extend inst_weaken)

variable {N : Type} {Γ Δ : List (Ty H Empty)}

def arrow (p q : T (Names N) Γ expr) := field p (under q)

def constructor (p q r : T (Names N) Γ expr) := arrow (arrow p q) (arrow (arrow q p) r)

def row (p q r : T (Names N) Γ expr) : T (Names N) Γ seqTy :=
  marker (flag true) (ctor (constructor p q r) (stop done))

def remaining (p q : T (Names N) Γ expr) : T (Names N) Γ block :=
  formerAt noSorts prop (whereAt noSorts (row (under p) (under q) (.var .zero)))

def second (p : T (Names N) Γ expr) : T (Names N) Γ block :=
  paramAt noSorts prop (remaining (under p) (.var .zero))

def pair (h : T (Names N) Γ head) (p q : T (Names N) Γ expr) :=
  appAt noSorts (appAt noSorts (const h) p) q

theorem arrow_apply (σ : Map (Names N) Γ Δ) (p q : T (Names N) Γ expr) :
    apply σ (arrow p q) = arrow (apply σ p) (apply σ q) :=
  congrArg (field (apply σ p)) (under_apply σ q)

theorem row_apply (σ : Map (Names N) Γ Δ) (p q r : T (Names N) Γ expr) :
    apply σ (row p q r) = row (apply σ p) (apply σ q) (apply σ r) := by
  change marker (flag true) (ctor (apply σ (constructor p q r)) (stop done)) = _
  simp only [constructor,arrow_apply]
  rfl

theorem remaining_apply (σ : Map (Names N) Γ Δ) (p q : T (Names N) Γ expr) :
    apply σ (remaining p q) = remaining (apply σ p) (apply σ q) := by
  change formerAt noSorts prop (whereAt noSorts (apply (RecursorSubstitution.push σ)
    (row (under p) (under q) (.var .zero)))) = _
  rw [row_apply,under_apply,under_apply]
  rfl

theorem second_apply (σ : Map (Names N) Γ Δ) (p : T (Names N) Γ expr) :
    apply σ (second p) = second (apply σ p) := by
  change paramAt noSorts prop (apply (RecursorSubstitution.push σ) (remaining (under p) (.var .zero))) = _
  rw [remaining_apply,under_apply]
  rfl

theorem supplied (p q : T (Names N) Γ expr) :
    Consumes (PropextAdmission.iffBlock (flag true)) [p,q] (remaining p q) := by
  refine ⟨prop,second (.var .zero),rfl,?_⟩
  change Consumes (apply (extend p) (second (.var .zero))) [q] _
  rw [second_apply]
  refine ⟨prop,remaining (under p) (.var .zero),rfl,?_⟩
  change apply (extend q) (remaining (under p) (.var .zero)) = _
  rw [remaining_apply]
  exact congrArg (fun x => remaining x q) (inst_weaken p q)

theorem opened (h : T (Names N) Γ head) (p q : T (Names N) Γ expr) :
    RecordOpening.Opens h (underHead [p,q]) first (remaining p q)
      (row p q (pair (member h first) p q)) := by
  apply RecordOpening.Opens.family
  rw [ContainerInstance.specializes]
  let r := pair (member h first) p q
  change RecordOpening.Opens _ _ _ (whereAt noSorts
    (apply (extend r) (row (under p) (under q) (.var .zero)))) _
  rw [row_apply,show apply (extend r) (under p) = p from inst_weaken p r,
    show apply (extend r) (under q) = q from inst_weaken q r]
  exact .finish

end
end EquivalenceRecord
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
