module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MajorDerivations
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Major premise selection in public and nested blocks

Public parameters do not change the ordinal. Passing a restored
member does not introduce a new family, and consulting one requires
the permission of its actual container.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace MajorSteps

open Elimination (under block paramAt formerAt whereAt)
open BlockFormation (nestedAt)
open UnseenValues (head headSays saysAt)
open InductiveAdmission (declaration declarationAt firstAt)
open ContainerInstance (beneath shift substitute)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos first following)
open CopiedConstructors (nextAt)


open MajorInputs (ask)
open MajorDerivations (recovers_iff Clear)
open FieldIndices.Scope (position)
open FormationSpine (Header wrap)
open HeaderScope (owners)
open Ordinary (context)
open Files (Names Issued)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ Δ : List (Ty H V)}
  {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

/-- The existence of a restored member does not suffice. The
instance must belong to an actual declaration whose mode grants
permission for equations. -/
def Licensed (A : ClosedJudgment Judged B → Prop)
    (hs : Facts Judged B Γ) (f : T B Γ expr) : Prop :=
  ∃ g k q d l e r y,
    From A ⟨Γ,hs,ContainerInstance.ask f g k q d⟩ ∧
    From A ⟨Γ,hs,headSays g (declaration l e r y)⟩ ∧
    From A ⟨Γ,hs,EquationPermission.ask e⟩

theorem fresh (quiet : ∀ a ∈ hs, Clear a) :
    ∀ a ∈ FamilyFormation.below expr hs, Clear a := by
  intro j hit
  obtain ⟨a,prior,rfl⟩ := List.mem_map.mp hit
  exact quiet a prior

theorem issued {N : Type} (old : DeclarationOrder.Library N) :
    ∀ a, Issued old a → Clear a := by
  rintro _ ⟨_,_,rfl⟩
  nofun

theorem levels (N : Type) (n : Nat) : ∀ a ∈ context N n, Clear a := by
  induction n with
  | zero => exact fun _ h => (List.not_mem_nil h).elim
  | succ n ih =>
    intro _ present
    rcases List.mem_cons.mp present with rfl | old
    · nofun
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp old
    exact ih a h

variable [DecidableEq V] (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean quiet

theorem parameter (a : T B Γ expr) (b : T B (expr :: Γ) block) (n : Nat) :
    From A ⟨Γ,hs,ask (paramAt noSorts a b) (position n)⟩ ↔
      From A ⟨expr :: Γ,FamilyFormation.below expr hs,ask b (position n)⟩ := by
  rw [recovers_iff clean quiet,← MethodContext.under_position]
  constructor
  · intro step
    cases step with
    | parameter _ _ _ hit => exact hit
  · exact .parameter _ _ _

theorem first_member (a : T B Γ expr) (b : T B (expr :: Γ) block) :
    From A ⟨Γ,hs,ask (formerAt noSorts a b) first⟩ :=
  (recovers_iff clean quiet _ _).mpr (.member a b)

theorem later_member (a : T B Γ expr) (b : T B (expr :: Γ) block) (n : Nat) :
    From A ⟨Γ,hs,ask (formerAt noSorts a b) (position (n+1))⟩ ↔
      From A ⟨expr :: Γ,FamilyFormation.below expr hs,ask b (position n)⟩ := by
  rw [position,recovers_iff clean quiet,← MethodContext.under_position]
  constructor
  · intro step
    cases step with
    | next _ _ _ hit => exact hit
  · exact .next _ _ _

theorem missing (c : T B Γ seqTy) (n : Nat) :
    ¬ From A ⟨Γ,hs,ask (whereAt noSorts c) (position n)⟩ := by
  rw [recovers_iff clean quiet]
  intro step
  cases step

theorem nested (f t : T B Γ expr) (b : T B (expr :: Γ) block) :
    From A ⟨Γ,hs,ask (nestedAt noSorts f t b) first⟩ ↔ Licensed A hs f := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | nested _ _ _ g k q d l e r y inst line enabled =>
      exact ⟨g,k,q,d,l,e,r,y,inst,line,enabled⟩
  · rintro ⟨g,k,q,d,l,e,r,y,inst,line,enabled⟩
    exact .nested _ _ _ g k q d l e r y inst line enabled

theorem past_nested (f t : T B Γ expr) (b : T B (expr :: Γ) block) (n : Nat) :
    From A ⟨Γ,hs,ask (nestedAt noSorts f t b) (position (n+1))⟩ ↔
      From A ⟨Γ,hs,ask (substitute b f) (position n)⟩ := by
  rw [position,recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | afterNested _ _ _ _ hit => exact hit
  · exact .afterNested _ _ _ _

theorem public_iff (p : Header B Γ Δ) (c : T B Δ seqTy) (n : Nat) :
    From A ⟨Γ,hs,ask (wrap p (whereAt noSorts c)) (position n)⟩ ↔ n < (owners p).length := by
  induction p generalizing n with
  | stop => exact iff_of_false (missing clean quiet c n) (Nat.not_lt_zero _)
  | parameter a p ih =>
    rw [wrap,owners,parameter clean quiet]
    exact ih (fresh quiet) c n
  | former a p ih =>
    rw [wrap,owners,List.length_cons]
    cases n with
    | zero => exact iff_of_true (first_member clean quiet _ _) (Nat.zero_lt_succ _)
    | succ n =>
      rw [later_member clean quiet,Nat.succ_lt_succ_iff]
      exact ih (fresh quiet) c n

end MajorSteps
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
