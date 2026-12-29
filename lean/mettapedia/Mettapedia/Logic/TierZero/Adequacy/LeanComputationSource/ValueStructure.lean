module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StructuralReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Dependency after interpreting digits

A raw digit term can contain extra variables. Its value has none.
Every use of an expression variable in the interpreted term survives
in the spelling. Thus a source binder known to be absent remains
absent after interpreting the digits.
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
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open SelectedSpine (Answer Host)
open CoreReadback (Book)
open MixedAnswers (Compared)

namespace ValueWords

noncomputable section

variable {N : Type} {M : Places N} {U other : Nat} {P : Name → Prop}

open ScopeOccurrences (Tracks uses)
open ParametricSource (ParameterTerms)

variable {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {x : Expr} {a : TermAt N Ω}
    {v : Var Ω expr} {k : Nat}

theorem Word.occurrences (word : Word M other U P env a x) (track : Tracks env v k) :
    uses x k ≤ ScopeOccurrences.count v a := by
  induction word generalizing k with
  | slot seen => exact le_of_eq (track.localAt _ _ seen).symm
  | sortLevel | name | numeric | text => exact Nat.zero_le _
  | app _ _ l r => exact Nat.add_le_add (l track) (r track)
  | abstraction _ _ l r | product _ _ l r => exact Nat.add_le_add (l track) (r track.push)
  | @shared _ _ a b c x y z _ _ _ l m r =>
    change uses x k + uses y k + uses z (k+1) ≤ ScopeOccurrences.count v b +
      (ScopeOccurrences.count v a + ScopeOccurrences.count (.succ v) c)
    rw [Nat.add_comm (uses x k),Nat.add_assoc]
    exact Nat.add_le_add (m track) (Nat.add_le_add (l track) (r track.push))
  | @fieldAt _ _ _ _ _ a j i b _ _ _ _ ih =>
    change _ ≤ ScopeOccurrences.count v a + (ScopeOccurrences.count v j +
      (ScopeOccurrences.count v i + ScopeOccurrences.count v b))
    exact (ih track).trans ((Nat.le_add_left _ _).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))

theorem Word.skipped {w : TermAt N (expr :: Ω)} (word : Word M other U P env.push w x)
    (absent : ∃ q, under q = w) : x.hasLooseBVar 0 = false := by
  have count := (exists_unweaken_iff (S := ParameterTerms Terms (Names N)) w).mp absent
  exact (ScopeOccurrences.absent x 0).mp
    (Nat.eq_zero_of_le_zero ((word.occurrences (ScopeOccurrences.newest env)).trans_eq count))

instance structural (M : Places N) (other U : Nat) (P : Name → Prop) :
    ReadbackScope.Structural (reader M other U P) where
  parts := by
    intro Ω env a b x slots read
    change Word M other U P env (appAt noSorts a b) x at read
    cases read with
    | app f y => exact ⟨_,_,rfl,f,y⟩
  atHead := by
    intro Ω env h x slots read
    change Word M other U P env (UnseenValues.const h) x at read
    cases read with
    | name active wf eq => exact ⟨_,_,rfl,active,wf,eq⟩
  projectWord := fun active word _ => Word.fieldAt active rfl rfl word
  skipped := Word.skipped

end
end ValueWords
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
