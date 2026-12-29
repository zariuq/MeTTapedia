module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackAgreement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FixedTarget
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading applications, fields, and quotient constants

Projection and quotient rules inspect the syntax of a typed
expression. In addition to the binder laws, they need to recover
the head of an application and to preserve the absence of a local
variable when a field is skipped.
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

open ProjectionInputs (project)
open FieldIndices.Scope (position)
open UnseenValues (const)

noncomputable section

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω}
    {P : Name → Prop} {owner : Name} {a b : TermAt N Ω} {x : Expr} {h : T (Names N) Ω head}

namespace ReadbackWalk

theorem project_word (active : P owner) (obj : Reads U P env a x) (i : Nat) :
    Reads U P env (project (env.recordAt owner).1 (env.recordAt owner).2 (position i) a) (.proj owner i x) :=
  ⟨obj.levels,⟨active,obj.names⟩,by rw [Scope.write,obj.word]; rfl⟩

end ReadbackWalk

namespace ReadbackApplications

theorem parts (slots : Slots env) (term : Reads U P env (appAt noSorts a b) x) :
    ∃ f y, x = .app f y ∧ Reads U P env a f ∧ Reads U P env b y := by
  cases ScopeReflection.render slots term.levels term.names term.word with
  | app =>
    obtain ⟨_,_,left,right,eq⟩ := ArithmeticContext.recover term.word
    cases eq
    exact ⟨_,_,rfl,⟨term.levels.1,term.names.1,left⟩,⟨term.levels.2,term.names.2,right⟩⟩

end ReadbackApplications

namespace ReadbackQuotient

theorem atHead (slots : Slots env) (term : Reads U P env (const h) x) :
    ∃ c ls, x = .const c ls ∧ P c ∧ (∀ l ∈ ls, l.WF U) ∧ env.constantAt c ls = h := by
  cases ScopeReflection.render slots term.levels term.names term.word with
  | name active wf eq => exact ⟨_,_,rfl,active,wf,eq⟩

end ReadbackQuotient

namespace ReadbackScope

class Structural (D : Reader N U P) : Prop where
  parts : ∀ {Ω} {env : Scope (Names N) Ω} {a b x},
    Slots env → D.term env (appAt noSorts a b) x →
    ∃ f y, x = .app f y ∧ D.term env a f ∧ D.term env b y
  atHead : ∀ {Ω} {env : Scope (Names N) Ω} {h x},
    Slots env → D.term env (const h) x →
    ∃ c ls, x = .const c ls ∧ P c ∧ (∀ l ∈ ls, l.WF U) ∧ FixedTarget.Form U env c ls h
  projectWord : ∀ {Ω} {env : Scope (Names N) Ω} {owner a x},
    P owner → D.term env a x → ∀ i,
    D.term env (project (env.recordAt owner).1 (env.recordAt owner).2 (position i) a) (.proj owner i x)
  skipped : ∀ {Ω} {env : Scope (Names N) Ω} {w x},
    D.term env.push w x → (∃ q, under q = w) → x.hasLooseBVar 0 = false

instance printed_structure (N : Type) (U : Nat) (P : Name → Prop) : Structural (printed N U P) where
  parts := ReadbackApplications.parts
  atHead := by
    intro Ω env h x slots read
    obtain ⟨c,ls,rfl,active,wf,eq⟩ := ReadbackQuotient.atHead slots read
    exact ⟨c,ls,rfl,active,wf,.exact eq⟩
  projectWord := ReadbackWalk.project_word
  skipped := fun term => (ScopeOccurrences.skipped_iff term.word).mp

end ReadbackScope

end
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
