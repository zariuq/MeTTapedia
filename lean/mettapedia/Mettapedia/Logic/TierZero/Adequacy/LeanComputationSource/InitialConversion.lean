module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackAgreement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackDependencies
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The two directions before the first declaration

The ambient logic remains the full checker. Its rules for primitive
features cannot be used without the corresponding declarations. An
arbitrary number of universe and term binders is allowed, as are
local definitions. The user of the theorem need not supply a proof
of a comparison in any weaker fragment.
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

namespace InitialConversion

noncomputable section

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {M : Places N} {P : Name → Prop}
    {root : Scope (Names N) (params U)} {x y A : Expr} {a b w : TermAt N Ω}

def book (M : Places N) (P : Name → Prop) (s : DefinitionSafety)
    (root : Scope (Names N) (params U)) : Book N U :=
  ⟨M,P,.empty,s,root,[],.scoped⟩

variable (s : DefinitionSafety) (lv : root.universeAt = LevelFacts.read M U)

include lv in
theorem entries : ConversionLibrary.Entries M [] .empty U s root where
  levels := lv
  signatures := by intro _ _ _ _ e; cases e.seen
  bodies := by intro _ _ _ _ e; cases e.seen
  equations := by rintro _ _ ⟨_,bad,_⟩; cases bad
  numbers := by intro h; cases h
  earlier := by intro h; cases h

theorem records : ProjectionLibrary.Covers M [] .empty U s root :=
  ProjectionLibrary.disabled (fun _ => ⟨rfl,rfl⟩)

variable (distinct : Separates U P P root root) (path : Extension root env hs Γ)
    (scope : ∀ d ∈ Γ, LocalDecl.LevelWF U d) (names : Spec.ContextNamesIn P Γ)

section

include lv distinct path scope names

theorem raw :
    From (Issued []) ⟨Ω,hs,convert a b w⟩ ↔
      ReadbackTerms.Pair U P .empty s env Γ a b w := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  let R := book M P s root
  exact ReadbackAgreement.raw R C (entries s lv) (records s)
    (ReadbackGuards.initial R C rfl) path
    ⟨ReadbackAgreement.telescope lv distinct path scope names,.external rfl scope names,.plain path⟩

theorem any_host (F : Host N) :
    ContextualAnswer.Selected F (Issued []) ⟨Ω,hs,convert a b w⟩ ↔
      ReadbackTerms.Pair U P .empty s env Γ a b w :=
  (ContextualAssumptions.comparison M _ _ _ (Files.declaresOnce M (by simp))
    (OpenContributions.aligned path).locals F).trans (raw s lv distinct path scope names)

theorem expressions (wx : x.LevelWF U) (wy : y.LevelWF U) (wa : A.LevelWF U)
    (nx : x.NamesIn P) (ny : y.NamesIn P) (na : A.NamesIn P) :
    Compared [] env hs x y A ↔ Revision.Derives .empty U s Γ x y A := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  let R := book M P s root
  exact ReadbackAgreement.expressions R C (entries s lv) (records s)
    (ReadbackGuards.initial R C rfl) path
    ⟨ReadbackAgreement.telescope lv distinct path scope names,.external rfl scope names,.plain path⟩
    wx wy wa nx ny na

end

def noNames (_ : Name) : Prop := False

theorem separate (D : PublicDirectory.Book N) (M : Places N) (U : Nat) :
    Separates U noNames noNames (D.scope M U) (D.scope M U) := by
  have shared : PublicDirectory.Shared noNames noNames D D :=
    ⟨fun _ _ _ h => h.elim,fun _ _ _ h => h.elim,fun _ _ h => h.elim⟩
  exact shared.separates _ _

/-- At the root, there are no conditions on the source terms or on
which names the chosen directory may otherwise identify. -/
theorem first (D : PublicDirectory.Book N) (M : Places N) (U : Nat)
    {a b w : TermAt N (params U)} (F : Host N) :
    ContextualAnswer.Selected F (Issued []) ⟨params U,context N U,convert a b w⟩ ↔
      ReadbackTerms.Pair U noNames .empty s (D.scope M U) [] a b w :=
  any_host s rfl (separate D M U) (.start (fun _ => rfl)) (by simp) trivial F

theorem no_constant (D : PublicDirectory.Book N) (M : Places N) (U : Nat)
    (h : T (Names N) (params U) head) (b w : TermAt N (params U)) (F : Host N) :
    ¬ ContextualAnswer.Selected F (Issued [])
      ⟨params U,context N U,convert (UnseenValues.const h) b w⟩ := by
  intro answer
  obtain ⟨_,_,_,left,_⟩ := (first .safe D M U F).mp answer
  cases ScopeReflection.render (separate D M U).left left.levels left.names left.word with
  | name bad => exact bad

def sortOne : Expr := .sort (.succ .zero)
def sharing : Expr := .letE sortOne (.bvar 0) (.bvar 0)
def applied : Expr := .app (.lam sortOne sharing) (.sort .zero)

/-- Substitution passes through a local definition before the
corresponding value can be read back. -/
theorem beta_zeta (U : Nat) :
    Revision.Derives .empty U s [] applied (.sort .zero) sortOne := by
  have localType : Revision.Derives .empty U s [.cdecl sortOne] (.bvar 0) (.bvar 0) sortOne :=
    .bvar (.zeroC (ty := sortOne))
  have inner : Revision.Derives .empty U s [.cdecl sortOne] sharing (.bvar 0) sortOne :=
    .zeta (b := .bvar 0) (B := sortOne) localType (.bvar .zeroL)
  have arg : Revision.Derives .empty U s [] (.sort .zero) (.sort .zero) sortOne :=
    .sortDF trivial trivial rfl
  have beta := Revision.Derives.beta (.trans inner (.symm inner)) arg
  exact .trans beta (.zeta (b := .bvar 0) (B := sortOne) arg (.bvar .zeroL))

theorem shared_answer (D : PublicDirectory.Book N) (M : Places N) (U : Nat) :
    Compared [] (D.scope M U) (context N U) applied (.sort .zero) sortOne :=
  (expressions (x := applied) (y := .sort .zero) (A := sortOne) .safe rfl (separate D M U) (.start (fun _ => rfl)) (by simp) trivial
    (by exact ⟨⟨trivial,trivial,trivial,trivial⟩,trivial⟩) trivial trivial
    (by exact ⟨⟨trivial,trivial,trivial,trivial⟩,trivial⟩) trivial trivial).mpr (beta_zeta .safe U)

end
end InitialConversion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
