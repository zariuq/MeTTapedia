module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorScope
public import Mettapedia.Languages.Lean.Spec.Versions.RecursiveLevels
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Looking up recursive calls after specializing the motive

The internal view of the family names maps a single universe vector. The permanent directory accepts every legal application. The two views agree on every occurrence in an active equation.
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

namespace RecursiveScope

open CodedDerivations (Places)
open Files (Names)
open Ordinary (params)
open Lean4Lean (VLevel)
open _root_.Lean (Name)
open Spec Expr Revision
open MotiveSpecialization (target arguments)
open PublicPage (Page)
open PublicPage.Page (owner)
open PublicAnswers (familyScope record equationScope)
open SignatureSupport (recursors)
open CanonicalRecursion (display)
open MotiveTemplate (template)
open RecursorScope (issued)
open RecursiveLevels (Uniform)

variable {v : Revision} {r : Layout.Request} {t : Revision.Theory} {N : Type} {M : Places N}
    {Ω : List (Ty H Empty)} {ns : List Name} {ls : List VLevel}
    {src dst : Scope (Names N) Ω}

noncomputable section

/-- The receiving scope is free to resolve a different application
of the very same recursive name differently. -/
structure Agrees (ns : List Name) (ls : List VLevel) (src dst : Scope (Names N) Ω) : Prop where
  locals : src.localAt = dst.localAt
  levels : src.universeAt = dst.universeAt
  constants : ∀ c us, (c ∈ ns → us = ls) → src.constantAt c us = dst.constantAt c us
  fields : src.recordAt = dst.recordAt
  literals : src.literalAt = dst.literalAt

theorem Agrees.push (same : Agrees ns ls src dst) : Agrees ns ls src.push dst.push where
  locals := by simp only [Scope.push,same.locals]
  levels := by simp only [Scope.push,same.levels]
  constants c us hit := by simp only [Scope.push,same.constants _ _ hit]
  fields := by simp only [Scope.push,same.fields]
  literals := by simp only [Scope.push,same.literals]

set_option smartUnfolding true in
theorem Agrees.write (same : Agrees ns ls src dst) {e : Expr} (uses : Uniform ns ls e) :
    src.write e = dst.write e := by
  induction e generalizing Ω with
  | bvar => rw [Scope.write,Scope.write,same.locals]
  | sort => rw [Scope.write,Scope.write,same.levels]
  | lit => rw [Scope.write,Scope.write,same.literals]
  | const c us => rw [Scope.write,Scope.write,same.constants c us uses]
  | proj _ _ _ ih => rw [Scope.write,Scope.write,same.fields,ih same uses]
  | app _ _ left right =>
    rw [Scope.write,Scope.write,left same uses.1,right same uses.2]
  | lam _ _ dom body | forallE _ _ dom body =>
    rw [Scope.write,Scope.write,dom same uses.1,body same.push uses.2]
  | letE _ _ _ dom val body =>
    rw [Scope.write,Scope.write,dom same uses.1,val same uses.2.1,body same.push uses.2.2]

def shape (v : Revision) (d : InductDecl) : InductDecl :=
  match v with
  | .v436 => display d
  | .v438 => template (display d)

variable (page : Page M t v r) (a : N) (u : VLevel)

def actual :=
  MotiveInstance.actual page.src (owner M r a) u (shape v r.d)

theorem entries (v : Revision) (d : InductDecl) :
    PublishedNames.entries (shape v d) = PublishedNames.entries d := by
  cases v
  · exact PublishedNames.displayed_entries d
  · exact PublishedNames.template d

theorem arity (v : Revision) (d : InductDecl) : (shape v d).uvars = d.uvars := by
  cases v <;> rfl

theorem large (active : page.policy.computes = true) :
    (shape v r.d).largeElim = page.policy.large := by
  cases v
  · exact CanonicalRecursion.elimination r.d
  · have used := MotivePolicy.nonempty page.input.shape
    exact (MotiveTemplate.abstracted _ used).trans (show page.policy.large = true from active).symm

theorem projection (active : page.policy.computes = true) :
    BlockNames.pull (shape v r.d) u = arguments r.d page.policy u := by
  rw [BlockNames.pull,arguments,large page active,arity]

theorem destination (active : page.policy.computes = true) :
    BlockNames.target (shape v r.d) u = target page.policy u := by
  rw [BlockNames.target,target,large page active]

theorem outside (c : Name) (free : c ∉ recursors r.d) :
    (actual page a u).constantAt c = (issued page a).constantAt c := by
  rw [← (RecursorScope.outside page a u).constants c free]
  funext us
  simp only [actual,familyScope,MotiveInstance.actual,MotiveInstance.choose,entries,PublishedNames.template]
  cases found : BlockNames.find c (PublishedNames.entries r.d) with
  | none => rfl
  | some role =>
    cases role with
    | member j => simp only [MotiveInstance.member,BlockEnvironment.denote,arity]; rfl
    | ctor j k => simp only [MotiveInstance.constructor,BlockEnvironment.denote,arity]; rfl
    | recursor j =>
      obtain ⟨inside,rfl⟩ := (PublishedNames.recursor_iff (RecursorScope.distinct page)).mp found
      exact (free (List.mem_map.mpr ⟨j,List.mem_range.mpr inside,rfl⟩)).elim

theorem at_call (active : page.policy.computes = true) {i : Nat} (inside : i < r.d.ntypes) :
    (actual page a u).constantAt (r.d.recNameOf i) (arguments r.d page.policy u) =
      (issued page a).constantAt (r.d.recNameOf i) (arguments r.d page.policy u) := by
  rw [RecursorScope.called page a u inside]
  simp only [actual,MotiveInstance.actual,MotiveInstance.choose,entries,
    PublishedNames.recursor_at (RecursorScope.distinct page) inside,MotiveInstance.recursor,
    projection page u active,destination page u active]
  rfl

theorem same (active : page.policy.computes = true) :
    Agrees (recursors r.d) (arguments r.d page.policy u) (actual page a u) (issued page a) where
  locals := rfl
  levels := rfl
  fields := rfl
  literals := rfl
  constants c us seen := by
    by_cases occurs : c ∈ recursors r.d
    · obtain rfl := seen occurs
      obtain ⟨i,inside,rfl⟩ := List.mem_map.mp occurs
      exact at_call page a u active (List.mem_range.mp inside)
    · rw [outside page a u c occurs]

theorem specialized {x : Expr} (active : page.policy.computes = true)
    (uses : Uniform (recursors r.d) (VLevel.params (page.policy.arity r.d)) x) :
    (equationScope page a u).write x =
      (issued page a).write (x.instL (arguments r.d page.policy u)) := by
  have shift := MotiveInstance.read page.src (owner M r a) u (shape v r.d) x
  rw [projection page u active] at shift
  have sameInputs := (same page a u active).write
    (RecursiveLevels.instantiate uses (MotiveSpecialization.count r.d page.policy u))
  cases v <;> exact shift.trans sameInputs

/-- The selected constructor position determines both sides and
the type of the equation. No domain is supplied by the caller. -/
theorem rendered {i : Nat} {s : ConstructorOrder.Slot}
    (args : ContainerParameters.Available r.d)
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (active : page.policy.computes = true)
    {out : EquationSteps.Equation (Names N) (params r.d.uvars)}
    (rendering : EquationRendering.Writes (equationScope page a u)
      (page.policy.equation (display r.d) i s.family s.ctor) out) :
    let eq := page.policy.equation (display r.d) i s.family s.ctor
    let ls := arguments r.d page.policy u
    (issued page a).write (eq.lhs.instL ls) = some out.left ∧
    (issued page a).write (eq.rhs.instL ls) = some out.right ∧
    (issued page a).write (eq.type.instL ls) = some out.type := by
  have found : (s.family,s.ctor) ∈ (display r.d).ctors :=
    List.mem_of_getElem? (ConstructorOrder.located here)
  have uses := RecursiveLevels.equation (RecursorScope.prepared page args)
    (CanonicalRecursion.scope page.input.header.scope) (DisplayedRecursor.canonical r.d)
    page.policy found i
  dsimp only at uses
  unfold recursors at uses
  rw [CanonicalRecursion.ntypes,CanonicalRecursion.recursor] at uses
  exact ⟨(specialized page a u active uses.1).symm.trans rendering.1,
    (specialized page a u active uses.2.1).symm.trans rendering.2.1,
    (specialized page a u active (RecursiveLevels.absent uses.2.2)).symm.trans rendering.2.2⟩

end

end RecursiveScope
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
