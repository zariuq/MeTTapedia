module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerRelabelling
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerPage

/-!
# Public families with no external expressions

An internal family can be installed under any address convention.
The line obtained in the receiver's dictionary is exactly the image
of the original line under the article operation on names.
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
open Mettapedia.OSLF.Binding (Var)
open FamilyFormation.WrittenOut
open Files (Names)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open MotiveReading (reindex)
open ReadbackSpecialization (Agrees)
open RecursorSubstitution (Map apply under_apply)
open UnseenValues (expr)
open ScopedConstructors (Owners liftOwners)
open Determined (Telescope)
open CodedDerivations (Places)
open Ordinary (params)
open HeadLevels (spine)
open UnseenValues (head level)
open LevelTransport (assignment)
open PublicDirectory (Book)
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.CanonicalRecursion (display)
open Spec.Revision.MotiveTemplate (template)
open PublicPage (Page)
open Ordinary (From context)
open Files (Issued)
open DeclarationOrder (Library)
open UnseenValues (headSays)
open InductiveAdmission (declaration)
open RecursorAdmission (marking)
open JudgmentsWithProofs (exists_interpretation)
open UnseenValues (forAll)
open Articles (scheme)

namespace CallerLevels

noncomputable section

open Change (transport)

structure InternalFamily (d : Spec.InductDecl) : Prop where
  plain : d.norig = d.ntypes
  parameters : ∀ p ∈ d.params, Internal p
  formers : ∀ ty ∈ d.types, Internal (Spec.ProductFormation.signature ty)
  constructors : ∀ p ∈ (display d).ctors, UsesConstructor {x | Internal x} p.2

variable {K N : Type} {Γ : List (Ty H Empty)} {M : Places K} {v : Spec.Revision}
    {r : Request} {t : Spec.Revision.Theory} {n : Nat}
    (f : K → N)

theorem bind_levels (n : Nat) (w : T (Names K) (List.replicate n level ++ Γ) scheme) :
    transport f (forAll n w) = forAll n (transport f w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forAll,forAll]
    exact ih _

theorem publish (w : T (Names K) (params n) scheme) :
    NameTransport.move f (LevelTransport.publish w) = LevelTransport.publish (transport f w) := by
  rw [Change.moved,LevelTransport.publish,LevelTransport.publish,bind_levels,Change.transport_rename]
  rfl

theorem mode_at (v : Spec.Revision) (a : Spec.Features) :
    transport f (EquationPermission.policy (Γ := Γ) v a) = EquationPermission.policy v a := by
  unfold EquationPermission.policy EquationPermission.kind
  cases v <;> cases a.k <;> cases a.large <;> cases a.impredicative <;> rfl

theorem flag_at (d : Spec.InductDecl) :
    transport f (marking (Γ := Γ) d) = marking d := by
  unfold marking
  split <;> rfl

variable (page : Page M t v r) (localOnly : InternalFamily r.d) (L : Places N) (D : Book N)
include localOnly

theorem relocated :
    NestedDeclaration.text (D.scope L r.d.uvars) r = some (transport f page.text) := by
  let src := BlockEnvironment.source r.d page.src
  let dst := BlockEnvironment.source r.d (D.scope L r.d.uvars)
  have change : LocalMap (Change.renameTo f (params r.d.uvars)) src dst := by
    refine ⟨fun _ => rfl,?_⟩
    intro l
    rw [Change.direct]
    change transport f (page.src.universeAt _) = LevelFacts.read L _ _
    rw [page.levels,level_at]
  have supply := change.carries (k := 0)
    (fun _ => iff_of_false (by nofun) (Nat.not_lt_zero _))
    (fun _ => iff_of_false (by nofun) (Nat.not_lt_zero _))
  have plain : (display r.d).norig = (display r.d).ntypes := by
    rw [CanonicalRecursion.norig,CanonicalRecursion.ntypes,localOnly.plain]
  rw [← Change.direct]
  exact parameters supply plain (CanonicalRecursion.ntypes r.d).symm
    localOnly.parameters localOnly.formers localOnly.constructors page.written

theorem relocate :
    ∃ other : Page L t v r, other.src = D.scope L r.d.uvars ∧
      other.line = NameTransport.move f page.line ∧ other.flags = page.flags := by
  let other : Page L t v r :=
    ⟨page.input,page.external,D.scope L _,rfl,transport f page.text,
      relocated f page localOnly L D,page.first,page.atFirst,page.flags,page.read⟩
  refine ⟨other,rfl,?_,rfl⟩
  rw [PublicPage.Page.line,PublicPage.Page.line,publish]
  apply congrArg LevelTransport.publish
  change _ = declaration (transport f (page.src.universeAt r.d.resultLevel))
    (transport f (EquationPermission.policy v page.flags)) (transport f (marking r.d)) (transport f page.text)
  rw [mode_at,flag_at,page.levels,level_at]
  rfl

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
