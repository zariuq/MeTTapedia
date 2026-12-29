module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerComparison
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionSpecialization

/-!
# Importing recursor applications at unrelated universe vectors

The left and right calls may use different expressions for
extensionally equal levels. A direct constructor display identifies
the advertised signature literally. For a converted display, ordinary
level-renaming permission or stability of all active projections
suffices to transport the typed comparison of the two signatures.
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
open JudgmentsWithProofs (exists_interpretation pageOf)
open FieldIndices.Scope (position)
open SpecializedOutput (typeQuestion ruleQuestion)
open UnseenValues (primitive saying convert)
open Spec
open ConstructorOrder (Slot)
open IssuedDirectory (arguments)
open CodedDerivations
open IndependentWitnesses (Entry Piece)
open MixedAnswers (Imported)
open RecursorApplication (Installed)
open DisplayedRecursor (CanUse)
open ProjectionUniverses (Stable)

namespace CallerLevels

noncomputable section

variable {N : Type} {M : Places N} {v : Spec.Revision} {r : Request} {t : Spec.Revision.Theory}
    {U : Nat} {us : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r}
    {xs ys : List VLevel} {j : Nat} {later : Revision.Theory}

variable (known : Registered D a r.d page.policy) (plain : r.d.norig = r.d.ntypes)
    (source : page.src = D.scope M r.d.uvars) (present : (a,page.line) ∈ old)
    (inside : j < r.d.ntypes) (left : HeadDirectory.Good U xs) (right : HeadDirectory.Good U ys)
    (count : xs.length = page.policy.arity r.d) (same : List.Forall₂ (· ≈ ·) xs ys)
include known plain source present inside left right count same

theorem supplied :
    Imported old (D.scope M U) (context N U) (r.d.recNameOf j) xs ys
      ((page.policy.signature (display r.d) j).instL xs) := by
  let single := [(a,page.line)]
  have there : (a,page.line) ∈ single := List.mem_cons_self
  have ordered : (single.map Prod.fst).Nodup := by simp [single]
  have keep : ∀ e ∈ single, e ∈ old := by simpa [single]
  have comparison := (compare_iff known inside single left right count
    (same.length_eq.symm.trans count)).mpr ⟨List.mem_map_of_mem there,same⟩
  obtain ⟨us,m,rfl,size,wf,valid⟩ := decode left count
  obtain ⟨ty,⟨written,said⟩,_⟩ := signature known size plain source there wf valid inside
  exact ⟨ty,primitive,written,MixedAnswers.observe M ordered keep said,
    MixedAnswers.observe M ordered keep comparison⟩

theorem imported (direct : DisplayedRecursor.Canonical r.d) :
    Imported old (D.scope M U) (context N U) (r.d.recNameOf j) xs ys
      ((page.policy.record r.d r.isUnsafe j).type.instL xs) := by
  have received := supplied known plain source present inside left right count same
  rw [DisplayedRecursor.fixed direct] at received
  exact received

omit known plain source present in
theorem entry (stage : Installed later r page.policy) :
    Entry later U r.safety (r.d.recNameOf j) xs ys (page.policy.record r.d r.isUnsafe j) := by
  have safe : constAllowed r.safety (page.policy.record r.d r.isUnsafe j) := by
    unfold Recursors.Policy.record Revision.Layout.Request.safety
    cases r.isUnsafe <;> simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]
  have atType := List.getElem?_eq_getElem (show j < r.d.types.length from inside)
  exact ⟨stage.read _ inside,safe,MethodConclusion.levels stage.toData atType page.policy,
    left,right,count,same⟩

theorem piece (stage : Installed later r page.policy)
    (allowed : CanUse later r.d page.policy xs ∨ (later.revision = .v438 ∧ Stable later)) :
    Piece M old later U r.safety (D.scope M U) (context N U) []
      (.const (r.d.recNameOf j) xs) (.const (r.d.recNameOf j) ys)
      ((page.policy.signature (display r.d) j).instL xs) := by
  have actual := entry inside left right count same stage
  have answer := supplied known plain source present inside left right count same
  obtain ⟨_,types⟩ := DisplayedMethods.signature stage.toData inside page.policy
  rcases allowed with (direct | guard) | ⟨edition,stable⟩
  · rw [DisplayedRecursor.fixed direct] at answer ⊢
    exact .imported actual answer
  · exact .displayed actual (.symm (LevelRenaming.specialize guard left types)) answer
  · exact .displayed actual (.symm (stable.specialize edition left types)) answer

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
