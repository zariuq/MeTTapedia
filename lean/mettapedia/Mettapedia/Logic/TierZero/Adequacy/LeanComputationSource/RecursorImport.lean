module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorScope
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentWitnesses
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Importing a selected recursor into a dependent proof

The public reader determines both the name and its type. Two input vectors may differ at convertible target levels. The receiving library supplies the original, potentially different type at the same name.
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

namespace RecursorImport

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations
open Lean4Lean (VLevel)
open Spec
open Revision hiding signature
open PublicPage (Page)
open PublicAnswers (record)
open PublicAnswers (signature)
open MotiveSpecialization (arguments)
open Ordinary (params context From)
open Files (Names Issued)
open IndependentWitnesses (Entry Piece)
open MixedAnswers (Imported Aligned)
open RecursorScope (issued)
open RecursorApplication (Installed)
open IssuedRecursor (update)
open DeclarationOrder (Library)
open DisplayedRecursor (CanUse)
open UnseenValues (primitive convert)
open SelectedSpine (Host)
open ContextualAnswer (Selected)

variable {N : Type} {M : Places N} {v : Revision} {r : Revision.Layout.Request} {t s : Revision.Theory}
    (page : Page M t v r) (a : N) (old : Library N) {i : Nat} {u w : VLevel}

noncomputable section

def call (u : VLevel) (i : Nat) := Expr.const (r.d.recNameOf i) (arguments r.d page.policy u)

theorem aligned : Aligned N (issued page a) (context N r.d.uvars) [] :=
  .start (fun _ => rfl)

theorem exact_records :
    r.recs = (List.range r.d.ntypes).map (page.policy.record r.d r.isUnsafe) := by
  cases v with
  | v436 =>
    have legacy := page.input.shape.2.2.2
    rw [legacy]
    exact List.map_congr_left (fun j _ => (Recursors.record_eq r.d r.isUnsafe j).symm)
  | v438 =>
    obtain ⟨f,more,h,_declared,eq⟩ := page.input.shape.2
    have read := page.read
    simp [RowPermissions.choices,h] at read
    rw [PublicPage.Page.policy,PublicLicence.select,← read]
    exact eq

theorem entry (stage : Installed s r page.policy) (inside : i < r.d.ntypes)
    (left : u.WF r.d.uvars) (right : w.WF r.d.uvars) (same : page.policy.large = true → u ≈ w) :
    Entry s r.d.uvars r.safety (r.d.recNameOf i)
      (arguments r.d page.policy u) (arguments r.d page.policy w) (page.policy.record r.d r.isUnsafe i) := by
  have safe : constAllowed r.safety (page.policy.record r.d r.isUnsafe i) := by
    unfold Recursors.Policy.record Revision.Layout.Request.safety
    cases r.isUnsafe <;> simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]
  have atType := List.getElem?_eq_getElem (show i < r.d.types.length from inside)
  exact ⟨stage.read _ inside,safe,MethodConclusion.levels stage.toData atType page.policy,
    DisplayedRecursor.well_formed _ _ left,DisplayedRecursor.well_formed _ _ right,
    MotiveSpecialization.count _ _ _,(DisplayedRecursor.targets _ _).mpr same⟩

theorem supplied (publicBlock : PublicExtension.Consequences page a old)
    (args : ContainerParameters.Available r.d) (safe : r.isUnsafe = false)
    (inside : i < r.d.ntypes) (left : u.WF r.d.uvars) (right : w.WF r.d.uvars)
    (same : page.policy.large = true → u ≈ w) :
    Imported (update page a old) (issued page a) (context N r.d.uvars)
      (r.d.recNameOf i) (arguments r.d page.policy u) (arguments r.d page.policy w)
      (signature page u i) := by
  obtain ⟨ty,⟨written,said⟩,_⟩ := publicBlock.typed u left i inside
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have present : a ∈ (update page a old).map Prod.fst := by
    rw [update,safe,ite_eq_right (by decide),List.map_cons]
    exact List.mem_cons_self
  refine ⟨ty,primitive,(RecursorScope.signature page a u args inside).trans written,?_,?_⟩
  · rw [RecursorScope.called page a u inside]
    exact MixedAnswers.observe M publicBlock.distinct (fun _ m => m) said
  · rw [RecursorScope.called page a u inside,RecursorScope.called page a w inside]
    exact MixedAnswers.observe M publicBlock.distinct (fun _ m => m)
      (RecursorHeads.comparison page C present left right same i)

theorem build (stage : Installed s r page.policy)
    (publicBlock : PublicExtension.Consequences page a old) (args : ContainerParameters.Available r.d)
    (safe : r.isUnsafe = false) (inside : i < r.d.ntypes)
    (left : u.WF r.d.uvars) (right : w.WF r.d.uvars) (same : page.policy.large = true → u ≈ w)
    (ok : CanUse s r.d page.policy (arguments r.d page.policy u)) :
    Piece M (update page a old) s r.d.uvars r.safety (issued page a) (context N r.d.uvars) []
      (call page u i) (call page w i) (signature page u i) := by
  have received := entry page stage inside left right same
  have shown := supplied page a old publicBlock args safe inside left right same
  cases ok with
  | same canonical =>
    have eq : signature page u i =
        ((page.policy.record r.d r.isUnsafe i).type.instL (arguments r.d page.policy u)) := by
      rw [signature,DisplayedRecursor.fixed canonical]
      rfl
    rw [eq] at shown ⊢
    exact .imported received shown
  | preserves guard =>
    obtain ⟨_,types⟩ := DisplayedMethods.signature stage.toData inside page.policy
    have converted := LevelRenaming.specialize guard (DisplayedRecursor.well_formed _ _ left) types
    exact .displayed received (.symm converted) shown

variable {p : Articles.Policy}
    (search : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))

include search in
/-- The selected publication supplies the whole statement. No
type or recursor question is assumed of the receiving interpreter. -/
theorem selected (stage : Installed s r page.policy)
    (args : ContainerParameters.Available r.d) (safe : r.isUnsafe = false)
    (ordered : (old.map Prod.fst).Nodup) (fresh : a ∉ old.map Prod.fst)
    (uses : Execution.Uses search p old page.line)
    (inside : i < r.d.ntypes) (left : u.WF r.d.uvars) (right : w.WF r.d.uvars)
    (same : page.policy.large = true → u ≈ w)
    (ok : CanUse s r.d page.policy (arguments r.d page.policy u)) :
    Piece M (update page a old) s r.d.uvars .safe (issued page a) (context N r.d.uvars) []
      (call page u i) (call page w i) (signature page u i) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have checked := PublicExtension.selected page a old C search safe ordered fresh uses
  have result := build page a old stage checked args safe inside left right same ok
  have mode : r.safety = .safe := by simp [Revision.Layout.Request.safety,safe]
  rw [mode] at result
  exact result

include search in
theorem receive (stage : Installed s r page.policy)
    (args : ContainerParameters.Available r.d) (safe : r.isUnsafe = false)
    (ordered : (old.map Prod.fst).Nodup) (fresh : a ∉ old.map Prod.fst)
    (uses : Execution.Uses search p old page.line)
    (inside : i < r.d.ntypes) (left : u.WF r.d.uvars) (right : w.WF r.d.uvars)
    (same : page.policy.large = true → u ≈ w)
    (ok : CanUse s r.d page.policy (arguments r.d page.policy u)) :
    MixedAnswers.Spelled (issued page a) (call page u i) (call page w i) (signature page u i)
      (fun x y T => ∀ F : Host N, Selected F (Issued (update page a old))
        ⟨params r.d.uvars,context N r.d.uvars,convert x y T⟩) ∧
    Spec.TypedDefEq true s.guard s.visible s.equations r.d.uvars .safe []
      (call page u i) (call page w i) (signature page u i) :=
  (selected page a old search stage args safe ordered fresh uses inside left right same ok).current
    (aligned page a) stage.closed

end

end RecursorImport
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
