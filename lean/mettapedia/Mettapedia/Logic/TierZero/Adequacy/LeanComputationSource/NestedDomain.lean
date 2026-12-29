module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NestedAdmission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.UniformArguments
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Existence of a mixed declaration

Ordinary closedness supplies the index telescopes and constructor
fields. Uniformity at each container occurrence supplies its earlier
family arguments, both at the binder and in the method table.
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

namespace NestedDomain

open Elimination (block whereAt)
open FieldIndices (Scope)
open ScopedConstructors (Owners Width write_iff)
open FamilyIndices (outside)
open Mettapedia.Languages.Lean
open Spec.ProductFormation (signature)
open Spec.Revision
open Spec.Revision.CanonicalRecursion (display)
open Spec.Revision.ContainerParameters (Available)
open PublicMotives (introduced)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} {d : InductDecl}
    {src : Scope B Γ} {ns : Owners Γ} {n i j : Nat} {mark : Nat → Option Bool}
    {v : Revision} {r : Revision.Layout.Request} {t : Revision.Theory}

theorem families (well : d.Scoped) (enabled : Available d) (width : Width src d.nparams)
    (size : ns.length = j) (types : List InductiveType) (length : j + types.length = d.ntypes)
    (closed : ∀ t ∈ types, TelClosed d.nparams t.indices) :
    ∃ b, NestedOpening.formers d mark src ns j types = some b := by
  induction types generalizing Γ j with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at length
    have slots := size.trans length
    have enough : d.norig ≤ ns.length := slots.symm ▸ d.norig_le_ntypes
    have all := (NestedMethods.total (mark := mark) well width slots).mpr
      (fun i _ => UniformArguments.arguments well enabled width enough i)
    obtain ⟨rows,done⟩ := Option.isSome_iff_exists.mp all
    rw [NestedOpening.formers,done]
    exact ⟨_,rfl⟩
  | cons ty types ih =>
    have inside : (signature ty).ClosedN d.nparams :=
      TelClosed.forallTel (closed ty List.mem_cons_self) closedN_sort
    obtain ⟨a,first⟩ := Option.isSome_iff_exists.mp ((write_iff width _).mpr inside)
    have more : (introduced ns).length = j + 1 := by rw [PublicMotives.length,size]
    rw [List.length_cons] at length
    obtain ⟨rest,next⟩ := ih width.outside more (by omega)
      (fun _ m => closed _ (List.mem_cons_of_mem _ m))
    rw [NestedOpening.formers,first,next]
    simp only [Option.bind_eq_bind,Option.bind_some,NestedOpening.bind]
    cases origin : d.containerOf j with
    | none => exact ⟨_,rfl⟩
    | some C =>
      have enough : d.norig ≤ ns.length := by rw [size]; exact UniformArguments.later_only origin
      have all := UniformArguments.arguments well enabled width enough j C origin
      obtain ⟨args,found⟩ := Option.isSome_iff_exists.mp (ContainerReader.many_iff.mpr all)
      simp only [found,Option.bind_some]
      exact ⟨_,rfl⟩

theorem telescope (well : d.Scoped) (enabled : Available d)
    (types : List InductiveType) (length : types.length = d.ntypes)
    (closed : ∀ t ∈ types, TelClosed d.nparams t.indices)
    (width : Width src n) (args : List Spec.Expr) (size : n + args.length = d.nparams)
    (valid : TelClosed n args) :
    ∃ b, NestedOpening.write d mark types src args = some b := by
  induction args generalizing Γ n with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at size
    subst n
    exact families well enabled width rfl types ((Nat.zero_add _).trans length) closed
  | cons a args ih =>
    rw [TelClosed] at valid
    rw [List.length_cons] at size
    obtain ⟨s,first⟩ := Option.isSome_iff_exists.mp ((write_iff width a).mpr valid.1)
    obtain ⟨b,next⟩ := ih width.push (by omega) valid.2
    rw [NestedOpening.write,first,next]
    exact ⟨_,rfl⟩

theorem text (src : Scope B Γ) (well : r.d.Scoped) (enabled : Available r.d) :
    ∃ b, NestedDeclaration.text src r = some b := by
  have count : r.d.types.length = (display r.d).ntypes := (CanonicalRecursion.ntypes r.d).symm
  exact telescope (CanonicalRecursion.scope well) (ContainerParameters.displayed enabled)
    r.d.types count well.indices (PublicRecursion.width r src) r.d.params
    (Nat.zero_add r.d.params.length) well.params

end NestedDomain
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
