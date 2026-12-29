module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerRows

/-!
# Opening a public declaration at a new level vector

The binder traversal treats parameters and formers separately. The
identity of the constructor table follows from the named rendering of
the original declaration. The caller supplies only the level vector
and an independent motive universe.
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
open UnseenValues (expr)
open ScopedConstructors (Owners liftOwners)
open Determined (Telescope)
open Elimination (block)
open Spec.Revision.Layout (Request)
open Spec.Revision.CanonicalRecursion (display)

namespace CallerLevels

noncomputable section

open Change (apply under_apply)

variable {K N : Type} {Γ Δ : List (Ty H Empty)} {P : Set Spec.Expr}
    {src : Scope (Names K) Γ} {dst : Scope (Names N) Δ}
    {σ : Change K N Γ Δ} {xs : Owners Γ} {ys : Owners Δ} {x : Var Γ expr} {y : Var Δ expr}
    {d : Spec.InductDecl} {mark : Nat → Option Bool} {ts : List Spec.InductiveType}
    {b : T (Names K) Γ block} {j : Nat} {ps : List Spec.Expr}

variable (ok : Carries P σ src dst)
include ok

theorem formers (names : Tracks σ xs ys) (plain : d.norig = d.ntypes)
    (arity : j + ts.length = d.ntypes)
    (forms : ∀ ty ∈ ts, Spec.ProductFormation.signature ty ∈ P)
    (uses : ∀ p ∈ d.ctors, UsesConstructor P p.2)
    (printed : NestedOpening.formers d mark src xs j ts = some b) :
    NestedOpening.formers d mark dst ys j ts = some (apply σ b) := by
  induction ts generalizing Γ Δ j with
  | nil =>
    rw [NestedOpening.formers] at printed ⊢
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at printed
    obtain ⟨rs,rows,rfl⟩ := printed
    have publicRow : ∀ p ∈ d.types.zipIdx,
        p.2 < d.norig ∧ ∀ c ∈ p.1.ctors, UsesConstructor P c := by
      rintro ⟨ty,i⟩ atRow
      have atType := List.mk_mem_zipIdx_iff_getElem?.mp atRow
      rw [plain]
      exact ⟨(List.getElem?_eq_some_iff.mp atType).1,fun c mem =>
        uses (i,c) (Spec.InductDecl.mem_ctors.mpr ⟨ty,atType,mem⟩)⟩
    rw [table ok names publicRow rows]
    rfl
  | cons ty ts ih =>
    rw [List.length_cons] at arity
    have publicRow := d.containerOf_of_lt_norig (d := j) (by omega)
    rw [NestedOpening.formers] at printed ⊢
    simp only [NestedOpening.bind,publicRow,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.some.injEq] at printed
    obtain ⟨a,dom,rest,tail,rfl⟩ := printed
    obtain ⟨this,more⟩ := List.forall_mem_cons.mp forms
    rw [ok.written this dom,ih ok.former names.former (j := j+1) (by omega) more tail]
    simp only [Option.bind_eq_bind,Option.bind_some,NestedOpening.bind,publicRow]
    rfl

theorem parameters (plain : d.norig = d.ntypes) (arity : ts.length = d.ntypes)
    (domains : ∀ p ∈ ps, p ∈ P)
    (forms : ∀ ty ∈ ts, Spec.ProductFormation.signature ty ∈ P)
    (uses : ∀ p ∈ d.ctors, UsesConstructor P p.2)
    (printed : NestedOpening.write d mark ts src ps = some b) :
    NestedOpening.write d mark ts dst ps = some (apply σ b) := by
  induction ps generalizing Γ Δ with
  | nil => exact formers ok (ys := []) .nil plain ((Nat.zero_add _).trans arity) forms uses printed
  | cons p ps ih =>
    rw [NestedOpening.write] at printed ⊢
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at printed
    obtain ⟨a,dom,rest,tail,rfl⟩ := printed
    obtain ⟨this,more⟩ := List.forall_mem_cons.mp domains
    rw [ok.written this dom,ih ok.push more tail]
    rfl

omit ok

theorem unrestricted (c : Spec.Constructor) : UsesConstructor Set.univ c := by
  refine ⟨?_,fun _ _ => Set.mem_univ _⟩
  intro f _
  unfold UsesField
  cases f.kind with
  | nonrecursive => exact Set.mem_univ _
  | recursive => exact ⟨fun _ _ => Set.mem_univ _,fun _ _ => Set.mem_univ _⟩

open Lean4Lean (VLevel)

theorem text {r : Request} {src : Scope (Names N) Γ} {b : T (Names N) Γ block}
    {ρ : RecursorSubstitution.Map (Names N) Γ Δ} {us : List VLevel} (agree : ReadbackSpecialization.Agrees ρ us src dst)
    (plain : r.d.norig = r.d.ntypes)
    (size : us.length = r.d.uvars) (clear : ∀ i, dst.localAt i = none) (m : VLevel)
    (printed : NestedDeclaration.text src r = some b) :
    NestedDeclaration.text (augment dst us m) r = some (RecursorSubstitution.apply ρ b) := by
  have publicRows : (display r.d).norig = (display r.d).ntypes := by
    rw [Spec.Revision.CanonicalRecursion.norig,Spec.Revision.CanonicalRecursion.ntypes,plain]
  rw [NestedDeclaration.text,base size clear]
  have width : ScopedConstructors.Width dst 0 := by
    intro i
    rw [clear]
    exact iff_of_false (by nofun) (Nat.not_lt_zero _)
  have both := through (normalized agree size clear) (fun _ =>
    iff_of_false (by nofun) (Nat.not_lt_zero _)) width
  rw [← Change.fixed ρ b]
  exact parameters both publicRows (Spec.Revision.CanonicalRecursion.ntypes r.d).symm
    (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) (fun _ _ => unrestricted _) printed

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
