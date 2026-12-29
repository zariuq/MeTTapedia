module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerFields

/-!
# Public constructor tables under a caller substitution

The ordered table, including empty rows and both structure marks, is
transported by the same substitution as its dependent telescopes.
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
open ConstructorLookup (emitRow seqTy)
open InductiveFiles (Family)

namespace CallerLevels

noncomputable section

open Change (apply under_apply)

variable {K N : Type} {Γ Δ : List (Ty H Empty)} {P : Set Spec.Expr}
    {src : Scope (Names K) Γ} {dst : Scope (Names N) Δ}
    {σ : Change K N Γ Δ} {xs : Owners Γ} {ys : Owners Δ} {x : Var Γ expr} {y : Var Δ expr}
    {d : Spec.InductDecl} {mark : Nat → Option Bool}

theorem emit (σ : Change K N Γ Δ) (ts : List (T (Names K) Γ expr))
    (rest : T (Names K) Γ seqTy) :
    apply σ (emitRow ts rest) = emitRow (ts.map (fun x => apply σ x)) (apply σ rest) := by
  induction ts with
  | nil => rfl
  | cons a _ ih => exact congrArg (ConstructorLookup.ctor (apply σ a)) ih

theorem row (head : apply σ (.var x) = .var y) (m : Option Bool)
    (ts : List (Telescope (Names K) Γ)) (rest : T (Names K) Γ seqTy) :
    apply σ ((Family.mk x m ts).row.write rest) =
      (Family.mk y m (ts.map (telescope σ))).row.write (apply σ rest) := by
  have move := emit σ (ts.map (fun t => t.expression x)) rest
  simp only [List.map_map,Function.comp_def,expression head] at move
  simp only [Family.row,ConstructorLookup.Row.write,List.map_map,Function.comp_def]
  cases m with
  | none => exact move
  | some b =>
    cases b <;> exact congrArg (ConstructorLookup.marker _) move

variable (ok : Carries P σ src dst) (names : Tracks σ xs ys)
include ok names

theorem members {cs : List Spec.Constructor} {ts : List (Telescope (Names K) Γ)}
    (uses : ∀ c ∈ cs, UsesConstructor P c)
    (render : List.Forall₂ (fun c t => ScopedConstructors.readFields c.ret src xs c.fields = some t)
      cs ts) :
    List.Forall₂ (fun c t => ScopedConstructors.readFields c.ret dst ys c.fields = some t)
      cs (ts.map (telescope σ)) := by
  induction render with
  | nil => exact .nil
  | cons first _ ih =>
    obtain ⟨this,more⟩ := List.forall_mem_cons.mp uses
    exact .cons (fields ok names this.1 this.2 first) (ih more)

theorem table {rs : List (Spec.InductiveType × Nat)} {w : T (Names K) Γ seqTy}
    (publicRow : ∀ p ∈ rs, p.2 < d.norig ∧ ∀ c ∈ p.1.ctors, UsesConstructor P c)
    (printed : NestedMethods.rows src xs mark d rs = some w) :
    NestedMethods.rows dst ys mark d rs = some (apply σ w) := by
  induction rs generalizing w with
  | nil => cases printed; rfl
  | cons p rs ih =>
    obtain ⟨inside,uses⟩ := publicRow p List.mem_cons_self
    have plain := d.containerOf_of_lt_norig inside
    rw [NestedMethods.rows] at printed ⊢
    simp only [NestedMethods.write,plain,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at printed
    obtain ⟨rest,tail,⟨x,m,ts⟩,atRow,rfl⟩ := printed
    obtain ⟨hit,marker,all⟩ := MemberRendering.row_iff.mp atRow
    obtain ⟨y,there,head⟩ := names.lookup hit
    have target : MemberRendering.row dst ys mark p =
        some ⟨y,m,ts.map (telescope σ)⟩ :=
      MemberRendering.row_iff.mpr ⟨there,marker,members ok names uses all⟩
    rw [ih (fun q mem => publicRow q (.tail _ mem)) tail,row head]
    simp only [NestedMethods.write,plain,Option.bind_eq_bind,Option.bind_some,target]
    rfl

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
