module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerBinders

/-!
# Constructor telescopes at caller universes

The declaration contains dependent products, the recursive field's
owner, and the final vector of indices. Substitution acts on the
terms in these positions, leaving the choice of owner intact.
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
open ScopedConstructors (arguments product domain readFields)

namespace CallerLevels

noncomputable section

open Change (apply under_apply)

variable {K N : Type} {Γ Δ : List (Ty H Empty)} {P : Set Spec.Expr}
    {src : Scope (Names K) Γ} {dst : Scope (Names N) Δ}
    {σ : Change K N Γ Δ} {xs : Owners Γ} {ys : Owners Δ} {x : Var Γ expr} {y : Var Δ expr}
    {ts : Telescope (Names K) Γ} {is ps : List Spec.Expr}

def UsesField (P : Set Spec.Expr) (f : Spec.Field) :=
  match f.kind with
  | .nonrecursive => f.type ∈ P
  | .recursive xs _ is => (∀ x ∈ xs, x ∈ P) ∧ (∀ x ∈ is, x ∈ P)

def UsesConstructor (P : Set Spec.Expr) (c : Spec.Constructor) :=
  (∀ f ∈ c.fields, UsesField P f) ∧ (∀ x ∈ c.ret, x ∈ P)

variable (ok : Carries P σ src dst)
include ok

theorem terms {vs : List (T (Names K) Γ expr)} (use : ∀ i ∈ is, i ∈ P)
    (written : arguments src is = some vs) :
    arguments dst is = some (vs.map (fun x => apply σ x)) := by
  induction is generalizing vs with
  | nil => cases written; rfl
  | cons x is ih =>
    rw [arguments] at written
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at written
    obtain ⟨a,dom,rest,tail,rfl⟩ := written
    obtain ⟨this,more⟩ := List.forall_mem_cons.mp use
    rw [arguments,ok.written this dom,ih more tail]
    rfl

theorem products (inputs : ∀ p ∈ ps, p ∈ P) (outputs : ∀ i ∈ is, i ∈ P)
    (printed : product is src ps = some ts) :
    product is dst ps = some (telescope σ ts) := by
  induction ps generalizing Γ Δ with
  | nil =>
    rw [product,Option.map_eq_some_iff] at printed
    obtain ⟨vs,entry,rfl⟩ := printed
    rw [product,terms ok outputs entry]
    rfl
  | cons p ps ih =>
    rw [product] at printed
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at printed
    obtain ⟨a,dom,rest,tail,rfl⟩ := printed
    obtain ⟨this,more⟩ := List.forall_mem_cons.mp inputs
    rw [product,ok.written this dom,ih ok.push more tail]
    rfl

variable (names : Tracks σ xs ys)
include names

theorem one {f : Spec.Field} {a : T (Names K) Γ expr} (uses : UsesField P f)
    (printed : domain src xs f = some a) :
    domain dst ys f = some (apply σ a) := by
  rw [domain] at printed ⊢
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at printed
  obtain ⟨direct,e,printed⟩ := printed
  unfold UsesField at uses
  cases kind : f.kind with
  | nonrecursive =>
    rw [kind] at printed uses
    rw [ok.written uses e]
    cases printed
    rfl
  | recursive ps i is =>
    rw [kind] at printed uses
    obtain ⟨_,moved⟩ := ok.bound e
    rw [moved]
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at printed
    obtain ⟨x,hit,ts,entry,rfl⟩ := printed
    obtain ⟨y,there,atVar⟩ := names.lookup hit
    simp only [Option.bind_eq_bind,Option.bind_some,there,products ok uses.1 uses.2 entry,expression atVar]
    rfl

theorem fields {fs : List Spec.Field} (domains : ∀ f ∈ fs, UsesField P f)
    (outputs : ∀ i ∈ is, i ∈ P) (printed : readFields is src xs fs = some ts) :
    readFields is dst ys fs = some (telescope σ ts) := by
  induction fs generalizing Γ Δ with
  | nil =>
    rw [readFields,Option.map_eq_some_iff] at printed
    obtain ⟨vs,entry,rfl⟩ := printed
    rw [readFields,terms ok outputs entry]
    rfl
  | cons f fs ih =>
    rw [readFields] at printed
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at printed
    obtain ⟨a,dom,rest,tail,rfl⟩ := printed
    obtain ⟨this,more⟩ := List.forall_mem_cons.mp domains
    rw [readFields,one ok names this dom,ih ok.push names.field more tail]
    rfl

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
