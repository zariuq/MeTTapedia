module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OpenRecursion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionSpecialization

/-!
# Substituting a complete dependent argument list in an open equation

The first supplied term is for the outermost binder. Its position
moves across each remaining declaration and its substitution is
reflected in each later type. Universe instantiation and application
of the terms use the caller's separate choices.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)

namespace TelescopeEquation

open Revision (familyJ Derives)
open Expr (instTel)
open Lean4Lean (VLevel)
open ProjectionUniverses (Stable)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {U V : Nat} {s : DefinitionSafety} {Γ Δ base : List LocalDecl}
    {x y T a : Expr} {d : LocalDecl} {k : Nat} {xs args ctx : List Expr} {us : List VLevel}

theorem under (xs : List Expr) (step : InstCtx base d a k Γ Δ) :
    InstCtx base d a (k + xs.length) (xs.reverse.map .cdecl ++ Γ)
      ((instTel a k xs).reverse.map .cdecl ++ Δ) := by
  induction xs generalizing k Γ Δ with
  | nil => exact step
  | cons A xs ih =>
    rw [List.length_cons,show k + (xs.length+1) = k+1+xs.length by omega,instTel]
    simp only [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
    exact ih (step.succ (d := .cdecl A))

theorem supply {J : Block.Judgment} (closed : EnvClosed t.visible t.equations)
    (accept : ∀ ⦃v A⦄, J.HasType U ctx v A → Derives t U s Γ v v A)
    (actual : J.ArgsWF U ctx args xs)
    (body : Derives t U s (xs.reverse.map .cdecl ++ Γ) x y T) :
    Derives t U s Γ (x.substArgs args) (y.substArgs args) (T.substArgs args) := by
  induction args generalizing xs x y T with
  | nil =>
    cases xs with
    | nil => exact body
    | cons => cases actual
  | cons a args ih =>
    cases xs with
    | nil => cases actual
    | cons A xs =>
      obtain ⟨first,rest⟩ := actual
      rw [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
        List.singleton_append] at body
      have count := TelescopeMovement.count rest
      rw [Expr.length_instTel] at count
      rw [Expr.substArgs_cons,Expr.substArgs_cons,Expr.substArgs_cons]
      apply ih rest
      rw [count]
      have move := under (base := Γ) (a := a) (d := .cdecl A) xs InstCtx.zero
      rw [Nat.zero_add] at move
      exact body.supply closed (base := Γ) (d := .cdecl A) (accept first) move

theorem fill (closed : EnvClosed t.visible t.equations)
    (actual : (familyJ t s).ArgsWF U ctx args xs)
    (body : familyJ t s U (xs.reverse ++ ctx) x y T) :
    familyJ t s U ctx (x.substArgs args) (y.substArgs args) (T.substArgs args) := by
  unfold familyJ at body
  rw [List.map_append] at body
  exact supply closed (J := familyJ t s) (fun ⦃_ _⦄ h => h) actual body

theorem at_levels (stable : Stable t) (edition : t.revision = .v438) (wf : ∀ l ∈ us, l.WF V)
    (body : familyJ t s U xs.reverse x y T) :
    familyJ t s V (xs.map (·.instL us)).reverse (x.instL us) (y.instL us) (T.instL us) := by
  unfold familyJ at body ⊢
  have observed := stable.specialize edition wf body
  rw [← List.map_reverse,List.map_map]
  rw [List.map_map] at observed
  exact observed

theorem at_arguments (closed : EnvClosed t.visible t.equations)
    (stable : Stable t) (edition : t.revision = .v438) (wf : ∀ l ∈ us, l.WF V)
    (body : familyJ t s U xs.reverse x y T)
    (actual : (familyJ t s).ArgsWF V [] args (xs.map (·.instL us))) :
    Derives t V s [] ((x.instL us).substArgs args) ((y.instL us).substArgs args)
      ((T.instL us).substArgs args) := by
  have terms := at_levels stable edition wf body
  exact fill closed actual (by rw [List.append_nil]; exact terms)

end TelescopeEquation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
