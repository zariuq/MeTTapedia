module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TelescopeArguments

/-!
# Calculations in arbitrary caller contexts

The argument terms may depend on the caller's hypotheses and let
declarations. The equation's own certified binders are independent
of these declarations. Inserting the caller below those binders
leaves the open equation and all its domains unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Layout (Request)

namespace TelescopeEquation

open Revision (familyJ Derives)
open Lean4Lean (VLevel)
open ProjectionUniverses (Stable)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {U V : Nat} {s : DefinitionSafety} {Γ Δ : List LocalDecl} {x y T : Expr}
    {xs args : List Expr} {us : List VLevel}

theorem insert (localScope : CtxClosed Δ) (Γ : List LocalDecl) :
    LiftCtx Γ.length Δ.length Δ (Δ ++ Γ) := by
  induction Δ with
  | nil => simpa only [List.append_nil,List.nil_append,List.length_nil] using (LiftCtx.zero (Γ := []) Γ rfl)
  | cons d Δ ih =>
    have step := LiftCtx.succ (d := d) (ih localScope.1)
    have fixed : d.liftN Γ.length Δ.length = d := by
      have valid := localScope.2
      cases d with
      | cdecl A =>
        change A.ClosedN Δ.length at valid
        exact congrArg LocalDecl.cdecl (valid.liftN_eq (Nat.le_refl _))
      | ldecl A v =>
        change A.ClosedN Δ.length ∧ v.ClosedN Δ.length at valid
        change LocalDecl.ldecl (A.liftN Γ.length Δ.length) (v.liftN Γ.length Δ.length) = _
        rw [valid.1.liftN_eq (Nat.le_refl _),valid.2.liftN_eq (Nat.le_refl _)]
    rw [fixed] at step
    exact step

theorem attach (closed : EnvClosed t.visible t.equations) (localScope : CtxClosed Δ)
    (Γ : List LocalDecl) (body : Derives t U s Δ x y T) : Derives t U s (Δ ++ Γ) x y T := by
  obtain ⟨l,r,ty⟩ := TypedDefEq.closedN closed (body.forget (fun _ => closed)) localScope
  have move := body.weakN closed (insert localScope Γ)
  rwa [l.liftN_eq (Nat.le_refl _),r.liftN_eq (Nat.le_refl _),ty.liftN_eq (Nat.le_refl _)] at move

def atBase (t : Theory) (s : DefinitionSafety) (Γ : List LocalDecl) : Block.Judgment :=
  fun U localTypes => Derives t U s (localTypes.map .cdecl ++ Γ)

theorem at_caller (valid : t.Valid) (stable : Stable t) (wf : ∀ l ∈ us, l.WF V)
    (domains : (familyJ t s).TelWF U [] xs)
    (body : familyJ t s U xs.reverse x y T)
    (actual : (atBase t s Γ).ArgsWF V [] args (xs.map (·.instL us))) :
    Derives t V s Γ ((x.instL us).substArgs args) ((y.instL us).substArgs args)
      ((T.instL us).substArgs args) := by
  have scopedDomains : TelClosed 0 xs :=
    Block.Judgment.TelWF.telClosed (valid.familyClosed s) (Γ := []) trivial domains
  have scope : CtxClosed ((xs.map (·.instL us)).reverse.map LocalDecl.cdecl) := by
    apply ctxClosed_map_cdecl
    rw [List.reverse_reverse]
    exact TelClosed.map (fun h => h.instL _) scopedDomains
  have next := at_levels stable valid.revision wf body
  exact supply (J := atBase t s Γ) (ctx := []) valid.hidden (fun ⦃_ _⦄ h => h) actual (attach valid.hidden scope Γ next)

open RecursorApplication (Installed)
open RecursiveCalls (binders lhs output)
open MethodApplication (rhs)

theorem recursor {r : Request} {p : Recursors.Policy} {i m : Nat} {c : Constructor}
    (stage : Installed t r p) (hit : r.d.ctors[m]? = some (i,c))
    (law : t.equations {p.equation r.d m i c with isUnsafe := r.isUnsafe})
    (valid : t.Valid) (stable : Stable t) (wf : ∀ l ∈ us, l.WF V)
    (actual : (atBase t r.safety Γ).ArgsWF V [] args ((binders r.d p c).map (·.instL us))) :
    Derives t V r.safety Γ (((lhs r.d p i c).instL us).substArgs args)
      (((rhs r.d p m c).instL us).substArgs args) (((output r.d p i c).instL us).substArgs args) :=
  at_caller valid stable wf (RecursiveCalls.domains stage (List.mem_of_getElem? hit))
    (activated stage hit law) actual

end TelescopeEquation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
