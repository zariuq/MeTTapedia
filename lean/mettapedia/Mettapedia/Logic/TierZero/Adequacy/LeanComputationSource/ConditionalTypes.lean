module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingApplications
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingLaws

/-!
# Reading a necessary result type before checking the arguments

A declaration can fix the result of a whole application even if the
proof in its last argument takes much longer to check. Every typing
of the proposed term has that result up to conversion. The calculation
gives no typing of its own. In particular it need not check that the
arguments inhabit their respective domains.

The rules below cover explicit products, local variables, sorts and
declared constants. A cast allows a different presentation of a known
type. Product elimination needs inversion on codomains only.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety Name)

inductive Required (t : Theory) (U : Nat) (s : DefinitionSafety) :
    List LocalDecl → Expr → Expr → Prop
  | variableAt {Γ i A} : LocalTyLookup Γ i A → Required t U s Γ (.bvar i) A
  | constant {Γ n ci ls} : t.visible.lookup n = some ci →
      Required t U s Γ (.const n ls) (ci.type.instL ls)
  | sort {Γ l} : Required t U s Γ (.sort l) (.sort (.succ l))
  | product {Γ A B l m} : Required t U s Γ A (.sort l) →
      Required t U s (.cdecl A :: Γ) B (.sort m) →
      Required t U s Γ (.forallE A B) (.sort (.imax l m))
  | apply {Γ f x A B} : Required t U s Γ f (.forallE A B) →
      Required t U s Γ (.app f x) (B.inst x)
  | cast {Γ x A B} : Required t U s Γ x A → Path t U s Γ A B → Required t U s Γ x B

namespace Required

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y f A B T : Expr} {P : Name → Prop}
    (ok : Generation t s) (inv : Inversion t U s P)
    (ctx : Entered .introduced U P t s Γ)

local notation "J" => Revision.Derives t U s

include ok inv ctx

theorem necessary (h : Required t U s Γ x A) (typed : J Γ x y T) : Path t U s Γ A T := by
  induction h generalizing T y with
  | variableAt found => exact Principal.variableAt ok ctx found (typed.trans typed.symm)
  | constant hit => exact Principal.constant ok ctx hit (typed.trans typed.symm)
  | sort =>
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    cases shape
    exact path
  | product _ _ left right =>
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    cases shape with
    | product domain body =>
      have under := Entered.formed ctx domain
      have dom := left ctx domain
      have cod := right under body
      have levels := VLevel.imax_congr (inv.sorts ctx dom) (inv.sorts under cod)
      have wf := ReadbackContexts.levels (fun _ => ok.closed) ctx
      have before := ((Revision.Derives.forallEDF (dom.symm.cast domain)
        (cod.symm.cast body)).forget (fun _ => ok.closed)).levelScope wf
      have after := ((Revision.Derives.forallEDF domain body).forget (fun _ => ok.closed)).levelScope wf
      exact (Path.one (.sortDF before.2.2 after.2.2 levels)).trans path
  | apply _ ih =>
    obtain ⟨_,_,fn,arg,path⟩ := ok.application ctx typed
    have bodies := inv.products ctx (ih ctx fn).symm
    exact (bodies.fill ok.closed arg).symm.trans path
  | cast _ path ih => exact path.symm.trans (ih ctx typed)

/-- A different result excludes the proposed witness at every
presentation convertible to the requested type. -/
theorem excludes (h : Required t U s Γ x A) (apart : ¬ Path t U s Γ A B)
    (requested : Path t U s Γ T B) : ¬ J Γ x y T :=
  fun typed => apart ((h.necessary ok inv ctx typed).trans requested)

/-- An actual typing of the application lets us recover the required
domain of the operand. The computation of the function type alone
cannot be used for this purpose. -/
theorem operand (h : Required t U s Γ f (.forallE A B))
    (domains : Splits t U s Γ) (typed : J Γ (.app f x) y T) : J Γ x x A := by
  obtain ⟨_,_,fn,arg,_⟩ := ok.application ctx typed
  exact (domains (h.necessary ok inv ctx fn)).1.symm.cast arg

theorem wrong_operand {D : Expr} (h : Required t U s Γ f (.forallE A B))
    (arg : Required t U s Γ x D) (domains : Splits t U s Γ)
    (apart : ¬ Path t U s Γ D A) : ¬ J Γ (.app f x) y T :=
  fun typed => apart (arg.necessary ok inv ctx (h.operand ok inv ctx domains typed))

/-- The structural calculation is a sufficient condition for having
a principal type. No uniqueness hypothesis for projections is used. -/
theorem principal (h : Required t U s Γ x A) : Principal t U s Γ x A :=
  fun ⦃_⦄ typed => h.necessary ok inv ctx typed

/-- Recover precisely the additional work at an application. Both
the function and the operand still need actual typings. -/
theorem application_iff (h : Required t U s Γ f (.forallE A B))
    (domains : Splits t U s Γ) :
    (∃ Y, J Γ (.app f x) (.app f x) Y) ↔ (∃ X, J Γ f f X) ∧ J Γ x x A := by
  constructor
  · rintro ⟨_,typed⟩
    obtain ⟨_,_,fn,_⟩ := ok.application ctx typed
    exact ⟨⟨_,fn⟩,h.operand ok inv ctx domains typed⟩
  · rintro ⟨⟨_,fn⟩,input⟩
    exact ⟨B.inst x, .appDF ((h.necessary ok inv ctx fn).symm.cast fn) input⟩

/-- A mismatch at the universe of the argument type rules out the
application before either the operand or the operator has been fully
checked. Missing a level in a search is insufficient. -/
theorem different_sorts {D : Expr} {u v : VLevel}
    (h : Required t U s Γ f (.forallE A B)) (arg : Required t U s Γ x D)
    (dom : Required t U s Γ A (.sort u)) (supplied : Required t U s Γ D (.sort v))
    (domains : Splits t U s Γ) (levels : SortsUnique t U s P) (apart : ¬ u ≈ v) :
    ¬ J Γ (.app f x) y T := by
  intro typed
  have argument := h.operand ok inv ctx domains typed
  have connected := arg.necessary ok inv ctx argument
  apply apart
  apply inv.sorts ctx
  cases levels.collapse ok ctx connected with
  | same =>
    obtain ⟨_,formed⟩ := TypeFormation.validity ok.closed ok.types argument
      (TypeFormation.entered ok.closed ok.types ctx)
    exact (dom.necessary ok inv ctx formed).trans (supplied.necessary ok inv ctx formed).symm
  | atSort step =>
    exact (dom.necessary ok inv ctx step.symm).trans (supplied.necessary ok inv ctx step).symm

end Required
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration
