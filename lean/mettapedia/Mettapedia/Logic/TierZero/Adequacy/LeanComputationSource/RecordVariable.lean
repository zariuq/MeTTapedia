module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordPositions

/-!
# The exact test for a local record

The comparison happens in a context containing a fresh record. Testing
only values available before that binder could give a vacuous answer
when the field type has no closed terms. Instead keep the original
variable while replacing a second, fresh receiver. Its replacement
may use the first variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordPositions

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Check (StructRec)
open ProjectionWalk (Through)
open TypedProjection (Row Typed)
open RecordEta (typeOf)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

variable {t : Theory} {U i j k n : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {owner : Name} {r : StructRec} {ls : List VLevel} {ps is vs : List Expr}
    {A R C : Expr}

local notation "J" => Revision.Derives t U s

theorem lift_tail (A R : Expr) (n : Nat) :
    (tail A R n).lift = tail A.lift R.lift n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tail,Expr.lift,Expr.liftN]
    rw [Expr.liftN_liftN_comm _ 1 1 0 0 (Nat.zero_le _)]
    exact congrArg (Expr.forallE A.lift) (congrArg Expr.lift ih)

theorem lift_owner (owner : Name) (ls : List VLevel) (ps is : List Expr) :
    (typeOf owner ls (ps ++ is)).lift = typeOf owner ls (ps.map Expr.lift ++ is.map Expr.lift) := by
  simp only [typeOf,Expr.lift,Expr.liftN_appN,Expr.liftN,List.map_append]

variable (closed : EnvClosed t.visible t.equations)

include closed

theorem weaken_arguments (u : LocalDecl)
    (walk : Through (Typed t U s Γ) k C vs R) :
    Through (Typed t U s (u :: Γ)) k C.lift (vs.map Expr.lift) R.lift := by
  induction walk with
  | stop => exact .stop
  | enter h _ ih =>
    refine .enter (Revision.Derives.weak closed u h) ?_
    unfold Expr.lift at ih
    rw [Expr.liftN_inst_zero] at ih
    exact ih

theorem weaken_row (u : LocalDecl) (row : Row t U s Γ owner r ls ps is) :
    Row t U s (u :: Γ) owner r ls (ps.map Expr.lift) (is.map Expr.lift) := by
  refine ⟨?_, row.length, (List.length_map _).trans row.params, (List.length_map _).trans row.indices,
    row.inductiveLevels, row.ctorLevels, row.valid, row.closed, ?_⟩
  · cases row.installed with
    | @entries T _ _ _ _ _ v ty ctor form eq safe =>
      refine .entries (v := v) ty ctor form (fun stuck => ?_) safe
      have bare : T.ClosedN 0 := closed.type_closed ty
      have step := (eq stuck).weak closed u
      rw [Expr.lift, (bare.instL _).liftN_eq (Nat.zero_le _), Expr.lift,
        ((form.closed bare).instL _).liftN_eq (Nat.zero_le _)] at step
      exact step
  · rw [← lift_owner]
    exact row.sort.weak closed u

variable (d : Layout t U s Γ owner r ls ps is A)
include d

theorem weaken (u : LocalDecl) :
    Layout t U s (u :: Γ) owner r ls (ps.map Expr.lift) (is.map Expr.lift) A.lift := by
  refine ⟨weaken_row closed u d.row, d.grant, ?_, ?_⟩
  · have args := weaken_arguments closed u d.parameters
    have scopeOK : r.ctorTy.ClosedN 0 := by
      cases d.row.installed with
      | entries _ ctor _ _ _ => exact closed.type_closed ctor
    rw [lift_tail, lift_owner, Expr.lift, (scopeOK.instL _).liftN_eq (Nat.zero_le _)] at args
    exact args
  · obtain ⟨v,wf,typed,ok⟩ := d.permit
    exact ⟨v, wf, typed.weak closed u, ok⟩

/-- Equality of the two projections as open terms is equivalent
to equality of the positions or uniqueness of all values *in that
same open context*. This includes values that read the receiver. -/
theorem variable_iff (first : i < r.nF) (second : j < r.nF) :
    let Δ := LocalDecl.cdecl (typeOf owner ls (ps ++ is)) :: Γ
    J Δ (.proj owner i (.bvar 0)) (.proj owner j (.bvar 0)) A.lift ↔
      i = j ∨ ∀ a b, J Δ a a A.lift → J Δ b b A.lift → J Δ a b A.lift := by
  let R := typeOf owner ls (ps ++ is)
  let Δ := LocalDecl.cdecl R :: Γ
  have next := weaken closed d (.cdecl R)
  have terms := all_receivers next first second
  rw [← lift_owner] at terms
  constructor
  · intro equality
    apply terms.mp
    intro v obj
    have w : LiftCtx 1 1 (.cdecl R :: Γ) (.cdecl R.lift :: Δ) :=
      LiftCtx.succ (d := .cdecl R) LiftCtx.one
    have general := equality.weakN closed w
    have lifted : A.lift.liftN 1 1 = A.lift.lift :=
      Expr.liftN_liftN_comm A 1 1 0 0 (Nat.zero_le _)
    rw [lifted] at general
    have test := general.inst_cdecl closed obj
    change J Δ ((Expr.proj owner i (.bvar 0)).inst v)
      ((Expr.proj owner j (.bvar 0)).inst v) (A.lift.lift.inst v) at test
    have result : A.lift.lift.inst v = A.lift := Expr.inst_lift_self ..
    rwa [result,Expr.inst,Expr.inst_bvar_self,Expr.liftN_zero,
      Expr.inst,Expr.inst_bvar_self,Expr.liftN_zero] at test
  · exact fun premise => terms.mpr premise _ (.bvar .zeroC)

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordPositions
