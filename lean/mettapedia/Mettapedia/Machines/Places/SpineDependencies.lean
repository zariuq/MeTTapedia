module

public import Mettapedia.Machines.Places.SpineRecovery
public import Mettapedia.Languages.Lean.Spec.ExpressionSupport

/-!
# An occurrence in the domain of a later argument

Suppose a binder at position i appears literally as argument k of a
type constructor in the domain at position j. At that later site it
has index j − 1 − i. If the domain of k reads only siblings that use
the prefix before i, the caller can instantiate the domain conversion
before checking argument i. Other siblings are unrestricted.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.SpineDomains

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Closures
open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.OpenTerms
open Mettapedia.Machines.Places.SpineCongruence

variable {n m : Nat} {s : Signature n} {shape : Signature m}
    {x : Row n} {parts inner : Row m} {i j : Fin n} {k : Fin m}

/-- Removing the most recent d binders is an inverse on exactly the
terms that skip them. This is a syntactic operation, with no reduction. -/
def lower (d : Nat) (e : Expr) := ren (fun i => i - d) e

theorem lower_lift (d : Nat) (e : Expr) : lower d (e.liftN d) = e := by
  rw [lower,liftN_eq_esubst,Subst.liftAt_zero]
  change ren (fun i => i - d) (ren (fun i => i + d) e) = e
  rw [compose]
  simp only [Function.comp_def,Nat.add_sub_cancel]
  exact ren_id _

theorem removable (d : Nat) (e : Expr) : (lower d e).liftN d = e ↔ e.Skips 0 d := by
  rw [Expr.skips_iff_lift]
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨u,rfl⟩
  rw [lower_lift]

def Row.expand (x : Row n) (j : Fin n) (parts : Row m) : Row m :=
  ⟨parts.args.map (esubst (x.atPrefix j.val)),by simp [parts.size]⟩

theorem earlier_value (x : Row n) (before : i < j) :
    x.atPrefix j.val (j.val - 1 - i.val) = x.atArg i := by
  have len : (x.values j.val).length = j.val := by
    simp [Row.values,x.size,Nat.le_of_lt j.isLt]
  have lt : j.val - 1 - i.val < (x.values j.val).length := by omega
  rw [Row.atPrefix,lookup,List.getElem?_eq_getElem lt,Option.getD_some]
  unfold Row.values at *
  rw [List.getElem_reverse,List.getElem_take,Row.atArg]
  congr 1
  simp [x.size,Nat.le_of_lt j.isLt]
  omega

theorem point (x : Row n) (before : i < j)
    (position : parts.atArg k = .bvar (j.val - 1 - i.val)) :
    (x.expand j parts).atArg k = x.atArg i := by
  have value : (x.expand j parts).atArg k = esubst (x.atPrefix j.val) (parts.atArg k) := by
    simp only [Row.atArg,Row.expand,List.getElem_map]
  rw [value,position,esubst,earlier_value x before]

theorem subrow (x : Row n) (j : Fin n) (parts : Row m) (k : Fin m)
    {q : Nat} (inRange : q < k.val) :
    (x.expand j parts).atPrefix k.val q =
      esubst (x.atPrefix j.val) (parts.atPrefix k.val q) := by
  have bound : q < (parts.args.take k.val).reverse.length := by
    simpa [parts.size,Nat.le_of_lt k.isLt] using inRange
  simp only [Row.expand,Row.atPrefix,Row.values,lookup,← List.map_take,← List.map_reverse,
    List.getElem?_map,List.getElem?_eq_getElem bound,Option.map_some,Option.getD_some]

theorem prefix_read (x : Row n) (before : i < j) {e : Expr}
    (skips : e.Skips 0 (j.val - i.val)) :
    esubst (x.atPrefix j.val) e =
      esubst (x.atPrefix i.val) (lower (j.val - i.val) e) := by
  let extra := ((x.args.take j.val).drop i.val).reverse
  have span : extra.length = j.val - i.val := by simp [extra,x.size,Nat.le_of_lt j.isLt]
  have rows : x.values j.val = extra ++ x.values i.val := by
    simp only [Row.values,extra,← List.reverse_append]
    have take : (x.args.take j.val).take i.val = x.args.take i.val := by
      simp [List.take_take,Nat.min_eq_left (show i.val ≤ j.val from Nat.le_of_lt before)]
    exact (by rw [← take,List.take_append_drop])
  have shortened := Expr.substAll_prepend (lower (j.val - i.val) e) extra (x.values i.val) 0 0
  rw [← rows,span,(removable ..).mpr skips,finite_read,finite_read,Subst.liftAt_zero,
    Subst.liftAt_zero] at shortened
  exact shortened

def Row.priorTerms (parts : Row m) (k : Fin m) (gap : Nat) : Subst :=
  fun q => lower gap (parts.atPrefix k.val q)

/-- Relevance is measured at the uninstantiated domain of the
constructor slot. An occurrence under a binder still counts. -/
def Earlier (shape : Signature m) (parts : Row m) (k : Fin m) (gap : Nat) :=
  ∀ q ∈ slots (shape.entry k), q < k.val ∧
    (parts.atPrefix k.val q).Skips 0 gap

theorem prefix_fields (x : Row n) (before : i < j)
    (deps : Earlier shape parts k (j.val - i.val)) :
    ∀ q ∈ slots (shape.entry k),
      (x.expand j parts).atPrefix k.val q =
        esubst (x.atPrefix i.val) (parts.priorTerms k (j.val - i.val) q) := by
  intro q used
  obtain ⟨lt,ok⟩ := deps q used
  rw [subrow x j parts k lt,Row.priorTerms,prefix_read x before ok]

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}
    {u : VLevel} {R : Expr}

local notation "J" => TypedDefEq ext pg E eqs U safety
local notation "Pair" => ComparedLeftSpine ext pg E eqs U safety Γ
local notation "Source" => Origin ext pg E eqs U safety Γ

/-- A checked reduced type can supply the spine. Only the k-th
argument must literally be the caller's own argument. The remaining
slots can differ through a directional cast on the opened domain. -/
theorem occurrence (before : i < j)
    (position : parts.atArg k = .bvar (j.val - 1 - i.val))
    (deps : Earlier shape parts k (j.val - i.val))
    (declared : J ((s.before i.val).map .cdecl ++ Γ)
      (esubst (parts.priorTerms k (j.val - i.val)) (shape.entry k))
      (s.entry i) (.sort u))
    (spine : Pair shape.full inner.args inner.args R)
    (same : inner.atArg k = (x.expand j parts).atArg k)
    (cast : Check.Lift ext pg E eqs U safety Γ
      (shape.opened inner k) (shape.opened (x.expand j parts) k)) :
    Source s x i :=
  .occurrence (inner := inner) (rep := x.expand j parts) k _
    spine (same.trans (point x before position)) cast declared (prefix_fields x before deps)

end Mettapedia.Machines.Places.SpineDomains
