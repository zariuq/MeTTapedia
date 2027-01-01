module

public import Mettapedia.Machines.Places.SpineDomains
public import Mettapedia.Languages.Lean.Spec.ClosureAdmission

/-!
# Reading an argument type out of a checked application

A checked application certifies its arguments at their opened domains.
This is useful in two directions. A caller can use an earlier prefix
when instantiating a declaration. A later checked type may itself be
an application whose spine supplies an earlier argument of that caller.
The checks of the certificate must be available independently of the
obligation being discharged.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.SpineDomains

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Closures
open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Machines.Places.SpineCongruence
open Mettapedia.Machines.Places.TelescopeFormation

variable {n m : Nat} {s : Signature n} {x : Row n} {j : Fin n}

def Signature.entry (s : Signature n) (i : Fin n) := (s.raw i).instL s.us

def Signature.before (s : Signature n) (k : Nat) :=
  telescopePrefix (s.domains.map (·.instL s.us)) k

def Row.values (x : Row n) (k : Nat) := (x.args.take k).reverse

def Row.atPrefix (x : Row n) (k : Nat) := lookup (x.values k) 0

theorem opened_value (s : Signature n) (x : Row n) (i : Fin n) :
    s.opened x i = esubst (x.atPrefix i.val) (s.entry i) := by
  rw [Signature.opened,finite_read,Subst.liftAt_zero]
  rfl

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}

local notation "J" => TypedDefEq ext pg E eqs U safety
local notation "Slot" => At ext pg E eqs U safety Γ
local notation "Pair" => ComparedLeftSpine ext pg E eqs U safety Γ
local notation "Fill" => GeneralFilling ext pg E eqs U safety Γ

/-- All the arguments of the original request up to but excluding i
are sufficient to instantiate a derivation made in that prefix. -/
theorem fill_before (i : Fin n) (prior : ∀ j, j < i → Slot s x x j) :
    Fill (s.before i.val) (x.values i.val) := by
  obtain ⟨B,h⟩ := assemble (Nat.le_of_lt i.isLt) (fun j lt => prior j lt)
  have size : (x.args.take i.val).length = i.val := by simp [x.size,Nat.le_of_lt i.isLt]
  unfold Signature.full at h
  rw [Expr.instL_forallTel] at h
  have limit : (x.args.take i.val).length ≤ (s.domains.map (·.instL s.us)).length := by
    rw [size,List.length_map]
    exact Nat.le_trans (Nat.le_of_lt i.isLt) s.bound
  have fit := h.toGeneralFilling_left limit
  rw [size] at fit
  exact fit

/-- Extract the checked spine from the ordinary syntactic inferencer.
There is no second call to inference at any argument. The remaining
depth for the operator is determined by the length of the spine. -/
theorem from_inference (pg : ProjGuardPolicy) (eqs : Equation → Prop)
    {f R : Expr} {depth : Nat} {args : List Expr}
    (found : infer ext E U safety depth Γ (f.appN args) = some R) :
    ∃ T, infer ext E U safety (depth - args.length) Γ f = some T ∧
      ComparedLeftSpine ext pg E eqs U safety Γ T args args R := by
  induction args using List.reverseRecOn generalizing depth R with
  | nil => exact ⟨_,found,.stop⟩
  | append_singleton args a ih =>
    cases depth with
    | zero => contradiction
    | succ depth =>
      rw [Expr.appN_append,Expr.appN_cons,Expr.appN_nil,infer] at found
      split at found
      next A B fn =>
        split at found
        next arg =>
          cases found
          obtain ⟨T,head,earlier⟩ := ih fn
          refine ⟨T,?_,earlier.snoc (infer_sound arg)⟩
          simpa only [List.length_append,List.length_cons,List.length_nil,
            Nat.succ_sub_succ_eq_sub] using head
        next => contradiction
      next => contradiction

theorem typed_argument {f R : Expr} {depth : Nat}
    (head : infer ext E U safety (depth - n) Γ f = some s.full)
    (found : infer ext E U safety depth Γ (f.appN x.args) = some R) (i : Fin n) :
    Slot s x x i := by
  obtain ⟨T,known,spine⟩ := from_inference pg eqs found
  rw [x.size,head] at known
  cases known
  exact individual spine i

/-- Read D through two rows. Only the free positions of D need match.
This is also necessary for literal equality, including under binders. -/
theorem reads_through (outer : Row n) (i : Fin n) (shape : Signature m) (inner : Row m)
    (k : Fin m) (template : Subst) :
    shape.opened inner k =
      (esubst template (shape.entry k)).substAll (outer.values i.val) 0 ↔
    ∀ q ∈ slots (shape.entry k),
      inner.atPrefix k.val q = esubst (outer.atPrefix i.val) (template q) := by
  rw [opened_value,finite_read,Subst.liftAt_zero,esubst_comp,slots_read]
  simp only [List.map_inj_left,Row.atPrefix]

/-- Cast through a stored equality in the earlier context. This permits
dependent arguments, including an unused sibling with an unrelated value. -/
theorem exposed {shape : Signature m} {inner : Row m} {R : Expr}
    (closed : EnvClosed E eqs) (i : Fin n) (prior : ∀ j, j < i → Slot s x x j)
    (spine : Pair shape.full inner.args inner.args R) (k : Fin m)
    (literal : inner.atArg k = x.atArg i)
    {u : VLevel} (template : Subst)
    (declared : J ((s.before i.val).map .cdecl ++ Γ) (esubst template (shape.entry k))
      (s.entry i) (.sort u))
    (reads : ∀ q ∈ slots (shape.entry k),
      inner.atPrefix k.val q = esubst (x.atPrefix i.val) (template q)) :
    Slot s x x i := by
  have innerTyping := individual (s := shape) (x := inner) (y := inner) spine k
  unfold At at innerTyping
  rw [literal,(reads_through x i shape inner k template).mpr reads] at innerTyping
  have opened := (fill_before i prior).substitute_top closed declared
  exact .defeqDF opened innerTyping

end Mettapedia.Machines.Places.SpineDomains
