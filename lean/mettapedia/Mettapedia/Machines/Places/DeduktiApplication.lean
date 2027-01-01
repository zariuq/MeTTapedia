module

public import Mettapedia.GSLT.Dedukti.Typing
public import Mettapedia.Machines.Places.RepeatedInference
public import Mettapedia.Machines.Places.ShiftOrigin

/-!
# Comparing suspended types in the lambda-Pi calculus modulo rewriting

The binding signature distinguishes application, lambda and product.
Only the second fields of lambda and product bind. Encoding commutes
with lookup through a context and with opening the dependent result.
This allows the same image machine to certify exact types. A comparison
up to a declared equation justifies typing but does not choose the
original syntactic representative.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.Dedukti

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx ctxLookup ctxLookupAux lift subst subst0)
open Mettapedia.GSLT.Dedukti
open ImageAgreement Delayed.BindingTrees RepeatedInference

inductive Label where
  | sort (s : Srt)
  | constant (name : String)
  | app
  | lam
  | pi
  deriving DecidableEq

abbrev Tree := SignatureIndexedABT.Term Label
abbrev View := Binders.View Tree

def encode : Term → Tree
  | .var i => .idx i
  | .srt u => .node (.sort u) .nil
  | .con c => .node (.constant c) .nil
  | .app f a => .node .app (.cons 0 (encode f) (.cons 0 (encode a) .nil))
  | .lam a b => .node .lam (.cons 0 (encode a) (.cons 1 (encode b) .nil))
  | .pi a b => .node .pi (.cons 0 (encode a) (.cons 1 (encode b) .nil))

theorem injective : Function.Injective encode := by
  intro t u
  induction t generalizing u <;> cases u <;> simp only [encode] <;> grind

theorem encode_lift (t : Term) (d k : Nat) :
    encode (lift k d t) = SignatureIndexedABT.Term.lift d k (encode t) := by
  induction t generalizing d with
  | var i =>
    by_cases small : i < d <;> simp [encode, lift, SignatureIndexedABT.Term.lift, small]
  | srt | con => rfl
  | app _ _ ih jh | lam _ _ ih jh | pi _ _ ih jh =>
    simp only [encode, lift, SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift,
      Nat.add_zero, ih, jh]

theorem lift_next (x : Term) (d : Nat) : lift 1 0 (lift d 0 x) = lift (d+1) 0 x := by
  apply injective
  simp only [encode_lift]
  exact ShiftOrigin.combine 0 d 0 1 _ le_rfl (Nat.zero_le _)

theorem encode_subst (x t : Term) (d : Nat) :
    encode (subst d (lift d 0 x) t) =
      SignatureIndexedABT.Term.instantiateAt d (encode x) (encode t) := by
  induction t generalizing d with
  | var i =>
    rcases Nat.lt_trichotomy i d with before | rfl | after
    · simp [subst, encode, SignatureIndexedABT.Term.instantiateAt, before.ne, before,
        Nat.not_lt_of_ge before.le]
    · simp [subst, encode, SignatureIndexedABT.Term.instantiateAt, encode_lift]
    · simp [subst, encode, SignatureIndexedABT.Term.instantiateAt, after.ne', after,
        Nat.not_lt_of_ge after.le]
  | con | srt => rfl
  | app _ _ ih jh =>
    simp only [subst, encode, SignatureIndexedABT.Term.instantiateAt,
      SignatureIndexedABT.Term.Fields.instantiateAt, Nat.add_zero, ih, jh]
  | lam _ _ ih jh | pi _ _ ih jh =>
    simp only [subst, lift_next, encode, SignatureIndexedABT.Term.instantiateAt,
      SignatureIndexedABT.Term.Fields.instantiateAt, Nat.add_zero, ih, jh]

def argument (body arg : Term) : View := ⟨.apply [encode arg], 0, encode body⟩
def variableType (domain : Term) (index : Nat) : View := ⟨.lift (index+1), 0, encode domain⟩
def completed (type : Term) : View := ⟨.apply [], 0, encode type⟩

theorem read_argument (body arg : Term) :
    Images.read (argument body arg) = encode (subst0 arg body) := by
  have zero : lift 0 0 arg = arg := injective ((encode_lift _ _ _).trans (Images.lift_id _ _))
  have noArgs : fill [] 1 (encode body) = encode body :=
    Images.unchanged ⟨.apply [], 1, encode body⟩ (by simp [Images.fixed])
  have eq := encode_subst arg body 0
  rw [zero] at eq
  change fill [encode arg] 0 (encode body) = _
  rw [extend, noArgs, ← eq]
  rfl

theorem read_completed (type : Term) : Images.read (completed type) = encode type :=
  empty _

private theorem lookup (Γ : Ctx) (i depth : Nat) :
    ctxLookupAux depth Γ i = Γ[i]?.map (lift (i + depth + 1) 0) := by
  induction Γ generalizing i depth with
  | nil => simp [ctxLookupAux]
  | cons a Γ ih =>
    cases i with
    | zero => simp [ctxLookupAux]
    | succ i =>
      rw [ctxLookupAux, ih, List.getElem?_cons_succ]
      rw [show i + (depth + 1) + 1 = i.succ + depth + 1 by omega]

theorem read_variable {Γ : Ctx} {i : Nat} {domain : Term} (atSite : Γ[i]? = some domain) :
    (ctxLookup Γ i).map encode = some (Images.read (variableType domain i)) := by
  simp only [ctxLookup, lookup, atSite, Option.map_some, Nat.add_zero, encode_lift]
  rfl

variable {State : Type} (memo : History View State)
    (safe : memo.hits ⊆ Images.machine.earlyRegion)
    {profile : LFProfile.Profile} {theory : Theory} {Γ : Ctx} {f arg dom body wanted : Term}

include safe in
theorem exact_result {space fuel : Nat}
    (yes : Images.machine.attempt memo space fuel (argument body arg) (completed wanted) = true) :
    subst0 arg body = wanted := by
  have eq := Images.machine.attempt_sound memo safe yes
  change Images.read (argument body arg) = Images.read (completed wanted) at eq
  rw [read_argument, read_completed] at eq
  exact injective eq

include safe in
theorem application {space fuel : Nat}
    (function : HasType profile theory Γ f (.pi dom body))
    (input : HasType profile theory Γ arg dom)
    (yes : Images.machine.attempt memo space fuel (argument body arg) (completed wanted) = true) :
    HasType profile theory Γ (.app f arg) wanted := by
  rw [← exact_result memo safe yes]
  exact .app function input

include safe in
theorem variable_at {space fuel i : Nat} (atSite : Γ[i]? = some dom)
    (yes : Images.machine.attempt memo space fuel (variableType dom i) (completed wanted) = true) :
    HasType profile theory Γ (.var i) wanted := by
  have eq := Images.machine.attempt_sound memo safe yes
  change Images.read (variableType dom i) = Images.read (completed wanted) at eq
  rw [read_completed] at eq
  have actual := read_variable atSite
  rw [eq] at actual
  obtain ⟨A, found, equal⟩ := Option.map_eq_some_iff.mp actual
  rw [← injective equal]
  exact .var found

theorem by_conversion {sort : Srt}
    (function : HasType profile theory Γ f (.pi dom body))
    (input : HasType profile theory Γ arg dom)
    (converts : Conv theory (subst0 arg body) wanted)
    (formed : HasType profile theory Γ wanted (.srt sort)) :
    HasType profile theory Γ (.app f arg) wanted :=
  .conv (.app function input) converts formed

/-- Only a materialized expected type can supply the stored result.
The binder cutoff alone need not vanish for an empty row. -/
def representative : Access (Images.machine (H := Label)) where
  available v :=
    match v.action with
    | .apply [] | .lift 0 => some v.term
    | _ => none
  sound := by
    rintro ⟨a, d, x⟩ t ok
    cases a with
    | apply row =>
      cases row with
      | nil =>
        cases ok
        exact (Images.unchanged ⟨.apply [], d, x⟩ (by simp [Images.fixed])).symm
      | cons => contradiction
    | lift k =>
      cases k with
      | zero => cases ok; exact (Images.lift_id d x).symm
      | succ => contradiction

include safe in
theorem second_visit (limit : Nat) (body arg term : Term) (prior next : View) :
    let source := argument body arg
    let infer := fun _ : Unit => (encode (subst0 arg body), term)
    let opened := Slot.fresh.enter infer (representative.hint memo limit source prior term)
    opened.enter infer (representative.hint memo limit source next term) =
      .known (encode (subst0 arg body), term) := by
  rw [← read_argument]
  exact representative.second memo safe _ _ _ _ _

/-- A declared rewrite supplies the conversion, but its right side
cannot be substituted for the exact inferred representative. -/
theorem differing_representatives :
    Conv Example.withRule (subst0 (.con "Q") (.con "P")) (.pi (.con "Q") (.con "Q")) ∧
    encode (subst0 (.con "Q") (.con "P")) ≠ encode (.pi (.con "Q") (.con "Q")) := by
  exact ⟨Example.conv_P, by intro eq; cases injective eq⟩

def callContext : Ctx := [.con "Q", .pi (.con "Q") (.con "P")]

/-- The same well-scoped application is accepted at both types. The
first is the result of substitution into the actual function type. -/
theorem typed_counterexample :
    LambdaPiModulo Example.withRule callContext (.app (.var 1) (.var 0)) (.con "P") ∧
    LambdaPiModulo Example.withRule callContext (.app (.var 1) (.var 0))
      (.pi (.con "Q") (.con "Q")) := by
  have fn : LambdaPiModulo Example.withRule callContext (.var 1)
      (.pi (.con "Q") (.con "P")) := .var rfl
  have arg : LambdaPiModulo Example.withRule callContext (.var 0) (.con "Q") := .var rfl
  exact ⟨.app fn arg, by_conversion fn arg Example.conv_P (Example.type_arrow _)⟩

include safe in
theorem conversion_needs_marker (limit : Nat) :
    representative.hint memo limit (argument (.con "P") (.var 0))
      (completed (.pi (.con "Q") (.con "Q"))) (Term.app (.var 1) (.var 0)) = none := by
  have no : Images.machine.attempt memo limit limit (argument (.con "P") (.var 0))
      (completed (.pi (.con "Q") (.con "Q"))) ≠ true := by
    intro hit
    cases exact_result memo safe hit
  rw [Access.hint, ite_eq_right no]

/-- The name of the raw expected body may be retained whenever its
actual slot images leave precisely its own free slots fixed. -/
theorem reusable_iff (v : View) :
    Images.read v = v.term ↔
      ∀ i ∈ SupportShape.support v.term, SupportShape.assignment v i = .idx i := by
  rw [SupportShape.read_view]
  have same := SupportShape.image_iff (s := v.term) (t := v.term) rfl
    (SupportShape.assignment v) SignatureIndexedABT.Term.idx
  rw [SignatureIndexedABT.Term.substituteMany_ids] at same
  rw [same, SupportShape.images, SupportShape.images, List.map_inj_left]

end Mettapedia.Machines.Places.Dedukti
