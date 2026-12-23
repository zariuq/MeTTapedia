module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityShapes
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# The complete list of rigid declarations

The registration check covers every entry of the installed object
table. Subsumption is handled after any number of arguments to a
rigid head.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open TypedEquality.Normalization
open TypedEquality (Equal)

namespace Canonical

variable {A : Term 0} {c : DeclName}

def names : List DeclName := [`Nat,`Zero,`Succ,`TagValue,`Tag]

set_option maxHeartbeats 0 in
set_option maxRecDepth 70000 in
theorem listed : (entry.registration.profiles.all fun p => decide (p.1 ∈ names)) := by
  kernel_reflexivity

theorem member {X : Term 0} (rigid : setting.roles c = .rigid)
    (known : extension.constantType c = some X) :
    c ∈ names ∧ base.constantType c = some X := by
  have ne : c ≠ J := by
    intro eq
    rw [eq,declared.role] at rigid
    contradiction
  change (if c = J then some (elimType U U) else base.constantType c) = _ at known
  rw [ite_eq_right ne] at known
  refine ⟨?_,known⟩
  change (DependentFormation.extend Tower.rules entry.registration.profiles).constantType c = _
    at known
  simp only [DependentFormation.extend] at known
  cases h : entry.registration.profiles.lookup c with
  | none => rw [h] at known;cases known
  | some p =>
    obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp h
    have mem : (c,p) ∈ entry.registration.profiles := by rw [eq];simp
    exact of_decide_eq_true (List.all_eq_true.mp listed _ mem)

theorem nat_ground : Ground nat := .inr (.rigid [] (by rfl))

theorem value_ground (x : Term 0) : Ground (value x) :=
  .inr (.rigid [x] (by rfl))

theorem constant (rigid : setting.roles c = .rigid)
    (typed : Has .nil (.const c) A) : Shape A := by
  obtain ⟨X,u,known,valid,hu,le⟩ := TypedEquality.Typed.generation typed
  obtain ⟨mem,found⟩ := member rigid known
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · rw [declarations.2.1] at found
    cases found
    exact .ground (.inl rfl) le
  · rw [declarations.2.2.1] at found
    cases found
    exact .ground nat_ground le
  · rw [declarations.2.2.2.1] at found
    cases found
    exact .unary (B := nat) ⟨u,hu,valid⟩ (fun _ => nat_ground) le
  · rw [declarations.2.2.2.2.1] at found
    cases found
    exact .unary (B := .head U) ⟨u,hu,valid⟩ (fun _ => .inl rfl) le
  · rw [declarations.2.2.2.2.2] at found
    cases found
    exact .unary (B := value (.var 0)) ⟨u,hu,valid⟩ value_ground le

theorem applied {f a : Term 0} (typed : Has .nil (.app f a) A)
    (previous : ∀ {B}, Has .nil f B → Shape B) : Shape A := by
  obtain ⟨_,_,function,argument,le⟩ := TypedEquality.Typed.generation typed
  exact (previous function).applied (Typed.isType (S := setting) function .nil) argument le

theorem spine (rigid : setting.roles c = .rigid) {args : List (Term 0)}
    (typed : Has .nil (appSpine (.const c) args) A) : Shape A := by
  induction args using List.reverseRecOn generalizing A with
  | nil => exact constant rigid typed
  | append_singleton args x ih =>
    rw [appSpine_concat] at typed
    exact applied typed ih

end Canonical

#print axioms Canonical.listed
#print axioms Canonical.spine

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
