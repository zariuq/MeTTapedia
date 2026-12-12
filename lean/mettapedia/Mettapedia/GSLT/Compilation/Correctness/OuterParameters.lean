module

public import Mettapedia.GSLT.Compilation.Correctness.FiniteAssignments

/-!
# Outer parameters of an inference under fresh names

An inference is quantified before its scopes open. A value obtained
inside a premise may instantiate an outer formal exactly when it is
independent of the newly opened names. This is a question about a
renaming action. No inspection of the syntax of a value is required.

At arity k the first k positions are explicit arguments. Only the next
n positions are fresh. The argument positions remain available, including
in a closure that returns its first argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OuterParameters

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open FiniteAssignments (Same Finitary)

abbrev shift (n : Nat) := fun i : Nat => i + n
abbrev lower (n : Nat) := fun i : Nat => i - n

/-- Retract the extension, retaining all explicit arguments. The
choice of image for a new name is immaterial on independent values. -/
theorem retract (k n : Nat) :
    (fun i => liftK k (lower n) (liftK k (shift n) i)) = fun i => i := by
  funext i
  simp only [liftK, lower, shift]
  split_ifs <;> omega

theorem outside (k n i : Nat) (old : i < k ∨ k+n ≤ i) :
    liftK k (shift n) (liftK k (lower n) i) = i := by
  simp only [liftK, lower, shift]
  split_ifs <;> omega

theorem reaches (k n i : Nat) :
    liftK k (shift n) i < k ∨ k+n ≤ liftK k (shift n) i := by
  simp only [liftK, shift]
  split <;> omega

variable (M : Model)

/-- Two renamings may differ on the new positions only. -/
def Independent (k n : Nat) (v : M.Val) : Prop :=
  ∀ f g : Nat → Nat, (∀ i, i < k ∨ k+n ≤ i → f i = g i) → M.ren f v = M.ren g v

theorem independent_iff (k n : Nat) (v : M.Val) :
    Independent M k n v ↔ M.ren (liftK k (shift n)) (M.ren (liftK k (lower n)) v) = v := by
  constructor
  · intro h
    rw [← M.ren_comp,h _ (fun i => i) (outside k n),M.ren_id]
  · intro e f g agree
    have same : (fun i => f (liftK k (shift n) i)) = (fun i => g (liftK k (shift n) i)) :=
      funext fun i => agree _ (reaches k n i)
    rw [← e,← M.ren_comp (liftK k (shift n)) f,← M.ren_comp (liftK k (shift n)) g,same]

theorem original (k n : Nat) (v : M.Val) :
    M.ren (liftK k (lower n)) (M.ren (liftK k (shift n)) v) = v := by
  rw [← M.ren_comp,retract,M.ren_id]

theorem unique_preimage (k n : Nat) (v : M.Val) :
    Independent M k n v ↔ ∃! u, M.ren (liftK k (shift n)) u = v := by
  constructor
  · intro h
    refine ⟨_,(independent_iff M k n v).mp h,?_⟩
    intro w e
    rw [← e,original]
  · rintro ⟨w,rfl,_⟩
    rw [independent_iff,original]

def recover [DecidableEq M.Val] (k n : Nat) (v : M.Val) : Option M.Val :=
  let u := M.ren (liftK k (lower n)) v
  if M.ren (liftK k (shift n)) u = v then some u else none

theorem recover_iff [DecidableEq M.Val] (k n : Nat) (v u : M.Val) :
    recover M k n v = some u ↔ M.ren (liftK k (shift n)) u = v := by
  constructor
  · simp only [recover]
    split
    · intro h
      rwa [← Option.some.inj h]
    · simp
  · rintro rfl
    simp [recover,original]

theorem declines [DecidableEq M.Val] (k n : Nat) (v : M.Val) :
    recover M k n v = none ↔ ¬ Independent M k n v := by
  rw [independent_iff]
  simp [recover]

#print axioms unique_preimage
#print axioms recover_iff

/-- Restricting a formal and then weakening must preserve each inspected
binding. The test only needs equality of values, at their own arities. -/
def check [DecidableEq M.Val] (n : Nat) (a : Assign M.Val) (keys : List String) : Bool :=
  keys.all fun x => match a x with
    | none => true
    | some (k,v) => (recover M k n v).isSome

def extension (n : Nat) (a : Assign M.Val) : Assign M.Val :=
  (a.ren M.ren (lower n)).ren M.ren (shift n)

theorem retract_assignment (n : Nat) (a : Assign M.Val) :
    (a.ren M.ren (shift n)).ren M.ren (lower n) = a := by
  rw [← Assign.ren_comp]
  have e : (fun i => lower n (shift n i)) = fun i => i := by
    funext i
    exact Nat.add_sub_cancel i n
  rw [e,Assign.ren_id]

theorem check_iff [DecidableEq M.Val] (n : Nat) (a : Assign M.Val) (keys : List String) :
    check M n a keys = true ↔ ∀ x ∈ keys, extension M n a x = a x := by
  rw [check,List.all_eq_true]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  unfold extension Assign.ren
  cases h : a x with
  | none => simp
  | some pair =>
    rcases pair with ⟨k,v⟩
    simp [recover]

theorem check_exists [DecidableEq M.Val] (n : Nat) (a : Assign M.Val) (keys : List String) :
    check M n a keys = true ↔ ∃ b : Assign M.Val, ∀ x ∈ keys, b.ren M.ren (shift n) x = a x := by
  rw [check_iff]
  constructor
  · intro h
    exact ⟨a.ren M.ren (lower n),h⟩
  · rintro ⟨b,h⟩ x hx
    have e : extension M n (b.ren M.ren (shift n)) = b.ren M.ren (shift n) := by
      unfold extension
      rw [retract_assignment]
    have eq := congrFun e x
    unfold extension Assign.ren at eq ⊢
    rw [← show (b.ren M.ren (shift n)) x = a x from h x hx]
    exact eq

variable {ds : List Declaration} {r : Inference} {j : Judgment M ds}

/-- A successful finite check transports the entire instance. All
observations are made after weakening back to the original context.
These include the ordered premises, local hypotheses and both operands
of every equation or reduction in its lexical scope. -/
theorem finite_instance [DecidableEq M.Val] (finite : Finitary M)
    (n : Nat) (u : Instance M ds r j) :
    ∃ keys, check M n u.assign keys = true →
      ∃ (j' : Judgment M ds) (v : Instance M ds r j'),
        actJ M ds (shift n) j' = j ∧ Same ds r u.assign (v.ren (shift n)).assign := by
  obtain ⟨keys,support⟩ := FiniteAssignments.finite_reads finite ds r u.assign
  refine ⟨keys,fun h => ?_⟩
  let v := u.ren (lower n)
  have same : Same ds r u.assign (v.ren (shift n)).assign :=
    support _ ((check_iff M n u.assign keys).mp h)
  exact ⟨_,v,Option.some.inj ((v.ren (shift n)).concl.symm.trans (same.conclusion.trans u.concl)),same⟩

/-- Without restricting the set of observations, the entire inference
is in the image precisely when the assignment survives the round trip. -/
theorem instance_iff (n : Nat) (u : Instance M ds r j) :
    extension M n u.assign = u.assign ↔
      ∃ (j' : Judgment M ds) (v : Instance M ds r j'),
        actJ M ds (shift n) j' = j ∧ HEq (v.ren (shift n)) u := by
  constructor
  · intro h
    let v := u.ren (lower n)
    have same : (v.ren (shift n)).assign = u.assign := h
    have e : actJ M ds (shift n) (actJ M ds (lower n) j) = j :=
      Option.some.inj ((v.ren (shift n)).concl.symm.trans (by rw [same,u.concl]))
    exact ⟨_,v,e,Instance.heq e same⟩
  · rintro ⟨j',v,rfl,h⟩
    cases eq_of_heq h
    change extension M n (v.assign.ren M.ren (shift n)) = v.assign.ren M.ren (shift n)
    unfold extension
    rw [retract_assignment]

#print axioms check_exists
#print axioms finite_instance
#print axioms instance_iff

section Variables

/- A model with distinct variables that commute with renaming. -/
variable (var : Nat → M.Val) (inj : Function.Injective var)
    (natural : ∀ f i, M.ren f (var i) = var (f i))

include inj natural in
theorem independent_var (k n i : Nat) :
    Independent M k n (var i) ↔ i < k ∨ k+n ≤ i := by
  rw [independent_iff,natural,natural,inj.eq_iff]
  constructor
  · intro e
    simpa only [e] using reaches k n (liftK k (lower n) i)
  · exact outside k n i

include inj natural in
theorem parameter_or_capture :
    Independent M 1 1 (var 0) ∧ ¬ Independent M 0 1 (var 0) := by
  rw [independent_var M var inj natural,independent_var M var inj natural]
  omega

include natural in
theorem old_name [DecidableEq M.Val] (k n i : Nat) :
    recover M k n (var (i+n+k)) = some (var (i+k)) := by
  rw [recover_iff,natural,liftK_add]

end Variables

#print axioms parameter_or_capture
#print axioms old_name

end Mettapedia.GSLT.Compilation.Correctness.OuterParameters
