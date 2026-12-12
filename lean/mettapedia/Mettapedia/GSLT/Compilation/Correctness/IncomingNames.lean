module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedValues
public import Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

/-!
# Opening a closed proposal in the caller's context

The list of incoming operands runs from the outermost to the innermost.
Its entries can be arbitrary terms. In particular, two adjacent entries
need not have consecutive names. One beta step per operand implements
the simultaneous context substitution exactly, including under binders.

Every finite set of scoped value requests can therefore share one finite
supply of closed expressions at a visit. Only the syntax of a proposal
is being generated. Its formation is checked separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IncomingNames

open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open ContextSubstitution (Assignment lift substitute single substitute_single_eq_instantiateBVar
  substitute_id substitute_comp lift_lift)
open Substitution (instantiateBVar liftBVars)
open CaptureBindingSpec (shiftAssignment substitute_shiftAssignment)
open ScopedValues (Heads Generated supply)

def abstractOver : Nat → Pattern → Pattern
  | 0, t => t
  | n+1, t => .lambda none (abstractOver n t)

def applyTo : Pattern → List Pattern → Option Pattern
  | t, [] => some t
  | .lambda _ body, v :: vs => applyTo (instantiateBVar v body) vs
  | _, _ :: _ => none

/-- Index zero denotes the innermost of the received names. -/
def assign (args : List Pattern) : Assignment := fun i =>
  if _h : i < args.length then args[args.length - (i+1)]
  else .bvar (i-args.length)

theorem abstract_subst (n : Nat) (σ : Assignment) (t : Pattern) :
    substitute σ (abstractOver n t) = abstractOver n (substitute (lift n σ) t) := by
  induction n generalizing σ with
  | zero => simp [abstractOver]
  | succ n ih =>
    rw [abstractOver,substitute,ih,lift_lift,Nat.add_comm 1,abstractOver]

theorem cancel (xs : List Pattern) (t : Pattern) :
    substitute (assign xs) (liftBVars 0 xs.length t) = t := by
  rw [← substitute_shiftAssignment,substitute_comp]
  have e : (fun i => substitute (assign xs) (shiftAssignment 0 xs.length i)) = Pattern.bvar := by
    funext i
    simp [shiftAssignment,substitute,assign]
  rw [e,substitute_id]

theorem assign_cons (x : Pattern) (xs : List Pattern) :
    (fun i => substitute (assign xs) (lift xs.length (single x) i)) = assign (x :: xs) := by
  funext i
  by_cases lt : i < xs.length
  · have eq : (x :: xs).length - (i+1) = (xs.length - (i+1))+1 := by simp; omega
    rw [lift,ite_eq_left lt,substitute,assign,assign,dite_eq_left lt,
        dite_eq_left (show i < (x :: xs).length by simp; omega)]
    simp only [eq,List.getElem_cons_succ]
  · rw [lift,ite_eq_right lt]
    cases e : i - xs.length with
    | zero =>
      have same : i = xs.length := by omega
      subst i
      rw [single,cancel]
      simp [assign]
    | succ k =>
      rw [single,liftBVars]
      simp only [Nat.zero_le,ite_true,substitute,assign,List.length_cons]
      rw [dite_eq_right (by omega),dite_eq_right (by omega)]
      congr 1
      omega

/-- Sequential opening agrees with capture-avoiding simultaneous
substitution throughout the entire pattern language. -/
theorem apply_abstract (t : Pattern) (args : List Pattern) :
    applyTo (abstractOver args.length t) args = some (substitute (assign args) t) := by
  induction args generalizing t with
  | nil =>
    have e : assign [] = Pattern.bvar := by funext i; simp [assign]
    rw [e,substitute_id]
    rfl
  | cons x xs ih =>
    rw [List.length_cons,abstractOver,applyTo,← substitute_single_eq_instantiateBVar,
      abstract_subst,ih,substitute_comp,assign_cons]

#print axioms apply_abstract

variable {ops : Heads}

theorem close_iff (d k : Nat) (t : Pattern) :
    Generated ops d (abstractOver k t) ↔ Generated ops (d+k) t := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [abstractOver,Nat.add_succ,← Nat.succ_add,← ih]
    constructor
    · intro h
      cases h with
      | lam body => exact body
    · exact .lam

theorem abstraction_available (t : Pattern) (args : List Pattern) :
    (∃ limit, abstractOver args.length t ∈ supply ops limit) ↔ Generated ops args.length t := by
  rw [ScopedValues.supplied,close_iff,Nat.zero_add]

/-- Recognize a closure whose initial lambdas bind the supplied
operands. These positions are fixed before any call-by-value reduction. -/
def bodyAt : Nat → Pattern → Option Pattern
  | 0, t => some t
  | k+1, .lambda none body => bodyAt k body
  | _, _ => none

theorem body_iff (d : Nat) (v t : Pattern) :
    bodyAt d v = some t ↔ v = abstractOver d t := by
  induction d generalizing v with
  | zero => simp [bodyAt,abstractOver]
  | succ k ih =>
    cases v with
    | lambda name body =>
      cases name <;> simp [bodyAt,abstractOver,ih]
    | _ => simp [bodyAt,abstractOver]

def openSupply (ops : Heads) (args : List Pattern) (limit : Nat) :=
  (supply ops limit).filterMap fun v =>
    (bodyAt args.length v).bind fun _ => applyTo v args

theorem opens_iff (p : Pattern) (args : List Pattern) (limit : Nat) :
    p ∈ openSupply ops args limit ↔
      ∃ t, abstractOver args.length t ∈ supply ops limit ∧ p = substitute (assign args) t := by
  constructor
  · intro mem
    obtain ⟨v,hv,opened⟩ := List.mem_filterMap.mp mem
    obtain ⟨t,shape,reduced⟩ := Option.bind_eq_some_iff.mp opened
    obtain rfl := (body_iff ..).mp shape
    rw [apply_abstract] at reduced
    exact ⟨t,hv,(Option.some.inj reduced).symm⟩
  · rintro ⟨t,h,rfl⟩
    exact List.mem_filterMap.mpr ⟨_,h,Option.bind_eq_some_iff.mpr
      ⟨t,(body_iff ..).mpr rfl,apply_abstract t args⟩⟩

theorem image (p : Pattern) (args : List Pattern) :
    (∃ limit, p ∈ openSupply ops args limit) ↔
      ∃ t, Generated ops args.length t ∧ p = substitute (assign args) t := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨t,mem,eq⟩ := (opens_iff ..).mp h
    exact ⟨t,(abstraction_available ..).mp ⟨k,mem⟩,eq⟩
  · rintro ⟨t,formed,rfl⟩
    obtain ⟨k,mem⟩ := (abstraction_available ..).mpr formed
    exact ⟨k,(opens_iff ..).mpr ⟨t,mem,rfl⟩⟩

/-- Different premises can have different, possibly disjoint contexts.
All of their finite needs can be served in one round in one visit. -/
theorem fair_scopes (language : Nat → Heads) {unit : Nat} (positive : 0 < unit)
    (visit : Nat) (jobs : List (List Pattern × Pattern))
    (valid : ∀ q ∈ jobs, Generated (language visit) q.1.length q.2) :
    ∃ limit, (∀ q ∈ jobs, substitute (assign q.1) q.2 ∈ openSupply (language visit) q.1 limit) ∧
      ∀ work, ∃ n, ∀ b ≥ n, ∃ t ∈ ScopedValues.round unit b,
        t.visit = visit ∧ t.limit = limit ∧ work ≤ t.work := by
  let values := jobs.map fun q => abstractOver q.1.length q.2
  have closed : ∀ t ∈ values, Generated (language visit) 0 t := by
    intro t h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    rw [close_iff,Nat.zero_add]
    exact valid q hq
  obtain ⟨k,cover,fair⟩ := ScopedValues.fair language positive visit values closed
  refine ⟨k,fun q hq => (opens_iff ..).mpr ⟨q.2,cover ?_,rfl⟩,fair⟩
  exact List.mem_map.mpr ⟨q,hq,rfl⟩

theorem two_arguments (x y : Pattern) :
    applyTo (abstractOver 2 (.bvar 1)) [x,y] = some x ∧
    applyTo (abstractOver 2 (.bvar 0)) [x,y] = some y := by
  change applyTo (abstractOver [x,y].length _) [x,y] = _ ∧
    applyTo (abstractOver [x,y].length _) [x,y] = _
  rw [apply_abstract,apply_abstract]
  simp [substitute,assign]

/-- Opening a generated body cannot introduce a free name that was
absent from its operands, even in a deeply nested subterm. -/
theorem support {args : List Pattern} {p : Pattern} {limit : Nat}
    (seen : p ∈ openSupply ops args limit) :
    p.freeFvarNames ⊆ args.flatMap Pattern.freeFvarNames := by
  obtain ⟨t,formed,rfl⟩ := (image ..).mp ⟨limit,seen⟩
  intro name used
  apply ContextSubstitution.substitute_free_within _ t (assign args) _ _ name used
  · intro i x occurs
    unfold assign at occurs
    split at occurs
    · exact List.mem_flatMap.mpr ⟨_,List.getElem_mem _,occurs⟩
    · cases occurs
  · rw [Substitution.ground_free_names t _ (ScopedValues.ground _ formed)]
    simp

/-- Every incoming name can be returned. No unlisted name can.
Neither consecutiveness nor an ordering on the names is required. -/
theorem name_iff (ops : Heads) (xs : List String) (x : String) :
    (∃ limit, Pattern.fvar x ∈ openSupply ops (xs.map Pattern.fvar) limit) ↔ x ∈ xs := by
  constructor
  · rintro ⟨_,seen⟩
    have mem := support seen (show x ∈ (Pattern.fvar x).freeFvarNames from List.mem_cons_self)
    simpa [List.flatMap_map,Function.comp_def,Pattern.freeFvarNames] using mem
  · intro mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    have hi := i.isLt
    have lt : xs.length - (i.val+1) < (xs.map Pattern.fvar).length := by
      rw [List.length_map]
      omega
    refine (image ..).mpr ⟨.bvar (xs.length - (i.val+1)),.var lt,?_⟩
    rw [substitute,assign,dite_eq_left lt]
    rw [List.getElem_map]
    have e : xs.length - (xs.length - (i.val+1) + 1) = i.val := by omega
    simp [e]

theorem sibling_gap (ops : Heads) :
    (∃ k, Pattern.fvar "later" ∈ openSupply ops [.fvar "later"] k) ∧
    ¬ ∃ k, Pattern.fvar "earlier" ∈ openSupply ops [.fvar "later"] k := by
  exact ⟨(name_iff ops ["later"] "later").mpr (by simp),
    fun h => (by decide : "earlier" ∉ ["later"]) ((name_iff ops ["later"] "earlier").mp h)⟩

#print axioms image
#print axioms fair_scopes
#print axioms two_arguments
#print axioms support
#print axioms name_iff
#print axioms sibling_gap

end Mettapedia.GSLT.Compilation.Correctness.IncomingNames
