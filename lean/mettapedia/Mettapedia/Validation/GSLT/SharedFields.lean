module

public import Mettapedia.Validation.GSLT.VerifiedFields
public import Mettapedia.GSLT.Compilation.Correctness.ContextualInd

/-!
# Checking closed applications without expanding their shared subterms

A field can contain both children of a repeated squaring or transitivity
construction. Its tree can be exponentially larger than the submitted
term table. Each application retains the actual term and a derivation
of its type. Reusing the result requires the same term and type, in
the same theory. A scope, a variable or a binder cannot be obtained
from the table of closed applications.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.SharedFields

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments
open FormationSensitive (Typing)

def pair {p q r : Prop} (x : Decidable p) (y : Unit → Decidable q) (parts : r ↔ p ∧ q) :
    Decidable r :=
  match x with
  | isFalse no => isFalse fun e => no (parts.mp e).1
  | isTrue yes =>
    match y () with
    | isFalse no => isFalse fun e => no (parts.mp e).2
    | isTrue ok => isTrue (parts.mpr ⟨yes,ok⟩)

/-- The pointer test is only a shortcut for proven equality. It is
performed again on each part of an application. -/
def sameTerm : {n : Nat} → (a b : Term n) → Decidable (a = b) := fun {_} a b =>
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a,b with
    | .app f x,.app g y => pair (sameTerm f g) (fun _ => sameTerm x y) (by simp)
    | .lam x,.lam y => match sameTerm x y with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (fun eq => h (Tm.lam.inj eq))
    | x,y => inferInstanceAs (Decidable (x = y))
termination_by structural _ a _ => a

variable (e : Entry)

structure Object where
  value : Term 0
  type : Term 0
  typed : Typing (rules e) .nil value type

abbrev Known := List (Object e)

def objectAt (x : Term 0) (a : Term 0) (o : Object e) :
    Option (PLift (Typing (rules e) .nil x a)) := do
  let .isTrue ht := sameTerm o.type a | none
  let .isTrue hv := sameTerm o.value x | none
  return ⟨hv ▸ ht ▸ o.typed⟩

def apply (f x : Object e) : Option (Object e) := do
  match h : f.type with
  | .pi a b =>
    let .isTrue arg := sameTerm x.type a | none
    return ⟨.app f.value x.value,inst0 x.value b,.appElim (h ▸ f.typed) (arg ▸ x.typed)⟩
  | _ => none

def constant (fuel : Nat) (c : Lean.Name) : Option (Object e) := do
  let some a := (rules e).constantType c | none
  let verified ← VerifiedFields.make e fuel (.field .nil (.const c) a)
  have holds := (Check.verify_iff e _).mp ⟨verified.data,verified.valid⟩
  return ⟨.const c,a,((DependentFormation.answers_iff _).mp holds).typing⟩

/-- Assemble the registered operator in its declared argument order.
Compare with the exact source reader to account for permutations at
declaration replacement and to reject a change of arity. -/
def call (fuel : Nat) (label : String) (args : List (Object e)) : Option (Object e) := do
  let op ← constructor e label
  let expected ← readHead e label (args.map (·.value))
  let head ← constant e fuel op.name
  let actual ← args.foldlM (apply e) head
  let .isTrue _ := sameTerm expected actual.value | none
  return actual

def certified (fuel : Nat) (cache : Known e) : (q : Check) →
    Option (PLift (DependentFormation.Answers (program e) q.answer))
  | @Check.field 0 .nil x a => do
    let hit ← cache.findSome? (objectAt e x a)
    return ⟨(DependentFormation.answers_iff _).mpr ⟨.nil,hit.down⟩⟩
  | @Check.field (_+1) .. => none
  | .scope Γ => do
    let known ← VerifiedFields.make e fuel (.scope Γ)
    return ⟨(Check.verify_iff e (.scope Γ)).mp ⟨known.data,known.valid⟩⟩

def validate (fuel : Nat) (cache : Known e) :
    (qs : List Check) → Option (PLift (Valid e qs))
  | [] => some ⟨fun _ h => False.elim (List.not_mem_nil h)⟩
  | q :: qs => do
    let a ← certified e fuel cache q
    let b ← validate fuel cache qs
    return ⟨by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | later
      · exact a.down
      · exact b.down _ later⟩

theorem call_typed {fuel : Nat} {label : String} {args : List (Object e)} {o : Object e}
    (checked : call e fuel label args = some o) :
    readHead e label (args.map (·.value)) = some o.value ∧
    DependentFormation.Answers (program e) (Check.field .nil o.value o.type).answer := by
  refine ⟨?_,(DependentFormation.answers_iff _).mpr ⟨.nil,o.typed⟩⟩
  simp only [call,bind,Option.bind_eq_some_iff] at checked
  obtain ⟨_,_,expected,read,_,_,actual,_,row⟩ := checked
  split at row <;> try contradiction
  rename_i h _
  cases row
  exact read.trans (congrArg some h)

#print axioms call_typed

end Mettapedia.Validation.GSLT.SharedFields
