module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Dispatch

/-!
# Coverage of a function defined by constructor cases

Check the outer pattern of every applicable unary equation. A
successful invocation then belongs to a listed constructor and has
its prescribed number of fields. A wildcard or a list decomposition
would require a different proof and fails this check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open SpaceSemantics (Equation)

abbrev ConstructorSet := List (String × Nat)

def acceptsPattern (allowed : ConstructorSet) : Atom → Bool
  | .expression (.symbol tag :: fields) =>
      tag != "cons" && allowed.contains (tag,fields.length)
  | _ => false

def constructorCases (p : Program) (head : String) (allowed : ConstructorSet) : Bool :=
  p.equations.all fun eq => eq.head != head || match eq.arguments with
    | [pat] => acceptsPattern allowed pat
    | _ => true

theorem Invokes.constructor {p : Program} {s t : State} {head : String} {x a : Atom}
    {allowed : ConstructorSet}
    (distinct : separated p.equations = true) (fn : FunctionAt p head 1)
    (check : constructorCases p head allowed = true) (run : Invokes p s head [x] t [a]) :
    ∃ tag fields, x = form tag fields ∧ (tag,fields.length) ∈ allowed := by
  obtain ⟨⟨name,params,body⟩,mem,rfl,b,matched,_⟩ := run.matched distinct fn
  have ok := List.all_eq_true.mp check _ mem
  have arity := Eval.matchValues_length matched
  obtain ⟨pat,rfl⟩ := List.length_eq_one_iff.mp arity
  have only : acceptsPattern allowed pat = true := by simpa using ok
  cases SpaceSemantics.matchValues_sound matched with
  | cons first _ =>
    cases pat with
    | expression vs =>
      cases vs with
      | nil => contradiction
      | cons key more =>
        cases key with
        | symbol tag =>
          obtain ⟨plain,valid⟩ : tag ≠ "cons" ∧ (tag,more.length) ∈ allowed := by
            simpa [acceptsPattern] using only
          obtain ⟨fields,rfl,eq⟩ :=
            matched_form plain (SpaceSemantics.matchValue_complete first)
          exact ⟨_,_,rfl,eq.symm ▸ valid⟩
        | _ => contradiction
    | _ => contradiction

theorem wildcard_excluded (allowed : ConstructorSet) (name : String) :
    acceptsPattern allowed (.var name) = false := by simp [acceptsPattern]

theorem cons_excluded (allowed : ConstructorSet) (xs : List Atom) :
    acceptsPattern allowed (form "cons" xs) = false := by simp [acceptsPattern,form]

end Mettapedia.Languages.MeTTa.PeTTa.Serial
