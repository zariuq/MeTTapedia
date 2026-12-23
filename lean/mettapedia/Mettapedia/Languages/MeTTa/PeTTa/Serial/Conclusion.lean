module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Columns

/-!
# Effects of initial bindings and the final constructor

Read the last expression of a sequence of bindings without evaluating
the right hand sides at check time. At run time every successful binding
must have executed in order, even when its value is not used. We retain
the successive bindings and the effects of each computation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)


open SpaceSemantics (matchValue matchBinding)

inductive BindingsDone (p : Program) :
    State → Subst → List Atom → State → Subst → Prop where
  | empty (s b) : BindingsDone p s b [] s b
  | next {s b t env tail u b' pat e a} :
      Gives p s b e u a → matchBinding b pat a = some b' →
      BindingsDone p u b' tail t env →
      BindingsDone p s b (.expression [pat,e] :: tail) t env

variable {p : Program} {s t u : State} {b env : Subst} {pat e body a : Atom}
  {pairs ps qs vs : List Atom} {head tag : String} {arity : Nat}

theorem BindingsDone.extends_lookup (tr : BindingsDone p s b pairs t env) :
    env.lookupExtends b := by
  induction tr with
  | empty => exact Subst.lookupExtends_refl _
  | next _ bound _ ih => exact Subst.lookupExtends_trans (binding_preserves bound) ih

theorem BindingsDone.split (tr : BindingsDone p s b (ps ++ qs) t env) :
    ∃ u localEnv, BindingsDone p s b ps u localEnv ∧ BindingsDone p u localEnv qs t env := by
  induction ps generalizing s b with
  | nil => exact ⟨_,_,.empty _ _,tr⟩
  | cons pair ps ih =>
    cases tr with
    | next arg matchAt tail =>
      obtain ⟨_,_,first,last⟩ := ih tail
      exact ⟨_,_,.next arg matchAt first,last⟩

theorem BindingsDone.prefix (tr : BindingsDone p s b (.expression [pat,e] :: ps) t env) :
    ∃ u localEnv v, Gives p s b e u v ∧ matchBinding b pat v = some localEnv ∧
      BindingsDone p u localEnv ps t env := by
  cases tr with
  | next arg matchAt tail => exact ⟨_,_,_,arg,matchAt,tail⟩

private theorem expanded {compiled : Atom}
    (expansion : Eval.nestedLets pairs body = some compiled)
    (run : Gives p s b compiled t a) :
    ∃ u localEnv, BindingsDone p s b pairs u localEnv ∧ Gives p u localEnv body t a := by
  induction pairs generalizing s b compiled with
  | nil =>
    cases expansion
    exact ⟨_,_,.empty _ _,run⟩
  | cons pair pairs ih =>
    rcases pair with _ | _ | _ | (_ | ⟨pat, _ | ⟨arg, _ | _⟩⟩) <;> try contradiction
    obtain ⟨code, parsed⟩ : ∃ code, Eval.nestedLets pairs body = some code := by
      cases parsed : Eval.nestedLets pairs body with
      | none => simp [Eval.nestedLets,parsed] at expansion
      | some code => exact ⟨code,rfl⟩
    simp [Eval.nestedLets, parsed] at expansion
    subst compiled
    obtain ⟨_,_,_,arg,bound,rest⟩ := Gives.bind run
    obtain ⟨_,_,next,value⟩ := ih parsed rest
    exact ⟨_,_,.next arg bound next,value⟩

theorem Gives.bindings (run : Gives p s b (form "let*" [.expression pairs,body]) t a) :
    ∃ u localEnv, BindingsDone p s b pairs u localEnv ∧ Gives p u localEnv body t a := by
  cases parsed : Eval.nestedLets pairs body with
  | some compiled => exact expanded parsed (run.lets parsed)
  | none =>
    obtain ⟨_ | n,m,ok⟩ := run
    · contradiction
    simp only [eval,plan,form,expressionPlan] at ok
    split at ok
    · contradiction
    · simp_all

def inertHead (p : Program) (tag : String) (arity : Nat) : Atom → Bool
  | .expression (.symbol k :: fields) =>
      k == tag && fields.length == arity && !DeclarativeSpec.controlForm (form k fields) &&
        !callable p k
  | _ => false

def afterLets (check : Atom → Bool) : Atom → Bool
  | .expression [.symbol "let*", .expression _,body] => check body
  | _ => false

def checkedDef (p : Program) (head : String) (arity : Nat) (check : Atom → Bool) : Bool :=
  !Eval.ioHead head && !StdLib.known head && p.declarations.isEmpty &&
    match p.equations.filter (·.head == head) with
    | [eq] => eq.head == head && eq.arguments.length == arity && check eq.body
    | _ => false

theorem def_of_check {test : Atom → Bool} (ok : checkedDef p head arity test = true) :
    ∃ params body, Definition p head params body ∧ params.length = arity ∧ test body = true := by
  simp only [checkedDef,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at ok
  obtain ⟨⟨⟨io,primitive⟩,decls⟩,ok⟩ := ok
  split at ok
  · rename_i eq select
    rcases eq with ⟨name,params,body⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨rfl,rfl⟩,test⟩ := ok
    exact ⟨_,_,⟨io,primitive,decls,select⟩,rfl,test⟩
  · contradiction

theorem checked_dispatch {test : Atom → Bool} (ok : checkedDef p head arity test = true) :
    FunctionAt p head arity := by
  obtain ⟨_,_,fn,rfl,_⟩ := def_of_check ok
  exact fn.dispatch

theorem checked_result {test : Atom → Bool} (ok : checkedDef p head arity test = true)
    (len : vs.length = arity) (run : Invokes p s head vs t [a]) :
    ∃ b body, test body = true ∧ Gives p s b body t a := by
  obtain ⟨_,_,fn,size,valid⟩ := def_of_check ok
  obtain ⟨b,_,h⟩ := fn.reached (size.trans len.symm) run
  exact ⟨b,_,valid,h⟩

theorem tag_result (check : inertHead p tag arity e = true)
    (run : Gives p s b e t a) : ∃ fields, a = form tag fields ∧ fields.length = arity := by
  unfold inertHead at check
  split at check
  · simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at check
    obtain ⟨⟨⟨rfl,rfl⟩,ordinary⟩,inert⟩ := check
    obtain ⟨fields,args,rfl⟩ := Gives.construct ordinary inert run
    exact ⟨_,rfl,args.length⟩
  · contradiction

theorem after_result {test : Atom → Bool} (ok : afterLets test e = true)
    (run : Gives p s b e t a) :
    ∃ u localEnv body, test body = true ∧ Gives p u localEnv body t a := by
  unfold afterLets at ok
  split at ok
  · obtain ⟨_,_,_,result⟩ := Gives.bindings run
    exact ⟨_,_,_,ok,result⟩
  · contradiction

theorem final_constructor {n : Nat}
    (ok : checkedDef p head arity (afterLets (inertHead p tag n)) = true)
    (len : vs.length = arity) (run : Invokes p s head vs t [a]) :
    ∃ fields, a = form tag fields ∧ fields.length = n := by
  obtain ⟨_,_,body,act⟩ := checked_result ok len run
  obtain ⟨_,_,_,final,value⟩ := after_result body act
  exact tag_result final value

end Mettapedia.Languages.MeTTa.PeTTa.Serial
