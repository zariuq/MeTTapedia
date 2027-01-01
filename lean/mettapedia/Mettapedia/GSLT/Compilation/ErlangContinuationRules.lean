module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangProgramCompilation

/-! # Two-stage continuations for Core Erlang sequence and multiple-value let

Both forms evaluate one child, save the body and its lexical environment, and
unwind to the surrounding continuation on a fault. Their independent choice
is what to do with the values returned by that child. A let consumes one
value per binder before starting its body. A sequence accepts any number of
values and discards them all.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ErlangContinuationRules
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.Erlang (Instruction)
open Mettapedia.GSLT.LanguageDef.ModuleFormat
open ErlangCompilation (node code count hole rule)

/-- The receiving context supplied by the Core instruction. -/
inductive Receive (A : Type) where
  | discard
  | bindExact (arity : A)
  deriving Repr, DecidableEq

structure ContextPlan where
  argument : Nat
  body : Nat
  receive : Receive Nat
  deriving Repr, DecidableEq

def plan : Instruction → Option ContextPlan
  | .sequence argument body => some ⟨argument,body,.discard⟩
  | .letValues k argument body => some ⟨argument,body,.bindExact k⟩
  | _ => none

def Receive.map {A B : Type} (f : A → B) : Receive A → Receive B
  | .discard => .discard
  | .bindExact k => .bindExact (f k)

def frame (mode : Receive Pattern) (body env rest : Pattern) := match mode with
  | .discard => node "ErKSequence" [body,env,rest]
  | .bindExact k => node "ErKLet" [k,body,env,rest]

def evaluate (pc env rest : Pattern) := node "ErEvaluate" [pc,env,rest]
def returnTo (vs rest : Pattern) := node "ErReturn" [vs,rest]
def raiseTo (err rest : Pattern) := node "ErRaise" [err,rest]

def bindLoop (n vs env body expected original rest : Pattern) :=
  node "ErBindLet" [n,vs,env,body,expected,original,rest]

def enter (p : ContextPlan) (env rest : Pattern) :=
  evaluate (code p.argument) env (frame (p.receive.map count) (code p.body) env rest)

def resume (receive : Receive Pattern) (vs body env rest : Pattern) := match receive with
  | .discard => evaluate body env rest
  | .bindExact k => bindLoop k vs env body k vs rest

/-- Other instructions keep their original arena compilation. Entry and
return use the same description of the saved frame. -/
def instruction (pc : Nat) (i : Instruction) := match plan i with
  | none => ErlangCompilation.compileInstruction pc i
  | some p => rule ("er-code:" ++ toString pc) (evaluate (code pc) (hole "environment") (hole "continuation"))
      (enter p (hole "environment") (hole "continuation"))

/-- The generated arena entries preserve the established external register layout. -/
theorem instruction_eq (pc : Nat) (i : Instruction) : instruction pc i = ErlangCompilation.compileInstruction pc i := by
  cases i <;> rfl

abbrev v := Pattern.fvar

def continuationRows (name : String) (receive : Receive Pattern) :=
  let body := v "body"
  let env := v "environment"
  let rest := v "rest"
  let saved := frame receive body env rest
  [rule (name ++ "Return") (returnTo (v "values") saved) (resume receive (v "values") body env rest),
   rule (name ++ "Unwind") (raiseTo (v "fault") saved) (raiseTo (v "fault") rest)]

/-- Traverse the declared binder slots and the returned values together.
Keep the original arity and vector for a diagnostic on either boundary. -/
def bindingRows : List RewriteRule :=
  let rest := v "rest"
  let body := v "body"
  let env := v "environment"
  let expected := v "expected"
  let original := v "original"
  let loop := fun n vs scope => bindLoop n vs scope body expected original rest
  let empty := node "ErValuesNil"
  let head := v "head"
  let tail := v "tail"
  let cons := node "ErValuesCons" [head,tail]
  let zero := node "ErZero"
  let remaining := v "count"
  let succ := node "ErSucc" [remaining]
  let invalid := node "ErInvalid" [node "ErReturnArity" [expected,original]]
  [rule "LetBindMore" (loop succ cons env) (loop remaining tail (node "ErEnvironmentCons" [head,env])),
   rule "LetBindDone" (loop zero empty env) (evaluate body env rest),
   rule "LetBindShort" (loop succ empty env) invalid,
   rule "LetBindLong" (loop zero cons env) invalid]

def rows := continuationRows "Sequence" .discard ++ continuationRows "LetValues" (.bindExact (v "count")) ++ bindingRows

/-- Identify the machine ports by their input constructors. -/
def port : Pattern → Bool
  | .apply "ErBindLet" _ => true
  | .apply "ErReturn" [_,.apply c _] | .apply "ErRaise" [_,.apply c _] => c == "ErKSequence" || c == "ErKLet"
  | _ => false

/-- All affected continuation ports in the authored sequential machine. -/
theorem authored_ports :
    (ErlangCompilation.baseLanguage.rewrites.filter (fun r => port r.left)).map (·.name) =
      ["ReturnLet","ReturnSequence","BindLetMore","BindLetDone","BindLetShort","BindLetLong","RaiseLet","RaiseSequence"] := by
  decide +kernel

def install (l : LanguageDef.Source) : LanguageDef.Source := {l with «rewrites» := l.rewrites.filter (fun r => !port r.left) ++ rows}

theorem inherited {l : LanguageDef.Source} {r : RewriteRule} (inL : r ∈ l.rewrites) (outside : port r.left = false) :
    r ∈ (install l).rewrites := List.mem_append_left _ (List.mem_filter.mpr ⟨inL,by simp [outside]⟩)

theorem included (l : LanguageDef.Source) {r : RewriteRule} (used : r ∈ rows) : r ∈ (install l).rewrites := List.mem_append_right _ used

end Mettapedia.GSLT.Compilation.ErlangContinuationRules
