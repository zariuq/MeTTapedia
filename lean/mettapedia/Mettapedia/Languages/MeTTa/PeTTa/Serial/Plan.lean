module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Calls

/-!
# Decomposing PeTTa calls

The clauses, native argument demand, primitive results and patterns used here
belong to the source models. Each decomposition carries a local justification
for both evaluators. A blocked decomposition gives no execution judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

variable {p : Program} {s t : State} {c d : Control} {xs : List Atom}
  {cs : List Control} {m : Use} {b : Subst}

/-- Reasons why a serial computation may have no certificate. These do not
describe a successful search with zero results. -/
inductive Stop where
  | depth
  | fault (reason : Effects.Fault)
  | io (head : String)
  | arity (head : String) (actual : Nat)
  | control (form : Atom)
  | competingClauses
  | competingValues
  | invalidSpace
  deriving Repr

structure Jump (p : Program) (s : State) (c d : Control) : Prop where
  batch : DeclarativeSpec.Transition p {state := s, control := controlImage c}
    {state := s, control := controlImage d}
  scalar : ∀ fs, LocalTransition p (world s) ⟨c, fs⟩ (world s) (.next ⟨d, fs⟩)

theorem Jump.agrees (h : Jump p s c d) (rest : Agrees p m s d t xs) :
    Agrees p m s c t xs :=
  ⟨.step h.batch rest.batch, fun fs eligible =>
    EagerDFS.Path.trans (.next (h.scalar fs)) (rest.scalar fs eligible)⟩

structure Select (p : Program) (s : State) (c : Control) (cs : List Control) : Prop where
  batch : DeclarativeSpec.Transition p {state := s, control := controlImage c}
    {state := s, control := .sequence (cs.map controlImage) []}
  scalar : ∀ fs, LocalTransition p (world s) ⟨c, fs⟩ (world s) (.alternatives (calls cs fs))

theorem Select.agrees (h : Select p s c cs) (rest : Sequence p m s cs t xs) :
    Agrees p m s c t xs :=
  ⟨.step h.batch (rest.batch []), fun fs eligible =>
    EagerDFS.Path.trans (.alternatives (h.scalar fs)) (rest.scalar fs eligible)⟩

inductive Plan (p : Program) (s : State) (c : Control) where
  | stop (why : Stop)
  | result (after : State) (xs : List Atom) (h : Agrees p .argument s c after xs)
  | jump (next : Control) (h : Jump p s c next)
  | push (sub : Control) (frame : Frame) (h : Push p s c sub frame)
  | choose (cs : List Control) (h : Select p s c cs)
  | collect (b : Subst) (e : Atom)
      (source : c = .evaluate b (.expression [.symbol "collapse", e]))

def equations (p : Program) (head : String) (args : List Atom) : List Control :=
  (EagerDFS.equationBranches p head args []).map Branch.control

theorem equations_image (p : Program) (head : String) (args : List Atom) :
    (equations p head args).map controlImage = Eval.clauses p head args := by
  rw [equations, List.map_map]
  exact EagerDFS.clause_occurrences_recovered p head args []

theorem equations_calls (p : Program) (head : String) (args : List Atom) (fs : List Frame) :
    calls (equations p head args) fs = EagerDFS.equationBranches p head args fs := by
  simp only [calls, equations, EagerDFS.equationBranches, List.map_map]
  induction Eval.clauses p head args with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp only [List.filterMap_cons, EagerDFS.clauseBranch, List.map_cons,
      Function.comp_apply, ih]

theorem select_equations (head : String) (args : List Atom) (i : Nat)
    (ordinary : Eval.ioHead head = false) (authored : StdLib.known head = false)
    (arity : args.length ∈ Eval.arities p head) :
    Select p s (.arguments b (.function head) [] args i) (equations p head args) := by
  constructor
  · rw [equations_image, ← Eval.application_saturated arity]
    exact .equations rfl ordinary authored
  · intro fs
    rw [equations_calls]
    exact .equations ordinary authored

theorem select_alternatives (es : List Atom) :
    Select p s (.evaluate b (.expression [.symbol "superpose", .expression es]))
      (es.map (.evaluate b)) := by
  constructor
  · rw [List.map_map]
    exact .superpose_enter rfl
  · intro fs
    rw [calls, List.map_map]
    exact .superpose_enter

theorem primitive (head : String) (values : List Atom) (i : Nat)
    (ordinary : Eval.ioHead head = false) (known : StdLib.known head = true)
    (computed : StdLib.apply s head values = .ok (t, xs)) :
    Agrees p .argument s (.arguments b (.function head) [] values i) t xs :=
  ⟨.step (.primitive rfl ordinary known computed) (.refl _),
    fun _ _ => .alternatives (.primitive ordinary known computed)⟩

def application (p : Program) (s : State) (b : Subst) (head : String)
    (values : List Atom) (i : Nat) :
    Plan p s (.arguments b (.function head) [] values i) :=
  if ordinary : Eval.ioHead head = false then
    if builtin : StdLib.known head = true then
      match eq : StdLib.apply s head values with
      | .error reason => .stop (.fault reason)
      | .ok (after, xs) => .result after xs (primitive head values i ordinary builtin eq)
    else if arity : values.length ∈ Eval.arities p head then
      .choose (equations p head values)
        (select_equations head values i ordinary (Bool.eq_false_iff.mpr builtin) arity)
    else .stop (.arity head values.length)
  else .stop (.io head)

theorem control_agreement (e : Atom) :
    EagerDFS.eagerControlForm e = DeclarativeSpec.controlForm e := by
  cases e with
  | expression xs =>
    with_unfolding_all rfl
  | _ => rfl

def headed (p : Program) (s : State) (b : Subst) (head : String) (args : List Atom) :
    Plan p s (.evaluate b (.expression (.symbol head :: args))) :=
  if syntaxOK : DeclarativeSpec.controlForm (.expression (.symbol head :: args)) = false then
    if callable : (Eval.ioHead head || StdLib.known head ||
        p.equations.any (·.head == head)) = true then
      .jump (.arguments b (.function head) args [] 0)
        ⟨.call_enter rfl syntaxOK callable, fun _ =>
          .call_enter ((control_agreement _).trans syntaxOK) callable⟩
    else
      .jump (.arguments b .data (.symbol head :: args) [] 0)
        ⟨.data_enter rfl syntaxOK (Bool.eq_false_iff.mpr callable), fun _ =>
          .data_enter ((control_agreement _).trans syntaxOK) (Bool.eq_false_iff.mpr callable)⟩
  else .stop (.control (.expression (.symbol head :: args)))

def data (p : Program) (s : State) (b : Subst) (xs : List Atom)
    (shape : ∀ head rest, xs ≠ .symbol head :: rest) :
    Plan p s (.evaluate b (.expression xs)) :=
  .jump (.arguments b .data xs [] 0)
    ⟨.expression_enter rfl shape, fun _ => .expression_enter shape⟩

def expressionPlan (p : Program) (s : State) (b : Subst) :
    (e : Atom) → Plan p s (.evaluate b e)
  | .var n => .result s [applySubst b (.var n)] ⟨Eval.variable_returns _ _ _ _,
      fun _ _ => .next .variable⟩
  | .grounded v => .result s [.grounded v] ⟨Eval.grounded_returns _ _ _ _,
      fun _ _ => .next .grounded⟩
  | .symbol a => .result s [.symbol a] ⟨Eval.symbol_returns _ _ _ _,
      fun _ _ => .next .symbol⟩
  | .expression [.symbol "let", pat, arg, body] =>
    .push (.evaluate b arg) (.bind b pat body) ⟨.let_enter rfl, fun _ => .let_enter⟩
  | .expression [.symbol "let*", .expression pairs, body] =>
    match h : Eval.nestedLets pairs body with
    | none => .stop (.fault (.invalidArguments "let*"))
    | some nested => .jump (.evaluate b nested) ⟨.let_star rfl h, fun _ => .let_star h⟩
  | .expression [.symbol "case", e, .expression rows] =>
    match h : Eval.readCases rows with
    | none => .stop (.fault (.invalidArguments "case"))
    | some cases =>
      .push (.evaluate b e) (.select b cases) ⟨.case_enter rfl h, fun _ => .case_enter h⟩
  | .expression [.symbol "if", e, yes, no] =>
    .push (.evaluate b e) (.branch b yes no) ⟨.if_enter rfl, fun _ => .if_enter⟩
  | .expression [.symbol "collapse", e] => .collect b e rfl
  | .expression [.symbol "superpose", .expression es] =>
    .choose (es.map (.evaluate b)) (select_alternatives es)
  | .expression [.symbol "empty"] =>
    .result s [] ⟨Eval.empty_returns _ _ _, fun _ _ => .alternatives .empty_enter⟩
  | .expression [.symbol "quote", e] =>
    .result s [applySubst b e] ⟨Eval.quote_returns _ _ _ _, fun _ _ => .next .quote_enter⟩
  | .expression [.symbol "match", e, pat, body] =>
    .push (.evaluate b e) (.query b pat body) ⟨.query_enter rfl, fun _ => .query_enter⟩
  | .expression (.symbol head :: args) => headed p s b head args
  | .expression [] => data p s b [] (by simp)
  | .expression (.var x :: xs) => data p s b (.var x :: xs) (by simp)
  | .expression (.grounded v :: xs) => data p s b (.grounded v :: xs) (by simp)
  | .expression (.expression es :: xs) => data p s b (.expression es :: xs) (by simp)

def nextArgument (p : Program) (s : State) (b : Subst) (target : Eval.Target) (first : Atom)
    (rest values : List Atom) (i : Nat) :
    Plan p s (.arguments b target (first :: rest) values i) :=
  if raw : EagerDFS.rawArgument p target i = true then
    .push (.returned (applySubst b first)) (.argument b target rest values i)
      ⟨by cases target <;> exact .raw_argument rfl raw, fun _ => .raw_argument raw⟩
  else
    .push (.evaluate b first) (.argument b target rest values i)
      ⟨by cases target <;> exact .evaluated_argument rfl (Bool.eq_false_iff.mpr raw),
        fun _ => .evaluated_argument (Bool.eq_false_iff.mpr raw)⟩

def plan (p : Program) (s : State) : (c : Control) → Plan p s c
  | .evaluate b e => expressionPlan p s b e
  | .arguments b target (e :: es) values i => nextArgument p s b target e es values i
  | .arguments b (.function head) [] values i => application p s b head values i
  | .arguments _ .data [] values _ =>
    .result s [.expression values] ⟨.step (.construct rfl) (.refl _), fun _ _ => .next .construct⟩
  | .returned a => .result s [a] ⟨.refl _, fun _ _ => .refl _⟩
  | .fault reason => .stop (.fault reason)

end Mettapedia.Languages.MeTTa.PeTTa.Serial
