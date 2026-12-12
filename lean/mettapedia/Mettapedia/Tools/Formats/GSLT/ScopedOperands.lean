module

public import Mettapedia.Tools.Formats.GSLT.CallerTrace
public import Mettapedia.GSLT.Compilation.PrivateCalls.Execution.ClauseSchedule
import all Mettapedia.Tools.Formats.GSLT.CallerTrace

/-! # Operands in the scoped clause format

The compiled schedule uses natural registers, term handles, and saved
abstraction bodies. Its interpretation uses the wire trees of those
handles. Matching a returned tuple extends only the environment of the
current candidate. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Execution.Operands

open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.OSLF.MeTTaIL Syntax
open PrivateCalls.Queries.Ordered.CallerReadback (Reader)

inductive Operand where
  | natural (value : Nat)
  | level (ordinal : Nat)
  | term (value : Pattern)
  | abstraction (body : Pattern)
  deriving DecidableEq, Repr

abbrev Environment := List (String × Operand)

open PrivateCalls.Execution.ClauseSchedule (isRegister)

def symbol (name : String) : Operand := .term (.apply name [])

def opened (level : Nat) : Pattern := .apply "PcOpened" [.apply (toString level) []]

def openedLevel : Pattern → Option Nat
  | .apply "PcOpened" [.apply level []] => level.toNat?
  | _ => none

def Operand.fromHandle (reader : Reader) (handle : Nat) : Except String Operand :=
  if 2^31 ≤ handle && handle < 2^31 + 2^29 then pure (.natural (handle - 2^31))
  else match reader.terms[handle]? with
  | some raw => pure (.term raw)
  | none => throw s!"no raw operand for handle {handle}"

def Operand.asTerm : Operand → Except String Pattern
  | .term value => pure value
  | .abstraction body => pure (.apply "PcBinder" [body])
  | .natural _ | .level _ => throw "expected a term operand, got a native register"

/-- Scope in the binder wire, where ambient and issued names are ground
nodes and `PcBinder` introduces a native bound index. -/
def wireClosed (depth : Nat) : Pattern → Bool
  | .bvar index => index < depth
  | .apply head children =>
    children.all (wireClosed (if head == "PcBinder" then depth + 1 else depth))
  | _ => false

def millerBody : Operand → Option Pattern
  | .term (.apply "PcBinder" [body]) => if wireClosed 1 body then some body else none
  | _ => none

protected def read (env : Environment) (name : String) : Except String Operand := do
  let some saved := env.lookup name | throw s!"native operand register {name} has no binding"
  return saved

protected def atom (env : Environment) (name : String) : Except String Operand := do
  if isRegister name then
    match ← Operands.read env name with
    | .abstraction body => pure (.term (.apply "PcBinder" [body]))
    | found => pure found
  else if name.startsWith "^" then
    let some index := (name.drop 1).toString.toNat? | throw "invalid native binder index"
    pure (.term (.bvar index))
  else if name == "z" then pure (.natural 0)
  else if let some value := name.toNat? then pure (.natural value)
  else pure (symbol name)
open Mettapedia.GSLT.Compilation.PrivateCalls.Execution.Operands (atom)

def liftAt (cutoff shift : Nat) : Pattern → Pattern
  | .bvar index => .bvar (if index < cutoff then index else index + shift)
  | .apply name fields =>
    let depth := if name == "PcBinder" then cutoff + 1 else cutoff
    .apply name (fields.map (liftAt depth shift))
  | raw => raw

theorem liftAt_of_closed (cutoff shift : Nat) (raw : Pattern)
    (closed : wireClosed cutoff raw = true) : liftAt cutoff shift raw = raw := by
  induction raw using Pattern.inductionOn generalizing cutoff with
  | hbvar index =>
    have inside : index < cutoff := by simpa [wireClosed] using closed
    simp [liftAt,inside]
  | happly name fields ih =>
    have each := List.all_eq_true.mp (by simpa only [wireClosed] using closed :
      fields.all (wireClosed (if name == "PcBinder" then cutoff + 1 else cutoff)) = true)
    rw [liftAt.eq_2]
    apply congrArg (Pattern.apply name)
    conv_rhs => rw [← List.map_id fields]
    exact List.map_congr_left (fun child present => ih child present _ (each child present))
  | _ => simp [wireClosed] at closed

/-- Open the native binder body with a locally closed wire term. -/
def openAt (argument : Pattern) (cutoff : Nat) : Pattern → Pattern
  | .bvar index =>
    if index < cutoff then .bvar index else if index == cutoff then argument else .bvar (index - 1)
  | .apply name fields =>
    let depth := if name == "PcBinder" then cutoff + 1 else cutoff
    .apply name (fields.map (openAt argument depth))
  | raw => raw

theorem openAt_of_closed (argument : Pattern) (cutoff : Nat) (raw : Pattern)
    (closed : wireClosed cutoff raw = true) : openAt argument cutoff raw = raw := by
  induction raw using Pattern.inductionOn generalizing cutoff with
  | hbvar index =>
    have inside : index < cutoff := by simpa [wireClosed] using closed
    simp [openAt, inside]
  | happly name fields ih =>
    have each := List.all_eq_true.mp (by simpa only [wireClosed] using closed :
      fields.all (wireClosed (if name == "PcBinder" then cutoff + 1 else cutoff)) = true)
    rw [openAt.eq_2]
    apply congrArg (Pattern.apply name)
    conv_rhs => rw [← List.map_id fields]
    exact List.map_congr_left (fun child present => ih child present _ (each child present))
  | _ => simp [wireClosed] at closed

/-- On a one-name extension, opening at two distinct test terms agrees
exactly when the body was already available at the smaller scope. -/
theorem open_probes_agree_iff {first second : Pattern} (different : first ≠ second)
    (depth : Nat) (raw : Pattern) (admitted : wireClosed (depth + 1) raw = true) :
    openAt first depth raw = openAt second depth raw ↔ wireClosed depth raw = true := by
  constructor
  · intro agrees
    induction raw using Pattern.inductionOn generalizing depth with
    | hbvar index =>
      have within : index < depth + 1 := by simpa [wireClosed] using admitted
      by_cases inside : index < depth
      · simp [wireClosed,inside]
      · have atBinder : index = depth := by omega
        subst index
        exact (different (by simpa [openAt] using agrees)).elim
    | happly head children ih =>
      let inner := if head == "PcBinder" then depth + 1 else depth
      have each : ∀ child ∈ children, wireClosed (inner + 1) child = true := by
        apply List.all_eq_true.mp
        by_cases binder : head = "PcBinder" <;> simpa [wireClosed,inner,binder] using admitted
      have compared : ∀ child ∈ children, openAt first inner child = openAt second inner child := by
        simpa only [openAt.eq_2,Pattern.apply.injEq,true_and,List.map_inj_left] using agrees
      rw [wireClosed]
      exact List.all_eq_true.mpr (fun child found => ih child found inner (each child found) (compared child found))
    | _ => simp [wireClosed] at admitted
  · intro independent
    rw [openAt_of_closed first depth raw independent,openAt_of_closed second depth raw independent]

/-- Reopen a closed body at its original level. The inverse follows the
native binder depth even when the receipt or operand is shared. -/
theorem open_close (level cutoff : Nat) (raw : Pattern) :
    openAt (opened level) cutoff (PrivateCalls.Queries.Ordered.GuestDepth.closeAt level cutoff raw) = raw := by
  induction raw using Pattern.inductionOn generalizing cutoff with
  | hbvar index =>
    by_cases inside : index < cutoff
    · simp [PrivateCalls.Queries.Ordered.GuestDepth.closeAt,openAt,inside]
    · have above : ¬index + 1 < cutoff := by omega
      have different : index + 1 ≠ cutoff := by omega
      simp [PrivateCalls.Queries.Ordered.GuestDepth.closeAt,openAt,inside,above,different]
  | happly label fields ih =>
    rw [PrivateCalls.Queries.Ordered.GuestDepth.closeAt.eq_2]
    by_cases target : label = "PcOpened" ∧ fields = [.apply (toString level) []]
    · rw [ite_eq_left target]
      obtain ⟨rfl,rfl⟩ := target
      simp [openAt,opened]
    · rw [ite_eq_right target]
      simp only [openAt.eq_2,List.map_map]
      apply congrArg (Pattern.apply label)
      conv_rhs => rw [← List.map_id fields]
      apply List.map_congr_left
      intro field present
      simp only [Function.comp_apply,id_eq,beq_iff_eq]
      exact ih field present _
  | _ => simp [PrivateCalls.Queries.Ordered.GuestDepth.closeAt,openAt]

protected def abstractionBody (env : Environment) (name : String) : Except String Pattern := do
  match ← Operands.read env name with
  | .abstraction body | .term body => pure body
  | .natural _ | .level _ => throw "expected a saved abstraction body"
open Mettapedia.GSLT.Compilation.PrivateCalls.Execution.Operands (abstractionBody)

def resolve (env : Environment) : SExpr → Except String Operand
  | .atom name => atom env name
  | .list [.atom "s",n] => do
    let .natural value ← resolve env n | throw "successor requires a natural register"
    pure (.natural (value + 1))
  | .list [.atom "lv",level] => do
    let .natural value ← resolve env level | throw "opened name requires a lexical level"
    pure (.level value)
  | .list [.atom "fv",level] => do
    let .level value ← resolve env level | throw "expected an issued level operand"
    pure (.term (opened value))
  | .list [.atom "@apply",.atom name,argument] => do
    let body ← abstractionBody env name
    let term ← (← resolve env argument).asTerm
    pure (.term (openAt term 0 body))
  | .list [.atom "lam",.list [.atom "@apply",.atom name,.atom "^0"]] => do
    pure (.term (.apply "PcBinder" [← abstractionBody env name]))
  | .list [.atom "lam",.list [.atom "@text",body]] => do
    let term ← (← resolve env body).asTerm
    pure (.term (.apply "PcBinder" [term]))
  | .list [.atom "lam",body] => do
    let term ← (← resolve env body).asTerm
    pure (.term (.apply "PcBinder" [liftAt 0 1 term]))
  | .list (.atom head :: fields) => do
    if ["lam","fv","lv","@apply","@text"].contains head then
      throw "operand outside the scoped private evaluator's binder forms"
    return .term (.apply head (← fields.attach.mapM fun child => do (← resolve env child.val).asTerm))
  | .list _ => throw "expected a compiled constructor operand"
termination_by expr => sizeOf expr
decreasing_by
  all_goals try (have smaller := List.sizeOf_lt_of_mem child.property)
  all_goals simp_wf
  all_goals omega

protected def bindOperand (env : Environment) (name : String) (value : Operand) : Option Environment :=
  if name.startsWith "$_" then some env
  else match env.lookup name with
  | none => some ((name,value) :: env)
  | some bound => if bound == value then some env else none
open Mettapedia.GSLT.Compilation.PrivateCalls.Execution.Operands (bindOperand)

def Environment.Extends (before after : Environment) : Prop :=
  ∀ name value, before.lookup name = some value → after.lookup name = some value

private theorem bindOperand_extends {env after : Environment} {name : String} {value : Operand}
    (matched : bindOperand env name value = some after) : env.Extends after := by
  by_cases wild : name.startsWith "$_" = true
  · have same : env = after := by simpa [bindOperand,wild] using matched
    subst after
    exact fun _ _ h => h
  · cases current : env.lookup name with
    | none =>
      have same : (name,value) :: env = after := by simpa [bindOperand,wild,current] using matched
      subst after
      intro old stored known
      have other : old ≠ name := by
        intro same
        subst old
        rw [current] at known
        contradiction
      have different : (old == name) = false := Bool.eq_false_of_not_eq_true (fun same => other (beq_iff_eq.mp same))
      simpa [List.lookup_cons,different] using known
    | some bound =>
      by_cases agrees : (bound == value) = true
      · have same : env = after := by simpa only [bindOperand,ite_eq_right wild,current,ite_eq_left agrees,
          Option.some.injEq] using matched
        subst after
        exact fun _ _ h => h
      · simp only [bindOperand,ite_eq_right wild,current,ite_eq_right agrees] at matched
        cases matched

protected def matchMany {A : Type} (step : Environment → A → Except String (Option Environment)) :
    List A → Environment → Except String (Option Environment)
  | [],env => pure (some env)
  | head :: tail,env => do
    let some bound ← step env head | return none
    Mettapedia.GSLT.Compilation.PrivateCalls.Execution.Operands.matchMany step tail bound
open Mettapedia.GSLT.Compilation.PrivateCalls.Execution.Operands (matchMany)

private theorem matchMany_extends {A : Type} {step : Environment → A → Except String (Option Environment)}
    {items : List A} {before after : Environment} (matched : matchMany step items before = .ok (some after))
    (each : ∀ item ∈ items, ∀ {env more}, step env item = .ok (some more) → env.Extends more) :
    before.Extends after := by
  induction items generalizing before with
  | nil =>
    obtain rfl : before = after := by simpa [matchMany,pure,Except.pure] using matched
    exact fun _ _ h => h
  | cons head tail ih =>
    cases first : step before head with
    | error why => simp [matchMany,first,bind,Except.bind] at matched
    | ok result =>
      cases result with
      | none => simp [matchMany,first,bind,Except.bind,pure,Except.pure] at matched
      | some bound =>
        have later : matchMany step tail bound = .ok (some after) := by
          simpa [matchMany,first,bind,Except.bind] using matched
        have pending := ih later (fun item found => each item (List.mem_cons_of_mem _ found))
        intro name value existing
        exact pending name value (each head List.mem_cons_self first name value existing)

def matchOperand (env : Environment) : SExpr → Operand → Except String (Option Environment)
  | .atom name,value => do
    if isRegister name then pure (bindOperand env name value)
    else pure (if (← atom env name) == value then some env else none)
  | .list [.atom "s",operand],value =>
    match value with
    | .natural (n+1) => matchOperand env operand (.natural n)
    | _ => pure none
  | .list [.atom "lam",.list [.atom "@apply",.atom name,.atom "^0"]],value =>
    pure ((millerBody value).bind fun body => bindOperand env name (.abstraction body))
  | .list [.atom "fv",.atom name],value =>
    match value with
    | .term raw => pure ((openedLevel raw).bind (fun level => bindOperand env name (.level level)))
    | _ => pure none
  | .list (.atom head :: fields),value => do
    let .term (.apply actual children) := value | return none
    if head != actual || fields.length != children.length then return none
    matchMany (fun found (field,child) => matchOperand found field.val (.term child))
      (fields.attach.zip children) env
  | .list _,_ => throw "bad compiled operand pattern"
termination_by expr _ => sizeOf expr
decreasing_by
  all_goals try (have smaller := List.sizeOf_lt_of_mem field.property)
  all_goals simp_wf
  omega

theorem matchOperand_extends (env : Environment) (pattern : SExpr) (operand : Operand)
    {after : Environment} (matched : matchOperand env pattern operand = .ok (some after)) :
    env.Extends after := by
  rw [matchOperand.eq_def] at matched
  split at matched
  next _ name =>
    by_cases register : isRegister name = true
    · apply bindOperand_extends
      simpa only [ite_eq_left register,pure,Except.pure,Except.ok.injEq] using matched
    · cases literal : atom env name with
      | error why => simp [register,literal,bind,Except.bind] at matched
      | ok expected =>
        by_cases equal : (expected == operand) = true
        · have same : env = after := by simpa [register,literal,equal,bind,Except.bind,pure,Except.pure] using matched
          subst after
          exact fun _ _ h => h
        · simp only [ite_eq_right register,literal,bind,Except.bind,ite_eq_right equal,pure,Except.pure] at matched
          cases matched
  next _ inner =>
    cases operand with
    | natural number =>
      cases number with
      | zero => cases matched
      | succ n => exact matchOperand_extends env inner (.natural n) matched
    | level _ | term _ | abstraction _ => cases matched
  next _ name =>
    cases capture : millerBody operand with
    | none => simp [capture,pure,Except.pure] at matched
    | some body => exact bindOperand_extends (by simpa [capture,pure,Except.pure] using matched)
  next _ name =>
    cases operand with
    | term raw =>
      cases issued : openedLevel raw with
      | none => simp [issued,pure,Except.pure] at matched
      | some level => exact bindOperand_extends (by simpa [issued,pure,Except.pure] using matched)
    | natural _ | level _ | abstraction _ => cases matched
  next _ head fields _ _ _ =>
    split at matched
    next tag children =>
      have selected : matchMany (fun found (field,child) => matchOperand found field.val (.term child))
          (fields.attach.zip children) env = .ok (some after) := by
        split at matched
        · cases matched
        · exact matched
      apply matchMany_extends selected
      rintro ⟨field,child⟩ _ found extended success
      exact matchOperand_extends found field.val (.term child) success
    next _ _ => cases matched
  next => cases matched
termination_by sizeOf pattern
decreasing_by
  all_goals subst pattern
  all_goals try (have smaller := List.sizeOf_lt_of_mem field.property)
  all_goals simp_wf
  omega

def matchOperands (env : Environment) (patterns : List SExpr) (values : List Operand) :
    Except String (Option Environment) := do
  if patterns.length != values.length then throw "wrong compiled argument or reply width"
  matchMany (fun found (pattern,value) => matchOperand found pattern value) (patterns.zip values) env

theorem matchOperands_extends {before after : Environment} {patterns : List SExpr} {values : List Operand}
    (matched : matchOperands before patterns values = .ok (some after)) : before.Extends after := by
  unfold matchOperands at matched
  split at matched
  · cases matched
  · apply matchMany_extends matched
    rintro ⟨pattern,value⟩ _ found extended accepted
    exact matchOperand_extends found pattern value accepted

end Mettapedia.GSLT.Compilation.PrivateCalls.Execution.Operands
