module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedReplyMatching
public import Mettapedia.GSLT.Compilation.Correctness.ScopedInputs

/-!
# Compiling inputs that a child may determine

One source rule contributes one code entry. A step port says which
parameters its request reads. The machine selects values for those
still missing in the current environment, then calls the ordinary
scoped step on the resulting term. It repeats this operation inside
each quantified body, where the element is already bound.

The fixed-input case reduces to the same code as before, including
the order of tests and the application of the result template.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.RequestInputs

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Correctness.ScopedPatterns
open Correctness.CallFirings (visit)
open Hosting.Premises.CallReturn
open ToTransform (Image Test perform)

variable (input : Inputs)

/-- The only choice made before a call is for the missing arguments. -/
def choose (current : Bindings) (source : Pattern) (next : Bindings → Continuation) : Continuation :=
  match input with
  | .literal => next current
  | .schematic => inspect (.supply current (Inputs.missing current source)) next

def send (sites : Frame) (d : Nat) (s t : Pattern) (known : Bindings)
    (next : Witness → Bindings → Continuation) : Continuation :=
  match input.send sites known d s with
  | none => .refuse
  | some subject => .invoke (.inl (.step subject)) fun
    | .inl (.reduced result) => onReply known ((replyPattern input sites d t).ready known) result next
    | _ => .refuse

def ask (sites : Frame) (current : Bindings) (p : Premise)
    (next : Witness → Bindings → Continuation) : Continuation :=
  match stepEndpoints p with
  | none => .refuse
  | some (s,t) => choose input current s fun known => send input sites (input.level sites p) s t known next

def readPort (sites : Frame) (current : Bindings) :
    Premise → (Witness → Bindings → Continuation) → Continuation
  | .forAll c x p, next =>
    match current.lookup c with
    | some (.collection _ members none) =>
      Enumeration.traverse (fun element more =>
        readPort (input.localSites sites c x p) (bindParameter current x element) p
          fun proof _ => more proof)
        members fun proofs => next (.forAll proofs) current
    | _ => .refuse
  | OrderedQueries.Call.source (.input n term), next =>
    readCall (input.scope sites) current (.input n term) next
  | OrderedQueries.Call.source (.table name args), next =>
    readCall (input.scope sites) current (.table name args) next
  | p, next => ask input sites current p next

def readPorts (sites : Frame) :
    List Premise → Bindings → (List Witness → Bindings → Continuation) → Continuation
  | [], current, finish => finish [] current
  | p :: ps, current, finish =>
    readPort input sites current p fun w middle =>
      readPorts (input.next sites) ps middle fun ws => finish (w :: ws)

def enter (rule : RewriteRule) (index : Nat) (bs : Bindings) : Continuation :=
  readPorts input (input.start rule) rule.premises bs fun proofs final =>
    match ruleReduct? rule final input with
    | none => .refuse
    | some target => .yield (answer (.rule index bs proofs, target))

/-- The operation belongs to the premise, not to the language's list
of rules. Each variable name is read relative to the port's caller. -/
def stepPort (sites : Frame) (d : Nat) (context : Option (List TypeExpr × TypeExpr))
    (s t : Pattern) : Test :=
  let action := Test.step d context (request input sites d s) (replyPattern input sites d t)
  match input with
  | .literal => action
  | .schematic => .solve s.freeFvarNames action

def port (sites : Frame) : Premise → Test
  | .forAll c x p => .each ((captureDepth c 0 sites.sites).getD 0) c x (port (input.localSites sites c x p) p)
  | .congruence s t => stepPort input sites (input.level sites (.congruence s t)) none s t
  | .scopedStep p => stepPort input sites (input.level sites (.scopedStep p))
      (some (p.binders, p.resultType)) p.source p.target
  | OrderedQueries.Call.source (.input n term) => Test.ofCall (input.scope sites) (.input n term)
  | OrderedQueries.Call.source (.table name args) => Test.ofCall (input.scope sites) (.table name args)

/-- The issued reader and the source compiler select exactly the same
test whenever the leaf at this frame is a query. -/
theorem issued_port (sites : Frame) {k : Nat} {p : Premise} (safe : OrderedQueries.avoids k p)
    {t : Test} (issued : Test.ofCondition? (input.scope sites) k
      (OrderedQueries.Condition.issue k p) = some t) : port input sites p = t := by
  rw [Test.ofCondition?, OrderedQueries.Condition.query_issue safe] at issued
  cases p <;> cases issued <;> rfl

def tests (sites : Frame) : List Premise → List Test
  | [] => []
  | p :: ps => port input sites p :: tests (input.next sites) ps

theorem tests_length (sites : Frame) (ps : List Premise) :
    (tests input sites ps).length = ps.length := by
  induction ps generalizing sites with
  | nil => rfl
  | cons _ _ ih => simp only [tests, List.length_cons, ih]

def result (r : RewriteRule) : Result :=
  match input with
  | .literal => rhs r
  | .schematic =>
    let sites := Inputs.schematic.sites r
    match r.bindings with
    | none => .move (lowerAt (moved sites) [] 0 r.right)
    | some spec =>
      if computedResult r spec then .compute (lowerAt (produceAt (outputFrame r spec)) [] 0 r.right)
      else .apply (depths sites) (lowerAt (application r spec sites) [] 0 r.right)

def encode (r : RewriteRule) : ToTransform.Code :=
  ⟨Correctness.ScopedPatterns.entry input r, tests input (input.start r) r.premises, result input r⟩

def translate (env : Engine.RelationEnv) (lang : LanguageDef.Source) : Image lang.rewrites.length where
  rules := Vector.ofFn fun i => encode input (lang.rewrites.get i)
  query := (ToTransform.translate env lang).query

theorem perform_port (sites : Frame) (p : Premise) (current : Bindings)
    (next : Witness → Bindings → Continuation) :
    perform (port input sites p) current next = readPort input sites current p next := by
  induction p generalizing sites current next with
  | forAll c x p ih =>
    simp only [port, perform, readPort, ih]
    split <;> split <;> first | rfl | grind
  | freshness _ | relationQuery _ _ => rfl
  | congruence _ _ | scopedStep _ =>
    cases input <;> simp only [port, stepPort, stepEndpoints, perform, request_exact,
      readPort, ask, choose, send, Inputs.missing] <;> rfl

theorem perform_ports (sites : Frame) (ps : List Premise) (current : Bindings)
    (next : List Witness → Bindings → Continuation) :
    visit perform (tests input sites ps) current next = readPorts input sites ps current next := by
  induction ps generalizing sites current next with
  | nil => rfl
  | cons p tail ih => simp only [tests, visit, readPorts, perform_port, ih]

theorem emit_result (r : RewriteRule) (bs : Bindings) :
    emit (result input r) bs = ruleReduct? r bs input := by
  cases input with
  | literal => exact emit_exact r bs
  | schematic =>
    cases decl : r.bindings with
    | none => simp only [result, decl, emit, build_moved, ruleReduct?]
    | some spec =>
      cases h : computedResult r spec <;>
        simp only [result, decl, h, Bool.false_eq_true, ite_false, ite_true, emit,
          support_exact, build_declared, finish_exact, ruleReduct?]
      rfl

theorem start (r : RewriteRule) (i : Nat) (bs : Bindings) :
    (encode input r).start i bs = enter input r i bs := by
  simp only [encode, ToTransform.Code.start, perform_ports, emit_result, enter]
  congr 1

theorem rule_at (env : Engine.RelationEnv) (lang : LanguageDef.Source) (i : Fin lang.rewrites.length) :
    ((translate input env lang).rules.get i) = encode input (lang.rewrites.get i) := by
  simp [translate, Vector.get]
  rfl

theorem one_port_per_condition (r : RewriteRule) :
    (encode input r).tests.length = r.premises.length := tests_length ..

theorem fixed_port (sites : Pattern) (p : Premise) :
    port .literal ⟨sites,none,0⟩ p = ToTransform.test sites p := by
  induction p generalizing sites with
  | forAll c x p ih => simp only [port, ToTransform.test, ih, Inputs.localSites]
  | _ => rfl

theorem fixed_tests (sites : Pattern) (ps : List Premise) :
    tests .literal ⟨sites,none,0⟩ ps = ps.map (ToTransform.test sites) := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp only [tests, fixed_port, Inputs.next, id_eq, ih, List.map_cons]

theorem fixed_rule (r : RewriteRule) : encode .literal r = ToTransform.encode r := by
  simp only [encode, Inputs.start, fixed_tests, result, ToTransform.encode, Correctness.ScopedPatterns.input]

theorem fixed (env : Engine.RelationEnv) (lang : LanguageDef.Source) :
    translate .literal env lang = ToTransform.translate env lang := by
  simp only [translate, fixed_rule, ToTransform.translate]

#print axioms start
#print axioms fixed

end Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.RequestInputs
