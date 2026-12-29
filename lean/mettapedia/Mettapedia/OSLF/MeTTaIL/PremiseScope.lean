module

public import Mettapedia.OSLF.MeTTaIL.ReferenceMatching
public import Mettapedia.OSLF.MeTTaIL.ContextualArguments

/-!
# Substitutions at the ports of a premise

A capture records a value in the context of its first match. A use
states how the dependency telescope of that value maps into the
context at that particular occurrence. The two maps need not put the
same variables in the same order.

Reading a request first recovers the abstraction at its binding site,
then applies it at the request. Reading a reply reverses those roles.
Only the map being inverted must be a pattern. In particular copying
an argument in a produced expression is allowed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax Match RuleBinding
open DeclaredInstantiation (firstOccurrence? bindingArguments?)

/-- A value captured under `capture` binders, moved to a use under `use` binders: lifted past the binders it is moved
under, or lowered past those it leaves; none when it uses one of the binders it leaves. -/
def moveBVars (capture use : ℕ) (value : Pattern) : Option Pattern :=
  if capture ≤ use then some (Substitution.liftBVars 0 (use - capture) value)
  else Substitution.lowerBVars? 0 (capture - use) value

/-- The elements a collection rest splices in, each moved from the capture of its metavariable to the depth of the
use (`moveBVars`). -/
def restSpliceMoved? (lhs : Pattern) (bindings : Bindings) (d : ℕ) (ct : CollType) :
    Option String → Option (List Pattern × Option String)
  | none => some ([], none)
  | some rv =>
      match bindings.find? (·.1 == rv) with
      | some (_, .collection boundCt relems none) =>
          if boundCt == ct then
            match captureDepth rv 0 lhs with
            | some dc => (relems.mapM (moveBVars dc d)).map fun moved => (moved, none)
            | none => some (relems, none)
          else some ([], some rv)
      | _ => some ([], some rv)

mutual
/-- **Instantiation by the capture convention**: each value is moved from the depth where the matched side captured
it to the depth where the produced side uses it (`moveBVars`), and there is none when a value would leave a binder it
uses. When every use is at least as deep as its capture, this is the scope-correct applier
(`applyBindingsMoved?_of_keeps`). -/
def applyBindingsMoved? (lhs : Pattern) (bindings : Bindings) : ℕ → Pattern → Option Pattern
  | d, .fvar x =>
    match bindings.find? (·.1 == x) with
    | some (_, val) =>
        match captureDepth x 0 lhs with
        | some dc => moveBVars dc d val
        | none => some val
    | none => some (.fvar x)
  | _, .bvar n => some (.bvar n)
  | d, .apply c args => (applyBindingsMovedList? lhs bindings d args).map (.apply c)
  | d, .lambda nm body => (applyBindingsMoved? lhs bindings (d + 1) body).map (.lambda nm)
  | d, .multiLambda n nms body => (applyBindingsMoved? lhs bindings (d + n) body).map (.multiLambda n nms)
  | d, .subst body repl =>
      (applyBindingsMoved? lhs bindings d repl).bind fun r =>
        (applyBindingsMoved? lhs bindings (d + 1) body).map fun b => Substitution.instantiateBVar r b
  | d, .collection ct elems rest =>
      (applyBindingsMovedList? lhs bindings d elems).bind fun es =>
        (restSpliceMoved? lhs bindings d ct rest).map fun spliced => .collection ct (es ++ spliced.1) spliced.2

/-- Instantiation by the capture convention, along a list. -/
def applyBindingsMovedList? (lhs : Pattern) (bindings : Bindings) : ℕ → List Pattern → Option (List Pattern)
  | _, [] => some []
  | d, p :: ps =>
      (applyBindingsMoved? lhs bindings d p).bind fun q =>
        (applyBindingsMovedList? lhs bindings d ps).map fun qs => q :: qs
end

/-- All information needed to move between two uses of a variable.
No ordering is imposed on the slots of either application. -/
inductive Passage where
  | keep
  | move (source target : Nat)
  | apply (domains : List TypeExpr) (source : Nat) (args : List Pattern)
      (target : Nat) (params : List Pattern) (outer : Nat)
  | blocked

def Passage.act : Passage → Pattern → Option Pattern
  | .keep, t => some t
  | .move d e, t => moveBVars d e t
  | .apply ds d args e params outer, t => do
      let v ← recoverValue? ds (max outer (t.looseBVarRange - d)) d args t
      instantiateValue? v v.ambient e params
  | .blocked, _ => none

/-- An accepted relocation has one body whose two instances are
exactly its input and its output. -/
theorem Passage.instances {ds d xs e ys outer s t}
    (h : (Passage.apply ds d xs e ys outer).act s = some t) :
    ∃ (v : ContextualValue), v.dependencies = ds ∧ v.ambient = max outer (s.looseBVarRange - d) ∧
      instantiateValue? v v.ambient d xs = some s ∧ instantiateValue? v v.ambient e ys = some t := by
  obtain ⟨v,read,output⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨eq,_⟩ := recoverValue?_instance read
  have scope := congrArg ContextualValue.ambient eq
  refine ⟨v,congrArg ContextualValue.dependencies eq,scope,?_,output⟩
  rw [scope]
  exact recoverValue?_forward _ _ _ _ _ _ read

/-- Application arguments can mention ambient variables that are
absent from the head, as in applying the identity to an open term. -/
def extraScope (depth : Nat) (args : List Pattern) : Nat :=
  args.foldr (fun p n => max (p.looseBVarRange - depth) n) 0

def Passage.supply (op : Passage) (args : List Pattern) : Passage :=
  match op with
  | .apply ds d xs e _ _ => .apply ds d xs e args (extraScope e args)
  | other => if args.isEmpty then other else .blocked

/-- A matcher can return a value at its first occurrence, or it can
already have abstracted that occurrence over the declared parameters. -/
inductive BindingPlace
  | occurrence
  | parameters

/-- Rule position, followed by the number of surrounding quantifiers.
A quantifier shadows a name only in its own body. -/
structure Address where
  rule : RewriteRule
  spec : RuleBindingSpec
  index : Nat := 0
  nested : Nat := 0
  locals : List String := []
  place : BindingPlace := .occurrence

def hasPremiseUse (spec : RuleBindingSpec) (x : String) : Bool :=
  spec.occurrences.any fun u => u.name == x && match u.site with
    | .premise .. => true
    | _ => false

/-- A new parameter first encountered in a premise has no left-hand
binding occurrence. Store it in its own dependency telescope. A
parameter already captured on the left keeps its original context. -/
def dependencySites (r : RewriteRule) : List Pattern :=
  if r.premises.isEmpty then [] else
  match r.bindings with
  | none => []
  | some spec =>
    spec.dependencies.filterMap fun (x,ds) =>
      if hasPremiseUse spec x && (firstOccurrence? x r.left).isNone then
        some (.multiLambda ds.length [] (.fvar x))
      else none

def Address.start (r : RewriteRule) : Option Address :=
  match r.bindings with
  | none => none
  | some spec =>
    if r.premises.isEmpty then none else
    if spec.dependencies.any (fun d => !d.2.isEmpty) ||
       spec.occurrences.any (fun o => match o.site with | .premise .. => true | _ => false)
    then some {rule := r, spec} else none

def Address.next (p : Address) : Address := { p with index := p.index+1 }
def Address.under (x : String) (p : Address) : Address :=
  { p with nested := p.nested+1, locals := x :: p.locals }

/-- An explicitly applied head supplies its arguments at the stated
depth. An application in the reply cannot change the depth at which
the request itself opens a captured parameter. -/
def Address.appliedSource (p : Address) : Bool :=
  p.spec.occurrences.any fun u => match u.site with
    | .premise i q 0 => i == p.index && q == p.nested && u.path.isEmpty
    | _ => false

/-- The order at the first binding matters only when the caller
retains a concrete instance. A body already in its parameter telescope
uses the variables in order. -/
def Address.binding? (a : Address) (name : String) (d : Nat) :
    Option (List TypeExpr × Nat × List Pattern) := do
  let domains ← dependencies? a.spec name
  match a.place with
  | .occurrence => return (domains,d,← bindingArguments? a.rule a.spec d name)
  | .parameters => return (domains,domains.length,CaptureBindingSpec.captureSpine domains.length domains.length)

/-- Only the addressed occurrences override the convention of
transport by capture. A missing or ambiguous application of a
declared contextual variable has no reading. -/
def atUse (sites : Pattern) (address : Option Address) (port : Nat) (receiving : Bool)
    (name : String) (path : List Nat) (depth : Nat) : Passage :=
  let bound := captureDepth name 0 sites
  let implicitUse :=
    if receiving then Passage.move depth (bound.getD 0)
    else match bound with | some d => Passage.move d depth | none => Passage.keep
  match address with
  | none => implicitUse
  | some a =>
    if name ∈ a.locals ∨ (hasPremiseUse a.spec name = false ∧
        (dependencies? a.spec name).all List.isEmpty = true) then implicitUse else
    match a.binding? name (bound.getD 0),
        arguments? a.rule a.spec name (.premise a.index a.nested port) path with
    | some (domains,d,params), some args =>
      if receiving then .apply domains depth args d params 0
      else .apply domains d params depth args 0
    | _, _ => .blocked

/-- The actual patterns under the caller's binders, and the next premise. -/
structure Frame where
  sites : Pattern
  address : Option Address := none
  /-- The context of a quantified member, before entering any of its own binders. -/
  depth : Nat := 0

def Frame.forward (f : Frame) (port : Nat) := atUse f.sites f.address port false
def Frame.backward (f : Frame) (port : Nat) := atUse f.sites f.address port true

/-- Structural readout of a collection after its value has been supplied. -/
def closedElements (kind : CollType) : Pattern → Option (List Pattern)
  | .collection actual values none => if actual == kind then some values else none
  | _ => none

/-- A request may still be schematic. Keep the unresolved tail distinct
from an actual empty sequence. A finished result requires a sequence. -/
def asRemainder (name : String) : Option (List Pattern) → List Pattern × Option String
  | some xs => (xs, none)
  | none => ([], some name)

/-- A bound variable is the only object whose head an occurrence
substitution can change. Its argument can be an entire collection.
For an existing list the members travel in their original order. -/
def restContribution (kind : CollType) (name : String) (act : Pattern → Option Pattern) :
    Pattern → Option (List Pattern × Option String)
  | .bvar i => some (asRemainder name ((act (.bvar i)).bind (closedElements kind)))
  | .collection actual xs none =>
    if actual == kind then (xs.mapM act).map fun ys => (ys, none)
    else some ([], some name)
  | _ => some ([], some name)

theorem index_moved (d e i : ℕ) (kind : CollType) :
    (moveBVars d e (.bvar i)).bind (closedElements kind) = none := by
  simp only [moveBVars, Substitution.liftBVars, Substitution.lowerBVars?]
  split_ifs <;> rfl

namespace Frame

/-- An operand contains its own written applications. Here the
arguments are at the occurrence itself, so only the binding site
needs to be looked up. A quantified local takes precedence. -/
def parameter (f : Frame) (x : String) (depth : Nat) : Passage :=
  let bound := captureDepth x 0 f.sites
  let implicitUse := match bound with | some d => Passage.move d depth | none => .keep
  match f.address with
  | none => implicitUse
  | some a =>
    if x ∈ a.locals then implicitUse else
    match a.binding? x (bound.getD 0) with
    | some (ds,d,params) => .apply ds d params depth [] 0
    | none => implicitUse

def call (f : Frame) (bs : Bindings) (d : Nat) (x : String)
    (args : List Pattern) : Option Pattern := do
  let value ← bs.lookup x
  ((f.parameter x d).supply args).act value

def splice (f : Frame) (bs : Bindings) (d : Nat) (k : CollType) :
    Option String → Option (List Pattern)
  | none => some []
  | some x => (f.call bs d x []).bind (closedElements k)

mutual
/-- Simultaneous substitution through an operand. Only the syntax
written in the rule is traversed. A value from the assignment is
inserted as it stands, even if it mentions a name in that assignment. -/
def expression (f : Frame) (bs : Bindings) (d : Nat) : Pattern → Option Pattern
  | .fvar x => f.call bs d x []
  | .bvar i => some (.bvar i)
  | .apply c args =>
    let ordinary := fun _ : Unit => (expressions f bs d args).map (.apply c)
    match args with
    | .fvar x :: xs =>
      if c == Pattern.evalHead then do
        let actual ← expressions f bs d xs
        f.call bs d x actual
      else ordinary ()
    | _ => ordinary ()
  | .lambda n t => (expression f bs (d+1) t).map (.lambda n)
  | .multiLambda k ns t => (expression f bs (d+k) t).map (.multiLambda k ns)
  | .subst t u => do
    let body ← expression f bs (d+1) t
    let value ← expression f bs d u
    return Substitution.instantiateBVar value body
  | .collection k xs rest => do
    let fields ← expressions f bs d xs
    let suffix ← f.splice bs d k rest
    return .collection k (fields ++ suffix) none
termination_by structural p => p

def expressions (f : Frame) (bs : Bindings) (d : Nat) : List Pattern → Option (List Pattern)
  | [] => some []
  | p :: ps => do
    let t ← expression f bs d p
    let ts ← expressions f bs d ps
    return t :: ts
termination_by structural ps => ps
end

/-- Concrete operands can use variables from the surrounding
assignment. The binding site's spine is still inverted as written.
Only the supplied arguments at a use are instantiated. -/
def resolveUse (f : Frame) (current : Bindings) : Passage → Passage
  | .apply domains d args e operands _ =>
    match f.expressions current e operands with
    | some actual => .apply domains d args e actual (extraScope e actual)
    | none => .blocked
  | op => op

/-- A produced occurrence is a use of the final assignment. Its
arguments can be computed from that assignment. No inverse at this
occurrence is needed. -/
def production (f : Frame) (x : String) (path : List Nat) (d : Nat) : Passage :=
  match f.address with
  | none => .blocked
  | some a =>
    if implicitCapture a.rule a.spec x then f.parameter x d else
    match a.binding? x ((captureDepth x 0 f.sites).getD 0), arguments? a.rule a.spec x .right path with
    | some (ds,origin,spine), some args => .apply ds origin spine d args 0
    | _,_ => .blocked

def conclusion (f : Frame) (bs : Bindings) (x : String) (path : List Nat) (d : Nat) : Option Pattern := do
  let value ← bs.lookup x
  (f.resolveUse bs (f.production x path d)).act value

/-- A declared result must supply all its variables. In particular a
missing collection rest cannot silently stand for an empty collection. -/
def finishRest (f : Frame) (bs : Bindings) (path : List Nat) (d : Nat) (k : CollType) :
    Option String → Option (List Pattern)
  | none => some []
  | some x => (f.conclusion bs x path d).bind (closedElements k)

mutual
def finish (f : Frame) (bs : Bindings) (path : List Nat) (d : Nat) : Pattern → Option Pattern
  | .fvar x => f.conclusion bs x path d
  | .bvar i => some (.bvar i)
  | .apply op args => (finished f bs path d 0 args).map (.apply op)
  | .lambda hint body => (finish f bs (path ++ [0]) (d+1) body).map (.lambda hint)
  | .multiLambda k hints body => (finish f bs (path ++ [0]) (d+k) body).map (.multiLambda k hints)
  | .subst body arg => do
    let value ← finish f bs (path ++ [1]) d arg
    let hole ← finish f bs (path ++ [0]) (d+1) body
    return Substitution.instantiateBVar value hole
  | .collection k xs rest => do
    let fields ← finished f bs path d 0 xs
    let more ← f.finishRest bs (path ++ [xs.length]) d k rest
    return .collection k (fields ++ more) none
termination_by structural p => p

def finished (f : Frame) (bs : Bindings) (path : List Nat) (d i : Nat) : List Pattern → Option (List Pattern)
  | [] => some []
  | t::ts => do
    let v ← finish f bs (path ++ [i]) d t
    let vs ← finished f bs path d (i+1) ts
    return v :: vs
termination_by structural ts => ts
end

def sending (f : Frame) (bs : Bindings) (port : Nat) (x : String) (path : List Nat) (d : Nat) :=
  f.resolveUse bs (f.forward port x path d)

variable (f : Frame) (port : Nat) (bs : Bindings)

def rest (k : CollType) (path : List Nat) (d : Nat) :
    Option String → Option (List Pattern × Option String)
  | none => some ([],none)
  | some x =>
    match bs.find? (·.1 == x) with
    | some (_, v) => restContribution k x (f.sending bs port x path d).act v
    | none => some ([],some x)

mutual
def instantiate : List Nat → Nat → Pattern → Option Pattern
  | path,d,.fvar x =>
    match bs.find? (·.1 == x) with
    | some (_, val) => (f.sending bs port x path d).act val
    | none => some (.fvar x)
  | _,_,.bvar n => some (.bvar n)
  | path,d,.apply c xs => (arguments path d 0 xs).map (.apply c)
  | path,d,.lambda hint b => (instantiate (path ++ [0]) (d+1) b).map (.lambda hint)
  | path,d,.multiLambda n hints b => (instantiate (path ++ [0]) (d+n) b).map (.multiLambda n hints)
  | path,d,.subst b v => do
    let arg ← instantiate (path ++ [1]) d v
    let body ← instantiate (path ++ [0]) (d+1) b
    return Substitution.instantiateBVar arg body
  | path,d,.collection k xs tail => do
    let fields ← arguments path d 0 xs
    let more ← f.rest port bs k (path ++ [xs.length]) d tail
    return .collection k (fields ++ more.1) more.2

def arguments : List Nat → Nat → Nat → List Pattern → Option (List Pattern)
  | _,_,_,[] => some []
  | path,d,i,x::xs => do
    let value ← instantiate (path ++ [i]) d x
    let values ← arguments path d (i+1) xs
    return value :: values
end

def readback (d : Nat) (p result : Pattern) : List Bindings :=
  matchPatternReading (· == ·) (fun x path depth => (f.backward port x path depth).act) [] d p result

end Frame

#print axioms Passage.instances

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
