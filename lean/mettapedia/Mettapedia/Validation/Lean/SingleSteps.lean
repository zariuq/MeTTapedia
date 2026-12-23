module

public import Mettapedia.Validation.Lean.ProjectionGraph

/-!
# Graphs of single steps

A graph may apply a function to all of its arguments in one step (`Step.betas`), and cite lines of
earlier graphs (`Step.earlier`). The MM0 theory of the receipts has beta for one argument only, and a
receipt proves each claim from its own graph. Here a graph is written out in single steps that stand
on their own.

`(fun x y => b) a c` is reduced at `a`, the result is applied to `c`, and the function that is left is
reduced at `c`. For that the function is typed once more, with `a` put in for `x`. A graph holds no
terms. So a derivation is instantiated by putting the derivations of the arguments in the place of its
variables, and what reads none of them is shared. The derivation of an earlier line is copied, with its
own variables put in. A consumer that has the rule for several arguments asks for the copies only
(`Source.single`). Nothing here is trusted: the result is read like every other graph.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.SingleSteps

open Lean4Lean (VLevel)
open ProjectionReplay (Step Graphs)

/-- A line of the graph that is written out, or of an earlier one. -/
structure Address where
  graph : Option Nat := none
  line : Nat
  deriving BEq, Hashable

/-- What stands for a variable of an old step: a variable of the scope at which the graph is read, by its
index there, one that the new graph binds, by its level, or a step of the new graph that was derived at
the scope `scope`. -/
inductive Value where
  | outer (index : Nat)
  | bound (level : Nat)
  | step (address scope : Nat)
  deriving BEq, Hashable

/-- The values of the variables of an old scope: first `values`, then the variables of the scope at which
the graph is read, without its `dropped` innermost ones. -/
structure Values where
  values : List Value := []
  dropped : Nat := 0

namespace Values

def drop (env : Values) (k : Nat) : Values :=
  ⟨env.values.drop k, env.dropped + (k - env.values.length)⟩

def cons (value : Value) (env : Values) : Values := { env with values := value :: env.values }

def of (env : Values) (i : Nat) : Value :=
  env.values.getD i (.outer (env.dropped + (i - env.values.length)))

end Values

/-- A scope of the new graph: one entry more than `outside`. The entry is the type of a step, or that
of an argument. -/
structure Scope where
  outside : Nat
  length : Nat
  deriving Inhabited

/-- An old step with the values of the variables that it reads, at the least scope that has them. -/
structure Key where
  address : Address
  values : List (Nat × Value)
  scope : Nat
  deriving BEq, Hashable

/-- A step without premises: a variable, by its index, or an old step, by its address. -/
inductive Leaf where
  | var (index : Nat)
  | old (address : Address)
  deriving BEq, Hashable

structure State where
  steps : Array Step := #[]
  /-- The new steps at which a line of an earlier graph was copied. -/
  copied : Array Nat := #[]
  /-- The scope 0 is the one at which the graph is read, whatever its entries are. -/
  scopes : Array Scope := #[⟨0, 0⟩]
  /-- The scope inside another one whose new entry is given by a step: the entry's type, or for `true`
  its value. -/
  entered : Std.HashMap (Nat × Nat × Bool) Nat := {}
  /-- The variables that an old step reads, as a bit mask over the indices of its scope. -/
  reads : Std.HashMap Address Nat := {}
  memo : Std.HashMap Key Nat := {}
  /-- The steps without premises, each once for a scope. -/
  leaves : Std.HashMap (Leaf × Nat) Nat := {}

abbrev M := StateM State

/-- A level without the parameters from `u` on: they are put to zero. -/
def lowered (u : Nat) (l : VLevel) : VLevel :=
  if l.WF u then l else l.inst ((List.range u).map .param)

/-- A step with the levels that it names at `u` parameters. -/
def atLevels (u : Nat) : Step → Step
  | .core (.sortEq a b) => .core (.sortEq (lowered u a) (lowered u b))
  | .core (.const c as bs) => .core (.const c (as.map (lowered u)) (bs.map (lowered u)))
  | .core (.defeq d r ls) => .core (.defeq d r (ls.map (lowered u)))
  | step => step

def bits (mask : Nat) : List Nat :=
  if mask = 0 then [] else (List.range (mask.log2 + 1)).filter mask.testBit

def push (step : Step) : M Nat := modifyGet fun s =>
  (s.steps.size, { s with steps := s.steps.push step })

def leaf (name : Leaf) (scope : Nat) (step : Step) : M Nat := do
  if let some address := (← get).leaves[(name, scope)]? then return address
  let address ← push step
  modifyGet fun s => (address, { s with leaves := s.leaves.insert (name, scope) address })

def enter (scope entry : Nat) (value : Bool) : M Nat := do
  let s ← get
  if let some inside := s.entered[(scope, entry, value)]? then return inside
  let length := (s.scopes.getD scope default).length + 1
  modifyGet fun s => (s.scopes.size, { s with
    scopes := s.scopes.push ⟨scope, length⟩
    entered := s.entered.insert (scope, entry, value) s.scopes.size })

def lengthOf (scope : Nat) : M Nat := return ((← get).scopes.getD scope default).length

/-- The part of a scope that has the `length` outermost new entries. -/
partial def outside (scope length : Nat) : M Nat := do
  let s := (← get).scopes.getD scope default
  if s.length ≤ length then return scope else outside s.outside length

/-- The graphs that a line may cite, the graph that is written out, and the number of universe
parameters at which it is read. -/
structure Source where
  graphs : Graphs
  graph : Array Step
  levels : Nat
  /-- Are functions of several arguments written out, too? -/
  single : Bool := true

def Source.step (source : Source) (a : Address) : Step :=
  let steps? := match a.graph with
    | none => some source.graph
    | some g => source.graphs[g]?.map ProjectionReplay.Graph.steps
  steps?.bind (·[a.line]?) |>.getD (.natLit 0)

variable (source : Source)

partial def variablesOf (a : Address) : M Nat := do
  if let some mask := (← get).reads[a]? then return mask
  let here (bound line : Nat) : M Nat := return (← variablesOf { a with line }) >>> bound
  let all (refs : List (Nat × Nat)) : M Nat :=
    refs.foldlM (fun mask (bound, line) => return mask ||| (← here bound line)) 0
  let mask ← match source.step a with
    | .core (.var i) => pure (1 <<< i)
    | .core (.weak k i) => return (← here 0 i) <<< k
    | .earlier k g line => return (← variablesOf { graph := some g, line }) <<< k
    | .core (.betas k domains body args) =>
      return ((← all ((domains ++ [body]).zipIdx.map Prod.swap)) <<< k) ||| (← all (args.map (0, ·)))
    | step => all step.premises
  modifyGet fun s => (mask, { s with reads := s.reads.insert a mask })

/-- The variables outside a function that its domains and its body read. -/
def functionVariables (a : Address) (domains : List Nat) (body : Nat) : M Nat :=
  (domains ++ [body]).zipIdx.foldlM (init := 0) fun mask (line, bound) =>
    return mask ||| ((← variablesOf source { a with line }) >>> bound)

/-- The values of the variables `mask`, and the least scope around `scope` that has them. -/
def least (env : Values) (mask scope : Nat) : M (List (Nat × Value) × Nat) := do
  let mut length := 0
  let mut values := []
  for v in bits mask do
    let value := env.of v
    values := (v, value) :: values
    let needed ← match value with
      | .outer _ => pure 0
      | .bound level => pure (level + 1)
      | .step _ from_ => lengthOf from_
    length := max length needed
  return (values, ← outside scope length)

mutual

/-- Write out the old step at `a`, with the values `env` of the variables of its scope, in the new scope
`scope`. The result is its address. -/
partial def write (a : Address) (env : Values) (scope : Nat) : M Nat := do
  let (address, home) ← settle a env scope
  let k := (← lengthOf scope) - (← lengthOf home)
  if k = 0 then return address else push (.core (.weak k address))

/-- The same at the least scope: the result is the address there, and that scope. -/
partial def settle (a : Address) (env : Values) (scope : Nat) : M (Nat × Nat) := do
  let variable_ (index : Nat) := return (← leaf (.var index) scope (.core (.var index)), scope)
  let old := source.step a
  match old with
  | .core (.weak k line) => settle { a with line } (env.drop k) scope
  | .earlier k g line =>
    let (address, home) ← settle { graph := some g, line } (env.drop k) scope
    modifyGet fun s => ((address, home), { s with copied := s.copied.push address })
  | .core (.var v) =>
    match env.of v with
    | .outer index => variable_ ((← lengthOf scope) + index)
    | .bound level => variable_ ((← lengthOf scope) - 1 - level)
    | .step address from_ => return (address, from_)
  | .family .. | .natOp _ _ (some _) => return (← writeLiteral a old scope, scope)
  | _ =>
    if let [] := old.premises then
      unless old matches .core (.betas ..) do
        return (← leaf (.old a) scope (atLevels source.levels old), scope)
    let (values, home) ← least env (← variablesOf source a) scope
    let key : Key := ⟨a, values, home⟩
    if let some address := (← get).memo[key]? then return (address, home)
    let address ← writeStep a old env home
    modifyGet fun s => ((address, home), { s with memo := s.memo.insert key address })

/-- A family, and an operation that names one. The roles of a family are read at scopes of their own,
whose entries are fixed by the family: they are written as they stand, at the scope 0. -/
partial def writeLiteral (a : Address) (step : Step) (scope : Nat) : M Nat := do
  match step with
  | .natOp op args (some line) =>
    let family ← write { a with line } {} 0
    leaf (.old a) scope (.natOp op args (some family))
  | .family kind name roles =>
    if let some address := (← get).memo[Key.mk a [] 0]? then return address
    let mut written := []
    for (role, line) in roles do
      -- a scope of its own for each role
      let own ← modifyGet fun s => (s.scopes.size, { s with scopes := s.scopes.push ⟨0, 0⟩ })
      written := (role, ← write { a with line } {} own) :: written
    let address ← push (.family kind name written.reverse)
    modifyGet fun s => (address, { s with memo := s.memo.insert ⟨a, [], 0⟩ address })
  | step => push step

partial def writeStep (a : Address) (step : Step) (env : Values) (scope : Nat) : M Nat := do
  let here (line : Nat) := write { a with line } env scope
  let bound (inside line : Nat) : M Nat := do
    write { a with line } (env.cons (.bound (← lengthOf scope))) inside
  match step with
  | .core (.symm i) => push (.core (.symm (← here i)))
  | .core (.eta i) => push (.core (.eta (← here i)))
  | .core (.trans i j) => push (.core (.trans (← here i) (← here j)))
  | .core (.app i j) => push (.core (.app (← here i) (← here j)))
  | .core (.conv i j) => push (.core (.conv (← here i) (← here j)))
  | .expand i j => push (.expand (← here i) (← here j))
  | .core (.proofIrrel i j k) => push (.core (.proofIrrel (← here i) (← here j) (← here k)))
  | .field n i j refs => push (.field n (← here i) (← here j) (← refs.mapM here))
  | .project i j args => push (.project (← here i) (← here j) (← args.mapM here))
  | .core (.lam i j) =>
    let domain ← here i
    push (.core (.lam domain (← bound (← enter scope domain false) j)))
  | .core (.pi i j) =>
    let domain ← here i
    push (.core (.pi domain (← bound (← enter scope domain false) j)))
  | .core (.beta i j) =>
    let arg ← here j
    push (.core (.beta (← bound (← enter scope arg true) i) arg))
  | .core (.betas k domains body args) =>
    if !source.single then
      let mut env := env.drop k
      let (_, home) ← least env (← functionVariables source a domains body) scope
      let mut inside := home
      let mut types := []
      for line in domains do
        let domain ← write { a with line } env inside
        types := domain :: types
        env := env.cons (.bound (← lengthOf inside))
        inside ← enter inside domain false
      let body ← write { a with line := body } env inside
      let args ← args.mapM here
      return ← push (.core (.betas ((← lengthOf scope) - (← lengthOf home)) types.reverse body args))
    -- reduce at one argument after the other: `left ≡ f c` gives `left c' ≡ f c c'`, and so on
    let mut env := env.drop k
    let mut equation? : Option Nat := none
    let mut later := domains
    for line in args do
      later := later.drop 1
      let arg ← here line
      let inside ← enter scope arg true
      let function ← writeFunction a later body (env.cons (.bound (← lengthOf scope))) inside
      let reduced ← push (.core (.beta function arg))
      equation? ← match equation? with
        | none => pure (some reduced)
        | some equation => do
          let applied ← push (.core (.app equation arg))
          pure (some (← push (.core (.trans applied reduced))))
      env := env.cons (.step arg scope)
    return equation?.getD 0
  | step => push step

/-- The function with the domains `domains` and the given body, lines of the graph of `a`. -/
partial def writeFunction (a : Address) (domains : List Nat) (body : Nat) (env : Values)
    (scope : Nat) : M Nat := do
  match domains with
  | [] => write { a with line := body } env scope
  | line :: lines =>
    let domain ← write { a with line } env scope
    let inside ← enter scope domain false
    let rest ← writeFunction a lines body (env.cons (.bound (← lengthOf scope))) inside
    push (.core (.lam domain rest))

end

/-- The graph in single steps, and the lines of it that were copied from earlier graphs. -/
def expand : Array Step × Array Nat :=
  if source.graph.any fun step => step matches .earlier .. || source.single && step matches .core (.betas ..) then
    let (_, s) := (write source { line := source.graph.size - 1 } {} 0).run {}
    (s.steps, s.copied)
  else (source.graph, #[])

/-! ## Steps of the core calculus -/

/-- The step of the core calculus, or what else it is. -/
private def core : Step → Except String DerivationReplay.Step
  | .core step => .ok step
  | .field .. | .project .. | .expand .. => .error "a step about a projection"
  | .natLit _ | .strLit _ | .natExpand _ | .strExpand _ | .natOp .. | .family .. =>
    .error "a step about a literal"
  | .earlier .. => .error "a line of another graph"

/-- The lines of its own graph that a step names. -/
def references : Step → List Nat
  | .core (.weak _ line) | .natOp _ _ (some line) => [line]
  | .core (.betas _ domains body args) => domains ++ body :: args
  | .family _ _ roles => roles.map (·.2)
  | step => step.premises.map (·.2)

/-- Does every step name earlier lines only? The writing out ends on such a graph. -/
def backward (graph : Array Step) : Bool :=
  graph.zipIdx.all fun (step, i) => (references step).all (· < i)

/-- The evidence for a declaration with `levels` universe parameters, for a consumer that knows the steps
of the core calculus and reads each graph on its own. With `single` it needs functions of several arguments
written out as well. `graphs` are the earlier graphs. The result has those of this declaration as well. -/
def coreEvidence (graphs : Graphs) (levels : Nat) (evidence : DerivationReplay.Evidence Step) (single : Bool) :
    Except String (DerivationReplay.Evidence DerivationReplay.Step × Graphs) :=
  let read (graph : Array Step) : StateT Graphs (Except String) (Array DerivationReplay.Step) := do
    if graph.isEmpty then return #[]
    unless backward graph do throw "a step names a later line"
    let graphs ← get
    set (graphs.insert graphs.size ⟨levels, graph, #[]⟩ : Graphs)
    (expand { graphs, graph, levels, single }).1.mapM fun step => liftM (core step)
  StateT.run (s := graphs) do
    return {
      formation := ← read evidence.formation
      value := ← read evidence.value
      lets := ← evidence.lets.mapM read
      axiomLevel? := evidence.axiomLevel? }

end Mettapedia.Validation.Lean.SingleSteps
