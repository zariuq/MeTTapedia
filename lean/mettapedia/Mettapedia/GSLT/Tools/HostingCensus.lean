module

public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.RewriteSchemas
public import Mettapedia.GSLT.Compilation.Hosting.Premises.BoundedCalls
public import Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Std.Data.HashMap
public import Std.Data.HashSet
public meta import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.RewriteSchemas
public meta import Mettapedia.GSLT.Compilation.Hosting.Premises.BoundedCalls
public meta import Mettapedia.GSLT.Compilation.Hosting.Premises.FirstOrder
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public meta import Std.Data.HashMap
public meta import Std.Data.HashSet

/-!
# How the modules of a library are hosted

`#hosting_census` says how the presentation of each module file is hosted on the Transform step, and when a check fails, at
which questions. It searches for what the checks of `Hosting.Premises` take (stages, weights, size facts, marks), and runs
the checks on what it finds. A check that passes is the computation its soundness theorem asks for; nothing is concluded from
the search.
-/

@[expose] public meta section

set_option autoImplicit false

namespace Mettapedia.GSLT.Tools.HostingCensus

open Mettapedia.GSLT
open Mettapedia.GSLT.Compilation
open Mettapedia.GSLT.Compilation.Hosting
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines (unknowns)
open Uniform.DemandTransformation (Clause Goal modedCheck)
open Premises.Descent (nodes one_le_nodes)
open Premises.DescentCheck (part nodes_part_le partTm exactPart startAt plan boundedCheck smallerCheck asked)
open Premises.ClauseLevels (targets mayMatch)
open Premises.LinearMeasures
open Premises.WeightedStages
open Premises.FiniteCalls
open Premises.BoundedCalls
open Mettapedia.GSLT.LanguageDef.ModuleSource (ModuleData)

instance : Inhabited Tm := ⟨.var 0⟩

instance : Inhabited Clause := ⟨{ relation := 0, input := default, output := default, body := [] }⟩

/-! ## The measures searched -/

/-- The states of the measures searched: the size of a part; nothing; and a term whose labels have weights, by the role it
is read in. Below a label come its arguments, below a collection its elements. -/
inductive State where
  | part (path : List Bool)
  | nothing
  | term (role : ℕ)
  | label (role : ℕ)
  | arguments (role label position : ℕ)
  | items
  | collection
  | elements
  deriving DecidableEq, Hashable, Inhabited

/-- The weight of a label: a number of its own, and how many times each argument is counted. -/
structure Entry where
  own : ℕ
  times : Array ℕ
  deriving Inhabited

/-- The weights of labels, by role. A label without an entry counts one for each argument. -/
abbrev Entries := Std.HashMap (ℕ × ℕ) Entry

/-- How an application is counted in the size of a part. -/
def sizeCount : List Bool → Count State
  | [] => ⟨1, (1, .part []), (1, .part [])⟩
  | false :: path => ⟨0, (1, .part path), (0, .nothing)⟩
  | true :: path => ⟨0, (0, .nothing), (1, .part path)⟩

/-- The weights of labels as weights of values. -/
def weightsOf (entries : Entries) : Weights State :=
  let listed : Std.HashMap ℕ (List (ℕ × Count State)) := entries.fold (fun lists (role, label) entry =>
    lists.insert role ((label, ⟨entry.own, (0, .nothing), (1, .arguments role label 0)⟩) :: lists.getD role [])) {}
  { leaf := fun q => match q with
      | .part _ => 1
      | _ => 0
    code := fun q => match q with
      | .part _ => (1, 1, .part [])
      | .nothing => (0, 0, .nothing)
      | _ => (1, 1, .term 0)
    app := fun q => match q with
      | .part path => sizeCount path
      | .nothing => ⟨0, (0, .nothing), (0, .nothing)⟩
      | .term _ => ⟨1, (1, .term 0), (1, .term 0)⟩
      | .label _ => ⟨0, (1, .items), (1, .items)⟩
      | .arguments role label position => match (entries.get? (role, label)).bind fun entry => entry.times[position]? with
          | some times => ⟨0, (times, .term 0), (1, .arguments role label (position + 1))⟩
          | none => ⟨1, (1, .term 0), (1, .items)⟩
      | .items => ⟨1, (1, .term 0), (1, .items)⟩
      | .collection => ⟨0, (1, .items), (1, .elements)⟩
      | .elements => ⟨0, (1, .items), (1, .items)⟩
    heads := fun q => match q with
      | .term role => [(2, ⟨0, (0, .nothing), (1, .label role)⟩), (6, ⟨0, (0, .nothing), (1, .collection)⟩)]
      | .label role => listed.getD role []
      | _ => [] }

theorem countAt_part (entries : Entries) (path : List Bool) (e : Expr) :
    (weightsOf entries).countAt (.part path) e = sizeCount path := by
  cases e <;> rfl

/-- At the state of a path, a value weighs the size of its part. -/
theorem weigh_part (entries : Entries) : ∀ (e : Expr) (path : List Bool),
    (weightsOf entries).weigh (.part path) e = nodes (part path e)
  | .sym _, path => by cases path <;> rfl
  | .name _, path => by cases path <;> rfl
  | .code e, path => by
      have inner := weigh_part entries e []
      have here : (weightsOf entries).weigh (.part path) (.code e) = 1 + 1 * (weightsOf entries).weigh (.part []) e := rfl
      rw [here, inner]
      cases path <;> simp [part, nodes, Nat.add_comm]
  | .app f a, [] => by
      have first := weigh_part entries f []
      have second := weigh_part entries a []
      simp only [Weights.weigh, countAt_part, sizeCount, first, second, part, nodes]
      omega
  | .app f a, false :: path => by
      simp [Weights.weigh, countAt_part, sizeCount, weigh_part entries f path, part]
  | .app f a, true :: path => by
      simp [Weights.weigh, countAt_part, sizeCount, weigh_part entries a path, part]

/-- **The measure of the weights of labels.** -/
def measureOf (entries : Entries) : Measure State :=
  { weightsOf entries with
    least := fun q => match q with
      | .part _ => 1
      | _ => 0
    above := fun q => match q with
      | .part _ => .part []
      | q => q
    least_le := fun q e => by
      cases q with
      | part path =>
          rw [weigh_part]
          exact one_le_nodes _
      | _ => exact Nat.zero_le _
    le_above := fun q e => by
      cases q with
      | part path =>
          show (weightsOf entries).weigh (.part path) e ≤ (weightsOf entries).weigh (.part []) e
          rw [weigh_part, weigh_part]
          exact nodes_part_le path e
      | _ => exact le_rfl }

/-! ## The questions of a program -/

/-- The goals of a clause that ask, with their positions. -/
def questionsOf (c : Clause) : List (ℕ × ℕ × Tm × Tm) :=
  c.body.zipIdx.filterMap fun (g, passed) => match g with
    | .ask relation input output => some (passed, relation, input, output)
    | .query _ => none

/-- A compiled program, with its hosted clauses, and the clauses each question may be answered by. -/
structure Program where
  clauses : List Clause
  array : Array Clause
  top : List ℕ
  answering : Std.HashMap (ℕ × ℕ) (List ℕ)

/-- A program with its hosted clauses. -/
def Program.of (clauses : List Clause) (top : List ℕ) : Program := Id.run do
  let mut answering : Std.HashMap (ℕ × ℕ) (List ℕ) := {}
  for (c, i) in clauses.zipIdx do
    for (passed, relation, input, _) in questionsOf c do
      answering := answering.insert (i, passed) (targets clauses relation input)
  return ⟨clauses, clauses.toArray, top, answering⟩

/-- A question of a clause, with the clauses it may be answered by. -/
structure Question where
  clause : ℕ
  passed : ℕ
  relation : ℕ
  input : Tm
  targets : List ℕ
  deriving Inhabited

/-- The relations the hosted clauses ask, through the clauses of relations not settled. -/
def relationsWithin (p : Program) (settled : List ℕ) : List ℕ := Id.run do
  let mut seen : List ℕ := []
  let mut work := (p.top.filterMap fun i => p.array[i]?).flatMap asked
  while !work.isEmpty do
    let r := work.head!
    work := work.tail!
    if !seen.contains r && !settled.contains r then
      seen := r :: seen
      work := (p.clauses.filter fun c => c.relation == r).flatMap asked ++ work
  return seen

/-- The questions of the clauses of some relations to those relations. -/
def questions (p : Program) (within : List ℕ) : Array Question := Id.run do
  let mut out : Array Question := #[]
  for i in [0:p.array.size] do
    let c : Clause := p.array[i]!
    if within.contains c.relation then
      for (passed, relation, input, _) in questionsOf c do
        if within.contains relation then
          out := out.push ⟨i, passed, relation, input, p.answering.getD (i, passed) []⟩
  return out

/-- **The strongly connected groups of a graph**, numbered so that no edge goes to a later group (Tarjan 1972). -/
def groups (size : ℕ) (next : Array (List ℕ)) : Array ℕ := Id.run do
  let mut number := Array.replicate size 0
  let mut low := Array.replicate size 0
  let mut onStack := Array.replicate size false
  let mut stack : List ℕ := []
  let mut group := Array.replicate size 0
  let mut counter := 1
  let mut found := 0
  for start in [0:size] do
    if number[start]! == 0 then
      let mut work : List (ℕ × List ℕ) := [(start, next[start]!)]
      number := number.set! start counter
      low := low.set! start counter
      counter := counter + 1
      stack := start :: stack
      onStack := onStack.set! start true
      while !work.isEmpty do
        let (v, rest) := work.head!
        match rest with
        | w :: rest =>
            work := (v, rest) :: work.tail!
            if number[w]! == 0 then
              number := number.set! w counter
              low := low.set! w counter
              counter := counter + 1
              stack := w :: stack
              onStack := onStack.set! w true
              work := (w, next[w]!) :: work
            else if onStack[w]! then
              low := low.set! v (min low[v]! number[w]!)
        | [] =>
            work := work.tail!
            if low[v]! == number[v]! then
              let mut more := true
              while more do
                let w := stack.head!
                stack := stack.tail!
                onStack := onStack.set! w false
                group := group.set! w found
                more := w != v
              found := found + 1
            match work with
            | (u, _) :: _ => low := low.set! u (min low[u]! low[v]!)
            | [] => pure ()
  return group

/-- The groups of the clauses linked by some questions. -/
def groupsOf (p : Program) (active : Array Question) : Array ℕ := Id.run do
  let mut next : Array (List ℕ) := Array.replicate p.array.size []
  for q in active do
    next := next.set! q.clause (q.targets ++ next[q.clause]!)
  return groups p.array.size next

/-! ## Size facts of relations, and one part for each relation -/

/-- The size facts of relations: the least numbers found by which each bounds its answers by its calls. -/
def sizeFacts (clauses : List Clause) : List (ℕ × ℤ) := Id.run do
  let relations := (clauses.flatMap asked).eraseDups
  let mut table : List (ℕ × ℤ) := []
  for _ in [0:3] do
    for r in relations do
      let others := table.filter (·.1 != r)
      let least := (List.range 17).findSome? fun i =>
        let k : ℤ := (i : ℤ) - 8
        let fact : ℕ → Option ℤ := fun s => if s == r then some k else others.lookup s
        if (clauses.filter fun c => c.relation == r).all fun c => boundedCheck fact c k then some k else none
      table := match least with
        | some k => (r, k) :: others
        | none => others
  for _ in [0:60] do
    let fact : ℕ → Option ℤ := fun s => table.lookup s
    let kept := table.filter fun (r, k) => (clauses.filter fun c => c.relation == r).all fun c => boundedCheck fact c k
    if kept.length == table.length then break
    table := kept
  return table

/-- The paths of length at most a number. -/
def pathsUpTo : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => [] :: (pathsUpTo n).flatMap fun path => [false :: path, true :: path]

/-- **One part for each relation**, at which every question of a group is smaller than its call; none is found when some
question stays as large. -/
def partsOf (p : Program) (fact : ℕ → Option ℤ) (group : List Question) : Option (List (ℕ × List Bool)) := Id.run do
  let relationOf : Question → ℕ := fun q => p.array[q.clause]!.relation
  let relations := (group.flatMap fun q => [relationOf q, q.relation]).eraseDups
  let candidates := relations.map fun r => (r, (pathsUpTo 6).filter fun path =>
    group.all fun q => relationOf q != r || exactPart path p.array[q.clause]!.input)
  let left : List (ℕ × List Bool) → ℕ := fun parts =>
    (group.filter fun q => !smallerCheck fact ((parts.lookup (relationOf q)).getD []) p.array[q.clause]! q.passed
      (partTm ((parts.lookup q.relation).getD []) q.input)).length
  let mut best := relations.map fun r => (r, ([] : List Bool))
  let mut least := left best
  for path in (pathsUpTo 6).filter fun path => candidates.all fun (_, paths) => paths.contains path do
    if least > 0 then
      let parts := relations.map fun r => (r, path)
      let count := left parts
      if count < least then
        best := parts
        least := count
  for _ in [0:2] do
    for (r, paths) in candidates do
      for path in paths do
        if least > 0 then
          let parts := (r, path) :: best.filter (·.1 != r)
          let count := left parts
          if count < least then
            best := parts
            least := count
  return if least == 0 then some best else none

/-! ## Weights of labels -/

/-- The labels written in a pattern with their number of arguments, and whether at its root. -/
partial def labelsIn (atRoot : Bool) (t : Tm) : List (Bool × ℕ × ℕ) :=
  match t with
  | .app .app ts => match ts head, ts tail with
      | .const (.sym 2), .app .app us => match us head with
          | .const (.sym label) => (atRoot, label, count (us tail)) :: inArguments (us tail)
          | _ => labelsIn false (us head) ++ labelsIn false (us tail)
      | f, a => labelsIn false f ++ labelsIn false a
  | .app .code ts => labelsIn false (ts body)
  | _ => []
where
  count : Tm → ℕ
    | .app .app ts => count (ts tail) + 1
    | _ => 0
  inArguments : Tm → List (Bool × ℕ × ℕ)
    | .app .app ts => labelsIn false (ts head) ++ inArguments (ts tail)
    | t => labelsIn false t

/-- The arguments of the label at the root of a pattern. -/
def argumentsOf (t : Tm) : Option (ℕ × List Tm) :=
  match t with
  | .app .app ts => match ts head, ts tail with
      | .const (.sym 2), .app .app us => match us head with
          | .const (.sym label) => some (label, items (us tail))
          | _ => none
      | _, _ => none
  | _ => none
where
  items : Tm → List Tm
    | .app .app ts => ts head :: items (ts tail)
    | _ => []

/-- A coefficient of the weights: of an argument of a label, in a role. -/
abbrev Coefficient := ℕ × ℕ × ℕ

/-- **A comparison to satisfy**: a clause's input weighs at least a number more than a pattern, given the answers of the
clause's first goals. -/
structure Comparison where
  clause : ℕ
  passed : ℕ
  source : State
  target : State
  pattern : Tm
  least : ℤ
  deriving Inhabited

/-- A question as a comparison: its call weighs at least a number more. -/
def Question.lessAt (q : Question) (state : State) (least : ℤ) : Comparison :=
  ⟨q.clause, q.passed, state, state, q.input, least⟩

/-- **Comparisons to satisfy together**, with the states at which calls and answers of terms are measured, whether size facts
of answers are used, and the roles whose weights may change. -/
structure Problem where
  program : Program
  asked : State
  answered : State
  useFacts : Bool
  comparisons : List Comparison
  free : ℕ → Bool

/-- The role of a state. -/
def State.role : State → ℕ
  | .term role => role
  | _ => 0

/-- **A pattern read with coefficients**: a number, the labels whose own numbers it counts, and its unknowns at their states.
Nothing is known of a pattern that applies an unknown where the symbol matters. -/
structure Reading where
  known : Bool := true
  number : ℤ := 0
  owns : List ((ℕ × ℕ) × ℤ) := []
  unknowns : List ((State × ℕ) × ℤ) := []
  deriving Inhabited

/-- Add to the coefficient of a key. -/
def addAt {α : Type} [BEq α] (key : α) (k : ℤ) : List (α × ℤ) → List (α × ℤ)
  | [] => [(key, k)]
  | (other, l) :: rest => if other == key then (if k + l == 0 then rest else (other, k + l) :: rest)
      else (other, l) :: addAt key k rest

/-- **Add a number of times a pattern at a state** to a reading, as `weightsOf` counts it. -/
partial def Reading.add (entries : Entries) (free : ℕ → Bool) (r : Reading) (times : ℤ) (q : State) (t : Tm) : Reading :=
  if times == 0 || q == .nothing then r else
  match t with
  | .var x => { r with unknowns := addAt (q, x) times r.unknowns }
  | .const _ => r
  | .app .code ts => ({ r with number := r.number + times }).add entries free times (.term 0) (ts body)
  | .app .app ts => match q with
      | .term role => match ts head with
          | .const (.sym 2) => r.add entries free times (.label role) (ts tail)
          | .const (.sym 6) => r.add entries free times .collection (ts tail)
          | .var _ => { r with known := false }
          | f => (({ r with number := r.number + times }).add entries free times (.term 0) f).add entries free times
              (.term 0) (ts tail)
      | .label role => match ts head with
          | .const (.sym label) =>
              if free role || entries.contains (role, label) then
                ({ r with owns := addAt (role, label) times r.owns }).add entries free times (.arguments role label 0) (ts tail)
              else r.add entries free times .items (ts tail)
          | _ => { r with known := false }
      | .arguments role label position =>
          let counted := match entries.get? (role, label) with
            | some entry => entry.times.getD position 1
            | none => 1
          (r.add entries free (times * counted) (.term 0) (ts head)).add entries free times
            (.arguments role label (position + 1)) (ts tail)
      | .items => (({ r with number := r.number + times }).add entries free times (.term 0) (ts head)).add entries free
          times .items (ts tail)
      | .collection => (r.add entries free times .items (ts head)).add entries free times .elements (ts tail)
      | .elements => (r.add entries free times .items (ts head)).add entries free times .items (ts tail)
      | _ => { r with known := false }

/-- What a comparison comes to with given coefficients: its reading, and the goals whose size facts it uses. -/
structure Outcome where
  reading : Reading
  uses : List ℕ
  deriving Inhabited

/-- The unknowns a comparison lacks. -/
def Outcome.lacks (o : Outcome) : List ℕ := o.reading.unknowns.filterMap fun (key, k) => if k < 0 then some key.2 else none

/-- The size fact of a clause, as a comparison of its input with its output. -/
def Problem.factOf (p : Problem) (index : ℕ) : Comparison :=
  let c : Clause := p.program.array[index]!
  { clause := index, passed := c.body.length, source := p.asked, target := p.answered, pattern := c.output, least := 0 }

/-- **The outcome of a comparison**: from the last goal back, a size fact is used as often as an unknown of the goal's answer
is lacking. -/
def Problem.outcome (p : Problem) (entries : Entries) (banned : Std.HashSet ℕ) (cmp : Comparison) : Outcome := Id.run do
  let c : Clause := p.program.array[cmp.clause]!
  let mut r : Reading := (({} : Reading).add entries p.free 1 cmp.source c.input).add entries p.free (-1) cmp.target cmp.pattern
  let mut uses : List ℕ := []
  for (passed, relation, input, output) in (questionsOf c).reverse do
    if p.useFacts && passed < cmp.passed && relation == 0 && r.unknowns.any (fun u => u.2 < 0) then
      let answer := ({} : Reading).add entries p.free 1 p.answered output
      let times := answer.unknowns.foldl (fun (most : ℤ) (key, k) => match r.unknowns.lookup key with
        | some l => if l < (0 : ℤ) ∧ (0 : ℤ) < k then max most (Int.ediv (k - l - 1) k) else most
        | none => most) 0
      if times > 0 && answer.known && !(p.program.answering.getD (cmp.clause, passed) []).any (banned.contains ·) then
        r := (r.add entries p.free times p.answered output).add entries p.free (-times) p.asked input
        uses := uses ++ List.replicate times.toNat passed
  return ⟨{ r with number := r.number - cmp.least }, uses⟩

/-- **The comparisons that count**: the given ones, and the size facts of the clauses that may answer a question whose fact
is used. Stops at the first comparison that lacks an unknown when `complete` is false. -/
def Problem.active (p : Problem) (entries : Entries) (banned : Std.HashSet ℕ) (complete : Bool) :
    List (Comparison × Outcome) := Id.run do
  let mut done : Std.HashSet ℕ := {}
  let mut work : Array Comparison := p.comparisons.toArray
  let mut out : List (Comparison × Outcome) := []
  let mut next := 0
  while next < work.size do
    let cmp := work[next]!
    next := next + 1
    let outcome := p.outcome entries banned cmp
    out := (cmp, outcome) :: out
    if !complete && (!outcome.lacks.isEmpty || !outcome.reading.known) then return out
    for passed in outcome.uses.eraseDups do
      for target in p.program.answering.getD (cmp.clause, passed) [] do
        if !done.contains target then
          done := done.insert target
          work := work.push (p.factOf target)
  return out

/-- A coefficient, one when the label has no entry. -/
def coefficient (entries : Entries) (key : Coefficient) : ℕ :=
  match entries.get? (key.1, key.2.1) with
  | some entry => entry.times.getD key.2.2 1
  | none => 1

/-- Change a coefficient. -/
def setCoefficient (arity : ℕ → ℕ) (entries : Entries) (key : Coefficient) (times : ℕ) : Entries :=
  let count := arity key.2.1
  let entry := entries.getD (key.1, key.2.1) ⟨count, Array.replicate count 1⟩
  entries.insert (key.1, key.2.1) { entry with times := entry.times.set! key.2.2 times }

/-- The outermost arguments of labels whose unknowns are all among some. -/
partial def argumentsOver (some_ : List ℕ) (role : ℕ) (t : Tm) : List Coefficient :=
  match argumentsOf t with
  | some (label, items) => items.zipIdx.flatMap fun (item, i) =>
      let inItem := unknowns item
      if inItem.isEmpty then [] else if inItem.all (some_.contains ·) then [(role, label, i)]
      else if inItem.any (some_.contains ·) then argumentsOver some_ 0 item else []
  | none => match t with
      | .app .app ts => argumentsOver some_ 0 (ts head) ++ argumentsOver some_ 0 (ts tail)
      | .app .code ts => argumentsOver some_ 0 (ts body)
      | _ => []

/-- The innermost arguments of labels that hold an unknown. -/
partial def argumentsHolding (x : ℕ) (role : ℕ) (t : Tm) : List Coefficient :=
  match argumentsOf t with
  | some (label, items) => items.zipIdx.flatMap fun (item, i) =>
      if (unknowns item).contains x then
        match argumentsHolding x 0 item with
        | [] => [(role, label, i)]
        | inner => inner
      else []
  | none => match t with
      | .app .app ts => argumentsHolding x 0 (ts head) ++ argumentsHolding x 0 (ts tail)
      | .app .code ts => argumentsHolding x 0 (ts body)
      | _ => []

/-- **Coefficients for the comparisons**, from one for every argument. While a comparison lacks an unknown: stop counting it
in a question whose fact is used; or count it more often inside the clause's input, where that holds it; or stop counting it
in the pattern; or do without the clause's size fact. -/
def Problem.coefficients (p : Problem) (arity : ℕ → ℕ) (rounds : ℕ) : Option (Entries × Std.HashSet ℕ) := Id.run do
  let mut entries : Entries := {}
  let mut banned : Std.HashSet ℕ := {}
  for _ in [0:rounds] do
    match p.active entries banned false with
    | [] => return some (entries, banned)
    | (cmp, outcome) :: _ =>
        let lacks := outcome.lacks
        if lacks.isEmpty && outcome.reading.known then return some (entries, banned)
        let c : Clause := p.program.array[cmp.clause]!
        let counted : Coefficient → Bool := fun key => p.free key.1 && coefficient entries key > 0
        let inUsed := (outcome.uses.eraseDups.flatMap fun passed => match (c.body[passed]? : Option Goal) with
          | some (.ask _ input _) => argumentsOver lacks p.asked.role input
          | _ => []).eraseDups.filter counted
        let source := ({} : Reading).add entries p.free 1 cmp.source c.input
        let held := lacks.filter fun x => source.unknowns.any fun (key, k) => key.2 == x && k > 0
        let holding := (held.flatMap fun x => argumentsHolding x cmp.source.role c.input).eraseDups.filter fun key =>
          key.1 == 0 && p.free 0 && coefficient entries key < 3
        if !outcome.reading.known then return none
        else if !inUsed.isEmpty then
          for key in inUsed do
            entries := setCoefficient arity entries key 0
        else if !holding.isEmpty then
          for key in holding do
            entries := setCoefficient arity entries key (coefficient entries key + 1)
        else
          let gone := if held.length == lacks.length then lacks else lacks.filter (!held.contains ·)
          let dropped := (argumentsOver gone cmp.target.role cmp.pattern).eraseDups.filter counted
          if !dropped.isEmpty then
            for key in dropped do
              entries := setCoefficient arity entries key 0
          else if cmp.passed == c.body.length && cmp.least == 0 && !banned.contains cmp.clause then
            banned := banned.insert cmp.clause
          else return none
  return none

/-- **Numbers for fixed coefficients**: the comparisons that count are linear in the numbers of the labels, and each one that
fails adds its own direction to them (Rosenblatt 1958). Returns the comparisons left: those no number changes, or else the
strict ones that failed most often, or else every one that failed. -/
def Problem.numbers (p : Problem) (arity : ℕ → ℕ) (start : Entries) (banned : Std.HashSet ℕ) (rounds : ℕ) :
    Entries × List Comparison := Id.run do
  let linear := (p.active start banned true).map fun (cmp, outcome) =>
    (cmp, outcome.reading.number, outcome.reading.owns.filter fun (u : (ℕ × ℕ) × ℤ) => p.free u.1.1,
      outcome.reading.owns.filter fun (u : (ℕ × ℕ) × ℤ) => !p.free u.1.1)
  let ownOf : ℕ × ℕ → ℤ := fun key => match start.get? key with
    | some entry => entry.own
    | none => arity key.2
  let mut own : Std.HashMap (ℕ × ℕ) ℤ := {}
  for (_, _, direction, _) in linear do
    for (key, _) in direction do
      own := own.insert key (ownOf key)
  let fixed := linear.map fun (cmp, rest, direction, settled) =>
    (cmp, settled.foldl (fun (sum : ℤ) (key, k) => sum + k * ownOf key) rest, direction)
  let unchanged := fixed.filter fun (_, rest, direction) => direction.isEmpty && rest < 0
  let mut failures : Array ℕ := Array.replicate fixed.length 0
  let mut failed := !unchanged.isEmpty || !fixed.isEmpty
  let mut round := 0
  while round < rounds && failed && unchanged.isEmpty do
    round := round + 1
    failed := false
    for ((_, rest, direction), i) in fixed.zipIdx do
      if direction.foldl (fun (sum : ℤ) (key, k) => sum + k * own.getD key 0) rest < 0 then
        failed := true
        failures := failures.set! i (failures[i]! + 1)
        for (key, k) in direction do
          own := own.insert key (max 0 (own.getD key 0 + k))
  let counted := fixed.zipIdx.map fun ((cmp, _, _), i) => (cmp, failures[i]!)
  let strict := counted.filter fun (cmp, count) => cmp.least > 0 && count > 0
  let most := strict.foldl (fun most (_, count) => max most count) 0
  let left := if !unchanged.isEmpty then unchanged.map (·.1) else if !failed || fixed.isEmpty then []
    else if strict.isEmpty then (counted.filter (·.2 > 0)).map (·.1)
    else (strict.filter (·.2 == most)).map (·.1)
  let mut entries := start
  for (key, number) in own.toList do
    let count := arity key.2
    let entry := entries.getD key ⟨count, Array.replicate count 1⟩
    entries := entries.insert key { entry with own := number.toNat }
  return (entries, left)

/-! ## Stages -/

/-- **A stage that compares one part for each relation** in some groups, and counts nothing in the others. -/
def stageOfParts (p : Program) (fact : ℕ → Option ℤ) (group : Array ℕ) (parts : Std.HashMap (ℕ × ℕ) (List Bool)) :
    Stage State :=
  let partOf : ℕ → Option (List Bool) := fun index => parts.get? (group.getD index 0, p.array[index]!.relation)
  { measure := measureOf {}
    level := fun index => group.getD index 0
    start := fun index => match partOf index with
      | some path => .part path
      | none => .nothing
    asked := fun _ => .part []
    answered := fun _ => .part []
    slack := fun relation => (fact relation).getD 0
    bounded := fun index => (fact p.array[index]!.relation).isSome
    uses := fun index passed target =>
      let c : Clause := p.array[index]!
      match partOf index, partOf target, c.body[passed]? with
      | some path, some path', some (.ask _ input _) =>
          usedBy fact (startAt path c) 0 (plan fact (unknowns (partTm path' input)) (c.body.take passed))
      | _, _, _ => []
    usesAtEnd := fun index =>
      let c : Clause := p.array[index]!
      usedBy fact (startAt [] c) 0 (plan fact (unknowns c.output) (c.body.take c.body.length)) }

/-- The answers used by the comparisons that count: by questions, and by the size facts of clauses. -/
structure Uses where
  questions : Std.HashMap (ℕ × ℕ) (List ℕ)
  facts : Std.HashMap ℕ (List ℕ)

/-- The answers used, read from the comparisons that count. -/
def Problem.usesOf (p : Problem) (entries : Entries) (banned : Std.HashSet ℕ) : Uses := Id.run do
  let mut asked : Std.HashSet (ℕ × ℕ) := {}
  for cmp in p.comparisons do
    asked := asked.insert (cmp.clause, cmp.passed)
  let mut out : Uses := ⟨{}, {}⟩
  for (cmp, outcome) in p.active entries banned true do
    if cmp.source == p.asked && cmp.target == p.answered && cmp.least == 0 && !asked.contains (cmp.clause, cmp.passed) then
      out := { out with facts := out.facts.insert cmp.clause outcome.uses }
    else out := { out with questions := out.questions.insert (cmp.clause, cmp.passed) outcome.uses }
  return out

/-- **A stage of weights** for the clauses of one group, which counts nothing in the others. -/
def stageOfWeights (problem : Problem) (entries : Entries) (banned : Std.HashSet ℕ) (group : Array ℕ)
    (member : ℕ → Bool) : Stage State :=
  let uses := problem.usesOf entries banned
  { measure := measureOf entries
    level := fun index => group.getD index 0
    start := fun index => if member index then .term 1 else .nothing
    asked := fun _ => problem.asked
    answered := fun _ => problem.answered
    slack := fun _ => 0
    bounded := fun index => uses.facts.contains index
    uses := fun index passed _ => uses.questions.getD (index, passed) []
    usesAtEnd := fun index => uses.facts.getD index [] }

/-- The number of arguments of each label. -/
def aritiesOf (clauses : List Clause) : Std.HashMap ℕ ℕ := Id.run do
  let mut arities : Std.HashMap ℕ ℕ := {}
  for c in clauses do
    for t in c.input :: c.output :: (questionsOf c).flatMap fun (_, _, input, output) => [input, output] do
      for (_, label, count) in labelsIn true t do
        arities := arities.insert label count
  return arities

/-- **Numbers for most of the questions**: where the questions cannot all be smaller than their calls, those that fail are let
stay as large, as long as one is smaller. -/
def Problem.numbersForMost (problem : Problem) (arity : ℕ → ℕ) (entries : Entries) (banned : Std.HashSet ℕ) :
    Option (Problem × Entries) := Id.run do
  let mut p := problem
  for _ in [0:40] do
    if p.comparisons.all fun cmp => cmp.least == 0 then return none
    let (found, left) := p.numbers arity entries banned 200
    if left.isEmpty then return some (p, found)
    let failed : Std.HashSet (ℕ × ℕ) := left.foldl (fun set cmp =>
      if cmp.least == 1 then set.insert (cmp.clause, cmp.passed) else set) {}
    if failed.isEmpty then return none
    p := { p with comparisons := p.comparisons.map fun cmp =>
      if failed.contains (cmp.clause, cmp.passed) then { cmp with least := 0 } else cmp }
  return none

/-- **The stages found for a program**, and the questions they leave. Each round groups the questions left, compares one part
for each relation in the groups where that orders every question, and weights in each other group of questions on terms. -/
def stagesOf (p : Program) (within : List ℕ) (facts : List (ℕ × ℤ)) (arity : ℕ → ℕ) :
    List (Stage State) × List Question := Id.run do
  let fact : ℕ → Option ℤ := fun relation => facts.lookup relation
  let mut active := questions p within
  let mut stages : List (Stage State) := []
  for _ in [0:8] do
    let group := groupsOf p active
    let inner := active.toList.filter fun q => q.targets.any fun t => group[t]! == group[q.clause]!
    let mut parts : Std.HashMap (ℕ × ℕ) (List Bool) := {}
    let mut weighted : List (Stage State) := []
    let mut left : List Question := []
    let mut progress := stages.isEmpty
    for g in (inner.map fun q => group[q.clause]!).eraseDups do
      let here := inner.filter fun q => group[q.clause]! == g
      match partsOf p fact here with
      | some found =>
          progress := true
          for (relation, path) in found do
            parts := parts.insert (g, relation) path
      | none =>
          let solve : Bool → Option (Problem × Entries × Std.HashSet ℕ) := fun useFacts =>
            let problem : Problem :=
              { program := p, asked := .term 1, answered := .term 0, useFacts, free := fun _ => true
                comparisons := here.map fun q => q.lessAt (.term 1) 1 }
            (problem.coefficients arity 400).bind fun (entries, banned) =>
              (problem.numbersForMost arity entries banned).map fun (problem, entries) => (problem, entries, banned)
          let solved := if here.all fun q => q.relation == 0 && p.array[q.clause]!.relation == 0 then
              (solve false).orElse fun _ => solve true
            else none
          match solved with
          | some (problem, entries, banned) =>
              progress := true
              weighted := stageOfWeights problem entries banned group (fun index => group.getD index 0 == g) :: weighted
              let same : Std.HashSet (ℕ × ℕ) := problem.comparisons.foldl (fun set cmp =>
                if cmp.least == 0 then set.insert (cmp.clause, cmp.passed) else set) {}
              left := here.filter (fun q => same.contains (q.clause, q.passed)) ++ left
          | none => left := here ++ left
    if !progress then return (stages, left)
    stages := stages ++ stageOfParts p fact group parts :: weighted.reverse
    active := left.toArray
    if active.isEmpty then return (stages, [])
  return (stages, active.toList)

/-! ## Questions with finitely many answers by themselves -/

/-- The clauses that may answer some questions, and those that may answer theirs, and so on. -/
def answeringAll (p : Program) (start : List ℕ) : Std.HashSet ℕ := Id.run do
  let mut seen : Std.HashSet ℕ := {}
  let mut work := start
  while !work.isEmpty do
    let i := work.head!
    work := work.tail!
    if !seen.contains i then
      seen := seen.insert i
      for (passed, _, _, _) in questionsOf p.array[i]! do
        work := p.answering.getD (i, passed) [] ++ work
  return seen

/-- The clauses of a set left when those with a question another clause may answer are taken away. -/
def closedUnder (start : Std.HashSet ℕ) (keep : Std.HashSet ℕ → ℕ → Bool) : Std.HashSet ℕ := Id.run do
  let mut marked := start
  for _ in [0:start.size + 1] do
    let kept := marked.filter fun i => keep marked i
    if kept.size == marked.size then return marked
    marked := kept
  return marked

/-- **Clauses that answer a call at most once**, among some: moded, testing no conditions, with no input in common, and their
questions answered by such clauses. -/
def singleClauses (p : Program) (among : Std.HashSet ℕ) : Std.HashSet ℕ := Id.run do
  let plain := among.toList.filter fun i => modedCheck p.array[i]! && (questionsOf p.array[i]!).length == p.array[i]!.body.length
  let mut shared : Std.HashSet ℕ := {}
  for i in plain do
    for j in plain do
      if i < j && p.array[i]!.relation == p.array[j]!.relation && mayMatch p.array[i]!.input p.array[j]!.input then
        shared := (shared.insert i).insert j
  return closedUnder (Std.HashSet.ofList (plain.filter fun i => !shared.contains i)) fun marked i =>
    (questionsOf p.array[i]!).all fun (passed, _, _, _) => (p.answering.getD (i, passed) []).all (marked.contains ·)

/-- **Clauses that answer with one of finitely many values**, among some: their output has no unknowns, or is an answer of such
clauses. -/
def rangedClauses (p : Program) (among : Std.HashSet ℕ) : Std.HashSet ℕ :=
  closedUnder among fun marked i =>
    let c := p.array[i]!
    (unknowns c.output).isEmpty || (questionsOf c).any fun (passed, _, _, output) => match output, c.output with
      | .var z, .var y => z == y && (p.answering.getD (i, passed) []).all (marked.contains ·)
      | _, _ => false

/-! ## A measure that bounds the calls -/

/-- The labels at the roots of the calls and answers a comparison reads, by role. -/
def Problem.rootsRead (p : Problem) (cmp : Comparison) : List (ℕ × ℕ) :=
  let c : Clause := p.program.array[cmp.clause]!
  let root : State → Tm → List (ℕ × ℕ) := fun state t => ((argumentsOf t).map fun (label, _) => (state.role, label)).toList
  (root cmp.source c.input ++ root cmp.target cmp.pattern ++ (questionsOf c).flatMap fun (passed, _, input, output) =>
    if passed < cmp.passed then root p.asked input ++ root p.answered output else []).eraseDups

/-- **Coefficients from zero.** The calls and the answers of clauses count nothing at first. While a comparison lacks an
unknown, it is counted in the clause's input, or else in the answer that holds it; and while the numbers of the labels cannot
be found, one argument more is counted, the one that leaves the fewest comparisons. -/
def Problem.fromZero (p : Problem) (arity : ℕ → ℕ) (start : Entries) (rounds : ℕ) : Option Entries := Id.run do
  let mut entries := start
  let counts : ℕ → Bool := fun role => role == p.asked.role || role == p.answered.role
  for _ in [0:rounds] do
    match p.active entries {} false with
    | [] => return some entries
    | (cmp, outcome) :: _ =>
        if !outcome.reading.known then return none
        let lacks := outcome.lacks
        let c : Clause := p.program.array[cmp.clause]!
        if !lacks.isEmpty then
          let atRoot : ℕ → ℕ → Tm → List Coefficient := fun role x t => match argumentsOf t with
            | some (label, items) => items.zipIdx.filterMap fun (item, i) =>
                if (unknowns item).contains x && counts role && coefficient entries (role, label, i) == 0 then
                  some (role, label, i) else none
            | none => []
          let mut keys : List Coefficient := []
          for x in lacks do
            match atRoot cmp.source.role x c.input with
            | [] => for (passed, _, _, output) in questionsOf c do
                if passed < cmp.passed then keys := keys ++ atRoot p.answered.role x output
            | found => keys := keys ++ found
          if keys.isEmpty then return none
          for key in keys do
            entries := setCoefficient arity entries key 1
        else
          let (found, left) := p.numbers arity entries {} 200
          if left.isEmpty then return some found
          let mut best : Option (ℕ × Entries) := none
          for (role, label) in (left.flatMap p.rootsRead).eraseDups do
            if counts role then
              for i in [0:arity label] do
                if coefficient entries (role, label, i) == 0 then
                  let more := setCoefficient arity entries (role, label, i) 1
                  let complete := (p.active more {} false).all fun (_, o) => o.lacks.isEmpty && o.reading.known
                  let count := if complete then (p.numbers arity more {} 100).2.length else 1000
                  if best.all fun (least, _) => count < least then best := some (count, more)
          match best with
          | some (_, more) => entries := more
          | none => return none
  return none

/-- **A bound of the calls of some questions**: a measure in which each is at most its call, and which bounds the size. -/
def boundOf (p : Program) (arity : ℕ → ℕ) (left : List Question) (among : Std.HashSet ℕ) : Option (Bound State) :=
  let problem : Problem :=
    { program := p, asked := .term 1, answered := .term 2, useFacts := true, free := fun role => role != 0
      comparisons := left.map fun q => q.lessAt (.term 3) 0 }
  let rootOf : Tm → List ℕ := fun t => ((argumentsOf t).map (·.1)).toList
  let counted := (among.toList.flatMap fun i =>
    let c := p.array[i]!
    rootOf c.input ++ rootOf c.output ++ (questionsOf c).flatMap fun (_, _, input, output) => rootOf input ++ rootOf output).eraseDups
  let bounded := (left.flatMap fun q => rootOf q.input ++ rootOf p.array[q.clause]!.input).eraseDups
  let entry : ℕ → ℕ → Entry := fun label times => ⟨0, Array.replicate (arity label) times⟩
  let start : Entries := Std.HashMap.ofList ((counted.flatMap fun label => [((1, label), entry label 0), ((2, label), entry label 0)]) ++
    bounded.map fun label => ((3, label), entry label 1))
  (problem.fromZero arity start 200).map fun entries =>
    let uses := problem.usesOf entries {}
    let most := (bounded.map fun label => 8 * arity label + 3).foldl max 3
    let listed := bounded.flatMap fun label => (List.range (arity label + 1)).map fun i => State.arguments 3 label i
    { stage :=
        { measure := measureOf entries
          level := fun _ => 0, start := fun _ => .nothing, asked := fun _ => .term 1, answered := fun _ => .term 2
          slack := fun _ => 0, bounded := fun index => uses.facts.contains index
          uses := fun index passed _ => uses.questions.getD (index, passed) []
          usesAtEnd := fun index => uses.facts.getD index [] }
      state := .term 3
      states := [.term 3, .label 3, .term 0, .label 0, .items, .collection, .elements] ++ listed
      factor := most + 10
      extra := fun q => match q with
        | .term 3 => most + 4
        | .label 3 => most + 2
        | .term _ => 7
        | .label _ => 3
        | .arguments _ label position => 8 * (arity label - position) + 1
        | .collection => 5
        | .elements => 3
        | _ => 1 }

/-! ## Routes -/

/-- **How a presentation is hosted.** Every presentation that compiles is hosted in the may sense; a route says where its run
is proved to stop with every answer. -/
inductive Route where
  /-- Rules at the root: one firing for each step (`RootRewritesOnTheStep`). -/
  | flatRoot
  /-- No rule asks a question (`Premises.FirstOrder`). -/
  | asksNothing
  /-- At every term: the questions descend (`weightedCheck`), the library of unification settled or not. -/
  | descends (library : Bool) (weights : ℕ)
  /-- At every term: the questions descend or stay in a finite set (`finiteCallsCheck`). -/
  | staysFinite (questions : List Question)
  /-- Exactly at the terms from which finitely many questions are asked (`answersCheck`). -/
  | whereFinite (questions : List Question)
  /-- At the terms from which some relations are never asked (`finiteTables_of_unasked`). -/
  | whereUnasked (relations : List ℕ) (asking : List ℕ)
  /-- No check passes. -/
  | unproved (questions : List Question)
  /-- The compiler refuses the presentation. -/
  | refused (reason : String)

/-- The program of the run rule by rule. -/
def programOf (language : LanguageDef.Source) (program : List Clause) : Program :=
  Program.of (Premises.Compiler.perRuleProgram language program) (Premises.Compiler.hostedIndices language program)

/-- **The route of a compiled program whose rules ask**, by the checks of `Hosting.Premises`. -/
def routeOfProgram (p : Program) : Route := Id.run do
  let arities := aritiesOf p.clauses
  let arity : ℕ → ℕ := fun label => arities.getD label 0
  let facts := sizeFacts p.clauses
  let library := Premises.UnificationTables.librarySettled
  for settled in [[], library] do
    let within := relationsWithin p settled
    let (stages, left) := stagesOf p within facts arity
    if left.isEmpty && weightedCheck stages within settled p.clauses [] p.top then
      return .descends (!settled.isEmpty) (stages.filter fun s => s.asked 0 == .term 1).length
  let within := relationsWithin p library
  let (stages, left) := stagesOf p within facts arity
  let among := answeringAll p (left.flatMap fun q => q.clause :: q.targets)
  let single := singleClauses p among
  let ranged := rangedClauses p among
  match boundOf p arity left among with
  | some bound =>
      if finiteCallsCheck stages bound (single.contains ·) within library p.clauses [] p.top then return .staysFinite left
  | none => pure ()
  if answersCheck stages (single.contains ·) (ranged.contains ·) within library p.clauses [] p.top then
    return .whereFinite left
  -- The relations of the questions left, and those they ask.
  let mut unasked : List ℕ := []
  let mut work := (left.map fun q => p.array[q.clause]!.relation).eraseDups
  while !work.isEmpty do
    let r := work.head!
    work := work.tail!
    if !unasked.contains r && !library.contains r then
      unasked := r :: unasked
      work := (p.clauses.filter fun c => c.relation == r).flatMap asked ++ work
  if !unasked.contains 0 && !unasked.contains 1 then
    let settled := library ++ unasked
    let within := relationsWithin p settled
    let (stages, left) := stagesOf p within facts arity
    if left.isEmpty && finiteCallsCheck stages (sizeBound (State.part [])) (fun _ => false) within settled p.clauses [] p.top then
      let asking := (List.range p.array.size).filter fun i =>
        within.contains p.array[i]!.relation && (asked p.array[i]!).any (unasked.contains ·)
      return .whereUnasked unasked asking
  return .unproved left

/-- **The route of a presentation**, with its compiled program. -/
def routeOf (language : LanguageDef.Source) : Route × Option Program :=
  match RootRewritesOnTheStep.compile language with
  | .ok _ => (.flatRoot, none)
  | .error _ => match Uniform.EquationRules.clausesOf language [] with
      | .error reason => (.refused (reprStr reason), none)
      | .ok program =>
          if Premises.FirstOrder.asksNothing program then (.asksNothing, none)
          else
            let p := programOf language program
            (routeOfProgram p, some p)

/-! ## Reading modules -/

/-- **A module's presentation, and how it was read**: by its entry; or by its entry with a theory's arguments admitted by
inclusion; or, without an entry, by its last theory when that takes no arguments. -/
def readModule (library : List (String × ModuleData)) (m : ModuleData) : Except String (LanguageDef.Source × Option String) :=
  match LanguageDef.ModuleSource.elaborate library m with
  | .ok language => .ok (language, none)
  | .error reason =>
      match LanguageDef.ModuleSource.elaborate library m .staticInclusion, LanguageDef.ModuleSource.elaborate library m .positiveInclusion with
      | .ok language, _ => .ok (language, some "arguments admitted by static inclusion")
      | _, .ok language => .ok (language, some "arguments admitted by positive inclusion")
      | _, _ => match m.entry, m.theories.getLast? with
          | none, some theory =>
              if theory.params.isEmpty then match LanguageDef.ModuleSource.elaborateTheory library m [theory.name] with
                | .ok language => .ok (language, some s!"no entry; its theory {theory.name}")
                | .error reason => .error s!"no entry; its theory {theory.name}: {reprStr reason}"
              else .error s!"no entry, and its theory {theory.name} takes arguments"
          | _, _ => .error (reprStr reason)

/-! ## Reports -/

/-- The name a label is the code of. -/
def nameOf (label : ℕ) : String := Id.run do
  let mut chars : List Char := []
  let mut rest := label
  while rest != 0 do
    chars := Char.ofNat (rest % 1114113 - 1) :: chars
    rest := rest / 1114113
  return String.ofList chars.reverse

/-- The label at the root of a pattern, or its relation. -/
def rootName (relation : ℕ) (t : Tm) : String :=
  match argumentsOf t with
  | some (label, _) => nameOf label
  | none => s!"relation {relation}"

/-- Some questions, by the names of their calls. -/
def namesOf (p : Program) (questions : List Question) : String :=
  let pairs := (questions.map fun q =>
    s!"{rootName p.array[q.clause]!.relation p.array[q.clause]!.input} asks {rootName q.relation q.input}").eraseDups
  ", ".intercalate (pairs.take 12) ++ if pairs.length > 12 then s!", and {pairs.length - 12} more" else ""

/-- The kind of a route, and what it says. -/
def Route.text (p : Option Program) : Route → String × String
  | .flatRoot => ("rules at the root", "each step is one firing")
  | .asksNothing => ("asks nothing", "no rule asks a question")
  | .descends library weights => ("questions descend",
      (if library then "with the library of unification settled" else "with nothing settled") ++
        if weights > 0 then s!", {weights} groups of questions by weights of labels" else "")
  | .staysFinite questions => ("questions stay in a finite set", (p.map fun p => namesOf p questions).getD "")
  | .whereFinite questions => ("stops exactly where finitely many questions are asked",
      "not shown to end: " ++ (p.map fun p => namesOf p questions).getD "")
  | .whereUnasked relations asking => ("stops where some relations are never asked",
      s!"relations {relations}, asked at " ++ ((p.map fun p => ", ".intercalate (asking.map fun i =>
        rootedAt p.array[i]!).eraseDups).getD ""))
  | .unproved questions => ("not proved to stop", (p.map fun p => namesOf p questions).getD "")
  | .refused reason => ("not compiled", reason)
where
  /-- The labels written in the input of a clause. -/
  rootedAt (c : Clause) : String := match (labelsIn true c.input).map fun (_, label, _) => nameOf label with
    | [] => s!"relation {c.relation}"
    | labels => " ".intercalate labels.eraseDups

/-- How a module is hosted: the kind of its route, what the route says, and how the module was read when not by its own
entry. -/
structure Entered where
  kind : String
  what : String
  reading : Option String := none

/-- How a module is hosted. -/
def hostingOf (library : List (String × ModuleData)) (m : ModuleData) : Entered :=
  match readModule library m with
  | .error reason => { kind := "not read", what := reason }
  | .ok (language, reading) =>
      let (route, program) := routeOf language.eraseBinderMetadata
      let (kind, what) := route.text program
      { kind, what, reading }

open Lean Elab Command in
/-- `#hosting_census ["file"] using ["directory"]`: how the presentation of each module file is hosted, and how many are hosted
in each way. Imports are looked for beside the file, then in the directories. -/
syntax (name := hostingCensus) "#hosting_census " "[" str,* "]" (" using " "[" str,* "]")? : command

open Lean Elab Command in
@[command_elab hostingCensus] unsafe def elabHostingCensus : CommandElab := fun stx => do
  let `(command| #hosting_census [$files:str,*] $[using [$roots:str,*]]?) := stx | throwUnsupportedSyntax
  let search := roots.toList.flatMap fun rs => rs.getElems.toList.map fun r => System.FilePath.mk r.getString
  let mut all : List Entered := []
  for file in files.getElems do
    let before ← getEnv
    let entered ← try
        let loaded ← LanguageDef.ModuleSource.Loader.loadTree file.getString search
        let base := (← getCurrNamespace) ++ loaded
        let m ← liftTermElabM (evalConst LanguageDef.ModuleSource.ModuleData (base ++ `module))
        let library ← liftTermElabM (evalConst (List (String × LanguageDef.ModuleSource.ModuleData)) (base ++ `library))
        pure (hostingOf library m)
      catch failure => pure { kind := "not read", what := ← failure.toMessageData.toString }
    setEnv before
    let name := (System.FilePath.mk file.getString).fileStem.getD file.getString
    IO.println (s!"{name}: {entered.kind}: {entered.what}" ++ (entered.reading.map fun r => s!" [read with {r}]").getD "")
    (← IO.getStdout).flush
    all := entered :: all
  IO.println s!"\n{all.length} modules"
  for kind in (all.reverse.map (·.kind)).eraseDups do
    let here := all.filter (·.kind == kind)
    let other := (here.filter (·.reading.isSome)).length
    IO.println (s!"{here.length} {kind}" ++ if other > 0 then s!" ({other} of them not by their own entry)" else "")

end Mettapedia.GSLT.Tools.HostingCensus
