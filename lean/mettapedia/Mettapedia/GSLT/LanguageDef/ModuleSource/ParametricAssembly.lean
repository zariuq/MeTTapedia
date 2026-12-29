module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricJoins
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricReplacements

/-!
# Resolving the signature of an entry with sort parameters

Declarations in a theory extension live in its own sort context. The
ordinary module expressions specify the parents of each application.
Two arms of a join share an instance supplied by a variable. Independent
applications have distinct sites. A declaration's sort references are
checked over the joined language after resolving the lexical exports.

Imported theories expose their selected closed signatures. An ordinary
dependency is selected using its ordinary library. A typed dependency
retains its declaration family and the name of its selected theory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricAssembly

open ParametricDecode (Context Family heads)
open ParametricImports (link vocabulary labels checkNames)
open LbnfDecode (Decode node list token)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

structure Instance where
  id : Nat
  target : Path
  parents : List Nat
  deriving DecidableEq, Repr

structure Plan where
  parts : List Instance := []
  interfaces : List Path := []
  roots : List Nat := []
  checks : List (List Nat) := []
  deriving DecidableEq, Repr

def Plan.join (p q : Plan) : Plan :=
  ⟨(p.parts ++ q.parts).eraseDups,(p.interfaces ++ q.interfaces).eraseDups,
   (p.roots ++ q.roots).eraseDups,(p.checks ++ q.checks).eraseDups⟩

/-- Argument evaluation and let binding are strict. A discarded value
must still have legal exports and compatible joins. Its declarations
become visible only at an actual reference. -/
def Plan.before (argument result : Plan) : Plan :=
  let check := if argument.roots.length > 1 then [argument.roots] else []
  {result with parts := (argument.parts ++ result.parts).eraseDups
               checks := (argument.checks ++ check ++ result.checks).eraseDups}

abbrev Build := StateT Nat (Except String)
abbrev Calls := Path → List Plan → Build Plan

mutual

/-- Only references, applications, joins and sharing in the base
expression. Its declaration blocks are kept separately at the theory
which introduced them. -/
def resolve (call : Calls) (scope : List (String × Plan)) : Expr → Build Plan
  | .ref x => do
    let some v := scope.lookup x | throw s!"unbound theory variable {x}"
    return v
  | .apply f args => do
    let values ← resolveArgs call scope args
    let result ← call f values
    return values.foldr Plan.before result
  | .join l r => do
    let left ← resolve call scope l
    return left.join (← resolve call scope r)
  | .letIn x v e => do
    let value ← resolve call scope v
    return value.before (← resolve call ((x,value) :: scope) e)
  | .extend none [] => pure {}
  | .extend .. => throw "a declaration block needs an enclosing theory"

def resolveArgs (call : Calls) (scope : List (String × Plan)) : List Expr → Build (List Plan)
  | [] => pure []
  | arg :: args => do
    let x ← resolve call scope arg
    return x :: (← resolveArgs call scope args)

end

/-- Arguments have been evaluated. Issue the instance before its body
so nested calls and unused let bindings have their actual ordinals. -/
def enter (target : Path) (body : Build Plan) : Build Plan := do
  let i ← get
  set (i+1)
  let base ← body
  return ⟨base.parts ++ [⟨i,target,base.roots⟩],target :: base.interfaces,[i],base.checks⟩

/-- Call one theory after resolving its parameter requirements in the
scope of the declaration. Its actual arguments already have instance
numbers from the caller. The file owning the body determines the key. -/
def invoke (key : Path) (theory : Theory) (required : List Param)
    (earlier : Calls) (args : List Plan) : Build Plan := do
  unless args.length = required.length do
    throw s!"wrong number of arguments for {theory.name}"
  for a in args, p in required do
    unless p.theory ∈ a.interfaces do
      throw s!"{theory.name} expects an instance of {p.theory} at {p.name}"
  enter key (resolve earlier ((required.map Param.name).zip args) theory.body)

abbrev Visit := Path → Theory → List Param → Calls → List Plan → Build Plan

/-- Compile a sequence of nominal declarations into its lookup function.
Each definition can refer only to prior theories and imported signatures. -/
def environment (imports : List Import) (prior : List Theory) : Calls :=
  match prior with
  | [] => fun path args => do
    let [q,_] := path | throw s!"unknown theory {path}"
    unless imports.any (·.qualifier == q) do throw s!"unknown qualifier {q}"
    unless args.isEmpty do throw s!"{path} requires a closed imported signature"
    enter path (pure {})
  | t :: ts =>
    let earlier := environment imports ts
    fun path args =>
      if path = [t.name] then invoke [t.name] t t.params earlier args
      else earlier path args

/-- A common reading of module syntax. The ordinary expressions in the
spine refer to the full declaration blocks by the theory that owns them. -/
structure Source (B : Type) where
  spine : ModuleData
  blocks : List (String × List B)

inductive Layer (B : Type) where
  | imported (file theoryName : String)
  | own (blocks : List B)

structure Link where
  id : Nat
  parents : List Nat
  deriving DecidableEq, Repr

structure Entry (B : Type) where
  target : Path
  nodes : List (Link × Layer B)
  checks : List (List Nat)

def Entry.inputs {B} (e : Entry B) := e.nodes.map Prod.snd
def Entry.links {B} (e : Entry B) := e.nodes.map Prod.fst

/-- An independent order for the root projection. Parameters may be
used in a different order than their evaluation, used twice, or omitted. -/
def rootOrder (links : List Link) : List Nat :=
  let positions := links.foldl (fun (seen : List (Nat × List Nat)) link =>
    let inherited := link.parents.flatMap fun i => (seen.lookup i).getD []
    (link.id,inherited.eraseDups ++ [link.id]) :: seen) []
  (positions.head?.map Prod.snd).getD []

/-- Traverse available declarations in the order chosen by the root.
Their original application indices are retained even when this order
differs from evaluation order or omits unused arguments. -/
def Entry.occurrences {B} (e : Entry B) :=
  (rootOrder e.links).filterMap fun i => e.nodes.find? fun p => p.1.id == i

def Entry.layers {B} (e : Entry B) := e.occurrences.map Prod.snd

theorem Entry.occurs_iff {B} (e : Entry B) (p : Link × Layer B) :
    p ∈ e.occurrences ↔ p.1.id ∈ rootOrder e.links ∧
      e.nodes.find? (fun q => q.1.id == p.1.id) = some p := by
  constructor
  · intro here
    obtain ⟨i,used,first⟩ := List.mem_filterMap.mp here
    have same : p.1.id = i := by simpa using List.find?_some first
    subst i
    exact ⟨used,first⟩
  · rintro ⟨used,first⟩
    exact List.mem_filterMap.mpr ⟨_,used,first⟩

theorem Entry.original {B} {e : Entry B} {p : Link × Layer B} (h : p ∈ e.occurrences) :
    p ∈ e.nodes :=
  List.mem_of_find?_eq_some ((e.occurs_iff p).mp h).2

def applications (m : ModuleData) : Decode (Path × Plan) := do
  unless (m.imports.map Import.qualifier).Nodup do throw "duplicate import qualifier"
  unless (m.theories.map Theory.name).Nodup do throw "duplicate theory"
  let some (entry,args) := m.entry | throw "missing entry theory"
  let run := environment m.imports m.theories.reverse
  let parts ← (resolve run [] (.apply entry args)).run' 0
  return (entry,parts)

def Source.component {B} (s : Source B) (i : Instance) : Decode (Link × Layer B) := do
  let link := Link.mk i.id i.parents
  match i.target with
  | [q,t] =>
    let some imported := s.spine.imports.find? (·.qualifier == q) | throw s!"unknown qualifier {q}"
    return (link,Layer.imported imported.file t)
  | [t] =>
    let some bs := s.blocks.lookup t | throw s!"missing theory {t}"
    return (link,.own bs)
  | _ => throw s!"unknown declaration source {i.target}"

/-- Only the bodies used by the selected application need elaboration.
The nominal declarations and all evaluated arguments remain in scope. -/
def Source.restrict {B} (s : Source B) (p : Plan) : Source B :=
  {s with blocks := s.blocks.filter fun b => p.parts.any (·.target == [b.1])}

private theorem lookup_restrict {B} (keep : String → Bool) (x : String)
    (yes : keep x) (blocks : List (String × List B)) :
    (blocks.filter (fun b => keep b.1)).lookup x = blocks.lookup x := by
  induction blocks with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨y,bs⟩ := p
    by_cases same : x = y
    · subst y; simp [yes]
    · have ne : (x == y) = false := beq_eq_false_iff_ne.mpr same
      cases h : keep y <;> simp [h,List.lookup_cons,ne,ih]

theorem Source.components {B} (s : Source B) (p : Plan) :
    p.parts.mapM (s.restrict p).component = p.parts.mapM s.component := by
  have item (i : Instance) (mem : i ∈ p.parts) :
      (s.restrict p).component i = s.component i := by
    unfold component
    split
    · rfl
    · rename_i x target
      have keep : p.parts.any (·.target == [x]) = true :=
        List.any_eq_true.mpr ⟨i,mem,by simp [target]⟩
      simp only [restrict,lookup_restrict (fun t => p.parts.any (·.target == [t])) x keep]
    · rfl
  suffices ∀ xs : List Instance, xs ⊆ p.parts →
      xs.mapM (s.restrict p).component = xs.mapM s.component from this _ (by simp)
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons i xs ih =>
    intro h
    rw [List.mapM_cons,List.mapM_cons,item i (h List.mem_cons_self),
      ih (fun _ m => h (List.mem_cons_of_mem _ m))]

def plan {B} (s : Source B) : Decode (Entry B) := do
  let (entry,p) ← applications s.spine
  return ⟨entry,← p.parts.mapM s.component,p.checks⟩

theorem plan_restrict {B} (s : Source B) {entry p}
    (used : applications s.spine = .ok (entry,p)) : plan (s.restrict p) = plan s := by
  unfold plan
  rw [show (s.restrict p).spine = s.spine from rfl,used]
  simp only [bind,Except.bind,s.components p]


/-- The selected signature of a typed module. -/
structure Export where
  target : Path
  declarations : Context

inductive Dependency where
  | ordinary (source : ModuleData) (library : List (String × ModuleData))
  | typed (selected : Export)

def select (d : Dependency) (theoryName : String) : Decode Context := do
  match d with
  | .ordinary source lib =>
    let lang ← (elaborateTheoryAuthored lib source [theoryName]).mapError reprStr
    ParametricImports.ordinary lang
  | .typed selected =>
    unless selected.target = [theoryName] do throw s!"unavailable typed signature {theoryName}"
    return selected.declarations

/-- A bare use of an imported abstraction slot has the same telescope
as the original declaration, even across a sort export. -/
def slots (imports : List Context) : List (String × List Nat) :=
  imports.flatMap fun c =>
    c.signature.constructors.map fun s => (s.body.label,s.body.fields.map (fun p => p.binders.length))

def merge (imports : List Context) (blocks : List Atom) : Decode Context := do
  let new ← ParametricDecode.extend [] blocks
  let fs := vocabulary imports new
  if ok : (labels fs).Nodup then
    let own ← ParametricDecode.declarations (heads fs) blocks (slots imports)
    checkNames (link imports new ok own)
  else
    throw "two declarations introduce the same sort"

/-- A nested extension can use declarations whose spelling depends
on the selected signature. Record the base references for dependency
selection without requiring a reading of its blocks first. An extension
of an empty base is still an extension. Consequently `resolve` refuses
all such suspended blocks, even when the owner is selected indirectly. -/
def dependencies (tree : Atom) : Decode Expr := do
  match ← LbnfDecode.subterms tree with
  | ("MExtend",[parent,_,_]) => return .extend (some (← dependencies parent)) []
  | ("MBlocks",[_,_]) => return .extend (some (.extend none [])) []
  | ("MJoin",[l,r]) => return .join (← dependencies l) (← dependencies r)
  | ("MLet",[x,value,body]) => return .letIn (← token x) (← dependencies value) (← dependencies body)
  | ("MApply",[name,args]) =>
    return .apply (← LbnfDecode.path name) (← (← LbnfDecode.elements args).mapM fun a => dependencies a.val)
  | ("MRef",[_]) => (LbnfDecode.expr tree).run' ("",0)
  | _ => throw "malformed theory expression"
termination_by sizeOf tree
decreasing_by
  all_goals first | exact lt_trans a.property args.property | exact parent.property | exact l.property | exact r.property | exact value.property | exact body.property

theorem resolved_extension {call : Calls} {scope : List (String × Plan)} {parent : Option Expr}
    {blocks : List Block} {n m : Nat} {p : Plan}
    (ok : (resolve call scope (.extend parent blocks)).run n = .ok (p,m)) :
    parent = none ∧ blocks = [] := by
  cases parent <;> cases blocks
  · exact ⟨rfl,rfl⟩
  all_goals rw [resolve] at ok <;> contradiction

/-- The module grammar groups a trailing block with the last operand
of a join. Pure constructor declarations append the same rows after
the operands, in the same order. Keep replacements, local notation,
rules and layers at the scope where they were written. -/
def additions (raw : Atom) : Bool := Id.run do
  let .ok ("BTerms",[terms]) := node raw | return false
  let .ok rows := list terms | return false
  return rows.all fun row => match node row with
    | .ok ("TDecl",_) | .ok ("TDeclCore",_) | .ok ("TDeclQuoted",_) => true
    | _ => false

def trailing (raw : Atom) : Decode (Atom × List Atom) := do
  match ← LbnfDecode.subterms raw with
  | ("MExtend",[parent,first,more]) =>
    let rows := first.val :: (← list more)
    if rows.all additions then return (parent.val,rows)
    return (raw,[])
  | ("MJoin",[left,right]) =>
    let (parent,rows) ← trailing right
    if rows.isEmpty then return (raw,[])
    let site := Judgments.Notation.Short.span raw
    return (Judgments.Notation.makeNode "Expr" "MJoin" site [left.val,parent],rows)
  | _ => return (raw,[])
termination_by sizeOf raw

def theory (tree : Atom) : Decode (Theory × List Atom) := do
  let ("MTheory",[t,ps,e]) ← node tree | throw "expected a theory"
  let id ← token t
  let params ← (← list ps).mapM fun p => do
    let ("MParam",[x,kind]) ← node p | throw "expected a parameter"
    return Param.mk (← token x) (← LbnfDecode.path kind)
  let (base,bs) ← match ← node e with
    | ("MExtend",[parent,first,more]) => pure (some parent,first :: (← list more))
    | ("MBlocks",[first,more]) => pure (none,first :: (← list more))
    | _ => do
      let (parent,rows) ← trailing e
      pure (some parent,rows)
  let spine ← match base with
    | none => pure (Expr.extend none [])
    | some parent =>
      match (LbnfDecode.expr parent).run' (id,0) with
      | .ok expr => pure expr
      | .error _ => dependencies parent
  return (⟨id,params,spine⟩,bs)

def assembleSpine (im n : Atom) (ts : List Atom) (entry : Atom) : Decode (Source Atom) := do
  let imports ← (← list im).mapM fun item => do
    let ("MImport",[file,q]) ← node item | throw "expected an import"
    return Import.mk (← token file) (← token q)
  let rows ← ts.mapM theory
  let target ← LbnfDecode.entryTarget entry
  return ⟨⟨imports,← token n,rows.map Prod.fst,target⟩,rows.map (fun p => (p.1.name,p.2))⟩

def decompose (tree : Atom) : Decode (Source Atom) := do
  let (im,n,ts,_,entry) ← LbnfDecode.checkedFields tree
  assembleSpine im n (← list ts) entry

/-- Selecting one theory needs only names, parameters and dependencies.
Keep the ordinary reading when available. Otherwise read the headers
without interpreting constructor modifiers in unrelated theories. The
selected bodies still pass through the full declaration reader. -/
def headers (tree : Atom) : Decode ModuleData := do
  if let .ok src := decompose tree then return src.spine
  let (tag,im :: n :: ts :: rest) ← node tree | throw "missing theory declarations"
  unless tag == "MFile" || tag == "MFileAttached" do throw "expected a module"
  let some entry := rest.getLast? | throw "missing entry declaration"
  let items ← (← list ts).mapM fun item => DefinitionSyntax.theory item false
  return (← assembleSpine im n items (← DefinitionSyntax.entry entry)).spine

theorem headers_of_decompose {tree src} (ok : decompose tree = .ok src) :
    headers tree = .ok src.spine := by
  simp [headers,ok,pure,Except.pure]

abbrev Library := String → Option (Decode Dependency)

open ParametricJoins (contents issue append publish)

/-- A contribution to a theory is either a selected signature or the
actions in one lexical scope. -/
inductive Contribution where
  | closed (signature : ParametricDeclarations.Block)
  | own (actions : List (ParametricExports.Action ParametricDeclarations.Block))

def provide {B : Type} (library : Library)
    (spell : List B → Decode (List (ParametricExports.Action ParametricDeclarations.Block))) :
    Layer B → Decode Contribution
  | .imported file t => do
    let some source := library file | throw s!"unknown import {file}"
    let parent ← select (← source) t
    return .closed (contents parent)
  | .own blocks => return .own (← spell blocks)

def grow (current : ParametricDeclarations.Block) :
    ParametricExports.Action ParametricDeclarations.Block → Decode ParametricDeclarations.Block
  | .extend b => .ok (append current b)
  | .expose row => publish current row
  | .replace row => ParametricReplacements.apply current row

def receive (i : Nat) (base : ParametricJoins.Scope) : Contribution → Decode ParametricJoins.Scope
  | .closed b => return issue i true base (append base.spelling b)
  | .own bs => do ParametricJoins.identify (issue i false base (← bs.foldlM grow base.spelling))

def parent (seen : List (Nat × ParametricJoins.Scope)) (i : Nat) : Decode ParametricJoins.Scope :=
  match seen.lookup i with
  | some s => .ok s
  | none => .error "a theory references a missing or later instance"

/-- Select only the signatures in the base expression of the current
theory. Nothing else in the application order is in scope. -/
def visible (seen : List (Nat × ParametricJoins.Scope)) : List Nat → Decode ParametricJoins.Scope
  | [] => .ok {}
  | [i] => parent seen i
  | i :: j :: rest => do
    let s ← parent seen i
    ParametricJoins.join s (← visible seen (j :: rest))

def assemble (checks : List (List Nat)) (seen : List (Nat × ParametricJoins.Scope)) :
    List Link → List Contribution → Decode ParametricJoins.Scope
  | [], [] =>
    match seen.getLast? with
    | some (_,s) => do
      let _ ← checks.mapM (visible seen)
      return s
    | none => .error "empty theory selection"
  | site :: links, b :: bs => do
    if (seen.lookup site.id).isSome then throw "two applications have the same origin"
    let base ← visible seen site.parents
    let next ← receive site.id base b
    assemble checks (seen ++ [(site.id,next)]) links bs
  | _, _ => .error "theory selection and its scopes differ in length"

/-- Link each signature at its parents. A global sort symbol may be
supplied by any arm. Every occurrence must be well formed in the
resulting vocabulary, including those inside hypothetical premises. -/
def assembleWith {B : Type} (library : Library)
    (spell : List B → Decode (List (ParametricExports.Action ParametricDeclarations.Block)))
    (e : Entry B) : Decode Export := do
  let parts ← e.inputs.mapM (provide library spell)
  let result ← assemble e.checks [] e.links parts
  let checked ← ParametricDeclarations.extend ⟨[],{}⟩ result.reading
  return ⟨e.target,checked⟩

def syntaxBlocks (blocks : List Atom) :
    Decode (List (ParametricExports.Action ParametricDeclarations.Block)) := do
  (← ParametricExports.pieces blocks).mapM fun
    | .extend bs => return .extend (← ParametricDecode.spell bs)
    | .expose row => return .expose row
    | .replace row => return .replace row

/-- All sort arguments are checked after the selected declarations
have been combined with their lexical origins. -/
def read (library : List (String × Dependency)) (tree : Atom) : Decode Export := do
  let e ← plan (← decompose tree)
  assembleWith (fun file => (library.lookup file).map Except.ok) syntaxBlocks e

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricAssembly
