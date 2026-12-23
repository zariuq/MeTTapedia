module

public import Mettapedia.GSLT.Compilation.Correctness.Presentations.IndexedApplications
public import Mettapedia.GSLT.Compilation.Correctness.Presentations.ProviderTables
public import Mettapedia.GSLT.LanguageDef.ModuleSource.FamilySyntax
public import Mettapedia.Data.List.ExceptMapM

/-!
# Reading clients of a growing family

A stage includes the theory selector and the declared relation providers.
A query can cite it more than once, and two indexed stages may share a
presentation. Keep their identities in the query, installing each distinct
reading from the same source certificate. A sample of an indexed supply
only describes the specified index.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Value
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open IndCompiler.Contextual
open LbnfDecode (Decode)
open FamilySyntax (Declaration Value)

def text (s : String) : Atom := .grounded (.string s)
def number (n : Nat) : Atom := .grounded (.int n)

def constants := ["declared","compatible","presentation","equational","same","conversion",
    "step","reach","modulo","behavior","yes","no","top","bot","forward","backward"]

def constructors := ["relations","relation-step","relation-table","collection-members","from","tuple",
    "HashBag","HashSet","Vec","Arrow","Pi","Multi","fact","presented-fact","member-proof",
    "relation","step","path","scope","fresh","fresh-proof","each-proof","modal-at",
    "to","sorts","interpret","operators","judgments","ports","equations","rewrites",
    "inferences","by","witness","prove","at","rewrite","forward","backward","premises",
    "hypothesis","rule","use","input","stages","arrows","arrow","presented","parallel",
    "proved","proofs","edits","listed","cone","routes","word","diagram","fragment","indices",
    "along","via","legs","supported","agree-at","fixed","then-map","generated","refinements",
    "representatives","postcompose","some-stage","together","between","judgment-at","sequent-at",
    "assumptions","context","binding","into","assign","observe","modal-question","dia","box",
    "and","or","not","is","point","cover","points","presentations","branches"]

def relative (file : String) (path : Atom) : Decode Atom := do
  let .grounded (.string other) := path | throw "expected a stage file name"
  let base := String.intercalate "/" (file.splitOn "/").dropLast
  return text (if other.startsWith "/" || base.isEmpty then other else base ++ "/" ++ other)

def variadic := ["relations","relation-table","sorts","tuple","operators","judgments",
  "ports","equations","rewrites","inferences","premises","witness","stages","arrows",
  "indices","via","legs","routes","word","proofs","edits","assumptions","context",
  "together","points","branches"]

/-- Append an occurrence to a family table, preserving its original
order. In particular two equal provider rows remain two occurrences. -/
def appendField (record item : Atom) : Decode Atom := do
  let .expression (.symbol tag :: xs) := record | throw "expected a variadic family record"
  unless variadic.contains tag do throw "expected a variadic family record"
  return .expression (.symbol tag :: (xs ++ [item]))

/-- The step is applied at indices 0 through n-1. Its accumulator can
contain a growing presentation, a word, or an arbitrary family value. -/
def iterate (step : Nat → Atom → Decode Atom) (initial : Atom) : Nat → Decode Atom
  | 0 => .ok initial
  | n+1 => do step n (← iterate step initial n)

/-- Keep a source path in its declared form. Each intermediate result
will be read in the formal telescope of the rule being interpreted. -/
def pathBody (sort start : Atom) (steps : List Atom) : Decode Atom := do
  for item in steps do
    let .expression (.symbol "step" :: .grounded (.string _) :: _ :: _) := item
      | throw "expected a step with a rule name and its result"
  return .expression [.symbol "by",.symbol "~>*",
    .expression (.symbol "path" :: sort :: start :: steps)]

def build (file tag : String) (args : List Atom) : Decode Atom := do
  match tag,args with
  | "stage", [name] => return .expression [.symbol "stage",text file,name]
  | "stage", [other,name@(.grounded (.string _))] =>
    return .expression [.symbol "stage",← relative file other,name]
  | "stage", [other,name,env] =>
    return .expression [.symbol "stage",← relative file other,name,env]
  | "stage", [name,env] => return .expression [.symbol "stage",text file,name,env]
  | "index", [i,s] => return .expression [.symbol "stage-at",i,s]
  | "free", [t,x] => return .expression [.expression [.symbol "Free",t],x]
  | "claim", [.grounded (.string head),.expression xs] => return .expression (.symbol head :: xs)
  | "next", [n] => return number ((← SourceOperands.natural n)+1)
  | "append", [record,item] => appendField record item
  | "by", [.symbol "~>*",.expression (.symbol "path" :: sort :: start :: steps)] =>
    pathBody sort start steps
  | "by", [.symbol "~>*",.expression (.symbol "path" :: _)] =>
    throw "expected a path sort and its starting point"
  | "append", _ => throw "expected a variadic family record and one item"
  | "select", _ => throw "expected a natural index and two branches"
  | "iter", _ => throw "expected a count, base value and step binder"
  | _, _ =>
    unless constructors.contains tag do throw s!"unknown family constructor {tag}"
    return .expression (.symbol tag :: args)

/-- A name is looked up only when evaluation reaches its occurrence.
A context can supply values already read, or compute a definition in
its original scope. Inserting a binder hides just that name. -/
class Values (E : Type) where
  read : E → String → Decode Atom
  push : E → String → Atom → E
  indexed : E → Bool
  checking : Bool := false
  read_push : ∀ env x a y, read (push env x a) y = if y == x then .ok a else read env y
  index_push : ∀ env x a, indexed (push env x a) = indexed env

def constantName (n : String) : Decode Atom :=
  if constants.contains n then .ok (.symbol n) else .error s!"unknown family name {n}"

instance concreteValues : Values (List (String × Atom)) where
  read env n := match env.lookup n with
    | some a => .ok a
    | none => constantName n
  push env x a := (x,a) :: env
  indexed _ := true
  read_push env x a y := by
    rw [List.lookup_cons]
    cases y == x <;> rfl
  index_push _ _ _ := rfl

theorem Values.read_list (env : List (String × Atom)) (n : String) :
    Values.read env n = match env.lookup n with
      | some a => .ok a
      | none => constantName n := by rfl

theorem Values.push_list (env : List (String × Atom)) (n : String) (a : Atom) :
    Values.push env n a = (n,a) :: env := rfl

theorem Values.checking_list : Values.checking (E := List (String × Atom)) = false := rfl

theorem Values.index_list (env : List (String × Atom)) : Values.indexed env = true := rfl

/-- The origin of an index is explicit. Choosing one sample for an
inspection does not turn a generator into a finite family. -/
def evaluate (file : String) (rank : Nat) {E : Type} [Values E] (env : E) :
    FamilySyntax.Value → Decode Atom
  | .ref n => Values.read env n
  | .text t => pure (text t)
  | .nat n => pure (number n)
  | .port n => pure (.symbol s!"@{n}")
  | .step => pure (.symbol "~>")
  | .path => pure (.symbol "~>*")
  | .equal => pure (.symbol "=")
  | .tuple xs => do return .expression (← xs.mapM (evaluate file rank env))
  | .term n xs => do return .expression (text n :: (← xs.mapM (evaluate file rank env)))
  | .node "select" [count,a,b] => do
    let k ← SourceOperands.natural (← evaluate file rank env count)
    if k = 0 then evaluate file rank env a else evaluate file rank env b
  | .node "iter" [count,base,.abs k (.abs acc body)] => do
    let limit ← SourceOperands.natural (← evaluate file rank env count)
    let initial ← evaluate file rank env base
    iterate (fun j state =>
      evaluate file rank (Values.push (Values.push env k (number j)) acc state) body) initial limit
  | .node tag xs => do build file tag (← xs.mapM (evaluate file rank env))
  | .abs n v => do
    let body ← evaluate file rank (Values.push env n (.symbol n)) v
    return .expression [.symbol (n ++ "."),body]
  | .each n v => do
    if Values.checking (E := E) then return .expression [.symbol "each",text n]
    unless Values.indexed env do throw "an index is needed here"
    let sample ← evaluate file rank (Values.push env n (number rank)) v
    return .expression [.symbol "offered",number rank,sample]

structure Inquiry where
  name : String
  listing : Atom
  question : Atom

def queries (file : String) (rank : Nat) (d : Declaration) : Decode (List Inquiry) := do
  let mut env : List (String × Atom) := []
  let mut questions := #[]
  for r in d.rows do
    match r with
    | .define n v => env := (n,← evaluate file rank env v) :: env
    | .ask n d q =>
      let spec ← evaluate file rank env d
      let goal ← evaluate file rank env q
      questions := questions.push (Inquiry.mk n spec goal)
  return questions.toList

/-! ### Declaration scope

Reading the name and signature of a family does not sample a supplier,
even at zero. Inspect the syntax of every branch for unknown names and
malformed binders. Evaluate the immediate fields in order. At this
phase only the outer constructor of an indexed field is visible.
The sample reader retains the lexical definition itself. -/

/-- A reference to a name, or to the index currently being sampled. -/
inductive Input where
  | name (n : String)
  | index
  deriving DecidableEq

def outside (n : String) (xs : List Input) : List Input := xs.filter (· != .name n)

/-- An indexed binder reads the index even if its body is constant:
the result includes that index. Both alternatives of a selection and
both binders of an iteration are in scope. -/
def inputs : Value → List Input
  | .ref n => [.name n]
  | .text _ | .nat _ | .port _ | .step | .path | .equal => []
  | .tuple xs | .node _ xs | .term _ xs => xs.attach.flatMap fun x => inputs x.val
  | .abs n v => outside n (inputs v)
  | .each n v => .index :: outside n (inputs v)
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem x.property; omega

/-- Check arities of the operations evaluated by the family language.
The theories check the fields of the object-language records. -/
def checkNode (tag : String) (xs : List Value) : Decode Unit := do
  match tag,xs with
  | "iter",[_,_,.abs _ (.abs _ _)] | "select",[_,_,_] | "append",[_,_]
  | "next",[_] | "claim",[_,_] | "index",[_,_] | "free",[_,_]
  | "stage",[_] | "stage",[_,_] | "stage",[_,_,_] => return ()
  | "iter",[_,_,_] => throw "expected a two-variable step binder"
  | "iter",_ => throw "expected a count, base value and step binder"
  | "select",_ => throw "expected a natural index and two branches"
  | "append",_ => throw "expected a variadic family record and one item"
  | _,_ => unless constructors.contains tag do throw s!"unknown family constructor {tag}"

def checkHeads : Value → Decode Unit
  | .ref _ | .text _ | .nat _ | .port _ | .step | .path | .equal => .ok ()
  | .abs _ v | .each _ v => checkHeads v
  | .tuple xs | .term _ xs => do
    for x in xs.attach do checkHeads x.val
  | .node tag xs => do
    checkNode tag xs
    for x in xs.attach do checkHeads x.val
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem x.property; omega

/-- An environment for checking the fields outside indexed functions.
Its values are used only during declaration checking. -/
structure Header where
  names : List (String × Atom)

instance : Values Header where
  read e := Values.read e.names
  push e n a := ⟨Values.push e.names n a⟩
  indexed _ := false
  checking := true
  read_push e n a m := Values.read_push e.names n a m
  index_push _ _ _ := rfl

def Header.check (h : Header) (file : String) (v : Value) : Decode Atom := do
  checkHeads v
  for x in inputs v do
    if let .name n := x then
      unless (h.names.lookup n).isSome || constants.contains n do
        throw s!"unknown family name {n}"
  evaluate file 0 h v

def checkDeclaration (file : String) (d : Declaration) : Decode Unit := do
  let mut h : Header := ⟨[]⟩
  for row in d.rows do
    match row with
    | .define n v => h := Values.push h n (← h.check file v)
    | .ask _ listing question =>
      discard <| h.check file listing
      discard <| h.check file question

def selectDeclaration (file family : String) (tree : Atom) : Decode Declaration := do
  let some d := (← FamilySyntax.read tree).find? (·.name == family)
    | throw s!"no family {family}"
  checkDeclaration file d
  return d

/-- Sampling all suppliers at the same index can expose a missing
value. The declaration itself is read by `selectDeclaration`. -/
def read (file family : String) (rank : Nat) (tree : Atom) : Decode (List Inquiry) := do
  queries file rank (← selectDeclaration file family tree)

/-- The selected theory and service environment are independent of
the name of a vertex in the index category. -/
structure Site where
  file : String
  name : String
  providers : Atom
  deriving BEq

def sites : Atom → Decode (List Site)
  | .expression [.symbol "stage",.grounded (.string path),.grounded (.string name)] => do
    return [⟨path,name,.symbol "relations"⟩]
  | .expression [.symbol "stage",.grounded (.string path),.grounded (.string name),env] => do
    return [⟨path,name,env⟩]
  | .expression (.symbol "stage" :: _) => throw "malformed stage"
  | .expression xs => do return (← xs.mapM sites).flatten
  | _ => pure []

def sources (qs : List Inquiry) : Decode (List Site) := do
  let rows ← qs.mapM fun q => do
    return (← sites q.listing) ++ (← sites q.question)
  return rows.flatten.eraseDups

def Site.pick (s : Site) := if s.name.isEmpty then none else some s.name

/-- Install closed tables as providers at this stage, including the empty
table. A table with caller parameters instead supplies open hypotheses.
In both cases the original rows are kept in declaration order. -/
def Site.steps (s : Site) : Atom :=
  match s.providers with
  | .expression (.symbol "relations" :: rows) =>
    .expression (.symbol "relations" :: rows.filter ProviderTables.installedProvider)
  | other => other

def Site.tables (s : Site) : List Atom :=
  match s.providers with
  | .expression (.symbol "relations" :: rows) => rows.filter ProviderTables.isTable
  | _ => []

def Site.facts (s : Site) (P : Program) : Decode (ProviderTables.Basis P) := do
  let keys := ProviderTables.freshNames P.root (.expression s.tables)
  let env ← ProviderTables.parameters P keys
  let tables ← s.tables.mapM (ProviderTables.opened P.root keys 0)
  ProviderTables.validateTables P tables
  return (← tables.mapM (ProviderTables.relation P env)).flatten

/-! Names in questions and provider rows are rigid. Names in a rule
image can instead be its formal parameters and must not be added here.
A sort change contributes names with the same spelling at its target. -/
namespace Objects

def pairs : Atom → List (String × String)
  | .expression (.symbol "interpret" :: .expression (.symbol "sorts" :: rows) :: _) =>
      rows.filterMap fun
        | .expression [.grounded (.string a),.grounded (.string b)] => some (a,b)
        | _ => none
  | .expression args => args.flatMap pairs
  | _ => []

def names (e : Atom) := (ProviderTables.free e).filterMap fun (s,x) => do
  return (← SourceOperands.freeText s,← SourceOperands.freeText x)

def extend (changes objects : List (String × String)) : List (String × String) :=
  (objects ++ objects.flatMap fun (s,x) => changes.filterMap fun (a,b) =>
    if s = a then some (b,x) else none).eraseDups

/-- A shortest route between sorts uses each sort change at most once.
The finite vocabulary is computed before reading any stage. It never
depends on which branch the search visits first. -/
def vocabulary (qs : List Inquiry) (ss : List Site) : List (String × String) :=
  let keys := (qs.flatMap (fun q => names q.question) ++
    ss.flatMap (fun s => s.tables.flatMap names)).eraseDups
  let changes := (qs.flatMap fun q => pairs q.listing).eraseDups
  changes.foldl (fun seen _ => extend changes seen) keys

theorem kept {changes objects : List (String × String)} {x : String × String}
    (mem : x ∈ objects) : x ∈ extend changes objects := by
  simp [extend,mem]

theorem renamed {changes objects : List (String × String)} {s t x : String}
    (mem : (s,x) ∈ objects) (move : (s,t) ∈ changes) :
    (t,x) ∈ extend changes objects := by
  apply List.mem_eraseDups.mpr
  exact List.mem_append_right _ <| List.mem_flatMap.mpr ⟨_,mem,
    List.mem_filterMap.mpr ⟨_,move,by simp⟩⟩

end Objects

structure Document where
  input : ModuleGrammar.Files String
  parse : ModuleGrammar.Reader.Parse
  objects : List (String × String) := []

def Document.selection (doc : Document) (s : Site) : Selection :=
  {SourceInstallation.selection s.pick s.steps with objects := doc.objects}

variable (r : ModuleGrammar.Reader) (lookup : String → Option Document)

/-- Facts are ordered hypotheses of this particular site. The same file
and theory may occur at several indices with different relation tables. -/
structure Installed (s : Site) where
  document : Document
  selected : lookup s.file = some document
  submission : Submission
  source : submission.source = ⟨r,document.input,document.selection s⟩
  parsed : submission.parse = document.parse
  rows : ProviderTables.Basis submission.program
  provided : s.facts submission.program = .ok rows

def installSite (s : Site) : Decode (Installed r lookup s) :=
  match found : lookup s.file with
  | none => throw s!"no document for {s.file}"
  | some doc =>
    let src : Source := ⟨r,doc.input,doc.selection s⟩
    match SourceInstallation.select src doc.parse with
    | .error msg => .error msg
    | .ok a =>
      let sub := a.submission
      match valid : s.facts sub.program with
      | .error msg => .error msg
      | .ok rows => .ok ⟨doc,found,sub,rfl,rfl,rows,valid⟩

def submit (s : Site) : Decode Submission :=
  (installSite r lookup s).map Installed.submission

def load (s : Site) : Decode Installation :=
  (submit r lookup s).map Submission.stage

theorem submit_agrees (s : Site) :
    (submit r lookup s).map (·.stage) = load r lookup s := by
  unfold load
  cases submit r lookup s <;> rfl

/-- The selected sites retain the ordered provider rows, including
equal occurrences and their original service declarations. -/
theorem submitted_sites {requested : List Site} {installed : List Installation}
    (ok : requested.mapM (load r lookup) = .ok installed) :
    List.Forall₂ (fun s a =>
      ∃ i : Installed r lookup s, i.submission.stage = a ∧ i.submission.Witnessed ∧
        s.facts i.submission.program = .ok i.rows) requested installed := by
  apply (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ ok).imp
  intro s a checked
  unfold load submit at checked
  cases h : installSite r lookup s with
  | error msg => simp [h,Except.map] at checked
  | ok i =>
    simp [h,Except.map] at checked
    exact ⟨i,checked,i.submission.witnessed,i.provided⟩

/-- Every selected file has its own syntax certificate. An installation
must use exactly that file, selector and relation environment. -/
theorem installations {requested : List Site} {installed : List Installation}
    (ok : requested.mapM (load r lookup) = .ok installed) :
    List.Forall₂ (fun s (a : Installation) =>
      ∃ doc docs, lookup s.file = some doc ∧
      r.fileTrees doc.input doc.parse = some docs ∧
      (doc.selection s).Provides docs a.program ∧
      (∃ facts, s.facts a.program = .ok facts) ∧
      ∃ n, Installation.check ⟨r,doc.input,doc.selection s⟩
        doc.parse n = some a) requested installed := by
  apply (submitted_sites r lookup ok).imp
  rintro s a ⟨i,rfl,verified,facts⟩
  have reading := verified.reading
  have listed := verified.listed
  rw [i.source,i.parsed] at reading listed
  obtain ⟨docs,parsed,selected⟩ := reading
  exact ⟨i.document,docs,i.selected,parsed,selected,⟨i.rows,facts⟩,listed⟩

#print axioms submitted_sites
#print axioms installations

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
