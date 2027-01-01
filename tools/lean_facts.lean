import Lean

/-!
Writes what compiled Lean modules declare as MeTTa atoms, one text file per module.

Usage, inside a Lake project (`lake env` sets the search path):
  lake env lean --run lean_facts.lean --out DIR [--expand N] [--modules FILE] [MODULE ...]

`FILE` lists module names, one per line. A file is written to `DIR/in-progress` and moved to
`DIR/complete/<Module.Name>.metta` when it is finished. Modules that cannot be written are reported,
the others are written, and the exit code is 1.

For thousands of modules compile the program first. Native code needs a third of the time and a gigabyte
less memory, because the interpreter has already loaded Lean's own library for itself:
  lean -c lean_facts.c lean_facts.lean
  leanc -O2 -o lean_facts lean_facts.c -L"$(lean --print-libdir)" -lleanshared -lInit_shared \
    -Wl,-rpath,"$(lean --print-libdir)"
  lake env ./lean_facts --out DIR ...

Every line is one atom:
  (module "M" "LEAN VERSION" "DIGEST")
  (import "M" "N" public|private)
  (decl "M" "NAME" KIND VISIBILITY LINE COLUMN ENDLINE PARENT)
  (statement "M" "NAME" CONCLUSION BINDERS)
  (uses "M" "NAME" statement|proof (("N" "NAME2") ...))
  (axioms "M" "NAME" ("AXIOM" ...))
  (doc "M" "NAME" "TEXT")

Declarations come in the order of the source, each followed by what Lean made for it. `PARENT` is the
declaration that Lean made a constant for, or `()`. Names are Lean's full names: a private declaration
has the prefix `_private.<Module>.0.`. `LINE` and `COLUMN` are the beginning of the declaration with its
doc comment, `ENDLINE` is its last line; lines count from 1, columns from 0, and all three are 0 for a
constant that has no place in the source.

`uses` lists the constants of a declaration's type or of its value, each once and in the order of their
first occurrence, with the module that declares them; `()` stands for a module that is not known. Where
no constant is used there is no such atom.

The variables of the leading foralls of a type are MeTTa variables; `BINDERS` lists them as
`(explicit|implicit|strict|instance $x TYPE)`. Terms are written whole:
  constant            its name, or (const "NAME") where the name would not be read as one symbol
                      or is a word of this list
  application         (f a b c); an argument in an instance position is a variable of its own
  inner binders       (forall TYPE BODY) (fun TYPE BODY) (let TYPE VALUE BODY)
  their variables     (bound K), K counts the inner binders between the variable and its binder
  function type       (-> A B) where B does not use the variable
  sorts               Prop, Type, (Sort "LEVEL")
  literals            numbers and strings
  projection          (proj "STRUCTURE" INDEX TERM)
Compiled terms share their parts, and a few statements would have billions of terms if every part were
written out each time. A statement of more than N terms (a million without `--expand`) is written
with (part K TERM) where a part that occurs several times comes first, and (again K) later.
-/

open Lean

set_option autoImplicit false

namespace LeanFacts

/-! ## Compiled modules and their constants -/

/-- A compiled module. A file with a `module` header has three parts: what every importer sees, what
the language server adds, and everything including proofs and private declarations. Other files have
one part. -/
structure Loaded where
  name : Name
  parts : Array ModuleData
  /-- The files of the parts, with the times of their last change. -/
  files : Array (System.FilePath × IO.FS.SystemTime)
  /-- Positions of the imported modules in `Store.modules`, in order. -/
  imports : Array Nat
  deriving Inhabited

/-- The part that knows everything. -/
def Loaded.full (m : Loaded) : ModuleData := m.parts.back!

/-- The modules of one run with everything they import, imported modules first. Constants are
numbered. -/
structure Store where
  modules : Array Loaded
  positions : Std.HashMap Name Nat
  /-- For each module the modules that it can see, itself included, as a set of bits. -/
  visible : Array Nat
  /-- The module of each constant. -/
  homes : Array Nat
  /-- The number of each module's first constant. -/
  starts : Array Nat
  numbers : Std.HashMap Name Nat
  /-- Further constants of a name that several modules declare. -/
  again : Std.HashMap Name (Array Nat)

/-- A constant by its number. Constants are only looked up when they are needed: this touches the
file, and a run can have more files than fit in memory. -/
def Store.info (s : Store) (number : Nat) : ConstantInfo :=
  let home := s.homes[number]!
  s.modules[home]!.full.constants[number - s.starts[home]!]!

/-- The files of a module's parts that exist, in order. -/
def partFiles (olean : System.FilePath) : IO (Array (System.FilePath × IO.FS.SystemTime)) := do
  let mut files := #[]
  for suffix in ["", ".server", ".private"] do
    let file : System.FilePath := ⟨olean.toString ++ suffix⟩
    if ← file.pathExists then files := files.push (file, (← file.metadata).modified)
  return files

/-- Maps the parts of a module into memory. Each part refers to the parts before it, so each file is
read once: a second time its place in memory would be taken and Lean would copy it. -/
unsafe def readModule (name : Name) : IO Loaded := do
  let olean ← findOLean name
  unless ← olean.pathExists do throw <| IO.userError s!"{olean} does not exist"
  let files ← partFiles olean
  let mut parts := #[]
  let mut regions := #[]
  for (file, _) in files do
    let (part, region) ← CompactedRegion.read (α := ModuleData) file regions
    parts := parts.push part
    regions := regions.push region
    unless part.isModule do break
  return { name, files, parts, imports := #[] }

/-- Reads the modules and everything they import. The second result says for each module that could
not be read why. -/
unsafe def load (roots : Array Name) : IO (Store × Std.HashMap Name String) := do
  let mut positions : Std.HashMap Name Nat := {}
  let mut modules : Array Loaded := #[]
  let mut failed : Std.HashMap Name String := {}
  let mut opened : Std.HashMap Name Loaded := {}
  let mut todo := roots.reverse
  while !todo.isEmpty do
    let name := todo.back!
    if positions.contains name || failed.contains name then
      todo := todo.pop
    else if let some loaded := opened[name]? then
      -- Everything that it imports has been treated.
      todo := todo.pop
      let imported := loaded.full.imports.map (·.module)
      if let some missing := imported.find? (failed.contains ·) then
        failed := failed.insert name s!"imports {missing}: {failed[missing]!}"
      else
        positions := positions.insert name modules.size
        modules := modules.push { loaded with imports := imported.map (positions[·]!) }
    else
      match ← (readModule name).toBaseIO with
      | .error e =>
        -- The first line says what is missing, the others list the whole search path.
        failed := failed.insert name ((toString e).splitOn "\n").head!
      | .ok loaded =>
        opened := opened.insert name loaded
        todo := todo ++ (loaded.full.imports.map (·.module)).reverse
  let mut visible : Array Nat := #[]
  let mut homes := #[]
  let mut starts := #[]
  let mut numbers := {}
  let mut again := {}
  for h : position in [0:modules.size] do
    let loaded := modules[position]
    visible := visible.push <|
      loaded.imports.foldl (init := 1 <<< position) fun set i => set ||| visible[i]!
    starts := starts.push homes.size
    for name in loaded.full.constNames do
      let number := homes.size
      homes := homes.push position
      if numbers.contains name then
        again := again.insert name ((again.getD name #[]).push number)
      else
        numbers := numbers.insert name number
  return ({ modules, positions, visible, homes, starts, numbers, again }, failed)

/-- Of the wanted modules the one that Lean loads first when it imports this module. -/
partial def Store.firstLoaded (s : Store) (module wanted : Nat) : Nat :=
  match s.modules[module]!.imports.find? fun i => s.visible[i]! &&& wanted != 0 with
  | some i => s.firstLoaded i wanted
  | none => module

/-- The constant that a module means by a name, `none` if the module sees no such constant. Several
modules can declare the same name, for example the equations of a definition, which Lean proves where
they are first needed. The answer does not depend on the other modules of the run. -/
def Store.find? (s : Store) (module : Nat) (n : Name) : Option Nat :=
  match s.numbers[n]? with
  | none => none
  | some first =>
    let seen (c : Nat) : Bool := (s.visible[module]!).testBit s.homes[c]!
    match s.again[n]? with
    | none => if seen first then some first else none
    | some more =>
      let candidates := (#[first] ++ more).filter seen
      match candidates.find? (s.homes[·]! == module) with
      | some own => some own
      | none =>
        if candidates.isEmpty then none else
        let home := s.firstLoaded module (candidates.foldl (· ||| 1 <<< s.homes[·]!) 0)
        candidates.find? (s.homes[·]! == home)

/-! ## Terms -/

unsafe def addressImplementation (e : Expr) : USize := ptrAddrUnsafe e >>> 3

/-- Where a term lies in memory. Compiled terms share equal parts and stay in their place, so this tells
parts apart. Lean's hash of a term is not enough: in a term that is nested some ten thousand deep it
repeats itself, and then whole terms have to be compared. -/
@[implemented_by addressImplementation]
opaque addressOf (e : Expr) : USize

/-- Head and arguments of an application, looking through metadata. -/
partial def spine (e : Expr) (args : Array Expr := #[]) : Expr × Array Expr :=
  let args := e.getAppArgs ++ args
  match e.getAppFn with
  | .mdata _ e => spine e args
  | head => (head, args)

/-- The terms directly inside a term, in order. An application with all its arguments is one term. -/
def termsIn (e : Expr) : Array Expr :=
  match e with
  | .forallE _ t b _ | .lam _ t b _ => #[t, b]
  | .letE _ t v b _ => #[t, v, b]
  | .mdata _ b | .proj _ _ b => #[b]
  | .app .. => let (head, args) := spine e; #[head] ++ args
  | _ => #[]

/-- The constants of a term, each once, in the order of their first occurrence. Lean's own function
recurses; `approxDepth` stops at 255, so a deep term is taken apart with a stack instead. -/
def constantsOf (e : Expr) : Array Name := Id.run do
  if e.approxDepth < 255 then return e.getUsedConstants
  let mut visited : Std.HashSet USize := {}
  let mut seen : NameHashSet := {}
  let mut names := #[]
  let mut stack := #[e]
  while !stack.isEmpty do
    let e := stack.back!
    stack := stack.pop
    if visited.contains (addressOf e) then continue
    visited := visited.insert (addressOf e)
    let name? := match e with
      | .const n _ | .proj n _ _ => some n
      | _ => none
    if let some n := name? then
      unless seen.contains n do
        seen := seen.insert n
        names := names.push n
    stack := stack ++ (termsIn e).reverse
  return names

/-- The number of terms in a term when shared parts are counted each time. -/
def expandedSize (e : Expr) : Nat := Id.run do
  let mut sizes : Std.HashMap USize Nat := {}
  let mut stack := #[(e, false)]
  while !stack.isEmpty do
    let (e, partsDone) := stack.back!
    stack := stack.pop
    if sizes.contains (addressOf e) then continue
    let parts := termsIn e
    if partsDone then
      let size := parts.foldl (init := 1) fun size part => size + sizes.getD (addressOf part) 1
      sizes := sizes.insert (addressOf e) size
    else
      stack := stack.push (e, true) ++ parts.map (·, false)
  return sizes.getD (addressOf e) 1

/-- The addresses of the parts that occur several times in a term, except single constants, variables
and literals. -/
def repeatedParts (e : Expr) : Std.HashSet USize := Id.run do
  let mut visited : Std.HashSet USize := {}
  let mut repeated : Std.HashSet USize := {}
  let mut stack := #[e]
  while !stack.isEmpty do
    let e := stack.back!
    stack := stack.pop
    if visited.contains (addressOf e) then
      repeated := repeated.insert (addressOf e)
    else
      let parts := termsIn e
      unless parts.isEmpty do
        visited := visited.insert (addressOf e)
        stack := stack ++ parts
  return repeated

/-- For each forall that a type shows, or each variable of a `fun`: does an instance belong there? -/
partial def shownPositions (e : Expr) (found : Array Bool := #[]) : Array Bool :=
  match e with
  | .forallE _ _ b bi | .lam _ _ b bi => shownPositions b (found.push bi.isInstImplicit)
  | .mdata _ e => shownPositions e found
  | _ => found

/-- `shownPositions` for a function with more arguments than its type shows foralls: the type is
applied to the arguments and its definitions are unfolded. What stays hidden counts as no instance. -/
partial def hiddenPositions (info? : Name → Option ConstantInfo) (type : Expr) (args : Array Expr) :
    Array Bool := Id.run do
  let mut found := #[]
  let mut type := type
  -- The type still has the variables of the arguments from here on.
  let mut start := 0
  while found.size < args.size do
    match type with
    | .forallE _ _ b bi =>
      found := found.push bi.isInstImplicit
      type := b
    | .mdata _ t => type := t
    | _ =>
      type := type.instantiateRevRange start found.size args
      start := found.size
      let (head, typeArgs) := spine type
      match head with
      | .forallE .. => type := head
      | .lam .. => type := head.beta typeArgs
      | .letE _ _ v b _ => type := mkAppN (b.instantiate1 v) typeArgs
      | .const n us =>
        let some (.defnInfo d) := info? n | break
        if d.safety != .safe then break
        type := (d.value.instantiateLevelParams d.levelParams us).beta typeArgs
      | _ => break
  return found

/-! ## Text -/

/-- A string literal on one line. -/
def quoted (s : String) : String :=
  let s := ((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n"
  "\"" ++ s ++ "\""

/-- Words of the format itself. -/
def ownWords : List String :=
  ["Prop", "Type", "Sort", "forall", "fun", "let", "bound", "->", "proj", "const", "part", "again"]

/-- Is this text read back as one symbol? -/
def isPlainSymbol (s : String) : Bool :=
  let first := s.front
  !s.isEmpty && !first.isDigit && !['$', '!', '+', '-', '.'].contains first &&
    !s.any (fun c => c ≤ ' ' || c == '(' || c == ')' || c == '"' || c == ';')

/-- A constant's name as a string literal and as the symbol in terms. -/
structure Spelling where
  literal : String
  symbol : String

def spell (n : Name) : Spelling :=
  let s := n.toString
  let literal := quoted s
  { literal, symbol := if isPlainSymbol s && !ownWords.contains s then s else s!"(const {literal})" }

/-! ## Statements -/

/-- What a variable of the term that is being written stands for. -/
inductive Binding where
  /-- The variable of a leading forall, written as this MeTTa variable. -/
  | leading (written : String) (type : Expr)
  /-- The variable of an inner binder that has so many inner binders around it. -/
  | inner (outside : Nat) (type : Expr)
  /-- The variable of `->`, which nothing uses. -/
  | unused
  deriving Inhabited

/-- The text of a variable at a place with so many inner binders around it. -/
def Binding.text (inside : Nat) : Binding → String
  | .leading written _ => written
  | .inner outside _ => s!"(bound {inside - outside - 1})"
  | .unused => "()"

/-- What is left to write. The stack of it replaces recursion, since terms can be deep. -/
inductive Work where
  | text (s : String)
  /-- A term with the bindings of its variables, the innermost first, and the number of inner binders
  among them. -/
  | term (e : Expr) (context : List Binding) (inside : Nat)
  deriving Inhabited

/-- For a statement that is too large to write its repeated parts each time. -/
structure Sharing where
  size : Nat
  repeated : Std.HashSet USize
  /-- The numbers of the parts that are written. The same part can have different variables at
  different places; then it is written again. -/
  written : Std.HashMap (USize × List String) Nat := {}

structure Writer where
  out : String := ""
  /-- The variables of the current atom, with the last number that was added to each. -/
  variables : Std.HashMap String Nat := {}
  spellings : Std.HashMap Name Spelling := {}
  /-- `shownPositions` of the types of constants. -/
  instances : Std.HashMap Nat (Array Bool) := {}
  /-- Set while a statement is written that is too large to be written out. -/
  sharing : Option Sharing := none

/-- What is written: a module of the store. -/
structure Job where
  store : Store
  module : Nat
  /-- Statements of more terms are written with shared parts. -/
  expand : Nat

abbrev WriteM := ReaderT Job (StateM Writer)

def put (s : String) : WriteM Unit := modify fun w => { w with out := w.out ++ s }

def spelling (n : Name) : WriteM Spelling := do
  if let some s := (← get).spellings[n]? then return s
  let s := spell n
  modify fun w => { w with spellings := w.spellings.insert n s }
  return s

/-- A variable that the atom does not have yet: `$x`, `$x_1`, `$x_2`, ... -/
partial def freshVariable (base : String) : WriteM String := do
  match (← get).variables[base]? with
  | none =>
    modify fun w => { w with variables := w.variables.insert base 0 }
    return "$" ++ base
  | some last => next (last + 1)
where
  next (number : Nat) : WriteM String := do
    let name := s!"{base}_{number}"
    if (← get).variables.contains name then next (number + 1) else
    modify fun w => { w with variables := (w.variables.insert base number).insert name 0 }
    return "$" ++ name

/-- Letters, digits, `_` and `'` of a binder name. `$_` alone would be a new variable each time. -/
def variableBase (n : Name) : String :=
  let s := (n.eraseMacroScopes.toString (escape := false)).map fun c =>
    if isIdRest c && c != '!' && c != '?' then c else '_'
  if n.isAnonymous || s.all (· == '_') then "x" else s

/-- Which arguments stand in instance positions? Missing entries count as no. -/
def instanceArguments (head : Expr) (args : Array Expr) (context : List Binding) :
    WriteM (Array Bool) := do
  let { store, module, .. } ← read
  let info? (n : Name) : Option ConstantInfo := (store.find? module n).map store.info
  match head with
  | .const n us =>
    let some number := store.find? module n | return #[]
    let info := store.info number
    let shown ← match (← get).instances[number]? with
      | some shown => pure shown
      | none =>
        let shown := shownPositions info.type
        modify fun w => { w with instances := w.instances.insert number shown }
        pure shown
    if args.size ≤ shown.size then return shown
    return hiddenPositions info? (info.type.instantiateLevelParams info.levelParams us) args
  | .bvar i =>
    match context[i]? with
    | some (.leading _ type) | some (.inner _ type) =>
      let shown := shownPositions type
      if args.size ≤ shown.size then return shown
      return hiddenPositions info? (type.liftLooseBVars 0 (i + 1)) args
    | _ => return #[]
  | _ => return shownPositions head

/-- With sharing, the number of a part that occurs several times, and whether it is written already. -/
def partNumber? (e : Expr) (context : List Binding) (inside : Nat) :
    WriteM (Option (Nat × Bool)) := do
  let some sharing := (← get).sharing | return none
  unless sharing.repeated.contains (addressOf e) do return none
  let part := (addressOf e, (context.take e.looseBVarRange).map (·.text inside))
  if let some number := sharing.written[part]? then return some (number, true)
  let number := sharing.written.size + 1
  let written := sharing.written.insert part number
  modify fun w => { w with sharing := some { sharing with written } }
  return some (number, false)

/-- Writes a term but stops when there is no room for more terms. The result is the room that is left,
0 if the term is not finished. -/
partial def writeTerm (e : Expr) (context : List Binding) (room : Nat) : WriteM Nat := do
  let mut room := room
  let mut stack : Array Work := #[.term e context 0]
  while !stack.isEmpty do
    let work := stack.back!
    stack := stack.pop
    match work with
    | .text s => put s
    | .term e context inside =>
      if room ≤ 1 then return 0
      room := room - 1
      match ← partNumber? e context inside with
      | some (number, true) =>
        put s!"(again {number})"
        continue
      | some (number, false) =>
        put s!"(part {number} "
        stack := stack.push (.text ")")
      | none => pure ()
      match e with
      | .mdata _ e => stack := stack.push (.term e context inside)
      | .bvar i => put (context[i]!.text inside)
      | .sort .zero => put "Prop"
      | .sort (.succ .zero) => put "Type"
      | .sort u => put s!"(Sort {quoted (toString u)})"
      | .const n _ => put (← spelling n).symbol
      | .lit (.natVal n) => put (toString n)
      | .lit (.strVal s) => put (quoted s)
      | .proj s i e =>
        put s!"(proj {(← spelling s).literal} {i} "
        stack := (stack.push (.text ")")).push (.term e context inside)
      | .lam _ t b _ =>
        put "(fun "
        stack := stack ++ #[.text ")", .term b (.inner inside t :: context) (inside + 1),
          .text " ", .term t context inside]
      | .forallE _ t b _ =>
        if b.hasLooseBVar 0 then
          put "(forall "
          stack := stack ++ #[.text ")", .term b (.inner inside t :: context) (inside + 1),
            .text " ", .term t context inside]
        else
          put "(-> "
          stack := stack ++ #[.text ")", .term b (.unused :: context) inside,
            .text " ", .term t context inside]
      | .letE _ t v b _ =>
        put "(let "
        stack := stack ++ #[.text ")", .term b (.inner inside t :: context) (inside + 1),
          .text " ", .term v context inside, .text " ", .term t context inside]
      | .app .. =>
        let (head, args) := spine e
        let instances ← instanceArguments head args context
        put "("
        stack := stack.push (.text ")")
        let mut works : Array Work := #[.term head context inside]
        for i in [0:args.size] do
          works := works.push (.text " ")
          if instances.getD i false then works := works.push (.text (← freshVariable "i"))
          else works := works.push (.term args[i]! context inside)
        stack := stack ++ works.reverse
      | .fvar _ | .mvar _ => panic! "a compiled term has no free variables"
  return room

/-- Conclusion and binders of a type, or the beginning if there is not enough room. -/
partial def writeStatementIn (type : Expr) (room : Nat) : WriteM Nat := do
  let mut binders : Array (String × BinderInfo × Expr × List Binding) := #[]
  let mut context : List Binding := []
  let mut rest := type
  while true do
    match rest with
    | .mdata _ e => rest := e
    | .forallE n t b bi =>
      let written ← freshVariable (variableBase n)
      binders := binders.push (written, bi, t, context)
      context := .leading written t :: context
      rest := b
    | _ => break
  let mut room ← writeTerm rest context room
  let mut before := " ("
  for (written, bi, t, around) in binders do
    let kind := match bi with
      | .default => "explicit"
      | .implicit => "implicit"
      | .strictImplicit => "strict"
      | .instImplicit => "instance"
    put s!"{before}({kind} {written} "
    room ← writeTerm t around room
    put ")"
    before := " "
  put (if binders.isEmpty then " ()" else ")")
  return room

/-- Conclusion and binders of a type. Hardly any statement is large, so the size is only computed for
those that are not finished after some thousand terms. -/
def writeStatement (type : Expr) : WriteM Unit := do
  let before := (← get).out
  let start (sharing : Option Sharing) : WriteM Unit :=
    modify fun w => { w with out := before, variables := {}, sharing }
  let expand := (← read).expand
  start none
  if (← writeStatementIn type (min 10000 expand)) == 0 then
    let size := expandedSize type
    start (if size ≤ expand then none else some { size, repeated := repeatedParts type })
    discard <| writeStatementIn type (1 <<< 62)

/-! ## What the environment extensions of a module say about its constants -/

structure Notes where
  ranges : Std.HashMap Name DeclarationRange := {}
  protectedNames : NameHashSet := {}
  classes : NameHashSet := {}
  structures : NameHashSet := {}
  instances : NameHashSet := {}
  reducible : NameHashSet := {}
  /-- The structure of each projection function. -/
  projections : Std.HashMap Name Name := {}
  docs : Std.HashMap Name String := {}
  structuredDocs : Std.HashMap Name VersoDocString := {}
  /-- For `@[inherit_doc]`: the constant that has the text. -/
  inheritedDocs : Std.HashMap Name Name := {}

/-- The extensions that `notesOf` reads. -/
def extensionNames : List Name :=
  [`Lean.declRangeExt, `Lean.protectedExt, `Lean.classExtension, `Lean.structureExt,
    `Lean.Meta.instanceExtension, `reducibilityCore, `Lean.projectionFnInfoExt, `Lean.docStringExt,
    `Lean.versoDocStringExt, `Lean.inheritDocStringExt]

unsafe def notesOf (parts : Array ModuleData) : Notes :=
  -- The entries of an extension have the type that the extension writes.
  let entries (α : Type) (extension : Name) : Array α := parts.flatMap fun part =>
    part.entries.flatMap fun (n, es) => if privateToUserName n == extension then unsafeCast es else #[]
  let set (names : Array Name) : NameHashSet := names.foldl (·.insert ·) {}
  let table {α : Type} (entries : Array (Name × α)) : Std.HashMap Name α :=
    entries.foldl (fun t (n, a) => t.insert n a) {}
  { ranges := table <|
      (entries (Name × DeclarationRanges) `Lean.declRangeExt).map fun (n, r) => (n, r.range)
    protectedNames := set <| entries Name `Lean.protectedExt
    classes := set <| (entries ClassEntry `Lean.classExtension).map (·.name)
    structures := set <| (entries StructureInfo `Lean.structureExt).map (·.structName)
    instances := set <|
      (entries (ScopedEnvExtension.Entry Meta.InstanceEntry) `Lean.Meta.instanceExtension).filterMap fun
        | .global e | .scoped _ e => e.globalName?
    reducible := set <| (entries (Name × ReducibilityStatus) `reducibilityCore).filterMap fun (n, status) =>
      if status == .reducible then some n else none
    projections := table <|
      (entries (Name × ProjectionFunctionInfo) `Lean.projectionFnInfoExt).map fun (n, p) =>
        (n, p.ctorName.getPrefix)
    docs := table <| entries (Name × String) `Lean.docStringExt
    structuredDocs := table <| entries (Name × VersoDocString) `Lean.versoDocStringExt
    inheritedDocs := table <| entries (Name × Name) `Lean.inheritDocStringExt }

def kindOf (notes : Notes) (info : ConstantInfo) : String :=
  let n := info.name
  if notes.classes.contains n then "class"
  else if notes.structures.contains n then "structure"
  else if notes.instances.contains n then "instance"
  else if notes.projections.contains n then "projection"
  else match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => if notes.reducible.contains n && notes.ranges.contains n then "abbrev" else "def"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"

/-- Where the constants of a module stand in the source, compared with each other. -/
structure Places where
  /-- Constants that have no place. -/
  unplaced : NameHashSet := {}
  /-- The declaration with the smallest stretch of source around that of a constant. -/
  around : Std.HashMap Name Name := {}
  /-- For all but the first constant at one place, the first: with a name that is not made up, if
  there is one, and as short as possible. -/
  first : Std.HashMap Name Name := {}

/-- Is this a name that nobody writes, such as `_proof_1`, `match_1` or `eq_1`? -/
def isMadeUp (n : Name) : Bool := (privateToUserName n).isInternalDetail

def placesOf (notes : Notes) (constants : Array ConstantInfo) : Places := Id.run do
  let key (n : Name) (r : DeclarationRange) : List Nat :=
    -- what begins earlier or ends later comes first
    [r.pos.line, r.pos.column, (1 <<< 60) - r.endPos.line, (1 <<< 60) - r.endPos.column,
      if isMadeUp n then 1 else 0, n.getNumParts]
  let sorted := (constants.filterMap fun info =>
    notes.ranges[info.name]?.map fun r => (key info.name r, info.name, r)).qsort
      fun (k, n, _) (k', n', _) => if k == k' then n.lt n' else k < k'
  let contains (outer inner : DeclarationRange) : Bool :=
    inner.endPos.line < outer.endPos.line ||
      (inner.endPos.line == outer.endPos.line && inner.endPos.column ≤ outer.endPos.column)
  let mut places : Places :=
    { unplaced := constants.foldl (init := {}) fun set info =>
        if notes.ranges.contains info.name then set else set.insert info.name }
  -- The declarations around the current place, the innermost last.
  let mut outer : Array (Name × DeclarationRange) := #[]
  for (_, n, r) in sorted do
    while outer.back?.any fun (_, r') => !contains r' r do outer := outer.pop
    if let some (first, r') := outer.back? then
      if r' == r then
        places := { places with first := places.first.insert n first }
        if h : 1 < outer.size then
          places := { places with around := places.around.insert n outer[outer.size - 2].1 }
        continue
      places := { places with around := places.around.insert n first }
    -- Nothing is made for a field; the place of a parent structure's field is that of the structure.
    unless notes.projections.contains n do outer := outer.push (n, r)
  return places

/-- Constants that a constant refers to. -/
def references (info : ConstantInfo) : Array Name :=
  let names := constantsOf info.type
  let names := match info.value? (allowOpaque := true) with
    | some value => names ++ constantsOf value
    | none => names
  match info with
  | .inductInfo family => names ++ family.ctors.toArray
  | _ => names

/-- The declaration that Lean made this constant for, `none` if a person wrote it. -/
partial def parentOf (info? : Name → Option ConstantInfo) (notes : Notes) (places : Places)
    (info : ConstantInfo) : Option Name :=
  let n := info.name
  let above := declaredPrefix n.getPrefix
  match info, notes.projections[n]?, notes.ranges[n]? with
  | .ctorInfo c, _, _ => some c.induct
  | .recInfo _, _, _ => some n.getPrefix
  | _, some family, _ => some family
  | _, none, none => above <|> mentionedPrefix (privateToUserName n)
  | _, none, some range =>
    -- One command made this constant together with the one that its name begins with.
    if above.any fun p => (notes.ranges[p]?.map (· == range)).getD (places.unplaced.contains p) then above
    else match places.around[n]? with
      | some outer =>
        if (info? outer).any (·.isInductive) then
          -- the instances of a `deriving` clause and what belongs to them
          if above.any fun p => places.around[p]? == some outer then above else some outer
        -- A person wrote the local functions of a declaration, attributes make the other names.
        else if (privateToUserName outer).isPrefixOf (privateToUserName n) then none
        else some outer
      | none => if isMadeUp n then places.first[n]?.filter (!isMadeUp ·) else none
where
  declaredPrefix (n : Name) : Option Name :=
    if n.isAnonymous then none
    else if (info? n).isSome then some n
    else if (info? (privateToUserName n)).isSome then some (privateToUserName n)
    else declaredPrefix n.getPrefix
  /-- An equation of a definition that is private in another module mentions the definition. -/
  mentionedPrefix (own : Name) : Option Name :=
    (references info).foldl (init := none) fun longest? u =>
      let name := privateToUserName u
      if name != own && name.isPrefixOf own && longest?.all (·.getNumParts < u.getNumParts) then some u
      else longest?

/-- A constant with its place in the source and the declaration it was made for. -/
structure Declared where
  info : ConstantInfo
  range : Option DeclarationRange
  parent : Option Name
  deriving Inhabited

/-- The constants in the order of the source, each followed by those that Lean made for it. -/
def arrange (all : Array Declared) : Array Declared := Id.run do
  let names : NameHashSet := all.foldl (·.insert ·.info.name) {}
  let mut roots := #[]
  let mut below : Std.HashMap Name (Array Declared) := {}
  for d in all do
    match d.parent.filter names.contains with
    | some p => below := below.insert p ((below.getD p #[]).push d)
    | none => roots := roots.push d
  -- Without a place in the source a constant stands before its brothers, or at the end of the module.
  let sorted (unplaced : Nat) (ds : Array Declared) : Array Declared :=
    let key (d : Declared) : Nat × Nat :=
      (d.range.map fun r => (r.pos.line, r.pos.column)).getD (unplaced, 0)
    ds.qsort fun d d' =>
      let (line, column) := key d
      let (line', column') := key d'
      if line != line' then line < line' else if column != column' then column < column'
      else d.info.name.lt d'.info.name
  let mut out := #[]
  let mut stack := (sorted (1 <<< 60) roots).reverse
  while !stack.isEmpty do
    let d := stack.back!
    stack := stack.pop
    out := out.push d
    stack := stack ++ (sorted 0 (below.getD d.info.name #[])).reverse
  return out

/-- The names of proofs and data that a command moves out of a declaration need not begin with the name
of the declaration. Such a constant belongs to the first one that uses it, if possible one with a proper
name. But what was made for the constant itself uses it as well: a user counts only if the way up from
it does not lead back to the constant. -/
def withUsers (all : Array Declared) : Array Declared := Id.run do
  let moved := all.filter fun d =>
    d.range.isNone && d.parent.isNone && isMadeUp d.info.name
  if moved.isEmpty then return all
  let mut users : Std.HashMap Name (Array Name) := moved.foldl (·.insert ·.info.name #[]) {}
  for d in all do
    for n in references d.info do
      if let some us := users[n]? then users := users.insert n (us.push d.info.name)
  let mut parents : Std.HashMap Name Name := {}
  -- For each constant one that is above it, to find the topmost one in few steps.
  let mut up : Std.HashMap Name Name := all.foldl (init := {}) fun up d =>
    d.parent.elim up (up.insert d.info.name ·)
  for d in moved do
    let n := d.info.name
    let (madeUp, proper) := users[n]!.partition isMadeUp
    for user in proper ++ madeUp do
      let mut top := user
      -- No way is longer than the module, unless the parents go round in a circle: then `writeModule`
      -- finds that constants are missing.
      for _ in [0:all.size] do
        let some above := up[top]? | break
        top := above
      if top != n then
        parents := parents.insert n user
        up := up.insert n top
        break
  return all.map fun d => { d with parent := d.parent <|> parents[d.info.name]? }

/-- The constants of a module with their parents, in order. -/
def declaredIn (info? : Name → Option ConstantInfo) (notes : Notes) (constants : Array ConstantInfo) :
    Array Declared :=
  let places := placesOf notes constants
  let all := arrange <| constants.map fun info =>
    { info, range := notes.ranges[info.name]?, parent := parentOf info? notes places info }
  arrange (withUsers all)

/-- The text of a constant's doc string. -/
unsafe def docOf (store : Store) (module : Nat) (notes : Notes) (n : Name) : IO (Option String) := do
  let mut module := module
  let mut notes := notes
  let mut n := n
  let mut passed : NameHashSet := {}
  while true do
    let some source := notes.inheritedDocs[n]? | break
    if passed.contains n then return none
    passed := passed.insert n
    let some number := store.find? module source | return none
    n := source
    if store.homes[number]! != module then
      module := store.homes[number]!
      notes := notesOf store.modules[module]!.parts
  if let some text := notes.docs[n]? then return some text
  let some doc := notes.structuredDocs[n]? | return none
  let text ← Doc.runMarkdown (← mkEmptyEnvironment) (Doc.MarkdownM.run' (Doc.ToMarkdown.toMarkdown doc))
  return some text.trimAsciiEnd.toString

/-! ## Axioms -/

/-- The axioms below constants, as sets of bits. One table serves the whole run. Constants that refer
to each other, such as a type and its constructors, have the same axioms and are finished together:
this is Tarjan's algorithm for strongly connected components. -/
structure Axioms where
  /-- The axiom of each bit. -/
  names : Array Name := #[]
  /-- The sets of the constants that are finished. -/
  sets : Array (Option Nat)
  /-- The order in which constants were entered, from 1; 0 for the others. -/
  entered : Array Nat
  /-- The earliest constant on the way that is known to be reached from here. -/
  earliest : Array Nat
  count : Nat := 0

def Axioms.empty (constants : Nat) : Axioms :=
  { sets := .replicate constants none, entered := .replicate constants 0,
    earliest := .replicate constants 0 }

/-- A constant whose references are being followed. -/
structure Step where
  constant : Nat
  targets : Array Nat
  next : Nat
  set : Nat

partial def Axioms.follow (axioms : Axioms) (store : Store) (root : Nat) : Axioms := Id.run do
  if axioms.sets[root]!.isSome then return axioms
  let mut a := axioms
  let mut way : Array Step := #[]
  let mut unfinished : Array Nat := #[]
  let mut enter := some root
  while true do
    if let some c := enter then
      enter := none
      let info := store.info c
      let mut set := 0
      if info.isAxiom then
        set := 1 <<< a.names.size
        a := { a with names := a.names.push info.name }
      let count := a.count + 1
      a := { a with count, entered := a.entered.set! c count, earliest := a.earliest.set! c count }
      unfinished := unfinished.push c
      let targets := (references info).filterMap (store.find? store.homes[c]!)
      way := way.push { constant := c, targets, next := 0, set }
    else
      let some step := way.back? | break
      way := way.pop
      let c := step.constant
      if h : step.next < step.targets.size then
        let target := step.targets[step.next]
        if let some set := a.sets[target]! then
          way := way.push { step with next := step.next + 1, set := step.set ||| set }
        else if a.entered[target]! == 0 then
          way := way.push step
          enter := some target
        else
          a := { a with earliest := a.earliest.set! c (min a.earliest[c]! a.entered[target]!) }
          way := way.push { step with next := step.next + 1 }
      else
        if a.earliest[c]! == a.entered[c]! then
          -- Everything that was entered since `c` and is not finished reaches `c` again.
          while true do
            let member := unfinished.back!
            unfinished := unfinished.pop
            a := { a with sets := a.sets.set! member (some step.set) }
            if member == c then break
        if let some previous := way.back? then
          let p := previous.constant
          a := { a with earliest := a.earliest.set! p (min a.earliest[p]! a.earliest[c]!) }
          way := way.pop.push
            { previous with next := previous.next + 1, set := previous.set ||| step.set }
  return a

def Axioms.of (a : Axioms) (constant : Nat) : Array Name := Id.run do
  let mut set := a.sets[constant]!.getD 0
  let mut found := #[]
  while set != 0 do
    let highest := set.log2
    found := found.push a.names[highest]!
    set := set - 1 <<< highest
  return found.qsort Name.lt

/-! ## Files -/

/-- A shell that reads the names of a module's files, separated by tabs, and answers with the SHA-256
over their hexadecimal digests. It has to be started before modules are mapped into memory: starting a
process copies all mappings, and there are tens of thousands. -/
abbrev Digester := IO.Process.Child { stdin := .piped, stdout := .piped }

def startDigester : IO Digester :=
  IO.Process.spawn { stdin := .piped, stdout := .piped, cmd := "sh", args := #["-c",
    "while IFS='\t' read -r a b c; do
      sha256sum \"$a\" ${b:+\"$b\"} ${c:+\"$c\"} | cut -c1-64 | tr -d '\\n' | sha256sum
    done"] }

def digestOf (digester : Digester) (loaded : Loaded) : IO String := do
  digester.stdin.putStrLn ("\t".intercalate (loaded.files.map (·.1.toString)).toList)
  digester.stdin.flush
  let answer ← digester.stdout.getLine
  unless (← partFiles loaded.files[0]!.1).map (·.2) == loaded.files.map (·.2) do
    throw <| IO.userError "the module was compiled again while it was read"
  if answer.length < 64 then throw <| IO.userError "sha256sum gave no digest"
  return (answer.take 64).toString

/-- The atoms of one declaration. -/
def writeDeclared (m : String) (visibility kind : String) (d : Declared)
    (uses : List (String × Array Name)) (axioms : Array Name) (doc : Option String) :
    WriteM Unit := do
  let { store, module, .. } ← read
  let n := (← spelling d.info.name).literal
  let parent ← match d.parent with
    | some p => pure (← spelling p).literal
    | none => pure "()"
  let (line, column, endLine) := match d.range with
    | some r => (r.pos.line, r.pos.column, r.endPos.line)
    | none => (0, 0, 0)
  put s!"(decl {m} {n} {kind} {visibility} {line} {column} {endLine} {parent})\n(statement {m} {n} "
  writeStatement d.info.type
  put ")\n"
  for (place, names) in uses do
    let entries ← names.toList.mapM fun used => do
      let home ← match store.find? module used with
        | some number => pure (← spelling store.modules[store.homes[number]!]!.name).literal
        | none => pure "()"
      return s!"({home} {(← spelling used).literal})"
    unless entries.isEmpty do
      put s!"(uses {m} {n} {place} ({" ".intercalate entries}))\n"
  let axioms ← axioms.toList.mapM fun a => return (← spelling a).literal
  put s!"(axioms {m} {n} ({" ".intercalate axioms}))\n"
  if let some doc := doc then put s!"(doc {m} {n} {quoted doc})\n"

/-- Writes the atoms of one module of the store. -/
unsafe def writeModule (job : Job) (digester : Digester) (writer : IO.Ref Writer)
    (axioms : IO.Ref Axioms) (file : IO.FS.Handle) : IO Unit := do
  let { store, module, .. } := job
  let loaded := store.modules[module]!
  -- The tables of names help within a module and between neighbours, but must not grow for ever.
  writer.modify fun w => if w.spellings.size < 200000 then w else {}
  let m := quoted loaded.name.toString
  file.putStrLn s!"(module {m} {quoted Lean.versionString} {quoted (← digestOf digester loaded)})"
  -- A module can be imported twice, for its declarations and for its code at compile time.
  let imports := loaded.full.imports
  let mut written : NameHashSet := {}
  for i in imports do
    unless written.contains i.module do
      written := written.insert i.module
      let isPublic := imports.any fun j => j.module == i.module && j.isExported
      let access := if isPublic then "public" else "private"
      file.putStrLn s!"(import {m} {quoted i.module.toString} {access})"
  let notes := notesOf loaded.parts
  let isModule := loaded.parts[0]!.isModule
  let exported : NameHashSet := loaded.parts[0]!.constNames.foldl (·.insert ·) {}
  let declared := declaredIn (fun n => (store.find? module n).map store.info) notes loaded.full.constants
  if declared.size != loaded.full.constants.size then
    throw <| IO.userError "constants were lost when they were put in order"
  for d in declared do
    let n := d.info.name
    let visibility :=
      if isPrivateName n || (isModule && !exported.contains n) then "private"
      else if notes.protectedNames.contains n then "protected"
      else "public"
    let uses := [("statement", constantsOf d.info.type),
      ("proof", (d.info.value? (allowOpaque := true)).elim #[] constantsOf)]
    let some number := store.find? module n | throw <| IO.userError s!"{n} is missing"
    axioms.modify (·.follow store number)
    let below := (← axioms.get).of number
    let doc ← docOf store module notes n
    let act := writeDeclared m visibility (kindOf notes d.info) d uses below doc
    let (text, size?) ← writer.modifyGet fun w =>
      let w := ((act.run job).run w).2
      ((w.out, w.sharing.map (·.size)), { w with out := "" })
    file.putStr text
    if let some size := size? then
      IO.eprintln s!"{loaded.name}: {n} has {size} terms; its repeated parts are written once"
  file.flush

end LeanFacts

open LeanFacts in
unsafe def main (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut expand := 1000000
  let mut names : Array Name := #[]
  let mut rest := args
  while true do
    match rest with
    | "--out" :: directory :: more => out := some ⟨directory⟩; rest := more
    | "--expand" :: limit :: more => expand := limit.toNat?.getD expand; rest := more
    | "--modules" :: file :: more =>
      for line in ← IO.FS.lines ⟨file⟩ do
        let name := line.trimAscii.toString
        unless name.isEmpty do names := names.push name.toName
      rest := more
    | name :: more => names := names.push name.toName; rest := more
    | [] => break
  let some directory := out | do
    IO.eprintln "usage: lean_facts.lean --out DIR [--expand N] [--modules FILE] [MODULE ...]"
    return 2
  let progress := directory / "in-progress"
  let complete := directory / "complete"
  IO.FS.createDirAll progress
  IO.FS.createDirAll complete
  let registered := (← persistentEnvExtensionsRef.get).map (privateToUserName ·.name)
  if let some n := extensionNames.find? (!registered.contains ·) then
    throw <| IO.userError s!"this version of Lean has no environment extension {n}"
  initSearchPath (← findSysroot)
  let digester ← startDigester
  let (store, failed) ← load names
  let writer ← IO.mkRef ({} : Writer)
  let axioms ← IO.mkRef (Axioms.empty store.homes.size)
  let mut result : UInt8 := 0
  for name in names do
    let file := s!"{name}.metta"
    try
      let some module := store.positions[name]? | throw <| IO.userError (failed.getD name "not read")
      let handle ← IO.FS.Handle.mk (progress / file) .write
      writeModule { store, module, expand } digester writer axioms handle
      IO.FS.rename (progress / file) (complete / file)
    catch e =>
      IO.eprintln s!"{name}: {e}"
      result := 1
  -- Not by returning: Lean would release its tables one by one and read all mapped files for that.
  IO.Process.exit result
