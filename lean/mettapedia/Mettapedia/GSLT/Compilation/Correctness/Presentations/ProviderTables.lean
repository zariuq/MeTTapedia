module

public import Mettapedia.GSLT.Compilation.Correctness.Presentations.SourceInstallation

/-!
# Provider tables in authored families

Open the rigid names once per typed object, retaining the order and
multiplicity of rows used as local hypotheses.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ProviderTables

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open DependentJudgments
open IndCompiler.Contextual
open LbnfDecode (Decode)
open SourceOperands (natural endpoint)

abbrev Key := Atom × Atom

def free : Atom → List Key
  | .expression [.expression [.symbol "Free",t],name] => free t ++ [(t,name)]
  | .expression xs => xs.flatMap free
  | _ => []

/-- Read literal operands independently of constructor names and
sort annotations. Repeated occurrences share one rigid parameter. -/
def scalars (T : Motion.Theory) : Atom → List Key
  | .expression [.expression [.symbol "Free",_],_] => []
  | .expression [.symbol "canonical",_,x] => scalars T x
  | .expression [.symbol "prove",_,x,_,y] => scalars T x ++ scalars T y
  | .expression (.grounded (.string _) :: args) => args.flatMap (scalars T)
  | .expression xs => xs.flatMap (scalars T)
  | x => match SourceOperands.scalar T x with
    | some (s,name) => [(.grounded (.string s),.expression [.symbol "scalar",.symbol name])]
    | none => []

/-- A proof may print a named domain binder using its bound index.
Keep distinct rigid symbols and compare both domains in the same scope.
Ill-formed domains are never identified by a pair of failed readings. -/
def sameKey (T : Motion.Theory) (a b : Key) : Bool :=
  if a.2 != b.2 then false
  else if a.1 == b.1 then true
  else
    match SourceOperands.typeOf T 0 [] a.1, SourceOperands.typeOf T 0 [] b.1 with
    | .ok x,.ok y => decide (x = y)
    | _,_ => false

def freshNames (T : Motion.Theory) (request : Atom) : List Key :=
  let names := (free request).foldl (fun seen k =>
    if (SourceOperands.nominal T k.1 k.2).isSome || seen.any (sameKey T k) then seen
    else k :: seen) ([] : List Key)
  names ++ (scalars T request).eraseDups

/-- Only object abstractions extend the range of written bound indices.
Caller slots shift the position of a rigid name, while leaving the
range of object indices unchanged. -/
def openUnder (T : Motion.Theory) (names : List Key) (caller : Nat)
    (visible : List (Option String)) : Atom → Decode Atom
  | v@(.expression [.expression [.symbol "Free",t],name]) => do
    unless (SourceOperands.freeText name).isSome do throw "malformed rigid name"
    if (SourceOperands.nominal T t name).isSome then return v
    let some n := names.findIdx? (sameKey T (t,name)) | throw "the proof introduced a new rigid object"
    return .symbol s!"^{visible.length+caller+n}"
  | .expression [.symbol hd,body] => do
    let more := match SourceOperands.binder hd with
      | .ok name => name :: visible
      | .error _ => visible
    return .expression [.symbol hd,← openUnder T names caller more body]
  | .expression xs => do
    let ys ← xs.mapM (openUnder T names caller visible)
    return .expression (SourceOperands.orderedWire T visible xs ys)
  | .symbol x => do
    if x.startsWith "^" then
      if let some i := (x.drop 1).toString.toNat? then
        unless i < visible.length do throw "index escapes the displayed scope"
    return .symbol x
  | x => pure x

def openAt (T : Motion.Theory) (names : List Key) (visible : List (Option String)) : Atom → Decode Atom :=
  openUnder T names 0 visible

def opened (T : Motion.Theory) (names : List Key) (depth : Nat) (a : Atom) : Decode Atom :=
  openAt T names (List.replicate depth none) a

variable (P : Program)

structure Parameters where
  size : Nat
  context : Context size
  names : List (Option String)

def parameters : List Key → Decode Parameters
  | [] => pure ⟨0,.nil,[]⟩
  | (t,x) :: rest => do
    let p ← parameters rest
    let a ← SourceOperands.typeOf P.root p.size p.names (← opened P.root rest 0 t)
    let tag := match x with
      | .expression [.symbol "scalar",.symbol name] => some name
      | _ => none
    return ⟨p.size+1,p.context.snoc a,tag :: p.names⟩

def query (env : Parameters) (types x op y : Atom) : Decode (Motion.Query P.root) := do
  let (a,b) ← SourceOperands.endsAt P.root env.size env.names types x y
  let (_,u) ← endpoint P.root env.context env.names a x
  let (_,v) ← endpoint P.root env.context env.names b y
  let goal ← match op with
    | .symbol "~>" => pure (Motion.Goal.step u v)
    | .symbol "~>*" => pure (.path u v)
    | .symbol "=" => do
      unless a = b do throw "a conversion changes the result sort"
      pure (.equation a u.value v.value)
    | _ => throw "unknown movement relation"
  return ⟨env.size,env.context,[],goal⟩

def fact (env : Parameters) (name : String) (types values : Atom) : Decode P.Claim := do
  let .expression (.symbol "sorts" :: sorts) := types | throw "expected fact sorts"
  let .expression (.symbol "tuple" :: fields) := values | throw "expected fact fields"
  unless fields.length = sorts.length do throw "a relation fact has the wrong arity"
  let arguments ← (sorts.zip fields).mapM fun (sort,v) => do
    let a ← SourceOperands.typeOf P.root env.size env.names sort
    endpoint P.root env.context env.names a v
  let some c := readCall P.root.entry P.root.judgments (n := env.size) (fun _ => none)
      ⟨name,arguments.map Prod.fst⟩ | throw s!"unknown judgment or ill-typed tuple at {name}"
  let head := (P.root.judgments.get c.index).header
  unless head.observation == .ordinary do throw "a computed predicate cannot receive a fact"
  unless forward c.values = arguments.map (·.2.value) do throw "changed fields of a fact"
  SourceOperands.form P.root ⟨env.size,env.context,[],.judgment c⟩

def row (env : Parameters) (name : String) (ty tuple : Atom) : Decode (Atom × P.Claim) := do
  return (.expression [.symbol "fact",.grounded (.string name),ty,tuple],← fact P env name ty tuple)

def isTable : Atom → Bool
  | .expression (.symbol "relation-table" :: _) => true
  | _ => false

/-- A rigid object at a named sort is a declared nominal of the family.
An object with an open, dependent sort still needs a caller telescope.
Closed tables additionally authorize conversions of their fixed rows. -/
def closedOperand : Atom → Bool
  | .expression [.expression [.symbol "Free",s],x] =>
      (SourceOperands.freeText s).isSome && (SourceOperands.freeText x).isSome
  | .expression (_ :: xs) => xs.all closedOperand
  | .symbol _ => true
  | _ => false

def installedProvider : Atom → Bool
  | .expression (.symbol "relation-table" :: _ :: _ :: rows) => rows.all closedOperand
  | _ => true

/-- A table supplied at the call site must agree field for field with
any table installed at that exact service key. Different specializations
of a dependent relation have different keys. -/
def registered (table : Atom) : Decode Bool := do
  let .expression (.symbol "relation-table" :: .grounded (.string name) ::
      .expression (.symbol "sorts" :: sorts) :: _) := table | throw "malformed relation table"
  let ts ← sorts.mapM (SourceOperands.typeOf P.root 0 [])
  let key := (name,some ts)
  let some active := P.services.find? (·.key == key) | return false
  unless active = (← SourceInstallation.service P.root table) do
    throw s!"table and installed provider disagree at {name}"
  return true

def validateTables (tables : List Atom) : Decode Unit := do
  let mut seen := []
  for table in tables do
    let .expression (.symbol "relation-table" :: .grounded (.string name) ::
        .expression (.symbol "sorts" :: sorts) :: _) := table | throw "malformed relation table"
    let ts ← sorts.mapM (SourceOperands.typeOf P.root 0 [])
    let fixed ← registered P table
    match P.root.judgments.filter (·.header.name == name) with
    | [sig] => unless Service.compatible sig ts do throw s!"incompatible table key for {name}"
    | [] => unless fixed do throw s!"unknown provider {name}"
    | _ => throw s!"ambiguous signature for {name}"
    let key := (name,some ts)
    if seen.contains key then throw s!"more than one source for {name} at this signature"
    seen := key :: seen
  for s in P.services do
    if let .table .. := s.types then
      unless seen.contains s.key do throw s!"missing table for {s.name}"

def relation (env : Parameters) (table : Atom) : Decode (List (Atom × P.Claim)) := do
  let .expression (.symbol "relation-table" :: .grounded (.string head) :: types :: items) := table
    | throw "expected an explicit table of facts"
  let fixed ← registered P table
  let mut facts := #[]
  for item in items do
    match row P env head types item with
    | .ok pair => facts := facts.push pair
    | .error msg =>
      -- A closed row is typed at its installed sort vector. Until
      -- converted to an actual dependent call it confers no hypothesis.
      unless fixed do throw msg
  return facts.toList

abbrev Basis := List (Atom × P.Claim)

end Mettapedia.GSLT.Compilation.Correctness.ProviderTables
