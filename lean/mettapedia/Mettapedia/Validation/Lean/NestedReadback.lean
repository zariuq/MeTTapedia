module

public import Mettapedia.Languages.Lean.Spec.NestedScan
public import Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
public import Mettapedia.Tools.Formats.Lean.KernelRead

/-!
# Reading a nested block from a Lean export

The declarations before the selected block provide its environment and
equations. Only the original family and constructor telescopes enter the
source block. The exported recursors, computation rules and counts are
retained separately for comparison after expansion and restoration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.NestedReadback

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
open Mettapedia.Tools.Formats.Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Lean4Lean

/-- Every field of the three kinds of installed record, in export order.
The order of rules within a recursor is part of the record. -/
def exported (b : ArenaInductBlock) : List ConstInfo :=
  (b.types.map fun t => ConstInfo.inductInfo t.name t.levelParams.length (ofV t.type)
    t.numParams t.numIndices t.numNested t.all t.ctors t.isRec t.isReflexive t.isUnsafe) ++
  (b.ctors.map fun c => ConstInfo.ctorInfo c.name c.levelParams.length (ofV c.type)
    c.induct c.cidx c.numParams c.numFields c.isUnsafe) ++
  (b.recs.map fun r => ConstInfo.recInfo r.name r.levelParams.length (ofV r.type)
    r.all r.numParams r.numIndices r.numMotives r.numMinors
    (r.rules.map fun q => ⟨q.ctor, q.nfields, ofV q.rhs⟩) r.k r.isUnsafe)

theorem exported_names (b : ArenaInductBlock) :
    (exported b).map ConstInfo.name = b.allExportedNames := by
  simp [exported, ArenaInductBlock.allExportedNames, List.map_map, Function.comp_def,
    ConstInfo.name]

local instance : BEq ConstInfo := ⟨Check.ConstInfo.eqB⟩

local instance : LawfulBEq ConstInfo where
  eq_of_beq := Check.ConstInfo.eqB_iff.mp
  rfl := Check.ConstInfo.eqB_iff.mpr rfl

/-- The order of the arrays in a packet may vary. Every complete record
must occur with its multiplicity. In particular `all`, `ctors` and the
computation rules within a record remain ordered. -/
def agrees (b : ArenaInductBlock) (d : InductDecl) : Bool :=
  let lps := b.headType.levelParams
  !hasDuplicateNames lps &&
    b.types.all (fun t => (Block.typeInfos d false).any (exportTypeMatches lps t)) &&
    b.ctors.all (fun c => (specCtorInfos d false).any (exportCtorMatches lps c)) &&
    b.recs.all (fun r => (specRecInfos d false).any (exportRecMatches lps d.largeElim r)) &&
    (exported b).isPerm (Block.blockInfos d false)

theorem agrees_perm {b : ArenaInductBlock} {d : InductDecl} (h : agrees b d = true) :
    (exported b).Perm (Block.blockInfos d false) :=
  List.isPerm_iff.mp (Bool.and_eq_true_iff.mp h).2

/-- Read the values attached to a telescope of names, in declaration order. -/
def inOrder {α : Type} (rows : List (Lean.Name × α)) :
    List Lean.Name → Option (List (Lean.Name × α))
  | [] => some []
  | n :: ns =>
    match rows.lookup n, inOrder rows ns with
    | some a, some rest => some ((n, a) :: rest)
    | _, _ => none

theorem inOrder_names {α : Type} {rows out : List (Lean.Name × α)} {names : List Lean.Name}
    (h : inOrder rows names = some out) : out.map Prod.fst = names := by
  induction names generalizing out with
  | nil => simp [inOrder] at h; simp [← h]
  | cons n ns ih =>
    cases found : rows.lookup n <;> cases tail : inOrder rows ns <;>
      simp [inOrder, found, tail] at h
    subst out
    simp [ih tail]

/-- Recover the mutual declaration from the common `all` list and each
member's list of constructor names. A missing, repeated or orphaned name
cannot silently change the generated minor premises. -/
def declaredSource (b : ArenaInductBlock) : Except String ArenaInductSource := do
  let src := b.source
  let names := b.headType.all
  unless names.isPerm (src.types.map Prod.fst) &&
      b.types.all (fun t => Check.namesEqB t.all names) do
    throw "inconsistent mutual family order"
  let some types := inOrder src.types names | throw "missing family"
  let some groups := inOrder (b.types.map fun t => (t.name, t.ctors)) names
    | throw "missing constructor list"
  let listed := groups.flatMap fun (owner, cs) => cs.map fun c => (c, owner)
  let ids := listed.map Prod.fst
  if hasDuplicateNames ids then throw "constructor listed more than once"
  for (c, _, _) in src.ctors do
    unless ids.contains c do throw s!"unlisted constructor {c}"
  let some ctors := inOrder src.ctors ids | throw "missing listed constructor"
  unless ctors.map (fun c => (c.1, c.2.1)) == listed do
    throw "constructor names a different family"
  return { src with types, ctors }

/-- A member of a mutual declaration sees the other members' declared
types. This environment is used only while inferring the field levels. -/
def signatures (E : Env) (src : ArenaInductSource) : Env :=
  src.types.foldl (fun env t =>
    let ni := (peelAllV t.2).1.length - src.numParams
    let names := (src.ctors.filter (·.2.1 == t.1)).map (·.1)
    env.extend (.inductInfo t.1 src.levelParams.length (ofV t.2)
      src.numParams ni 0 (src.types.map (·.1)) names false false false)) E

/-- Classify recursive fields relative to the whole mutual block, in the
same coordinates as the kernel declaration reader. -/
def classify (names : List Lean.Name) (np : Nat) (t : InductiveType) :
    InductiveType :=
  { t with ctors := t.ctors.map fun c =>
    { c with fields := c.fields.map fun f =>
      let ty := Expr.consumeTypeAnnotations f.dom
      { f with type := ty, kind := KernelRead.fieldKind names np ty } } }

/-- The existing single-family elaborator supplies field levels and verifies
constructor result spines. No generated record is an input to this operation. -/
def source (E : Env) (eqL : List Equation) (fuel : Nat) (src : ArenaInductSource) :
    Except String InductDecl := do
  let names := src.types.map (·.1)
  unless src.ctors.all (fun c => names.contains c.2.1) do
    throw "constructor with no owner in the block"
  let localEnv := signatures E src
  let members ← src.types.mapM fun t => do
    let part := { src with types := [t], ctors := src.ctors.filter (·.2.1 == t.1) }
    match elaborateInductBlock5a localEnv eqL fuel part with
    | .declined reason => throw reason
    | .ok v =>
      let d := InductDecl.ofV v
      let [member] := d.types | throw s!"expected one family for {t.1}"
      pure (d.params, classify names src.numParams member)
  let (params, _) :: _ := members | throw "empty declaration"
  pure ⟨src.levelParams.length, params, members.map (·.2)⟩

/-- The source is selected by an actual nested parameter in a field. In
particular, changing a reported auxiliary count cannot select a different block. -/
def nestedField (E : Env) (src : InductDecl) (fuel : Nat := 160) : Except String Bool :=
  let ts := (src.types.map (Nested.sourceRow src)).flatMap Nested.Row.ctors
  match Nested.scan E src fuel ts {} with
  | .error e => .error s!"could not scan source telescopes ({repr e})"
  | .ok q => .ok (!q.requests.isEmpty)

structure Input where
  E : Env
  eqL : List Equation
  prior : List InductDecl
  src : InductDecl
  block : ArenaInductBlock
  remaining : List ArenaDecl

def Input.primaryName (i : Input) : Lean.Name := i.src.typeName 0

def Input.records (i : Input) : List ConstInfo := exported i.block

def Input.theorems (i : Input) : List ArenaTheorem :=
  i.remaining.filterMap fun | .thm t => some t | _ => none

/-- Check every preceding declaration in a sealed environment. The selected
block and the suffix are not installed. -/
def seek (fuel : Nat) (choose : Env → InductDecl → Except String Bool)
    (E : Env) (eqL : List Equation) (prior : List InductDecl) :
    List ArenaDecl → Except String Input
  | [] => .error "no selected inductive block"
  | .induct b :: tail => do
    let d ← source E eqL fuel (← declaredSource b)
    if ← choose E d then return ⟨E, eqL, prior.reverse, d, b, tail⟩
    unless agrees b d do throw s!"prior records disagree for {b.primaryName}"
    unless Block.parametersB d do throw s!"parameters are not written in the type of {b.primaryName}"
    let decl := Check.Decl.inductDecl false d
    match Check.verdict true .strictNeverZero { allowedAxioms := some [] } E eqL [] fuel decl with
    | .ok () => seek fuel choose (decl.env E) (eqL ++ Block.blockEqns d false) (d :: prior) tail
    | .no => throw s!"could not check prior family {b.primaryName}"
    | .out => throw s!"out of fuel checking {b.primaryName}"
  | d :: _ => .error s!"expected an inductive prefix before {d.name}"

def readWhere (bytes : ByteArray) (fuel : Nat)
    (choose : Env → InductDecl → Except String Bool) : Except String Input :=
  match decodeBytes bytes with
  | .ok env => seek fuel choose Env.empty [] [] env.decls
  | .declined msg => .error s!"unsupported export ({msg})"
  | .rejected msg => .error s!"invalid export ({msg})"

def read (bytes : ByteArray) (fuel : Nat := 160) : Except String Input :=
  readWhere bytes fuel fun E src => nestedField E src fuel

def readFile (path : System.FilePath) (fuel : Nat := 160) : IO Input := do
  IO.ofExcept (read (← IO.FS.readBinFile path) fuel)

end Mettapedia.Validation.Lean.NestedReadback
