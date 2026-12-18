module

public import Mettapedia.Validation.Lean.DerivationReplay
public import Mettapedia.Validation.Lean.ProjectionReplay

/-!
# Ordered equality applications from a LeanLogic proof

One record per declaration. CitedConstant numbers the monomorphic
part of the prefix starting at one. ConstEq uses a name and two explicit
universe instantiations. DefEq identifies a declaration and its local
equation, both numbered from zero. Premise indices are local to one graph.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.Lean.Derivation

open Lean4Lean
open Mettapedia.Validation.Lean
open Mettapedia.Validation.Lean.DerivationReplay
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON

private def nameOf (parts : Array JVal) : Except String Lean.Name :=
  parts.foldlM (init := Lean.Name.anonymous) fun n p =>
    match p with
    | .str s => pure (.str n s)
    | .nat i => pure (.num n i)
    | _ => throw "invalid name component"

private def levelOf : Nat → JVal → Except String VLevel
  | 0, _ => .error "level nesting exceeds record size"
  | n+1, .arr parts => do
    match parts.toList with
    | [.str "zero"] => return .zero
    | [.str "param", .nat i] => return .param i
    | [.str "succ", m] => return .succ (← levelOf n m)
    | [.str "max", a, b] => return .max (← levelOf n a) (← levelOf n b)
    | [.str "imax", a, b] => return .imax (← levelOf n a) (← levelOf n b)
    | _ => throw "invalid universe constructor"
  | _, _ => .error "expected a universe expression"

def stepOf (constants : Array Lean.Name) (size : Nat) (item : JVal) : Except String Step := do
  match (← expectArr item).toList with
  | [.str "Var", .nat i] => return .var i
  | [.str "SortEq", a, b] => return .sortEq (← levelOf size a) (← levelOf size b)
  | [.str "CitedConstant", .nat (i+1)] =>
    let some name := constants[i]? | throw "constant outside admitted prefix"
    return .const name [] []
  | [.str "ConstEq", .arr parts, .arr ls, .arr ms] =>
    return .const (← nameOf parts) (← ls.toList.mapM (levelOf size)) (← ms.toList.mapM (levelOf size))
  | [.str "DefEq", .nat i, .nat j, .arr ls] =>
    return .defeq i j (← ls.toList.mapM (levelOf size))
  | [.str "Symm", .nat i] => return .symm i
  | [.str "Trans", .nat i, .nat j] => return .trans i j
  | [.str "App", .nat i, .nat j] => return .app i j
  | [.str "Lam", .nat i, .nat j] => return .lam i j
  | [.str "Pi", .nat i, .nat j] => return .pi i j
  | [.str "Conv", .nat i, .nat j] => return .conv i j
  | [.str "Beta", .nat i, .nat j] => return .beta i j
  | [.str "Eta", .nat i] => return .eta i
  | [.str "ProofIrrel", .nat i, .nat j, .nat k] => return .proofIrrel i j k
  | _ => throw "unknown application or wrong number of operands"

/-- A theorem has a Prop-formation proof as well as a typing proof.
Definitions use only the typing proof. Local annotation proofs come
in the order of the independent let traversal. -/
structure Evidence (Node : Type) where
  formation : Array Node
  value : Array Node
  lets : Array (Array Node)
  axiomLevel? : Option VLevel

def readPacket {Node : Type} (readNode : Nat → JVal → Except String Node)
    (name : Lean.Name) (levels : Nat) (isAxiom : Bool) (line : String) :
    Except String (Evidence Node) := do
  let bytes := line.toUTF8
  let value ← parseLineJSON bytes 0 bytes.size
  let fields := (← expectArr value).toList
  if let [.str "decline",.nat _,.nat n,.str why] := fields then
    match why with
    | "work-limit" => throw s!"line {n}: work allowance exhausted"
    | "formation" => throw s!"line {n}: no typing evidence that the theorem type is in Prop"
    | "annotation" => throw s!"line {n}: no typing evidence for a let annotation"
    | _ => throw s!"line {n}: no typing evidence for the declared value"
  let .arr parts :: .nat u :: .arr formation :: .arr proof :: rest := fields
    | throw "expected a declaration and its proof graphs"
  unless (← nameOf parts) == name && u == levels do
    throw "declaration name or universe arity disagrees with export"
  let read := readNode bytes.size
  let lets ← match rest with
    | [] => pure #[]
    | [.arr obs] => obs.mapM fun item => do (← expectArr item).mapM read
    | _ => throw "unexpected evidence after declaration"
  match isAxiom, formation.toList with
  | true, [.str "axiom",l] =>
    return ⟨#[],← proof.mapM read,lets,some (← levelOf bytes.size l)⟩
  | true, _ => throw "expected a universe level for axiom formation"
  | _, _ => return ⟨← formation.mapM read,← proof.mapM read,lets,none⟩

def decode (constants : Array Lean.Name) (expected : ArenaDecl) (line : String) :
    Except String (Evidence Step) :=
  readPacket (stepOf constants) expected.name expected.levelParams.length
    (expected matches .axm _) line

/-- A field step lists the formation of its structure at the type former's
declared sort and its receiver, then, when the structure may be a proposition,
a proof of propositionality for each field the rest of the constructor's type
depends on, in walk order, then the sort of the field's type. The constructor's
type is walked literally, so the earlier proofs determine how many addresses
are consumed. A projection of a constructor application lists the
projection's typing and the field's typing, then one typing per constructor
argument, parameters first. -/
private def projectedStep (constants : Array Lean.Name) (size : Nat) (item : JVal) :
    Except String ProjectionReplay.Step := do
  match (← expectArr item).toList with
  | .str "ProjEq" :: .nat idx :: .nat t :: .nat e :: refs =>
    return .field idx t e (← refs.mapM expectNat)
  | .str "ProjBeta" :: .nat p :: .nat v :: args => return .project p v (← args.mapM expectNat)
  | [.str "StructEta", .nat a, .nat b] => return .expand a b
  | _ => return .core (← stepOf constants size item)

def decodeProjected {mode : ArenaProjNDJSON.LitMode} (constants : Array Lean.Name)
    (expected : ArenaProjNDJSON.ArenaProjDeclM mode)
    (line : String) : Except String (Evidence ProjectionReplay.Step) :=
  readPacket (projectedStep constants) expected.name expected.levelParams.length
    (expected matches .axm _) line

/-- The decimal digits `bytes` after the value `acc` (ASCII `0`-`9` only). -/
private def decimalDigits : List UInt8 → Nat → Except String Nat
  | [], acc => .ok acc
  | b :: bs, acc =>
    if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then decimalDigits bs (10 * acc + (b.toNat - 48))
    else .error "expected a decimal natural number"

/-- A natural number written in decimal, of any length; leading zeros are read as
the same number. -/
def natOfDecimal (s : String) : Except String Nat :=
  match s.toUTF8.data.toList with
  | [] => .error "expected a decimal natural number"
  | bytes => decimalDigits bytes 0

/-- The roles of a family node: each key once, each value a node address. -/
private def rolesOf (fields : Array (String × JVal)) : Except String (List (String × Nat)) := do
  let roles ← fields.toList.mapM fun (k, v) => do return (k, ← expectNat v)
  let keys := roles.map (·.1)
  unless keys.eraseDups.length == keys.length do throw "a family names a role twice"
  return roles

/-- The compact vocabulary adds closed literal steps: a literal's typing, its
one-constructor expansion, and an operation of the kernel's literal arithmetic on
literal operands, whose value the replay computes. Naturals are decimal strings and
strings are JSON strings. -/
private def compactStep (constants : Array Lean.Name) (size : Nat) (item : JVal) :
    Except String ProjectionReplay.Step := do
  match (← expectArr item).toList with
  | [.str "NatLit", .str n] => return .natLit (← natOfDecimal n)
  | [.str "StrLit", .str s] => return .strLit s
  | [.str "NatExpand", .str n] => return .natExpand (← natOfDecimal n)
  | [.str "StrExpand", .str s] => return .strExpand s
  | .str "NatOp" :: .str op :: args@(_ :: _) =>
    let (operands, family) := match args.reverse with
      | .nat f :: rest => (rest.reverse, some f)
      | _ => (args, none)
    return .natOp op (← operands.mapM fun a => do
      match a with
      | .str d => natOfDecimal d
      | _ => throw "expected a decimal natural number") family
  | [.str "Family", .str kind, .obj roles] => return .family kind none (← rolesOf roles)
  | [.str "Family", .str kind, .arr parts, .obj roles] =>
    return .family kind (some (← nameOf parts)) (← rolesOf roles)
  | _ => projectedStep constants size item

def decodeCompact {mode : ArenaProjNDJSON.LitMode} (constants : Array Lean.Name)
    (expected : ArenaProjNDJSON.ArenaProjDeclM mode)
    (line : String) : Except String (Evidence ProjectionReplay.Step) :=
  readPacket (compactStep constants) expected.name expected.levelParams.length
    (expected matches .axm _) line

namespace Controls

/-- The operation and references a packet item decodes to (`none`: refused). -/
def readBack (item : JVal) : Option (String × List Nat) :=
  match projectedStep #[] 0 item with
  | .ok (.field idx t e refs) => some ("ProjEq", idx :: t :: e :: refs)
  | .ok (.project p v args) => some ("ProjBeta", p :: v :: args)
  | .ok (.expand a b) => some ("StructEta", [a, b])
  | .ok (.core _) => some ("core", [])
  | .ok _ => none
  | .error _ => none

/-- A projection lists its structure type's and receiver's proofs, then its other proofs. -/
theorem projEq_refs :
    readBack (.arr #[.str "ProjEq", .nat 0, .nat 7, .nat 8, .nat 1, .nat 2]) =
      some ("ProjEq", [0, 7, 8, 1, 2]) := by decide +kernel

/-- A projection of a constructor application lists one typing per constructor argument. -/
theorem projBeta_args :
    readBack (.arr #[.str "ProjBeta", .nat 4, .nat 5, .nat 1, .nat 2, .nat 3]) =
      some ("ProjBeta", [4, 5, 1, 2, 3]) := by decide +kernel

/-- A non-numeric argument reference is refused. -/
theorem projBeta_bad_arg_refused :
    readBack (.arr #[.str "ProjBeta", .nat 4, .nat 5, .str "x"]) = none := by decide +kernel

/-- A projection of a constructor application without its field's typing is refused. -/
theorem projBeta_truncated_refused :
    readBack (.arr #[.str "ProjBeta", .nat 4]) = none := by decide +kernel

/-- Structure eta keeps its two proofs, and no more. -/
theorem structEta_refs :
    readBack (.arr #[.str "StructEta", .nat 3, .nat 4]) = some ("StructEta", [3, 4]) := by
  decide +kernel

theorem structEta_extra_refused :
    readBack (.arr #[.str "StructEta", .nat 3, .nat 4, .nat 5]) = none := by decide +kernel

/-- The literal step a compact packet item decodes to, as its operation, numbers and
string (`none`: refused or not a literal step). -/
def readLiteral (item : JVal) : Option (String × List Nat × String) :=
  match compactStep #[] 0 item with
  | .ok (.natLit n) => some ("NatLit", [n], "")
  | .ok (.strLit s) => some ("StrLit", [], s)
  | .ok (.natExpand n) => some ("NatExpand", [n], "")
  | .ok (.strExpand s) => some ("StrExpand", [], s)
  | .ok (.natOp op args none) => some ("NatOp", args, op)
  | _ => none

/-- An operation as decoded: its name, operands and family node. -/
def readOperation (item : JVal) : Option (String × List Nat × Option Nat) :=
  match compactStep #[] 0 item with
  | .ok (.natOp op args family) => some (op, args, family)
  | _ => none

/-- The components of a name, outermost first. -/
def nameParts : Lean.Name → List (String ⊕ Nat)
  | .anonymous => []
  | .str p s => nameParts p ++ [.inl s]
  | .num p n => nameParts p ++ [.inr n]

/-- A family node as decoded: its kind, its constant's components (none for a helper) and
its roles. -/
def readFamilyNode (item : JVal) :
    Option (String × Option (List (String ⊕ Nat)) × List (String × Nat)) :=
  match compactStep #[] 0 item with
  | .ok (.family kind name roles) => some (kind, name.map nameParts, roles)
  | _ => none

/-- A literal's value is a decimal string, of any length. -/
theorem natLit_decimal : readLiteral (.arr #[.str "NatLit", .str "1114112"]) =
    some ("NatLit", [1114112], "") := by decide +kernel

/-- Leading zeros are read as the same number. -/
theorem natLit_leading_zero : readLiteral (.arr #[.str "NatLit", .str "007"]) =
    some ("NatLit", [7], "") := by decide +kernel

/-- A JSON number is not the encoding of a literal's value. -/
theorem natLit_number_refused : readLiteral (.arr #[.str "NatLit", .nat 7]) = none := by
  decide +kernel

/-- A value that is not a decimal numeral is refused. -/
theorem natLit_sign_refused : readLiteral (.arr #[.str "NatLit", .str "-1"]) = none := by
  decide +kernel

/-- An operation carries its operands and no result. -/
theorem natOp_operands : readLiteral (.arr #[.str "NatOp", .str "add", .str "2", .str "3"]) =
    some ("NatOp", [2, 3], "add") := by decide +kernel

/-- A well-founded operation names its family node after its operands. -/
theorem natOp_family : readOperation (.arr #[.str "NatOp", .str "div", .str "10", .str "3",
    .nat 7]) = some ("div", [10, 3], some 7) := by decide +kernel

/-- A family node keeps its kind, its constant and its keyed roles. -/
theorem family_keyed : readFamilyNode (.arr #[.str "Family", .str "div",
    .arr #[.str "Nat", .str "div"], .obj #[("top", .nat 3), ("step", .nat 4)]]) =
    some ("div", some [.inl "Nat", .inl "div"], [("top", 3), ("step", 4)]) := by decide +kernel

/-- A role named twice is refused. -/
theorem family_duplicate_refused : readFamilyNode (.arr #[.str "Family", .str "cond",
    .obj #[("true", .nat 1), ("true", .nat 2)]]) = none := by decide +kernel

/-- A role whose value is not a node address is refused. -/
theorem family_role_string_refused : readFamilyNode (.arr #[.str "Family", .str "cond",
    .obj #[("true", .str "1")]]) = none := by decide +kernel

/-- A string literal keeps its characters, outside ASCII too. -/
theorem strLit_unicode : readLiteral (.arr #[.str "StrLit", .str "λ"]) =
    some ("StrLit", [], "λ") := by decide +kernel

/-- An operation without operands is refused. -/
theorem natOp_bare_refused : readLiteral (.arr #[.str "NatOp", .str "add"]) = none := by
  decide +kernel

end Controls

end Mettapedia.Tools.Formats.Lean.Derivation
