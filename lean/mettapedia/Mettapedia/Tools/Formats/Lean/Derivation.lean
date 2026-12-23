module

public import Mettapedia.Validation.Lean.ProjectionGraph
public import Mettapedia.Tools.Formats.Lean.ArenaNDJSON

/-!
# Packets of proof steps

The evidence for one declaration of an export is one line of JSON: the name of the declaration, its number
of universe parameters, and the graphs of its proofs. A step is an array that starts with the name of its
rule. Premises are addresses in the same graph, numbered from zero.

`CitedConstant` numbers the declarations without universe parameters, starting at one; inductive blocks and
quotients do not count. `ConstEq` uses a name and two explicit universe instantiations. `DefEq` identifies a
declaration and its local equation, both numbered from zero.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.Lean.Derivation

open Lean4Lean
open Mettapedia.Validation.Lean.DerivationReplay (Evidence)
open Mettapedia.Validation.Lean.ProjectionReplay (Step)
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

/-- The largest value of a power or a shift that the replay computes, in bits. Lean's kernel computes
no power with an exponent above `2 ^ 24`. The other operations need no bound: their values are no
longer than their operands together, and those are written out. -/
def maxValueBits : Nat := 2 ^ 30

/-- May the value of the operation have more than `maxValueBits` bits? -/
def tooLarge (op : String) (operands : List Nat) : Bool :=
  match op, operands with
  | "pow", [m, n] => m > 1 && (m.log2 + 1) * n > maxValueBits
  | "shiftLeft", [m, n] => m > 0 && m.log2 + 1 + n > maxValueBits
  | _, _ => false

/-- A step. Beside the rules of the core calculus there are

* weakenings, lines of earlier graphs, and functions at all of their arguments. Their first number counts
  the innermost entries that are removed from the scope before the step, the line or the function is read.
  An earlier line is named by its graph and its place there; a function at `n` arguments lists its `n`
  domains, its body and the arguments;
* projections. A field lists the formation of its structure at the type former's declared sort and its
  receiver, then, when the structure may be a proposition, a proof of propositionality for each field the
  rest of the constructor's type depends on, in walk order, then the sort of the field's type. The
  constructor's type is walked literally, so the earlier proofs determine how many addresses are consumed.
  A projection of a constructor application lists its own typing and the field's, then one typing for each
  argument of the constructor, parameters first;
* literals: their typing, their expansion by one constructor, and the operations of the kernel's arithmetic
  on them, whose values the replay computes. Natural numbers are decimal strings and texts JSON strings. -/
private def stepOf (constants : Array Lean.Name) (size : Nat) (item : JVal) : Except String Step := do
  match (← expectArr item).toList with
  | [.str "Var", .nat i] => return .core (.var i)
  | [.str "SortEq", a, b] => return .core (.sortEq (← levelOf size a) (← levelOf size b))
  | [.str "CitedConstant", .nat (i+1)] =>
    let some name := constants[i]? | throw "constant outside admitted prefix"
    return .core (.const name [] [])
  | [.str "ConstEq", .arr parts, .arr ls, .arr ms] =>
    return .core (.const (← nameOf parts) (← ls.toList.mapM (levelOf size)) (← ms.toList.mapM (levelOf size)))
  | [.str "DefEq", .nat i, .nat j, .arr ls] =>
    return .core (.defeq i j (← ls.toList.mapM (levelOf size)))
  | [.str "Symm", .nat i] => return .core (.symm i)
  | [.str "Trans", .nat i, .nat j] => return .core (.trans i j)
  | [.str "App", .nat i, .nat j] => return .core (.app i j)
  | [.str "Lam", .nat i, .nat j] => return .core (.lam i j)
  | [.str "Pi", .nat i, .nat j] => return .core (.pi i j)
  | [.str "Conv", .nat i, .nat j] => return .core (.conv i j)
  | [.str "Beta", .nat i, .nat j] => return .core (.beta i j)
  | [.str "Eta", .nat i] => return .core (.eta i)
  | [.str "ProofIrrel", .nat i, .nat j, .nat k] => return .core (.proofIrrel i j k)
  | [.str "Weak", .nat k, .nat j] => return .core (.weak k j)
  | [.str "Earlier", .nat k, .nat g, .nat j] => return .earlier k g j
  | .str "Betas" :: .nat k :: refs =>
    let refs ← refs.mapM expectNat
    let n := refs.length / 2
    let body :: args := refs.drop n | throw "a function without a body"
    unless args.length == n && n > 0 do throw "a function needs one argument for each domain"
    return .core (.betas k (refs.take n) body args)
  | .str "ProjEq" :: .nat idx :: .nat t :: .nat e :: refs =>
    return .field idx t e (← refs.mapM expectNat)
  | .str "ProjBeta" :: .nat p :: .nat v :: args => return .project p v (← args.mapM expectNat)
  | [.str "StructEta", .nat a, .nat b] => return .expand a b
  | [.str "NatLit", .str n] => return .natLit (← natOfDecimal n)
  | [.str "StrLit", .str s] => return .strLit s
  | [.str "NatExpand", .str n] => return .natExpand (← natOfDecimal n)
  | [.str "StrExpand", .str s] => return .strExpand s
  | .str "NatOp" :: .str op :: args@(_ :: _) =>
    let (operands, family) := match args.reverse with
      | .nat f :: rest => (rest.reverse, some f)
      | _ => (args, none)
    let operands ← operands.mapM fun
      | .str d => natOfDecimal d
      | _ => throw "expected a decimal natural number"
    if tooLarge op operands then throw s!"the value of {op} may have more than {maxValueBits} bits"
    return .natOp op operands family
  | [.str "Family", .str kind, .obj roles] => return .family kind none (← rolesOf roles)
  | [.str "Family", .str kind, .arr parts, .obj roles] =>
    return .family kind (some (← nameOf parts)) (← rolesOf roles)
  | _ => throw "unknown application or wrong number of operands"

/-- Read the packet of the declaration `name` with `levels` universe parameters. `constants` are the earlier
declarations without any. A theorem has a Prop-formation proof as well as a typing proof. Definitions use
only the typing proof. The proofs of its `let`s come last. -/
def decode (constants : Array Lean.Name) (name : Lean.Name) (levels : Nat) (isAxiom : Bool) (line : String) :
    Except String (Evidence Step) := do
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
  let read := stepOf constants bytes.size
  let lets ← match rest with
    | [] => pure #[]
    | [.arr obs] => obs.mapM fun item => do (← expectArr item).mapM read
    | _ => throw "unexpected evidence after declaration"
  match isAxiom, formation.toList with
  | true, [.str "axiom",l] =>
    return ⟨#[],← proof.mapM read,lets,some (← levelOf bytes.size l)⟩
  | true, _ => throw "expected a universe level for axiom formation"
  | _, _ => return ⟨← formation.mapM read,← proof.mapM read,lets,none⟩

namespace Controls

/-- The operation and references a packet item decodes to (`none`: refused). -/
def readBack (item : JVal) : Option (String × List Nat) :=
  match stepOf #[] 0 item with
  | .ok (.field idx t e refs) => some ("ProjEq", idx :: t :: e :: refs)
  | .ok (.project p v args) => some ("ProjBeta", p :: v :: args)
  | .ok (.expand a b) => some ("StructEta", [a, b])
  | .ok (.core (.weak k j)) => some ("Weak", [k, j])
  | .ok (.earlier k g j) => some ("Earlier", [k, g, j])
  | .ok (.core (.betas k ds b as)) => some ("Betas", k :: ds ++ [b] ++ as)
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

/-- A weakening keeps the number of entries and its step, in this order. -/
theorem weak_refs :
    readBack (.arr #[.str "Weak", .nat 2, .nat 7]) = some ("Weak", [2, 7]) := by decide +kernel

theorem weak_truncated_refused : readBack (.arr #[.str "Weak", .nat 7]) = none := by decide +kernel

theorem weak_extra_refused :
    readBack (.arr #[.str "Weak", .nat 2, .nat 7, .nat 8]) = none := by decide +kernel

/-- A function at two arguments keeps the order of its parts. The number of references must be odd,
and at least three. -/
theorem betas_refs :
    let read (refs : List Nat) := readBack (.arr (#[.str "Betas", .nat 9] ++ (refs.map .nat).toArray))
    read [1, 2, 3, 4, 5] = some ("Betas", [9, 1, 2, 3, 4, 5]) ∧
    read [1, 2, 3] = some ("Betas", [9, 1, 2, 3]) ∧
    read [1, 2, 3, 4] = none ∧ read [1] = none ∧ read [] = none := by decide +kernel

/-- An earlier line is named by three numbers. -/
theorem earlier_refs :
    readBack (.arr #[.str "Earlier", .nat 2, .nat 7, .nat 8]) = some ("Earlier", [2, 7, 8]) ∧
    readBack (.arr #[.str "Earlier", .nat 7, .nat 8]) = none := by decide +kernel

/-- The literal step a packet item decodes to, as its operation, numbers and
string (`none`: refused or not a literal step). -/
def readLiteral (item : JVal) : Option (String × List Nat × String) :=
  match stepOf #[] 0 item with
  | .ok (.natLit n) => some ("NatLit", [n], "")
  | .ok (.strLit s) => some ("StrLit", [], s)
  | .ok (.natExpand n) => some ("NatExpand", [n], "")
  | .ok (.strExpand s) => some ("StrExpand", [], s)
  | .ok (.natOp op args none) => some ("NatOp", args, op)
  | _ => none

/-- An operation as decoded: its name, operands and family node. -/
def readOperation (item : JVal) : Option (String × List Nat × Option Nat) :=
  match stepOf #[] 0 item with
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
  match stepOf #[] 0 item with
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

/-- A power or a shift whose value is too large is refused before it is computed. The size counts, not
the exponent. -/
theorem natOp_large :
    let op (name base exponent : String) :=
      (readOperation (.arr #[.str "NatOp", .str name, .str base, .str exponent])).isSome
    op "pow" "2" "16777216" = true ∧ op "pow" "2" "100000000000" = false ∧
    op "pow" "1" "100000000000" = true ∧ op "pow" "100000000000" "1" = true ∧
    op "shiftLeft" "1" "16777216" = true ∧ op "shiftLeft" "1" "100000000000" = false ∧
    op "shiftLeft" "0" "100000000000" = true ∧ op "shiftRight" "1" "100000000000" = true := by
  decide +kernel

/-- An operation without operands is refused. -/
theorem natOp_bare_refused : readLiteral (.arr #[.str "NatOp", .str "add"]) = none := by
  decide +kernel

end Controls

end Mettapedia.Tools.Formats.Lean.Derivation
