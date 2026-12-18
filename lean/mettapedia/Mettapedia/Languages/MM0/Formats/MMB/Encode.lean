module

public import Mettapedia.Languages.MM0.Formats.MMB.Decode

/-!
# MMB version 1 encoding

Statements are in declaration order. The first occurrence of a theorem
or term determines its numeric identifier. Tables and statement streams
have different orders. Keep the two separate until the file offsets are
known. The optional debugging index carries no proof information.

See [the MMB format](https://github.com/digama0/mm0/blob/0d414c0/mm0-c/mmb.md).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.Encode

open Mettapedia.Languages.MM0.Kernel (SortInfo)

/-- Least significant byte first. Callers check that the field fits. -/
def le : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, x => x.toUInt8 :: le n (x / 256)

/-- The high two bits of a command select the width of its operand. -/
def command (op data : Nat) : List UInt8 :=
  if data = 0 then [op.toUInt8]
  else if data < 256 then (op + 64).toUInt8 :: le 1 data
  else if data < 65536 then (op + 128).toUInt8 :: le 2 data
  else (op + 192).toUInt8 :: le 4 data

def proofOp : ProofCmd → Nat × Nat
  | .term n => (0x10, n)
  | .termSave n => (0x11, n)
  | .ref n => (0x12, n)
  | .dummy n => (0x13, n)
  | .thm n => (0x14, n)
  | .thmSave n => (0x15, n)
  | .hyp => (0x16, 0)
  | .conv => (0x17, 0)
  | .refl => (0x18, 0)
  | .symm => (0x19, 0)
  | .cong => (0x1A, 0)
  | .unfold => (0x1B, 0)
  | .convCut => (0x1C, 0)
  | .convSave => (0x1E, 0)
  | .save => (0x1F, 0)

def unifyOp : UnifyCmd → Nat × Nat
  | .term n => (0x30, n)
  | .termSave n => (0x31, n)
  | .ref n => (0x32, n)
  | .dummy n => (0x33, n)
  | .hyp => (0x36, 0)

def stream {α : Type} (op : α → Nat × Nat) (cs : List α) : List UInt8 :=
  cs.flatMap (fun c => command (op c).1 (op c).2) ++ [0]

def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

def checkedStream {α : Type} (op : α → Nat × Nat) (cs : List α) : Except String ByteArray := do
  unless cs.all (fun c => decide ((op c).2 < 2 ^ 32)) do throw "MMB command operand overflow"
  return bytes (stream op cs)

def sortByte (s : SortInfo) : UInt8 :=
  (if s.pure then 1 else 0) + (if s.strict then 2 else 0) +
  (if s.provable then 4 else 0) + (if s.free then 8 else 0)

def descriptor (a : ExprType) : Except String ByteArray := do
  unless a.sort < 128 && a.deps ⊆ Finset.range 55 do throw "MMB sort or dependency overflow"
  let mut word := a.sort * 2^56 + (if a.bound then 2^63 else 0)
  for i in [:55] do
    if i ∈ a.deps then word := word + 2^i
  return bytes (le 8 word)

def aligned (b : ByteArray) : ByteArray := Id.run do
  let mut out := b
  for _ in [:((8 - b.size % 8) % 8)] do out := out.push 0
  return out

/-- A proof statement's length counts its own command. -/
def statement (kind : StatementKind) (isLocal hasProof : Bool) (cs : List ProofCmd) :
    Except String ByteArray := do
  let op : Nat ← match kind with
    | .sort => if isLocal then throw "local sort" else pure 4
    | .term =>
      if isLocal && !hasProof then throw "local primitive term"
      else pure (if isLocal then 13 else 5)
    | .axiomDecl => if isLocal then throw "local axiom" else pure 2
    | .theoremDecl => pure (if isLocal then 14 else 6)
  if !hasProof then
    unless cs.isEmpty do throw "proof on a primitive declaration"
    return bytes (command op 2)
  let body ← checkedStream proofOp cs
  let n := body.size
  let sz := if n + 2 < 256 then 2 else if n + 3 < 65536 then 3 else 5
  unless n + sz < 2^32 do throw "MMB statement too long"
  return bytes (command op (n + sz)) ++ body

/-- The declarations before the proof stream. Pointers are absolute offsets
into the final file. Each payload begins on an eight-byte boundary. -/
def header (tables : Tables) : Except String ByteArray := do
  let ns := tables.sorts.length
  let nt := tables.terms.length
  let na := tables.thms.length
  let sorts := aligned (bytes (tables.sorts.map sortByte))
  let pTerms := 40 + sorts.size
  let pThms := pTerms + 8 * nt
  let first := pThms + 8 * na
  unless ns ≤ 128 && first < 2^32 do throw "MMB table overflow"
  let mut entries := ByteArray.empty
  let mut payload := ByteArray.empty
  for t in tables.terms do
    unless t.sort < 128 && t.args.length < 65536 do throw "MMB term header overflow"
    payload := aligned payload
    let flag := t.sort + if t.value.isSome then 128 else 0
    entries := entries ++ bytes (le 2 t.args.length ++ [flag.toUInt8, 0] ++ le 4 (first + payload.size))
    for arg in t.args do payload := payload ++ (← descriptor arg)
    payload := payload ++ (← descriptor t.ret)
    if let some cmds := t.value then payload := payload ++ (← checkedStream unifyOp cmds)
  for t in tables.thms do
    unless t.args.length < 65536 do throw "MMB assertion header overflow"
    payload := aligned payload
    entries := entries ++ bytes (le 4 t.args.length ++ le 4 (first + payload.size))
    for arg in t.args do payload := payload ++ (← descriptor arg)
    payload := payload ++ (← checkedStream unifyOp t.unify)
  let pProof := first + payload.size
  unless pProof < 2^32 do throw "MMB proof offset overflow"
  let h := bytes ([0x4D, 0x4D, 0x30, 0x42, 1, ns.toUInt8, 0, 0] ++
    le 4 nt ++ le 4 na ++ le 4 pTerms ++ le 4 pThms ++ le 4 pProof ++ le 12 0)
  return h ++ sorts ++ entries ++ payload

/-- Position-independent statement bytes, suitable for reuse with an
extended table. Preserve visibility and distinguish definitions from terms. -/
def statements (tables : Tables) (source : List Decode.DecodedStatement) : Except String ByteArray := do
  let mut out := ByteArray.empty
  let mut terms := tables.terms
  for s in source do
    let k := s.statement.kind
    let hasProof ← match k with
      | .sort => pure false
      | .term => do
        let t :: rest := terms | throw "missing term declaration"
        terms := rest
        pure t.value.isSome
      | .axiomDecl | .theoremDecl => pure true
    out := out ++ (← statement k s.isLocal hasProof s.statement.proof)
  return out

/-- END and four bytes of required read-ahead. -/
def finish (head proof : ByteArray) : ByteArray :=
  head ++ proof ++ bytes [0,0,0,0,0]

def file (tables : Tables) (source : List Decode.DecodedStatement) : Except String ByteArray := do
  return finish (← header tables) (← statements tables source)

end Mettapedia.Languages.MM0.Formats.MMB.Encode
