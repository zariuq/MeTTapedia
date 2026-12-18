module

public import Mettapedia.Languages.Micromath.Flatten

/-!
# Micromath dumps and proofs

Readers for version-4 dumps (`.umd`: the kernel state, the three roles and
the stable symbol and theorem identifiers) and for proofs (`.ump`), and a
writer for proofs. The layouts are those of upstream `Formats.md`: eight-byte
little-endian integers in dumps, one-byte opcodes with unsigned LEB128
operands in proofs. The readers check the headers (upstream's `MiMATH` and
`MiPROOF`, or their earlier spelling `MLMETA` and `MLPROOF` of the same
layouts), the declared lengths and the end of input; the writer uses `MiPROOF`. Extended metadata other than the identifiers is skipped.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.Micromath

open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.Flatten

/-- A kernel state with its roles and stable identifiers. -/
structure Dump where
  lastConst : Nat
  theorems : Array Claim
  truth : Nat
  falsum : Nat
  challenge : Nat
  symbolIds : List (String × Nat)
  theoremIds : List (String × Nat)

abbrev Reader := StateT Nat (Except String)

def u64 (b : ByteArray) : Reader Nat := do
  let p ← get
  unless p + 8 ≤ b.size do throw "truncated dump"
  let mut v := 0
  for i in [0:8] do
    v := v + b[p + i]!.toNat * 256 ^ i
  set (p + 8)
  return v

def bytes (b : ByteArray) (n : Nat) : Reader ByteArray := do
  let p ← get
  unless p + n ≤ b.size do throw "truncated dump"
  set (p + n)
  return b.extract p (p + n)

def str (b : ByteArray) : Reader String := do
  let n ← u64 b
  let s ← bytes b n
  match String.fromUTF8? s with
  | some t => return t
  | none => throw "invalid UTF-8 in dump metadata"

/-- Entries of a table: a value and a key. -/
def keyed (b : ByteArray) : Reader (List (String × Nat)) := do
  let n ← u64 b
  let mut out := []
  for _ in [0:n] do
    let v ← u64 b
    let k ← str b
    out := (k, v) :: out
  return out.reverse

/-- The dump header, `MiMATH` with version 4, and its earlier spelling `MLMETA`. -/
def dumpHeaders : List ByteArray :=
  [⟨#[0x4d,0x69,0x4d,0x41,0x54,0x48,0x00,0x04]⟩, ⟨#[0x4d,0x4c,0x4d,0x45,0x54,0x41,0x00,0x04]⟩]

/-- The proof header, `MiPROOF` with version 1, and its earlier spelling `MLPROOF`. -/
def proofHeaders : List ByteArray :=
  [⟨#[0x4d,0x69,0x50,0x52,0x4f,0x4f,0x46,0x01]⟩, ⟨#[0x4d,0x4c,0x50,0x52,0x4f,0x4f,0x46,0x01]⟩]

def readDump (b : ByteArray) : Except String Dump := do
  unless b.size ≥ 8 && dumpHeaders.contains (b.extract 0 8) do
    throw "not a version-4 Micromath dump"
  let go : Reader Dump := do
    let last ← u64 b
    let n ← u64 b
    let mut ths := #[]
    for _ in [0:n] do
      ths := ths.push ⟨← u64 b, ← u64 b, ← u64 b, ← u64 b⟩
    let truth ← u64 b
    let falsum ← u64 b
    let challenge ← u64 b
    let len ← u64 b
    let start ← get
    -- names and infix entries: symbol, text
    for _ in [0:2] do
      let k ← u64 b
      for _ in [0:k] do
        let _ ← u64 b
        let _ ← str b
    -- numeric properties: value, key
    let _ ← keyed b
    -- syntax entries: symbol, arity, binder mask
    let k ← u64 b
    let _ ← bytes b (10 * k)
    let syms ← keyed b
    let thms ← keyed b
    unless (← get) == start + len do throw "dump metadata length disagrees with its contents"
    unless (← get) == b.size do throw "trailing bytes after dump"
    return ⟨last, ths, truth, falsum, challenge, syms, thms⟩
  return (← go.run 8).1

/-- One instruction of a proof. -/
inductive Instr where
  | opaque (s : Nat)
  | op (o : Op)
  deriving Repr, Inhabited

def leb (b : ByteArray) : Reader Nat := do
  let mut v := 0
  let mut shift := 0
  repeat
    let p ← get
    unless p < b.size do throw "truncated proof"
    let x := b[p]!.toNat
    set (p + 1)
    if shift == 63 && x > 1 then throw "operand overflows 64 bits"
    v := v + (x % 128) * 2 ^ shift
    if x < 128 then break
    shift := shift + 7
    if shift > 63 then throw "operand longer than ten bytes"
  return v

def readProof (b : ByteArray) : Except String (Array Instr) := do
  unless b.size ≥ 8 && proofHeaders.contains (b.extract 0 8) do
    throw "not a version-1 Micromath proof"
  let go : Reader (Array Instr) := do
    let mut out := #[]
    let mut fin := false
    while !fin do
      let p ← get
      unless p < b.size do throw "missing END"
      let code := b[p]!.toNat
      set (p + 1)
      match code with
      | 0 => fin := true
      | 1 => out := out.push (.opaque (← leb b))
      | 2 => out := out.push (.op (.define (← leb b) (← leb b) (← leb b) (← leb b) (← leb b)))
      | 3 => out := out.push (.op (.proj1 (← leb b) (← leb b) (← leb b)))
      | 4 => out := out.push (.op (.proj2 (← leb b) (← leb b) (← leb b)))
      | 5 => out := out.push (.op (.refl (← leb b) (← leb b)))
      | 6 => out := out.push (.op (.sub1 (← leb b) (← leb b) (← leb b) (← leb b) (← leb b)))
      | 7 => out := out.push (.op (.sub2 (← leb b) (← leb b) (← leb b) (← leb b) (← leb b)))
      | _ => throw s!"unknown opcode {code}"
    unless (← get) == b.size do throw "bytes after END"
    return out
  return (← go.run 8).1

/-- Shortest unsigned LEB128. -/
def putLeb (out : ByteArray) (v : Nat) : ByteArray := Id.run do
  let mut o := out
  let mut x := v
  while x ≥ 128 do
    o := o.push (UInt8.ofNat (x % 128 + 128))
    x := x / 128
  return o.push (UInt8.ofNat x)

def writeProof (ops : Array Instr) : ByteArray := Id.run do
  let mut o : ByteArray := ⟨#[0x4d,0x69,0x50,0x52,0x4f,0x4f,0x46,0x01]⟩
  for i in ops do
    let (code, args) : Nat × List Nat := match i with
      | .opaque s => (1, [s])
      | .op (.define s f x y d) => (2, [s, f, x, y, d])
      | .op (.proj1 x y d) => (3, [x, y, d])
      | .op (.proj2 x y d) => (4, [x, y, d])
      | .op (.refl a d) => (5, [a, d])
      | .op (.sub1 i j k l d) => (6, [i, j, k, l, d])
      | .op (.sub2 i j k l d) => (7, [i, j, k, l, d])
    o := o.push (UInt8.ofNat code)
    for a in args do o := putLeb o a
  return o.push 0

end Mettapedia.Tools.Formats.Micromath
