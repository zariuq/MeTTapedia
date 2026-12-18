module

public import Lean4Lean.Theory.Typing.Basic
public import Std.Data.HashMap

/-!
# Independent lean4export 3.1.0 NDJSON reader for Lean-to-MM0

Pure, total reader from raw lean4export NDJSON v3.1.0 bytes into `Lean4Lean`
values (`Lean.Name`, `VLevel`, `VExpr`) with explicit three-way outcomes:
`ok`, `declined` (unsupported format version, expression constructor, or
declaration kind), or `rejected` (malformed JSON/UTF-8, duplicate keys or table
indices, dangling references, unbound variables, or unknown level parameters).

This module imports no derivation search, proof compiler, or MM0 renderer.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Tools.Formats.Lean.ArenaNDJSON

open Lean4Lean

/-- Three-way decode outcome: unsupported features decline rather than reject. -/
inductive DecodeOutcome (α : Type) where
  | ok (value : α)
  | declined (reason : String)
  | rejected (reason : String)
  deriving Repr

namespace DecodeOutcome

def map {α β : Type} (f : α → β) : DecodeOutcome α → DecodeOutcome β
  | .ok a => .ok (f a)
  | .declined r => .declined r
  | .rejected r => .rejected r

def bind {α β : Type} : DecodeOutcome α → (α → DecodeOutcome β) → DecodeOutcome β
  | .ok a, f => f a
  | .declined r, _ => .declined r
  | .rejected r, _ => .rejected r

instance : Monad DecodeOutcome where
  pure := DecodeOutcome.ok
  bind := DecodeOutcome.bind

end DecodeOutcome

/-! ## Well-scopedness and universe-scope decision procedures -/

def closedN (d : Nat) : VExpr → Bool
  | .bvar i => decide (i < d)
  | .sort _ => true
  | .const _ _ => true
  | .app f a => closedN d f && closedN d a
  | .lam A b => closedN d A && closedN (d + 1) b
  | .forallE A b => closedN d A && closedN (d + 1) b

theorem closedN_iff (d : Nat) (e : VExpr) : closedN d e = true ↔ e.ClosedN d := by
  induction e generalizing d with
  | bvar i => simp [closedN, VExpr.ClosedN]
  | sort l => simp [closedN, VExpr.ClosedN]
  | const c ls => simp [closedN, VExpr.ClosedN]
  | app f a ihf iha =>
    simp [closedN, VExpr.ClosedN, ihf d, iha d]
  | lam A b ihA ihb =>
    simp [closedN, VExpr.ClosedN, ihA d, ihb (d + 1)]
  | forallE A b ihA ihb =>
    simp [closedN, VExpr.ClosedN, ihA d, ihb (d + 1)]

def levelWF (U : Nat) : VLevel → Bool
  | .zero => true
  | .param i => decide (i < U)
  | .succ l => levelWF U l
  | .max a b => levelWF U a && levelWF U b
  | .imax a b => levelWF U a && levelWF U b

theorem levelWF_iff (U : Nat) (l : VLevel) : levelWF U l = true ↔ l.WF U := by
  induction l with
  | zero => simp [levelWF, VLevel.WF]
  | param i => simp [levelWF, VLevel.WF]
  | succ l ih => simp [levelWF, VLevel.WF, ih]
  | max a b iha ihb => simp [levelWF, VLevel.WF, iha, ihb]
  | imax a b iha ihb => simp [levelWF, VLevel.WF, iha, ihb]

/-! ## Strict RFC-8259 JSON parser over raw bytes (rejects duplicate keys) -/

inductive JVal where
  | null
  | bool (b : Bool)
  | nat (n : Nat)
  | str (s : String)
  | arr (xs : Array JVal)
  | obj (fields : Array (String × JVal))
  deriving Repr, Inhabited

namespace JVal

def getField? (fields : Array (String × JVal)) (key : String) : Option JVal :=
  fields.findSome? fun (k, v) => if k == key then some v else none

end JVal

structure Cursor where
  bytes : ByteArray
  pos : Nat
  stop : Nat

@[inline] def byteAt (bs : ByteArray) (p : Nat) : UInt8 :=
  if h : p < bs.size then bs[p] else 0

@[inline] def isWs (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

def skipWs (c : Cursor) : Cursor :=
  let rec go (p : Nat) : Nat → Nat
    | 0 => p
    | fuel + 1 =>
      if p < c.stop && isWs (byteAt c.bytes p) then go (p + 1) fuel else p
  { c with pos := go c.pos (c.stop - c.pos) }

def hexVal (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b.toNat - 0x61 + 10)
  else if 0x41 ≤ b && b ≤ 0x46 then some (b.toNat - 0x41 + 10)
  else none

def parseHex4 (c : Cursor) : Except String (Nat × Cursor) :=
  if c.pos + 4 > c.stop then .error "truncated \\u escape"
  else
    match hexVal (byteAt c.bytes c.pos), hexVal (byteAt c.bytes (c.pos + 1)),
          hexVal (byteAt c.bytes (c.pos + 2)), hexVal (byteAt c.bytes (c.pos + 3)) with
    | some d0, some d1, some d2, some d3 =>
      .ok (((d0 * 16 + d1) * 16 + d2) * 16 + d3, { c with pos := c.pos + 4 })
    | _, _, _, _ => .error "invalid hex digit in \\u escape"

def pushUtf8Codepoint (out : ByteArray) (cp : Nat) : ByteArray :=
  if cp < 0x80 then
    out.push cp.toUInt8
  else if cp < 0x800 then
    out.push ((0xC0 : UInt8) ||| (cp >>> 6).toUInt8)
       |>.push ((0x80 : UInt8) ||| (cp &&& 0x3F).toUInt8)
  else if cp < 0x10000 then
    out.push ((0xE0 : UInt8) ||| (cp >>> 12).toUInt8)
       |>.push ((0x80 : UInt8) ||| ((cp >>> 6) &&& 0x3F).toUInt8)
       |>.push ((0x80 : UInt8) ||| (cp &&& 0x3F).toUInt8)
  else
    out.push ((0xF0 : UInt8) ||| (cp >>> 18).toUInt8)
       |>.push ((0x80 : UInt8) ||| ((cp >>> 12) &&& 0x3F).toUInt8)
       |>.push ((0x80 : UInt8) ||| ((cp >>> 6) &&& 0x3F).toUInt8)
       |>.push ((0x80 : UInt8) ||| (cp &&& 0x3F).toUInt8)

def parseString (c : Cursor) : Except String (String × Cursor) :=
  if c.pos ≥ c.stop || byteAt c.bytes c.pos != 0x22 then
    .error "expected '\"' starting JSON string"
  else
    let rec go (p : Nat) (out : ByteArray) : Nat → Except String (String × Cursor)
      | 0 => .error "unterminated JSON string"
      | fuel + 1 =>
        if p ≥ c.stop then .error "unterminated JSON string"
        else
          let b := byteAt c.bytes p
          if b == 0x22 then
            match String.fromUTF8? out with
            | some s => .ok (s, { c with pos := p + 1 })
            | none => .error "invalid UTF-8 inside JSON string"
          else if b < 0x20 then
            .error "unescaped control character in JSON string"
          else if b == 0x5C then
            if p + 1 ≥ c.stop then .error "truncated escape in JSON string"
            else
              match byteAt c.bytes (p + 1) with
              | 0x22 => go (p + 2) (out.push 0x22) fuel
              | 0x5C => go (p + 2) (out.push 0x5C) fuel
              | 0x2F => go (p + 2) (out.push 0x2F) fuel
              | 0x62 => go (p + 2) (out.push 0x08) fuel
              | 0x66 => go (p + 2) (out.push 0x0C) fuel
              | 0x6E => go (p + 2) (out.push 0x0A) fuel
              | 0x72 => go (p + 2) (out.push 0x0D) fuel
              | 0x74 => go (p + 2) (out.push 0x09) fuel
              | 0x75 =>
                match parseHex4 { c with pos := p + 2 } with
                | .error msg => .error msg
                | .ok (u1, c1) =>
                  if 0xD800 ≤ u1 && u1 ≤ 0xDBFF then
                    if c1.pos + 2 ≤ c.stop && byteAt c.bytes c1.pos == 0x5C &&
                        byteAt c.bytes (c1.pos + 1) == 0x75 then
                      match parseHex4 { c1 with pos := c1.pos + 2 } with
                      | .error msg => .error msg
                      | .ok (u2, c2) =>
                        if 0xDC00 ≤ u2 && u2 ≤ 0xDFFF then
                          let cp := 0x10000 + ((u1 - 0xD800) * 1024) + (u2 - 0xDC00)
                          go c2.pos (pushUtf8Codepoint out cp) fuel
                        else .error "invalid low surrogate in JSON string"
                    else .error "unpaired high surrogate in JSON string"
                  else if 0xDC00 ≤ u1 && u1 ≤ 0xDFFF then
                    .error "unpaired low surrogate in JSON string"
                  else
                    go c1.pos (pushUtf8Codepoint out u1) fuel
              | _ => .error "invalid escape sequence in JSON string"
          else
            go (p + 1) (out.push b) fuel
    go (c.pos + 1) (ByteArray.emptyWithCapacity 32) (c.stop - c.pos + 1)

def parseNat (c : Cursor) : Except String (Nat × Cursor) :=
  if c.pos ≥ c.stop then .error "expected integer"
  else
    let b0 := byteAt c.bytes c.pos
    if b0 < 0x30 || b0 > 0x39 then .error "expected digit in integer"
    else if b0 == 0x30 then
      if c.pos + 1 < c.stop then
        let b1 := byteAt c.bytes (c.pos + 1)
        if 0x30 ≤ b1 && b1 ≤ 0x39 then .error "leading zero in JSON number"
        else if b1 == 0x2E || b1 == 0x65 || b1 == 0x45 then .error "non-integer JSON number"
        else .ok (0, { c with pos := c.pos + 1 })
      else .ok (0, { c with pos := c.pos + 1 })
    else
      let rec go (p acc : Nat) : Nat → Except String (Nat × Cursor)
        | 0 => .ok (acc, { c with pos := p })
        | fuel + 1 =>
          if p < c.stop then
            let b := byteAt c.bytes p
            if 0x30 ≤ b && b ≤ 0x39 then
              go (p + 1) (acc * 10 + (b.toNat - 0x30)) fuel
            else if b == 0x2E || b == 0x65 || b == 0x45 then
              .error "non-integer JSON number"
            else
              .ok (acc, { c with pos := p })
          else .ok (acc, { c with pos := p })
      go (c.pos + 1) (b0.toNat - 0x30) (c.stop - c.pos)

def matchLit (c : Cursor) (lit : ByteArray) : Option Cursor :=
  if c.pos + lit.size > c.stop then none
  else
    let ok := Id.run do
      for i in [:lit.size] do
        if byteAt c.bytes (c.pos + i) != byteAt lit i then return false
      return true
    if ok then some { c with pos := c.pos + lit.size } else none

def litTrue : ByteArray := "true".toUTF8
def litFalse : ByteArray := "false".toUTF8
def litNull : ByteArray := "null".toUTF8

def maxJsonDepth : Nat := 256

def depthExceeded (bs : ByteArray) (stop : Nat) :
    Nat → Nat → Nat → Bool → Bool → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, p, depth, inStr, esc =>
    if p ≥ stop then false
    else
      let b := byteAt bs p
      if inStr then
        if esc then depthExceeded bs stop fuel (p + 1) depth true false
        else if b == 0x5C then depthExceeded bs stop fuel (p + 1) depth true true
        else if b == 0x22 then depthExceeded bs stop fuel (p + 1) depth false false
        else depthExceeded bs stop fuel (p + 1) depth true false
      else if b == 0x22 then depthExceeded bs stop fuel (p + 1) depth true false
      else if b == 0x5B || b == 0x7B then
        if depth + 1 > maxJsonDepth then true
        else depthExceeded bs stop fuel (p + 1) (depth + 1) false false
      else if b == 0x5D || b == 0x7D then depthExceeded bs stop fuel (p + 1) (depth - 1) false false
      else depthExceeded bs stop fuel (p + 1) depth false false

mutual
def parseValAux (fuel : Nat) (c0 : Cursor) : Except String (JVal × Cursor) :=
  match fuel with
  | 0 => .error "JSON nesting/size fuel exhausted"
  | fuel + 1 =>
    let c := skipWs c0
    if c.pos ≥ c.stop then .error "unexpected end of JSON input"
    else
      let b := byteAt c.bytes c.pos
      if b == 0x22 then
        match parseString c with
        | .ok (s, c1) => .ok (.str s, c1)
        | .error e => .error e
      else if b == 0x7B then
        let c1 := skipWs { c with pos := c.pos + 1 }
        if c1.pos < c1.stop && byteAt c.bytes c1.pos == 0x7D then
          .ok (.obj #[], { c1 with pos := c1.pos + 1 })
        else
          parseObjAux fuel (c1.stop - c1.pos + 1) c1 #[] {}
      else if b == 0x5B then
        let c1 := skipWs { c with pos := c.pos + 1 }
        if c1.pos < c1.stop && byteAt c.bytes c1.pos == 0x5D then
          .ok (.arr #[], { c1 with pos := c1.pos + 1 })
        else
          parseArrAux fuel (c1.stop - c1.pos + 1) c1 #[]
      else if b == 0x74 then
        match matchLit c litTrue with
        | some c1 => .ok (.bool true, c1)
        | none => .error "invalid JSON literal (expected true)"
      else if b == 0x66 then
        match matchLit c litFalse with
        | some c1 => .ok (.bool false, c1)
        | none => .error "invalid JSON literal (expected false)"
      else if b == 0x6E then
        match matchLit c litNull with
        | some c1 => .ok (.null, c1)
        | none => .error "invalid JSON literal (expected null)"
      else if 0x30 ≤ b && b ≤ 0x39 then
        match parseNat c with
        | .ok (n, c1) => .ok (.nat n, c1)
        | .error e => .error e
      else
        .error s!"unexpected byte 0x{b.toNat} in JSON value"
termination_by (fuel, 0)

def parseObjAux (fuel ofuel : Nat) (cur : Cursor) (acc : Array (String × JVal))
    (seen : Std.HashMap String Unit) : Except String (JVal × Cursor) :=
  match ofuel with
  | 0 => .error "JSON object field fuel exhausted"
  | ofuel + 1 =>
    let cur1 := skipWs cur
    match parseString cur1 with
    | .error e => .error e
    | .ok (key, cur2) =>
      if seen.contains key then
        .error s!"duplicate JSON object key '{key}'"
      else
        let cur3 := skipWs cur2
        if cur3.pos ≥ cur3.stop || byteAt cur.bytes cur3.pos != 0x3A then
          .error "expected ':' after JSON object key"
        else
          match parseValAux fuel { cur3 with pos := cur3.pos + 1 } with
          | .error e => .error e
          | .ok (val, cur4) =>
            let acc' := acc.push (key, val)
            let seen' := seen.insert key ()
            let cur5 := skipWs cur4
            if cur5.pos ≥ cur5.stop then .error "unterminated JSON object"
            else
              let sep := byteAt cur.bytes cur5.pos
              if sep == 0x7D then
                .ok (.obj acc', { cur5 with pos := cur5.pos + 1 })
              else if sep == 0x2C then
                parseObjAux fuel ofuel { cur5 with pos := cur5.pos + 1 } acc' seen'
              else
                .error "expected ',' or '}' in JSON object"
termination_by (fuel, ofuel + 1)

def parseArrAux (fuel afuel : Nat) (cur : Cursor) (acc : Array JVal) :
    Except String (JVal × Cursor) :=
  match afuel with
  | 0 => .error "JSON array element fuel exhausted"
  | afuel + 1 =>
    match parseValAux fuel cur with
    | .error e => .error e
    | .ok (val, cur1) =>
      let acc' := acc.push val
      let cur2 := skipWs cur1
      if cur2.pos ≥ cur2.stop then .error "unterminated JSON array"
      else
        let sep := byteAt cur.bytes cur2.pos
        if sep == 0x5D then
          .ok (.arr acc', { cur2 with pos := cur2.pos + 1 })
        else if sep == 0x2C then
          parseArrAux fuel afuel { cur2 with pos := cur2.pos + 1 } acc'
        else
          .error "expected ',' or ']' in JSON array"
termination_by (fuel, afuel + 1)
end

def parseLineJSON (bytes : ByteArray) (start stop : Nat) : Except String JVal :=
  let c0 : Cursor := { bytes, pos := start, stop := stop }
  if depthExceeded bytes stop (stop - start) start 0 false false then
    .error "JSON nesting too deep"
  else
    match parseValAux (stop - start + 2) c0 with
    | .error e => .error e
    | .ok (v, c1) =>
      let cEnd := skipWs c1
      if cEnd.pos != stop then .error "trailing garbage after JSON value on line"
      else .ok v

/-! ## Surface expression AST (`letE`-preserving), sharing-preserving zeta, and let obligations -/

/-- Core + `letE` surface expression preserving `letE` type annotations prior to zeta-expansion. -/
inductive ArenaExpr where
  | bvar (idx : Nat)
  | sort (lvl : VLevel)
  | const (name : Lean.Name) (levels : List VLevel)
  | app (fn arg : ArenaExpr)
  | lam (domain body : ArenaExpr)
  | forallE (domain body : ArenaExpr)
  | letE (type val body : ArenaExpr)
  deriving Inhabited

namespace ArenaExpr

def ClosedN (d : Nat) : ArenaExpr → Prop
  | .bvar i => i < d
  | .sort _ | .const _ _ => True
  | .app f a => f.ClosedN d ∧ a.ClosedN d
  | .lam A b | .forallE A b => A.ClosedN d ∧ b.ClosedN (d + 1)
  | .letE ty val body => ty.ClosedN d ∧ val.ClosedN d ∧ body.ClosedN (d + 1)

def closedNBool (d : Nat) : ArenaExpr → Bool
  | .bvar i => decide (i < d)
  | .sort _ | .const _ _ => true
  | .app f a => f.closedNBool d && a.closedNBool d
  | .lam A b | .forallE A b => A.closedNBool d && b.closedNBool (d + 1)
  | .letE ty val body => ty.closedNBool d && val.closedNBool d && body.closedNBool (d + 1)

theorem closedNBool_iff (d : Nat) (e : ArenaExpr) : e.closedNBool d = true ↔ e.ClosedN d := by
  induction e generalizing d with
  | bvar i => simp [closedNBool, ClosedN]
  | sort _ | const _ _ => simp [closedNBool, ClosedN]
  | app f a ihf iha => simp [closedNBool, ClosedN, ihf d, iha d]
  | lam A b ihA ihb | forallE A b ihA ihb => simp [closedNBool, ClosedN, ihA d, ihb (d + 1)]
  | letE ty val body ihty ihval ihb =>
    simp [closedNBool, ClosedN, ihty d, ihval d, ihb (d + 1), and_assoc]

def ofVExpr : VExpr → ArenaExpr
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .app f a => .app (ofVExpr f) (ofVExpr a)
  | .lam A b => .lam (ofVExpr A) (ofVExpr b)
  | .forallE A b => .forallE (ofVExpr A) (ofVExpr b)

theorem ofVExpr_closedN : ∀ {d : Nat} {e : VExpr}, e.ClosedN d → (ofVExpr e).ClosedN d
  | _, .bvar _, h => h
  | _, .sort _, _ => trivial
  | _, .const _ _, _ => trivial
  | _, .app _ _, ⟨h1, h2⟩ => ⟨ofVExpr_closedN h1, ofVExpr_closedN h2⟩
  | _, .lam _ _, ⟨h1, h2⟩ => ⟨ofVExpr_closedN h1, ofVExpr_closedN h2⟩
  | _, .forallE _ _, ⟨h1, h2⟩ => ⟨ofVExpr_closedN h1, ofVExpr_closedN h2⟩

end ArenaExpr

/-- Well-scopedness of a de Bruijn binder context `Γ` (head is innermost binder). -/
def CtxClosed : List VExpr → Prop
  | [] => True
  | A :: Γ => A.ClosedN Γ.length ∧ CtxClosed Γ

/-- Scope entry for surface-to-core zeta translation (mirrors `Lean4Lean.VLocalDecl`):
- `.vlam ty`: a `lam`/`forallE` binder extending the target de Bruijn context by `ty`;
- `.vlet ty val`: a `letE` binding sharing the already-expanded `val` by reference. -/
inductive ZetaEntry where
  | vlam (ty : VExpr)
  | vlet (ty val : VExpr)

abbrev ZetaCtx := List ZetaEntry

namespace ZetaCtx

def toCtx : ZetaCtx → List VExpr
  | [] => []
  | .vlam A :: Δ => A :: toCtx Δ
  | .vlet _ _ :: Δ => toCtx Δ

def find? : ZetaCtx → Nat → Option (VExpr × VExpr)
  | [], _ => none
  | .vlam A :: _, 0 => some (.bvar 0, A.lift)
  | .vlam _ :: Δ, i + 1 => (find? Δ i).map fun (e, T) => (e.lift, T.lift)
  | .vlet A v :: _, 0 => some (v, A)
  | .vlet _ _ :: Δ, i + 1 => find? Δ i

end ZetaCtx

def ZetaCtxClosed : ZetaCtx → Prop
  | [] => True
  | .vlam A :: Δ => A.ClosedN (ZetaCtx.toCtx Δ).length ∧ ZetaCtxClosed Δ
  | .vlet A v :: Δ => A.ClosedN (ZetaCtx.toCtx Δ).length ∧ v.ClosedN (ZetaCtx.toCtx Δ).length ∧ ZetaCtxClosed Δ

theorem ZetaCtxClosed.toCtxClosed : ∀ {Δ : ZetaCtx}, ZetaCtxClosed Δ → CtxClosed (ZetaCtx.toCtx Δ)
  | [], _ => trivial
  | .vlam _ :: _, ⟨hA, hΔ⟩ => ⟨hA, hΔ.toCtxClosed⟩
  | .vlet _ _ :: _, ⟨_, _, hΔ⟩ => hΔ.toCtxClosed

/-- Sharing-preserving lookup of surface de Bruijn index `i` in `Δ`:
returns the shared `VExpr` directly when `depth == 0` (no tree traversal/copy on let-ladders),
lifting by `depth` only when referenced across enclosing `lam`/`forallE` binders. -/
def lookupZeta : ZetaCtx → Nat → Nat → VExpr
  | [], depth, i => .bvar (depth + i)
  | .vlam _ :: _, depth, 0 => .bvar depth
  | .vlam _ :: rest, depth, i + 1 => lookupZeta rest (depth + 1) i
  | .vlet _ v :: _, depth, 0 => if depth == 0 then v else v.liftN depth 0
  | .vlet _ _ :: rest, depth, i + 1 => lookupZeta rest depth i

theorem lookupZeta_closedN : ∀ {Δ : ZetaCtx} (_ : ZetaCtxClosed Δ) {depth i : Nat},
    i < Δ.length → (lookupZeta Δ depth i).ClosedN (depth + (ZetaCtx.toCtx Δ).length)
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | .vlam _ :: Δ, _, depth, 0, _ => by
      simp only [lookupZeta, ZetaCtx.toCtx, List.length_cons, VExpr.ClosedN]; omega
  | .vlam _ :: Δ, ⟨_, hΔ⟩, depth, i + 1, hi => by
      have ih := lookupZeta_closedN hΔ (depth := depth + 1) (i := i) (Nat.lt_of_succ_lt_succ hi)
      simpa [lookupZeta, ZetaCtx.toCtx, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih
  | .vlet _ v :: Δ, ⟨_, hv, _⟩, depth, 0, _ => by
      simp only [lookupZeta, ZetaCtx.toCtx]
      split
      · rename_i hz
        have h0 : depth = 0 := beq_iff_eq.mp hz
        subst h0; simpa using hv
      · simpa [Nat.add_comm] using hv.liftN (n := depth) (j := 0)
  | .vlet _ _ :: Δ, ⟨_, _, hΔ⟩, depth, i + 1, hi =>
      lookupZeta_closedN hΔ (Nat.lt_of_succ_lt_succ hi)

private theorem lookupZeta_eq_find?_aux : ∀ (Δ : ZetaCtx) (depth i : Nat),
    i < Δ.length →
    ∃ T, (ZetaCtx.find? Δ i).map (fun (e, A) => (e.liftN depth 0, A.liftN depth 0)) =
      some (lookupZeta Δ depth i, T)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | .vlam A :: _, depth, 0, _ =>
      ⟨(A.lift).liftN depth 0, by simp [ZetaCtx.find?, lookupZeta, VExpr.liftN, liftVar]⟩
  | .vlam _ :: Δ, depth, i + 1, hi => by
      obtain ⟨T, hT⟩ := lookupZeta_eq_find?_aux Δ (depth + 1) i (Nat.lt_of_succ_lt_succ hi)
      refine ⟨T, ?_⟩
      simp only [ZetaCtx.find?, lookupZeta, Option.map_map]
      cases hf : ZetaCtx.find? Δ i with
      | none => simp [hf] at hT
      | some p =>
        simp only [hf, Option.map_some, Option.some.injEq, Function.comp_def, Prod.mk.injEq] at hT ⊢
        obtain ⟨h1, h2⟩ := hT
        constructor
        · rw [← h1]
          simpa [VExpr.lift, Nat.add_comm] using (VExpr.liftN_liftN p.1 1 depth)
        · rw [← h2]
          simpa [VExpr.lift, Nat.add_comm] using (VExpr.liftN_liftN p.2 1 depth)
  | .vlet A v :: _, depth, 0, _ => by
      refine ⟨A.liftN depth 0, ?_⟩
      simp only [ZetaCtx.find?, lookupZeta, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      split
      · rename_i hz
        have h0 : depth = 0 := beq_iff_eq.mp hz
        subst h0; exact VExpr.liftN_zero v 0
      · rfl
  | .vlet _ _ :: Δ, depth, i + 1, hi =>
      lookupZeta_eq_find?_aux Δ depth i (Nat.lt_of_succ_lt_succ hi)

theorem lookupZeta_eq_find? {Δ : ZetaCtx} {i : Nat} (hi : i < Δ.length) :
    ∃ T, ZetaCtx.find? Δ i = some (lookupZeta Δ 0 i, T) := by
  obtain ⟨T, hT⟩ := lookupZeta_eq_find?_aux Δ 0 i hi
  refine ⟨T, ?_⟩
  cases hf : ZetaCtx.find? Δ i with
  | none => simp [hf] at hT
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq, VExpr.liftN_zero] at hT
    rcases p with ⟨e, A⟩
    simp only at hT
    rw [hT.1, hT.2]

/-- Environment-passing zeta-expansion: computes each `letE` value ONCE and shares it across
all references in the body without `VExpr.inst` tree copies. -/
def zetaEnv (Δ : ZetaCtx) : ArenaExpr → VExpr
  | .bvar i => lookupZeta Δ 0 i
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .app f a => .app (zetaEnv Δ f) (zetaEnv Δ a)
  | .lam A b =>
      let A' := zetaEnv Δ A
      .lam A' (zetaEnv (.vlam A' :: Δ) b)
  | .forallE A b =>
      let A' := zetaEnv Δ A
      .forallE A' (zetaEnv (.vlam A' :: Δ) b)
  | .letE ty val body =>
      let ty' := zetaEnv Δ ty
      let val' := zetaEnv Δ val
      zetaEnv (.vlet ty' val' :: Δ) body

abbrev zeta (e : ArenaExpr) : VExpr := zetaEnv [] e

theorem zetaEnv_closedN : ∀ {Δ : ZetaCtx} (_ : ZetaCtxClosed Δ) {e : ArenaExpr},
    e.ClosedN Δ.length → (zetaEnv Δ e).ClosedN (ZetaCtx.toCtx Δ).length
  | _, hΔ, .bvar _, hi => by simpa [zetaEnv] using lookupZeta_closedN hΔ (depth := 0) hi
  | _, _, .sort _, _ => trivial
  | _, _, .const _ _, _ => trivial
  | _, hΔ, .app _ _, ⟨h1, h2⟩ => ⟨zetaEnv_closedN hΔ h1, zetaEnv_closedN hΔ h2⟩
  | _, hΔ, .lam _ _, ⟨h1, h2⟩ =>
      have hA' : (zetaEnv _ _).ClosedN _ := zetaEnv_closedN hΔ h1
      ⟨hA', zetaEnv_closedN (Δ := .vlam _ :: _) ⟨hA', hΔ⟩ h2⟩
  | _, hΔ, .forallE _ _, ⟨h1, h2⟩ =>
      have hA' : (zetaEnv _ _).ClosedN _ := zetaEnv_closedN hΔ h1
      ⟨hA', zetaEnv_closedN (Δ := .vlam _ :: _) ⟨hA', hΔ⟩ h2⟩
  | _, hΔ, .letE _ _ _, ⟨h1, h2, h3⟩ =>
      have hty' : (zetaEnv _ _).ClosedN _ := zetaEnv_closedN hΔ h1
      have hval' : (zetaEnv _ _).ClosedN _ := zetaEnv_closedN hΔ h2
      zetaEnv_closedN (Δ := .vlet _ _ :: _) ⟨hty', hval', hΔ⟩ h3

theorem zeta_closedN {e : ArenaExpr} (h : e.ClosedN 0) : (zeta e).ClosedN 0 :=
  zetaEnv_closedN (Δ := []) trivial h

private def AllVlam : ZetaCtx → Prop
  | [] => True
  | .vlam _ :: Δ => AllVlam Δ
  | .vlet _ _ :: _ => False

private theorem lookupZeta_allVlam : ∀ {Δ : ZetaCtx} (_ : AllVlam Δ) (depth i : Nat),
    lookupZeta Δ depth i = .bvar (depth + i)
  | [], _, _, _ => rfl
  | .vlam _ :: _, _, depth, 0 => by simp [lookupZeta]
  | .vlam _ :: rest, hΔ, depth, i + 1 => by
      simp only [lookupZeta]; rw [lookupZeta_allVlam (Δ := rest) hΔ]; congr 1; omega
  | .vlet _ _ :: _, hΔ, _, _ => False.elim hΔ

private theorem zetaEnv_ofVExpr : ∀ {Δ : ZetaCtx} (_ : AllVlam Δ) (e : VExpr),
    zetaEnv Δ (ArenaExpr.ofVExpr e) = e
  | _, hΔ, .bvar i => by simpa [zetaEnv, ArenaExpr.ofVExpr] using lookupZeta_allVlam hΔ 0 i
  | _, _, .sort _ => rfl
  | _, _, .const _ _ => rfl
  | _, hΔ, .app f a => by simp [ArenaExpr.ofVExpr, zetaEnv, zetaEnv_ofVExpr hΔ f, zetaEnv_ofVExpr hΔ a]
  | _, hΔ, .lam A b => by
      simp [ArenaExpr.ofVExpr, zetaEnv, zetaEnv_ofVExpr hΔ A, zetaEnv_ofVExpr (Δ := .vlam A :: _) hΔ b]
  | _, hΔ, .forallE A b => by
      simp [ArenaExpr.ofVExpr, zetaEnv, zetaEnv_ofVExpr hΔ A, zetaEnv_ofVExpr (Δ := .vlam A :: _) hΔ b]

theorem zeta_ofVExpr (e : VExpr) : zeta (ArenaExpr.ofVExpr e) = e :=
  zetaEnv_ofVExpr (Δ := []) trivial e

/-- A typing obligation `ctx ⊢ val ≡ val : type` generated syntactically by a `letE` node
(matching `Lean4Lean.TrExprS.letE`'s premise `env.HasType U Δ.toCtx val' ty'`). -/
structure LetObligation where
  ctx : List VExpr
  val : VExpr
  type : VExpr
  ctxClosed : CtxClosed ctx
  valClosed : val.ClosedN ctx.length
  typeClosed : type.ClosedN ctx.length

/-- Collect all `letE` typing obligations of `e` in deterministic `TrExprS` order
(`ty`, then `val`, then `⟨Δ.toCtx, val', ty'⟩`, then `body`), sharing `val'` across `body`. -/
def collectLetObligations (Δ : ZetaCtx) (hΔ : ZetaCtxClosed Δ) :
    (e : ArenaExpr) → e.ClosedN Δ.length → List LetObligation
  | .bvar _, _ => []
  | .sort _, _ => []
  | .const _ _, _ => []
  | .app f a, hcl =>
      collectLetObligations Δ hΔ f hcl.1 ++ collectLetObligations Δ hΔ a hcl.2
  | .lam A b, hcl =>
      let A' := zetaEnv Δ A
      let hA' : A'.ClosedN (ZetaCtx.toCtx Δ).length := zetaEnv_closedN hΔ hcl.1
      collectLetObligations Δ hΔ A hcl.1 ++
        collectLetObligations (.vlam A' :: Δ) ⟨hA', hΔ⟩ b hcl.2
  | .forallE A b, hcl =>
      let A' := zetaEnv Δ A
      let hA' : A'.ClosedN (ZetaCtx.toCtx Δ).length := zetaEnv_closedN hΔ hcl.1
      collectLetObligations Δ hΔ A hcl.1 ++
        collectLetObligations (.vlam A' :: Δ) ⟨hA', hΔ⟩ b hcl.2
  | .letE ty val body, hcl =>
      let ty' := zetaEnv Δ ty
      let val' := zetaEnv Δ val
      let hty' : ty'.ClosedN (ZetaCtx.toCtx Δ).length := zetaEnv_closedN hΔ hcl.1
      let hval' : val'.ClosedN (ZetaCtx.toCtx Δ).length := zetaEnv_closedN hΔ hcl.2.1
      let ob : LetObligation := ⟨ZetaCtx.toCtx Δ, val', ty', hΔ.toCtxClosed, hval', hty'⟩
      collectLetObligations Δ hΔ ty hcl.1 ++
        collectLetObligations Δ hΔ val hcl.2.1 ++
        [ob] ++
        collectLetObligations (.vlet ty' val' :: Δ) ⟨hty', hval', hΔ⟩ body hcl.2.2

theorem collectLetObligations_ofVExpr : ∀ {Δ : ZetaCtx} (hΔ : ZetaCtxClosed Δ)
    (e : VExpr) (hcl : (ArenaExpr.ofVExpr e).ClosedN Δ.length),
    collectLetObligations Δ hΔ (ArenaExpr.ofVExpr e) hcl = []
  | _, _, .bvar _, _ => rfl
  | _, _, .sort _, _ => rfl
  | _, _, .const _ _, _ => rfl
  | Δ, hΔ, .app f a, hcl => by
      simp [ArenaExpr.ofVExpr, collectLetObligations,
        collectLetObligations_ofVExpr hΔ f hcl.1, collectLetObligations_ofVExpr hΔ a hcl.2]
  | Δ, hΔ, .lam A b, hcl => by
      have hA' : (zetaEnv Δ (ArenaExpr.ofVExpr A)).ClosedN (ZetaCtx.toCtx Δ).length :=
        zetaEnv_closedN hΔ hcl.1
      have h1 := collectLetObligations_ofVExpr hΔ A hcl.1
      have h2 := collectLetObligations_ofVExpr (Δ := .vlam (zetaEnv Δ (ArenaExpr.ofVExpr A)) :: Δ)
        ⟨hA', hΔ⟩ b hcl.2
      simp only [ArenaExpr.ofVExpr, collectLetObligations, h1, h2, List.append_nil]
  | Δ, hΔ, .forallE A b, hcl => by
      have hA' : (zetaEnv Δ (ArenaExpr.ofVExpr A)).ClosedN (ZetaCtx.toCtx Δ).length :=
        zetaEnv_closedN hΔ hcl.1
      have h1 := collectLetObligations_ofVExpr hΔ A hcl.1
      have h2 := collectLetObligations_ofVExpr (Δ := .vlam (zetaEnv Δ (ArenaExpr.ofVExpr A)) :: Δ)
        ⟨hA', hΔ⟩ b hcl.2
      simp only [ArenaExpr.ofVExpr, collectLetObligations, h1, h2, List.append_nil]

/-- Bundled original `letE`-preserving surface expression for a zeta-expanded `VExpr`. -/
structure ArenaRawExpr (target : VExpr) where
  expr : ArenaExpr
  closed : expr.ClosedN 0
  zeta_eq : zeta expr = target

def ArenaRawExpr.ofVExpr {target : VExpr} (hcl : target.ClosedN 0) : ArenaRawExpr target :=
  ⟨ArenaExpr.ofVExpr target, ArenaExpr.ofVExpr_closedN hcl, zeta_ofVExpr target⟩

/-! ## Natural-number literal unary constructor translation (`TrExprS.lit`) -/

/-- Unary expansion cap for `natVal` literals, chosen from measured receipt size and wall time
(`n = 64` produces ~36–110 KB receipts in ~0.25–0.33 s, with 8× headroom below default 512 fuel;
`n = 128` jumps to ~1.8 s and `n = 256` to ~30 s). Larger literals decline cleanly. -/
def natLitUnaryBound : Nat := 64

def natLitTypeName : Lean.Name := .str .anonymous "Nat"
def natLitZeroName : Lean.Name := .str natLitTypeName "zero"
def natLitSuccName : Lean.Name := .str natLitTypeName "succ"
def natLitRecName : Lean.Name := .str natLitTypeName "rec"

/-- Unary constructor form `Nat.succ^n Nat.zero` as a `VExpr`. -/
def natLitVExpr : Nat → VExpr
  | 0 => .const natLitZeroName []
  | n + 1 => .app (.const natLitSuccName []) (natLitVExpr n)

/-- Unary constructor form `Nat.succ^n Nat.zero` as an `ArenaExpr`. -/
def natLitArenaExpr : Nat → ArenaExpr
  | 0 => .const natLitZeroName []
  | n + 1 => .app (.const natLitSuccName []) (natLitArenaExpr n)

theorem zeta_natLitArenaExpr (n : Nat) : zeta (natLitArenaExpr n) = natLitVExpr n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show VExpr.app (.const natLitSuccName []) (zeta (natLitArenaExpr k)) =
           VExpr.app (.const natLitSuccName []) (natLitVExpr k)
      rw [ih]

theorem natLitVExpr_closedN (n k : Nat) : (natLitVExpr n).ClosedN k := by
  induction n with
  | zero => trivial
  | succ k ih => exact ⟨trivial, ih⟩

theorem natLitVExpr_levelWF (n u : Nat) : (natLitVExpr n).LevelWF u := by
  induction n with
  | zero => simp [natLitVExpr, VExpr.LevelWF]
  | succ k ih => exact ⟨by simp [VExpr.LevelWF], ih⟩

theorem natLitArenaExpr_closedN (n k : Nat) : (natLitArenaExpr n).ClosedN k := by
  induction n with
  | zero => trivial
  | succ k ih => exact ⟨trivial, ih⟩

theorem natLitVExpr_injective {m n : Nat} (h : natLitVExpr m = natLitVExpr n) : m = n := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ k => cases h
  | succ j ih =>
      cases n with
      | zero => cases h
      | succ k =>
          simp only [natLitVExpr] at h
          injection h with _ h'
          exact congrArg Nat.succ (ih h')

/-- Parse a non-empty ASCII decimal digit list with saturation at `bound + 1`.
Returns `none` on any non-digit character (malformed NDJSON → REJECT),
`some none` on a valid decimal strictly greater than `bound` (→ DECLINE),
and `some (some n)` when `n ≤ bound`. -/
def parseNatValDigits (bound : Nat) : List Char → Nat → Option (Option Nat)
  | [], acc => if acc ≤ bound then some (some acc) else some none
  | c :: cs, acc =>
      if '0' ≤ c && c ≤ '9' then
        let d := c.toNat - '0'.toNat
        let acc' := if acc > bound then bound + 1 else acc * 10 + d
        parseNatValDigits bound cs acc'
      else
        none

def parseNatValDecimal (bound : Nat) (s : String) : Option (Option Nat) :=
  match s.toList with
  | [] => none
  | cs => parseNatValDigits bound cs 0

theorem parseNatValDigits_overflow (bound : Nat) (cs : List Char) {acc : Nat}
    (hgt : acc > bound) :
    parseNatValDigits bound cs acc = none ∨ parseNatValDigits bound cs acc = some none := by
  induction cs generalizing acc with
  | nil =>
      right
      simp [parseNatValDigits, Nat.not_le.mpr hgt]
  | cons c cs ih =>
      simp only [parseNatValDigits, hgt, ↓reduceIte]
      split
      · exact ih (Nat.lt_succ_self bound)
      · left; rfl

theorem parseNatValDigits_le (bound : Nat) (cs : List Char) (acc n : Nat)
    (h : parseNatValDigits bound cs acc = some (some n)) :
    n ≤ bound ∧ n = cs.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) acc := by
  induction cs generalizing acc with
  | nil =>
      simp only [parseNatValDigits] at h
      split at h
      · cases h; exact ⟨‹_›, rfl⟩
      · cases h
  | cons c cs ih =>
      simp only [parseNatValDigits] at h
      split at h
      · by_cases hgt : acc > bound
        · simp only [hgt, ↓reduceIte] at h
          rcases parseNatValDigits_overflow bound cs (Nat.lt_succ_self bound) with h1 | h1 <;>
            rw [h1] at h <;> cases h
        · simp only [hgt, ↓reduceIte] at h
          exact ih (acc * 10 + (c.toNat - '0'.toNat)) h
      · cases h

theorem parseNatValDecimal_le {bound n : Nat} {s : String}
    (h : parseNatValDecimal bound s = some (some n)) :
    n ≤ bound ∧ n = s.toList.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0 := by
  unfold parseNatValDecimal at h
  cases hcs : s.toList with
  | nil => simp [hcs] at h
  | cons c cs =>
      simp only [hcs] at h
      simpa [hcs] using parseNatValDigits_le bound (c :: cs) 0 n h

/-! ## Raw NDJSON level/expression ASTs before parameter resolution -/

inductive RawLevel where
  | zero
  | succ (l : RawLevel)
  | max (a b : RawLevel)
  | imax (a b : RawLevel)
  | param (name : Lean.Name)
  deriving Repr, Inhabited

inductive RawExpr where
  | bvar (i : Nat)
  | sort (l : RawLevel)
  | const (c : Lean.Name) (ls : List RawLevel)
  | app (f a : RawExpr)
  | lam (A b : RawExpr)
  | forallE (A b : RawExpr)
  | letE (ty val body : RawExpr)
  | natVal (val : Option Nat)
  | unsupported (kind : String)
  deriving Repr, Inhabited

def resolveLevel (params : List Lean.Name) : RawLevel → Except String VLevel
  | .zero => .ok .zero
  | .succ l => return .succ (← resolveLevel params l)
  | .max a b => return .max (← resolveLevel params a) (← resolveLevel params b)
  | .imax a b => return .imax (← resolveLevel params a) (← resolveLevel params b)
  | .param p =>
    match params.idxOf? p with
    | some i => .ok (.param i)
    | none => .error s!"undeclared universe parameter '{p}'"

def resolveExprWithNat (hasNatLits : Bool) (params : List Lean.Name) :
    RawExpr → DecodeOutcome ArenaExpr
  | .bvar i => .ok (.bvar i)
  | .sort l =>
    match resolveLevel params l with
    | .ok vl => .ok (.sort vl)
    | .error e => .rejected e
  | .const c ls =>
    match ls.mapM (resolveLevel params) with
    | .ok vls => .ok (.const c vls)
    | .error e => .rejected e
  | .app f a => do
    let vf ← resolveExprWithNat hasNatLits params f
    let va ← resolveExprWithNat hasNatLits params a
    return .app vf va
  | .lam A b => do
    let vA ← resolveExprWithNat hasNatLits params A
    let vb ← resolveExprWithNat hasNatLits params b
    return .lam vA vb
  | .forallE A b => do
    let vA ← resolveExprWithNat hasNatLits params A
    let vb ← resolveExprWithNat hasNatLits params b
    return .forallE vA vb
  | .letE ty val body => do
    let vty ← resolveExprWithNat hasNatLits params ty
    let vval ← resolveExprWithNat hasNatLits params val
    let vbody ← resolveExprWithNat hasNatLits params body
    return .letE vty vval vbody
  | .natVal n? =>
    if !hasNatLits then
      .declined "Nat literal requires admitted Nat inductive (Nat, Nat.zero, Nat.succ)"
    else
      match n? with
      | none => .declined s!"Nat literal too large for unary translation (n > {natLitUnaryBound})"
      | some n =>
        if n ≤ natLitUnaryBound then .ok (natLitArenaExpr n)
        else .declined s!"Nat literal too large for unary translation (n > {natLitUnaryBound})"
  | .unsupported k => .declined s!"unsupported expression constructor '{k}'"

def resolveExpr (params : List Lean.Name) : RawExpr → DecodeOutcome ArenaExpr :=
  resolveExprWithNat false params

/-! ## Decoded Arena declarations (`thm`, safe non-mutual `def`, and safe `axiom`) -/

/-- A decoded theorem declaration carrying both its zeta-expanded `VExpr`s and its
original `letE`-preserving `ArenaExpr`s with closedness and `zeta` witnesses. -/
structure ArenaTheorem where
  name : Lean.Name
  levelParams : List Lean.Name
  type : VExpr
  value : VExpr
  typeClosed : type.ClosedN 0
  valueClosed : value.ClosedN 0
  rawType : ArenaRawExpr type := ArenaRawExpr.ofVExpr typeClosed
  rawValue : ArenaRawExpr value := ArenaRawExpr.ofVExpr valueClosed

def ArenaTheorem.constantInfo (d : ArenaTheorem) : VConstant :=
  ⟨d.levelParams.length, d.type⟩

/-- Reducibility hints exported on `def` records in lean4export 3.1.0 NDJSON. -/
inductive DefHints where
  | opaque_
  | abbrev_
  | regular (height : Nat)
  deriving Repr, BEq, DecidableEq

/-- A decoded safe, non-mutual definition declaration carrying both its zeta-expanded `VExpr`s
and its original `letE`-preserving `ArenaExpr`s. -/
structure ArenaDef where
  name : Lean.Name
  levelParams : List Lean.Name
  type : VExpr
  value : VExpr
  typeClosed : type.ClosedN 0
  valueClosed : value.ClosedN 0
  rawType : ArenaRawExpr type := ArenaRawExpr.ofVExpr typeClosed
  rawValue : ArenaRawExpr value := ArenaRawExpr.ofVExpr valueClosed
  isOpaque : Bool := false
  hints : DefHints := .regular 0

def ArenaDef.constantInfo (d : ArenaDef) : VConstant :=
  ⟨d.levelParams.length, d.type⟩

/-- The defining δ-unfolding equation `c.{u₀, …, u_{k-1}} ≡ value : type` matching `VDefVal.toDefEq`. -/
def ArenaDef.defEq (d : ArenaDef) : VDefEq :=
  ⟨d.levelParams.length, .const d.name (VLevel.params d.levelParams.length), d.value, d.type⟩

theorem ArenaDef.defEqClosed (d : ArenaDef) :
    d.defEq.lhs.ClosedN 0 ∧ d.defEq.rhs.ClosedN 0 ∧ d.defEq.type.ClosedN 0 :=
  ⟨trivial, d.valueClosed, d.typeClosed⟩

/-- A decoded safe Lean `axiom` declaration (`axiom c.{us} : T`, no proof value). -/
structure ArenaAxiom where
  name : Lean.Name
  levelParams : List Lean.Name
  type : VExpr
  typeClosed : type.ClosedN 0
  rawType : ArenaRawExpr type := ArenaRawExpr.ofVExpr typeClosed

def ArenaAxiom.constantInfo (a : ArenaAxiom) : VConstant :=
  ⟨a.levelParams.length, a.type⟩

/-- Exported type-former claim from an `"inductive"` NDJSON record.
Only `(name, type)` (plus shared block `levelParams`, `numParams`, `isUnsafe`) enters source
block construction; all remaining fields are exported claims verified against the recomputed
`Spec.Block.typeInfo`. -/
structure ArenaInductTypeClaim where
  name : Lean.Name
  levelParams : List Lean.Name
  type : VExpr
  typeClosed : type.ClosedN 0
  rawType : ArenaRawExpr type := ArenaRawExpr.ofVExpr typeClosed
  numParams : Nat
  numIndices : Nat
  numNested : Nat
  all : List Lean.Name
  ctors : List Lean.Name
  isRec : Bool
  isReflexive : Bool
  isUnsafe : Bool

/-- Exported constructor claim from an `"inductive"` NDJSON record.
Only `(name, induct, type)` enters source block construction; `levelParams`, `type` (versus
`InductDecl.ctorType`), `cidx`, `numParams`, `numFields`, `isUnsafe` are verified against
the recomputed `Spec.Block.ctorInfo`. -/
structure ArenaCtorClaim where
  name : Lean.Name
  levelParams : List Lean.Name
  type : VExpr
  typeClosed : type.ClosedN 0
  rawType : ArenaRawExpr type := ArenaRawExpr.ofVExpr typeClosed
  induct : Lean.Name
  cidx : Nat
  numParams : Nat
  numFields : Nat
  isUnsafe : Bool

/-- Exported recursor computation rule claim (`ctor`, `nfields`, `rhs`).
Never used as input to block construction; compared exactly against `Spec.Block.recRules`. -/
structure ArenaRecRuleClaim where
  ctor : Lean.Name
  nfields : Nat
  rhs : VExpr
  rhsClosed : rhs.ClosedN 0
  rawRhs : ArenaRawExpr rhs := ArenaRawExpr.ofVExpr rhsClosed

/-- Exported recursor claim from an `"inductive"` NDJSON record.
Never used as input to block construction; every field is compared exactly against
`Spec.Block.recInfo`. -/
structure ArenaRecClaim where
  name : Lean.Name
  levelParams : List Lean.Name
  type : VExpr
  typeClosed : type.ClosedN 0
  rawType : ArenaRawExpr type := ArenaRawExpr.ofVExpr typeClosed
  all : List Lean.Name
  numParams : Nat
  numIndices : Nat
  numMotives : Nat
  numMinors : Nat
  rules : List ArenaRecRuleClaim
  k : Bool
  isUnsafe : Bool

/-- Source-only view of an inductive block strictly matching `Lean.Declaration.inductDecl` input
(omits `recs`, `rules`, `k`, `isRec`, `isReflexive`, `cidx`, `numFields`, `numIndices`). -/
structure ArenaInductSource where
  levelParams : List Lean.Name
  numParams : Nat
  isUnsafe : Bool
  types : List (Lean.Name × VExpr)
  ctors : List (Lean.Name × Lean.Name × VExpr)

/-- Complete decoded `"inductive"` NDJSON record: carries the source types/constructors alongside
the exported claims (`types`, `ctors`, `recs`) that must match `Spec.Block.blockInfos`. -/
structure ArenaInductBlock where
  types : List ArenaInductTypeClaim
  ctors : List ArenaCtorClaim
  recs : List ArenaRecClaim
  typesNonEmpty : types ≠ []

namespace ArenaInductBlock

def headType (b : ArenaInductBlock) : ArenaInductTypeClaim :=
  match b.types, b.typesNonEmpty with
  | t :: _, _ => t

def primaryName (b : ArenaInductBlock) : Lean.Name :=
  b.headType.name

def source (b : ArenaInductBlock) : ArenaInductSource :=
  let t0 := b.headType
  { levelParams := t0.levelParams
    numParams := t0.numParams
    isUnsafe := b.types.any (·.isUnsafe) || b.ctors.any (·.isUnsafe) || b.recs.any (·.isUnsafe)
    types := b.types.map fun t => (t.name, t.type)
    ctors := b.ctors.map fun c => (c.name, c.induct, c.type) }

def allExportedNames (b : ArenaInductBlock) : List Lean.Name :=
  b.types.map (·.name) ++ b.ctors.map (·.name) ++ b.recs.map (·.name)

/-- Exact structural predicate checking that an exported inductive block is Lean Prelude's
`Nat : Type 0` with constructors `Nat.zero : Nat` and `Nat.succ : Nat → Nat` (and recursor
`Nat.rec` with 2 computation rules). Full well-formedness and recursor verification are
still enforced by `admitInductBlocks5a` / `admitProjInductBlocks`. -/
def isNatInductBlock (b : ArenaInductBlock) : Bool :=
  match b.types, b.ctors, b.recs with
  | [t], [cZero, cSucc], [r] =>
      let tTypeOk := match t.type with | .sort (.succ .zero) => true | _ => false
      let zTypeOk := match cZero.type with | .const n [] => n == natLitTypeName | _ => false
      let sTypeOk := match cSucc.type with
        | .forallE (.const n1 []) (.const n2 []) => n1 == natLitTypeName && n2 == natLitTypeName
        | _ => false
      t.name == natLitTypeName &&
      t.levelParams.isEmpty &&
      tTypeOk &&
      t.numParams == 0 && t.numIndices == 0 && t.numNested == 0 &&
      t.all == [natLitTypeName] &&
      t.ctors == [natLitZeroName, natLitSuccName] &&
      t.isRec == true && t.isReflexive == false && t.isUnsafe == false &&
      cZero.name == natLitZeroName &&
      cZero.induct == natLitTypeName &&
      cZero.levelParams.isEmpty &&
      cZero.cidx == 0 && cZero.numParams == 0 && cZero.numFields == 0 &&
      cZero.isUnsafe == false &&
      zTypeOk &&
      cSucc.name == natLitSuccName &&
      cSucc.induct == natLitTypeName &&
      cSucc.levelParams.isEmpty &&
      cSucc.cidx == 1 && cSucc.numParams == 0 && cSucc.numFields == 1 &&
      cSucc.isUnsafe == false &&
      sTypeOk &&
      r.name == natLitRecName &&
      r.isUnsafe == false &&
      r.rules.length == 2
  | _, _, _ => false

end ArenaInductBlock

/-! ## Canonical quotient records (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) -/

def canonicalQuotTypeV : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (.param 0)))

def canonicalQuotMkTypeV : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.bvar 1) (.app (.app (.const ``Quot [.param 0]) (.bvar 2)) (.bvar 1))))

def canonicalQuotLiftTypeV : VExpr :=
  let rTy := VExpr.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let invTy :=
    VExpr.forallE (.bvar 3)
      (.forallE (.bvar 4)
        (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.const ``Eq [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
            (.app (.bvar 3) (.bvar 1)))))
  .forallE (.sort (.param 0))
    (.forallE rTy
      (.forallE (.sort (.param 1))
        (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE invTy
            (.forallE (.app (.app (.const ``Quot [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 3))))))

def canonicalQuotIndTypeV : VExpr :=
  let rTy := VExpr.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let qTy2 := VExpr.app (.app (.const ``Quot [.param 0]) (.bvar 1)) (.bvar 0)
  let qTy4 := VExpr.app (.app (.const ``Quot [.param 0]) (.bvar 3)) (.bvar 2)
  .forallE (.sort (.param 0))
    (.forallE rTy
      (.forallE (.forallE qTy2 (.sort .zero))
        (.forallE
          (.forallE (.bvar 2)
            (.app (.bvar 1)
              (.app (.app (.app (.const ``Quot.mk [.param 0]) (.bvar 3)) (.bvar 2)) (.bvar 0))))
          (.forallE qTy4 (.app (.bvar 2) (.bvar 0))))))

/-- The four quotient constant names installed atomically by Lean's `add_quot`. -/
def quotFamilyNames : List Lean.Name :=
  [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]

/-- A single exported `"quot"` record (`type`, `ctor`, `lift`, or `ind`). -/
structure ArenaQuotRecord where
  kind : String
  name : Lean.Name
  levelParams : List Lean.Name
  type : VExpr
  typeClosed : type.ClosedN 0

/-- A complete, ordered four-record quotient declaration (`type`, `ctor`, `lift`, `ind`). -/
structure ArenaQuot where
  typeRec : ArenaQuotRecord
  ctorRec : ArenaQuotRecord
  liftRec : ArenaQuotRecord
  indRec : ArenaQuotRecord

/-- A decoded top-level declaration in source order (`thm`, safe non-mutual `def`, safe `axiom`,
safe `inductive` block, or complete four-record `quot` block). -/
inductive ArenaDecl where
  | thm (d : ArenaTheorem)
  | defn (d : ArenaDef)
  | axm (d : ArenaAxiom)
  | induct (b : ArenaInductBlock)
  | quot (q : ArenaQuot)

namespace ArenaDecl

def name : ArenaDecl → Lean.Name
  | .thm d => d.name
  | .defn d => d.name
  | .axm d => d.name
  | .induct b => b.primaryName
  | .quot q => q.typeRec.name

def levelParams : ArenaDecl → List Lean.Name
  | .thm d => d.levelParams
  | .defn d => d.levelParams
  | .axm d => d.levelParams
  | .induct b => b.headType.levelParams
  | .quot q => q.typeRec.levelParams

def type : ArenaDecl → VExpr
  | .thm d => d.type
  | .defn d => d.type
  | .axm d => d.type
  | .induct b => b.headType.type
  | .quot q => q.typeRec.type

def value? : ArenaDecl → Option VExpr
  | .thm d => some d.value
  | .defn d => some d.value
  | .axm _ => none
  | .induct _ => none
  | .quot _ => none

theorem typeClosed : (d : ArenaDecl) → d.type.ClosedN 0
  | .thm d => d.typeClosed
  | .defn d => d.typeClosed
  | .axm d => d.typeClosed
  | .induct b => b.headType.typeClosed
  | .quot q => q.typeRec.typeClosed

theorem valueClosed_of_some : (d : ArenaDecl) → ∀ v, d.value? = some v → v.ClosedN 0
  | .thm d, _, h => by cases h; exact d.valueClosed
  | .defn d, _, h => by cases h; exact d.valueClosed
  | .axm _, _, h => by cases h
  | .induct _, _, h => by cases h
  | .quot _, _, h => by cases h

def rawType : ArenaDecl → ArenaExpr
  | .thm d => d.rawType.expr
  | .defn d => d.rawType.expr
  | .axm d => d.rawType.expr
  | .induct b => b.headType.rawType.expr
  | .quot q => ArenaExpr.ofVExpr q.typeRec.type

def rawValue? : ArenaDecl → Option ArenaExpr
  | .thm d => some d.rawValue.expr
  | .defn d => some d.rawValue.expr
  | .axm _ => none
  | .induct _ => none
  | .quot _ => none

/-- All `letE` typing obligations arising in a declaration's `rawType` and (when present) `rawValue`.
Empty (`[]`) for every let-free declaration, inductive block, and quotient block. -/
def letObligations : ArenaDecl → List LetObligation
  | .thm t =>
      collectLetObligations [] trivial t.rawType.expr t.rawType.closed ++
        collectLetObligations [] trivial t.rawValue.expr t.rawValue.closed
  | .defn d =>
      collectLetObligations [] trivial d.rawType.expr d.rawType.closed ++
        collectLetObligations [] trivial d.rawValue.expr d.rawValue.closed
  | .axm a =>
      collectLetObligations [] trivial a.rawType.expr a.rawType.closed
  | .induct _ => []
  | .quot _ => []

def constantInfo (d : ArenaDecl) : VConstant :=
  ⟨d.levelParams.length, d.type⟩

def defEq? : ArenaDecl → Option VDefEq
  | .thm _ => none
  | .defn d => some d.defEq
  | .axm _ => none
  | .induct _ => none
  | .quot _ => none

theorem defEqClosed : (d : ArenaDecl) → ∀ df, d.defEq? = some df →
    df.lhs.ClosedN 0 ∧ df.rhs.ClosedN 0 ∧ df.type.ClosedN 0
  | .thm _, _, h => by cases h
  | .defn d, _, h => by cases h; exact d.defEqClosed
  | .axm _, _, h => by cases h
  | .induct _, _, h => by cases h
  | .quot _, _, h => by cases h

def isTheorem : ArenaDecl → Bool
  | .thm _ => true
  | .defn _ => false
  | .axm _ => false
  | .induct _ => false
  | .quot _ => false

def isAxiom : ArenaDecl → Bool
  | .axm _ => true
  | _ => false

def isInduct : ArenaDecl → Bool
  | .induct _ => true
  | _ => false

def isQuot : ArenaDecl → Bool
  | .quot _ => true
  | _ => false

end ArenaDecl

structure MetaInfo where
  formatVersion : String := ""
  leanVersion : String := ""
  exporterName : String := ""
  deriving Repr, Inhabited

structure DecodedExport where
  metaInfo : MetaInfo
  decls : List ArenaDecl

/-- Extract theorem declarations (for theorem-only callers). -/
def DecodedExport.theorems (e : DecodedExport) : List ArenaTheorem :=
  e.decls.filterMap fun
    | .thm t => some t
    | .defn _ => none
    | .axm _ => none
    | .induct _ => none
    | .quot _ => none

/-! ## Dense + sparse index tables and NDJSON line decoding -/

structure IndexTable (α : Type) where
  dense : Array (Option α) := #[]
  sparse : Std.HashMap Nat α := {}
  deriving Inhabited

namespace IndexTable

def initWithZero {α : Type} (v0 : α) : IndexTable α :=
  { dense := #[some v0], sparse := {} }

def get? {α : Type} (t : IndexTable α) (idx : Nat) : Option α :=
  if h : idx < t.dense.size then t.dense[idx]
  else t.sparse.get? idx

def insertFresh {α : Type} (t : IndexTable α) (idx : Nat) (val : α) : Except String (IndexTable α) :=
  match t with
  | ⟨dense, sparse⟩ =>
    if h : idx < dense.size then
      match dense[idx] with
      | some _ => .error s!"duplicate table index {idx}"
      | none => .ok ⟨dense.set idx (some val) h, sparse⟩
    else if idx == dense.size then
      if sparse.contains idx then .error s!"duplicate table index {idx}"
      else .ok ⟨dense.push (some val), sparse⟩
    else
      if sparse.contains idx then .error s!"duplicate table index {idx}"
      else .ok ⟨dense, sparse.insert idx val⟩

end IndexTable

/-- Maximum unshared AST node count permitted for a decoded declaration expression (pre- and
post-zeta expansion). Catches DAG-sharing and let-chain blowups in O(N) time before tree-shaped
`resolveExprWithNat`, `closedNBool`, `zeta`, or `exprApart` traversals can exhaust memory. -/
def maxDecodedTreeNodes : Nat := 65536

def capDecodedTreeSize (n : Nat) : Nat :=
  min (maxDecodedTreeNodes + 1) n

/-- Capped post-zeta AST node count of an `ArenaExpr`, computed without allocating the expanded
`VExpr`. Stops as soon as any subexpression or let-binding value exceeds `limit`. -/
def zetaSizeCapped (limit : Nat) (env : List Nat) : ArenaExpr → Nat
  | .bvar i => (env[i]?).getD 1
  | .sort _ | .const _ _ => 1
  | .app f a =>
    let sf := zetaSizeCapped limit env f
    if sf > limit then limit + 1
    else
      let sa := zetaSizeCapped (limit - sf) env a
      if sf + sa ≥ limit then limit + 1 else sf + sa + 1
  | .lam A b | .forallE A b =>
    let sA := zetaSizeCapped limit env A
    if sA > limit then limit + 1
    else
      let sb := zetaSizeCapped (limit - sA) (1 :: env) b
      if sA + sb ≥ limit then limit + 1 else sA + sb + 1
  | .letE A v b =>
    let sA := zetaSizeCapped limit env A
    if sA > limit then limit + 1
    else
      let sv := zetaSizeCapped limit env v
      if sv > limit then limit + 1
      else zetaSizeCapped limit (sv :: env) b

/-- Streaming buffer for the four lean4export `"quot"` records (`type`, `ctor`, `lift`, `ind`). -/
structure QuotBuffer where
  seenMask : UInt8 := 0
  outOfOrder : Bool := false
  typeRec? : Option ArenaQuotRecord := none
  ctorRec? : Option ArenaQuotRecord := none
  liftRec? : Option ArenaQuotRecord := none
  indRec? : Option ArenaQuotRecord := none
  deriving Inhabited

def QuotBuffer.isPending (qb : QuotBuffer) : Bool :=
  qb.seenMask != 0 && qb.seenMask != 15

structure DecodeState where
  names : IndexTable Lean.Name := IndexTable.initWithZero .anonymous
  levels : IndexTable RawLevel := IndexTable.initWithZero .zero
  exprs : IndexTable RawExpr := {}
  exprSizes : IndexTable Nat := {}
  seenDecls : List Lean.Name := []
  hasNatLits : Bool := false
  quotBuf : QuotBuffer := {}
  hasMeta : Bool := false
  metaInfo : MetaInfo := {}
  lineNo : Nat := 0
  deriving Inhabited

def expectObj : JVal → Except String (Array (String × JVal))
  | .obj fs => .ok fs
  | _ => .error "expected JSON object"

def expectNat : JVal → Except String Nat
  | .nat n => .ok n
  | _ => .error "expected JSON non-negative integer"

def expectBool : JVal → Except String Bool
  | .bool b => .ok b
  | _ => .error "expected JSON boolean"

def expectStr : JVal → Except String String
  | .str s => .ok s
  | _ => .error "expected JSON string"

def expectArr : JVal → Except String (Array JVal)
  | .arr xs => .ok xs
  | _ => .error "expected JSON array"

def reqField (fs : Array (String × JVal)) (k : String) : Except String JVal :=
  match JVal.getField? fs k with
  | some v => .ok v
  | none => .error s!"missing required field '{k}'"

def checkExactKeys (fs : Array (String × JVal)) (expected : Nat) : Except String Unit :=
  if fs.size == expected then .ok ()
  else .error s!"unexpected number of keys in JSON object (got {fs.size}, expected {expected})"

def lookupName (st : DecodeState) (idx : Nat) : Except String Lean.Name :=
  match st.names.get? idx with
  | some n => .ok n
  | none => .error s!"undefined name index {idx}"

def lookupLevel (st : DecodeState) (idx : Nat) : Except String RawLevel :=
  match st.levels.get? idx with
  | some l => .ok l
  | none => .error s!"undefined level index {idx}"

def lookupExpr (st : DecodeState) (idx : Nat) : Except String RawExpr :=
  match st.exprs.get? idx with
  | some e => .ok e
  | none => .error s!"undefined expression index {idx}"

def lookupExprWithSize (st : DecodeState) (idx : Nat) : Except String (RawExpr × Nat) :=
  match st.exprs.get? idx with
  | some e => .ok (e, (st.exprSizes.get? idx).getD 1)
  | none => .error s!"undefined expression index {idx}"

def decodeNameList (st : DecodeState) (v : JVal) : Except String (List Lean.Name) := do
  let xs ← expectArr v
  let mut acc : Array Lean.Name := Array.emptyWithCapacity xs.size
  for item in xs do
    acc := acc.push (← lookupName st (← expectNat item))
  return acc.toList

def decodeLevelList (st : DecodeState) (v : JVal) : Except String (List RawLevel) := do
  let xs ← expectArr v
  let mut acc : Array RawLevel := Array.emptyWithCapacity xs.size
  for item in xs do
    acc := acc.push (← lookupLevel st (← expectNat item))
  return acc.toList

def checkBinderInfo (v : JVal) : Except String Unit := do
  match ← expectStr v with
  | "default" | "implicit" | "strictImplicit" | "instImplicit" => .ok ()
  | s => .error s!"unknown binderInfo '{s}'"

def semverNumeric (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit && (s == "0" || s.front != '0')

def semverAlnum (s : String) : Bool :=
  !s.isEmpty && s.all fun c => c.isAlphanum || c == '-'

def isSemver (v : String) : Bool :=
  let coreOk (core : String) : Bool :=
    let (main, pre) :=
      match core.splitOn "-" with
      | m :: p :: rest => (m, some (String.intercalate "-" (p :: rest)))
      | _ => (core, none)
    (match main.splitOn "." with
     | [a, b, c] => semverNumeric a && semverNumeric b && semverNumeric c
     | _ => false) &&
    (match pre with
     | none => true
     | some p => (p.splitOn ".").all fun i => semverAlnum i &&
         (i.any (fun c => !c.isDigit) || semverNumeric i))
  match v.splitOn "+" with
  | [core] => coreOk core
  | [core, build] => coreOk core && (build.splitOn ".").all semverAlnum
  | _ => false

def strField? (fs : Array (String × JVal)) (k : String) : Option String :=
  match JVal.getField? fs k with
  | some (.str s) => some s
  | _ => none

def strFieldsExactly (v : Option JVal) (ks : List String) : Bool :=
  match v with
  | some (.obj fs) => fs.size == ks.length && ks.all fun k => (strField? fs k).isSome
  | _ => false

def hasDuplicateNames : List Lean.Name → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDuplicateNames xs

def parseDefHints (v : JVal) : Except String DefHints :=
  match v with
  | .str "opaque" => .ok .opaque_
  | .str "abbrev" => .ok .abbrev_
  | .obj fs => do
    checkExactKeys fs 1
    let h ← expectNat (← reqField fs "regular")
    .ok (.regular h)
  | _ => .error "invalid definition hints"

def checkDefHints (v : JVal) : Except String Unit := do
  let _ ← parseDefHints v
  .ok ()

def hasLetE : ArenaExpr → Bool
  | .bvar _ | .sort _ | .const _ _ => false
  | .app f a | .lam f a | .forallE f a => hasLetE f || hasLetE a
  | .letE _ _ _ => true

/-- Structural Boolean equality on `VLevel` (no orphan `BEq` instance). -/
def vlevelEqB : VLevel → VLevel → Bool
  | .zero, .zero => true
  | .succ a, .succ b => vlevelEqB a b
  | .max a₁ a₂, .max b₁ b₂ => vlevelEqB a₁ b₁ && vlevelEqB a₂ b₂
  | .imax a₁ a₂, .imax b₁ b₂ => vlevelEqB a₁ b₁ && vlevelEqB a₂ b₂
  | .param i, .param j => i == j
  | _, _ => false

/-- Structural Boolean equality on `VExpr` (no orphan `BEq` instance). -/
def vexprEqB : VExpr → VExpr → Bool
  | .bvar i, .bvar j => i == j
  | .sort u, .sort v => vlevelEqB u v
  | .const c₁ ls₁, .const c₂ ls₂ =>
    c₁ == c₂ && ls₁.length == ls₂.length && (ls₁.zip ls₂).all fun (a, b) => vlevelEqB a b
  | .app f₁ a₁, .app f₂ a₂ => vexprEqB f₁ f₂ && vexprEqB a₁ a₂
  | .lam A₁ b₁, .lam A₂ b₂ => vexprEqB A₁ A₂ && vexprEqB b₁ b₂
  | .forallE A₁ b₁, .forallE A₂ b₂ => vexprEqB A₁ A₂ && vexprEqB b₁ b₂
  | _, _ => false

/-- Strict direct resolver for quotient types: performs no zeta reduction or literal expansion,
so any `letE`, `natVal`, `proj`, or unsupported constructor is immediately rejected as non-canonical. -/
def resolveRawQuotExpr (params : List Lean.Name) : RawExpr → Except String VExpr
  | .bvar i => .ok (.bvar i)
  | .sort l => return .sort (← resolveLevel params l)
  | .const c ls => return .const c (← ls.mapM (resolveLevel params))
  | .app f a => return .app (← resolveRawQuotExpr params f) (← resolveRawQuotExpr params a)
  | .lam A b => return .lam (← resolveRawQuotExpr params A) (← resolveRawQuotExpr params b)
  | .forallE A b => return .forallE (← resolveRawQuotExpr params A) (← resolveRawQuotExpr params b)
  | .letE _ _ _ => .error "non-canonical letE inside quotient type"
  | .natVal _ => .error "non-canonical natVal inside quotient type"
  | .unsupported k => .error s!"non-canonical '{k}' inside quotient type"

/-- Validate a single exported `"quot"` record and advance `QuotBuffer`.
- Non-canonical kind/name/universe count/type, duplicate universe params, duplicate quot record, or
  any quotient family name already taken in `seenDecls` are REJECTED (exit 1).
- Reordered valid canonical records (not in `type`, `ctor`, `lift`, `ind` order) are DECLINED (exit 2)
  once all four distinct kinds are seen; partial sequences decline at the next declaration or EOF. -/
def stepQuotBuffer (qb : QuotBuffer) (seenDecls : List Lean.Name)
    (kind : String) (name : Lean.Name) (levelParams : List Lean.Name)
    (rawType : RawExpr) (tySz : Nat) :
    DecodeOutcome (QuotBuffer × Option ArenaQuot) :=
  let spec? : Option (UInt8 × UInt8 × Lean.Name × Nat × VExpr) :=
    match kind with
    | "type" => some (1, 0, ``Quot, 1, canonicalQuotTypeV)
    | "ctor" => some (2, 1, ``Quot.mk, 1, canonicalQuotMkTypeV)
    | "lift" => some (4, 3, ``Quot.lift, 2, canonicalQuotLiftTypeV)
    | "ind"  => some (8, 7, ``Quot.ind, 1, canonicalQuotIndTypeV)
    | _ => none
  match spec? with
  | none => .rejected s!"invalid quot kind '{kind}'"
  | some (bit, expectedPrev, expectedName, expectedUvars, expectedType) =>
    if (qb.seenMask &&& bit) != 0 then
      .rejected s!"duplicate quot record for kind '{kind}'"
    else if quotFamilyNames.any (seenDecls.contains ·) then
      .rejected s!"quotient constant name already declared before quot '{kind}'"
    else if hasDuplicateNames levelParams then
      .rejected s!"duplicate universe parameter in quot '{kind}'"
    else if levelParams.length != expectedUvars then
      .rejected s!"quot '{kind}' universe count mismatch (got {levelParams.length}, expected {expectedUvars})"
    else if name != expectedName then
      .rejected s!"quot '{kind}' name '{name}' differs from canonical '{expectedName}'"
    else if tySz > 256 then
      .rejected s!"quot '{kind}' type disagrees with Lean's canonical type"
    else
      match resolveRawQuotExpr levelParams rawType with
      | .error e => .rejected e
      | .ok ty =>
        if hcl : closedN 0 ty = true then
          if !vexprEqB ty expectedType then
            .rejected s!"quot '{kind}' type disagrees with Lean's canonical type"
          else
            let rec_ : ArenaQuotRecord := ⟨kind, name, levelParams, ty, (closedN_iff 0 ty).mp hcl⟩
            let newMask := qb.seenMask ||| bit
            let outOfOrder' := qb.outOfOrder || (qb.seenMask != expectedPrev)
            let qb' : QuotBuffer :=
              match kind with
              | "type" => { qb with seenMask := newMask, outOfOrder := outOfOrder', typeRec? := some rec_ }
              | "ctor" => { qb with seenMask := newMask, outOfOrder := outOfOrder', ctorRec? := some rec_ }
              | "lift" => { qb with seenMask := newMask, outOfOrder := outOfOrder', liftRec? := some rec_ }
              | _      => { qb with seenMask := newMask, outOfOrder := outOfOrder', indRec? := some rec_ }
            if newMask == 15 then
              if outOfOrder' then
                .declined "reordered quotient records (expected type, ctor, lift, ind)"
              else
                match qb'.typeRec?, qb'.ctorRec?, qb'.liftRec?, qb'.indRec? with
                | some r1, some r2, some r3, some r4 => .ok (qb', some ⟨r1, r2, r3, r4⟩)
                | _, _, _, _ => .declined "incomplete quotient block"
            else
              .ok (qb', none)
        else
          .rejected s!"quot '{kind}' type has loose bound variable"

def decodeClosedNoLetWithNat (hasNatLits : Bool) (levelParams : List Lean.Name)
    (raw : RawExpr) (label : String) :
    DecodeOutcome (Σ e : VExpr, PLift (e.ClosedN 0) × ArenaRawExpr e) :=
  match resolveExprWithNat hasNatLits levelParams raw with
  | .declined r => .declined r
  | .rejected e => .rejected e
  | .ok rawE =>
    if hasLetE rawE then
      .declined s!"unsupported letE inside inductive record ({label})"
    else if hcl : rawE.closedNBool 0 = true then
      have hRawCl : rawE.ClosedN 0 := (ArenaExpr.closedNBool_iff 0 rawE).mp hcl
      let v := zeta rawE
      .ok ⟨v, ⟨zeta_closedN hRawCl⟩, ⟨rawE, hRawCl, rfl⟩⟩
    else
      .rejected s!"{label} has loose bound variable"

def decodeClosedNoLet (levelParams : List Lean.Name) (raw : RawExpr) (label : String) :
    DecodeOutcome (Σ e : VExpr, PLift (e.ClosedN 0) × ArenaRawExpr e) :=
  decodeClosedNoLetWithNat false levelParams raw label

def decodeInductTypeClaim (st : DecodeState) (v : JVal) : DecodeOutcome ArenaInductTypeClaim :=
  match (do
    let tfs ← expectObj v
    checkExactKeys tfs 11
    let name ← lookupName st (← expectNat (← reqField tfs "name"))
    let levelParams ← decodeNameList st (← reqField tfs "levelParams")
    let (rawType, tySz) ← lookupExprWithSize st (← expectNat (← reqField tfs "type"))
    let numParams ← expectNat (← reqField tfs "numParams")
    let numIndices ← expectNat (← reqField tfs "numIndices")
    let numNested ← expectNat (← reqField tfs "numNested")
    let all ← decodeNameList st (← reqField tfs "all")
    let ctors ← decodeNameList st (← reqField tfs "ctors")
    let isRec ← expectBool (← reqField tfs "isRec")
    let isReflexive ← expectBool (← reqField tfs "isReflexive")
    let isUnsafe ← expectBool (← reqField tfs "isUnsafe")
    if hasDuplicateNames levelParams then
      .error s!"duplicate universe parameter in inductive type '{name}'"
    pure (name, levelParams, rawType, tySz, numParams, numIndices, numNested, all, ctors,
      isRec, isReflexive, isUnsafe)) with
  | .error e => .rejected e
  | .ok (name, levelParams, rawType, tySz, numParams, numIndices, numNested, all, ctors,
      isRec, isReflexive, isUnsafe) =>
    if isUnsafe then
      .declined s!"unsupported unsafe inductive type '{name}'"
    else if tySz > maxDecodedTreeNodes then
      .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in inductive type '{name}'"
    else
      match decodeClosedNoLetWithNat st.hasNatLits levelParams rawType s!"inductive type '{name}'" with
      | .declined r => .declined r
      | .rejected e => .rejected e
      | .ok ⟨ty, ⟨hcl⟩, rawTy⟩ =>
        .ok {
          name := name
          levelParams := levelParams
          type := ty
          typeClosed := hcl
          rawType := rawTy
          numParams := numParams
          numIndices := numIndices
          numNested := numNested
          all := all
          ctors := ctors
          isRec := isRec
          isReflexive := isReflexive
          isUnsafe := isUnsafe
        }

def decodeCtorClaim (st : DecodeState) (v : JVal) : DecodeOutcome ArenaCtorClaim :=
  match (do
    let cfs ← expectObj v
    checkExactKeys cfs 8
    let name ← lookupName st (← expectNat (← reqField cfs "name"))
    let levelParams ← decodeNameList st (← reqField cfs "levelParams")
    let (rawType, tySz) ← lookupExprWithSize st (← expectNat (← reqField cfs "type"))
    let induct ← lookupName st (← expectNat (← reqField cfs "induct"))
    let cidx ← expectNat (← reqField cfs "cidx")
    let numParams ← expectNat (← reqField cfs "numParams")
    let numFields ← expectNat (← reqField cfs "numFields")
    let isUnsafe ← expectBool (← reqField cfs "isUnsafe")
    if hasDuplicateNames levelParams then
      .error s!"duplicate universe parameter in constructor '{name}'"
    pure (name, levelParams, rawType, tySz, induct, cidx, numParams, numFields, isUnsafe)) with
  | .error e => .rejected e
  | .ok (name, levelParams, rawType, tySz, induct, cidx, numParams, numFields, isUnsafe) =>
    if isUnsafe then
      .declined s!"unsupported unsafe constructor '{name}'"
    else if tySz > maxDecodedTreeNodes then
      .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in constructor '{name}'"
    else
      match decodeClosedNoLetWithNat st.hasNatLits levelParams rawType s!"constructor '{name}'" with
      | .declined r => .declined r
      | .rejected e => .rejected e
      | .ok ⟨ty, ⟨hcl⟩, rawTy⟩ =>
        .ok {
          name := name
          levelParams := levelParams
          type := ty
          typeClosed := hcl
          rawType := rawTy
          induct := induct
          cidx := cidx
          numParams := numParams
          numFields := numFields
          isUnsafe := isUnsafe
        }

def decodeRecRuleClaim (st : DecodeState) (recLps : List Lean.Name) (recName : Lean.Name)
    (v : JVal) : DecodeOutcome ArenaRecRuleClaim :=
  match (do
    let rfs ← expectObj v
    checkExactKeys rfs 3
    let ctor ← lookupName st (← expectNat (← reqField rfs "ctor"))
    let nfields ← expectNat (← reqField rfs "nfields")
    let (rawRhs, rhsSz) ← lookupExprWithSize st (← expectNat (← reqField rfs "rhs"))
    pure (ctor, nfields, rawRhs, rhsSz)) with
  | .error e => .rejected e
  | .ok (ctor, nfields, rawRhs, rhsSz) =>
    if rhsSz > maxDecodedTreeNodes then
      .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in recursor rule '{recName}'/'{ctor}'"
    else
      match decodeClosedNoLetWithNat st.hasNatLits recLps rawRhs s!"recursor rule '{recName}'/'{ctor}'" with
      | .declined r => .declined r
      | .rejected e => .rejected e
      | .ok ⟨rhs, ⟨hcl⟩, rawR⟩ =>
        .ok { ctor := ctor, nfields := nfields, rhs := rhs, rhsClosed := hcl, rawRhs := rawR }

def decodeRecClaim (st : DecodeState) (v : JVal) : DecodeOutcome ArenaRecClaim :=
  match (do
    let rfs ← expectObj v
    checkExactKeys rfs 11
    let name ← lookupName st (← expectNat (← reqField rfs "name"))
    let levelParams ← decodeNameList st (← reqField rfs "levelParams")
    let (rawType, tySz) ← lookupExprWithSize st (← expectNat (← reqField rfs "type"))
    let all ← decodeNameList st (← reqField rfs "all")
    let numParams ← expectNat (← reqField rfs "numParams")
    let numIndices ← expectNat (← reqField rfs "numIndices")
    let numMotives ← expectNat (← reqField rfs "numMotives")
    let numMinors ← expectNat (← reqField rfs "numMinors")
    let rawRules ← expectArr (← reqField rfs "rules")
    let k ← expectBool (← reqField rfs "k")
    let isUnsafe ← expectBool (← reqField rfs "isUnsafe")
    if hasDuplicateNames levelParams then
      .error s!"duplicate universe parameter in recursor '{name}'"
    pure (name, levelParams, rawType, tySz, all, numParams, numIndices, numMotives, numMinors,
      rawRules, k, isUnsafe)) with
  | .error e => .rejected e
  | .ok (name, levelParams, rawType, tySz, all, numParams, numIndices, numMotives, numMinors,
      rawRules, k, isUnsafe) =>
    if isUnsafe then
      .declined s!"unsupported unsafe recursor '{name}'"
    else if tySz > maxDecodedTreeNodes then
      .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in recursor '{name}'"
    else
      match decodeClosedNoLetWithNat st.hasNatLits levelParams rawType s!"recursor '{name}'" with
      | .declined r => .declined r
      | .rejected e => .rejected e
      | .ok ⟨ty, ⟨hcl⟩, rawTy⟩ =>
        let rec goRules : List JVal → List ArenaRecRuleClaim → DecodeOutcome (List ArenaRecRuleClaim)
          | [], acc => .ok acc.reverse
          | x :: xs, acc =>
            match decodeRecRuleClaim st levelParams name x with
            | .declined r => .declined r
            | .rejected e => .rejected e
            | .ok rl => goRules xs (rl :: acc)
        match goRules rawRules.toList [] with
        | .declined r => .declined r
        | .rejected e => .rejected e
        | .ok rules =>
          .ok {
            name := name
            levelParams := levelParams
            type := ty
            typeClosed := hcl
            rawType := rawTy
            all := all
            numParams := numParams
            numIndices := numIndices
            numMotives := numMotives
            numMinors := numMinors
            rules := rules
            k := k
            isUnsafe := isUnsafe
          }

def mapDecodeOutcome {α β : Type} (f : α → DecodeOutcome β) : List α → DecodeOutcome (List β)
  | [] => .ok []
  | x :: xs =>
    match f x with
    | .declined r => .declined r
    | .rejected e => .rejected e
    | .ok y =>
      match mapDecodeOutcome f xs with
      | .declined r => .declined r
      | .rejected e => .rejected e
      | .ok ys => .ok (y :: ys)

def decodeRecord (st : DecodeState) (val : JVal) :
    DecodeOutcome (DecodeState × Option ArenaDecl) :=
  match expectObj val with
  | .error e => .rejected e
  | .ok fs =>
    if let some mv := JVal.getField? fs "meta" then
      if st.lineNo != 1 then .rejected "a meta record after the first line"
      else if fs.size != 1 then .rejected "unexpected keys alongside meta"
      else
        match mv with
        | .obj mfs =>
          match JVal.getField? mfs "format" with
          | some (.obj ffs) =>
            match strField? ffs "version" with
            | some v =>
              if !isSemver v then .rejected "malformed meta.format.version"
              else if v != "3.1.0" then
                .declined s!"unsupported lean4export NDJSON format version '{v}' (expected 3.1.0)"
              else if mfs.size == 3 && strFieldsExactly (some (.obj ffs)) ["version"] &&
                  strFieldsExactly (JVal.getField? mfs "exporter") ["name", "version"] &&
                  strFieldsExactly (JVal.getField? mfs "lean") ["githash", "version"] then
                let leanVer := match JVal.getField? mfs "lean" with
                  | some (.obj lfs) => (strField? lfs "version").getD ""
                  | _ => ""
                let expNm := match JVal.getField? mfs "exporter" with
                  | some (.obj efs) => (strField? efs "name").getD ""
                  | _ => ""
                .ok ({ st with
                  hasMeta := true,
                  metaInfo := { formatVersion := v, leanVersion := leanVer, exporterName := expNm }
                }, none)
              else .rejected "malformed meta record"
            | none => .rejected "malformed meta.format.version"
          | _ => .rejected "malformed meta.format.version"
        | _ => .rejected "malformed meta record"
    else if !st.hasMeta then
      .rejected "export does not begin with its meta record"
    else if let some inV := JVal.getField? fs "in" then
      match (do
        checkExactKeys fs 2
        let idx ← expectNat inV
        if idx ≥ 2 ^ 64 then .error "name index >= 2^64"
        let nm ←
          if let some strV := JVal.getField? fs "str" then
            let sfs ← expectObj strV
            checkExactKeys sfs 2
            let pre ← lookupName st (← expectNat (← reqField sfs "pre"))
            let s ← expectStr (← reqField sfs "str")
            if s.any (· == '\x00') then .error "NUL inside a name component"
            pure (Lean.Name.str pre s)
          else if let some numV := JVal.getField? fs "num" then
            let nfs ← expectObj numV
            checkExactKeys nfs 2
            let pre ← lookupName st (← expectNat (← reqField nfs "pre"))
            let i ← expectNat (← reqField nfs "i")
            pure (Lean.Name.num pre i)
          else .error "name record missing 'str' or 'num'"
        let names' ← st.names.insertFresh idx nm
        pure ({ st with names := names' }, (none : Option ArenaDecl))) with
      | .ok r => .ok r
      | .error e => .rejected e
    else if let some ilV := JVal.getField? fs "il" then
      match (do
        checkExactKeys fs 2
        let idx ← expectNat ilV
        if idx ≥ 2 ^ 64 then .error "level index >= 2^64"
        let lvl : RawLevel ←
          if let some sv := JVal.getField? fs "succ" then
            pure (RawLevel.succ (← lookupLevel st (← expectNat sv)))
          else if let some mv := JVal.getField? fs "max" then
            let arr ← expectArr mv
            if arr.size != 2 then .error "level 'max' requires 2 elements"
            else pure (RawLevel.max (← lookupLevel st (← expectNat arr[0]!))
                            (← lookupLevel st (← expectNat arr[1]!)))
          else if let some imv := JVal.getField? fs "imax" then
            let arr ← expectArr imv
            if arr.size != 2 then .error "level 'imax' requires 2 elements"
            else pure (RawLevel.imax (← lookupLevel st (← expectNat arr[0]!))
                             (← lookupLevel st (← expectNat arr[1]!)))
          else if let some pv := JVal.getField? fs "param" then
            pure (RawLevel.param (← lookupName st (← expectNat pv)))
          else .error "level record missing 'succ'/'max'/'imax'/'param'"
        let lvls' ← st.levels.insertFresh idx lvl
        pure ({ st with levels := lvls' }, (none : Option ArenaDecl))) with
      | .ok r => .ok r
      | .error e => .rejected e
    else if let some ieV := JVal.getField? fs "ie" then
      match (do
        checkExactKeys fs 2
        let idx ← expectNat ieV
        if idx ≥ 2 ^ 64 then .error "expression index >= 2^64"
        let (expr, sz) : RawExpr × Nat ←
          if let some bv := JVal.getField? fs "bvar" then
            let i ← expectNat bv
            if i > 1048574 then .error "invalid bvar index"
            pure (RawExpr.bvar i, 1)
          else if let some sv := JVal.getField? fs "sort" then
            pure (RawExpr.sort (← lookupLevel st (← expectNat sv)), 1)
          else if let some cv := JVal.getField? fs "const" then
            let cfs ← expectObj cv
            checkExactKeys cfs 2
            let nm ← lookupName st (← expectNat (← reqField cfs "name"))
            let us ← decodeLevelList st (← reqField cfs "us")
            pure (RawExpr.const nm us, 1)
          else if let some av := JVal.getField? fs "app" then
            let afs ← expectObj av
            checkExactKeys afs 2
            let (fn, sFn) ← lookupExprWithSize st (← expectNat (← reqField afs "fn"))
            let (arg, sArg) ← lookupExprWithSize st (← expectNat (← reqField afs "arg"))
            pure (RawExpr.app fn arg, capDecodedTreeSize (sFn + sArg + 1))
          else if let some lv := JVal.getField? fs "lam" then
            let lfs ← expectObj lv
            checkExactKeys lfs 4
            let _ ← lookupName st (← expectNat (← reqField lfs "name"))
            let (ty, sTy) ← lookupExprWithSize st (← expectNat (← reqField lfs "type"))
            let (body, sBody) ← lookupExprWithSize st (← expectNat (← reqField lfs "body"))
            checkBinderInfo (← reqField lfs "binderInfo")
            pure (RawExpr.lam ty body, capDecodedTreeSize (sTy + sBody + 1))
          else if let some fv := JVal.getField? fs "forallE" then
            let ffs ← expectObj fv
            checkExactKeys ffs 4
            let _ ← lookupName st (← expectNat (← reqField ffs "name"))
            let (ty, sTy) ← lookupExprWithSize st (← expectNat (← reqField ffs "type"))
            let (body, sBody) ← lookupExprWithSize st (← expectNat (← reqField ffs "body"))
            checkBinderInfo (← reqField ffs "binderInfo")
            pure (RawExpr.forallE ty body, capDecodedTreeSize (sTy + sBody + 1))
          else if let some mdV := JVal.getField? fs "mdata" then
            let mfs ← expectObj mdV
            checkExactKeys mfs 2
            let _ ← expectObj (← reqField mfs "data")
            lookupExprWithSize st (← expectNat (← reqField mfs "expr"))
          else if let some ltV := JVal.getField? fs "letE" then
            let ltfs ← expectObj ltV
            checkExactKeys ltfs 5
            let _ ← lookupName st (← expectNat (← reqField ltfs "name"))
            let (ty, sTy) ← lookupExprWithSize st (← expectNat (← reqField ltfs "type"))
            let (val, sVal) ← lookupExprWithSize st (← expectNat (← reqField ltfs "value"))
            let (body, sBody) ← lookupExprWithSize st (← expectNat (← reqField ltfs "body"))
            let _ ← expectBool (← reqField ltfs "nondep")
            pure (RawExpr.letE ty val body, capDecodedTreeSize (sTy + sVal + sBody + 1))
          else if let some nv := JVal.getField? fs "natVal" then
            let s ← expectStr nv
            match parseNatValDecimal natLitUnaryBound s with
            | none => .error s!"invalid natVal literal '{s}'"
            | some (some n) => pure (RawExpr.natVal (some n), capDecodedTreeSize (2 * n + 1))
            | some none => pure (RawExpr.natVal none, 1)
          else if let some sv := JVal.getField? fs "strVal" then
            let _ ← expectStr sv
            pure (RawExpr.unsupported "strVal", 1)
          else if let some pv := JVal.getField? fs "proj" then
            let pfs ← expectObj pv
            checkExactKeys pfs 3
            let _ ← lookupName st (← expectNat (← reqField pfs "typeName"))
            let _ ← expectNat (← reqField pfs "idx")
            let _ ← lookupExpr st (← expectNat (← reqField pfs "struct"))
            pure (RawExpr.unsupported "proj", 1)
          else .error "expression record missing recognized constructor key"
        let exprs' ← st.exprs.insertFresh idx expr
        let sizes' ← st.exprSizes.insertFresh idx sz
        pure ({ st with exprs := exprs', exprSizes := sizes' }, (none : Option ArenaDecl))) with
      | .ok r => .ok r
      | .error e => .rejected e
    else if let some thV := JVal.getField? fs "thm" then
      match (do
        checkExactKeys fs 1
        let tfs ← expectObj thV
        checkExactKeys tfs 5
        let name ← lookupName st (← expectNat (← reqField tfs "name"))
        let levelParams ← decodeNameList st (← reqField tfs "levelParams")
        let (rawType, tySz) ← lookupExprWithSize st (← expectNat (← reqField tfs "type"))
        let (rawValue, valSz) ← lookupExprWithSize st (← expectNat (← reqField tfs "value"))
        let _ ← decodeNameList st (← reqField tfs "all")
        if hasDuplicateNames levelParams then
          .error s!"duplicate universe parameter in theorem '{name}'"
        if st.seenDecls.contains name then
          .error s!"duplicate declaration name '{name}'"
        pure (name, levelParams, rawType, tySz, rawValue, valSz)) with
      | .error e => .rejected e
      | .ok (name, levelParams, rawType, tySz, rawValue, valSz) =>
        if st.quotBuf.isPending then
          .declined "partial or interleaved quotient records"
        else if tySz > maxDecodedTreeNodes then
          .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in theorem '{name}' type"
        else if valSz > maxDecodedTreeNodes then
          .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in theorem '{name}' value"
        else
          match resolveExprWithNat st.hasNatLits levelParams rawType,
                resolveExprWithNat st.hasNatLits levelParams rawValue with
          | .declined r, _ => .declined r
          | _, .declined r => .declined r
          | .rejected e, _ => .rejected e
          | _, .rejected e => .rejected e
          | .ok rawTy, .ok rawVal =>
            if hty : rawTy.closedNBool 0 = true then
              if hval : rawVal.closedNBool 0 = true then
                if zetaSizeCapped maxDecodedTreeNodes [] rawTy > maxDecodedTreeNodes then
                  .declined s!"zeta-expanded expression exceeds limit ({maxDecodedTreeNodes} nodes) in theorem '{name}' type"
                else if zetaSizeCapped maxDecodedTreeNodes [] rawVal > maxDecodedTreeNodes then
                  .declined s!"zeta-expanded expression exceeds limit ({maxDecodedTreeNodes} nodes) in theorem '{name}' value"
                else
                  have hRawTyCl : rawTy.ClosedN 0 := (ArenaExpr.closedNBool_iff 0 rawTy).mp hty
                  have hRawValCl : rawVal.ClosedN 0 := (ArenaExpr.closedNBool_iff 0 rawVal).mp hval
                  let ty := zeta rawTy
                  let val := zeta rawVal
                  let thm : ArenaTheorem := {
                    name := name
                    levelParams := levelParams
                    type := ty
                    value := val
                    typeClosed := zeta_closedN hRawTyCl
                    valueClosed := zeta_closedN hRawValCl
                    rawType := ⟨rawTy, hRawTyCl, rfl⟩
                    rawValue := ⟨rawVal, hRawValCl, rfl⟩
                  }
                  .ok ({ st with seenDecls := name :: st.seenDecls }, some (.thm thm))
              else .rejected s!"theorem '{name}' value has loose bound variable"
            else .rejected s!"theorem '{name}' type has loose bound variable"
    else if let some defV := JVal.getField? fs "def" then
      match (do
        checkExactKeys fs 1
        let dfs ← expectObj defV
        checkExactKeys dfs 7
        let name ← lookupName st (← expectNat (← reqField dfs "name"))
        let levelParams ← decodeNameList st (← reqField dfs "levelParams")
        let (rawType, tySz) ← lookupExprWithSize st (← expectNat (← reqField dfs "type"))
        let (rawValue, valSz) ← lookupExprWithSize st (← expectNat (← reqField dfs "value"))
        let hints ← parseDefHints (← reqField dfs "hints")
        let safety ← expectStr (← reqField dfs "safety")
        let allNames ← decodeNameList st (← reqField dfs "all")
        if safety != "safe" && safety != "unsafe" && safety != "partial" then
          .error s!"invalid definition safety '{safety}'"
        if allNames.isEmpty || !allNames.contains name then
          .error s!"definition '{name}' missing from its 'all' list"
        if hasDuplicateNames levelParams then
          .error s!"duplicate universe parameter in definition '{name}'"
        if st.seenDecls.contains name then
          .error s!"duplicate declaration name '{name}'"
        pure (name, levelParams, rawType, tySz, rawValue, valSz, hints, safety, allNames)) with
      | .error e => .rejected e
      | .ok (name, levelParams, rawType, tySz, rawValue, valSz, hints, safety, allNames) =>
        if st.quotBuf.isPending then
          .declined "partial or interleaved quotient records"
        else if safety != "safe" then
          .declined s!"unsupported definition safety '{safety}' for '{name}'"
        else if allNames != [name] then
          .declined s!"unsupported mutual definition '{name}'"
        else if tySz > maxDecodedTreeNodes then
          .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in definition '{name}' type"
        else if valSz > maxDecodedTreeNodes then
          .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in definition '{name}' value"
        else
          match resolveExprWithNat st.hasNatLits levelParams rawType,
                resolveExprWithNat st.hasNatLits levelParams rawValue with
          | .declined r, _ => .declined r
          | _, .declined r => .declined r
          | .rejected e, _ => .rejected e
          | _, .rejected e => .rejected e
          | .ok rawTy, .ok rawVal =>
            if hty : rawTy.closedNBool 0 = true then
              if hval : rawVal.closedNBool 0 = true then
                if zetaSizeCapped maxDecodedTreeNodes [] rawTy > maxDecodedTreeNodes then
                  .declined s!"zeta-expanded expression exceeds limit ({maxDecodedTreeNodes} nodes) in definition '{name}' type"
                else if zetaSizeCapped maxDecodedTreeNodes [] rawVal > maxDecodedTreeNodes then
                  .declined s!"zeta-expanded expression exceeds limit ({maxDecodedTreeNodes} nodes) in definition '{name}' value"
                else
                  have hRawTyCl : rawTy.ClosedN 0 := (ArenaExpr.closedNBool_iff 0 rawTy).mp hty
                  have hRawValCl : rawVal.ClosedN 0 := (ArenaExpr.closedNBool_iff 0 rawVal).mp hval
                  let ty := zeta rawTy
                  let val := zeta rawVal
                  let df : ArenaDef := {
                    name := name
                    levelParams := levelParams
                    type := ty
                    value := val
                    typeClosed := zeta_closedN hRawTyCl
                    valueClosed := zeta_closedN hRawValCl
                    rawType := ⟨rawTy, hRawTyCl, rfl⟩
                    rawValue := ⟨rawVal, hRawValCl, rfl⟩
                    hints := hints
                  }
                  .ok ({ st with seenDecls := name :: st.seenDecls }, some (.defn df))
              else .rejected s!"definition '{name}' value has loose bound variable"
            else .rejected s!"definition '{name}' type has loose bound variable"
    else if let some axV := JVal.getField? fs "axiom" then
      match (do
        checkExactKeys fs 1
        let afs ← expectObj axV
        checkExactKeys afs 4
        let name ← lookupName st (← expectNat (← reqField afs "name"))
        let levelParams ← decodeNameList st (← reqField afs "levelParams")
        let (rawType, tySz) ← lookupExprWithSize st (← expectNat (← reqField afs "type"))
        let isUnsafe ← expectBool (← reqField afs "isUnsafe")
        if hasDuplicateNames levelParams then
          .error s!"duplicate universe parameter in axiom '{name}'"
        if st.seenDecls.contains name then
          .error s!"duplicate declaration name '{name}'"
        pure (name, levelParams, rawType, tySz, isUnsafe)) with
      | .error e => .rejected e
      | .ok (name, levelParams, rawType, tySz, isUnsafe) =>
        if st.quotBuf.isPending then
          .declined "partial or interleaved quotient records"
        else if isUnsafe then
          .declined s!"unsupported unsafe axiom '{name}'"
        else if tySz > maxDecodedTreeNodes then
          .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in axiom '{name}' type"
        else
          match resolveExprWithNat st.hasNatLits levelParams rawType with
          | .declined r => .declined r
          | .rejected e => .rejected e
          | .ok rawTy =>
            if hty : rawTy.closedNBool 0 = true then
              if zetaSizeCapped maxDecodedTreeNodes [] rawTy > maxDecodedTreeNodes then
                .declined s!"zeta-expanded expression exceeds limit ({maxDecodedTreeNodes} nodes) in axiom '{name}' type"
              else
                have hRawTyCl : rawTy.ClosedN 0 := (ArenaExpr.closedNBool_iff 0 rawTy).mp hty
                let ty := zeta rawTy
                let ax : ArenaAxiom := {
                  name := name
                  levelParams := levelParams
                  type := ty
                  typeClosed := zeta_closedN hRawTyCl
                  rawType := ⟨rawTy, hRawTyCl, rfl⟩
                }
                .ok ({ st with seenDecls := name :: st.seenDecls }, some (.axm ax))
            else .rejected s!"axiom '{name}' type has loose bound variable"
    else if let some opqV := JVal.getField? fs "opaque" then
      match (do
        checkExactKeys fs 1
        let ofs ← expectObj opqV
        checkExactKeys ofs 6
        let name ← lookupName st (← expectNat (← reqField ofs "name"))
        let levelParams ← decodeNameList st (← reqField ofs "levelParams")
        let (rawType, tySz) ← lookupExprWithSize st (← expectNat (← reqField ofs "type"))
        let (rawValue, valSz) ← lookupExprWithSize st (← expectNat (← reqField ofs "value"))
        let isUnsafe ← expectBool (← reqField ofs "isUnsafe")
        let allNames ← decodeNameList st (← reqField ofs "all")
        if allNames.isEmpty || !allNames.contains name then
          .error s!"opaque '{name}' missing from its 'all' list"
        if hasDuplicateNames levelParams then
          .error s!"duplicate universe parameter in opaque '{name}'"
        if st.seenDecls.contains name then
          .error s!"duplicate declaration name '{name}'"
        pure (name, levelParams, rawType, tySz, rawValue, valSz, isUnsafe, allNames)) with
      | .error e => .rejected e
      | .ok (name, levelParams, rawType, tySz, rawValue, valSz, isUnsafe, allNames) =>
        if st.quotBuf.isPending then
          .declined "partial or interleaved quotient records"
        else if isUnsafe then
          .declined s!"unsupported unsafe opaque '{name}'"
        else if allNames != [name] then
          .declined s!"unsupported mutual opaque '{name}'"
        else if tySz > maxDecodedTreeNodes then
          .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in opaque '{name}' type"
        else if valSz > maxDecodedTreeNodes then
          .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in opaque '{name}' value"
        else
          match resolveExprWithNat st.hasNatLits levelParams rawType,
                resolveExprWithNat st.hasNatLits levelParams rawValue with
          | .declined r, _ => .declined r
          | _, .declined r => .declined r
          | .rejected e, _ => .rejected e
          | _, .rejected e => .rejected e
          | .ok rawTy, .ok rawVal =>
            if hty : rawTy.closedNBool 0 = true then
              if hval : rawVal.closedNBool 0 = true then
                if zetaSizeCapped maxDecodedTreeNodes [] rawTy > maxDecodedTreeNodes then
                  .declined s!"zeta-expanded expression exceeds limit ({maxDecodedTreeNodes} nodes) in opaque '{name}' type"
                else if zetaSizeCapped maxDecodedTreeNodes [] rawVal > maxDecodedTreeNodes then
                  .declined s!"zeta-expanded expression exceeds limit ({maxDecodedTreeNodes} nodes) in opaque '{name}' value"
                else
                  have hRawTyCl : rawTy.ClosedN 0 := (ArenaExpr.closedNBool_iff 0 rawTy).mp hty
                  have hRawValCl : rawVal.ClosedN 0 := (ArenaExpr.closedNBool_iff 0 rawVal).mp hval
                  let ty := zeta rawTy
                  let val := zeta rawVal
                  let df : ArenaDef := {
                    name := name
                    levelParams := levelParams
                    type := ty
                    value := val
                    typeClosed := zeta_closedN hRawTyCl
                    valueClosed := zeta_closedN hRawValCl
                    rawType := ⟨rawTy, hRawTyCl, rfl⟩
                    rawValue := ⟨rawVal, hRawValCl, rfl⟩
                    isOpaque := true
                  }
                  .ok ({ st with seenDecls := name :: st.seenDecls }, some (.defn df))
              else .rejected s!"opaque '{name}' value has loose bound variable"
            else .rejected s!"opaque '{name}' type has loose bound variable"
    else if let some qv := JVal.getField? fs "quot" then
      match (do
        checkExactKeys fs 1
        let qfs ← expectObj qv
        checkExactKeys qfs 4
        let kind ← expectStr (← reqField qfs "kind")
        let name ← lookupName st (← expectNat (← reqField qfs "name"))
        let levelParams ← decodeNameList st (← reqField qfs "levelParams")
        let (rawType, tySz) ← lookupExprWithSize st (← expectNat (← reqField qfs "type"))
        pure (kind, name, levelParams, rawType, tySz)) with
      | .error e => .rejected e
      | .ok (kind, name, levelParams, rawType, tySz) =>
        match stepQuotBuffer st.quotBuf st.seenDecls kind name levelParams rawType tySz with
        | .rejected e => .rejected e
        | .declined r => .declined r
        | .ok (qb', none) => .ok ({ st with quotBuf := qb' }, none)
        | .ok (qb', some q) =>
          .ok ({ st with quotBuf := qb', seenDecls := quotFamilyNames ++ st.seenDecls }, some (.quot q))
    else if let some indV := JVal.getField? fs "inductive" then
      match (do
        checkExactKeys fs 1
        let ifs ← expectObj indV
        checkExactKeys ifs 3
        let rawTypes ← expectArr (← reqField ifs "types")
        let rawCtors ← expectArr (← reqField ifs "ctors")
        let rawRecs ← expectArr (← reqField ifs "recs")
        pure (rawTypes.toList, rawCtors.toList, rawRecs.toList)) with
      | .error e => .rejected e
      | .ok (rawTypes, rawCtors, rawRecs) =>
        if st.quotBuf.isPending then
          .declined "partial or interleaved quotient records"
        else
          match mapDecodeOutcome (decodeInductTypeClaim st) rawTypes with
          | .declined r => .declined r
          | .rejected e => .rejected e
          | .ok types =>
            match hne : types with
            | [] => .rejected "inductive record has empty 'types' array"
            | _ :: _ =>
              match mapDecodeOutcome (decodeCtorClaim st) rawCtors,
                    mapDecodeOutcome (decodeRecClaim st) rawRecs with
              | .declined r, _ => .declined r
              | _, .declined r => .declined r
              | .rejected e, _ => .rejected e
              | _, .rejected e => .rejected e
              | .ok ctors, .ok recs =>
                let blk : ArenaInductBlock := {
                  types := types
                  ctors := ctors
                  recs := recs
                  typesNonEmpty := by rw [hne]; exact List.cons_ne_nil _ _
                }
                let allNames := blk.allExportedNames
                if hasDuplicateNames allNames then
                  .rejected s!"duplicate constant name inside inductive block '{blk.primaryName}'"
                else if allNames.any (st.seenDecls.contains ·) then
                  .rejected s!"duplicate declaration name in inductive block '{blk.primaryName}'"
                else
                  let hasNat' := st.hasNatLits || blk.isNatInductBlock
                  .ok ({ st with seenDecls := allNames ++ st.seenDecls, hasNatLits := hasNat' },
                       some (.induct blk))
    else
      .rejected "unrecognized NDJSON top-level record"

def decodeLineSlice (st : DecodeState) (bytes : ByteArray) (start stop : Nat) :
    DecodeOutcome (DecodeState × Option ArenaDecl) :=
  let nextLine := st.lineNo + 1
  let c0 := skipWs { bytes, pos := start, stop := stop }
  if c0.pos ≥ stop then
    .rejected s!"line {nextLine}: blank line"
  else
    match parseLineJSON bytes start stop with
    | .error e => .rejected s!"line {nextLine}: {e}"
    | .ok jv =>
      match decodeRecord { st with lineNo := nextLine } jv with
      | .ok r => .ok r
      | .declined r => .declined s!"line {nextLine}: {r}"
      | .rejected e => .rejected s!"line {nextLine}: {e}"

/-- Decode raw lean4export 3.1.0 NDJSON bytes into declarations (`thm` / safe non-mutual `def`) in source order. -/
def decodeBytes (bytes : ByteArray) : DecodeOutcome DecodedExport :=
  let n := bytes.size
  let rec go (lineStart pos : Nat) (st : DecodeState) (acc : Array ArenaDecl) :
      Nat → DecodeOutcome DecodedExport
    | 0 => .declined "NDJSON scan fuel exhausted"
    | fuel + 1 =>
      if pos < n then
        if byteAt bytes pos == 0x0A then
          match decodeLineSlice st bytes lineStart pos with
          | .rejected e => .rejected e
          | .declined r => .declined r
          | .ok (st', some d) => go (pos + 1) (pos + 1) st' (acc.push d) fuel
          | .ok (st', none) => go (pos + 1) (pos + 1) st' acc fuel
        else
          go lineStart (pos + 1) st acc fuel
      else if lineStart < n then
        match decodeLineSlice st bytes lineStart n with
        | .rejected e => .rejected e
        | .declined r => .declined r
        | .ok (st', some d) =>
          if st'.quotBuf.isPending then
            .declined "incomplete quotient block (partial quot records at EOF)"
          else
            .ok ⟨st'.metaInfo, (acc.push d).toList⟩
        | .ok (st', none) =>
          if st'.quotBuf.isPending then
            .declined "incomplete quotient block (partial quot records at EOF)"
          else
            .ok ⟨st'.metaInfo, acc.toList⟩
      else if st.hasMeta then
        if st.quotBuf.isPending then
          .declined "incomplete quotient block (partial quot records at EOF)"
        else
          .ok ⟨st.metaInfo, acc.toList⟩
      else
        .rejected "export has no meta record"
  go 0 0 ({} : DecodeState) #[] (n + 1)

#print axioms closedN_iff
#print axioms levelWF_iff
#print axioms ArenaExpr.closedNBool_iff
#print axioms lookupZeta_closedN
#print axioms lookupZeta_eq_find?
#print axioms zetaEnv_closedN
#print axioms zeta_ofVExpr
#print axioms collectLetObligations_ofVExpr

end Mettapedia.Tools.Formats.Lean.ArenaNDJSON
