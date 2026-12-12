module

public import Mettapedia.GSLT.LanguageDef.NativeOpsCLex

/-!
# Syntax of the deployed native C fragment

The target retains actual C identifiers, casts, address expressions, field
selectors, explicit array initialization loops, labels and jumps. It is not a
source function table or an executable runtime. Admission and typed lowering
are separate operations on this syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.NativeOps.NativeC

abbrev Name := List Char

structure CType where
  name : Name
  pointers : Nat := 0
  deriving DecidableEq, Repr

inductive UnaryOperator where
  | not | complement | dereference | address | increment | decrement | negate
  deriving DecidableEq, Repr

inductive BinaryOperator where
  | add | sub | mul | div | mod | shiftLeft | shiftRight | bitAnd | bitOr | bitXor
  | eq | ne | lt | le | gt | ge | and | or
  deriving DecidableEq, Repr

inductive CExpr where
  | identifier (name : Name)
  | decimal (value : Nat)
  | unsignedInteger (value : Nat)
  | word (value : BitVec 64)
  | byte (value : BitVec 8)
  | bool (value : Bool)
  | null
  | zero (type : CType)
  | aggregate (type : CType) (initializers : List CExpr)
  | sizeOf (type : CType)
  | sizeOfExpr (operand : CExpr)
  | call (name : Name) (arguments : List CExpr)
  | unary (operator : UnaryOperator) (operand : CExpr)
  | postIncrement (operand : CExpr)
  | postDecrement (operand : CExpr)
  | cast (type : CType) (operand : CExpr)
  /-- The admitted leading const qualifier applies to the pointed-to object.
  The source reader checks a one-level pointer; typed execution remains separate. -/
  | castPointeeConst (type : CType) (operand : CExpr)
  | binary (operator : BinaryOperator) (left right : CExpr)
  | conditional (condition whenTrue whenFalse : CExpr)
  | field (record : CExpr) (name : Name) (throughPointer : Bool)
  | index (array index : CExpr)
  deriving Repr

inductive CStatement where
  | empty
  | declare (type : CType) (name : Name) (value : CExpr)
  | declareUninitialized (type : CType) (name : Name)
  /-- A supported GNU cleanup declaration retains its callback and initializer.
  Recognition does not erase the callback or promise nonlocal unwinding. -/
  | declareCleanup (type : CType) (name : Name) (initial : Option CExpr) (cleanup : Name)
  | declarePointeeConst (type : CType) (name : Name) (value : CExpr)
  | declareArray (element : CType) (name : Name) (extent : Option CExpr)
      (initializers : List CExpr)
  | assign (location value : CExpr)
  | compoundAssign (operator : BinaryOperator) (location value : CExpr)
  | effect (value : CExpr)
  | branch (condition : CExpr) (whenTrue whenFalse : List CStatement)
  | forLoop (type : CType) (counter : Name) (initial condition increment : CExpr)
      (body : List CStatement)
  | whileLoop (condition : CExpr) (body : List CStatement)
  | switch (selector : CExpr) (cases : List (CExpr × List CStatement))
      (otherwise : List CStatement)
  | block (body : List CStatement)
  | label (name : Name)
  | jump (name : Name)
  | break
  | return (value : Option CExpr)
  deriving Repr

/-- Header syntax of a declaration-initialized loop. Execution must still
check its condition before each iteration and discard the increment result. -/
structure CForHeader where
  type : CType
  counter : Name
  initial : CExpr
  condition : CExpr
  increment : CExpr
  deriving Repr

structure CParameter where
  type : CType
  name : Name
  deriving DecidableEq, Repr

structure CFunctionSyntax (ParameterSyntax : Type) where
  result : CType
  name : Name
  parameters : List ParameterSyntax
  body : List CStatement
  deriving Repr

abbrev CFunction := CFunctionSyntax CParameter

/-- Qualification of the pointee is retained separately from the unqualified
value type. This profile has one pointer level; it does not interpret volatile,
atomic, restrict or pointer-level qualifiers. -/
structure CQualifiedParameter where
  parameter : CParameter
  pointeeConst : Bool
  deriving DecidableEq, Repr

abbrev CQualifiedFunction := CFunctionSyntax CQualifiedParameter

def CQualifiedFunction.unqualified (function : CQualifiedFunction) : CFunction :=
  ⟨function.result, function.name, function.parameters.map CQualifiedParameter.parameter,
    function.body⟩

structure CUnit where
  includeHeader : Name
  functions : List CFunction
  deriving Repr

/-- This table is checked against the separately admitted declaration layout. -/
abbrev TypeNames := List Name

/-- One positional fold checks every digit against the selected radix. -/
def radixDigits? (radix : Nat) (characters : List Char) : Option Nat :=
  if characters.isEmpty then none else
    characters.foldlM (fun value c => do
      let digit ← Mettapedia.GSLT.LanguageDef.NativeOpsQuotedString.hexDigit c
      if digit < radix then some (radix * value + digit) else none) 0

/-- Decimal recognition retains its original leading-zero policy. A
multi-digit leading zero is C's octal spelling, not decimal input. -/
def decimalChars? (characters : List Char) : Option Nat :=
  if characters.isEmpty || !characters.all digit ||
      (characters.head? == some '0' && 1 < characters.length) then none
  else some (characters.foldl (fun value c => 10 * value + (c.toNat - '0'.toNat)) 0)

/-- A nonnegative C integer token's radix is selected by its authored prefix.
Suffixes are checked by the caller and never ignored by this fold. -/
def integerMagnitude? : List Char → Option Nat
  | '0' :: 'x' :: rest | '0' :: 'X' :: rest => radixDigits? 16 rest
  | characters =>
      let radix := if characters.head? == some '0' then 8 else 10
      if characters.isEmpty || !characters.all (fun c => digit c && c.toNat - '0'.toNat < radix)
        then none
      else some (characters.foldl (fun value c => radix * value + (c.toNat - '0'.toNat)) 0)

/-- Only the terminal unsigned suffix is admitted here. Long suffixes remain
outside this scalar reader profile. -/
def unsignedChars? (characters : List Char) : Option Nat := do
  let reversed ← match characters.reverse with
    | 'u' :: rest | 'U' :: rest => some rest
    | _ => none
  integerMagnitude? reversed.reverse

/-- Macro literals must fit their declared width. Overflow is refused before
conversion, so a too-large spelling cannot silently wrap. The existing
decimal macro profile keeps octal spellings outside admission; hexadecimal
spelling is an explicit additional radix. -/
def fixedWidthChars? (width : Nat) (characters : List Char) : Option Nat :=
  (if hexadecimalPrefix characters.reverse then integerMagnitude? characters
    else decimalChars? characters).bind fun value =>
      if value < 2 ^ width then some value else none

def wordChars? (characters : List Char) : Option (BitVec 64) :=
  (fixedWidthChars? 64 characters).map (BitVec.ofNat 64)

def byteChars? (characters : List Char) : Option (BitVec 8) :=
  (fixedWidthChars? 8 characters).map (BitVec.ofNat 8)

/-- Unsuffixed hexadecimal constants follow the supported 32-bit C type
ordering: signed int first, then unsigned int. Larger unsuffixed integer
types require a separate admitted profile; the fixed-width macros cover their
explicit unsigned alternatives. -/
def hexadecimal32? (characters : List Char) : Option CExpr := do
  if !hexadecimalPrefix characters.reverse then none else do
    let value ← fixedWidthChars? 32 characters
    if value < 2 ^ 31 then some (.decimal value)
    else some (.unsignedInteger value)

theorem fixedWidthChars_bounded (width : Nat) (characters : List Char) (value : Nat)
    (accepted : fixedWidthChars? width characters = some value) : value < 2 ^ width := by
  unfold fixedWidthChars? at accepted
  obtain ⟨parsed, _, checked⟩ := Option.bind_eq_some_iff.mp accepted
  split at checked
  · next bound => cases Option.some.inj checked; exact bound
  · simp at checked


def binaryOperator? : Name → Option (BinaryOperator × Nat)
  | ['|', '|'] => some (.or, 1)
  | ['&', '&'] => some (.and, 2)
  | ['|'] => some (.bitOr, 3)
  | ['^'] => some (.bitXor, 4)
  | ['&'] => some (.bitAnd, 5)
  | ['=', '='] => some (.eq, 6)
  | ['!', '='] => some (.ne, 6)
  | ['<'] => some (.lt, 7)
  | ['<', '='] => some (.le, 7)
  | ['>'] => some (.gt, 7)
  | ['>', '='] => some (.ge, 7)
  | ['<', '<'] => some (.shiftLeft, 8)
  | ['>', '>'] => some (.shiftRight, 8)
  | ['+'] => some (.add, 9)
  | ['-'] => some (.sub, 9)
  | ['*'] => some (.mul, 10)
  | ['/'] => some (.div, 10)
  | ['%'] => some (.mod, 10)
  | _ => none

/-- A compound assignment retains one lvalue occurrence. Its evaluation is
not represented by duplicating that expression in a binary assignment. This
fragment admits the two-character operators supported by its lexer. -/
def compoundAssignmentOperator? : Name → Option BinaryOperator
  | ['+', '='] => some .add
  | ['-', '='] => some .sub
  | ['*', '='] => some .mul
  | ['%', '='] => some .mod
  | ['&', '='] => some .bitAnd
  | ['|', '='] => some .bitOr
  | ['^', '='] => some .bitXor
  | _ => none

def pointerSuffix : List Token → Nat × List Token
  | .punctuation ['*'] :: rest =>
      let next := pointerSuffix rest
      (next.1 + 1, next.2)
  | tokens => (0, tokens)

def cType? (names : TypeNames) : List Token → Option (CType × List Token)
  | .identifier name :: rest =>
      if names.contains name then
        let suffix := pointerSuffix rest
        some (⟨name, suffix.1⟩, suffix.2)
      else none
  | _ => none

theorem decimal_word_maximum : wordChars? "18446744073709551615".toList =
    some (BitVec.ofNat 64 (2 ^ 64 - 1)) := by decide +kernel

theorem decimal_word_overflow_refused : wordChars? "18446744073709551616".toList = none :=
  by decide +kernel

theorem malformed_decimal_refused : decimalChars? "12_3".toList = none :=
  by decide +kernel

theorem decimal_zero_retained : decimalChars? "0".toList = some 0 :=
  by decide +kernel

theorem octal_not_interpreted_as_decimal : decimalChars? "077".toList = none :=
  by decide +kernel

theorem invalid_octal_not_interpreted_as_decimal : decimalChars? "09".toList = none :=
  by decide +kernel

theorem unsigned_octal_magnitude : unsignedChars? "077u".toList = some 63 :=
  by decide +kernel

theorem invalid_unsigned_octal_refused : unsignedChars? "09u".toList = none :=
  by decide +kernel

theorem hexadecimal_hash_multiplier : fixedWidthChars? 32 "0x9E3779B1".toList =
    some 2654435761 := by decide +kernel

theorem hexadecimal_maximum_word : fixedWidthChars? 32 "0xFFFFFFFF".toList =
    some 4294967295 := by decide +kernel

theorem hexadecimal_width_overflow_refused : fixedWidthChars? 32 "0x100000000".toList =
    none := by decide +kernel

theorem hexadecimal_empty_digits_refused : integerMagnitude? "0x".toList = none :=
  by decide +kernel

theorem hexadecimal_bad_digit_refused : integerMagnitude? "0xfg".toList = none :=
  by decide +kernel

theorem hexadecimal_octal_separation : integerMagnitude? "010".toList = some 8 ∧
    integerMagnitude? "0x10".toList = some 16 := by decide +kernel

end Mettapedia.GSLT.LanguageDef.NativeOps.NativeC
