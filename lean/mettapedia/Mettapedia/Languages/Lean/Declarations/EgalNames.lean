module

public import Mettapedia.Languages.Lean.Declarations.Terms
public import Mettapedia.Machines.NameSupplies.ContentNames

/-!
# Egal names: a readable spelling, exact where different contents share it

`egalIdent` spells a Lean name readably and loses structure: a dot and an underscore are both
`_`, a private declaration's module and the namespaces of `egalDroppedPrefixes` are left out, and
other characters are written by their code points.  The Egal name of a constant is
`ContentNames.nameOf` over the constants of the environment, with that spelling, the constant's
content (its kind, its statement, and for a definition its value, universe parameters named by
position, up to α), and a digest of the content:

* a spelling shared only by constants of one content is their name, and their readings merge
  (a private copy of a lemma merges with the lemma);
* where a spelling is shared by different contents, the name it writes without loss
  (`exactSpelling`) keeps it, with every constant of the same content, and each other content is
  named by the spelling, `'`, and the first eight hexadecimal digits of its digest (all sixteen
  where another content of the spelling begins with the same eight).  `egalIdent` never writes
  `'` (it writes `u39`), so these names are apart from every spelling.

`Nat.succ.inj` (an implication, generated with the constructor) and `Nat.succ_inj` (an iff) are
spelled alike and state different things: the first keeps `Lean_Nat_succ_inj`, the second is
`Lean_Nat_succ_inj'` followed by its digest.  By `ContentNames.name_eq_iff`, two constants get one
Egal name exactly when they have one spelling and one content.
-/

@[expose] public section

namespace Mettapedia.Languages.Lean.Declarations.EgalNames

open _root_.Lean

/-- Whether `egalIdent` writes the name without loss: not private, outside the left-out
namespaces, its components nonempty and made of ASCII letters and digits.  Such a spelling is the
name with each dot written `_`, so a spelling writes at most one such name. -/
def exactSpelling (name : String) : Bool :=
  !name.startsWith "_private." &&
  !egalDroppedPrefixes.any (name.startsWith ·) &&
  (name.splitOn ".").all fun part =>
    !part.isEmpty && part.toList.all fun c => c.isAlphanum && c.toNat < 128

/-- A constant's content: its kind, its number of universe parameters, and its statement and
(for a definition) value with the universe parameters named by position.  Expressions compare up
to α. -/
structure Content where
  kind : String
  levels : Nat
  type : Expr
  value : Option Expr
  deriving BEq

def kindOf (env : Environment) (info : ConstantInfo) : String :=
  match getOriginalConstKind? env info.name |>.getD (ConstantKind.ofConstantInfo info) with
  | .thm => "theorem" | .defn => "definition" | .axiom => "axiom"
  | .opaque => "opaque" | .quot => "quot" | .induct => "inductive"
  | .ctor => "constructor" | .recursor => "recursor"

def Content.of (env : Environment) (info : ConstantInfo) : Content :=
  let levels := info.levelParams.mapIdx fun i _ => Level.param (Name.mkSimple s!"u{i}")
  let named (e : Expr) := e.instantiateLevelParams info.levelParams levels
  { kind := kindOf env info, levels := info.levelParams.length, type := named info.type,
    value := match info with
      | .defnInfo d => some (named d.value)
      | _ => none }

/-- A structural digest of a content (binder names do not enter an expression's hash). -/
def Content.digest (c : Content) : UInt64 :=
  mixHash (hash c.kind) <| mixHash (hash c.levels) <|
    mixHash c.type.hash (match c.value with | some v => v.hash | none => 7)

def hex16 (x : UInt64) : String :=
  let digits := Nat.toDigits 16 x.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- The spellings of the environment shared by more than one constant, with those constants. -/
structure Index where
  shared : Std.HashMap String (Array Name)

def Index.build (env : Environment) : Except String Index := do
  let mut bySpelling : Std.HashMap String (Array Name) := {}
  for (n, _) in env.constants.toList do
    let s := egalIdent n.toString
    bySpelling := bySpelling.insert s ((bySpelling.getD s #[]).push n)
  let mut shared : Std.HashMap String (Array Name) := {}
  for (s, names) in bySpelling.toList do
    if names.size > 1 then
      -- a spelling writes at most one name without loss (`ContentNames.OwnersUnique`)
      if (names.filter (exactSpelling ·.toString)).size > 1 then
        throw s!"two names written without loss as {s}: {names.toList}"
      shared := shared.insert s names
  return ⟨shared⟩

/-- The Egal name of a constant of the environment (`ContentNames.nameOf`).  A digest that does
not tell two contents of one spelling apart is refused (`ContentNames.DigestSeparates`). -/
def Index.name (index : Index) (env : Environment) (n : Name) : Except String String := do
  let s := egalIdent n.toString
  let some names := index.shared.get? s | return s
  let some info := env.find? n | return s
  let c := Content.of env info
  let contents := names.filterMap fun m => (env.find? m).map (Content.of env)
  if contents.all (· == c) then return s
  let owner := names.find? (exactSpelling ·.toString)
  if (owner.bind env.find?).map (Content.of env) == some c then return s
  let mine := hex16 c.digest
  let others := (contents.filter (!· == c)).map (hex16 ·.digest)
  if others.contains mine then
    throw s!"the digest of {n} does not tell its content from another spelled {s}"
  let short := (mine.take 8).toString
  let tag := if others.any (fun d => (d.take 8).toString == short) then mine else short
  return s ++ "'" ++ tag

/-- The Egal name of a constant given by its printed name. -/
def Index.nameOfString (index : Index) (env : Environment) (n : String) : Except String String :=
  index.name env n.toName

end Mettapedia.Languages.Lean.Declarations.EgalNames
