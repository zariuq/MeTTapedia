module

public import Mettapedia.Languages.Lean.Spec.CheckDecl
public import ConLeche.IsModel

/-!
# The specification's declarations as con-leche's

con-leche's checker reads declarations over its own terms (`ConLeche.Expr`, `ConLeche.Level`,
`ConLeche.Declaration`), and its main theorem speaks of what it accepts. This module writes the
specification's declarations (`Spec.Check.Decl`) in that form, record for record, as con-leche's
own reader writes a `lean4export` stream (`ConLeche.Frontend.ExportC`):

* a name is con-leche's copy of it (`ConLeche.Name.ofLeanName`, injective: `name_injective`);
* a universe parameter is named by its position (`paramName`), so a declaration with `U` universe
  parameters has the names `paramNames U`;
* a term is translated node for node (`expr`); a `let`, a natural-number literal and a projection
  have their own node; a string literal is translated as the specification expands it
  (`strLitToConstructor`: `String.ofList` of its characters, each `Char.ofNat` of its code,
  `strExpr`), so con-leche never reads a string-literal node;
* an inductive block is one `indDecl` of its records, in the specification's order (type formers,
  constructors, recursors), each recursor with its counts summed as con-leche stores them; when
  its recursors eliminate into every universe, its type formers and constructors name their
  universe parameters one position up (`blockShift`), so that each recursor, whose first
  parameter is the motive's universe, applies them at their own names;
* the quotient is its four records, one `quotDecl` each.

A definition carries no reducibility hint in the specification. It is given `.regular 0`: the hint
orders con-leche's unfolding and never decides a definitional equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Upstream

open Lean4Lean
open Mettapedia.Languages.Lean.Spec

/-- A name. -/
abbrev name (n : Lean.Name) : ConLeche.Name := ConLeche.Name.ofLeanName n

theorem name_injective : ∀ {a b : Lean.Name}, name a = name b → a = b
  | .anonymous, .anonymous, _ => rfl
  | .str p s, .str q t, h => by
    simp only [name, ConLeche.Name.ofLeanName] at h
    obtain ⟨hp, rfl⟩ := ConLeche.Name.str.inj h
    rw [name_injective hp]
  | .num p n, .num q m, h => by
    simp only [name, ConLeche.Name.ofLeanName] at h
    obtain ⟨hp, rfl⟩ := ConLeche.Name.num.inj h
    rw [name_injective hp]
  | .anonymous, .str .., h | .anonymous, .num .., h | .str .., .anonymous, h
  | .str .., .num .., h | .num .., .anonymous, h | .num .., .str .., h => by
    simp [name, ConLeche.Name.ofLeanName] at h

/-- The name of the universe parameter at position `i`: `u` first, as Lean names the single
universe of `Nonempty.{u}`, `Classical.choice.{u}` and the motive of `Iff.rec.{u}`, whose shapes
con-leche pins with their parameter names; `u.i` after it. -/
def paramName : Nat → ConLeche.Name
  | 0 => .str .anonymous "u"
  | i + 1 => .num (.str .anonymous "u") (i + 1)

/-- The names of the first `n` universe parameters. -/
def paramNames (n : Nat) : List ConLeche.Name := (List.range n).map paramName

theorem paramName_injective {i j : Nat} (h : paramName i = paramName j) : i = j := by
  cases i <;> cases j <;> simp_all [paramName]

/-- The characters of a string literal as the specification expands them
(`charListToConstructor`): `List.cons.{0} Char (Char.ofNat c) … (List.nil.{0} Char)`. -/
def charListExpr : List Char → ConLeche.Expr
  | [] => .app (.const (name listNilName) [.zero]) (.const (name charName) [])
  | c :: cs => .app (.app (.app (.const (name listConsName) [.zero]) (.const (name charName) []))
      (.app (.const (name charOfNatName) []) (.lit (.natVal c.toNat)))) (charListExpr cs)

/-- **A string literal, as the specification expands it** (`strLitToConstructor`): `String.ofList`
of its characters. -/
def strExpr (s : String) : ConLeche.Expr :=
  .app (.const (name stringOfListName) []) (charListExpr s.toList)

/-- The names of `n` universe parameters from position `k` on. -/
def paramNamesAt (k n : Nat) : List ConLeche.Name := (List.range n).map fun i => paramName (i + k)

/-- A universe level, its parameters named from position `k` on. -/
def levelAt (k : Nat) : VLevel → ConLeche.Level
  | .zero => .zero
  | .succ l => .succ (levelAt k l)
  | .max a b => .max (levelAt k a) (levelAt k b)
  | .imax a b => .imax (levelAt k a) (levelAt k b)
  | .param i => .param (paramName (i + k))

/-- A term, its universe parameters named from position `k` on. -/
def exprAt (k : Nat) : Expr → ConLeche.Expr
  | .bvar i => .bvar i
  | .sort u => .sort (levelAt k u)
  | .const c us => .const (name c) (us.map (levelAt k))
  | .app f a => .app (exprAt k f) (exprAt k a)
  | .lam A b => .lam (exprAt k A) (exprAt k b)
  | .forallE A b => .forallE (exprAt k A) (exprAt k b)
  | .letE A v b => .letE (exprAt k A) (exprAt k v) (exprAt k b)
  | .lit (.natVal n) => .lit (.natVal n)
  | .lit (.strVal s) => strExpr s
  | .proj s i e => .proj (name s) i (exprAt k e)

/-- A universe level. -/
def level : VLevel → ConLeche.Level
  | .zero => .zero
  | .succ l => .succ (level l)
  | .max a b => .max (level a) (level b)
  | .imax a b => .imax (level a) (level b)
  | .param i => .param (paramName i)

/-- A term, node for node. -/
def expr : Expr → ConLeche.Expr
  | .bvar i => .bvar i
  | .sort u => .sort (level u)
  | .const c us => .const (name c) (us.map level)
  | .app f a => .app (expr f) (expr a)
  | .lam A b => .lam (expr A) (expr b)
  | .forallE A b => .forallE (expr A) (expr b)
  | .letE A v b => .letE (expr A) (expr v) (expr b)
  | .lit (.natVal n) => .lit (.natVal n)
  | .lit (.strVal s) => strExpr s
  | .proj s i e => .proj (name s) i (expr e)

/-- The common data of a constant: its name, its universe parameters and its type. -/
def constVal (n : Lean.Name) (uvars : Nat) (type : Expr) : ConLeche.ConstantVal :=
  ⟨name n, paramNames uvars, expr type⟩

/-- The common data of a constant whose universe parameters are named from position `k` on. -/
def constValAt (k : Nat) (n : Lean.Name) (uvars : Nat) (type : Expr) : ConLeche.ConstantVal :=
  ⟨name n, paramNamesAt k uvars, exprAt k type⟩

theorem levelAt_zero : ∀ l : VLevel, levelAt 0 l = level l
  | .zero => rfl
  | .succ l => by simp [levelAt, level, levelAt_zero l]
  | .max a b => by simp [levelAt, level, levelAt_zero a, levelAt_zero b]
  | .imax a b => by simp [levelAt, level, levelAt_zero a, levelAt_zero b]
  | .param _ => rfl

theorem exprAt_zero : ∀ e : Expr, exprAt 0 e = expr e
  | .bvar _ | .lit (.natVal _) | .lit (.strVal _) => rfl
  | .sort u => by simp [exprAt, expr, levelAt_zero]
  | .const c us => by
    simp only [exprAt, expr]
    congr 1
    exact List.map_congr_left fun l _ => levelAt_zero l
  | .app f a => by simp [exprAt, expr, exprAt_zero f, exprAt_zero a]
  | .lam A b => by simp [exprAt, expr, exprAt_zero A, exprAt_zero b]
  | .forallE A b => by simp [exprAt, expr, exprAt_zero A, exprAt_zero b]
  | .letE A v b => by simp [exprAt, expr, exprAt_zero A, exprAt_zero v, exprAt_zero b]
  | .proj s i e => by simp [exprAt, expr, exprAt_zero e]

/-- **The translation of a string literal is the translation of its expansion**: con-leche checks
the specification's `strLitToConstructor`. -/
theorem exprAt_charListToConstructor (k : Nat) :
    ∀ cs : List Char, exprAt k (charListToConstructor cs) = charListExpr cs
  | [] => rfl
  | c :: cs => by
    show exprAt k (.app (.app (.app (.const listConsName [.zero]) (.const charName []))
      (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) (charListToConstructor cs)) = _
    simp only [exprAt, List.map, levelAt, exprAt_charListToConstructor k cs]
    rfl

theorem exprAt_strLitToConstructor (k : Nat) (s : String) :
    exprAt k (strLitToConstructor s) = exprAt k (.lit (.strVal s)) := by
  simp only [strLitToConstructor, exprAt, List.map, exprAt_charListToConstructor]
  rfl

theorem paramNamesAt_zero (n : Nat) : paramNamesAt 0 n = paramNames n := rfl

theorem constValAt_zero (n : Lean.Name) (U : Nat) (ty : Expr) :
    constValAt 0 n U ty = constVal n U ty := by
  simp [constValAt, constVal, paramNamesAt_zero, exprAt_zero]

/-- A computation rule. -/
def rule (r : RecRule) : ConLeche.RecRule := ⟨name r.ctor, r.nfields, .plain, expr r.rhs⟩

/-- A record of an inductive block, as con-leche's reader stores it: a type former with no
capability read yet, a constructor with its counts and its family, a recursor with the sums of its
counts. A record of another kind does not occur in a block. -/
def blockConst : ConstInfo → ConLeche.ConstantInfo
  | .inductInfo n U ty .. => .indInfo (constVal n U ty) {}
  | .ctorInfo n U ty induct _ nP nF _ => .ctorInfo (constVal n U ty) nP nF (name induct)
  | .recInfo n U ty _ nP nI nMot nMin rules k _ =>
    .recInfo (constVal n U ty) (nP + nMot + nMin + nI) (nP + nMot + nMin) k (rules.map rule)
  | ci => .axiomInfo (constVal ci.name ci.uvars ci.type)

/-- **The position from which a block names the universe parameters of its type formers and
constructors**: one up when its recursors eliminate into every universe, whose own first
parameter is the motive's universe. Then a recursor applies its type formers and constructors at
their own parameter names, as Lean's `Eq.rec.{u_1, u}` applies `Eq.{u}`. -/
def blockShift (d : InductDecl) : Nat := if d.largeElim then 1 else 0

/-- A record of a block, its type formers and constructors naming their universe parameters
from position `k` on. -/
def blockConstAt (k : Nat) : ConstInfo → ConLeche.ConstantInfo
  | .inductInfo n U ty .. => .indInfo (constValAt k n U ty) {}
  | .ctorInfo n U ty induct _ nP nF _ => .ctorInfo (constValAt k n U ty) nP nF (name induct)
  | ci => blockConst ci

/-- The kind of a quotient record. -/
def quotKind : Lean.QuotKind → ConLeche.QuotKind
  | .type => .type
  | .ctor => .ctor
  | .lift => .lift
  | .ind => .ind

/-- A quotient record. A record of another kind does not occur among the quotient's. -/
def quotDecl : ConstInfo → List ConLeche.Declaration
  | .quotInfo n U ty k => [.quotDecl (quotKind k) (constVal n U ty)]
  | _ => []

/-- **A declaration as con-leche's declarations.** A block of mutual `partial` or `unsafe`
definitions has none: the standard policy admits no such block. -/
def decl : Check.Decl → List ConLeche.Declaration
  | .axiomDecl nm U ty _ => [.axiomDecl (constVal nm U ty)]
  | .defnDecl nm U ty v _ => [.defnDecl (constVal nm U ty) (expr v) (.regular 0)]
  | .thmDecl nm U ty v => [.thmDecl (constVal nm U ty) (expr v)]
  | .opaqueDecl nm U ty v _ => [.opaqueDecl (constVal nm U ty) (expr v)]
  | .quotDecl => quotInfos.flatMap quotDecl
  | .inductDecl u d =>
    [.indDecl ((Block.blockInfos d u).map (blockConstAt (blockShift d))) d.nparams]
  | .mutualDecl .. => []

/-- **A list of declarations as the stream con-leche's checker takes.** -/
def decls (ds : List Check.Decl) : Array ConLeche.Declaration := (ds.flatMap decl).toArray

/-! ## Controls -/

/-- A recursive block keeps its three kinds of records in order. -/
example : (decl (.axiomDecl `a 0 (.sort .zero) false)).length = 1 := rfl
example : decl .quotDecl = quotInfos.flatMap quotDecl := rfl
example : (decl .quotDecl).length = 4 := rfl
example : decl (.mutualDecl 0 .partial []) = [] := rfl
example : level (.imax (.param 1) .zero) = .imax (.param (paramName 1)) .zero := rfl
example : paramName 0 ≠ paramName 1 := fun h => absurd (paramName_injective h) (by decide)

end Mettapedia.Languages.Lean.ConLecheModel.Upstream
