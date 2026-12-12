module

public import Mettapedia.Languages.Lean.Spec.CheckDecl

/-!
# Lean's kernel declarations, read as the specification's

Lean's kernel terms (`Lean.Expr`) read as the specification's (`Spec.Expr`): binder names, binder
annotations, `let` dependency flags and metadata are dropped; free variables and metavariables are
refused, since a kernel declaration has none. Universe levels are read with each parameter by its
position among the declaration's (`readLevel`). A constant is read as its record (`readConst`),
and a declaration other than an inductive block as the declaration the checker takes
(`readDecl`). A `partial` or `unsafe` definition is read as the block of mutual definitions its
`all` names (`readDefns`), a definition received alone being a block of one: Lean's environment
does not record which of the kernel's routes admitted it, and the block's is the one that admits
every such definition the kernel admits.

An inductive block is read from what the kernel receives (`Lean.InductiveType`: each type former's
type and its constructors' types) as the specification's block (`readInduct`): the parameter
telescope, each type former's indices and level, each constructor's parameters, fields and result
indices, and each field read as recursive when its domain is, syntactically, `∀ xs, I params is`
for a type former `I` of the block. A field's level needs type inference, so it is supplied with
the block: a claim, which the block's check verifies. A nested block is not read. The kernel
consumes the type annotations (`optParam`, `autoParam`, `outParam`, `semiOutParam`) of the binders
it makes for a block's recursor (`Expr.consumeTypeAnnotations`); so does the reader, for the
parameters, the indices, each field's type and the binders of a recursive field (`consume`), while
the declared types (a type former's type, a constructor's parameters and its fields' domains) are
kept as declared, the block's check verifying that the two agree.

The functions are plain functions over Lean's data, so the kernel evaluates them on quoted
declarations as compiled code does on an environment's.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.Lean.KernelRead

open Mettapedia.Languages.Lean.Spec Lean4Lean

/-! ## 1. Results -/

/-- Two results combined, the first error kept. -/
def both {α β γ : Type} (x : Except String α) (y : Except String β) (f : α → β → γ) :
    Except String γ :=
  match x, y with
  | .error m, _ => .error m
  | .ok _, .error m => .error m
  | .ok a, .ok b => .ok (f a b)

/-- A result mapped. -/
def mapR {α β : Type} (x : Except String α) (f : α → β) : Except String β :=
  match x with
  | .error m => .error m
  | .ok a => .ok (f a)

/-- A list of results, the first error kept. -/
def allR {α β : Type} (f : α → Except String β) : List α → Except String (List β)
  | [] => .ok []
  | a :: as => both (f a) (allR f as) List.cons

/-! ## 2. Levels and terms -/

/-- The position of a universe parameter among the declaration's. -/
def paramIdx : List Name → Name → Option Nat
  | [], _ => none
  | p :: ps, n => if nameEqB p n then some 0 else (paramIdx ps n).map (· + 1)

/-- A universe level, each parameter by its position among `ps`. -/
def readLevel (ps : List Name) : Lean.Level → Except String VLevel
  | .zero => .ok .zero
  | .succ l => mapR (readLevel ps l) .succ
  | .max a b => both (readLevel ps a) (readLevel ps b) .max
  | .imax a b => both (readLevel ps a) (readLevel ps b) .imax
  | .param n =>
    match paramIdx ps n with
    | some i => .ok (.param i)
    | none => .error s!"universe parameter {n} is not the declaration's"
  | .mvar _ => .error "universe metavariable"

/-- A kernel term: binder names, binder annotations, `let` flags and metadata dropped. -/
def readExpr (ps : List Name) : Lean.Expr → Except String Expr
  | .bvar i => .ok (.bvar i)
  | .fvar _ => .error "free variable"
  | .mvar _ => .error "metavariable"
  | .sort l => mapR (readLevel ps l) .sort
  | .const c ls => mapR (allR (readLevel ps) ls) (.const c)
  | .app f a => both (readExpr ps f) (readExpr ps a) .app
  | .lam _ A b _ => both (readExpr ps A) (readExpr ps b) .lam
  | .forallE _ A b _ => both (readExpr ps A) (readExpr ps b) .forallE
  | .letE _ A v b _ =>
    both (readExpr ps A) (both (readExpr ps v) (readExpr ps b) Prod.mk) fun A vb =>
      .letE A vb.1 vb.2
  | .lit l => .ok (.lit l)
  | .mdata _ e => readExpr ps e
  | .proj t i s => mapR (readExpr ps s) (.proj t i)

/-! ## 3. Constants and declarations -/

/-- A recursor's computation rule. -/
def readRule (ps : List Name) (r : Lean.RecursorRule) : Except String RecRule :=
  mapR (readExpr ps r.rhs) (RecRule.mk r.ctor r.nfields)

/-- A constant's record. -/
def readConst : Lean.ConstantInfo → Except String ConstInfo
  | .axiomInfo v =>
    mapR (readExpr v.levelParams v.type) fun t =>
      .axiomInfo v.name v.levelParams.length t v.isUnsafe
  | .defnInfo v =>
    both (readExpr v.levelParams v.type) (readExpr v.levelParams v.value) fun t b =>
      .defnInfo v.name v.levelParams.length t b v.safety
  | .thmInfo v =>
    both (readExpr v.levelParams v.type) (readExpr v.levelParams v.value) fun t b =>
      .thmInfo v.name v.levelParams.length t b
  | .opaqueInfo v =>
    both (readExpr v.levelParams v.type) (readExpr v.levelParams v.value) fun t b =>
      .opaqueInfo v.name v.levelParams.length t b v.isUnsafe
  | .quotInfo v =>
    mapR (readExpr v.levelParams v.type) fun t =>
      .quotInfo v.name v.levelParams.length t v.kind
  | .inductInfo v =>
    mapR (readExpr v.levelParams v.type) fun t =>
      .inductInfo v.name v.levelParams.length t v.numParams v.numIndices v.numNested v.all
        v.ctors v.isRec v.isReflexive v.isUnsafe
  | .ctorInfo v =>
    mapR (readExpr v.levelParams v.type) fun t =>
      .ctorInfo v.name v.levelParams.length t v.induct v.cidx v.numParams v.numFields v.isUnsafe
  | .recInfo v =>
    both (readExpr v.levelParams v.type) (allR (readRule v.levelParams) v.rules) fun t rs =>
      .recInfo v.name v.levelParams.length t v.all v.numParams v.numIndices v.numMotives
        v.numMinors rs v.k v.isUnsafe

/-- A member of a block of mutual definitions whose universe parameters are `ps` and whose
safety is `s`. -/
def readMember (ps : List Name) (s : DefinitionSafety) :
    Lean.ConstantInfo → Except String (Name × Expr × Expr)
  | .defnInfo v =>
    if Check.safetyEqB v.safety s && Check.namesEqB v.levelParams ps then
      both (readExpr ps v.type) (readExpr ps v.value) fun t b => (v.name, t, b)
    else .error s!"{v.name} differs from its block in safety or universe parameters"
  | c => .error s!"{c.name} is not a definition"

/-- **A block of mutual definitions as the kernel receives it** (`Lean.Declaration.mutualDefnDecl`):
the definitions its first member's `all` names, in that order, with one safety and one list of
universe parameters. The names compared are those of the members read, each taken from its
definition's record, so the kernel computes the comparison. -/
def readDefns : List Lean.ConstantInfo → Except String Check.Decl
  | cis@(.defnInfo v :: _) =>
    match allR (readMember v.levelParams v.safety) cis with
    | .error m => .error m
    | .ok defs =>
      if Check.namesEqB v.all (defs.map (·.1)) then
        .ok (.mutualDecl v.levelParams.length v.safety defs)
      else .error s!"{v.name} belongs to the block {v.all}"
  | _ => .error "a block of definitions begins with a definition"

/-- A declaration other than an inductive block: an axiom, a definition, a theorem, an opaque
constant, or a constant of the quotient, which stands for the quotient's declaration. A
`partial` or `unsafe` definition is read as a block of one, refused when its `all` names more. -/
def readDecl : Lean.ConstantInfo → Except String Check.Decl
  | .axiomInfo v =>
    mapR (readExpr v.levelParams v.type) fun t =>
      .axiomDecl v.name v.levelParams.length t v.isUnsafe
  | c@(.defnInfo v) =>
    if Check.safetyEqB v.safety .safe then
      both (readExpr v.levelParams v.type) (readExpr v.levelParams v.value) fun t b =>
        .defnDecl v.name v.levelParams.length t b v.safety
    else readDefns [c]
  | .thmInfo v =>
    both (readExpr v.levelParams v.type) (readExpr v.levelParams v.value) fun t b =>
      .thmDecl v.name v.levelParams.length t b
  | .opaqueInfo v =>
    both (readExpr v.levelParams v.type) (readExpr v.levelParams v.value) fun t b =>
      .opaqueDecl v.name v.levelParams.length t b v.isUnsafe
  | .quotInfo _ => .ok .quotDecl
  | c@(.inductInfo _) | c@(.ctorInfo _) | c@(.recInfo _) =>
    .error s!"{c.name} belongs to an inductive block"

/-! ## 4. Inductive blocks -/

/-- All the products of a term: their binder types and the body. -/
def peelAll : Expr → List Expr × Expr
  | .forallE A b => let p := peelAll b; (A :: p.1, p.2)
  | e => ([], e)

/-- The position of a name among the block's type formers. -/
def typeIdx (ns : List Name) (n : Name) : Option Nat := paramIdx ns n

/-- The number of arguments of a type annotation: two for `optParam` and `autoParam`, one for
`outParam` and `semiOutParam`, none for another constant. -/
def annotationArity (n : Name) : Nat :=
  if nameEqB n ``optParam || nameEqB n ``autoParam then 2
  else if nameEqB n ``outParam || nameEqB n ``semiOutParam then 1
  else 0

/-- A type with its annotations consumed (`Expr.consumeTypeAnnotations`): while it is an annotation
applied to exactly its arguments, its first argument. -/
def consume : Expr → Expr
  | .app (.app (.const n ls) a) b =>
    if annotationArity n = 2 then consume a else .app (.app (.const n ls) a) b
  | .app (.const n ls) a => if annotationArity n = 1 then consume a else .app (.const n ls) a
  | e => e

/-- How a field's type is read: recursive when it is `∀ xs, I params is` for the `j`-th type
former `I` of the block, the binders `xs` with their annotations consumed. -/
def fieldKind (names : List Name) (np : Nat) (ty : Expr) : FieldKind :=
  let (xs, body) := peelAll ty
  match (Expr.unApp body).1 with
  | .const n _ =>
    match typeIdx names n with
    | some j => .recursive (xs.map consume) j ((Expr.unApp body).2.drop np)
    | none => .nonrecursive
  | _ => .nonrecursive

/-- A constructor's fields, each with its level: its domain as declared, its type with the
annotations consumed, and its kind read from that type. -/
def readFields (ps names : List Name) (np : Nat) :
    List Expr → List Lean.Level → Except String (List Field)
  | [], [] => .ok []
  | d :: ds, l :: ls =>
    both (readLevel ps l) (readFields ps names np ds ls) fun lv fs =>
      ⟨d, consume d, lv, fieldKind names np (consume d)⟩ :: fs
  | _, _ => .error "the field levels do not match the fields"

/-- A constructor of the type former `tn`: its parameters, its fields and the indices of its
result. -/
def readCtor (ps names : List Name) (np : Nat) (tn : Name) (c : Lean.Constructor)
    (levels : List Lean.Level) : Except String Constructor :=
  match readExpr ps c.type with
  | .error m => .error m
  | .ok ty =>
    match Expr.peelForall np ty with
    | none => .error s!"{c.name} has fewer than {np} parameters"
    | some (params, rest) =>
      let (doms, res) := peelAll rest
      match Expr.unApp res with
      | (.const n _, args) =>
        if nameEqB n tn then
          mapR (readFields ps names np doms levels) fun fs => ⟨c.name, params, fs, args.drop np⟩
        else .error s!"{c.name} does not construct {tn}"
      | _ => .error s!"{c.name} does not construct {tn}"

/-- A type former: its indices, its level and its constructors. -/
def readType (ps names : List Name) (np : Nat) (t : Lean.InductiveType)
    (levels : List (List Lean.Level)) : Except String InductiveType :=
  match readExpr ps t.type with
  | .error m => .error m
  | .ok ty =>
    match Expr.peelForall np ty with
    | none => .error s!"{t.name} has fewer than {np} parameters"
    | some (_, rest) =>
      match peelAll rest with
      | (indices, .sort l) =>
        let rec ctors : List Lean.Constructor → List (List Lean.Level) →
            Except String (List Constructor)
          | [], [] => .ok []
          | c :: cs, ls :: lss => both (readCtor ps names np t.name c ls) (ctors cs lss) List.cons
          | _, _ => .error s!"the field levels do not match the constructors of {t.name}"
        mapR (ctors t.ctors levels) fun cs => ⟨t.name, ty, indices.map consume, l, cs, none⟩
      | _ => .error s!"{t.name} is not a family of sorts"

/-- **A block as the kernel receives it**, its universe parameters `ps`, its number of parameters
`np`, its type formers, and the level of each constructor's fields, read as the specification's
block. -/
def readInduct (ps : List Name) (np : Nat) (types : List Lean.InductiveType)
    (levels : List (List (List Lean.Level))) : Except String InductDecl :=
  let names := types.map (·.name)
  let rec go : List Lean.InductiveType → List (List (List Lean.Level)) →
      Except String (List InductiveType)
    | [], [] => .ok []
    | t :: ts, ls :: lss => both (readType ps names np t ls) (go ts lss) List.cons
    | _, _ => .error "the field levels do not match the type formers"
  match types with
  | [] => .error "an empty block"
  | t :: _ =>
    match readExpr ps t.type with
    | .error m => .error m
    | .ok ty =>
      match Expr.peelForall np ty with
      | none => .error s!"{t.name} has fewer than {np} parameters"
      | some (params, _) => mapR (go types levels) fun ts => ⟨ps.length, params.map consume, ts⟩

/-- A block as the kernel receives it (`Lean.Declaration.inductDecl`), with the number of
auxiliary type formers the kernel adds for its nested occurrences and the level of each
constructor's fields. -/
structure BlockInput where
  levelParams : List Name
  numParams : Nat
  types : List Lean.InductiveType
  isUnsafe : Bool
  numNested : Nat
  levels : List (List (List Lean.Level))

/-- The message of a nested block, which is not read. -/
def nestedMsg : String := "nested block"

/-- **A block read as the declaration the checker takes**; a nested block is refused. -/
def readBlock (b : BlockInput) : Except String Check.Decl :=
  if b.numNested = 0 then
    mapR (readInduct b.levelParams b.numParams b.types b.levels) (.inductDecl b.isUnsafe)
  else .error nestedMsg

end Mettapedia.Tools.Formats.Lean.KernelRead
