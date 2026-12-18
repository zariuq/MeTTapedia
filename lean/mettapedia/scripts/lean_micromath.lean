import Mettapedia.Tools.Formats.Lean.Derivation
import Mettapedia.Validation.Lean.MicromathCompile
import Mettapedia.Validation.Micromath.StreamReplaySound
import Mettapedia.Validation.Lean.MicromathBlocks
import Mettapedia.Validation.Lean.MicromathLargeElim
import Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit

/-!
Lean declarations as Micromath theorems of the Aczel model.

  questions EXPORT.ndjson QUESTIONS.inc
    The public questions of the export as a C catalog for the definition
    library: `NAME-formation` (a theorem's type is in Prop) and `NAME-typing`
    (the value is in the type). An inductive block asks `NAME-typing` for
    each of its constants and `REC-iota-CTOR` for each computation rule of
    its recursor record. Built from the export alone, with the same
    translation that the compiler uses, printed as C.

    A declaration with level parameters asks its questions over them, as a
    law over its parameters: under the guard that each parameter is a natural
    number and that the chain covers the bound `B` of the levels its typing may
    need (`Questions.bound`), the value belongs to the type. A declaration
    without parameters has the guard of the chain when its bound is above one.
    With `--weak-guard NAME` (a control) the bound of NAME is one lower.

    A proposition with no constructor, or with one constructor whose fields are
    propositions, may eliminate into every sort: its recursor then has a level
    parameter and is a function, whose value is `λ motive m t, m false … false`
    (`MicromathLargeElim`), and its typing and computation rule are questions
    over that level.

  compile EXPORT.ndjson EVIDENCE.ndjson QUESTION.umd LAWS.ump NAME-PART OUT.ump
    Replays the law library proof LAWS.ump on the question dump, checks every
    declaration's proof graph with `DerivationReplay.readProof` and compiles it
    with one law instance per inference, then writes the whole proof of the
    selected question and replays it. Slicing keeps the instructions the
    conclusion depends on; on a question dump that passes `dumpBounded` it
    never breaks a proof that replays (`StreamReplay.slice_complete_question`).

No search is performed. A graph or rule outside the fragment is declined.
Admission is a separate, checked precondition: every declaration and block is
admitted by Lean's admission before it is compiled, and a certificate shows
that the questions hold in the model.
-/

set_option autoImplicit false

open Lean4Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Tools.Formats.Micromath
open Mettapedia.Validation.Lean.DerivationReplay
open Mettapedia.Validation.Lean.MicromathCompile
open Mettapedia.Validation.Lean.MicromathLibrary
open Mettapedia.Validation.Micromath.StreamReplay
open Mettapedia.Validation.Lean.MicromathBlocks
open Mettapedia.Validation.Lean.MicromathLargeElim
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
open Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.Templates
open Mettapedia.Languages.Micromath.Terms (Term TDeriv Facts)
open Mettapedia.Languages.Micromath.LeanModel

/-! ## Questions -/

namespace Questions

/-! ### The bound of the chain -/

/-- The levels whose sorts a typing of a declaration may need below the chain:
the level after every sort the value mentions (a sort of the value is typed),
every sort of the type, read where the value inhabits it, the level after a sort
in an argument of the type, and the bound of every constant the value cites at
its levels. `value` says whether an expression is typed. -/
def contrib (bc : Lean.Name → Option VLevel) : Bool → VExpr → List VLevel
  | true, .sort l => [.succ l]
  | false, .sort l => [l]
  | true, .const c ls => (bc c).toList.map (VLevel.inst ls)
  | false, .const _ _ => []
  | m, .app f a => contrib bc m f ++ contrib bc true a
  | true, .lam A b => contrib bc false A ++ contrib bc true b
  | false, .lam A b => contrib bc false A ++ contrib bc false b
  | m, .forallE A b => contrib bc m A ++ contrib bc m b
  | _, .bvar _ => []

/-- The declared type of every constant of an export: of a definition, theorem
or axiom, and of the types, constructors and recursors of an inductive block. -/
def typesOf (decls : List ArenaDecl) (c : Lean.Name) : Option VExpr :=
  decls.findSome? fun
    | .induct b => ((b.types.find? (·.name == c)).map (·.type)).orElse fun _ =>
        ((b.ctors.find? (·.name == c)).map (·.type)).orElse fun _ => (b.recs.find? (·.name == c)).map (·.type)
    | d => if d.name == c then some d.type else none

/-- The level of the sort after `n` products of a type. -/
def sortAfter : VExpr → Nat → Option VLevel
  | .sort l, 0 => some l
  | .forallE _ B, n + 1 => sortAfter B n
  | _, _ => none

/-- The level of the sort that an application of a variable or a constant to
`n` arguments inhabits, read off the variable's binder domain or the constant's
declared type at its levels. -/
def spineSort (types : Lean.Name → Option VExpr) (Γ : List VExpr) : VExpr → Nat → Option VLevel
  | .app f _, n => spineSort types Γ f (n + 1)
  | .bvar i, n => Γ[i]? >>= (sortAfter · n)
  | .const c ls, n => (types c >>= (sortAfter · n)).map (VLevel.inst ls)
  | _, _ => none

/-- The level `l` when a term's type is visibly `Sort l`; `Γ` holds the binder
domains, innermost first. None when the type is not visibly a sort. -/
def sortLevel (types : Lean.Name → Option VExpr) : List VExpr → VExpr → Option VLevel
  | _, .sort l => some (.succ l)
  | Γ, .forallE A b => return .imax (← sortLevel types Γ A) (← sortLevel types (A :: Γ) b)
  | Γ, e => spineSort types Γ e 0

mutual
/-- The levels whose chain the compiler's typing of a term needs: the level
after a sort, which lies in the next sort; the bound of a constant's typing at
its levels; and the max of the levels of a product whose body is not in Prop.
An abstraction's domain, and the domain of a product into Prop, are read only
as equations; a conversion there may still type the arguments of its
applications (`converted`). None when a product's levels are not visible. -/
def needs (bc : Lean.Name → Option VLevel) (types : Lean.Name → Option VExpr) :
    List VExpr → VExpr → Option (List VLevel)
  | _, .sort l => some [.succ l]
  | _, .const c ls => some ((bc c).toList.map (VLevel.inst ls))
  | Γ, .app f a => return (← needs bc types Γ f) ++ (← needs bc types Γ a)
  | Γ, .lam A b => return (← converted bc types Γ A) ++ (← needs bc types (A :: Γ) b)
  | Γ, .forallE A b => do
    let u ← sortLevel types Γ A
    let v ← sortLevel types (A :: Γ) b
    let body ← needs bc types (A :: Γ) b
    if levelNat v = some 0 then return (← converted bc types Γ A) ++ body
    return (← needs bc types Γ A) ++ body ++ [.max u v]
  | _, .bvar _ => some []
/-- The levels a conversion of a term read as an equation may need: reducing
an application types its argument, so every argument of an application in the
term is typed. -/
def converted (bc : Lean.Name → Option VLevel) (types : Lean.Name → Option VExpr) :
    List VExpr → VExpr → Option (List VLevel)
  | Γ, .app f a => return (← converted bc types Γ f) ++ (← needs bc types Γ a)
  | Γ, .lam A b => return (← converted bc types Γ A) ++ (← converted bc types (A :: Γ) b)
  | Γ, .forallE A b => return (← converted bc types Γ A) ++ (← converted bc types (A :: Γ) b)
  | _, _ => some []
end

/-- `a` is below `b` at every assignment of the `n` parameters. -/
def below (n : Nat) (a b : VLevel) : Bool :=
  (Mettapedia.Languages.MM0.LeanLogic.Universe.prove n (.max a b) b).isSome

/-- The max of a list of levels, without the levels another one bounds; a
closed level becomes its numeral. -/
def bound (n : Nat) (ls : List VLevel) : VLevel :=
  let ls := ls.map fun l => match levelNat l with | some k => ofNat k | none => l
  let kept := ls.foldl (fun acc l =>
    if acc.any (fun k => below n l k) then acc else (acc.filter fun k => !below n k l) ++ [l]) []
  match kept with
  | [] => .zero
  | l :: rest => rest.foldl .max l

/-- A control: the bound one level lower, when it is a successor. -/
def weaker : VLevel → Except String VLevel
  | .succ l => .ok l
  | _ => .error "the bound is not a successor"

/-- The bound of the chain in a guard: none when the level is at most one,
since the chain up to one holds outright. -/
def chainBound (B : VLevel) : Option VLevel :=
  match levelNat B with
  | some k => if k ≤ 1 then none else some B
  | none => some B

/-! ### Printing terms as C -/

def kconsts : List KConst := [.truth, .two, .bvar0, .ctxId, .ctxTail, .falsity]
def kops : List KOp := [.imp, .and, .eq, .mem, .lift, .all, .comp, .pair, .lett, .round, .app, .lam, .pi, .next,
  .trunc, .sum, .sigma, .not, .nat, .succ, .join, .pred, .subset, .imax, .sortOf, .chain]

/-- The printer's vocabulary: a symbol for each named constant and operation;
the value of declaration `i` is symbol `1000 + i`. -/
def cVocab : Vocab where
  cst k := 10 + kconsts.idxOf k
  op f := 100 + kops.idxOf f
  p0 := 2
  p1 := 3
  universes := true
  menagerie := true
  levels := true
  sorts := true

def cstC : KConst → String
  | .truth => "definition_symbol(s,\"bool.True\")"
  | .two => "definition_symbol(s,\"set.Two\")"
  | .bvar0 => "definition_symbol(s,\"context.Bvar0\")"
  | .ctxId => "definition_symbol(s,\"context.Id\")"
  | .ctxTail => "definition_symbol(s,\"context.Tail\")"
  | .falsity => "definition_symbol(s,\"bool.False\")"

def opC : KOp → String
  | .imp => "definition_symbol(s,\"bool.Impl\")" | .and => "definition_symbol(s,\"bool.And\")"
  | .eq => "definition_symbol(s,\"eq.Eq\")" | .mem => "definition_symbol(s,\"set.In\")"
  | .lift => "definition_symbol(s,\"context.Lift\")" | .all => "definition_symbol(s,\"quant.All\")"
  | .comp => "definition_symbol(s,\"context.Comp\")" | .pair => "definition_symbol(s,\"bool.Pair\")"
  | .lett => "definition_symbol(s,\"context.Let\")" | .round => "definition_symbol(s,\"ite.RoundBool\")"
  | .app => "require_lean_app(s)" | .lam => "require_lean_lam(s)" | .pi => "require_lean_pi(s)"
  | .next => "require_lean_next(s)" | .trunc => "require_lean_trunc(s)" | .sum => "require_lean_sum(s)"
  | .sigma => "require_lean_sigma(s)" | .not => "definition_symbol(s,\"bool.Not\")"
  | .nat => "require_natural(s)" | .succ => "require_successor(s)"
  | .join => "definition_symbol(s,\"set.Union2\")" | .pred => "definition_symbol(s,\"set.Bigunion\")"
  | .subset => "definition_symbol(s,\"set.Subset\")" | .imax => "require_lean_imax(s)"
  | .sortOf => "require_lean_sort_of(s)" | .chain => "require_lean_chain(s)"

structure Code where
  refs : Std.HashMap String Nat := {}
  lines : Array String := #[]

abbrev Emit := StateT Code (Except String)

def share (rhs : String) : Emit String := do
  let st ← get
  if let some i := st.refs[rhs]? then return s!"t{i}"
  let i := st.lines.size
  set (Code.mk (st.refs.insert rhs i) (st.lines.push s!"  Symbol t{i} = {rhs};"))
  return s!"t{i}"

/-- The symbols of values: declaration `i` is `1000 + i`, and the large
recursor of block `i` is `recBase + i`. -/
def recBase : Nat := 1000000

/-- The C expression of a symbol of the printer's vocabulary. -/
def symC (n : Nat) : Except String String :=
  if n = 0 then .ok "X"
  else if n = 1 then .ok "Y"
  else if n = 2 then .ok "definition_symbol(s,\"bool.P0\")"
  else if n = 3 then .ok "definition_symbol(s,\"bool.P1\")"
  else if n ≥ recBase then .ok s!"lean_value_{n - recBase}_rec(s)"
  else if n ≥ 1000 then .ok s!"lean_value_{n - 1000}(s)"
  else match kconsts.find? (fun k => cVocab.cst k == n), kops.find? (fun f => cVocab.op f == n) with
    | some k, _ => .ok (cstC k)
    | none, some f => .ok (opC f)
    | none, none => .error s!"symbol {n} outside the printer's vocabulary"

/-- The C code that builds a term, sharing equal subterms. Every node is built
as written, `definition_term(s,f,x,y)`, also when `x = y`: `definition_unary`
reads `f(X)` as `f` itself, a different term. -/
def print : Term → Emit String
  | .sym 0 => pure "X"
  | .sym 1 => pure "Y"
  | .sym n => do share (← symC n)
  | .node f x y => do
    let fC ← match f with
      | .sym n => symC n
      | g => print g
    let xC ← print x
    share s!"definition_term(s,{fC},{xC},{← print y})"

/-- Whether a term mentions one of the operations. -/
def mentions (ops : List KOp) : Term → Bool
  | .sym n => ops.any fun f => cVocab.op f == n
  | .node f x y => mentions ops f || mentions ops x || mentions ops y

/-- The definitions a printed term needs before its own: the menagerie when it
mentions one of its operations, and the levels, or the levels with the sorts
and the chain, when it mentions a level. A question defines all of each, so
that its dump has the whole menagerie and the whole level calculus. -/
def requires (t : Term) : String :=
  let men := if mentions [.trunc, .sum, .sigma] t then
      "  require_lean_trunc(s); require_lean_sum(s); require_lean_sigma(s);\n" else ""
  let levels := if mentions [.sortOf, .chain] t then "  require_lean_sorts(s);\n"
    else if mentions [.nat, .succ, .join, .pred, .subset, .imax] t then "  require_lean_levels(s);\n" else ""
  men ++ levels

/-- A C function returning the term `r` that the code `st` builds, after the
definitions it needs. -/
def emit (name needs : String) (r : String) (st : Code) : String :=
  s!"static Symbol {name}(DefinitionState *s) \{\n  require_lean_app(s); require_lean_lam(s); require_lean_pi(s);\n" ++
    needs ++ String.intercalate "\n" st.lines.toList ++ s!"\n  return {r};\n}\n"

def function (name : String) (t : Term) : Except String String := do
  let (r, st) ← (print t).run {}
  return emit name (requires t) r st

/-- A membership or an equation of two named terms, as one C expression. -/
def member (name a b : String) : String :=
  s!"static Symbol {name}(DefinitionState *s) \{\n  return definition_term(s,definition_symbol(s,\"set.In\"),{a},{b});\n}\n"

def equation (name a b : String) : String :=
  s!"static Symbol {name}(DefinitionState *s) \{\n  return definition_term(s,definition_symbol(s,\"eq.Eq\"),{a},{b});\n}\n"

/-- A row of the catalog. -/
def row (label description key fn : String) : String :=
  s!"  \{\"{label}\",\"{description}\",\{\"{key}\",NULL,0,0,{fn},NULL}},"

def need {α : Type} : Option α → String → Except String α
  | some a, _ => .ok a
  | none, msg => .error msg

/-- A typing question: under the guard, when there is one, the value belongs to the type. -/
def question (V : Vocab) (guard : List Term) (v t : Term) : Term :=
  if guard.isEmpty then mem V v t else imp V (conjList V guard) (mem V v t)

/-- The value of a proposition of the fragment: the truncation of the sum of its
constructors' telescopes, built from the last constructor and the last field.
Every question that mentions it defines the whole menagerie. -/
def skeleton (name : String) (cs : Consts) (P : PropBlock) : Except String String := do
  let V := cVocab
  let body : Emit (String × Term) := do
    let mut acc := falsity V
    let mut accC ← print acc
    for (_, fields) in P.ctors.reverse do
      let mut tel := V.T
      let mut telC ← print tel
      for F in fields.reverse do
        let FT ← liftM (m := Except String) (need (tr V cs none F) s!"{P.name}: a field outside the fragment")
        let FC ← print FT
        tel := sigma V FT tel
        telC ← share s!"definition_term(s,{opC .sigma},{FC},{telC})"
      acc := sum V tel acc
      accC ← share s!"definition_term(s,{opC .sum},{telC},{accC})"
    let r ← share s!"definition_term(s,{opC .trunc},{accC},{accC})"
    return (r, trunc V acc)
  let ((r, t), st) ← body.run {}
  return emit name (requires t) r st

/-- The levels of a declaration's typing: what the compiler's typing of the
value needs, and what a conversion of the value's type to the declared type
may need. None when a product's levels are not visible. -/
def typingNeeds (bounds : Lean.Name → Option VLevel) (types : Lean.Name → Option VExpr) (v t : VExpr) :
    Option (List VLevel) :=
  return (← needs bounds types [] v) ++ (← converted bounds types [] t)

/-- The bound of a declaration's typing question: `typingNeeds`, or, when a
product's levels are not visible, the levels `contrib` collects from the value
and the type. The control `weak` lowers the bound of the named declaration by one. -/
def typingBound (weak : Option Lean.Name) (name : Lean.Name) (U : Nat) (bounds : Lean.Name → Option VLevel)
    (types : Lean.Name → Option VExpr) (v t : VExpr) : Except String VLevel := do
  let B := match typingNeeds bounds types v t with
    | some ls => bound U ls
    | none => bound U (contrib bounds true v ++ contrib bounds false t)
  if weak == some name then weaker B else return B

/-- The declarations whose bound falls back to the levels `contrib` collects,
because some product's levels are not visible: the typing of a value, and the
formation of a theorem's type. -/
def fallbacks (decls : List ArenaDecl) : List String :=
  let types := typesOf decls
  decls.foldr (fun d acc =>
    let value := match d.value? with
      | some v => if (typingNeeds (fun _ => none) types v d.type).isNone then [s!"{d.name}-typing"] else []
      | none => []
    let formation := match d with
      | .thm _ => if (needs (fun _ => none) types [] d.type).isNone then [s!"{d.name}-formation"] else []
      | _ => []
    value ++ formation ++ acc) []

/-- The bound of a theorem's formation question, from the typing of its type. -/
def formationBound (U : Nat) (bounds : Lean.Name → Option VLevel) (types : Lean.Name → Option VExpr)
    (t : VExpr) : VLevel :=
  match needs bounds types [] t with
  | some ls => bound U ls
  | none => bound U (contrib bounds true t)

def catalog (decls : List ArenaDecl) (weak : Option Lean.Name := none) : Except String String := do
  let V := cVocab
  let types := typesOf decls
  let mut cs : Consts := ⟨fun _ => none, fun _ => none⟩
  let mut bounds : Lean.Name → Option VLevel := fun _ => none
  let mut out := #["/* Public questions of a Lean export, as Micromath definitions. Generated. */\n" ++
    "#include \"lean-universes.h\"\n#include \"lean-menagerie.h\"\n#include \"lean-levels.h\"\n" ++
    "#include \"definitions/set-theory.h\"\n" ++
    "static Symbol lean_proof(DefinitionState *s) { return definition_symbol(s,\"bool.False\"); }\n"]
  let mut rows := #[]
  for d in decls, i in [:decls.length] do
    let label := d.name.toString
    unless label.toList.all fun c => c.isAlphanum || c == '_' || c == '.' do
      throw s!"{label}: unsupported characters in a declaration name"
    match d with
    | .thm _ | .defn _ =>
      let some v := d.value? | throw s!"{label}: missing value"
      let U := d.levelParams.length
      let ps := formalParams V U
      let ρ : Option LevelEnv := if U = 0 then none else some ⟨0, ps⟩
      let vT ← need (tr V cs ρ v) s!"{label}: the value is outside the fragment"
      let tT ← need (tr V cs ρ d.type) s!"{label}: the type is outside the fragment"
      let B ← typingBound weak d.name U bounds types v d.type
      let guard := guardTerms V ps (chainBound B)
      -- an unguarded question is the membership of the value's and the type's terms
      out := out.push (← function s!"lean_type_{i}" tT)
      out := out.push (← function s!"lean_value_{i}" vT)
      if guard.isEmpty then
        out := out.push (member s!"lean_typing_{i}" s!"lean_value_{i}(s)" s!"lean_type_{i}(s)")
      else
        out := out.push (← function s!"lean_typing_{i}" (question V guard (.sym (1000 + i)) tT))
      rows := rows.push (row s!"{label}-typing" "the value belongs to the type" s!"challenge.lean.typing.{label}.v1"
        s!"lean_typing_{i}")
      if d matches .thm _ then
        let Bf := formationBound U bounds types d.type
        let gf := guardTerms V ps (chainBound Bf)
        if gf.isEmpty then
          out := out.push (member s!"lean_formation_{i}" s!"lean_type_{i}(s)" "definition_symbol(s,\"set.Two\")")
        else
          out := out.push (← function s!"lean_formation_{i}" (question V gf tT (two V)))
        rows := rows.push (row s!"{label}-formation" "the type belongs to Prop"
          s!"challenge.lean.formation.{label}.v1" s!"lean_formation_{i}")
      let old := cs
      if U = 0 then cs := ⟨fun c => if c = d.name then some (.sym (1000 + i)) else old.mono c, old.poly⟩
      else
        let closedInst : List VLevel → Option Term := fun ls => tr V old none (v.instL ls)
        cs := ⟨old.mono, fun c => if c = d.name then some ⟨U, .sym (1000 + i), closedInst⟩ else old.poly c⟩
      let oldB := bounds
      bounds := fun c => if c = d.name then some B else oldB c
    | .induct b =>
      -- small elimination, or large elimination with one level parameter
      let (P, large) ← match PropBlock.ofTypes b with
        | .ok P => pure (P, false)
        | .error e =>
          if b.recs.any (fun r => !r.levelParams.isEmpty) then
            match largeOfTypes b with
            | .ok P => pure (P, true)
            | .error e' => throw e'
          else throw e
      out := out.push (← skeleton s!"lean_value_{i}" cs P)
      let old := cs
      let proofs := (if large then [] else [P.recursor]) ++ P.ctors.map (·.1)
      cs := ⟨fun c => if c = P.name then some (.sym (1000 + i)) else if c ∈ proofs then some (falsity V) else old.mono c,
        old.poly⟩
      out := out.push (member s!"lean_typing_{i}" s!"lean_value_{i}(s)" "definition_symbol(s,\"set.Two\")")
      rows := rows.push (row s!"{P.name}-typing" "the proposition belongs to Prop"
        s!"challenge.lean.typing.{P.name}.v1" s!"lean_typing_{i}")
      let mut j := 0
      for c in b.ctors do
        let tT ← need (tr V cs none c.type) s!"{c.name}: the type is outside the fragment"
        out := out.push (← function s!"lean_type_{i}_{j}" tT)
        out := out.push (member s!"lean_typing_{i}_{j}" "lean_proof(s)" s!"lean_type_{i}_{j}(s)")
        rows := rows.push (row s!"{c.name}-typing" "the constructor belongs to its type"
          s!"challenge.lean.typing.{c.name}.v1" s!"lean_typing_{i}_{j}")
        j := j + 1
      for r in b.recs do
        if large then
          -- the recursor is a function: a law over its level, its value the large value
          let recV ← match P.ctors with
            | [] => pure P.largeValueEmpty
            | [(c, fields)] => pure (P.largeValue c fields.length)
            | _ => throw s!"{r.name}: large elimination with several constructors"
          let ps := formalParams V 1
          let ρ : Option LevelEnv := some ⟨0, ps⟩
          let vT ← need (tr V cs ρ recV) s!"{r.name}: the value is outside the fragment"
          let tT ← need (tr V cs ρ r.type) s!"{r.name}: the type is outside the fragment"
          let Brec := bound 1 (contrib bounds true recV ++ contrib bounds false r.type)
          out := out.push (← function s!"lean_value_{i}_rec" vT)
          out := out.push (← function s!"lean_typing_{i}_rec"
            (question V (guardTerms V ps (chainBound Brec)) (.sym (recBase + i)) tT))
          rows := rows.push (row s!"{r.name}-typing" "the recursor belongs to its type"
            s!"challenge.lean.typing.{r.name}.v1" s!"lean_typing_{i}_rec")
          let old2 := cs
          cs := ⟨old2.mono, fun c' => if c' = r.name then
            some ⟨1, .sym (recBase + i), fun ls => tr V old2 none (recV.instL ls)⟩ else old2.poly c'⟩
          let oldB := bounds
          bounds := fun c' => if c' = r.name then some Brec else oldB c'
          let mut k := 0
          for rule in r.rules do
            let (c, fields) ← match P.ctors with
              | [cf] => pure cf
              | _ => throw s!"{r.name}: a computation rule without its constructor"
            let lhs := P.largeRuleLhs c fields
            let lT ← need (tr V cs ρ lhs) s!"{r.name}: a rule outside the fragment"
            let rT ← need (tr V cs ρ rule.rhs) s!"{r.name}: a rule outside the fragment"
            let Bi := bound 1 (contrib bounds true lhs ++ contrib bounds true rule.rhs)
            let gi := guardTerms V ps (chainBound Bi)
            out := out.push (← function s!"lean_iota_lhs_{i}_{k}" lT)
            out := out.push (← function s!"lean_iota_rhs_{i}_{k}" rT)
            if gi.isEmpty then
              out := out.push (equation s!"lean_iota_{i}_{k}" s!"lean_iota_lhs_{i}_{k}(s)" s!"lean_iota_rhs_{i}_{k}(s)")
            else
              out := out.push (← function s!"lean_iota_{i}_{k}" (imp V (conjList V gi) (equ V lT rT)))
            rows := rows.push (row s!"{r.name}-iota-{rule.ctor}" "the computation rule holds"
              s!"challenge.lean.iota.{r.name}.{rule.ctor}.v1" s!"lean_iota_{i}_{k}")
            k := k + 1
        else
        let tT ← need (tr V cs none r.type) s!"{r.name}: the type is outside the fragment"
        out := out.push (← function s!"lean_type_{i}_rec" tT)
        out := out.push (member s!"lean_typing_{i}_rec" "lean_proof(s)" s!"lean_type_{i}_rec(s)")
        rows := rows.push (row s!"{r.name}-typing" "the recursor belongs to its type"
          s!"challenge.lean.typing.{r.name}.v1" s!"lean_typing_{i}_rec")
        let mut k := 0
        for rule in r.rules do
          let some (_, fields) := P.ctors.find? (·.1 == rule.ctor)
            | throw s!"{r.name}: a rule for an unknown constructor"
          -- the rule's binders are the recursor's before the major premise, then the constructor's fields
          let some (binders, _) := unPi (r.numParams + r.numMotives + r.numMinors) r.type
            | throw s!"{r.name}: the recursor's type has too few binders"
          let lhs := lamTel (binders ++ fields) (.app (applyVars (.const r.name []) binders.length fields.length)
            (applyVars (.const rule.ctor []) fields.length 0))
          let lT ← need (tr V cs none lhs) s!"{r.name}: a rule outside the fragment"
          let rT ← need (tr V cs none rule.rhs) s!"{r.name}: a rule outside the fragment"
          out := out.push (← function s!"lean_iota_lhs_{i}_{k}" lT)
          out := out.push (← function s!"lean_iota_rhs_{i}_{k}" rT)
          out := out.push (equation s!"lean_iota_{i}_{k}" s!"lean_iota_lhs_{i}_{k}(s)" s!"lean_iota_rhs_{i}_{k}(s)")
          rows := rows.push (row s!"{r.name}-iota-{rule.ctor}" "the computation rule holds"
            s!"challenge.lean.iota.{r.name}.{rule.ctor}.v1" s!"lean_iota_{i}_{k}")
          k := k + 1
    | _ => throw s!"{label}: only theorems, definitions and inductive propositions without recursive arguments are in the fragment"
  return String.join out.toList ++ "static const DefinitionChallenge questions[] = {\n" ++
    String.intercalate "\n" rows.toList ++ "\n};\n"

end Questions

/-! ## Compilation -/

def orThrow {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def decodeExport (bytes : ByteArray) : IO DecodedExport :=
  match decodeBytes bytes with
  | .ok e => pure e
  | .rejected m => throw (IO.userError s!"invalid export: {m}")
  | .declined m => throw (IO.userError s!"unsupported export: {m}")

/-! ## The guard of a declaration -/

section Guards

variable {base : Facts} (L : Library base)

/-- A conjunct of a guard is rounded: a level's naturality or a chain. -/
def roundAtom (Lv : LevelLaws base L.K) (Sr? : Option (SortLaws base L.K)) (x : Terms.Term) :
    Option (TDeriv base (Terms.eqn (round L.K.V x) x)) :=
  let a : Terms.Term := match x with
    | .node _ a _ => a
    | t => t
  if h : x = natT L.K.V a then some (by rw [h]; exact L.K.eqnAt Lv.roundNat (Args.ofList 1 [a]))
  else if h' : x = chainT L.K.V a then Sr?.map fun Sr => by rw [h']; exact L.K.eqnAt Sr.roundChain (Args.ofList 1 [a])
  else none

/-- A guard is rounded. -/
def roundGuard (Lv : LevelLaws base L.K) (Sr? : Option (SortLaws base L.K)) :
    (terms : List Terms.Term) → Option (TDeriv base (Terms.eqn (round L.K.V (conjList L.K.V terms)) (conjList L.K.V terms)))
  | [] => none
  | [x] => roundAtom L Lv Sr? x
  | x :: y :: ys => do
    let rx ← roundAtom L Lv Sr? x
    let rr ← roundGuard Lv Sr? (y :: ys)
    return (L.K.eqnAt L.roundAnd (Args.ofList 2 [x, conjList L.K.V (y :: ys)])).trans (L.congrBin .and rx rr)

/-- Conjunct `i` of a guard follows from it. -/
def conjAt (Lv : LevelLaws base L.K) :
    (terms : List Terms.Term) → (i : Nat) → Option ((t : Terms.Term) × L.Truth (imp L.K.V (conjList L.K.V terms) t))
  | [x], 0 => some ⟨x, L.impReflAt Lv x⟩
  | x :: y :: ys, 0 => some ⟨x, L.andHeadAt Lv x (conjList L.K.V (y :: ys))⟩
  | x :: y :: ys, i+1 => (conjAt Lv (y :: ys) i).map fun ⟨t, p⟩ => ⟨t, L.weakenAt x p⟩
  | _, _ => none

/-- The level context of a declaration with `U` level parameters and chain
bound `B`: its root predicate is its guard. -/
def levelCtx (U : Nat) (B : VLevel) : Except String L.LevelCtx := do
  let V := L.K.V
  let ps := formalParams V U
  let bound? := Questions.chainBound B
  let terms := guardTerms V ps bound?
  let ρ0 : Option LevelEnv := if U = 0 then none else some ⟨0, ps⟩
  let one (G : Terms.Term) : Option (L.Truth (imp V G (chainT V (lvlT V ps (ofNat 1))))) :=
    L.srt.map fun Sr => by rw [lvlT_ofNat]; exact L.K.truthAt Sr.chainOne (Args.ofList 1 [G])
  if terms.isEmpty then
    return ⟨ρ0, L.trueRoot, ps, U, fun _ => none, ofNat 1, one V.T⟩
  let Lv ← match L.lvl with
    | some Lv => pure Lv
    | none => .error "the dump does not define the levels"
  let r ← match roundGuard L Lv L.srt terms with
    | some r => pure r
    | none => .error "the guard is not a conjunction of level facts"
  let R : Library.Root base V := ⟨conjList V terms, r⟩
  let natP : (i : Nat) → Option (L.Truth (imp V R.G (natT V (ps.getD i (falsity V))))) := fun i =>
    if i < U then (conjAt L Lv terms i).bind fun ⟨t, p⟩ =>
      if h : t = natT V (ps.getD i (falsity V)) then some (h ▸ p) else none
    else none
  match bound? with
  | some b =>
    let chain := (conjAt L Lv terms U).bind fun ⟨t, p⟩ =>
      if h : t = chainT V (lvlT V ps b) then some (h ▸ p) else none
    return ⟨ρ0, R, ps, U, natP, b, chain⟩
  | none => return ⟨ρ0, R, ps, U, natP, ofNat 1, one R.G⟩

/-- The question of a typing at the root of its declaration: its full reading,
then the typing, under the guard when there is one. -/
def rootQuestion (C : L.LevelCtx) {v t : Terms.Term} (ev : L.Truth (readR L.K.V C.R.G v v t)) :
    Except String ((φ : Terms.Term) × L.Truth φ) :=
  if h : C.R.G = L.K.V.T then .ok ⟨_, L.atRoot (h ▸ ev)⟩
  else match L.lvl with
    | some Lv => .ok ⟨_, L.atRootGuard C.R Lv ev⟩
    | none => .error "a guarded question needs the levels"

end Guards

/-- Compile the selected question. -/
def compile (exportPath evidencePath umdPath lawsPath target outPath : String) (weak : Option Lean.Name := none) :
    IO Unit := do
  let decoded ← decodeExport (← IO.FS.readBinFile exportPath)
  let evidence := ((← IO.FS.readFile evidencePath).splitOn "\n").filter (· ≠ "")
  let dump ← orThrow (readDump (← IO.FS.readBinFile umdPath))
  -- the hypothesis of slicing completeness (StreamReplay.slice_complete_question)
  unless dumpBounded dump do throw (IO.userError "the question dump mentions a symbol above its last constant")
  let laws ← orThrow (Mettapedia.Tools.Formats.Micromath.readProof (← IO.FS.readBinFile lawsPath))
  let rs ← orThrow (replayState dump laws)
  let r : Replayed := ⟨rs.slots, rs.frontier, rs.ops, rs.defs, rs.last⟩
  let B := r.base
  let (V, S) ← orThrow (vocab dump)
  let L ← orThrow (library B V S)
  IO.println s!"library: {laws.size} instructions replayed, {Laws.rules.length} rule laws and {Laws.equations.length} equations checked"
  let mut prior := Prefix.empty
  let mut constants : Array Lean.Name := #[]
  let mut table : Lean.Name → Option (Library.Const B.facts L.K.V) := fun _ => none
  let mut ptable : Lean.Name → Option (Library.PolyConst B.facts L.K.V) := fun _ => none
  let mut typings : Typings L := fun _ => none
  let mut ptypings : PolyTypings L := fun _ => none
  let mut bounds : Lean.Name → Option VLevel := fun _ => none
  let declared := Questions.typesOf decoded.decls
  let mut goal : Option ((φ : Terms.Term) × L.Truth φ) := none
  let mut infos : List Mettapedia.Languages.Lean.Spec.ConstInfo := []
  let mut eqs : List Mettapedia.Languages.Lean.Spec.Equation := []
  let mut quotInit := false
  unless decoded.decls.length == evidence.length do
    throw (IO.userError s!"{decoded.decls.length} declarations but {evidence.length} evidence records")
  for (d, line) in decoded.decls.zip evidence do
    -- the selected question depends only on the declarations up to its own
    if goal.isSome then break
    let label := d.name.toString
    -- a block is recomputed by the shared admission pass
    let blocks : BlockMap ← if d matches .induct _ || d matches .quot _ then
        match admitInductBlocks5aAux 256 infos eqs quotInit [] [d] with
        | .ok bs => pure (blockMapOfList bs)
        | .error (.declined m) => throw (IO.userError s!"{label}: {m}")
        | .error (.rejected m) => throw (IO.userError s!"{label}: the block is rejected: {m}")
      else pure fun _ => none
    let s ← match prior.build blocks [d] with
      | .ok [s] => pure s
      | _ => throw (IO.userError s!"{label}: public statement or reserved name conflict")
    unless s.letClaims.isEmpty do throw (IO.userError s!"{label}: let annotations are outside the fragment")
    let ev ← orThrow (Mettapedia.Tools.Formats.Lean.Derivation.decode constants d line)
    let some is := specInfosOfDecl blocks d | throw (IO.userError s!"{label}: missing installed records")
    let some es := specEqnsOfDecl blocks d | throw (IO.userError s!"{label}: missing installed equations")
    let env := prior.environment
    if let .induct b := d then
      unless ev.value.isEmpty do throw (IO.userError s!"{label}: unexpected proof in an inductive admission")
      match PropBlock.ofBlock b with
      | .ok P =>
        -- without the menagerie in the dump, the block's constants stay outside the fragment
        if let some M := L.men then
          let r ← orThrow (compileBlock L M table typings P)
          table := r.table
          typings := withTypings L typings r.typings
          for (c, e) in r.typings do
            if target == s!"{c}-typing" then goal := some ⟨_, e.2.2⟩
          for (c, e) in r.iotas do
            if target == s!"{P.recursor}-iota-{c}" then goal := some e
      | .error e =>
        unless b.recs.any (fun r => !r.levelParams.isEmpty) do throw (IO.userError s!"{label}: {e}")
        let P ← orThrow (largeOfBlock b)
        if let some M := L.men then
          let Lg ← orThrow (largeLaws B L.K)
          let some r := b.recs.head? | throw (IO.userError s!"{label}: one recursor is expected")
          let types : Lean.Name → Option VExpr := fun n => (env.constants n).map (·.type)
          match hc : P.ctors with
          | [] =>
            -- no constructor: the proposition is the truncation of the empty type
            let ⟨T', A, hA0, entries⟩ ← orThrow (emptyParts L M table P)
            table := T'
            typings := withTypings L typings entries
            for (c, e) in entries do
              if target == s!"{c}-typing" then goal := some ⟨_, e.2.2⟩
            let recV := P.largeValueEmpty
            let Brec := Questions.bound 1 (Questions.contrib bounds true recV ++ Questions.contrib bounds false r.type)
            let oldB := bounds
            bounds := fun c' => if c' = r.name then some Brec else oldB c'
            if L.lvl.isSome && L.srt.isSome then
            let Crec ← orThrow (levelCtx L 1 Brec)
            let some vT := tr L.K.V (Library.values table ptable) Crec.ρ0 recV
              | throw (IO.userError s!"{r.name}: the value is outside the fragment")
            let pold := ptable
            let inst : List VLevel → Option Terms.Term := fun ls => tr L.K.V (Library.values table pold) none (recV.instL ls)
            let closedOk : (ls : List VLevel) → (t : Terms.Term) → inst ls = some t → (S : Terms.Term) →
                Option (TDeriv B.facts (Terms.eqn (comp L.K.V t S) t)) := fun ls t _ S =>
              (L.closedPush table pold S (recV.instL ls) 0).bind fun p =>
                if h : p.eT = t ∧ p.t = t then some (by have e := p.ev; rw [h.1, h.2] at e; exact e) else none
            ptable := fun c' => if c' = r.name then some ⟨⟨1, vT, inst⟩, closedOk⟩ else pold c'
            let ⟨vT', tT, _, _, evr⟩ ← orThrow (largeRecTypingEmpty L table ptable Crec Lg P A hA0)
            unless vT' = vT do throw (IO.userError s!"{r.name}: the value's term differs")
            if target == s!"{r.name}-typing" then goal := some (← orThrow (rootQuestion L Crec evr))
            if let some Lv := L.lvl then
              if hG : Crec.R.G = conjList L.K.V (guardTerms L.K.V (formalParams L.K.V 1) (Questions.chainBound Brec)) then
                let pt : Library.PolyTyping L := ⟨1, Questions.chainBound Brec, vT', tT, recV, r.type,
                  by rw [← hG]; exact L.atRootGuard Crec.R Lv evr⟩
                ptypings := fun c' => if c' = r.name then some pt else ptypings c'
          | [(c, fields)] =>
            let parts ← orThrow (largeParts L M table P)
            table := parts.table
            typings := withTypings L typings parts.typings
            for (c, e) in parts.typings do
              if target == s!"{c}-typing" then goal := some ⟨_, e.2.2⟩
            have htel : telTerm L parts.table fields = some parts.tel := by
              have := parts.htel; rw [hc] at this; exact this
            let recV := P.largeValue c fields.length
            let Brec := Questions.bound 1 (Questions.contrib bounds true recV ++ Questions.contrib bounds false r.type)
            let oldB := bounds
            bounds := fun c' => if c' = r.name then some Brec else oldB c'
            -- the recursor's questions mention its level: a dump without the levels has none of them
            if L.lvl.isSome && L.srt.isSome then
            let Crec ← orThrow (levelCtx L 1 Brec)
            -- the recursor's table entry: its value at the formal level, and its closed instances
            let some vT := tr L.K.V (Library.values table ptable) Crec.ρ0 recV
              | throw (IO.userError s!"{r.name}: the value is outside the fragment")
            let pold := ptable
            let inst : List VLevel → Option Terms.Term := fun ls => tr L.K.V (Library.values table pold) none (recV.instL ls)
            let closedOk : (ls : List VLevel) → (t : Terms.Term) → inst ls = some t → (S : Terms.Term) →
                Option (TDeriv B.facts (Terms.eqn (comp L.K.V t S) t)) := fun ls t _ S =>
              (L.closedPush table pold S (recV.instL ls) 0).bind fun p =>
                if h : p.eT = t ∧ p.t = t then some (by have e := p.ev; rw [h.1, h.2] at e; exact e) else none
            ptable := fun c' => if c' = r.name then some ⟨⟨1, vT, inst⟩, closedOk⟩ else pold c'
            -- its typing, under its guard
            let ⟨vT', tT, _, _, evr⟩ ← orThrow (largeRecTyping L table ptable Crec M Lg typings types P c fields
              parts.A parts.tel htel parts.hA)
            unless vT' = vT do throw (IO.userError s!"{r.name}: the value's term differs")
            if target == s!"{r.name}-typing" then goal := some (← orThrow (rootQuestion L Crec evr))
            if let some Lv := L.lvl then
              if hG : Crec.R.G = conjList L.K.V (guardTerms L.K.V (formalParams L.K.V 1) (Questions.chainBound Brec)) then
                let pt : Library.PolyTyping L := ⟨1, Questions.chainBound Brec, vT', tT, recV, r.type,
                  by rw [← hG]; exact L.atRootGuard Crec.R Lv evr⟩
                ptypings := fun c' => if c' = r.name then some pt else ptypings c'
            -- its computation rule, under the rule's guard
            for rule in r.rules do
              let lhs := P.largeRuleLhs c fields
              let Bi := Questions.bound 1 (Questions.contrib bounds true lhs ++ Questions.contrib bounds true rule.rhs)
              let Ci ← orThrow (levelCtx L 1 Bi)
              if hval : trAt L table ptable Ci 0 recV = some vT' then
                let ⟨l, rr, _, _, evi⟩ ← orThrow (largeIota L table ptable Ci M typings types P c fields parts.A
                  parts.tel htel parts.hA vT' hval)
                if target == s!"{r.name}-iota-{rule.ctor}" then
                  if hT : Ci.R.G = L.K.V.T then
                    goal := some ⟨_, (hT ▸ evi : L.Truth (readE L.K.V L.K.V.T l rr)).trans (L.unit _)⟩
                  else goal := some ⟨_, evi⟩
              else throw (IO.userError s!"{r.name}: the value's term differs at the rule's level")
          | _ => throw (IO.userError s!"{r.name}: large elimination with several constructors")
    let u := s.decl.levelParams.length
    -- the producer's check
    if let some fc := s.formation? then
      unless (Mettapedia.Validation.Lean.DerivationReplay.readProof env prior.envClosed prior.lookup u fc.facts [] s.decl.type s.decl.type (.sort .zero)
          ev.formation).isSome do
        throw (IO.userError s!"{label}: formation proof does not derive its judgment")
    if let some v := s.decl.value? then
      unless (Mettapedia.Validation.Lean.DerivationReplay.readProof env prior.envClosed prior.lookup u s.facts [] v v s.decl.type ev.value).isSome do
        throw (IO.userError s!"{label}: proof does not derive its judgment")
      -- the guard of the typing question: the bound of the chain, from the export
      let Bv ← orThrow (Questions.typingBound weak d.name u bounds declared v s.decl.type)
      if (u > 0 || (Questions.chainBound Bv).isSome) && (L.lvl.isNone || L.srt.isNone) then
        -- a dump without the levels has no question about this declaration, or about what cites it
        let oldB := bounds
        bounds := fun c => if c = d.name then some Bv else oldB c
      else
      let C ← orThrow (levelCtx L u Bv)
      -- the compiler: one law instance per inference
      let nodes := readNodes L table ptable C env prior.envClosed prior.lookup u s.facts typings ptypings [] ev.value
      let some n := nodes | throw (IO.userError s!"{label}: the compiler's graph reader refuses the proof")
      let some (_, side) := n.as L table ptable C env u s.facts v v s.decl.type
        | throw (IO.userError s!"{label}: the proof graph concludes another judgment")
      let typed : Except String ((vT : Terms.Term) × (tT : Terms.Term) × L.Truth (readR L.K.V C.R.G vT vT tT)) := do
        let sd ← side
        let ⟨t, _, ev⟩ ← sd.full.get
        have hab : sd.aT = sd.bT := same sd.ha sd.hb
        have hg : sd.g = [] := same sd.hg rfl
        have ev' : L.Truth (readR L.K.V C.R.G sd.aT sd.aT t) := by
          rw [hg, ← hab] at ev
          exact ev
        return ⟨sd.aT, t, ev'⟩
      if target == label ++ "-typing" then
        match typed with
        | .ok ⟨_, _, p⟩ => goal := some (← orThrow (rootQuestion L C p))
        | .error e => throw (IO.userError s!"{label}: {e}")
      if target == label ++ "-formation" then
        let some fc := s.formation? | throw (IO.userError s!"{label}: no formation question")
        let _ := fc
        let Bf := Questions.formationBound u bounds declared s.decl.type
        let Cf ← orThrow (levelCtx L u Bf)
        let fnodes := readNodes L table ptable Cf env prior.envClosed prior.lookup u s.facts typings ptypings [] ev.formation
        let some fnode := fnodes | throw (IO.userError s!"{label}: the compiler's graph reader refuses the formation proof")
        let some (_, fside) := fnode.as L table ptable Cf env u s.facts s.decl.type s.decl.type (.sort .zero)
          | throw (IO.userError s!"{label}: the formation graph concludes another judgment")
        let formed : Except String ((φ : Terms.Term) × L.Truth φ) := do
          let sd ← fside
          let ⟨t, _, ev⟩ ← sd.full.get
          have hab : sd.aT = sd.bT := same sd.ha sd.hb
          have hg : sd.g = [] := same sd.hg rfl
          have e : L.Truth (readR L.K.V Cf.R.G sd.aT sd.aT t) := by
            rw [hg, ← hab] at ev
            exact ev
          rootQuestion L Cf e
        match formed with
        | .ok p => goal := some p
        | .error e => throw (IO.userError s!"{label}: {e}")
      -- the typing for later citations
      if let .ok ⟨vT, tT, p⟩ := typed then
        if h : C.R.G = L.K.V.T then
          let entry : (cT : Terms.Term) × (tT : Terms.Term) × L.Truth (mem L.K.V cT tT) := ⟨vT, tT, L.atRoot (h ▸ p)⟩
          typings := fun c => if c = d.name then some entry else typings c
        else if let some Lv := L.lvl then
          if hG : C.R.G = conjList L.K.V (guardTerms L.K.V (formalParams L.K.V u) (Questions.chainBound Bv)) then
            let pt : Library.PolyTyping L := ⟨u, Questions.chainBound Bv, vT, tT, v, s.decl.type,
              by rw [← hG]; exact L.atRootGuard C.R Lv p⟩
            ptypings := fun c => if c = d.name then some pt else ptypings c
      -- the table entry: the value's term
      match (tr L.K.V (Library.values table ptable) C.ρ0 v) with
      | some vT =>
        let old := table
        let pold := ptable
        if u = 0 then
          let closed := fun (S : Terms.Term) => (L.closedPush old pold S v 0).bind fun p =>
            if h : p.eT = vT ∧ p.t = vT then
              some (by have e := p.ev; rw [h.1, h.2] at e; exact e)
            else none
          table := fun c => if c = d.name then some ⟨vT, closed⟩ else old c
        else
          let inst : List VLevel → Option Terms.Term := fun ls => tr L.K.V (Library.values old pold) none (v.instL ls)
          let closedOk : (ls : List VLevel) → (t : Terms.Term) → inst ls = some t → (S : Terms.Term) →
              Option (TDeriv B.facts (Terms.eqn (comp L.K.V t S) t)) := fun ls t _ S =>
            (L.closedPush old pold S (v.instL ls) 0).bind fun p =>
              if h : p.eT = t ∧ p.t = t then some (by have e := p.ev; rw [h.1, h.2] at e; exact e) else none
          ptable := fun c => if c = d.name then some ⟨⟨u, vT, inst⟩, closedOk⟩ else pold c
      | none => pure ()
      let oldB := bounds
      bounds := fun c => if c = d.name then some Bv else oldB c
    let some entry := AdmittedEntry.ofDeclWithBlocks blocks d
      | throw (IO.userError s!"{label}: missing installed record")
    if ok : checkAdmittedEntryClosed entry then
      prior := prior.next s entry (checkAdmittedEntryClosed_sound ok)
    else throw (IO.userError s!"{label}: unclosed declaration")
    infos := is.reverse ++ infos
    eqs := eqs ++ es
    quotInit := quotInit || d matches .quot _
    if !(d matches .induct _ || d matches .quot _) && d.levelParams.isEmpty then constants := constants.push d.name
  let some ⟨φ, proof⟩ := goal | throw (IO.userError s!"no declaration has the question {target}")
  -- flatten into kernel instructions after the library proof
  let st0 : Flatten.State := { names := r.names, frontier := r.frontier, nextSlot := r.slots.size, facts := B.index }
  -- the hypotheses of Flatten.emit_sound and Flatten.emit_total, by StreamReplay.startOk_sound
  unless startOk st0 rs do throw (IO.userError "the starting state does not agree with the replayed library")
  let (slot, st) ← orThrow (Flatten.emit proof st0)
  let (key, st) := Flatten.flatClaim (Terms.eqn L.K.V.T φ) st
  unless key == (dump.truth, dump.challenge, 0, 1) do
    throw (IO.userError s!"the compiled conclusion is {key}, not true = challenge")
  unless st.ok do throw (IO.userError "a term uses a symbol that is not allocated")
  let st := Flatten.restate slot key.claim st
  let ops := r.ops ++ st.ops.map Instr.op
  let definitions := (st.ops.filter fun o => match o with | .define .. => true | _ => false).size
  -- replay the whole proof against the question
  let check ← orThrow (replay dump ops)
  let some last := check.last | throw (IO.userError "empty proof")
  unless check.slots[last]? == some ⟨dump.truth, dump.challenge, 0, 1⟩ do
    throw (IO.userError "replay does not end with true = challenge")
  -- keep only what the conclusion depends on, and replay that again
  let kept ← orThrow (slice dump check.ops check.slots)
  let again ← orThrow (replay dump kept)
  let some last' := again.last | throw (IO.userError "empty sliced proof")
  unless again.slots[last']? == some ⟨dump.truth, dump.challenge, 0, 1⟩ do
    throw (IO.userError "the sliced proof does not end with true = challenge")
  let bytes := writeProof kept
  IO.FS.writeBinFile outPath bytes
  let libKept := kept.size - (kept.filter fun i => match instrDest i with
    | some d => d ≥ r.slots.size | none => false).size
  IO.println s!"compiled {target}: {kept.size} instructions after slicing ({libKept} from the law library), {bytes.size} bytes; before slicing {ops.size} ({r.ops.size} library, {definitions} definitions, {st.ops.size - definitions} inferences); replayed"

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["questions", exportPath, out] =>
      let decoded ← decodeExport (← IO.FS.readBinFile exportPath)
      IO.FS.writeFile out (← orThrow (Questions.catalog decoded.decls))
      for q in Questions.fallbacks decoded.decls do
        IO.println s!"bound fallback: {q}"
      return 0
    | ["questions", "--weak-guard", name, exportPath, out] =>
      let decoded ← decodeExport (← IO.FS.readBinFile exportPath)
      IO.FS.writeFile out (← orThrow (Questions.catalog decoded.decls (some name.toName)))
      return 0
    | ["compile", exportPath, evidence, umd, laws, target, out] =>
      compile exportPath evidence umd laws target out
      return 0
    | ["compile", "--weak-guard", name, exportPath, evidence, umd, laws, target, out] =>
      compile exportPath evidence umd laws target out (some name.toName)
      return 0
    | _ =>
      IO.eprintln "usage: questions [--weak-guard NAME] EXPORT.ndjson QUESTIONS.inc | compile [--weak-guard NAME] EXPORT EVIDENCE QUESTION.umd LAWS.ump NAME-PART OUT.ump"
      return 2
  catch e =>
    IO.eprintln s!"DECLINE: {e}"
    return 1
