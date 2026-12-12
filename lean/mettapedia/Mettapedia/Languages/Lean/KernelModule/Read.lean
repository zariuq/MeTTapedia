module

public import Mettapedia.Languages.Lean.KernelModule.Value
public import Mettapedia.Languages.Lean.Spec.Diagnose

/-!
# Reading the module's values at the specification's types

The module's values are ground terms (`KVal`); a reader turns one into a datum of the
specification, or refuses. Each reader reads at one type of the specification, so a slot's type
comes from the head specification that reads it, never from the module's sort declarations.

The module leaves three things to its host (`Host`): the Lean name each name code stands for (an
injective table: the reader of an export numbers its names, and the module compares codes), the
text each text atom stands for, and the host's environment, which `env.host` denotes. Binary
naturals (`Num`, `PosNum`) read as their values. The checker's setting, which the module passes as
one record (`kx`), reads as `Setting`.
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name DefinitionSafety QuotKind)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open Mettapedia.Languages.Lean.Spec.NatLitArith (NatOp)

/-- What the module leaves to its host: the name each name code stands for, which must be
injective and give the empty code to the anonymous name (the module's name for a type former out of
range, as the specification's); the text each text atom stands for; the host's environment; and
the host's equations, which `eqns.host` denotes. -/
structure Host where
  name : List Bool → Name
  name_inj : Function.Injective name
  name_nil : name [] = .anonymous
  text : String → Option String
  env : Env
  eqns : List Equation

/-- The checker's setting as the module passes it (`kx`): the extensions, the projection guard,
the environment, the equations, the arithmetic, the universe parameters and the safety. -/
structure Setting where
  ext : Bool
  pg : ProjGuardPolicy
  E : Env
  eqL : List Equation
  arithL : List NatOp
  U : Nat
  safety : DefinitionSafety

namespace Read

variable (h : Host)

/-- A list, from its two heads and the reader of its elements. -/
def list {α : Type} (nil cons : String) (rd : KVal → Option α) : KVal → Option (List α)
  | .atom c => if c = nil then some [] else none
  | .app (.app (.atom c) x) xs =>
    if c = cons then (do let a ← rd x; let as ← list nil cons rd xs; some (a :: as)) else none
  | _ => none

def nat : KVal → Option ℕ
  | .atom "nat.z" => some 0
  | .app (.atom "nat.s") n => (nat n).map (· + 1)
  | _ => none

def bool : KVal → Option Bool
  | .atom "bool.t" => some true
  | .atom "bool.f" => some false
  | _ => none

def cmp : KVal → Option Ordering
  | .atom "cmp.lt" => some .lt
  | .atom "cmp.eq" => some .eq
  | .atom "cmp.gt" => some .gt
  | _ => none

def yes : KVal → Option Unit
  | .atom "yes" => some ()
  | _ => none

def unit : KVal → Option Unit
  | .atom "unit.mk" => some ()
  | _ => none

/-- A positive binary natural, read as its value. -/
def pos : KVal → Option ℕ
  | .atom "pos.one" => some 1
  | .app (.atom "pos.bit0") p => (pos p).map (2 * ·)
  | .app (.atom "pos.bit1") p => (pos p).map (2 * · + 1)
  | _ => none

/-- A binary natural, read as its value. -/
def num : KVal → Option ℕ
  | .atom "num.zero" => some 0
  | .app (.atom "num.pos") p => pos p
  | _ => none

def nums : KVal → Option (List ℕ) := list "nums.nil" "nums.cons" num

def bools : KVal → Option (List Bool) := list "bs.nil" "bs.cons" bool

/-- Zeroness patterns of universe parameters. -/
def patterns : KVal → Option (List (List Bool)) := list "bss.nil" "bss.cons" bools

/-- A name code. -/
def code : KVal → Option (List Bool)
  | .atom "nm.nil" => some []
  | .app (.atom "nm.o") n => (code n).map (false :: ·)
  | .app (.atom "nm.i") n => (code n).map (true :: ·)
  | _ => none

/-- A list of name codes. -/
def codes : KVal → Option (List (List Bool)) := list "names.nil" "names.cons" code

/-- A name, through the host's table of codes. -/
def name (v : KVal) : Option Name := (code v).map h.name

/-- A list of names, through the host's table of codes. -/
def names (v : KVal) : Option (List Name) := (codes v).map (List.map h.name)

/-- A text atom, through the host. -/
def text : KVal → Option String
  | .atom s => h.text s
  | _ => none

def level : KVal → Option VLevel
  | .atom "lv.zero" => some .zero
  | .app (.atom "lv.succ") l => (level l).map .succ
  | .app (.app (.atom "lv.max") a) b => do let x ← level a; let y ← level b; some (.max x y)
  | .app (.app (.atom "lv.imax") a) b => do let x ← level a; let y ← level b; some (.imax x y)
  | .app (.atom "lv.param") n => (nat n).map .param
  | _ => none

def levels : KVal → Option (List VLevel) := list "lvs.nil" "lvs.cons" level

/-- An atom of a max stack of levels: a constant, or a parameter plus a constant. -/
def atom : KVal → Option VLevel.Atom
  | .app (.atom "at.c") k => (nat k).map fun k => (none, k)
  | .app (.app (.atom "at.p") i) k => do let i ← nat i; let k ← nat k; some (some i, k)
  | _ => none

def atoms : KVal → Option (List VLevel.Atom) := list "ats.nil" "ats.cons" atom

def expr : KVal → Option Expr
  | .app (.atom "e.bvar") i => (nat i).map .bvar
  | .app (.atom "e.sort") l => (level l).map .sort
  | .app (.app (.atom "e.const") c) ls => do
    let c ← name h c; let ls ← levels ls; some (.const c ls)
  | .app (.app (.atom "e.app") f) a => do let f ← expr f; let a ← expr a; some (.app f a)
  | .app (.app (.atom "e.lam") t) b => do let t ← expr t; let b ← expr b; some (.lam t b)
  | .app (.app (.atom "e.pi") t) b => do let t ← expr t; let b ← expr b; some (.forallE t b)
  | .app (.app (.app (.atom "e.let") t) v) b => do
    let t ← expr t; let v ← expr v; let b ← expr b; some (.letE t v b)
  | .app (.atom "e.nat") n => (num n).map fun n => .lit (.natVal n)
  | .app (.atom "e.str") t => (text h t).map fun s => .lit (.strVal s)
  | .app (.app (.app (.atom "e.proj") n) i) s => do
    let n ← name h n; let i ← nat i; let s ← expr s; some (.proj n i s)
  | _ => none

def exprs : KVal → Option (List Expr) := list "es.nil" "es.cons" (expr h)

def opt {α : Type} (rd : KVal → Option α) : KVal → Option (Option α)
  | .atom "opt.none" => some none
  | .app (.atom "opt.some") x => (rd x).map some
  | _ => none

def opts {α : Type} (rd : KVal → Option α) : KVal → Option (List (Option α)) :=
  list "os.nil" "os.cons" (opt rd)

def pair {α β : Type} (ra : KVal → Option α) (rb : KVal → Option β) : KVal → Option (α × β)
  | .app (.app (.atom "pr.mk") a) b => do let x ← ra a; let y ← rb b; some (x, y)
  | _ => none

def triple {α β γ : Type} (ra : KVal → Option α) (rb : KVal → Option β) (rc : KVal → Option γ) :
    KVal → Option (α × β × γ)
  | .app (.app (.app (.atom "tr.mk") a) b) c => do
    let x ← ra a; let y ← rb b; let z ← rc c; some (x, y, z)
  | _ => none

def quad {α β γ δ : Type} (ra : KVal → Option α) (rb : KVal → Option β)
    (rc : KVal → Option γ) (rd : KVal → Option δ) : KVal → Option (α × β × γ × δ)
  | .app (.app (.app (.app (.atom "q4.mk") a) b) c) d => do
    let x ← ra a; let y ← rb b; let z ← rc c; let w ← rd d; some (x, y, z, w)
  | _ => none

/-- An answer of the checker's search. -/
def res {α : Type} (rd : KVal → Option α) : KVal → Option (Res α)
  | .app (.atom "res.ok") x => (rd x).map .ok
  | .atom "res.no" => some .no
  | .atom "res.out" => some .out
  | _ => none

def ld : KVal → Option LocalDecl
  | .app (.atom "ld.c") t => (expr h t).map .cdecl
  | .app (.app (.atom "ld.l") t) v => do let t ← expr h t; let v ← expr h v; some (.ldecl t v)
  | _ => none

/-- A local context, innermost first. -/
def ctx : KVal → Option (List LocalDecl) := list "lds.nil" "lds.cons" (ld h)

def safety : KVal → Option DefinitionSafety
  | .atom "safety.unsafe" => some .unsafe
  | .atom "safety.safe" => some .safe
  | .atom "safety.partial" => some .partial
  | _ => none

def pg : KVal → Option ProjGuardPolicy
  | .atom "pg.strictNeverZero" => some .strictNeverZero
  | .atom "pg.semEqZero" => some .semEqZero
  | _ => none

def quotKind : KVal → Option QuotKind
  | .atom "qk.type" => some .type
  | .atom "qk.ctor" => some .ctor
  | .atom "qk.lift" => some .lift
  | .atom "qk.ind" => some .ind
  | _ => none

def recRule : KVal → Option RecRule
  | .app (.app (.app (.atom "rr.mk") c) n) e => do
    let c ← name h c; let n ← nat n; let e ← expr h e; some ⟨c, n, e⟩
  | _ => none

def recRules : KVal → Option (List RecRule) := list "rules.nil" "rules.cons" (recRule h)

def ci : KVal → Option ConstInfo
  | .app (.app (.app (.app (.atom "ci.axiomInfo") n) u) t) x => do
    let n ← name h n; let u ← nat u; let t ← expr h t; let x ← bool x
    some (.axiomInfo n u t x)
  | .app (.app (.app (.app (.app (.atom "ci.defnInfo") n) u) t) v) s => do
    let n ← name h n; let u ← nat u; let t ← expr h t; let v ← expr h v; let s ← safety s
    some (.defnInfo n u t v s)
  | .app (.app (.app (.app (.atom "ci.thmInfo") n) u) t) v => do
    let n ← name h n; let u ← nat u; let t ← expr h t; let v ← expr h v
    some (.thmInfo n u t v)
  | .app (.app (.app (.app (.app (.atom "ci.opaqueInfo") n) u) t) v) x => do
    let n ← name h n; let u ← nat u; let t ← expr h t; let v ← expr h v; let x ← bool x
    some (.opaqueInfo n u t v x)
  | .app (.app (.app (.app (.atom "ci.quotInfo") n) u) t) k => do
    let n ← name h n; let u ← nat u; let t ← expr h t; let k ← quotKind k
    some (.quotInfo n u t k)
  | .app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.atom "ci.inductInfo")
      n) u) t) np) ni) nn) al) cs) r) rf) x => do
    let n ← name h n; let u ← nat u; let t ← expr h t; let np ← nat np; let ni ← nat ni
    let nn ← nat nn; let al ← names h al; let cs ← names h cs; let r ← bool r
    let rf ← bool rf; let x ← bool x
    some (.inductInfo n u t np ni nn al cs r rf x)
  | .app (.app (.app (.app (.app (.app (.app (.app (.atom "ci.ctorInfo") n) u) t) ind) c) np)
      nf) x => do
    let n ← name h n; let u ← nat u; let t ← expr h t; let ind ← name h ind; let c ← nat c
    let np ← nat np; let nf ← nat nf; let x ← bool x
    some (.ctorInfo n u t ind c np nf x)
  | .app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.atom "ci.recInfo")
      n) u) t) al) np) ni) nm) nn) rs) k) x => do
    let n ← name h n; let u ← nat u; let t ← expr h t; let al ← names h al; let np ← nat np
    let ni ← nat ni; let nm ← nat nm; let nn ← nat nn; let rs ← recRules h rs; let k ← bool k
    let x ← bool x
    some (.recInfo n u t al np ni nm nn rs k x)
  | _ => none

def cis : KVal → Option (List ConstInfo) := list "cis.nil" "cis.cons" (ci h)

/-- An environment: the host's, extended by records. -/
def env : KVal → Option Env
  | .atom "env.host" => some h.env
  | .app (.app (.atom "env.ext") c) e => do let c ← ci h c; let E ← env e; some (E.extend c)
  | _ => none

def eqn : KVal → Option Equation
  | .app (.app (.app (.app (.app (.atom "eqn.mk") u) l) r) t) x => do
    let u ← nat u; let l ← expr h l; let r ← expr h r; let t ← expr h t; let x ← bool x
    some ⟨u, l, r, t, x⟩
  | _ => none

/-- A list of equations: the host's, or listed. -/
def eqns : KVal → Option (List Equation)
  | .atom "eqns.host" => some h.eqns
  | .atom "eqns.nil" => some []
  | .app (.app (.atom "eqns.cons") d) ds => do let d ← eqn h d; let ds ← eqns ds; some (d :: ds)
  | _ => none

def op : KVal → Option NatOp
  | .atom "op.add" => some .add
  | .atom "op.sub" => some .sub
  | .atom "op.mul" => some .mul
  | .atom "op.pow" => some .pow
  | .atom "op.beq" => some .beq
  | .atom "op.ble" => some .ble
  | .atom "op.shiftLeft" => some .shiftLeft
  | _ => none

def ops : KVal → Option (List NatOp) := list "ops.nil" "ops.cons" op

/-- A name the logic refers to by a key: the names of the constants the kernel itself knows. -/
def leanKey : KVal → Option Name
  | .atom "kn.quot" => some quotName
  | .atom "kn.quotMk" => some quotMkName
  | .atom "kn.quotLift" => some quotLiftName
  | .atom "kn.quotInd" => some quotIndName
  | .atom "kn.eq" => some eqName
  | .atom "kn.nat" => some natName
  | .atom "kn.natZero" => some natZeroName
  | .atom "kn.natSucc" => some natSuccName
  | .atom "kn.bool" => some `Bool
  | .atom "kn.boolTrue" => some `Bool.true
  | .atom "kn.boolFalse" => some `Bool.false
  | .atom "kn.natAdd" => some NatOp.add.name
  | .atom "kn.natSub" => some NatOp.sub.name
  | .atom "kn.natMul" => some NatOp.mul.name
  | .atom "kn.natPow" => some NatOp.pow.name
  | .atom "kn.natShiftLeft" => some NatOp.shiftLeft.name
  | .atom "kn.natBeq" => some NatOp.beq.name
  | .atom "kn.natBle" => some NatOp.ble.name
  | .atom "kn.string" => some stringName
  | .atom "kn.stringOfList" => some stringOfListName
  | .atom "kn.char" => some charName
  | .atom "kn.charOfNat" => some charOfNatName
  | .atom "kn.list" => some listName
  | .atom "kn.listNil" => some listNilName
  | .atom "kn.listCons" => some listConsName
  | _ => none

def leanKeys : KVal → Option (List Name) := list "keys.nil" "keys.cons" leanKey

/-- The names of `Eq` and of the quotient's constants `Quot`, `Quot.mk`, `Quot.lift` and
`Quot.ind`, in this order. -/
def quotNames : KVal → Option (Name × Name × Name × Name × Name)
  | .app (.app (.app (.app (.app (.atom "qn.mk") e) q) m) l) i => do
    let e ← name h e; let q ← name h q; let m ← name h m; let l ← name h l; let i ← name h i
    some (e, q, m, l, i)
  | _ => none

/-- The checker's setting. -/
def kx : KVal → Option Setting
  | .app (.app (.app (.app (.app (.app (.app (.atom "kx") ext) g) e) l) a) u) s => do
    let ext ← bool ext; let g ← pg g; let E ← env h e; let l ← eqns h l; let a ← ops a
    let u ← nat u; let s ← safety s
    some ⟨ext, g, E, l, a, u, s⟩
  | _ => none

/-- A task of the checker's search. -/
def task : KVal → Option Task
  | .app (.app (.app (.atom "task.synth") g) a) b => do
    let g ← ctx h g; let a ← expr h a; let b ← expr h b; some (.synth g a b)
  | .app (.app (.atom "task.whnfTy") g) t => do
    let g ← ctx h g; let t ← expr h t; some (.whnfTy g t)
  | _ => none

/-- A projection's guard as the module builds it (`gd.proj`): the setting, the fuel, the context,
the number of parameters and the structure's sort. -/
def guard : KVal → Option (Setting × ℕ × List LocalDecl × ℕ × VLevel)
  | .app (.app (.app (.app (.app (.atom "gd.proj") k) f) g) n) l => do
    let k ← kx h k; let f ← num f; let g ← ctx h g; let n ← nat n; let l ← level l
    some (k, f, g, n, l)
  | _ => none

/-- The axiom policy of a session. -/
def policy : KVal → Option AxiomPolicy
  | .app (.app (.app (.atom "pol.mk") u) p) a => do
    let u ← bool u; let p ← bool p; let a ← opt (names h) a; some ⟨u, p, a⟩
  | _ => none

def structRec : KVal → Option StructRec
  | .app (.app (.app (.app (.app (.app (.app (.app (.atom "sr.mk") iu) np) ni) r) c) cu) ct)
      nf => do
    let iu ← nat iu; let np ← nat np; let ni ← nat ni; let r ← bool r; let c ← name h c
    let cu ← nat cu; let ct ← expr h ct; let nf ← nat nf
    some ⟨iu, np, ni, r, c, cu, ct, nf⟩
  | _ => none

def fieldKind : KVal → Option FieldKind
  | .atom "fk.nonrec" => some .nonrecursive
  | .app (.app (.app (.atom "fk.rec") xs) j) is => do
    let xs ← exprs h xs; let j ← nat j; let is ← exprs h is; some (.recursive xs j is)
  | _ => none

def field : KVal → Option Field
  | .app (.app (.app (.app (.atom "field.mk") d) t) l) k => do
    let d ← expr h d; let t ← expr h t; let l ← level l; let k ← fieldKind h k; some ⟨d, t, l, k⟩
  | _ => none

def fields : KVal → Option (List Field) := list "fields.nil" "fields.cons" (field h)

def ctor : KVal → Option Constructor
  | .app (.app (.app (.app (.atom "ctor.mk") n) ps) fs) r => do
    let n ← name h n; let ps ← exprs h ps; let fs ← fields h fs; let r ← exprs h r
    some ⟨n, ps, fs, r⟩
  | _ => none

def ctors : KVal → Option (List Constructor) := list "ctors.nil" "ctors.cons" (ctor h)

def container : KVal → Option (Option Container)
  | .atom "cont.none" => some none
  | .app (.app (.app (.atom "cont.some") n) ls) as => do
    let n ← name h n; let ls ← levels ls; let as ← exprs h as; some (some ⟨n, ls, as⟩)
  | _ => none

def itype : KVal → Option InductiveType
  | .app (.app (.app (.app (.app (.app (.atom "ity.mk") n) t) ix) l) cs) c => do
    let n ← name h n; let t ← expr h t; let ix ← exprs h ix; let l ← level l
    let cs ← ctors h cs; let c ← container h c
    some ⟨n, t, ix, l, cs, c⟩
  | _ => none

def itypes : KVal → Option (List InductiveType) := list "itys.nil" "itys.cons" (itype h)

def inductDecl : KVal → Option InductDecl
  | .app (.app (.app (.atom "ind.decl") u) ps) ts => do
    let u ← nat u; let ps ← exprs h ps; let ts ← itypes h ts; some ⟨u, ps, ts⟩
  | _ => none

def defn : KVal → Option (Name × Expr × Expr)
  | .app (.app (.app (.atom "def.mk") n) t) v => do
    let n ← name h n; let t ← expr h t; let v ← expr h v; some (n, t, v)
  | _ => none

def defs : KVal → Option (List (Name × Expr × Expr)) := list "defs.nil" "defs.cons" (defn h)

/-- A block's constructors, each with the position of its type former. -/
def dctors : KVal → Option (List (Nat × Constructor))
  | .atom "dcs.nil" => some []
  | .app (.app (.app (.atom "dcs.cons") d) c) cs => do
    let d ← nat d; let c ← ctor h c; let cs ← dctors cs; some ((d, c) :: cs)
  | _ => none

/-- A constructor's recursive fields: position, binders, type former and indices. -/
def recFields : KVal → Option (List (Nat × List Expr × Nat × List Expr))
  | .atom "rfs.nil" => some []
  | .app (.app (.app (.app (.app (.atom "rfs.cons") p) xs) j) ix) rs => do
    let p ← nat p; let xs ← exprs h xs; let j ← nat j; let ix ← exprs h ix
    let rs ← recFields rs; some ((p, xs, j, ix) :: rs)
  | _ => none

/-- A claim of a block's check: universe parameters, context, the two terms and their type. -/
def claim : KVal → Option Block.Claim
  | .app (.app (.app (.app (.app (.atom "cl.mk") u) g) a) b) t => do
    let u ← nat u; let g ← exprs h g; let a ← expr h a; let b ← expr h b; let t ← expr h t
    some (u, g, a, b, t)
  | _ => none

def claims : KVal → Option (List Block.Claim) := list "cls.nil" "cls.cons" (claim h)

/-- The claims of a block's check in the current environment and in the extended one. -/
def claimPair : KVal → Option (List Block.Claim × List Block.Claim)
  | .app (.app (.atom "clp.mk") a) b => do let a ← claims h a; let b ← claims h b; some (a, b)
  | _ => none

/-- The checker's sort oracle at a setting and fuel. -/
def sortOracle : KVal → Option Block.SortOracle
  | .app (.app (.app (.app (.app (.app (.atom "so.sortOf") ext) g) e) l) s) f => do
    let ext ← bool ext; let g ← pg g; let E ← env h e; let l ← eqns h l; let s ← safety s
    let f ← num f
    some (sortOf ext g E l s f)
  | _ => none

/-- A declaration as the kernel receives it. -/
def decl : KVal → Option Decl
  | .app (.app (.app (.app (.atom "d.axiom") n) u) t) x => do
    let n ← name h n; let u ← nat u; let t ← expr h t; let x ← bool x
    some (.axiomDecl n u t x)
  | .app (.app (.app (.app (.app (.atom "d.defn") n) u) t) v) s => do
    let n ← name h n; let u ← nat u; let t ← expr h t; let v ← expr h v; let s ← safety s
    some (.defnDecl n u t v s)
  | .app (.app (.app (.app (.atom "d.thm") n) u) t) v => do
    let n ← name h n; let u ← nat u; let t ← expr h t; let v ← expr h v
    some (.thmDecl n u t v)
  | .app (.app (.app (.app (.app (.atom "d.opaque") n) u) t) v) x => do
    let n ← name h n; let u ← nat u; let t ← expr h t; let v ← expr h v; let x ← bool x
    some (.opaqueDecl n u t v x)
  | .atom "d.quot" => some .quotDecl
  | .app (.app (.atom "d.induct") x) d => do
    let x ← bool x; let d ← inductDecl h d; some (.inductDecl x d)
  | .app (.app (.app (.atom "d.mutual") u) s) ds => do
    let u ← nat u; let s ← safety s; let ds ← defs h ds; some (.mutualDecl u s ds)
  | _ => none

/-- Why the checker refuses a declaration. -/
def diag : KVal → Option Diagnosis
  | .atom "dg.typeOut" => some .typeOut
  | .atom "dg.typeNo" => some .typeNo
  | .atom "dg.valueOut" => some .valueOut
  | .atom "dg.valueNo" => some .valueNo
  | .atom "dg.side" => some .side
  | .atom "dg.block" => some .block
  | .atom "dg.blockOut" => some .blockOut
  | _ => none

/-! ## Reading laws -/

/-- A positive binary natural reads as a positive number. -/
theorem pos_pos (v : KVal) : ∀ {p : ℕ}, pos v = some p → 0 < p := by
  fun_induction pos v <;> intro p hp
  all_goals first
    | (cases hp; omega)
    | (obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hp
       first | omega | (rename_i ih; have := ih hr; omega))
    | cases hp

/-- Two codes stand for the same name exactly when they are equal. -/
@[simp] theorem name_eq_name_iff {x y : List Bool} : h.name x = h.name y ↔ x = y :=
  h.name_inj.eq_iff

/-- An optional name reads through its code. -/
theorem opt_name (v : KVal) : opt (name h) v = (opt code v).map (Option.map h.name) := by
  unfold opt; split <;> simp_all [name]

/-- An answer read as a result is the module's result of a value read as it. -/
theorem res_eq_some_ok {α : Type} {rd : KVal → Option α} {v : KVal} {a : α} :
    res rd v = some (.ok a) ↔ ∃ x, v = .app (.atom "res.ok") x ∧ rd x = some a := by
  constructor
  · intro hv
    unfold res at hv
    split at hv <;> simp_all
  · rintro ⟨x, rfl, hx⟩
    simp [res, hx]

/-- An answer read as a refusal is the module's refusal. -/
theorem res_eq_some_no {α : Type} {rd : KVal → Option α} {v : KVal} :
    res rd v = some .no ↔ v = .atom "res.no" := by
  constructor
  · intro hv
    unfold res at hv
    split at hv <;> simp_all
  · rintro rfl
    simp [res]

/-- An answer read as the end of the fuel is the module's end of the fuel. -/
theorem res_eq_some_out {α : Type} {rd : KVal → Option α} {v : KVal} :
    res rd v = some .out ↔ v = .atom "res.out" := by
  constructor
  · intro hv
    unfold res at hv
    split at hv <;> simp_all
  · rintro rfl
    simp [res]

/-- A value read as a projection's guard is the module's guard, built from values read as its
setting, fuel, context, number of parameters and sort. -/
theorem guard_eq_some {v : KVal} {x : Setting × ℕ × List LocalDecl × ℕ × VLevel} :
    guard h v = some x ↔ ∃ k f g n l,
      v = .app (.app (.app (.app (.app (.atom "gd.proj") k) f) g) n) l ∧ kx h k = some x.1 ∧
        num f = some x.2.1 ∧ ctx h g = some x.2.2.1 ∧ nat n = some x.2.2.2.1 ∧
        level l = some x.2.2.2.2 := by
  constructor
  · intro hv
    unfold guard at hv
    split at hv
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
      obtain ⟨K, hK, Fu, hFu, Γ, hΓ, N, hN, L, hL, rfl⟩ := hv
      exact ⟨_, _, _, _, _, rfl, hK, hFu, hΓ, hN, hL⟩
    · cases hv
  · rintro ⟨k, f, g, n, l, rfl, hk, hf, hg, hn, hl⟩
    simp [guard, hk, hf, hg, hn, hl]

/-- Codes compare as the names they stand for. -/
theorem name_eqB (x y : List Bool) : nameEqB (h.name x) (h.name y) = decide (x = y) := by
  rcases Bool.eq_false_or_eq_true (nameEqB (h.name x) (h.name y)) with hb | hb
  · rw [hb]; exact (decide_eq_true (h.name_inj (nameEqB_iff.mp hb))).symm
  · rw [hb]
    refine (decide_eq_false fun hxy => ?_).symm
    subst hxy
    rw [nameEqB_iff.mpr rfl] at hb
    cases hb

end Read

end Mettapedia.Languages.Lean.KernelModule
