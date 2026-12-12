module

public import Mettapedia.Languages.Lean.KernelModule.Rewrite

/-!
# Head steps

A beta step (`betaJ`), a delta step (`deltaJ`), arithmetic on literals (`arithJ`, `arithArgB`,
`arithStepJ`), and `Nat.zero` and `Nat.succ` read as literals in an operation's argument
(`zeroArgJ`, `succArgJ`). Each head and each continuation the module builds for them computes the
specification's function of the same name from that point on.

The module takes the specification's matches a step at a time; the steps are named here
(`deltaJ1`, `deltaJ2`, `arithJ1`, `arithArgB3`, `zeroArgJ1`, `succArgJ1`, `succArgLit`, ...),
each by the same cases as the specification's, and a lemma says the specification's function is
their composition (`deltaJ_eq`, `arithJ_eq`, `arithArgB_app`, `zeroArgJ_eq`, `succArgJ_eq`).

A step of an operation's argument goes on to the same continuation wherever it is taken
(`stepArg`): the arithmetic step, `Nat.succ` and a major premise.
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open Mettapedia.Languages.Lean.Spec.NatLitArith (NatOp natE litE)

namespace Head

/-- A step `p` of the argument `a` of `f`, taken to a step of `f a` (`arithStepJ`, `succArgJ`,
`stepJ`). -/
def stepArg (rec : Task → Res Expr) (Γ : List LocalDecl) (f a : Expr) (p : Expr × Expr) :
    Res (Expr × Expr) :=
  (rec (.synth Γ f f)).bind fun T => (argStepJ rec Γ T a p.2).map fun R => (Expr.app f p.1, R)

/-- Whether a delta step to the value `val` of the record `ci` at the universe arguments `ls` is
admitted: the safety allows the record, its type and the value are at its universe parameters,
and so are the universe arguments (`deltaJ`). -/
def deltaOK (U : ℕ) (safety : DefinitionSafety) (ci : ConstInfo) (val : Expr) (ls : List VLevel) :
    Bool :=
  decide (constAllowed safety ci ∧ ci.type.LevelWF ci.uvars ∧ val.LevelWF ci.uvars ∧
    (∀ l ∈ ls, l.WF U) ∧ ls.length = ci.uvars)

/-- A delta step to the value `val` at the type `T`, given whether it is admitted (`deltaJ`). -/
def deltaJ3 (b : Bool) (val T : Expr) (ls : List VLevel) : Option (Expr × Expr) :=
  if b then some (val.instL ls, T.instL ls) else none

/-- A delta step by the record `ci`, from its value, if any (`deltaJ`). -/
def deltaJ2 (U : ℕ) (safety : DefinitionSafety) (ls : List VLevel) (ci : ConstInfo) :
    Option Expr → Option (Expr × Expr)
  | some val => deltaJ3 (deltaOK U safety ci val ls) val ci.type ls
  | none => none

/-- A delta step from the record of the constant, if any (`deltaJ`). -/
def deltaJ1 (U : ℕ) (safety : DefinitionSafety) (ls : List VLevel) :
    Option ConstInfo → Option (Expr × Expr)
  | some ci => deltaJ2 U safety ls ci ci.deltaValue?
  | none => none

/-- The arithmetic step from an operation's name and two literals, if the term is one
(`arithJ`). -/
def arithJ1 (arithL : List NatOp) : Option (Name × ℕ × ℕ) → Option (Expr × Expr)
  | some (c, m, n) =>
    (arithL.find? fun op => nameEqB op.name c).map fun op => (op.eval m n, .const op.ty [])
  | none => none

/-- Whether the operation of a term is one of `arithL`, from its name, if any (`arithArgB`). -/
def arithArgB3 (arithL : List NatOp) : Option Name → Bool
  | some c => arithL.any fun op => nameEqB op.name c
  | none => false

/-- `Nat.zero` read as a literal, given whether the constant is `Nat.zero` (`zeroArgJ`). -/
def zeroArgJ2 (b ext : Bool) (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl) :
    Res (Expr × Expr) :=
  if b then (natLitOK ext E rec Γ 0).map fun _ => (litE 0, natE) else .no

/-- `Nat.zero` read as a literal, from the name of a constant at no universe levels, if the term is
one (`zeroArgJ`). -/
def zeroArgJ1 (ext : Bool) (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl) :
    Option Name → Res (Expr × Expr)
  | some c => zeroArgJ2 (nameEqB c natZeroName) ext E rec Γ
  | none => .no

/-- `Nat.succ a` read as a literal, from its argument: the successor of a literal, otherwise the
step `sa` of the argument (`succArgJ`). -/
def succArgLit (ext : Bool) (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl) (f a : Expr)
    (sa : Unit → Res (Expr × Expr)) : Res (Expr × Expr) :=
  match a with
  | .lit (.natVal n) => (natLitOK ext E rec Γ (n + 1)).map fun _ => (litE (n + 1), natE)
  | _ => (sa ()).bind (stepArg rec Γ f a)

/-- `Nat.succ a` read as a literal, from the name of the function, a constant at no universe
levels, if it is one (`succArgJ`). -/
def succArgJ1 (ext : Bool) (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl) (f a : Expr)
    (sa : Unit → Res (Expr × Expr)) : Option Name → Res (Expr × Expr)
  | some c => if nameEqB c natSuccName then succArgLit ext E rec Γ f a sa else .no
  | none => .no

def chkBetaJ (h : Host) : HeadSpec
  | [k, f, g, fn, a], w =>
    ∀ K Fu Γ Fn A, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w = some (betaJ (Conv.runK K Fu) Γ Fn A)
  | _, _ => False

/-- A beta step, given whether the function is an abstraction. -/
def chkBetaJ1 (h : Host) : HeadSpec
  | [b, k, f, g, fn, a], w =>
    ∀ B K Fu Γ Fn A, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h fn = some Fn → Read.expr h a = some A →
      B = decide (Term.tag Fn = 4) →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w = some (betaJ (Conv.runK K Fu) Γ Fn A)
  | _, _ => False

def chkDeltaJ (h : Host) : HeadSpec
  | [k, c, ls], w =>
    ∀ K C Ls, Read.kx h k = some K → Read.name h c = some C → Read.levels ls = some Ls →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w = some (deltaJ K.E K.U K.safety C Ls)
  | _, _ => False

def chkDeltaJ1 (h : Host) : HeadSpec
  | [o, u, s, ls], w =>
    ∀ O U Sf Ls, Read.opt (Read.ci h) o = some O → Read.nat u = some U → Read.safety s = some Sf →
      Read.levels ls = some Ls →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w = some (deltaJ1 U Sf Ls O)
  | _, _ => False

def chkDeltaJ2 (h : Host) : HeadSpec
  | [o, ci, u, s, ls], w =>
    ∀ O Ci U Sf Ls, Read.opt (Read.expr h) o = some O → Read.ci h ci = some Ci →
      Read.nat u = some U → Read.safety s = some Sf → Read.levels ls = some Ls →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w = some (deltaJ2 U Sf Ls Ci O)
  | _, _ => False

def chkDeltaJ3 (h : Host) : HeadSpec
  | [b, v, t, ls], w =>
    ∀ B V T Ls, Read.bool b = some B → Read.expr h v = some V → Read.expr h t = some T →
      Read.levels ls = some Ls →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w = some (deltaJ3 B V T Ls)
  | _, _ => False

def chkArithJ (h : Host) : HeadSpec
  | [ar, e], w =>
    ∀ Ar E, Read.ops ar = some Ar → Read.expr h e = some E →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w = some (arithJ Ar E)
  | _, _ => False

def chkArithJ1 (h : Host) : HeadSpec
  | [o, ar], w =>
    ∀ O Ar, Read.opt (Read.triple (Read.name h) Read.num Read.num) o = some O →
      Read.ops ar = some Ar →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w = some (arithJ1 Ar O)
  | _, _ => False

def chkArithJ2 (h : Host) : HeadSpec
  | [o, m, n], w =>
    ∀ O M N, Read.opt Read.op o = some O → Read.num m = some M → Read.num n = some N →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w =
        some (O.map fun op => (op.eval M N, .const op.ty []))
  | _, _ => False

def chkArithArgB (h : Host) : HeadSpec
  | [ar, e], w =>
    ∀ Ar E, Read.ops ar = some Ar → Read.expr h e = some E → Read.bool w = some (arithArgB Ar E)
  | _, _ => False

/-- Whether an operation's last argument takes a step, given whether the term is an application. -/
def chkArithArgB1 (h : Host) : HeadSpec
  | [b, ar, e], w =>
    ∀ B Ar E, Read.bool b = some B → Read.ops ar = some Ar → Read.expr h e = some E →
      B = decide (Term.tag E = 3) → Read.bool w = some (arithArgB Ar E)
  | _, _ => False

def chkArithArgB2 (h : Host) : HeadSpec
  | [c, ar, x], w =>
    ∀ C Ar X, Read.bool c = some C → Read.ops ar = some Ar → Read.expr h x = some X →
      Read.bool w = some (C && arithArgB3 Ar (Term.opHead X))
  | _, _ => False

def chkArithArgB3 (h : Host) : HeadSpec
  | [o, ar], w =>
    ∀ O Ar, Read.opt (Read.name h) o = some O → Read.ops ar = some Ar →
      Read.bool w = some (arithArgB3 Ar O)
  | _, _ => False

def chkArithStepJ (h : Host) : HeadSpec
  | [k, f, g, fn, a], w =>
    ∀ K Fu Γ Fn A, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (arithStepJ K.arithL (Conv.runK K Fu) Γ Fn A fun _ =>
          stepJ K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ true true A)
  | _, _ => False

def chkArithArg1 (h : Host) : HeadSpec
  | [b, k, f, g, fn, a], w =>
    ∀ B K Fu Γ Fn A, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (if B then (stepJ K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ true
          true A).bind (stepArg (Conv.runK K Fu) Γ Fn A) else .no)
  | _, _ => False

def chkZeroArgJ (h : Host) : HeadSpec
  | [k, f, g, e], w =>
    ∀ K Fu Γ E, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h e = some E →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (zeroArgJ K.ext K.E (Conv.runK K Fu) Γ E)
  | _, _ => False

def chkZeroArgJ1 (h : Host) : HeadSpec
  | [o, k, f, g], w =>
    ∀ O K Fu Γ, Read.opt (Read.name h) o = some O → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (zeroArgJ1 K.ext K.E (Conv.runK K Fu) Γ O)
  | _, _ => False

def chkZeroArgJ2 (h : Host) : HeadSpec
  | [b, k, f, g], w =>
    ∀ B K Fu Γ, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (zeroArgJ2 B K.ext K.E (Conv.runK K Fu) Γ)
  | _, _ => False

def chkSuccArgJ (h : Host) : HeadSpec
  | [k, f, g, fn, a], w =>
    ∀ K Fu Γ Fn A, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (succArgJ K.ext K.E (Conv.runK K Fu) Γ Fn A fun _ =>
          stepJ K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ true true A)
  | _, _ => False

def chkSuccArgJ1 (h : Host) : HeadSpec
  | [o, k, f, g, fn, a], w =>
    ∀ O K Fu Γ Fn A, Read.opt (Read.name h) o = some O → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h fn = some Fn →
      Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (succArgJ1 K.ext K.E (Conv.runK K Fu) Γ Fn A (fun _ =>
          stepJ K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ true true A) O)
  | _, _ => False

def chkSuccArgJ2 (h : Host) : HeadSpec
  | [b, k, f, g, fn, a], w =>
    ∀ B K Fu Γ Fn A, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (if B then succArgLit K.ext K.E (Conv.runK K Fu) Γ Fn A (fun _ =>
          stepJ K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ true true A) else .no)
  | _, _ => False

/-- `Nat.succ` of an argument, given whether the argument is a natural literal. -/
def chkSuccArgJ3 (h : Host) : HeadSpec
  | [b, k, f, g, fn, a], w =>
    ∀ B K Fu Γ Fn A, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h fn = some Fn → Read.expr h a = some A →
      B = decide (Term.tag A = 7) →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (succArgLit K.ext K.E (Conv.runK K Fu) Γ Fn A (fun _ =>
          stepJ K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ true true A))
  | _, _ => False

/-- After the type of the body in `betaJ`. -/
def kBeta1 (h : Host) : HeadSpec
  | [k, f, g, ty, bd, a, bt], w =>
    ∀ K Fu Γ At Bd A Bt, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h ty = some At → Read.expr h bd = some Bd → Read.expr h a = some A →
      Read.expr h bt = some Bt →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((Conv.runK K Fu (.synth Γ A A)).bind fun A' =>
          (conv (Conv.runK K Fu) Γ A' At).map fun _ => (Bd.inst A, Bt.inst A))
  | _, _ => False

/-- After the type of the argument in `betaJ`. -/
def kBeta2 (h : Host) : HeadSpec
  | [k, f, g, ty, bd, a, bt, ty2], w =>
    ∀ K Fu Γ At Bd A Bt At2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h ty = some At → Read.expr h bd = some Bd → Read.expr h a = some A →
      Read.expr h bt = some Bt → Read.expr h ty2 = some At2 →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((conv (Conv.runK K Fu) Γ At2 At).map fun _ => (Bd.inst A, Bt.inst A))
  | _, _ => False

/-- The step of an operation's last argument in `arithStepJ`. -/
def thArithArg (h : Host) : HeadSpec
  | [k, f, g, fn, a], w =>
    ∀ K Fu Γ Fn A, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (if arithArgB K.arithL (.app Fn A) then (stepJ K.ext K.pg K.E K.eqL K.arithL K.U
          K.safety (Conv.runK K Fu) Γ true true A).bind (stepArg (Conv.runK K Fu) Γ Fn A) else .no)
  | _, _ => False

/-- After the step of an argument. -/
def kStepArg (h : Host) : HeadSpec
  | [k, f, g, fn, a, p], w =>
    ∀ K Fu Γ Fn A P, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.pair (Read.expr h) (Read.expr h) p = some P →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w = some (stepArg (Conv.runK K Fu) Γ Fn A P)
  | _, _ => False

/-- After the type of the function in `stepArg`. -/
def kStepArg2 (h : Host) : HeadSpec
  | [k, f, g, fn, a, wv, sa, t], w =>
    ∀ K Fu Γ Fn A W SA T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h fn = some Fn → Read.expr h a = some A → Read.expr h wv = some W →
      Read.expr h sa = some SA → Read.expr h t = some T →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((argStepJ (Conv.runK K Fu) Γ T A SA).map fun R' => (Expr.app Fn W, R'))
  | _, _ => False

theorem betaJ_of_tag {rec : Task → Res Expr} {Γ : List LocalDecl} {f : Expr}
    (h : ¬Term.tag f = 4) (a : Expr) : betaJ rec Γ f a = .no := by
  cases f <;> first | rfl | exact absurd rfl h

theorem deltaJ_eq (E : Env) (U : ℕ) (safety : DefinitionSafety) (c : Name) (ls : List VLevel) :
    deltaJ E U safety c ls = deltaJ1 U safety ls (E.lookup c) := by
  unfold deltaJ deltaJ1 deltaJ2 deltaJ3 deltaOK
  generalize E.lookup c = o
  rcases o with _ | ci
  · rfl
  · dsimp only
    generalize ci.deltaValue? = v
    rcases v with _ | val
    · rfl
    · dsimp only
      split <;> split <;> first | rfl | simp_all

theorem arithJ_eq (arithL : List NatOp) (e : Expr) :
    arithJ arithL e = arithJ1 arithL (Term.binLit e) := by
  rcases e with _ | _ | _ | ⟨x, y⟩ | _ | _ | _ | _ | _ <;> try rfl
  rcases x with _ | _ | _ | ⟨f, z⟩ | _ | _ | _ | _ | _ <;> try rfl
  rcases f with _ | _ | ⟨c, _ | _⟩ | _ | _ | _ | _ | _ | _ <;> try rfl
  rcases z with _ | _ | _ | _ | _ | _ | _ | ⟨m | _⟩ | _ <;> try rfl
  rcases y with _ | _ | _ | _ | _ | _ | _ | ⟨n | _⟩ | _ <;> rfl

theorem arithArgB_of_tag {arithL : List NatOp} {e : Expr} (h : ¬Term.tag e = 3) :
    arithArgB arithL e = false := by
  cases e <;> first | rfl | exact absurd rfl h

theorem arithArgB_app (arithL : List NatOp) (x y : Expr) :
    arithArgB arithL (.app x y) =
      (!(decide (Term.tag y = 7) || decide (Term.tag y = 8)) &&
        arithArgB3 arithL (Term.opHead x)) := by
  rcases x with _ | _ | ⟨c, _ | _⟩ | ⟨f, z⟩ | _ | _ | _ | _ | _
  all_goals try rcases f with _ | _ | ⟨c, _ | _⟩ | _ | _ | _ | _ | _ | _
  all_goals rcases y with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> rfl

theorem find?_isSome_eq_any {α : Type} (p : α → Bool) (l : List α) :
    (l.find? p).isSome = l.any p := by
  rw [Bool.eq_iff_iff]
  simp

theorem arithStepJ_eq (arithL : List NatOp) (rec : Task → Res Expr) (Γ : List LocalDecl)
    (f a : Expr) (sa : Unit → Res (Expr × Expr)) :
    arithStepJ arithL rec Γ f a sa =
      (Res.ofOption (arithJ arithL (.app f a))).orElse fun _ =>
        if arithArgB arithL (.app f a) then (sa ()).bind (stepArg rec Γ f a) else .no :=
  rfl

theorem zeroArgJ_eq (ext : Bool) (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl)
    (e : Expr) : zeroArgJ ext E rec Γ e = zeroArgJ1 ext E rec Γ (Term.constNil e) := by
  rcases e with _ | _ | ⟨c, _ | _⟩ | _ | _ | _ | _ | _ | _ <;> rfl

theorem succArgJ_eq (ext : Bool) (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl)
    (f a : Expr) (sa : Unit → Res (Expr × Expr)) :
    succArgJ ext E rec Γ f a sa = succArgJ1 ext E rec Γ f a sa (Term.constNil f) := by
  rcases f with _ | _ | ⟨c, _ | _⟩ | _ | _ | _ | _ | _ | _ <;> rfl

theorem succArgLit_of_tag {ext : Bool} {E : Env} {rec : Task → Res Expr} {Γ : List LocalDecl}
    {f a : Expr} (h : ¬Term.tag a = 7) (sa : Unit → Res (Expr × Expr)) :
    succArgLit ext E rec Γ f a sa = (sa ()).bind (stepArg rec Γ f a) := by
  rcases a with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> first | rfl | exact absurd rfl h

/-- The heads of `Head` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) (F : KernelModule.Heads) : Prop where
  chkBetaJ : S "chk.betaJ" = Head.chkBetaJ h
  chkBetaJ1 : S "chk.betaJ.1" = Head.chkBetaJ1 h
  chkDeltaJ : S "chk.deltaJ" = Head.chkDeltaJ h
  chkDeltaJ1 : S "chk.deltaJ.1" = Head.chkDeltaJ1 h
  chkDeltaJ2 : S "chk.deltaJ.2" = Head.chkDeltaJ2 h
  chkDeltaJ3 : S "chk.deltaJ.3" = Head.chkDeltaJ3 h
  chkArithJ : S "chk.arithJ" = Head.chkArithJ h
  chkArithJ1 : S "chk.arithJ.1" = Head.chkArithJ1 h
  chkArithJ2 : S "chk.arithJ.2" = Head.chkArithJ2 h
  chkArithArgB : S "chk.arithArgB" = Head.chkArithArgB h
  chkArithArgB1 : S "chk.arithArgB.1" = Head.chkArithArgB1 h
  chkArithArgB2 : S "chk.arithArgB.2" = Head.chkArithArgB2 h
  chkArithArgB3 : S "chk.arithArgB.3" = Head.chkArithArgB3 h
  chkArithStepJ : S "chk.arithStepJ" = Head.chkArithStepJ h
  chkArithArg1 : S "chk.arithArg.1" = Head.chkArithArg1 h
  chkZeroArgJ : S "chk.zeroArgJ" = Head.chkZeroArgJ h
  chkZeroArgJ1 : S "chk.zeroArgJ.1" = Head.chkZeroArgJ1 h
  chkZeroArgJ2 : S "chk.zeroArgJ.2" = Head.chkZeroArgJ2 h
  chkSuccArgJ : S "chk.succArgJ" = Head.chkSuccArgJ h
  chkSuccArgJ1 : S "chk.succArgJ.1" = Head.chkSuccArgJ1 h
  chkSuccArgJ2 : S "chk.succArgJ.2" = Head.chkSuccArgJ2 h
  chkSuccArgJ3 : S "chk.succArgJ.3" = Head.chkSuccArgJ3 h
  kBeta1 : F "k.beta.1" = Head.kBeta1 h
  kBeta2 : F "k.beta.2" = Head.kBeta2 h
  thArithArg : F "th.arith.arg" = Head.thArithArg h
  kStepArg : F "k.stepArg" = Head.kStepArg h
  kStepArg2 : F "k.stepArg.2" = Head.kStepArg2 h

end Head

set_option hygiene false in
/-- Rewrite the heads of `Head` to their specifications, and unfold those. -/
macro "head_heads" : tactic => `(tactic| try simp only [
  Head.Heads.chkBetaJ (S := S) (h := h) (F := F),
  Head.Heads.chkBetaJ1 (S := S) (h := h) (F := F),
  Head.Heads.chkDeltaJ (S := S) (h := h) (F := F),
  Head.Heads.chkDeltaJ1 (S := S) (h := h) (F := F),
  Head.Heads.chkDeltaJ2 (S := S) (h := h) (F := F),
  Head.Heads.chkDeltaJ3 (S := S) (h := h) (F := F),
  Head.Heads.chkArithJ (S := S) (h := h) (F := F),
  Head.Heads.chkArithJ1 (S := S) (h := h) (F := F),
  Head.Heads.chkArithJ2 (S := S) (h := h) (F := F),
  Head.Heads.chkArithArgB (S := S) (h := h) (F := F),
  Head.Heads.chkArithArgB1 (S := S) (h := h) (F := F),
  Head.Heads.chkArithArgB2 (S := S) (h := h) (F := F),
  Head.Heads.chkArithArgB3 (S := S) (h := h) (F := F),
  Head.Heads.chkArithStepJ (S := S) (h := h) (F := F),
  Head.Heads.chkArithArg1 (S := S) (h := h) (F := F),
  Head.Heads.chkZeroArgJ (S := S) (h := h) (F := F),
  Head.Heads.chkZeroArgJ1 (S := S) (h := h) (F := F),
  Head.Heads.chkZeroArgJ2 (S := S) (h := h) (F := F),
  Head.Heads.chkSuccArgJ (S := S) (h := h) (F := F),
  Head.Heads.chkSuccArgJ1 (S := S) (h := h) (F := F),
  Head.Heads.chkSuccArgJ2 (S := S) (h := h) (F := F),
  Head.Heads.chkSuccArgJ3 (S := S) (h := h) (F := F),
  Head.Heads.kBeta1 (S := S) (h := h) (F := F), Head.Heads.kBeta2 (S := S) (h := h) (F := F),
  Head.Heads.thArithArg (S := S) (h := h) (F := F),
  Head.Heads.kStepArg (S := S) (h := h) (F := F),
  Head.Heads.kStepArg2 (S := S) (h := h) (F := F), Head.chkBetaJ, Head.chkBetaJ1, Head.chkDeltaJ,
  Head.chkDeltaJ1, Head.chkDeltaJ2, Head.chkDeltaJ3, Head.chkArithJ, Head.chkArithJ1,
  Head.chkArithJ2, Head.chkArithArgB, Head.chkArithArgB1, Head.chkArithArgB2, Head.chkArithArgB3,
  Head.chkArithStepJ, Head.chkArithArg1, Head.chkZeroArgJ, Head.chkZeroArgJ1, Head.chkZeroArgJ2,
  Head.chkSuccArgJ, Head.chkSuccArgJ1, Head.chkSuccArgJ2, Head.chkSuccArgJ3, Head.kBeta1,
  Head.kBeta2, Head.thArithArg, Head.kStepArg, Head.kStepArg2] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host} {F : KernelModule.Heads}

theorem «DELTAJ» [Consts.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "DELTAJ") := by
  row_intro; consts_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.deltaJ_eq]

theorem «DELTAJ-1-NONE» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "DELTAJ-1-NONE") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.deltaJ1]

theorem «DELTAJ-1-SOME» [Consts.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "DELTAJ-1-SOME") := by
  row_intro; consts_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.deltaJ1]

theorem «DELTAJ-2-NONE» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "DELTAJ-2-NONE") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.deltaJ2]

theorem «DELTAJ-2-SOME»
    [Prim.Heads S] [Level.Heads S] [Term.Heads S h] [Consts.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "DELTAJ-2-SOME") := by
  row_intro; prim_heads; level_heads; term_heads; consts_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.deltaJ2, Head.deltaOK]

theorem «DELTAJ-3-F» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "DELTAJ-3-F") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.deltaJ3]

theorem «DELTAJ-3-T» [Term.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "DELTAJ-3-T") := by
  row_intro; term_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.deltaJ3]

theorem «BETAJ» [Term.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "BETAJ") := by
  row_intro; term_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «BETAJ-1-OTHER» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "BETAJ-1-OTHER") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.betaJ_of_tag]

theorem «BETAJ-1-LAM» [Answers.Heads S h F] [Conv.Heads S h F] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "BETAJ-1-LAM") := by
  row_intro; answers_heads; conv_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.betaJ_of_tag, Check.betaJ]

theorem «K-BETA-1» [Answers.Heads S h F] [Conv.Heads S h F] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "K-BETA-1") := by
  row_intro; answers_heads; conv_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «K-BETA-2» [Answers.Heads S h F] [Conv.Heads S h F] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "K-BETA-2") := by
  row_intro; answers_heads; conv_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «ARITHSTEPJ» [Answers.Heads S h F] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHSTEPJ") := by
  row_intro; answers_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.arithStepJ_eq]

theorem «TH-ARITH-ARG» [Answers.Heads S h F] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-ARITH-ARG") := by
  row_intro; answers_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «ARITHARG-1-F» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHARG-1-F") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «K-STEPARG» [Answers.Heads S h F] [Conv.Heads S h F] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "K-STEPARG") := by
  row_intro; answers_heads; conv_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.stepArg]

theorem «K-STEPARG-2» [Answers.Heads S h F] [Conv.Heads S h F] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "K-STEPARG-2") := by
  row_intro; answers_heads; conv_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «ZEROARGJ» [Term.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ZEROARGJ") := by
  row_intro; term_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.zeroArgJ_eq]

theorem «ZEROARGJ-1-NONE» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ZEROARGJ-1-NONE") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.zeroArgJ1]

theorem «ZEROARGJ-1-SOME» [Consts.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ZEROARGJ-1-SOME") := by
  row_intro; consts_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.zeroArgJ1]

theorem «ZEROARGJ-2-F» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ZEROARGJ-2-F") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.zeroArgJ2]

theorem «ZEROARGJ-2-T» [Answers.Heads S h F] [Cong.Heads S h F] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ZEROARGJ-2-T") := by
  row_intro; answers_heads; cong_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.zeroArgJ2]

theorem «SUCCARGJ» [Term.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "SUCCARGJ") := by
  row_intro; term_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.succArgJ_eq]

theorem «SUCCARGJ-1-NONE» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "SUCCARGJ-1-NONE") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.succArgJ1]

theorem «SUCCARGJ-1-SOME» [Consts.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "SUCCARGJ-1-SOME") := by
  row_intro; consts_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.succArgJ1]

theorem «SUCCARGJ-2-F» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "SUCCARGJ-2-F") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «SUCCARGJ-2-T» [Term.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "SUCCARGJ-2-T") := by
  row_intro; term_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «SUCCARGJ-3-LIT»
    [Data.Heads S] [Answers.Heads S h F] [Cong.Heads S h F] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "SUCCARGJ-3-LIT") := by
  row_intro; data_heads; answers_heads; cong_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.succArgLit, Head.succArgLit_of_tag]

theorem «ARITHJ» [Term.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHJ") := by
  row_intro; term_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.arithJ_eq]

theorem «ARITHJ-1-NONE» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHJ-1-NONE") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.arithJ1]

theorem «ARITHJ-1-SOME» [Consts.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHJ-1-SOME") := by
  row_intro; consts_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.arithJ1]

theorem «ARITHJ-2-NONE» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHJ-2-NONE") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «ARITHJ-2-SOME» [Consts.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHJ-2-SOME") := by
  row_intro; consts_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «ARITHARGB» [Term.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHARGB") := by
  row_intro; term_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «ARITHARGB-1-F» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHARGB-1-F") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.arithArgB_of_tag, Head.arithArgB_app]

theorem «ARITHARGB-1-T» [Prim.Heads S] [Term.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHARGB-1-T") := by
  row_intro; prim_heads; term_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.arithArgB_of_tag, Head.arithArgB_app]

theorem «ARITHARGB-2-F» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHARGB-2-F") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «ARITHARGB-2-T» [Term.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHARGB-2-T") := by
  row_intro; term_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «ARITHARGB-3-NONE» [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHARGB-3-NONE") := by
  row_intro; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.arithArgB3, Head.find?_isSome_eq_any]

theorem «ARITHARGB-3-SOME» [Term.Heads S h] [Consts.Heads S h] [Head.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHARGB-3-SOME") := by
  row_intro; term_heads; consts_heads; head_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.arithArgB3, Head.find?_isSome_eq_any]

end Rows

end Mettapedia.Languages.Lean.KernelModule
