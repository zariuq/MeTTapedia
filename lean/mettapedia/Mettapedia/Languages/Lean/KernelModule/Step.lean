module

public import Mettapedia.Languages.Lean.KernelModule.Head

/-!
# The step, its chain and the check

One typed head step (`stepJ`), a comparison (`synthStep`) and its parts (`unfoldJ`, `transL`,
`transR`), the reduction of a type (`whnfStep`), a chain of steps (`runChain`), and the check of
a judgment (`checkRes`, `check`). Each head and each continuation the module builds for them
computes the specification's function of the same name from that point on.

The module takes the specification's alternatives one at a time; they are named here
(`stepAppBeta`, `stepAppEq`, `stepAppArith`, `stepAppFn`, `stepJMajor`, `synthDiff`, `synthR`,
`synthHeads`, `synthEta`, `whnfRed`, ...), each the rest of the specification's function from that
alternative on, and a lemma says the specification's function is their composition (`stepJ_app`,
`stepJ_letE`, `stepJ_lit`, `synthStep_eq`, `whnfStep_eq`). Where the module decides between two
alternatives by a test, the alternatives are named with the test's value as an argument
(`synthStep1`, `synthLiterals`, `synthHeads1`).

A chain of steps at one level of the search that may take `c` more steps goes on with the rest of
the chain (`chainTail`; `tailK` at a setting): the end of the fuel when no step is left, and
otherwise the chain with one step fewer (`runChain_eq`).
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open Mettapedia.Languages.Lean.Spec.NatLitArith (NatOp natE litE)

namespace Step

/-- The rest of a chain of steps that may take `chain` more steps, parameterized by whether early
proof irrelevance (`ir`) is active: the end of the fuel when no step is left (`runChainAt`). -/
def chainTailAt (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec : Task → Res Expr) :
    ℕ → Bool → Task → Res Expr
  | 0 => fun _ _ => .out
  | chain + 1 => runChainAt ext pg E eqL arithL U safety rec chain

/-- The rest of a chain of steps with early proof irrelevance enabled (`ir = true`). -/
abbrev chainTail (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (chain : ℕ) : Task → Res Expr :=
  chainTailAt ext pg E eqL arithL U safety rec chain true

/-- The rest of a chain at the setting `K` that may take `C` more steps, carrying `ir : Bool`
(`chainTailAt`, `Conv.runK`). -/
def tailAtK (K : Setting) (Fu C : ℕ) : Bool → Task → Res Expr :=
  chainTailAt K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) C

/-- The rest of a chain at the setting `K` with `ir = true` (`tailAtK`). -/
abbrev tailK (K : Setting) (Fu C : ℕ) : Task → Res Expr :=
  tailAtK K Fu C true

/-- A step `p` of the function of `f a`, taken to a step of `f a` (`stepJ`). -/
def stepFnK (rec : Task → Res Expr) (Γ : List LocalDecl) (a : Expr) (p : Expr × Expr) :
    Res (Expr × Expr) :=
  (argJ rec Γ p.2 a a).map fun R => (Expr.app p.1 a, R)

/-- The major premise `a` of `f a` replaced by the constructor application `a'` (`stepJ`). -/
def majorCtorK (rec : Task → Res Expr) (Γ : List LocalDecl) (f a a' : Expr) :
    Res (Expr × Expr) :=
  (rec (.synth Γ f f)).bind fun T => (argJ rec Γ T a a').map fun R => (Expr.app f a', R)

/-- A step of the major premise `a` of `f a`, from the pattern an equation sets at it, if any: a
step of the argument, otherwise its replacement by a constructor application (`stepJ`). -/
def stepJMajor (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (f a : Expr) : Option Expr → Res (Expr × Expr)
  | some pat =>
    (stepJ ext pg E eqL arithL U safety rec Γ true false a).bindElse (Head.stepArg rec Γ f a)
      fun _ => (ctorFor E rec Γ pat a).bind (majorCtorK rec Γ f a)
  | none => .no

/-- A step of the function of `f a`, otherwise of its major premise (`stepJ`). -/
def stepAppFn (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (δ : Bool) (f a : Expr) : Res (Expr × Expr) :=
  (stepJ ext pg E eqL arithL U safety rec Γ δ false f).bindElse (stepFnK rec Γ a) fun _ =>
    stepJMajor ext pg E eqL arithL U safety rec Γ f a (majorPat eqL (.app f a))

/-- Arithmetic at `f a`, otherwise a step of its function or of its major premise (`stepJ`). -/
def stepAppArith (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (δ : Bool) (f a : Expr) : Res (Expr × Expr) :=
  (arithStepJ arithL rec Γ f a fun _ =>
      stepJ ext pg E eqL arithL U safety rec Γ true true a).orElse fun _ =>
    stepAppFn ext pg E eqL arithL U safety rec Γ δ f a

/-- Rewriting `f a` by an equation, otherwise arithmetic and the steps after it (`stepJ`). -/
def stepAppEq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (δ : Bool) (f a : Expr) : Res (Expr × Expr) :=
  (eqStep ext pg E eqL U safety rec Γ (.app f a)).orElse fun _ =>
    stepAppArith ext pg E eqL arithL U safety rec Γ δ f a

/-- A beta step at `f a`, otherwise rewriting and the steps after it (`stepJ`). -/
def stepAppBeta (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (δ : Bool) (f a : Expr) : Res (Expr × Expr) :=
  (betaJ rec Γ f a).orElse fun _ => stepAppEq ext pg E eqL arithL U safety rec Γ δ f a

/-- The step of `let x : A := v; b`: the type of `v`, the type of `b` with `x` bound to `v`, and
the type of `v` converting to `A` (`stepJ`). -/
def stepLet (rec : Task → Res Expr) (Γ : List LocalDecl) (A v b : Expr) : Res (Expr × Expr) :=
  (rec (.synth Γ v v)).bind fun A' =>
  (rec (.synth (.ldecl A v :: Γ) b b)).bind fun B =>
  (conv rec Γ A' A).map fun _ => (b.inst v, B.inst v)

/-- A literal expanded to its constructor form (`stepJ`). -/
def stepLitT (ext : Bool) (E : Env) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) : Expr → Res (Expr × Expr)
  | .lit (.natVal n) =>
    (natLitOK ext E rec Γ n).map fun _ => (natLitToConstructor n, .const natName [])
  | .lit (.strVal s) =>
    (strLitOK ext E safety rec Γ s).map fun _ => (strLitToConstructor s, .const stringName [])
  | _ => .no

/-- A literal expanded to its constructor form, with `δ` (`stepJ`). -/
def stepLit (ext : Bool) (E : Env) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (δ : Bool) (e : Expr) : Res (Expr × Expr) :=
  if δ then stepLitT ext E safety rec Γ e else .no

/-- The reduction of a type that is neither a sort nor a product: a head step at a sort and the
rest of the reduction, otherwise the type itself (`whnfStep`). -/
def whnfRed (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec tail : Task → Res Expr)
    (Γ : List LocalDecl) (T : Expr) : Res Expr :=
  (stepJ ext pg E eqL arithL U safety rec Γ true false T).bindElse
    (fun p => (toSort rec Γ p.2).bind fun _ => tail (.whnfTy Γ p.1)) fun _ => .ok T

/-- Structure eta (`synthStepAt`). -/
def synthEtaStruct (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ)
    (safety : DefinitionSafety) (rec : Task → Res Expr) (Γ : List LocalDecl)
    (e₁ e₂ : Expr) : Res Expr :=
  etaStructJ ext pg E U safety rec Γ e₁ e₂

/-- Function eta, otherwise structure eta (`synthStepAt`). -/
def synthEta (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (e₁ e₂ : Expr) : Res Expr :=
  (etaJ rec Γ e₁ e₂).orElse fun _ => synthEtaStruct ext pg E U safety rec Γ e₁ e₂

/-- Congruence and unfolding (with `ir = false` on the delta continuation), unfolding first when
the head constants differ (`synthStepAt`). -/
def synthHeads1 (differ ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr)
    (Γ : List LocalDecl) (e₁ e₂ : Expr) : Res Expr :=
  if differ then
    (unfoldJ ext pg E eqL arithL U safety rec (tail false) Γ e₁ e₂).orElse fun _ =>
      cong ext pg E U safety rec Γ e₁ e₂
  else
    (cong ext pg E U safety rec Γ e₁ e₂).orElse fun _ =>
      unfoldJ ext pg E eqL arithL U safety rec (tail false) Γ e₁ e₂

/-- Congruence and unfolding, in the order the head constants set, otherwise eta (`synthStepAt`). -/
def synthHeads (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr)
    (Γ : List LocalDecl) (e₁ e₂ : Expr) : Res Expr :=
  (synthHeads1 (headsDiffer e₁ e₂) ext pg E eqL arithL U safety rec tail Γ e₁ e₂).orElse fun _ =>
    synthEta ext pg E U safety rec Γ e₁ e₂

/-- Early proof irrelevance when `ir = true`, falling back to congruence, unfolding, and eta
(`synthStepAt`). -/
def synthIrrel (ir ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr)
    (Γ : List LocalDecl) (e₁ e₂ : Expr) : Res Expr :=
  if ir then
    irrelOrElse U rec Γ e₁ e₂ fun _ =>
      synthHeads ext pg E eqL arithL U safety rec tail Γ e₁ e₂
  else
    synthHeads ext pg E eqL arithL U safety rec tail Γ e₁ e₂

/-- A core step on the right side, otherwise early proof irrelevance (when `ir = true`),
congruence, unfolding, and eta (`synthStepAt`). -/
def synthR (ir ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr)
    (Γ : List LocalDecl) (e₁ e₂ : Expr) : Res Expr :=
  (stepJ ext pg E eqL arithL U safety rec Γ false false e₂).bindElse
    (fun p => transR rec (tail ir) Γ e₁ p.1 p.2) fun _ =>
  synthIrrel ir ext pg E eqL arithL U safety rec tail Γ e₁ e₂

/-- The reduction branch for different terms. Try a core step on the
left side, then the remaining alternatives of `synthStepAt`. -/
def synthDiff (ir ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr)
    (Γ : List LocalDecl) (e₁ e₂ : Expr) : Res Expr :=
  (stepJ ext pg E eqL arithL U safety rec Γ false false e₁).bindElse
    (fun p => transL rec (tail ir) Γ p.1 p.2 e₂) fun _ =>
  synthR ir ext pg E eqL arithL U safety rec tail Γ e₁ e₂

/-- After structural inequality, two literals give a definite refusal.
Otherwise comparison continues with reduction. -/
def synthLiterals (ir both ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr)
    (Γ : List LocalDecl) (e₁ e₂ : Expr) : Res Expr :=
  if both then .no else synthDiff ir ext pg E eqL arithL U safety rec tail Γ e₁ e₂

/-- A comparison, given whether the two terms are the same (`synthStepAt`). -/
def synthStep1 (ir same ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr)
    (Γ : List LocalDecl) (e₁ e₂ : Expr) : Res Expr :=
  if same then cong ext pg E U safety rec Γ e₁ e₁
  else synthLiterals ir (literal e₁ && literal e₂) ext pg E eqL arithL U safety rec tail Γ e₁ e₂

def chkStepJ (h : Host) : HeadSpec
  | [k, f, g, d, nu, e], w =>
    ∀ K Fu Γ D Nu E, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.bool d = some D → Read.bool nu = some Nu → Read.expr h e = some E →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (stepJ K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ D Nu E)
  | _, _ => False

def chkStepJAppNu (h : Host) : HeadSpec
  | [nu, k, f, g, fn, a], w =>
    ∀ Nu K Fu Γ Fn A, Read.bool nu = some Nu → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (if Nu then succArgJ K.ext K.E (Conv.runK K Fu) Γ Fn A (fun _ =>
          stepJ K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ true true A) else .no)
  | _, _ => False

def chkStepJMajor (h : Host) : HeadSpec
  | [o, k, f, g, fn, a], w =>
    ∀ O K Fu Γ Fn A, Read.opt (Read.expr h) o = some O → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h fn = some Fn →
      Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (stepJMajor K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ Fn A O)
  | _, _ => False

def chkStepJConstNu (h : Host) : HeadSpec
  | [nu, k, f, g, cn, ls], w =>
    ∀ Nu K Fu Γ Cn Ls, Read.bool nu = some Nu → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.name h cn = some Cn → Read.levels ls = some Ls →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (if Nu then zeroArgJ K.ext K.E (Conv.runK K Fu) Γ (.const Cn Ls) else .no)
  | _, _ => False

def chkStepJDelta (h : Host) : HeadSpec
  | [d, k, cn, ls], w =>
    ∀ D K Cn Ls, Read.bool d = some D → Read.kx h k = some K → Read.name h cn = some Cn →
      Read.levels ls = some Ls →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (if D then .ofOption (deltaJ K.E K.U K.safety Cn Ls) else .no)
  | _, _ => False

def chkStepJLet (h : Host) : HeadSpec
  | [x, k, f, g, a, v, bd], w =>
    ∀ X K Fu Γ A V Bd, Read.bool x = some X → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h v = some V →
      Read.expr h bd = some Bd →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (if X then stepLet (Conv.runK K Fu) Γ A V Bd else .no)
  | _, _ => False

def chkStepJBvar (h : Host) : HeadSpec
  | [x, g, i], w =>
    ∀ X Γ I, Read.bool x = some X → Read.ctx h g = some Γ → Read.nat i = some I →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (if X then .ofOption (localVal? Γ I) else .no)
  | _, _ => False

def chkStepJLit (h : Host) : HeadSpec
  | [d, k, f, g, e], w =>
    ∀ D K Fu Γ E, Read.bool d = some D → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h e = some E →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (stepLit K.ext K.E K.safety (Conv.runK K Fu) Γ D E)
  | _, _ => False

def chkWhnfStep (h : Host) : HeadSpec
  | [k, f, c, g, t], w =>
    ∀ K Fu C Γ T, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h t = some T →
      Read.res (Read.expr h) w =
        some (whnfStep K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) (tailK K Fu C) Γ
          T)
  | _, _ => False

def chkWhnfStepRed (h : Host) : HeadSpec
  | [k, f, c, g, t], w =>
    ∀ K Fu C Γ T, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h t = some T →
      Read.res (Read.expr h) w =
        some (whnfRed K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) (tailK K Fu C) Γ
          T)
  | _, _ => False

def chkSynthStep (h : Host) : HeadSpec
  | [k, f, c, g, a, b], w =>
    ∀ K Fu C Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (synthStep K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
          (tailAtK K Fu C) Γ A B)
  | _, _ => False

def chkSynthStep1 (h : Host) : HeadSpec
  | [x, k, f, c, g, a, b], w =>
    ∀ X K Fu C Γ A B, Read.bool x = some X → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (synthStep1 true X K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
          (tailAtK K Fu C) Γ A B)
  | _, _ => False

def chkSynthStepLiterals (h : Host) : HeadSpec
  | [x, k, f, c, g, a, b], w =>
    ∀ X K Fu C Γ A B, Read.bool x = some X → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (synthLiterals true X K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
          (tailAtK K Fu C) Γ A B)
  | _, _ => False

def chkSynthStepD (h : Host) : HeadSpec
  | [k, f, c, g, a, b], w =>
    ∀ K Fu C Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (synthStepAt false K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
          (tailAtK K Fu C) Γ A B)
  | _, _ => False

def chkSynthStepD1 (h : Host) : HeadSpec
  | [x, k, f, c, g, a, b], w =>
    ∀ X K Fu C Γ A B, Read.bool x = some X → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (synthStep1 false X K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
          (tailAtK K Fu C) Γ A B)
  | _, _ => False

def chkSynthStepDLiterals (h : Host) : HeadSpec
  | [x, k, f, c, g, a, b], w =>
    ∀ X K Fu C Γ A B, Read.bool x = some X → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (synthLiterals false X K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
          (tailAtK K Fu C) Γ A B)
  | _, _ => False

def chkSynthStepRed (h : Host) : HeadSpec
  | [ir, k, f, c, g, a, b], w =>
    ∀ Ir K Fu C Γ A B, Read.bool ir = some Ir → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (synthDiff Ir K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
          (tailAtK K Fu C) Γ A B)
  | _, _ => False

def chkSynthStepHeads (h : Host) : HeadSpec
  | [x, k, f, c, g, a, b], w =>
    ∀ X K Fu C Γ A B, Read.bool x = some X → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (synthHeads1 X K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
          (tailAtK K Fu C) Γ A B)
  | _, _ => False

def chkUnfoldJ (h : Host) : HeadSpec
  | [k, f, c, g, a, b], w =>
    ∀ K Fu C Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (unfoldJ K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
          (tailAtK K Fu C false) Γ A B)
  | _, _ => False

def chkTransL (h : Host) : HeadSpec
  | [ir, k, f, c, g, wv, t, e2], w =>
    ∀ Ir K Fu C Γ W T E2, Read.bool ir = some Ir → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h wv = some W →
      Read.expr h t = some T → Read.expr h e2 = some E2 →
      Read.res (Read.expr h) w = some (transL (Conv.runK K Fu) (tailAtK K Fu C Ir) Γ W T E2)
  | _, _ => False

def chkTransR (h : Host) : HeadSpec
  | [ir, k, f, c, g, e1, wv, t], w =>
    ∀ Ir K Fu C Γ E1 W T, Read.bool ir = some Ir → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h e1 = some E1 →
      Read.expr h wv = some W → Read.expr h t = some T →
      Read.res (Read.expr h) w = some (transR (Conv.runK K Fu) (tailAtK K Fu C Ir) Γ E1 W T)
  | _, _ => False

def chkChain (h : Host) : HeadSpec
  | [k, f, c, t], w =>
    ∀ K Fu C T, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.task h t = some T →
      Read.res (Read.expr h) w =
        some (runChain K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) C T)
  | _, _ => False

def chkTail (h : Host) : HeadSpec
  | [k, f, c, t], w =>
    ∀ K Fu C T, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.task h t = some T → Read.res (Read.expr h) w = some (tailK K Fu C T)
  | _, _ => False

def chkTailD (h : Host) : HeadSpec
  | [k, f, c, g, a, b], w =>
    ∀ K Fu C Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h b = some B →
      Read.res (Read.expr h) w = some (tailAtK K Fu C false (.synth Γ A B))
  | _, _ => False

def chkTailAt (h : Host) : HeadSpec
  | [ir, k, f, c, g, a, b], w =>
    ∀ Ir K Fu C Γ A B, Read.bool ir = some Ir → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.expr h b = some B →
      Read.res (Read.expr h) w = some (tailAtK K Fu C Ir (.synth Γ A B))
  | _, _ => False

def chkCheckRes (h : Host) : HeadSpec
  | [k, f, g, a, b, t], w =>
    ∀ K Fu Γ A B T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h b = some B → Read.expr h t = some T →
      Read.res Read.unit w = some (checkRes K.ext K.pg K.E K.eqL K.arithL K.U K.safety Fu Γ A B T)
  | _, _ => False

def chkCheck (h : Host) : HeadSpec
  | [k, f, g, a, b, t], w =>
    ∀ K Fu Γ A B T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h b = some B → Read.expr h t = some T →
      Read.bool w = some (check K.ext K.pg K.E K.eqL K.arithL K.U K.safety Fu Γ A B T)
  | _, _ => False

/-- The steps of `f a` after the literals read in `stepJ`. -/
def thStepAppBeta (h : Host) : HeadSpec
  | [k, f, g, d, fn, a], w =>
    ∀ K Fu Γ D Fn A, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.bool d = some D → Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (stepAppBeta K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ D Fn A)
  | _, _ => False

/-- The steps of `f a` after a beta step in `stepJ`. -/
def thStepAppEq (h : Host) : HeadSpec
  | [k, f, g, d, fn, a], w =>
    ∀ K Fu Γ D Fn A, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.bool d = some D → Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (stepAppEq K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ D Fn A)
  | _, _ => False

/-- The steps of `f a` after rewriting in `stepJ`. -/
def thStepAppArith (h : Host) : HeadSpec
  | [k, f, g, d, fn, a], w =>
    ∀ K Fu Γ D Fn A, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.bool d = some D → Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (stepAppArith K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ D Fn A)
  | _, _ => False

/-- The steps of `f a` after arithmetic in `stepJ`. -/
def thStepAppFn (h : Host) : HeadSpec
  | [k, f, g, d, fn, a], w =>
    ∀ K Fu Γ D Fn A, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.bool d = some D → Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (stepAppFn K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ D Fn A)
  | _, _ => False

/-- After a step of the function in `stepJ`. -/
def kStepAppFn (h : Host) : HeadSpec
  | [k, f, g, a, p], w =>
    ∀ K Fu Γ A P, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.pair (Read.expr h) (Read.expr h) p = some P →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w = some (stepFnK (Conv.runK K Fu) Γ A P)
  | _, _ => False

/-- The step of the major premise in `stepJ`. -/
def thStepAppMajor (h : Host) : HeadSpec
  | [k, f, g, fn, a], w =>
    ∀ K Fu Γ Fn A, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (stepJMajor K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ Fn A
          (majorPat K.eqL (.app Fn A)))
  | _, _ => False

/-- The major premise replaced by a constructor application in `stepJ`. -/
def thMajorCtor (h : Host) : HeadSpec
  | [k, f, g, pat, fn, a], w =>
    ∀ K Fu Γ Pat Fn A, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h pat = some Pat → Read.expr h fn = some Fn → Read.expr h a = some A →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((ctorFor K.E (Conv.runK K Fu) Γ Pat A).bind (majorCtorK (Conv.runK K Fu) Γ Fn A))
  | _, _ => False

/-- After the constructor application in `stepJ`. -/
def kMajorCtor (h : Host) : HeadSpec
  | [k, f, g, fn, a, a2], w =>
    ∀ K Fu Γ Fn A A2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h fn = some Fn → Read.expr h a = some A → Read.expr h a2 = some A2 →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (majorCtorK (Conv.runK K Fu) Γ Fn A A2)
  | _, _ => False

/-- After the type of the function in `majorCtorK`. -/
def kMajorCtor2 (h : Host) : HeadSpec
  | [k, f, g, fn, a, a2, t], w =>
    ∀ K Fu Γ Fn A A2 T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h fn = some Fn → Read.expr h a = some A → Read.expr h a2 = some A2 →
      Read.expr h t = some T →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((argJ (Conv.runK K Fu) Γ T A A2).map fun R' => (Expr.app Fn A2, R'))
  | _, _ => False

/-- The steps of a constant after the literals read in `stepJ`. -/
def thStepConstEq (h : Host) : HeadSpec
  | [k, f, g, d, cn, ls], w =>
    ∀ K Fu Γ D Cn Ls, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.bool d = some D → Read.name h cn = some Cn → Read.levels ls = some Ls →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((eqStep K.ext K.pg K.E K.eqL K.U K.safety (Conv.runK K Fu) Γ (.const Cn Ls)).orElse
          fun _ => if D then .ofOption (deltaJ K.E K.U K.safety Cn Ls) else .no)
  | _, _ => False

/-- The delta step of a constant in `stepJ`. -/
def thStepConstDelta (h : Host) : HeadSpec
  | [k, d, cn, ls], w =>
    ∀ K D Cn Ls, Read.kx h k = some K → Read.bool d = some D → Read.name h cn = some Cn →
      Read.levels ls = some Ls →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some (if D then .ofOption (deltaJ K.E K.U K.safety Cn Ls) else .no)
  | _, _ => False

/-- After the type of the value in `stepJ`. -/
def kStepLet1 (h : Host) : HeadSpec
  | [k, f, g, a, v, bd, a2], w =>
    ∀ K Fu Γ A V Bd A2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h v = some V → Read.expr h bd = some Bd →
      Read.expr h a2 = some A2 →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((Conv.runK K Fu (.synth (.ldecl A V :: Γ) Bd Bd)).bind fun Bt =>
          (conv (Conv.runK K Fu) Γ A2 A).map fun _ => (Bd.inst V, Bt.inst V))
  | _, _ => False

/-- After the type of the body in `stepJ`. -/
def kStepLet2 (h : Host) : HeadSpec
  | [k, f, g, a, v, bd, a2, bt], w =>
    ∀ K Fu Γ A V Bd A2 Bt, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h v = some V → Read.expr h bd = some Bd →
      Read.expr h a2 = some A2 → Read.expr h bt = some Bt →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((conv (Conv.runK K Fu) Γ A2 A).map fun _ => (Bd.inst V, Bt.inst V))
  | _, _ => False

/-- The step of a projection's structure in `stepJ`. -/
def thStepProj (h : Host) : HeadSpec
  | [k, f, g, tn, i, s], w =>
    ∀ K Fu Γ TN I S1, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.name h tn = some TN → Read.nat i = some I → Read.expr h s = some S1 →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((stepJ K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ true false
          S1).bind fun p => (projAt K.ext K.pg K.E K.U (Conv.runK K Fu) Γ TN I S1 p.2).map fun T =>
            (.proj TN I p.1, T))
  | _, _ => False

/-- After the step of a projection's structure in `stepJ`. -/
def kStepProj (h : Host) : HeadSpec
  | [k, f, g, tn, i, s, p], w =>
    ∀ K Fu Γ TN I S1 P, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.name h tn = some TN → Read.nat i = some I → Read.expr h s = some S1 →
      Read.pair (Read.expr h) (Read.expr h) p = some P →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w =
        some ((projAt K.ext K.pg K.E K.U (Conv.runK K Fu) Γ TN I S1 P.2).map fun T' =>
          (.proj TN I P.1, T'))
  | _, _ => False

/-- After the head step in `whnfStep`. -/
def kWhnf1 (h : Host) : HeadSpec
  | [k, f, c, g, p], w =>
    ∀ K Fu C Γ P, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.pair (Read.expr h) (Read.expr h) p = some P →
      Read.res (Read.expr h) w =
        some ((toSort (Conv.runK K Fu) Γ P.2).bind fun _ => tailK K Fu C (.whnfTy Γ P.1))
  | _, _ => False

/-- After the sort of the head step in `whnfStep`. -/
def kWhnf2 (h : Host) : HeadSpec
  | [k, f, c, g, wv, u], w =>
    ∀ K Fu C Γ W Lv, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h wv = some W → Read.level u = some Lv →
      Read.res (Read.expr h) w = some (tailK K Fu C (.whnfTy Γ W))
  | _, _ => False

/-- After a core step on the left side in `synthStepAt`. -/
def kSsL (h : Host) : HeadSpec
  | [ir, k, f, c, g, b, p], w =>
    ∀ Ir K Fu C Γ B P, Read.bool ir = some Ir → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h b = some B →
      Read.pair (Read.expr h) (Read.expr h) p = some P →
      Read.res (Read.expr h) w = some (transL (Conv.runK K Fu) (tailAtK K Fu C Ir) Γ P.1 P.2 B)
  | _, _ => False

/-- The alternatives after a core step on the left side in `synthStepAt`. -/
def thSsR (h : Host) : HeadSpec
  | [ir, k, f, c, g, a, b], w =>
    ∀ Ir K Fu C Γ A B, Read.bool ir = some Ir → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (synthR Ir K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
          (tailAtK K Fu C) Γ A B)
  | _, _ => False

/-- After a core step on the right side in `synthStepAt`. -/
def kSsR (h : Host) : HeadSpec
  | [ir, k, f, c, g, a, p], w =>
    ∀ Ir K Fu C Γ A P, Read.bool ir = some Ir → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.pair (Read.expr h) (Read.expr h) p = some P →
      Read.res (Read.expr h) w = some (transR (Conv.runK K Fu) (tailAtK K Fu C Ir) Γ A P.1 P.2)
  | _, _ => False

/-- Early proof irrelevance (when `ir = true`) and the remaining alternatives in `synthStepAt`. -/
def thSsIrrel (h : Host) : HeadSpec
  | [ir, k, f, c, g, a, b], w =>
    ∀ Ir K Fu C Γ A B, Read.bool ir = some Ir → Read.kx h k = some K → Read.num f = some Fu →
      Read.num c = some C → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (synthIrrel Ir K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
          (tailAtK K Fu C) Γ A B)
  | _, _ => False

/-- The alternatives after early proof irrelevance in `synthStepAt`. -/
def thSsHeads (h : Host) : HeadSpec
  | [k, f, c, g, a, b], w =>
    ∀ K Fu C Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (synthHeads K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
          (tailAtK K Fu C) Γ A B)
  | _, _ => False

/-- Unfolding after congruence in `synthStepAt`. -/
def thUnfold (h : Host) : HeadSpec
  | [k, f, c, g, a, b], w =>
    ∀ K Fu C Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (unfoldJ K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu)
          (tailAtK K Fu C false) Γ A B)
  | _, _ => False

/-- Function and structure eta in `synthStepAt`. -/
def thSsEta (h : Host) : HeadSpec
  | [k, f, g, a, b], w =>
    ∀ K Fu Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h b = some B →
      Read.res (Read.expr h) w = some (synthEta K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ A B)
  | _, _ => False

/-- Structure eta in `synthStepAt`. -/
def thSsEtaStruct (h : Host) : HeadSpec
  | [k, f, g, a, b], w =>
    ∀ K Fu Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some (synthEtaStruct K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ A B)
  | _, _ => False

/-- After a step on the left side in `unfoldJ`. -/
def kUnfoldL (h : Host) : HeadSpec
  | [k, f, c, g, b, p], w =>
    ∀ K Fu C Γ B P, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h b = some B →
      Read.pair (Read.expr h) (Read.expr h) p = some P →
      Read.res (Read.expr h) w = some (transL (Conv.runK K Fu) (tailAtK K Fu C false) Γ P.1 P.2 B)
  | _, _ => False

/-- A step on the right side in `unfoldJ`. -/
def thUnfoldR (h : Host) : HeadSpec
  | [k, f, c, g, a, b], w =>
    ∀ K Fu C Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h b = some B →
      Read.res (Read.expr h) w =
        some ((stepJ K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K Fu) Γ true false
          B).bindElse (fun p => transR (Conv.runK K Fu) (tailAtK K Fu C false) Γ A p.1 p.2)
          fun _ => .no)
  | _, _ => False

/-- After a step on the right side in `unfoldJ`. -/
def kUnfoldR (h : Host) : HeadSpec
  | [k, f, c, g, a, p], w =>
    ∀ K Fu C Γ A P, Read.kx h k = some K → Read.num f = some Fu → Read.num c = some C →
      Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.pair (Read.expr h) (Read.expr h) p = some P →
      Read.res (Read.expr h) w = some (transR (Conv.runK K Fu) (tailAtK K Fu C false) Γ A P.1 P.2)
  | _, _ => False

/-- After the rest of the chain in `transL`. -/
def kTransL (h : Host) : HeadSpec
  | [k, f, g, t, t2], w =>
    ∀ K Fu Γ T T2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T → Read.expr h t2 = some T2 →
      Read.res (Read.expr h) w = some ((conv (Conv.runK K Fu) Γ T2 T).map fun _ => T)
  | _, _ => False

/-- After the rest of the chain in `transR`. -/
def kTransR (h : Host) : HeadSpec
  | [k, f, g, t, t1], w =>
    ∀ K Fu Γ T T1, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T → Read.expr h t1 = some T1 →
      Read.res (Read.expr h) w = some ((conv (Conv.runK K Fu) Γ T T1).map fun _ => T1)
  | _, _ => False

/-- After the search in `checkRes`. -/
def kCheckRes (h : Host) : HeadSpec
  | [k, f, g, t, t2], w =>
    ∀ K Fu Γ T T2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T → Read.expr h t2 = some T2 →
      Read.res Read.unit w = some (conv (Conv.runK K Fu) Γ T2 T)
  | _, _ => False

theorem stepJ_app (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (δ ν : Bool) (f a : Expr) :
    stepJ ext pg E eqL arithL U safety rec Γ δ ν (.app f a) =
      (if ν then
          succArgJ ext E rec Γ f a fun _ => stepJ ext pg E eqL arithL U safety rec Γ true true a
        else .no).orElse fun _ => stepAppBeta ext pg E eqL arithL U safety rec Γ δ f a :=
  rfl

theorem stepJ_letE (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (δ ν : Bool) (A v b : Expr) :
    stepJ ext pg E eqL arithL U safety rec Γ δ ν (.letE A v b) =
      if ext then stepLet rec Γ A v b else .no :=
  rfl

theorem stepJ_lit (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (δ ν : Bool) (l : _root_.Lean.Literal) :
    stepJ ext pg E eqL arithL U safety rec Γ δ ν (.lit l) =
      stepLit ext E safety rec Γ δ (.lit l) := by
  cases l <;> rfl

theorem whnfStep_eq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec tail : Task → Res Expr)
    (Γ : List LocalDecl) (T : Expr) :
    whnfStep ext pg E eqL arithL U safety rec tail Γ T =
      match T with
      | .sort u => .ok (.sort u)
      | .forallE A B => .ok (.forallE A B)
      | T => whnfRed ext pg E eqL arithL U safety rec tail Γ T := by
  cases T <;> rfl

theorem synthStepAt_eq (ir : Bool) (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqL : List Equation) (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr)
    (Γ : List LocalDecl) (e₁ e₂ : Expr) :
    synthStepAt ir ext pg E eqL arithL U safety rec tail Γ e₁ e₂ =
      synthStep1 ir (e₁.eqB e₂) ext pg E eqL arithL U safety rec tail Γ e₁ e₂ :=
  rfl

theorem synthStep_eq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (tail : Bool → Task → Res Expr)
    (Γ : List LocalDecl) (e₁ e₂ : Expr) :
    synthStep ext pg E eqL arithL U safety rec tail Γ e₁ e₂ =
      synthStep1 true (e₁.eqB e₂) ext pg E eqL arithL U safety rec tail Γ e₁ e₂ :=
  rfl

theorem runChainAt_eq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (chain : ℕ) (ir : Bool) :
    runChainAt ext pg E eqL arithL U safety rec chain ir =
      stepAt ir ext pg E eqL arithL U safety rec
        (chainTailAt ext pg E eqL arithL U safety rec chain) := by
  cases chain <;> rfl

theorem runChain_eq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : ℕ) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (chain : ℕ) :
    runChain ext pg E eqL arithL U safety rec chain =
      step ext pg E eqL arithL U safety rec
        (chainTailAt ext pg E eqL arithL U safety rec chain) := by
  cases chain <;> rfl

/-- The heads of `Step` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) (F : KernelModule.Heads) : Prop where
  chkStepJ : S "chk.stepJ" = Step.chkStepJ h
  chkStepJAppNu : S "chk.stepJ.app.nu" = Step.chkStepJAppNu h
  chkStepJMajor : S "chk.stepJ.major" = Step.chkStepJMajor h
  chkStepJConstNu : S "chk.stepJ.const.nu" = Step.chkStepJConstNu h
  chkStepJDelta : S "chk.stepJ.delta" = Step.chkStepJDelta h
  chkStepJLet : S "chk.stepJ.let" = Step.chkStepJLet h
  chkStepJBvar : S "chk.stepJ.bvar" = Step.chkStepJBvar h
  chkStepJLit : S "chk.stepJ.lit" = Step.chkStepJLit h
  chkWhnfStep : S "chk.whnfStep" = Step.chkWhnfStep h
  chkWhnfStepRed : S "chk.whnfStep.red" = Step.chkWhnfStepRed h
  chkSynthStep : S "chk.synthStep" = Step.chkSynthStep h
  chkSynthStep1 : S "chk.synthStep.1" = Step.chkSynthStep1 h
  chkSynthStepLiterals : S "chk.synthStep.literals" = Step.chkSynthStepLiterals h
  chkSynthStepD : S "chk.synthStepD" = Step.chkSynthStepD h
  chkSynthStepD1 : S "chk.synthStepD.1" = Step.chkSynthStepD1 h
  chkSynthStepDLiterals : S "chk.synthStepD.literals" = Step.chkSynthStepDLiterals h
  chkSynthStepRed : S "chk.synthStep.red" = Step.chkSynthStepRed h
  chkSynthStepHeads : S "chk.synthStep.heads" = Step.chkSynthStepHeads h
  chkUnfoldJ : S "chk.unfoldJ" = Step.chkUnfoldJ h
  chkTransL : S "chk.transL" = Step.chkTransL h
  chkTransR : S "chk.transR" = Step.chkTransR h
  chkChain : S "chk.chain" = Step.chkChain h
  chkTail : S "chk.tail" = Step.chkTail h
  chkTailD : S "chk.tailD" = Step.chkTailD h
  chkTailAt : S "chk.tailAt" = Step.chkTailAt h
  chkCheckRes : S "chk.checkRes" = Step.chkCheckRes h
  chkCheck : S "chk.check" = Step.chkCheck h
  thStepAppBeta : F "th.step.app.beta" = Step.thStepAppBeta h
  thStepAppEq : F "th.step.app.eq" = Step.thStepAppEq h
  thStepAppArith : F "th.step.app.arith" = Step.thStepAppArith h
  thStepAppFn : F "th.step.app.fn" = Step.thStepAppFn h
  kStepAppFn : F "k.step.app.fn" = Step.kStepAppFn h
  thStepAppMajor : F "th.step.app.major" = Step.thStepAppMajor h
  thMajorCtor : F "th.major.ctor" = Step.thMajorCtor h
  kMajorCtor : F "k.major.ctor" = Step.kMajorCtor h
  kMajorCtor2 : F "k.major.ctor.2" = Step.kMajorCtor2 h
  thStepConstEq : F "th.step.const.eq" = Step.thStepConstEq h
  thStepConstDelta : F "th.step.const.delta" = Step.thStepConstDelta h
  kStepLet1 : F "k.step.let.1" = Step.kStepLet1 h
  kStepLet2 : F "k.step.let.2" = Step.kStepLet2 h
  thStepProj : F "th.step.proj" = Step.thStepProj h
  kStepProj : F "k.step.proj" = Step.kStepProj h
  kWhnf1 : F "k.whnf.1" = Step.kWhnf1 h
  kWhnf2 : F "k.whnf.2" = Step.kWhnf2 h
  kSsL : F "k.ss.l" = Step.kSsL h
  thSsR : F "th.ss.r" = Step.thSsR h
  kSsR : F "k.ss.r" = Step.kSsR h
  thSsIrrel : F "th.ss.irrel" = Step.thSsIrrel h
  thSsHeads : F "th.ss.heads" = Step.thSsHeads h
  thUnfold : F "th.unfold" = Step.thUnfold h
  thSsEta : F "th.ss.eta" = Step.thSsEta h
  thSsEtaStruct : F "th.ss.etaStruct" = Step.thSsEtaStruct h
  kUnfoldL : F "k.unfold.l" = Step.kUnfoldL h
  thUnfoldR : F "th.unfold.r" = Step.thUnfoldR h
  kUnfoldR : F "k.unfold.r" = Step.kUnfoldR h
  kTransL : F "k.transL" = Step.kTransL h
  kTransR : F "k.transR" = Step.kTransR h
  kCheckRes : F "k.checkRes" = Step.kCheckRes h

end Step

set_option hygiene false in
/-- Rewrite the heads of `Step` to their specifications, and unfold those. -/
macro "step_heads" : tactic => `(tactic| try simp only [
  Step.Heads.chkStepJ (S := S) (h := h) (F := F),
  Step.Heads.chkStepJAppNu (S := S) (h := h) (F := F),
  Step.Heads.chkStepJMajor (S := S) (h := h) (F := F),
  Step.Heads.chkStepJConstNu (S := S) (h := h) (F := F),
  Step.Heads.chkStepJDelta (S := S) (h := h) (F := F),
  Step.Heads.chkStepJLet (S := S) (h := h) (F := F),
  Step.Heads.chkStepJBvar (S := S) (h := h) (F := F),
  Step.Heads.chkStepJLit (S := S) (h := h) (F := F),
  Step.Heads.chkWhnfStep (S := S) (h := h) (F := F),
  Step.Heads.chkWhnfStepRed (S := S) (h := h) (F := F),
  Step.Heads.chkSynthStep (S := S) (h := h) (F := F),
  Step.Heads.chkSynthStep1 (S := S) (h := h) (F := F),
  Step.Heads.chkSynthStepLiterals (S := S) (h := h) (F := F),
  Step.Heads.chkSynthStepD (S := S) (h := h) (F := F),
  Step.Heads.chkSynthStepD1 (S := S) (h := h) (F := F),
  Step.Heads.chkSynthStepDLiterals (S := S) (h := h) (F := F),
  Step.Heads.chkSynthStepRed (S := S) (h := h) (F := F),
  Step.Heads.chkSynthStepHeads (S := S) (h := h) (F := F),
  Step.Heads.chkUnfoldJ (S := S) (h := h) (F := F),
  Step.Heads.chkTransL (S := S) (h := h) (F := F),
  Step.Heads.chkTransR (S := S) (h := h) (F := F),
  Step.Heads.chkChain (S := S) (h := h) (F := F), Step.Heads.chkTail (S := S) (h := h) (F := F),
  Step.Heads.chkTailD (S := S) (h := h) (F := F),
  Step.Heads.chkTailAt (S := S) (h := h) (F := F),
  Step.Heads.chkCheckRes (S := S) (h := h) (F := F),
  Step.Heads.chkCheck (S := S) (h := h) (F := F),
  Step.Heads.thStepAppBeta (S := S) (h := h) (F := F),
  Step.Heads.thStepAppEq (S := S) (h := h) (F := F),
  Step.Heads.thStepAppArith (S := S) (h := h) (F := F),
  Step.Heads.thStepAppFn (S := S) (h := h) (F := F),
  Step.Heads.kStepAppFn (S := S) (h := h) (F := F),
  Step.Heads.thStepAppMajor (S := S) (h := h) (F := F),
  Step.Heads.thMajorCtor (S := S) (h := h) (F := F),
  Step.Heads.kMajorCtor (S := S) (h := h) (F := F),
  Step.Heads.kMajorCtor2 (S := S) (h := h) (F := F),
  Step.Heads.thStepConstEq (S := S) (h := h) (F := F),
  Step.Heads.thStepConstDelta (S := S) (h := h) (F := F),
  Step.Heads.kStepLet1 (S := S) (h := h) (F := F),
  Step.Heads.kStepLet2 (S := S) (h := h) (F := F),
  Step.Heads.thStepProj (S := S) (h := h) (F := F),
  Step.Heads.kStepProj (S := S) (h := h) (F := F), Step.Heads.kWhnf1 (S := S) (h := h) (F := F),
  Step.Heads.kWhnf2 (S := S) (h := h) (F := F), Step.Heads.kSsL (S := S) (h := h) (F := F),
  Step.Heads.thSsR (S := S) (h := h) (F := F), Step.Heads.kSsR (S := S) (h := h) (F := F),
  Step.Heads.thSsIrrel (S := S) (h := h) (F := F),
  Step.Heads.thSsHeads (S := S) (h := h) (F := F),
  Step.Heads.thUnfold (S := S) (h := h) (F := F), Step.Heads.thSsEta (S := S) (h := h) (F := F),
  Step.Heads.thSsEtaStruct (S := S) (h := h) (F := F),
  Step.Heads.kUnfoldL (S := S) (h := h) (F := F),
  Step.Heads.thUnfoldR (S := S) (h := h) (F := F),
  Step.Heads.kUnfoldR (S := S) (h := h) (F := F), Step.Heads.kTransL (S := S) (h := h) (F := F),
  Step.Heads.kTransR (S := S) (h := h) (F := F), Step.Heads.kCheckRes (S := S) (h := h) (F := F),
  Step.chkStepJ, Step.chkStepJAppNu, Step.chkStepJMajor, Step.chkStepJConstNu,
  Step.chkStepJDelta, Step.chkStepJLet, Step.chkStepJBvar, Step.chkStepJLit, Step.chkWhnfStep,
  Step.chkWhnfStepRed, Step.chkSynthStep, Step.chkSynthStep1, Step.chkSynthStepLiterals,
  Step.chkSynthStepD, Step.chkSynthStepD1, Step.chkSynthStepDLiterals, Step.chkSynthStepRed,
  Step.chkSynthStepHeads,
  Step.chkUnfoldJ, Step.chkTransL, Step.chkTransR, Step.chkChain, Step.chkTail, Step.chkTailD,
  Step.chkTailAt, Step.chkCheckRes,
  Step.chkCheck, Step.thStepAppBeta, Step.thStepAppEq, Step.thStepAppArith, Step.thStepAppFn,
  Step.kStepAppFn, Step.thStepAppMajor, Step.thMajorCtor, Step.kMajorCtor, Step.kMajorCtor2,
  Step.thStepConstEq, Step.thStepConstDelta, Step.kStepLet1, Step.kStepLet2, Step.thStepProj,
  Step.kStepProj, Step.kWhnf1, Step.kWhnf2, Step.kSsL, Step.thSsR, Step.kSsR, Step.thSsIrrel,
  Step.thSsHeads, Step.thUnfold, Step.thSsEta, Step.thSsEtaStruct, Step.kUnfoldL, Step.thUnfoldR,
  Step.kUnfoldR, Step.kTransL, Step.kTransR, Step.kCheckRes] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host} {F : KernelModule.Heads}

theorem «ARITHARG-1-T» [Answers.Heads S h F] [Head.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "ARITHARG-1-T") := by
  row_intro; answers_heads; head_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «STEPJ-APP» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-APP") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepJ_app]

theorem «STEPJ-APP-NU-F» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-APP-NU-F") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «STEPJ-APP-NU-T» [Head.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-APP-NU-T") := by
  row_intro; head_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «TH-STEP-APP-BETA» [Answers.Heads S h F] [Head.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-STEP-APP-BETA") := by
  row_intro; answers_heads; head_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepAppBeta]

theorem «TH-STEP-APP-EQ» [Answers.Heads S h F] [Rewrite.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-STEP-APP-EQ") := by
  row_intro; answers_heads; rewrite_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepAppEq]

theorem «TH-STEP-APP-ARITH» [Answers.Heads S h F] [Head.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-STEP-APP-ARITH") := by
  row_intro; answers_heads; head_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepAppArith]

theorem «TH-STEP-APP-FN» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-STEP-APP-FN") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepAppFn]

theorem «K-STEP-APP-FN» [Answers.Heads S h F] [Conv.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-STEP-APP-FN") := by
  row_intro; answers_heads; conv_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepFnK]

theorem «TH-STEP-APP-MAJOR» [Answers.Heads S h F] [Rewrite.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-STEP-APP-MAJOR") := by
  row_intro; answers_heads; rewrite_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «STEPJ-MAJOR-NONE» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-MAJOR-NONE") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepJMajor]

theorem «STEPJ-MAJOR-SOME» [Answers.Heads S h F] [Head.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-MAJOR-SOME") := by
  row_intro; answers_heads; head_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepJMajor]

theorem «TH-MAJOR-CTOR» [Answers.Heads S h F] [Rewrite.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-MAJOR-CTOR") := by
  row_intro; answers_heads; rewrite_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «K-MAJOR-CTOR» [Answers.Heads S h F] [Conv.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-MAJOR-CTOR") := by
  row_intro; answers_heads; conv_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.majorCtorK]

theorem «K-MAJOR-CTOR-2» [Answers.Heads S h F] [Conv.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-MAJOR-CTOR-2") := by
  row_intro; answers_heads; conv_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «STEPJ-CONST» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-CONST") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Check.stepJ]

theorem «STEPJ-CONST-NU-F» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-CONST-NU-F") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «STEPJ-CONST-NU-T» [Head.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-CONST-NU-T") := by
  row_intro; head_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «TH-STEP-CONST-EQ» [Answers.Heads S h F] [Rewrite.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-STEP-CONST-EQ") := by
  row_intro; answers_heads; rewrite_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «TH-STEP-CONST-DELTA» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-STEP-CONST-DELTA") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «STEPJ-DELTA-T» [Answers.Heads S h F] [Head.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-DELTA-T") := by
  row_intro; answers_heads; head_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «STEPJ-DELTA-F» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-DELTA-F") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «STEPJ-LET» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-LET") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepJ_letE]

theorem «STEPJ-LET-F» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-LET-F") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «STEPJ-LET-T» [Answers.Heads S h F] [Conv.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-LET-T") := by
  row_intro; answers_heads; conv_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepLet]

theorem «K-STEP-LET-1» [Answers.Heads S h F] [Conv.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-STEP-LET-1") := by
  row_intro; answers_heads; conv_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «K-STEP-LET-2» [Answers.Heads S h F] [Conv.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-STEP-LET-2") := by
  row_intro; answers_heads; conv_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «STEPJ-BVAR» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-BVAR") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Check.stepJ]

theorem «STEPJ-BVAR-T» [Term.Heads S h] [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-BVAR-T") := by
  row_intro; term_heads; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «STEPJ-BVAR-F» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-BVAR-F") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «STEPJ-NAT» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-NAT") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepJ_lit]

theorem «STEPJ-STR» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-STR") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepJ_lit]

theorem «STEPJ-LIT-F» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-LIT-F") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepLit, Step.stepLitT]

theorem «STEPJ-LIT-NAT» [Answers.Heads S h F] [Cong.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-LIT-NAT") := by
  row_intro; answers_heads; cong_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepLit, Step.stepLitT, (Answers.natCtorOf_eq _).symm]

theorem «STEPJ-LIT-STR» [Answers.Heads S h F] [Cong.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-LIT-STR") := by
  row_intro; answers_heads; cong_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.stepLit, Step.stepLitT, Consts.strLitToConstructor_eq]

theorem «STEPJ-PROJ» [Answers.Heads S h F] [Proj.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-PROJ") := by
  row_intro; answers_heads; proj_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Check.stepJ]

theorem «TH-STEP-PROJ» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-STEP-PROJ") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «K-STEP-PROJ» [Answers.Heads S h F] [Proj.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-STEP-PROJ") := by
  row_intro; answers_heads; proj_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «STEPJ-SORT» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-SORT") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Check.stepJ]

theorem «STEPJ-LAM» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-LAM") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Check.stepJ]

theorem «STEPJ-PI» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "STEPJ-PI") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Check.stepJ]

theorem «TRANSL» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TRANSL") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Check.transL]

theorem «K-TRANSL» [Answers.Heads S h F] [Conv.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-TRANSL") := by
  row_intro; answers_heads; conv_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «TRANSR» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TRANSR") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Check.transR]

theorem «K-TRANSR» [Answers.Heads S h F] [Conv.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-TRANSR") := by
  row_intro; answers_heads; conv_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «UNFOLDJ» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "UNFOLDJ") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Check.unfoldJ]

theorem «K-UNFOLD-L» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-UNFOLD-L") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «TH-UNFOLD-R» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-UNFOLD-R") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «K-UNFOLD-R» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-UNFOLD-R") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «SYNTHSTEP» [Term.Heads S h] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SYNTHSTEP") := by
  row_intro; term_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.synthStep_eq]

theorem «SYNTHSTEP-1-SAME» [Cong.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SYNTHSTEP-1-SAME") := by
  row_intro; cong_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.synthStep1]

theorem «SYNTHSTEP-1-DIFF» [Prim.Heads S] [Term.Heads S h] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SYNTHSTEP-1-DIFF") := by
  row_intro; prim_heads; term_heads; step_heads
  kclose [Step.synthStep1]

theorem «SYNTHSTEP-LITERALS» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SYNTHSTEP-LITERALS") := by
  row_intro; step_heads
  kclose [Step.synthLiterals]

theorem «SYNTHSTEP-REDUCE» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SYNTHSTEP-REDUCE") := by
  row_intro; step_heads
  kclose [Step.synthLiterals]

theorem «SYNTHSTEPD» [Term.Heads S h] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SYNTHSTEPD") := by
  row_intro; term_heads; step_heads
  kclose [Step.synthStepAt_eq]

theorem «SYNTHSTEPD-1-SAME» [Cong.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SYNTHSTEPD-1-SAME") := by
  row_intro; cong_heads; step_heads
  kclose [Step.synthStep1]

theorem «SYNTHSTEPD-1-DIFF» [Prim.Heads S] [Term.Heads S h] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SYNTHSTEPD-1-DIFF") := by
  row_intro; prim_heads; term_heads; step_heads
  kclose [Step.synthStep1]

theorem «SYNTHSTEPD-LITERALS» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SYNTHSTEPD-LITERALS") := by
  row_intro; step_heads
  kclose [Step.synthLiterals]

theorem «SYNTHSTEPD-REDUCE» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SYNTHSTEPD-REDUCE") := by
  row_intro; step_heads
  kclose [Step.synthLiterals]

theorem «SYNTHSTEP-RED» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SYNTHSTEP-RED") := by
  row_intro; answers_heads; step_heads
  kclose [Step.synthDiff, Res.bindElse]

theorem «TAILAT-T» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TAILAT-T") := by
  row_intro; step_heads
  kclose [Step.tailK]

theorem «TAILAT-F» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TAILAT-F") := by
  row_intro; step_heads
  kclose []

theorem «K-SS-L» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-SS-L") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «TH-SS-R» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-SS-R") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.synthR]

theorem «K-SS-R» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-SS-R") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «TH-SS-HEADS» [Term.Heads S h] [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-SS-HEADS") := by
  row_intro; term_heads; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.synthHeads]

theorem «SYNTHSTEP-HEADS-DIFFER» [Answers.Heads S h F] [Cong.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SYNTHSTEP-HEADS-DIFFER") := by
  row_intro; answers_heads; cong_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.synthHeads1]

theorem «SYNTHSTEP-HEADS-AGREE» [Answers.Heads S h F] [Cong.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SYNTHSTEP-HEADS-AGREE") := by
  row_intro; answers_heads; cong_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.synthHeads1]

theorem «TH-UNFOLD» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-UNFOLD") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «WHNF-SORT» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "WHNF-SORT") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.whnfStep_eq]

theorem «WHNF-PI» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "WHNF-PI") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.whnfStep_eq]

theorem «WHNF-BVAR» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "WHNF-BVAR") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.whnfStep_eq]

theorem «WHNF-CONST» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "WHNF-CONST") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.whnfStep_eq]

theorem «WHNF-APP» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "WHNF-APP") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.whnfStep_eq]

theorem «WHNF-LAM» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "WHNF-LAM") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.whnfStep_eq]

theorem «WHNF-LET» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "WHNF-LET") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.whnfStep_eq]

theorem «WHNF-NAT» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "WHNF-NAT") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.whnfStep_eq]

theorem «WHNF-STR» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "WHNF-STR") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.whnfStep_eq]

theorem «WHNF-PROJ» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "WHNF-PROJ") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.whnfStep_eq]

theorem «WHNF-RED» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "WHNF-RED") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.whnfRed]

theorem «K-WHNF-1» [Answers.Heads S h F] [Conv.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-WHNF-1") := by
  row_intro; answers_heads; conv_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «K-WHNF-2» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-WHNF-2") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «SUCCARGJ-3-STEP» [Answers.Heads S h F] [Head.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "SUCCARGJ-3-STEP") := by
  row_intro; answers_heads; head_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Head.succArgLit, Head.succArgLit_of_tag]

theorem «CHAIN-SYNTH» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "CHAIN-SYNTH") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.runChain_eq, Check.step, Check.stepAt, Step.tailAtK]

theorem «CHAIN-WHNF» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "CHAIN-WHNF") := by
  row_intro; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Step.runChain_eq, Check.step, Check.stepAt, Step.tailK, Step.tailAtK]

theorem «CHECKRES» [Answers.Heads S h F] [Conv.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "CHECKRES") := by
  row_intro; answers_heads; conv_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Check.checkRes, Conv.runK]

theorem «K-CHECKRES» [Answers.Heads S h F] [Conv.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CHECKRES") := by
  row_intro; answers_heads; conv_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE]

theorem «CHECK» [Answers.Heads S h F] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "CHECK") := by
  row_intro; answers_heads; step_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, NatLitArith.natE,
    NatLitArith.litE, Check.check]

end Rows

end Mettapedia.Languages.Lean.KernelModule
