module

public import Mettapedia.Languages.Lean.KernelModule.DeclData

/-!
# The search's answers and the values that stand for functions

The checker's search answers with a result, a refusal or the end of the fuel (`Check.Res`). The
module writes each function the specification passes to `Res.bind`, `Res.map`, `Res.orElse`,
`Res.bindElse` or `&&` as a value built by a former of its own (a continuation, a function, a
thunk, a guard), and applies it by a head (`kont.ap`, `fn.ap`, `thunk.force`, `bthunk.force`,
`guard.ap`).

A former is specified like a head, in a second table `F`: the specification of a former, at the
arguments it was built from followed by those it is applied to, says what the application answers
(`apF`). Each family specifies the formers it builds; here are the heads that apply them, the
combinators of answers, and the formers of plain functions.

The combinators of answers are generic in the type of a result, so they are specified on the
module's values: a result goes on to the continuation, a refusal and the end of the fuel stay
(`resBind`). Where an answer is read, the closer splits on it (`resCases`). The heads on answers
that build no continuation are specified at every reading of results (`resIsOk`, `resToOpt`, ...).
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Answers

/-- A former's specification at a value it built: the specification of the former heading `v`, at
the arguments of `v` followed by `xs`. -/
def apF (F : KernelModule.Heads) : KVal → List KVal → KVal → Prop
  | .atom c, xs, w => F c xs w
  | .app v a, xs, w => apF F v (a :: xs) w

/-- `natLitToConstructor`, with the names of `Nat.zero` and `Nat.succ` given. -/
def natCtorOf (nZ nS : Name) : Nat → Expr
  | 0 => .const nZ []
  | k + 1 => .app (.const nS []) (.lit (.natVal k))

/-- `Res.bind`: a result goes on to the continuation; a refusal and the end of the fuel stay. -/
def resBind (F : KernelModule.Heads) : HeadSpec
  | [r, k], w =>
    (∀ x, r = .app (.atom "res.ok") x → apF F k [x] w) ∧
      (r = .atom "res.no" → w = .atom "res.no") ∧ (r = .atom "res.out" → w = .atom "res.out")
  | _, _ => False

/-- `Res.map`: a result is the function's value at it; a refusal and the end of the fuel stay. -/
def resMap (F : KernelModule.Heads) : HeadSpec
  | [r, f], w =>
    (∀ x, r = .app (.atom "res.ok") x → ∃ y, w = .app (.atom "res.ok") y ∧ apF F f [x] y) ∧
      (r = .atom "res.no" → w = .atom "res.no") ∧ (r = .atom "res.out" → w = .atom "res.out")
  | _, _ => False

/-- `Res.orElse`: a refusal goes on to the alternative; a result and the end of the fuel stay. -/
def resOrElse (F : KernelModule.Heads) : HeadSpec
  | [r, t], w =>
    (∀ x, r = .app (.atom "res.ok") x → w = .app (.atom "res.ok") x) ∧
      (r = .atom "res.no" → apF F t [] w) ∧ (r = .atom "res.out" → w = .atom "res.out")
  | _, _ => False

/-- `Res.bindElse`: a result goes on to the continuation, a refusal to the alternative; the end of
the fuel stays. -/
def resBindElse (F : KernelModule.Heads) : HeadSpec
  | [r, k, t], w =>
    (∀ x, r = .app (.atom "res.ok") x → apF F k [x] w) ∧
      (r = .atom "res.no" → apF F t [] w) ∧ (r = .atom "res.out" → w = .atom "res.out")
  | _, _ => False

/-- `Res.ofOption`, at every reading of values. -/
def resOfOpt : HeadSpec
  | [o], w =>
    ∀ (α : Type) (rd : KVal → Option α) O, Read.opt rd o = some O →
      Read.res rd w = some (Res.ofOption O)
  | _, _ => False

def resGuard : HeadSpec
  | [b], w => ∀ B, Read.bool b = some B → Read.res Read.unit w = some (Res.guard B)
  | _, _ => False

/-- `Res.isOk`, at every reading of results. -/
def resIsOk : HeadSpec
  | [r], w =>
    ∀ (α : Type) (rd : KVal → Option α) R, Read.res rd r = some R → Read.bool w = some R.isOk
  | _, _ => False

/-- `Res.toOption`, at every reading of results. -/
def resToOpt : HeadSpec
  | [r], w =>
    ∀ (α : Type) (rd : KVal → Option α) R, Read.res rd r = some R →
      Read.opt rd w = some R.toOption
  | _, _ => False

/-- `Res.outOrNo`, at every reading of the answer and every type of the new answer. -/
def resOutOrNo : HeadSpec
  | [r], w =>
    ∀ (α : Type) (rd : KVal → Option α) R, Read.res rd r = some R →
      ∀ (β : Type) (rd' : KVal → Option β), Read.res rd' w = some (R.outOrNo : Res β)
  | _, _ => False

/-- `&&` with a second operand computed only after `true`. -/
def boolAndThen (F : KernelModule.Heads) : HeadSpec
  | [b, t], w =>
    ∀ B, Read.bool b = some B → (B = false → w = .atom "bool.f") ∧ (B = true → apF F t [] w)
  | _, _ => False

/-- A continuation applied to a result. -/
def kontAp (F : KernelModule.Heads) : HeadSpec
  | [k, x], w => apF F k [x] w
  | _, _ => False

/-- A function applied to a value. -/
def fnAp (F : KernelModule.Heads) : HeadSpec
  | [f, x], w => apF F f [x] w
  | _, _ => False

/-- A delayed answer, computed. -/
def thunkForce (F : KernelModule.Heads) : HeadSpec
  | [t], w => apF F t [] w
  | _, _ => False

/-- A delayed decision, computed. -/
def bthunkForce (F : KernelModule.Heads) : HeadSpec
  | [t], w => apF F t [] w
  | _, _ => False

/-- A guard applied to a position, a domain and a body. -/
def guardAp (F : KernelModule.Heads) : HeadSpec
  | [gd, j, dom, body], w => apF F gd [j, dom, body] w
  | _, _ => False

/-- The alternative that refuses. -/
def thNo : HeadSpec
  | [], w => w = .atom "res.no"
  | _, _ => False

/-- The alternative that answers with a value. -/
def thOk : HeadSpec
  | [x], w => w = .app (.atom "res.ok") x
  | _, _ => False

/-- `fun _ => ()`. -/
def fnUnit : HeadSpec
  | [_], w => Read.unit w = some ()
  | _, _ => False

/-- `fun _ => c`. -/
def fnConst : HeadSpec
  | [c, _], w => w = c
  | _, _ => False

/-- `fun _ => b.inst a`. -/
def fnInstBody (h : Host) : HeadSpec
  | [b, a, _], w =>
    ∀ B A, Read.expr h b = some B → Read.expr h a = some A → Read.expr h w = some (B.inst A)
  | _, _ => False

/-- `(·.inst v)`. -/
def fnInstBy (h : Host) : HeadSpec
  | [v, b], w =>
    ∀ V B, Read.expr h v = some V → Read.expr h b = some B → Read.expr h w = some (B.inst V)
  | _, _ => False

/-- `.forallE a`. -/
def fnPi (h : Host) : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.expr h a = some A → Read.expr h b = some B → Read.expr h w = some (.forallE A B)
  | _, _ => False

/-- `fun v => .sort (.imax u v)`. -/
def fnImaxSort (h : Host) : HeadSpec
  | [u, v], w =>
    ∀ U V, Read.level u = some U → Read.level v = some V → Read.expr h w = some (.sort (.imax U V))
  | _, _ => False

/-- `fun _ => (b.inst a, bt.inst a)`. -/
def fnReduct (h : Host) : HeadSpec
  | [b, a, bt, _], w =>
    ∀ B A BT, Read.expr h b = some B → Read.expr h a = some A → Read.expr h bt = some BT →
      Read.pair (Read.expr h) (Read.expr h) w = some (B.inst A, BT.inst A)
  | _, _ => False

/-- `fun R => (.app f a, R)`. -/
def fnAppPair (h : Host) : HeadSpec
  | [f, a, r], w =>
    ∀ Fn A R, Read.expr h f = some Fn → Read.expr h a = some A → Read.expr h r = some R →
      Read.pair (Read.expr h) (Read.expr h) w = some ((.app Fn A, R))
  | _, _ => False

/-- `fun T => (.proj tn i w, T)`. -/
def fnProjPair (h : Host) : HeadSpec
  | [tn, i, s, t], w =>
    ∀ TN I W T, Read.name h tn = some TN → Read.nat i = some I → Read.expr h s = some W →
      Read.expr h t = some T → Read.pair (Read.expr h) (Read.expr h) w = some ((.proj TN I W, T))
  | _, _ => False

/-- `fun l => (a, b, l)`. -/
def fnTriple (h : Host) : HeadSpec
  | [a, b, l], w =>
    ∀ A B L, Read.expr h a = some A → Read.expr h b = some B → Read.level l = some L →
      Read.triple (Read.expr h) (Read.expr h) Read.level w = some ((A, B, L))
  | _, _ => False

/-- `fun w => (r :: w.1, a :: w.2.1, b :: w.2.2.1, l :: w.2.2.2)`. -/
def fnWalkCons (h : Host) : HeadSpec
  | [r, a, b, l, q], w =>
    ∀ R A B L Q, Read.expr h r = some R → Read.expr h a = some A → Read.expr h b = some B →
      Read.level l = some L → Read.quad (Read.exprs h) (Read.exprs h) (Read.exprs h) Read.levels q =
        some Q →
      Read.quad (Read.exprs h) (Read.exprs h) (Read.exprs h) Read.levels w =
        some (R :: Q.1, A :: Q.2.1, B :: Q.2.2.1, L :: Q.2.2.2)
  | _, _ => False

/-- The type of a literal, from the names that came with its check, its type's first. -/
def fnLitTy (h : Host) : HeadSpec
  | [ns], w => ∀ N _Ns, Read.names h ns = some (N :: _Ns) → Read.expr h w = some (.const N [])
  | _, _ => False

/-- A natural-number literal at its type, from the names that came with its check. -/
def fnNatLitPair (h : Host) : HeadSpec
  | [n, ns], w =>
    ∀ N, Read.num n = some N → ∀ nN _Ns, Read.names h ns = some (nN :: _Ns) →
      Read.pair (Read.expr h) (Read.expr h) w = some (.lit (.natVal N), .const nN [])
  | _, _ => False

/-- A natural-number literal's constructor form at its type, from the names of `Nat`,
`Nat.zero` and `Nat.succ` that came with its check. -/
def fnNatCtor (h : Host) : HeadSpec
  | [n, ns], w =>
    ∀ N, Read.num n = some N → ∀ nN nZ nS _Ns,
      Read.names h ns = some (nN :: nZ :: nS :: _Ns) →
      Read.pair (Read.expr h) (Read.expr h) w = some (natCtorOf nZ nS N, .const nN [])
  | _, _ => False

/-- A string literal's constructor form at its type, from the names that came with its check. -/
def fnStrCtor (h : Host) : HeadSpec
  | [t, ns], w =>
    ∀ nS nOL nC nCO _nL nLN nLC _Ns,
      Read.names h ns = some (nS :: nOL :: nC :: nCO :: _nL :: nLN :: nLC :: _Ns) →
      ∀ T, Read.text h t = some T →
      Read.pair (Read.expr h) (Read.expr h) w =
        some (.app (.const nOL []) (Consts.charsWith nC nCO nLN nLC (T.toList.map Char.toNat)),
          .const nS [])
  | _, _ => False

theorem natCtorOf_eq (n : Nat) : natCtorOf natZeroName natSuccName n = natLitToConstructor n := by
  cases n <;> rfl

theorem natCtorOf_of_pos {nZ nS : Name} {n : Nat} (hn : 0 < n) :
    natCtorOf nZ nS n = .app (.const nS []) (.lit (.natVal (n - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rfl

/-- The heads of `Answers` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) (F : KernelModule.Heads) : Prop where
  resBind : S "res.bind" = Answers.resBind F
  resMap : S "res.map" = Answers.resMap F
  resOrElse : S "res.orElse" = Answers.resOrElse F
  resBindElse : S "res.bindElse" = Answers.resBindElse F
  resOfOpt : S "res.ofOpt" = Answers.resOfOpt
  resGuard : S "res.guard" = Answers.resGuard
  resIsOk : S "res.isOk" = Answers.resIsOk
  resToOpt : S "res.toOpt" = Answers.resToOpt
  resOutOrNo : S "res.outOrNo" = Answers.resOutOrNo
  boolAndThen : S "bool.andThen" = Answers.boolAndThen F
  kontAp : S "kont.ap" = Answers.kontAp F
  fnAp : S "fn.ap" = Answers.fnAp F
  thunkForce : S "thunk.force" = Answers.thunkForce F
  bthunkForce : S "bthunk.force" = Answers.bthunkForce F
  guardAp : S "guard.ap" = Answers.guardAp F
  thNo : F "th.no" = Answers.thNo
  thOk : F "th.ok" = Answers.thOk
  fnUnit : F "fn.unit" = Answers.fnUnit
  fnConst : F "fn.const" = Answers.fnConst
  fnInstBody : F "fn.instBody" = Answers.fnInstBody h
  fnInstBy : F "fn.instBy" = Answers.fnInstBy h
  fnPi : F "fn.pi" = Answers.fnPi h
  fnImaxSort : F "fn.imaxSort" = Answers.fnImaxSort h
  fnReduct : F "fn.reduct" = Answers.fnReduct h
  fnAppPair : F "fn.appPair" = Answers.fnAppPair h
  fnProjPair : F "fn.projPair" = Answers.fnProjPair h
  fnTriple : F "fn.triple" = Answers.fnTriple h
  fnWalkCons : F "fn.walkCons" = Answers.fnWalkCons h
  fnLitTy : F "fn.litTy" = Answers.fnLitTy h
  fnNatLitPair : F "fn.natLitPair" = Answers.fnNatLitPair h
  fnNatCtor : F "fn.natCtor" = Answers.fnNatCtor h
  fnStrCtor : F "fn.strCtor" = Answers.fnStrCtor h

end Answers

set_option hygiene false in
/-- Rewrite the heads of `Answers` to their specifications, and unfold those. -/
macro "answers_heads" : tactic => `(tactic| try simp only [
  Answers.Heads.resBind (S := S) (h := h) (F := F),
  Answers.Heads.resMap (S := S) (h := h) (F := F),
  Answers.Heads.resOrElse (S := S) (h := h) (F := F),
  Answers.Heads.resBindElse (S := S) (h := h) (F := F),
  Answers.Heads.resOfOpt (S := S) (h := h) (F := F),
  Answers.Heads.resGuard (S := S) (h := h) (F := F),
  Answers.Heads.resIsOk (S := S) (h := h) (F := F),
  Answers.Heads.resToOpt (S := S) (h := h) (F := F),
  Answers.Heads.resOutOrNo (S := S) (h := h) (F := F),
  Answers.Heads.boolAndThen (S := S) (h := h) (F := F),
  Answers.Heads.kontAp (S := S) (h := h) (F := F), Answers.Heads.fnAp (S := S) (h := h) (F := F),
  Answers.Heads.thunkForce (S := S) (h := h) (F := F),
  Answers.Heads.bthunkForce (S := S) (h := h) (F := F),
  Answers.Heads.guardAp (S := S) (h := h) (F := F),
  Answers.Heads.thNo (S := S) (h := h) (F := F), Answers.Heads.thOk (S := S) (h := h) (F := F),
  Answers.Heads.fnUnit (S := S) (h := h) (F := F),
  Answers.Heads.fnConst (S := S) (h := h) (F := F),
  Answers.Heads.fnInstBody (S := S) (h := h) (F := F),
  Answers.Heads.fnInstBy (S := S) (h := h) (F := F),
  Answers.Heads.fnPi (S := S) (h := h) (F := F),
  Answers.Heads.fnImaxSort (S := S) (h := h) (F := F),
  Answers.Heads.fnReduct (S := S) (h := h) (F := F),
  Answers.Heads.fnAppPair (S := S) (h := h) (F := F),
  Answers.Heads.fnProjPair (S := S) (h := h) (F := F),
  Answers.Heads.fnTriple (S := S) (h := h) (F := F),
  Answers.Heads.fnWalkCons (S := S) (h := h) (F := F),
  Answers.Heads.fnLitTy (S := S) (h := h) (F := F),
  Answers.Heads.fnNatLitPair (S := S) (h := h) (F := F),
  Answers.Heads.fnNatCtor (S := S) (h := h) (F := F),
  Answers.Heads.fnStrCtor (S := S) (h := h) (F := F), Answers.resBind, Answers.resMap,
  Answers.resOrElse, Answers.resBindElse, Answers.resOfOpt, Answers.resGuard, Answers.resIsOk,
  Answers.resToOpt, Answers.resOutOrNo, Answers.boolAndThen, Answers.kontAp, Answers.fnAp,
  Answers.thunkForce, Answers.bthunkForce, Answers.guardAp, Answers.thNo, Answers.thOk,
  Answers.fnUnit, Answers.fnConst, Answers.fnInstBody, Answers.fnInstBy, Answers.fnPi,
  Answers.fnImaxSort, Answers.fnReduct, Answers.fnAppPair, Answers.fnProjPair, Answers.fnTriple,
  Answers.fnWalkCons, Answers.fnLitTy, Answers.fnNatLitPair, Answers.fnNatCtor,
  Answers.fnStrCtor, Answers.apF] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host} {F : KernelModule.Heads}

theorem «RES-BIND-OK» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-BIND-OK") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-BIND-NO» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-BIND-NO") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-BIND-OUT» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-BIND-OUT") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-MAP-OK» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-MAP-OK") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-MAP-NO» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-MAP-NO") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-MAP-OUT» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-MAP-OUT") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-ORELSE-OK» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-ORELSE-OK") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-ORELSE-NO» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-ORELSE-NO") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-ORELSE-OUT» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-ORELSE-OUT") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-BINDELSE-OK» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-BINDELSE-OK") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-BINDELSE-NO» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-BINDELSE-NO") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-BINDELSE-OUT» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-BINDELSE-OUT") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-OFOPT-NONE» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-OFOPT-NONE") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-OFOPT-SOME» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-OFOPT-SOME") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-GUARD-T» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-GUARD-T") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-GUARD-F» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-GUARD-F") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-ISOK-OK» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-ISOK-OK") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-ISOK-NO» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-ISOK-NO") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-ISOK-OUT» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-ISOK-OUT") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-TOOPT-OK» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-TOOPT-OK") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-TOOPT-NO» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-TOOPT-NO") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-TOOPT-OUT» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-TOOPT-OUT") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-OUTORNO-OK» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-OUTORNO-OK") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-OUTORNO-NO» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-OUTORNO-NO") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «RES-OUTORNO-OUT» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "RES-OUTORNO-OUT") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «BOOL-ANDTHEN-F» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "BOOL-ANDTHEN-F") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «BOOL-ANDTHEN-T» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "BOOL-ANDTHEN-T") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard]

theorem «FN-UNIT» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-UNIT") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-CONST» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-CONST") := by
  row_intro; answers_heads

theorem «FN-INST-BODY» [Term.Heads S h] [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-INST-BODY") := by
  row_intro; term_heads; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-INST-BY» [Term.Heads S h] [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-INST-BY") := by
  row_intro; term_heads; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-PI» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-PI") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-IMAX» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-IMAX") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-REDUCT» [Term.Heads S h] [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-REDUCT") := by
  row_intro; term_heads; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-APP-PAIR» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-APP-PAIR") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-PROJ-PAIR» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-PROJ-PAIR") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-TRIPLE» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-TRIPLE") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-WALK-CONS» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-WALK-CONS") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-LITTY» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-LITTY") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-NATLITPAIR» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-NATLITPAIR") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-NATCTOR-ZERO» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-NATCTOR-ZERO") := by
  row_intro; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-NATCTOR-POS» [Data.Heads S] [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-NATCTOR-POS") := by
  row_intro; data_heads; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «FN-STRCTOR» [Consts.Heads S h] [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "FN-STRCTOR") := by
  row_intro; consts_heads; answers_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.toOption, Res.isOk, Res.outOrNo, Res.guard,
    Answers.natCtorOf, Answers.natCtorOf_of_pos]

theorem «TH-NO» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-NO") := by
  row_intro; answers_heads

theorem «TH-OK» [Answers.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-OK") := by
  row_intro; answers_heads

end Rows

end Mettapedia.Languages.Lean.KernelModule
