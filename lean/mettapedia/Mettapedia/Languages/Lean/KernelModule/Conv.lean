module

public import Mettapedia.Languages.Lean.KernelModule.Answers

/-!
# The search, and the judgments its rules share

The checker's search at a setting `K`, with premises nested `Fu` deep, is the specification's
(`runK`, `run`). The heads here are the judgments the rules of the search share: the sort and the
product a type converts to (`toSort`, `toPi`), conversion (`conv`), an argument against a product
(`argJ`, `argStepJ`), `e : T` (`typedAt`), a proposition (`isProp`), a type equal to a product
(`piJ`), the walk along a product type over values (`walk`) with a projection's guard
(`projGuard`), a constant at levels (`constJ`), and congruence along arguments (`spineCong`).
Each computes the specification's function of the same name, with `runK` answering its premises;
each continuation the module builds for them computes what the specification's function does
from that point on.

Where the module splits a match of the specification into a continuation on an answer, the
continuation's specification names that match (`toSortK`, `toPiK`, `constJ1`, ...), and a lemma
relates it to the specification's function (`toSort_of_tag`, `constJ_eq`, ...).

A projection's guard is a value the module builds (`gd.proj`) and applies (`guard.ap`); it is read
as the function it stands for (`Read.guard`, `projGuardOf`).
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Conv

/-- The search at the setting `K`, with premises nested `Fu` deep (`run`). -/
def runK (K : Setting) (Fu : ℕ) : Task → Res Expr :=
  run K.ext K.pg K.E K.eqL K.arithL K.U K.safety Fu

/-- The sort a type converts to, from the answer of its reduction (the end of `toSort`). -/
def toSortK : Res Expr → Res VLevel
  | .ok (.sort u) => .ok u
  | .out => .out
  | _ => .no

/-- The product a type converts to, from the answer of its reduction (the end of `toPi`). -/
def toPiK : Res Expr → Res (Expr × Expr)
  | .ok (.forallE A B) => .ok (A, B)
  | .out => .out
  | _ => .no

/-- The guard of a projection's walk, from what the module builds it with: the setting, the fuel,
the context, the number of parameters and the structure's sort (`projGuard`). -/
def projGuardOf (gd : Setting × ℕ × List LocalDecl × ℕ × VLevel) :
    ℕ → Expr → Expr → Res Unit :=
  projGuard gd.1.pg gd.1.U (runK gd.1 gd.2.1) gd.2.2.1 gd.2.2.2.1 gd.2.2.2.2

/-- A constant's type at levels pointwise equivalent to the second list, once its record allows
it at them. -/
def constJ3 (B : Bool) (T : Expr) (Ls : List VLevel) : Option Expr :=
  if B then some (T.instL Ls) else none

/-- A constant's type at two lists of levels, once its record allows it at the first. -/
def constJ2 (B : Bool) (T : Expr) (Ls Ls' : List VLevel) : Option Expr :=
  if B then constJ3 (levelsEqvB Ls Ls') T Ls else none

/-- A constant's type at two lists of levels, from its record, if any (`constJ`). -/
def constJ1 (U : ℕ) (Sf : DefinitionSafety) (Ls Ls' : List VLevel) : Option ConstInfo →
    Option Expr
  | some ci =>
    constJ2 (decide (constAllowed Sf ci ∧ ci.type.LevelWF ci.uvars ∧ (∀ l ∈ Ls, l.WF U) ∧
      (∀ l ∈ Ls', l.WF U) ∧ Ls.length = ci.uvars)) ci.type Ls Ls'
  | none => none

/-- The search. -/
def chkRun (h : Host) : HeadSpec
  | [k, f, t], w =>
    ∀ K Fu T, Read.kx h k = some K → Read.num f = some Fu → Read.task h t = some T →
      Read.res (Read.expr h) w = some (runK K Fu T)
  | _, _ => False

def chkToSort (h : Host) : HeadSpec
  | [k, f, g, t], w =>
    ∀ K Fu Γ T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T → Read.res Read.level w = some (toSort (runK K Fu) Γ T)
  | _, _ => False

/-- The sort a type converts to, given whether the type is a sort. -/
def chkToSort1 (h : Host) : HeadSpec
  | [b, k, f, g, t], w =>
    ∀ B K Fu Γ T, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h t = some T → B = decide (Term.tag T = 1) →
      Read.res Read.level w = some (toSort (runK K Fu) Γ T)
  | _, _ => False

def chkToSortK (h : Host) : HeadSpec
  | [r], w => ∀ Rs, Read.res (Read.expr h) r = some Rs → Read.res Read.level w = some (toSortK Rs)
  | _, _ => False

def chkToSortKK (h : Host) : HeadSpec
  | [b, x], w =>
    ∀ B X, Read.bool b = some B → Read.expr h x = some X → B = decide (Term.tag X = 1) →
      Read.res Read.level w = some (toSortK (.ok X))
  | _, _ => False

def chkToPi (h : Host) : HeadSpec
  | [k, f, g, t], w =>
    ∀ K Fu Γ T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w = some (toPi (runK K Fu) Γ T)
  | _, _ => False

/-- The product a type converts to, given whether the type is a product. -/
def chkToPi1 (h : Host) : HeadSpec
  | [b, k, f, g, t], w =>
    ∀ B K Fu Γ T, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h t = some T → B = decide (Term.tag T = 5) →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w = some (toPi (runK K Fu) Γ T)
  | _, _ => False

def chkToPiK (h : Host) : HeadSpec
  | [r], w =>
    ∀ Rs, Read.res (Read.expr h) r = some Rs →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w = some (toPiK Rs)
  | _, _ => False

def chkToPiKK (h : Host) : HeadSpec
  | [b, x], w =>
    ∀ B X, Read.bool b = some B → Read.expr h x = some X → B = decide (Term.tag X = 5) →
      Read.res (Read.pair (Read.expr h) (Read.expr h)) w = some (toPiK (.ok X))
  | _, _ => False

def chkConv (h : Host) : HeadSpec
  | [k, f, g, t, t2], w =>
    ∀ K Fu Γ T T2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T → Read.expr h t2 = some T2 →
      Read.res Read.unit w = some (conv (runK K Fu) Γ T T2)
  | _, _ => False

/-- Conversion, given whether the types are the same term. -/
def chkConv1 (h : Host) : HeadSpec
  | [b, k, f, g, t, t2], w =>
    ∀ B K Fu Γ T T2, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h t = some T → Read.expr h t2 = some T2 → B = T.eqB T2 →
      Read.res Read.unit w = some (conv (runK K Fu) Γ T T2)
  | _, _ => False

def chkArgJ (h : Host) : HeadSpec
  | [k, f, g, t, a, a2], w =>
    ∀ K Fu Γ T A A2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T → Read.expr h a = some A → Read.expr h a2 = some A2 →
      Read.res (Read.expr h) w = some (argJ (runK K Fu) Γ T A A2)
  | _, _ => False

def chkTypedAt (h : Host) : HeadSpec
  | [k, f, g, e, t], w =>
    ∀ K Fu Γ E T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h e = some E → Read.expr h t = some T →
      Read.res Read.unit w = some (typedAt (runK K Fu) Γ E T)
  | _, _ => False

def chkIsProp (h : Host) : HeadSpec
  | [k, f, g, p], w =>
    ∀ K Fu Γ P, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h p = some P → Read.res Read.unit w = some (isProp K.U (runK K Fu) Γ P)
  | _, _ => False

def chkPiJ (h : Host) : HeadSpec
  | [k, f, g, t], w =>
    ∀ K Fu Γ T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T →
      Read.res (Read.triple (Read.expr h) (Read.expr h) Read.level) w = some (piJ (runK K Fu) Γ T)
  | _, _ => False

def chkWalk (h : Host) : HeadSpec
  | [k, f, g, gd, j, t, vs], w =>
    ∀ K Fu Γ Gd J T Vs, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.guard h gd = some Gd → Read.nat j = some J → Read.expr h t = some T →
      Read.exprs h vs = some Vs →
      Read.res (Read.quad (Read.exprs h) (Read.exprs h) (Read.exprs h) Read.levels) w =
        some (walk (runK K Fu) Γ (projGuardOf Gd) J T Vs)
  | _, _ => False

def chkProjGuard (h : Host) : HeadSpec
  | [k, f, g, np, sl, j, dom, body], w =>
    ∀ K Fu Γ NP SL J D Bd, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.nat np = some NP → Read.level sl = some SL → Read.nat j = some J →
      Read.expr h dom = some D → Read.expr h body = some Bd →
      Read.res Read.unit w = some (projGuard K.pg K.U (runK K Fu) Γ NP SL J D Bd)
  | _, _ => False

/-- A projection's guard, given whether the position is past the parameters. -/
def chkProjGuard1 (h : Host) : HeadSpec
  | [b, k, f, g, sl, dom, body], w =>
    ∀ B K Fu Γ SL D Bd, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.level sl = some SL → Read.expr h dom = some D →
      Read.expr h body = some Bd →
      Read.res Read.unit w =
        some (if B && !neverPropB K.pg SL &&
          Bd.hasLooseBVar 0 then isProp K.U (runK K Fu) Γ D else .ok ())
  | _, _ => False

def chkProjGuard2 (h : Host) : HeadSpec
  | [b, k, f, g, dom, body], w =>
    ∀ B K Fu Γ D Bd, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h dom = some D → Read.expr h body = some Bd →
      Read.res Read.unit w =
        some (if B && Bd.hasLooseBVar 0 then isProp K.U (runK K Fu) Γ D else .ok ())
  | _, _ => False

def chkProjGuard3 (h : Host) : HeadSpec
  | [b, k, f, g, dom], w =>
    ∀ B K Fu Γ D, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h dom = some D →
      Read.res Read.unit w = some (if B then isProp K.U (runK K Fu) Γ D else .ok ())
  | _, _ => False

def chkConstJ (h : Host) : HeadSpec
  | [k, c, ls, ls2], w =>
    ∀ K C Ls Ls2, Read.kx h k = some K → Read.name h c = some C → Read.levels ls = some Ls →
      Read.levels ls2 = some Ls2 →
      Read.opt (Read.expr h) w = some (constJ K.E K.U K.safety C Ls Ls2)
  | _, _ => False

def chkConstJ1 (h : Host) : HeadSpec
  | [o, u, s, ls, ls2], w =>
    ∀ O U Sf Ls Ls2, Read.opt (Read.ci h) o = some O → Read.nat u = some U →
      Read.safety s = some Sf → Read.levels ls = some Ls → Read.levels ls2 = some Ls2 →
      Read.opt (Read.expr h) w = some (constJ1 U Sf Ls Ls2 O)
  | _, _ => False

def chkConstJ2 (h : Host) : HeadSpec
  | [b, t, ls, ls2], w =>
    ∀ B T Ls Ls2, Read.bool b = some B → Read.expr h t = some T → Read.levels ls = some Ls →
      Read.levels ls2 = some Ls2 → Read.opt (Read.expr h) w = some (constJ2 B T Ls Ls2)
  | _, _ => False

def chkConstJ3 (h : Host) : HeadSpec
  | [b, t, ls], w =>
    ∀ B T Ls, Read.bool b = some B → Read.expr h t = some T → Read.levels ls = some Ls →
      Read.opt (Read.expr h) w = some (constJ3 B T Ls)
  | _, _ => False

def chkSpineCong (h : Host) : HeadSpec
  | [k, f, g, fa, fb, t, xs], w =>
    ∀ K Fu Γ FA FB T Xs, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h fa = some FA → Read.expr h fb = some FB → Read.expr h t = some T →
      Read.exprs h xs = some Xs →
      Read.res (Read.expr h) w = some (spineCong (runK K Fu) Γ FA FB T Xs)
  | _, _ => False

def chkArgStepJ (h : Host) : HeadSpec
  | [k, f, g, t, a, sa], w =>
    ∀ K Fu Γ T A SA, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T → Read.expr h a = some A → Read.expr h sa = some SA →
      Read.res (Read.expr h) w = some (argStepJ (runK K Fu) Γ T A SA)
  | _, _ => False

/-- After the comparison of two types, at its type `S`: `S` converts to a sort. -/
def kConv (h : Host) : HeadSpec
  | [k, f, g, s], w =>
    ∀ K Fu Γ S, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h s = some S →
      Read.res Read.unit w = some ((toSort (runK K Fu) Γ S).map fun _ => ())
  | _, _ => False

/-- After the product of `argJ`. -/
def kArgJ1 (h : Host) : HeadSpec
  | [k, f, g, a, a2, ab], w =>
    ∀ K Fu Γ A A2 AB, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h a2 = some A2 →
      Read.pair (Read.expr h) (Read.expr h) ab = some AB →
      Read.res (Read.expr h) w =
        some ((runK K Fu (.synth Γ A A2)).bind fun A' => (conv (runK K Fu) Γ A' AB.1).map fun _ =>
          AB.2.inst A)
  | _, _ => False

/-- After the arguments' type in `argJ`. -/
def kArgJ2 (h : Host) : HeadSpec
  | [k, f, g, dom, bd, a, ta], w =>
    ∀ K Fu Γ D Bd A TA, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h dom = some D → Read.expr h bd = some Bd → Read.expr h a = some A →
      Read.expr h ta = some TA →
      Read.res (Read.expr h) w = some ((conv (runK K Fu) Γ TA D).map fun _ => Bd.inst A)
  | _, _ => False

/-- After the inferred type in `typedAt`. -/
def kTypedAt (h : Host) : HeadSpec
  | [k, f, g, t, t2], w =>
    ∀ K Fu Γ T T2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T → Read.expr h t2 = some T2 →
      Read.res Read.unit w = some (conv (runK K Fu) Γ T2 T)
  | _, _ => False

/-- After the type's type in `isProp`. -/
def kIsProp1 (h : Host) : HeadSpec
  | [k, f, g, s], w =>
    ∀ K Fu Γ S, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h s = some S →
      Read.res Read.unit w =
        some ((toSort (runK K Fu) Γ S).bind fun u => .guard (decide (u.WF K.U ∧ u ≈ .zero)))
  | _, _ => False

/-- After the sort in `isProp`. -/
def kIsProp2 (h : Host) : HeadSpec
  | [k, l], w =>
    ∀ K L, Read.kx h k = some K → Read.level l = some L →
      Read.res Read.unit w = some (.guard (decide (L.WF K.U ∧ L ≈ .zero)))
  | _, _ => False

/-- After the product in `piJ`. -/
def kPiJ1 (h : Host) : HeadSpec
  | [k, f, g, t, ab], w =>
    ∀ K Fu Γ T AB, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T → Read.pair (Read.expr h) (Read.expr h) ab = some AB →
      Read.res (Read.triple (Read.expr h) (Read.expr h) Read.level) w =
        some ((runK K Fu (.synth Γ T (.forallE AB.1 AB.2))).bind fun S =>
          (toSort (runK K Fu) Γ S).map fun l => (AB.1, AB.2, l))
  | _, _ => False

/-- After the comparison in `piJ`. -/
def kPiJ2 (h : Host) : HeadSpec
  | [k, f, g, a, b, s], w =>
    ∀ K Fu Γ A B S, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h b = some B → Read.expr h s = some S →
      Read.res (Read.triple (Read.expr h) (Read.expr h) Read.level) w =
        some ((toSort (runK K Fu) Γ S).map fun l => (A, B, l))
  | _, _ => False

/-- After the product at a value in `walk`. -/
def kWalk1 (h : Host) : HeadSpec
  | [k, f, g, gd, j, t, v, vs, p], w =>
    ∀ K Fu Γ Gd J T V Vs P, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.guard h gd = some Gd → Read.nat j = some J → Read.expr h t = some T →
      Read.expr h v = some V → Read.exprs h vs = some Vs →
      Read.triple (Read.expr h) (Read.expr h) Read.level p = some P →
      Read.res (Read.quad (Read.exprs h) (Read.exprs h) (Read.exprs h) Read.levels) w =
        some ((projGuardOf Gd J P.1 P.2.1).bind fun _ =>
          (walk (runK K Fu) Γ (projGuardOf Gd) (J + 1) (P.2.1.inst V) Vs).map fun w =>
          (T :: w.1, P.1 :: w.2.1, P.2.1 :: w.2.2.1, P.2.2 :: w.2.2.2))
  | _, _ => False

/-- After the guard in `walk`. -/
def kWalk2 (h : Host) : HeadSpec
  | [k, f, g, gd, j, t, v, vs, a, b, l, x], w =>
    ∀ K Fu Γ Gd J T V Vs A B L _X, Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.guard h gd = some Gd → Read.nat j = some J →
      Read.expr h t = some T → Read.expr h v = some V → Read.exprs h vs = some Vs →
      Read.expr h a = some A → Read.expr h b = some B → Read.level l = some L →
      Read.unit x = some _X →
      Read.res (Read.quad (Read.exprs h) (Read.exprs h) (Read.exprs h) Read.levels) w =
        some ((walk (runK K Fu) Γ (projGuardOf Gd) (J + 1) (B.inst V) Vs).map fun w =>
          (T :: w.1, A :: w.2.1, B :: w.2.2.1, L :: w.2.2.2))
  | _, _ => False

/-- A projection's guard. -/
def gdProj (h : Host) : HeadSpec
  | [k, f, g, np, sl, j, dom, body], w =>
    ∀ K Fu Γ NP SL J D Bd, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.nat np = some NP → Read.level sl = some SL → Read.nat j = some J →
      Read.expr h dom = some D → Read.expr h body = some Bd →
      Read.res Read.unit w = some (projGuard K.pg K.U (runK K Fu) Γ NP SL J D Bd)
  | _, _ => False

/-- After an argument in `spineCong`. -/
def kSpineCong (h : Host) : HeadSpec
  | [k, f, g, fa, fb, a, xs, t], w =>
    ∀ K Fu Γ FA FB A Xs T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h fa = some FA → Read.expr h fb = some FB → Read.expr h a = some A →
      Read.exprs h xs = some Xs → Read.expr h t = some T →
      Read.res (Read.expr h) w = some (spineCong (runK K Fu) Γ (.app FA A) (.app FB A) T Xs)
  | _, _ => False

/-- After the product in `argStepJ`. -/
def kArgStep (h : Host) : HeadSpec
  | [k, f, g, a, sa, ab], w =>
    ∀ K Fu Γ A SA AB, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h sa = some SA →
      Read.pair (Read.expr h) (Read.expr h) ab = some AB →
      Read.res (Read.expr h) w = some ((conv (runK K Fu) Γ SA AB.1).map fun _ => AB.2.inst A)
  | _, _ => False

theorem toSort_of_tag {rec : Task → Res Expr} {Γ : List LocalDecl} {T : Expr}
    (hT : ¬Term.tag T = 1) : toSort rec Γ T = toSortK (rec (.whnfTy Γ T)) := by
  cases T <;> first | exact absurd rfl hT | rfl

theorem toSortK_of_tag {X : Expr} (hX : ¬Term.tag X = 1) : toSortK (.ok X) = .no := by
  cases X <;> first | exact absurd rfl hX | rfl

theorem toPi_of_tag {rec : Task → Res Expr} {Γ : List LocalDecl} {T : Expr}
    (hT : ¬Term.tag T = 5) : toPi rec Γ T = toPiK (rec (.whnfTy Γ T)) := by
  cases T <;> first | exact absurd rfl hT | rfl

theorem toPiK_of_tag {X : Expr} (hX : ¬Term.tag X = 5) : toPiK (.ok X) = .no := by
  cases X <;> first | exact absurd rfl hX | rfl

theorem constJ_eq (E : Env) (U : ℕ) (Sf : DefinitionSafety) (c : Name) (Ls Ls' : List VLevel) :
    constJ E U Sf c Ls Ls' = constJ1 U Sf Ls Ls' (E.lookup c) := by
  unfold constJ constJ1
  cases E.lookup c with
  | none => rfl
  | some ci =>
    simp only [constJ2, constJ3, decide_eq_true_eq]
    by_cases hP : constAllowed Sf ci ∧ ci.type.LevelWF ci.uvars ∧ (∀ l ∈ Ls, l.WF U) ∧
        (∀ l ∈ Ls', l.WF U) ∧ Ls.length = ci.uvars
    · rw [ite_eq_left hP]
      by_cases hL : levelsEqvB Ls Ls' = true
      · rw [ite_eq_left ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2, hL⟩, ite_eq_left hL]
      · rw [ite_eq_right fun h => hL h.2.2.2.2.2, ite_eq_right hL]
    · rw [ite_eq_right fun h => hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, ite_eq_right hP]

/-- The heads of `Conv` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) (F : KernelModule.Heads) : Prop where
  chkRun : S "chk.run" = Conv.chkRun h
  chkToSort : S "chk.toSort" = Conv.chkToSort h
  chkToSort1 : S "chk.toSort.1" = Conv.chkToSort1 h
  chkToSortK : S "chk.toSort.k" = Conv.chkToSortK h
  chkToSortKK : S "chk.toSort.kk" = Conv.chkToSortKK h
  chkToPi : S "chk.toPi" = Conv.chkToPi h
  chkToPi1 : S "chk.toPi.1" = Conv.chkToPi1 h
  chkToPiK : S "chk.toPi.k" = Conv.chkToPiK h
  chkToPiKK : S "chk.toPi.kk" = Conv.chkToPiKK h
  chkConv : S "chk.conv" = Conv.chkConv h
  chkConv1 : S "chk.conv.1" = Conv.chkConv1 h
  chkArgJ : S "chk.argJ" = Conv.chkArgJ h
  chkTypedAt : S "chk.typedAt" = Conv.chkTypedAt h
  chkIsProp : S "chk.isProp" = Conv.chkIsProp h
  chkPiJ : S "chk.piJ" = Conv.chkPiJ h
  chkWalk : S "chk.walk" = Conv.chkWalk h
  chkProjGuard : S "chk.projGuard" = Conv.chkProjGuard h
  chkProjGuard1 : S "chk.projGuard.1" = Conv.chkProjGuard1 h
  chkProjGuard2 : S "chk.projGuard.2" = Conv.chkProjGuard2 h
  chkProjGuard3 : S "chk.projGuard.3" = Conv.chkProjGuard3 h
  chkConstJ : S "chk.constJ" = Conv.chkConstJ h
  chkConstJ1 : S "chk.constJ.1" = Conv.chkConstJ1 h
  chkConstJ2 : S "chk.constJ.2" = Conv.chkConstJ2 h
  chkConstJ3 : S "chk.constJ.3" = Conv.chkConstJ3 h
  chkSpineCong : S "chk.spineCong" = Conv.chkSpineCong h
  chkArgStepJ : S "chk.argStepJ" = Conv.chkArgStepJ h
  kConv : F "k.conv" = Conv.kConv h
  kArgJ1 : F "k.argJ.1" = Conv.kArgJ1 h
  kArgJ2 : F "k.argJ.2" = Conv.kArgJ2 h
  kTypedAt : F "k.typedAt" = Conv.kTypedAt h
  kIsProp1 : F "k.isProp.1" = Conv.kIsProp1 h
  kIsProp2 : F "k.isProp.2" = Conv.kIsProp2 h
  kPiJ1 : F "k.piJ.1" = Conv.kPiJ1 h
  kPiJ2 : F "k.piJ.2" = Conv.kPiJ2 h
  kWalk1 : F "k.walk.1" = Conv.kWalk1 h
  kWalk2 : F "k.walk.2" = Conv.kWalk2 h
  gdProj : F "gd.proj" = Conv.gdProj h
  kSpineCong : F "k.spineCong" = Conv.kSpineCong h
  kArgStep : F "k.argStep" = Conv.kArgStep h

end Conv

set_option hygiene false in
/-- Rewrite the heads of `Conv` to their specifications, and unfold those. -/
macro "conv_heads" : tactic => `(tactic| try simp only [
  Conv.Heads.chkRun (S := S) (h := h) (F := F), Conv.Heads.chkToSort (S := S) (h := h) (F := F),
  Conv.Heads.chkToSort1 (S := S) (h := h) (F := F),
  Conv.Heads.chkToSortK (S := S) (h := h) (F := F),
  Conv.Heads.chkToSortKK (S := S) (h := h) (F := F),
  Conv.Heads.chkToPi (S := S) (h := h) (F := F), Conv.Heads.chkToPi1 (S := S) (h := h) (F := F),
  Conv.Heads.chkToPiK (S := S) (h := h) (F := F),
  Conv.Heads.chkToPiKK (S := S) (h := h) (F := F), Conv.Heads.chkConv (S := S) (h := h) (F := F),
  Conv.Heads.chkConv1 (S := S) (h := h) (F := F), Conv.Heads.chkArgJ (S := S) (h := h) (F := F),
  Conv.Heads.chkTypedAt (S := S) (h := h) (F := F),
  Conv.Heads.chkIsProp (S := S) (h := h) (F := F), Conv.Heads.chkPiJ (S := S) (h := h) (F := F),
  Conv.Heads.chkWalk (S := S) (h := h) (F := F),
  Conv.Heads.chkProjGuard (S := S) (h := h) (F := F),
  Conv.Heads.chkProjGuard1 (S := S) (h := h) (F := F),
  Conv.Heads.chkProjGuard2 (S := S) (h := h) (F := F),
  Conv.Heads.chkProjGuard3 (S := S) (h := h) (F := F),
  Conv.Heads.chkConstJ (S := S) (h := h) (F := F),
  Conv.Heads.chkConstJ1 (S := S) (h := h) (F := F),
  Conv.Heads.chkConstJ2 (S := S) (h := h) (F := F),
  Conv.Heads.chkConstJ3 (S := S) (h := h) (F := F),
  Conv.Heads.chkSpineCong (S := S) (h := h) (F := F),
  Conv.Heads.chkArgStepJ (S := S) (h := h) (F := F), Conv.Heads.kConv (S := S) (h := h) (F := F),
  Conv.Heads.kArgJ1 (S := S) (h := h) (F := F), Conv.Heads.kArgJ2 (S := S) (h := h) (F := F),
  Conv.Heads.kTypedAt (S := S) (h := h) (F := F), Conv.Heads.kIsProp1 (S := S) (h := h) (F := F),
  Conv.Heads.kIsProp2 (S := S) (h := h) (F := F), Conv.Heads.kPiJ1 (S := S) (h := h) (F := F),
  Conv.Heads.kPiJ2 (S := S) (h := h) (F := F), Conv.Heads.kWalk1 (S := S) (h := h) (F := F),
  Conv.Heads.kWalk2 (S := S) (h := h) (F := F), Conv.Heads.gdProj (S := S) (h := h) (F := F),
  Conv.Heads.kSpineCong (S := S) (h := h) (F := F),
  Conv.Heads.kArgStep (S := S) (h := h) (F := F), Conv.chkRun, Conv.chkToSort, Conv.chkToSort1,
  Conv.chkToSortK, Conv.chkToSortKK, Conv.chkToPi, Conv.chkToPi1, Conv.chkToPiK, Conv.chkToPiKK,
  Conv.chkConv, Conv.chkConv1, Conv.chkArgJ, Conv.chkTypedAt, Conv.chkIsProp, Conv.chkPiJ,
  Conv.chkWalk, Conv.chkProjGuard, Conv.chkProjGuard1, Conv.chkProjGuard2, Conv.chkProjGuard3,
  Conv.chkConstJ, Conv.chkConstJ1, Conv.chkConstJ2, Conv.chkConstJ3, Conv.chkSpineCong,
  Conv.chkArgStepJ, Conv.kConv, Conv.kArgJ1, Conv.kArgJ2, Conv.kTypedAt, Conv.kIsProp1,
  Conv.kIsProp2, Conv.kPiJ1, Conv.kPiJ2, Conv.kWalk1, Conv.kWalk2, Conv.gdProj, Conv.kSpineCong,
  Conv.kArgStep, Answers.apF] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host} {F : KernelModule.Heads}

theorem «CONSTJ» [Consts.Heads S h] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "CONSTJ") := by
  row_intro; consts_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.constJ_eq]

theorem «CONSTJ-1-NONE» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "CONSTJ-1-NONE") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.constJ1]

theorem «CONSTJ-1-SOME»
    [Prim.Heads S] [Level.Heads S] [Term.Heads S h] [Consts.Heads S h] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "CONSTJ-1-SOME") := by
  row_intro; prim_heads; level_heads; term_heads; consts_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.constJ1]

theorem «CONSTJ-2-F» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "CONSTJ-2-F") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.constJ2]

theorem «CONSTJ-2-T» [Level.Heads S] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "CONSTJ-2-T") := by
  row_intro; level_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.constJ2]

theorem «CONSTJ-3-F» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "CONSTJ-3-F") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.constJ3]

theorem «CONSTJ-3-T» [Term.Heads S h] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "CONSTJ-3-T") := by
  row_intro; term_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.constJ3]

theorem «TOSORT» [Term.Heads S h] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOSORT") := by
  row_intro; term_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «TOSORT-1-SORT» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOSORT-1-SORT") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.toSort, Conv.toSort_of_tag]

theorem «TOSORT-1-RED» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOSORT-1-RED") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.toSort, Conv.toSort_of_tag]

theorem «TOSORT-K-OK» [Term.Heads S h] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOSORT-K-OK") := by
  row_intro; term_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.toSortK]

theorem «TOSORT-K-NO» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOSORT-K-NO") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.toSortK]

theorem «TOSORT-K-OUT» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOSORT-K-OUT") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.toSortK]

theorem «TOSORT-KK-SORT» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOSORT-KK-SORT") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.toSortK, Conv.toSortK_of_tag]

theorem «TOSORT-KK-OTHER» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOSORT-KK-OTHER") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.toSortK, Conv.toSortK_of_tag]

theorem «TOPI» [Term.Heads S h] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOPI") := by
  row_intro; term_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «TOPI-1-PI» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOPI-1-PI") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.toPi, Conv.toPi_of_tag]

theorem «TOPI-1-RED» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOPI-1-RED") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.toPi, Conv.toPi_of_tag]

theorem «TOPI-K-OK» [Term.Heads S h] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOPI-K-OK") := by
  row_intro; term_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.toPiK]

theorem «TOPI-K-NO» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOPI-K-NO") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.toPiK]

theorem «TOPI-K-OUT» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOPI-K-OUT") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.toPiK]

theorem «TOPI-KK-PI» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOPI-KK-PI") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.toPiK, Conv.toPiK_of_tag]

theorem «TOPI-KK-OTHER» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TOPI-KK-OTHER") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.toPiK, Conv.toPiK_of_tag]

theorem «CONV» [Term.Heads S h] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "CONV") := by
  row_intro; term_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.conv]

theorem «CONV-1-SAME» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "CONV-1-SAME") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.conv]

theorem «CONV-1-CMP» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "CONV-1-CMP") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.conv]

theorem «K-CONV» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CONV") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «ARGJ» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "ARGJ") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.argJ]

theorem «K-ARGJ-1» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ARGJ-1") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «K-ARGJ-2» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ARGJ-2") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «ISPROP» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "ISPROP") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.isProp]

theorem «K-ISPROP-1» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ISPROP-1") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «K-ISPROP-2» [Prim.Heads S] [Level.Heads S] [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ISPROP-2") := by
  row_intro; prim_heads; level_heads; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «SPINECONG-NIL» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "SPINECONG-NIL") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.spineCong]

theorem «SPINECONG-CONS» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "SPINECONG-CONS") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.spineCong]

theorem «K-SPINECONG» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "K-SPINECONG") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «ARGSTEPJ» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "ARGSTEPJ") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.argStepJ]

theorem «K-ARGSTEP» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "K-ARGSTEP") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «PIJ» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "PIJ") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.piJ]

theorem «K-PIJ-1» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "K-PIJ-1") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «K-PIJ-2» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "K-PIJ-2") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «WALK-NIL» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "WALK-NIL") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.walk]

theorem «WALK-CONS» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "WALK-CONS") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.walk]

theorem «K-WALK-1» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "K-WALK-1") := by
  row_intro; answers_heads; conv_heads
  rintro K Fu Γ ⟨K0, F0, G0, N0, L0⟩ J T V Vs P hK hFu hΓ hGd
  obtain ⟨k0, f0, g0, n0, l0, hgd, hk0, hf0, hg0, hn0, hl0⟩ := (Read.guard_eq_some h).mp hGd
  clear hGd
  rw [hgd] at hp
  simp only [Answers.apF, Conv.Heads.gdProj (S := S) (h := h) (F := F), Conv.gdProj] at hp
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Conv.projGuardOf]

theorem «K-WALK-2» [Term.Heads S h] [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "K-WALK-2") := by
  row_intro; term_heads; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «GUARD-PROJ» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "GUARD-PROJ") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «PROJGUARD» [Data.Heads S] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJGUARD") := by
  row_intro; data_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.projGuard]

theorem «PROJGUARD-1-F» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJGUARD-1-F") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «PROJGUARD-1-T» [Prim.Heads S] [Level.Heads S] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJGUARD-1-T") := by
  row_intro; prim_heads; level_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «PROJGUARD-2-F» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJGUARD-2-F") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «PROJGUARD-2-T» [Term.Heads S h] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJGUARD-2-T") := by
  row_intro; term_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «PROJGUARD-3-F» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJGUARD-3-F") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «PROJGUARD-3-T» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "PROJGUARD-3-T") := by
  row_intro; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «TYPEDAT» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "TYPEDAT") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.typedAt]

theorem «K-TYPEDAT» [Answers.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "K-TYPEDAT") := by
  row_intro; answers_heads; conv_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

end Rows

end Mettapedia.Languages.Lean.KernelModule
