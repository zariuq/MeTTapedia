module

public import Mettapedia.Languages.Lean.KernelModule.Level
public import Mettapedia.Languages.Lean.KernelModule.HostRel

/-!
# Terms, contexts and options

The kernel's heads on terms include former codes, literal recognition, lifting and instantiation of bound
variables, instantiation of universe parameters, the scope of levels and of variables, structural
equality (formers compared by number first; string literals through the host), the head and the
arguments of an application spine and whether two heads differ, application to a list of
arguments, the occurrence of a variable, the patterns an operation on literals is read through,
expansion by structure eta, and lists of terms. Then the types and values of local variables, and
options and lists of options, generic in the type of their values.

The `.k` heads continue a computation after a decision about their arguments, which they receive:
whether the formers agree, whether a term is an application, a constant or a natural literal.
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Term

/-- The former of a term, by number, natural and string literals apart. -/
def tag : Expr → ℕ
  | .bvar _ => 0
  | .sort _ => 1
  | .const _ _ => 2
  | .app _ _ => 3
  | .lam _ _ => 4
  | .forallE _ _ => 5
  | .letE _ _ _ => 6
  | .lit (.natVal _) => 7
  | .lit (.strVal _) => 8
  | .proj _ _ _ => 9

/-- Two heads differ: constants of different names, or exactly one a constant. -/
def differ : Expr → Expr → Bool
  | .const c _, .const c' _ => !nameEqB c c'
  | .const _ _, _ | _, .const _ _ => true
  | _, _ => false

/-- The name of a constant at no universe levels. -/
def constNil : Expr → Option Name
  | .const c [] => some c
  | _ => none

/-- The operation of `c x` or of `c`: a constant at no universe levels. -/
def opHead : Expr → Option Name
  | .app f _ => constNil f
  | e => constNil e

/-- `c m n`: a constant at no universe levels applied to two natural literals. -/
def binLit : Expr → Option (Name × ℕ × ℕ)
  | .app (.app (.const c []) (.lit (.natVal m))) (.lit (.natVal n)) => some (c, m, n)
  | _ => none

/-- The last step of `binLit`: the operation's name, if any, and its first argument. -/
def binLit4 : Option Name → Expr → ℕ → Option (Name × ℕ × ℕ)
  | some c, .lit (.natVal m), n => some (c, m, n)
  | _, _, _ => none

/-- The former of a term, by number. -/
def eTag (h : Host) : HeadSpec
  | [e], w => ∀ E, Read.expr h e = some E → Read.nat w = some (tag E)
  | _, _ => False

def eIs (h : Host) : HeadSpec
  | [n, e], w =>
    ∀ N E, Read.nat n = some N → Read.expr h e = some E → Read.bool w = some (decide (tag E = N))
  | _, _ => False

/-- Both natural numbers and strings are literals for direct comparison. -/
def eLiteral (h : Host) : HeadSpec
  | [e], w => ∀ E, Read.expr h e = some E → Read.bool w = some (Check.literal E)
  | _, _ => False

/-- Whether an expression can possibly have a type in `Prop` (excludes `Sort`, `Pi`, and `Nat`
literals). -/
def eMayBeProof (h : Host) : HeadSpec
  | [e], w => ∀ E, Read.expr h e = some E → Read.bool w = some (Check.mayBeProof E)
  | _, _ => False

/-- `Expr.liftN`. -/
def eLiftN (h : Host) : HeadSpec
  | [n, k, e], w =>
    ∀ N K E, Read.nat n = some N → Read.nat k = some K → Read.expr h e = some E →
      Read.expr h w = some (E.liftN N K)
  | _, _ => False

/-- A variable lifted, given whether it is below the cutoff. -/
def eLiftVar : HeadSpec
  | [b, i, n], w =>
    ∀ B I N, Read.bool b = some B → Read.nat i = some I → Read.nat n = some N →
      Read.nat w = some (if B then I else N + I)
  | _, _ => False

def eLift (h : Host) : HeadSpec
  | [e], w => ∀ E, Read.expr h e = some E → Read.expr h w = some (E.lift)
  | _, _ => False

/-- `Expr.inst`. -/
def eInst (h : Host) : HeadSpec
  | [e, r, k], w =>
    ∀ E R K, Read.expr h e = some E → Read.expr h r = some R → Read.nat k = some K →
      Read.expr h w = some (E.inst R K)
  | _, _ => False

/-- A variable instantiated, given its comparison with the variable instantiated. -/
def eInstVar (h : Host) : HeadSpec
  | [c, i, r, k], w =>
    ∀ C I R K, Read.cmp c = some C → Read.nat i = some I → Read.expr h r = some R →
      Read.nat k = some K → C = compare I K → Read.expr h w = some (Expr.instVar I R K)
  | _, _ => False

/-- `Expr.instL`. -/
def eInstL (h : Host) : HeadSpec
  | [ls, e], w =>
    ∀ Ls E, Read.levels ls = some Ls → Read.expr h e = some E → Read.expr h w = some (E.instL Ls)
  | _, _ => False

def eLevelWF (h : Host) : HeadSpec
  | [u, e], w =>
    ∀ U E, Read.nat u = some U → Read.expr h e = some E → Read.bool w = some (decide (E.LevelWF U))
  | _, _ => False

def eClosedN (h : Host) : HeadSpec
  | [e, k], w =>
    ∀ E K, Read.expr h e = some E → Read.nat k = some K → Read.bool w = some (decide (E.ClosedN K))
  | _, _ => False

/-- Structural equality. -/
def eEqB (h : Host) : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.expr h a = some A → Read.expr h b = some B → Read.bool w = some (A.eqB B)
  | _, _ => False

/-- Structural equality, given whether the formers agree. -/
def eEqBK (h : Host) : HeadSpec
  | [c, a, b], w =>
    ∀ C A B, Read.bool c = some C → Read.expr h a = some A → Read.expr h b = some B →
      C = decide (tag A = tag B) → Read.bool w = some (A.eqB B)
  | _, _ => False

def eEqBAnd (h : Host) : HeadSpec
  | [x, a, b], w =>
    ∀ X A B, Read.bool x = some X → Read.expr h a = some A → Read.expr h b = some B →
      Read.bool w = some (X && A.eqB B)
  | _, _ => False

def eEqBLvs : HeadSpec
  | [x, us, vs], w =>
    ∀ X Us Vs, Read.bool x = some X → Read.levels us = some Us → Read.levels vs = some Vs →
      Read.bool w = some (X && decide (Us = Vs))
  | _, _ => False

def eEqBNat : HeadSpec
  | [x, i, j], w =>
    ∀ X I J, Read.bool x = some X → Read.nat i = some I → Read.nat j = some J →
      Read.bool w = some (X && decide (I = J))
  | _, _ => False

/-- The head of an application spine. -/
def eHead (h : Host) : HeadSpec
  | [e], w => ∀ E, Read.expr h e = some E → Read.expr h w = some ((spine E []).1)
  | _, _ => False

def eHeadK (h : Host) : HeadSpec
  | [b, e], w =>
    ∀ B E, Read.bool b = some B → Read.expr h e = some E → B = decide (tag E = 3) →
      Read.expr h w = some ((spine E []).1)
  | _, _ => False

def eHeadsDiffer (h : Host) : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.expr h a = some A → Read.expr h b = some B → Read.bool w = some (headsDiffer A B)
  | _, _ => False

/-- Whether two heads differ, given whether each is a constant. -/
def eHeadsDifferK (h : Host) : HeadSpec
  | [x, y, a, b], w =>
    ∀ X Y A B, Read.bool x = some X → Read.bool y = some Y → Read.expr h a = some A →
      Read.expr h b = some B → X = decide (tag A = 2) → Y = decide (tag B = 2) →
      Read.bool w = some (differ A B)
  | _, _ => False

def eSpine (h : Host) : HeadSpec
  | [e, acc], w =>
    ∀ E Acc, Read.expr h e = some E → Read.exprs h acc = some Acc →
      Read.pair (Read.expr h) (Read.exprs h) w = some (spine E Acc)
  | _, _ => False

def eSpineK (h : Host) : HeadSpec
  | [b, e, acc], w =>
    ∀ B E Acc, Read.bool b = some B → Read.expr h e = some E → Read.exprs h acc = some Acc →
      B = decide (tag E = 3) → Read.pair (Read.expr h) (Read.exprs h) w = some (spine E Acc)
  | _, _ => False

def eAppN (h : Host) : HeadSpec
  | [f, xs], w =>
    ∀ F Xs, Read.expr h f = some F → Read.exprs h xs = some Xs → Read.expr h w = some (F.appN Xs)
  | _, _ => False

def eHasLoose (h : Host) : HeadSpec
  | [e, i], w =>
    ∀ E I, Read.expr h e = some E → Read.nat i = some I → Read.bool w = some (E.hasLooseBVar I)
  | _, _ => False

def eConstNil (h : Host) : HeadSpec
  | [e], w => ∀ E, Read.expr h e = some E → Read.opt (Read.name h) w = some (constNil E)
  | _, _ => False

def eConstNilK (h : Host) : HeadSpec
  | [b, e], w =>
    ∀ B E, Read.bool b = some B → Read.expr h e = some E → B = decide (tag E = 2) →
      Read.opt (Read.name h) w = some (constNil E)
  | _, _ => False

def eOpHead (h : Host) : HeadSpec
  | [e], w => ∀ E, Read.expr h e = some E → Read.opt (Read.name h) w = some (opHead E)
  | _, _ => False

def eOpHeadK (h : Host) : HeadSpec
  | [b, e], w =>
    ∀ B E, Read.bool b = some B → Read.expr h e = some E → B = decide (tag E = 3) →
      Read.opt (Read.name h) w = some (opHead E)
  | _, _ => False

def eBinLit (h : Host) : HeadSpec
  | [e], w =>
    ∀ E, Read.expr h e = some E →
      Read.opt (Read.triple (Read.name h) Read.num Read.num) w = some (binLit E)
  | _, _ => False

def eBinLit1 (h : Host) : HeadSpec
  | [b, e], w =>
    ∀ B E, Read.bool b = some B → Read.expr h e = some E → B = decide (tag E = 3) →
      Read.opt (Read.triple (Read.name h) Read.num Read.num) w = some (binLit E)
  | _, _ => False

def eBinLit2 (h : Host) : HeadSpec
  | [b, x, y], w =>
    ∀ B X Y, Read.bool b = some B → Read.expr h x = some X → Read.expr h y = some Y →
      B = decide (tag Y = 7) →
      Read.opt (Read.triple (Read.name h) Read.num Read.num) w = some (binLit (.app X Y))
  | _, _ => False

def eBinLit3 (h : Host) : HeadSpec
  | [b, x, n], w =>
    ∀ B X N, Read.bool b = some B → Read.expr h x = some X → Read.num n = some N →
      B = decide (tag X = 3) →
      Read.opt (Read.triple (Read.name h) Read.num Read.num) w =
        some (binLit (.app X (.lit (.natVal N))))
  | _, _ => False

def eBinLit4 (h : Host) : HeadSpec
  | [b, o, z, n], w =>
    ∀ B O Z N, Read.bool b = some B → Read.opt (Read.name h) o = some O → Read.expr h z = some Z →
      Read.num n = some N → B = decide (tag Z = 7) →
      Read.opt (Read.triple (Read.name h) Read.num Read.num) w = some (binLit4 O Z N)
  | _, _ => False

def eEtaExpand (h : Host) : HeadSpec
  | [tn, c, ls, ps, n, e], w =>
    ∀ TN C Ls Ps N E, Read.name h tn = some TN → Read.name h c = some C → Read.levels ls = some Ls →
      Read.exprs h ps = some Ps → Read.nat n = some N → Read.expr h e = some E →
      Read.expr h w = some (etaExpand TN C Ls Ps N E)
  | _, _ => False

def esLen (h : Host) : HeadSpec
  | [xs], w => ∀ Xs, Read.exprs h xs = some Xs → Read.nat w = some (Xs.length)
  | _, _ => False

def esTake (h : Host) : HeadSpec
  | [n, xs], w =>
    ∀ N Xs, Read.nat n = some N → Read.exprs h xs = some Xs → Read.exprs h w = some (Xs.take N)
  | _, _ => False

def esAppend (h : Host) : HeadSpec
  | [xs, ys], w =>
    ∀ Xs Ys, Read.exprs h xs = some Xs → Read.exprs h ys = some Ys →
      Read.exprs h w = some (Xs ++ Ys)
  | _, _ => False

def esGet (h : Host) : HeadSpec
  | [xs, i], w =>
    ∀ Xs I, Read.exprs h xs = some Xs → Read.nat i = some I →
      Read.opt (Read.expr h) w = some (Xs[I]?)
  | _, _ => False

def esGetD (h : Host) : HeadSpec
  | [xs, i, d], w =>
    ∀ Xs I D, Read.exprs h xs = some Xs → Read.nat i = some I → Read.expr h d = some D →
      Read.expr h w = some (Xs.getD I D)
  | _, _ => False

def esProjs (h : Host) : HeadSpec
  | [tn, j, n, s], w =>
    ∀ TN J N Str, Read.name h tn = some TN → Read.nat j = some J → Read.nat n = some N →
      Read.expr h s = some Str →
      Read.exprs h w = some ((List.range' J N).map fun m => .proj TN m Str)
  | _, _ => False

def ctxLocalTy (h : Host) : HeadSpec
  | [g, i], w =>
    ∀ Γ I, Read.ctx h g = some Γ → Read.nat i = some I →
      Read.opt (Read.expr h) w = some (localTy? Γ I)
  | _, _ => False

def ctxLocalVal (h : Host) : HeadSpec
  | [g, i], w =>
    ∀ Γ I, Read.ctx h g = some Γ → Read.nat i = some I →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w = some (localVal? Γ I)
  | _, _ => False

def optMapLift (h : Host) : HeadSpec
  | [o], w =>
    ∀ O, Read.opt (Read.expr h) o = some O → Read.opt (Read.expr h) w = some (O.map Expr.lift)
  | _, _ => False

def optMapLift2 (h : Host) : HeadSpec
  | [o], w =>
    ∀ O, Read.opt (Read.pair (Read.expr h) (Read.expr h)) o = some O →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w =
        some (O.map fun p => (p.1.lift, p.2.lift))
  | _, _ => False

/-- Whether an option is empty, at any type of its value. -/
def optIsNone : HeadSpec
  | [o], w => ∀ (α : Type) (rd : KVal → Option α) O, Read.opt rd o = some O →
      Read.bool w = some O.isNone
  | _, _ => False

def optIsSome : HeadSpec
  | [o], w => ∀ (α : Type) (rd : KVal → Option α) O, Read.opt rd o = some O →
      Read.bool w = some O.isSome
  | _, _ => False

/-- An option's value, or a default, at any type of its value. -/
def optGetD : HeadSpec
  | [o, d], w => ∀ (α : Type) (rd : KVal → Option α) O, Read.opt rd o = some O →
      ∀ D, rd d = some D → rd w = some (O.getD D)
  | _, _ => False

/-- The `i`-th option of a list of options, at any type of their values. -/
def osGet : HeadSpec
  | [l, i], w => ∀ (α : Type) (rd : KVal → Option α) L, Read.opts rd l = some L →
      ∀ I, Read.nat i = some I → Read.opt (Read.opt rd) w = some L[I]?
  | _, _ => False

def osSet : HeadSpec
  | [l, i, x], w => ∀ (α : Type) (rd : KVal → Option α) L, Read.opts rd l = some L →
      ∀ I, Read.nat i = some I → ∀ X, Read.opt rd x = some X → Read.opts rd w = some (L.set I X)
  | _, _ => False

def osGetD : HeadSpec
  | [l, i], w => ∀ (α : Type) (rd : KVal → Option α) L, Read.opts rd l = some L →
      ∀ I, Read.nat i = some I → Read.opt rd w = some (L.getD I none)
  | _, _ => False

/-- Empty options, as many as asked, at any type of their values. -/
def osReplicate : HeadSpec
  | [n], w => ∀ N, Read.nat n = some N →
      ∀ (α : Type) (rd : KVal → Option α), Read.opts rd w = some (List.replicate N none)
  | _, _ => False

def eLowerBy (h : Host) : HeadSpec
  | [k, e], w =>
    ∀ K E, Read.nat k = some K → Read.expr h e = some E → Read.expr h w = some (lowerBy K E)
  | _, _ => False

theorem eqB_eq_false_of_tag {a b : Expr} (hab : ¬tag a = tag b) : a.eqB b = false := by
  rcases a with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
  rcases b with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
  simp_all [tag, Expr.eqB, litEqB]

theorem spine_of_tag {e : Expr} (he : ¬tag e = 3) (acc : List Expr) : spine e acc = (e, acc) := by
  cases e <;> simp_all [tag, spine]

theorem fst_spine_cons (e a : Expr) (acc : List Expr) :
    (spine e (a :: acc)).1 = (spine e []).1 := by
  induction e generalizing a acc with
  | app f x ih => simp only [spine]; rw [ih x (a :: acc), ih x []]
  | _ => rfl

/-- A spine read as a pair, oriented to rewrite the spine. -/
theorem pair_eq_spine {a : Expr} {b : List Expr} {e : Expr} {acc : List Expr} :
    (a, b) = spine e acc ↔ spine e acc = (a, b) :=
  eq_comm

theorem headsDiffer_eq (a b : Expr) :
    headsDiffer a b = differ (spine a []).1 (spine b []).1 := by
  unfold headsDiffer
  generalize (spine a []).1 = x
  generalize (spine b []).1 = y
  cases x <;> cases y <;> rfl

theorem differ_co {a b : Expr} (ha : tag a = 2) (hb : ¬tag b = 2) : differ a b = true := by
  rcases a with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
  rcases b with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
  simp_all [tag, differ]

theorem differ_oc {a b : Expr} (ha : ¬tag a = 2) (hb : tag b = 2) : differ a b = true := by
  rcases a with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
  rcases b with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
  simp_all [tag, differ]

theorem differ_oo {a b : Expr} (ha : ¬tag a = 2) (hb : ¬tag b = 2) : differ a b = false := by
  rcases a with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
  rcases b with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
  simp_all [tag, differ]

theorem constNil_of_tag {e : Expr} (he : ¬tag e = 2) : constNil e = none := by
  rcases e with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> simp_all [tag, constNil]

theorem opHead_of_tag {e : Expr} (he : ¬tag e = 3) : opHead e = constNil e := by
  rcases e with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> simp_all [tag, opHead]

theorem binLit_of_tag {e : Expr} (he : ¬tag e = 3) : binLit e = none := by
  rcases e with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> simp_all [tag, binLit]

theorem binLit_app_of_tag {x y : Expr} (hy : ¬tag y = 7) : binLit (.app x y) = none := by
  rcases y with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> simp_all [tag, binLit]

theorem binLit_app_lit_of_tag {x : Expr} {n : ℕ} (hx : ¬tag x = 3) :
    binLit (.app x (.lit (.natVal n))) = none := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> simp_all [tag, binLit]

theorem binLit_app_app (f z : Expr) (n : ℕ) :
    binLit (.app (.app f z) (.lit (.natVal n))) = binLit4 (constNil f) z n := by
  rcases f with _ | _ | ⟨c, _ | ⟨u, us⟩⟩ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
  rcases z with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
  simp [binLit, binLit4, constNil]

theorem binLit4_of_tag {o : Option Name} {z : Expr} {n : ℕ} (hz : ¬tag z = 7) :
    binLit4 o z n = none := by
  rcases o with _ | _ <;> rcases z with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;>
  simp_all [tag, binLit4]

/-- The heads of `Term` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) : Prop where
  eTag : S "e.tag" = Term.eTag h
  eIs : S "e.is" = Term.eIs h
  eLiteral : S "e.literal" = Term.eLiteral h
  eMayBeProof : S "e.mayBeProof" = Term.eMayBeProof h
  eLiftN : S "e.liftN" = Term.eLiftN h
  eLiftVar : S "e.liftVar" = Term.eLiftVar
  eLift : S "e.lift" = Term.eLift h
  eInst : S "e.inst" = Term.eInst h
  eInstVar : S "e.instVar" = Term.eInstVar h
  eInstL : S "e.instL" = Term.eInstL h
  eLevelWF : S "e.levelWF" = Term.eLevelWF h
  eClosedN : S "e.closedN" = Term.eClosedN h
  eEqB : S "e.eqB" = Term.eEqB h
  eEqBK : S "e.eqB.k" = Term.eEqBK h
  eEqBAnd : S "e.eqB.and" = Term.eEqBAnd h
  eEqBLvs : S "e.eqB.lvs" = Term.eEqBLvs
  eEqBNat : S "e.eqB.nat" = Term.eEqBNat
  eHead : S "e.head" = Term.eHead h
  eHeadK : S "e.head.k" = Term.eHeadK h
  eHeadsDiffer : S "e.headsDiffer" = Term.eHeadsDiffer h
  eHeadsDifferK : S "e.headsDiffer.k" = Term.eHeadsDifferK h
  eSpine : S "e.spine" = Term.eSpine h
  eSpineK : S "e.spine.k" = Term.eSpineK h
  eAppN : S "e.appN" = Term.eAppN h
  eHasLoose : S "e.hasLoose" = Term.eHasLoose h
  eConstNil : S "e.constNil" = Term.eConstNil h
  eConstNilK : S "e.constNil.k" = Term.eConstNilK h
  eOpHead : S "e.opHead" = Term.eOpHead h
  eOpHeadK : S "e.opHead.k" = Term.eOpHeadK h
  eBinLit : S "e.binLit" = Term.eBinLit h
  eBinLit1 : S "e.binLit.1" = Term.eBinLit1 h
  eBinLit2 : S "e.binLit.2" = Term.eBinLit2 h
  eBinLit3 : S "e.binLit.3" = Term.eBinLit3 h
  eBinLit4 : S "e.binLit.4" = Term.eBinLit4 h
  eEtaExpand : S "e.etaExpand" = Term.eEtaExpand h
  esLen : S "es.len" = Term.esLen h
  esTake : S "es.take" = Term.esTake h
  esAppend : S "es.append" = Term.esAppend h
  esGet : S "es.get" = Term.esGet h
  esGetD : S "es.getD" = Term.esGetD h
  esProjs : S "es.projs" = Term.esProjs h
  ctxLocalTy : S "ctx.localTy" = Term.ctxLocalTy h
  ctxLocalVal : S "ctx.localVal" = Term.ctxLocalVal h
  optMapLift : S "opt.mapLift" = Term.optMapLift h
  optMapLift2 : S "opt.mapLift2" = Term.optMapLift2 h
  optIsNone : S "opt.isNone" = Term.optIsNone
  optIsSome : S "opt.isSome" = Term.optIsSome
  optGetD : S "opt.getD" = Term.optGetD
  osGet : S "os.get" = Term.osGet
  osSet : S "os.set" = Term.osSet
  osGetD : S "os.getD" = Term.osGetD
  osReplicate : S "os.replicate" = Term.osReplicate
  eLowerBy : S "e.lowerBy" = Term.eLowerBy h

end Term

set_option hygiene false in
/-- Rewrite the heads of `Term` to their specifications, and unfold those. -/
macro "term_heads" : tactic => `(tactic| try simp only [
  Term.Heads.eTag (S := S) (h := h), Term.Heads.eIs (S := S) (h := h),
  Term.Heads.eLiteral (S := S) (h := h),
  Term.Heads.eMayBeProof (S := S) (h := h),
  Term.Heads.eLiftN (S := S) (h := h), Term.Heads.eLiftVar (S := S) (h := h),
  Term.Heads.eLift (S := S) (h := h), Term.Heads.eInst (S := S) (h := h),
  Term.Heads.eInstVar (S := S) (h := h), Term.Heads.eInstL (S := S) (h := h),
  Term.Heads.eLevelWF (S := S) (h := h), Term.Heads.eClosedN (S := S) (h := h),
  Term.Heads.eEqB (S := S) (h := h), Term.Heads.eEqBK (S := S) (h := h),
  Term.Heads.eEqBAnd (S := S) (h := h), Term.Heads.eEqBLvs (S := S) (h := h),
  Term.Heads.eEqBNat (S := S) (h := h), Term.Heads.eHead (S := S) (h := h),
  Term.Heads.eHeadK (S := S) (h := h), Term.Heads.eHeadsDiffer (S := S) (h := h),
  Term.Heads.eHeadsDifferK (S := S) (h := h), Term.Heads.eSpine (S := S) (h := h),
  Term.Heads.eSpineK (S := S) (h := h), Term.Heads.eAppN (S := S) (h := h),
  Term.Heads.eHasLoose (S := S) (h := h), Term.Heads.eConstNil (S := S) (h := h),
  Term.Heads.eConstNilK (S := S) (h := h), Term.Heads.eOpHead (S := S) (h := h),
  Term.Heads.eOpHeadK (S := S) (h := h), Term.Heads.eBinLit (S := S) (h := h),
  Term.Heads.eBinLit1 (S := S) (h := h), Term.Heads.eBinLit2 (S := S) (h := h),
  Term.Heads.eBinLit3 (S := S) (h := h), Term.Heads.eBinLit4 (S := S) (h := h),
  Term.Heads.eEtaExpand (S := S) (h := h), Term.Heads.esLen (S := S) (h := h),
  Term.Heads.esTake (S := S) (h := h), Term.Heads.esAppend (S := S) (h := h),
  Term.Heads.esGet (S := S) (h := h), Term.Heads.esGetD (S := S) (h := h),
  Term.Heads.esProjs (S := S) (h := h), Term.Heads.ctxLocalTy (S := S) (h := h),
  Term.Heads.ctxLocalVal (S := S) (h := h), Term.Heads.optMapLift (S := S) (h := h),
  Term.Heads.optMapLift2 (S := S) (h := h), Term.Heads.optIsNone (S := S) (h := h),
  Term.Heads.optIsSome (S := S) (h := h), Term.Heads.optGetD (S := S) (h := h),
  Term.Heads.osGet (S := S) (h := h), Term.Heads.osSet (S := S) (h := h),
  Term.Heads.osGetD (S := S) (h := h), Term.Heads.osReplicate (S := S) (h := h),
  Term.Heads.eLowerBy (S := S) (h := h), Term.eTag, Term.eIs, Term.eLiteral, Term.eMayBeProof,
  Term.eLiftN, Term.eLiftVar,
  Term.eLift, Term.eInst, Term.eInstVar, Term.eInstL, Term.eLevelWF, Term.eClosedN, Term.eEqB,
  Term.eEqBK, Term.eEqBAnd, Term.eEqBLvs, Term.eEqBNat, Term.eHead, Term.eHeadK,
  Term.eHeadsDiffer, Term.eHeadsDifferK, Term.eSpine, Term.eSpineK, Term.eAppN, Term.eHasLoose,
  Term.eConstNil, Term.eConstNilK, Term.eOpHead, Term.eOpHeadK, Term.eBinLit, Term.eBinLit1,
  Term.eBinLit2, Term.eBinLit3, Term.eBinLit4, Term.eEtaExpand, Term.esLen, Term.esTake,
  Term.esAppend, Term.esGet, Term.esGetD, Term.esProjs, Term.ctxLocalTy, Term.ctxLocalVal,
  Term.optMapLift, Term.optMapLift2, Term.optIsNone, Term.optIsSome, Term.optGetD, Term.osGet,
  Term.osSet, Term.osGetD, Term.osReplicate, Term.eLowerBy] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host}

theorem «E-TAG-BVAR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-TAG-BVAR") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-TAG-SORT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-TAG-SORT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-TAG-CONST» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-TAG-CONST") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-TAG-APP» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-TAG-APP") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-TAG-LAM» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-TAG-LAM") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-TAG-PI» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-TAG-PI") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-TAG-LET» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-TAG-LET") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-TAG-NAT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-TAG-NAT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-TAG-STR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-TAG-STR") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-TAG-PROJ» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-TAG-PROJ") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LITERAL-BVAR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LITERAL-BVAR") := by
  row_intro; term_heads
  kclose [Check.literal]

theorem «E-LITERAL-SORT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LITERAL-SORT") := by
  row_intro; term_heads
  kclose [Check.literal]

theorem «E-LITERAL-CONST» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LITERAL-CONST") := by
  row_intro; term_heads
  kclose [Check.literal]

theorem «E-LITERAL-APP» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LITERAL-APP") := by
  row_intro; term_heads
  kclose [Check.literal]

theorem «E-LITERAL-LAM» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LITERAL-LAM") := by
  row_intro; term_heads
  kclose [Check.literal]

theorem «E-LITERAL-PI» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LITERAL-PI") := by
  row_intro; term_heads
  kclose [Check.literal]

theorem «E-LITERAL-LET» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LITERAL-LET") := by
  row_intro; term_heads
  kclose [Check.literal]

theorem «E-LITERAL-NAT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LITERAL-NAT") := by
  row_intro; term_heads
  kclose [Check.literal]

theorem «E-LITERAL-STR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LITERAL-STR") := by
  row_intro; term_heads
  kclose [Check.literal]

theorem «E-LITERAL-PROJ» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LITERAL-PROJ") := by
  row_intro; term_heads
  kclose [Check.literal]

theorem «E-MAYBEPROOF-BVAR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-MAYBEPROOF-BVAR") := by
  row_intro; term_heads
  kclose [Check.mayBeProof]

theorem «E-MAYBEPROOF-SORT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-MAYBEPROOF-SORT") := by
  row_intro; term_heads
  kclose [Check.mayBeProof]

theorem «E-MAYBEPROOF-CONST» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-MAYBEPROOF-CONST") := by
  row_intro; term_heads
  kclose [Check.mayBeProof]

theorem «E-MAYBEPROOF-APP» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-MAYBEPROOF-APP") := by
  row_intro; term_heads
  kclose [Check.mayBeProof]

theorem «E-MAYBEPROOF-LAM» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-MAYBEPROOF-LAM") := by
  row_intro; term_heads
  kclose [Check.mayBeProof]

theorem «E-MAYBEPROOF-PI» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-MAYBEPROOF-PI") := by
  row_intro; term_heads
  kclose [Check.mayBeProof]

theorem «E-MAYBEPROOF-LET» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-MAYBEPROOF-LET") := by
  row_intro; term_heads
  kclose [Check.mayBeProof]

theorem «E-MAYBEPROOF-NAT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-MAYBEPROOF-NAT") := by
  row_intro; term_heads
  kclose [Check.mayBeProof]

theorem «E-MAYBEPROOF-STR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-MAYBEPROOF-STR") := by
  row_intro; term_heads
  kclose [Check.mayBeProof]

theorem «E-MAYBEPROOF-PROJ» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-MAYBEPROOF-PROJ") := by
  row_intro; term_heads
  kclose [Check.mayBeProof]

theorem «E-IS» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-IS") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LIFTN-BVAR» [Data.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LIFTN-BVAR") := by
  row_intro; data_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LIFTVAR-T» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LIFTVAR-T") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LIFTVAR-F» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LIFTVAR-F") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LIFTN-SORT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LIFTN-SORT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LIFTN-CONST» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LIFTN-CONST") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LIFTN-APP» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LIFTN-APP") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LIFTN-LAM» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LIFTN-LAM") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LIFTN-PI» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LIFTN-PI") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LIFTN-LET» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LIFTN-LET") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LIFTN-NAT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LIFTN-NAT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LIFTN-STR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LIFTN-STR") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LIFTN-PROJ» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LIFTN-PROJ") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LIFT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LIFT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INST-BVAR» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INST-BVAR") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INSTVAR-LT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INSTVAR-LT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INSTVAR-EQ» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INSTVAR-EQ") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INSTVAR-GT» [Data.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INSTVAR-GT") := by
  row_intro; data_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INST-SORT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INST-SORT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INST-CONST» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INST-CONST") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INST-APP» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INST-APP") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INST-LAM» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INST-LAM") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INST-PI» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INST-PI") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INST-LET» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INST-LET") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INST-NAT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INST-NAT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INST-STR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INST-STR") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INST-PROJ» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INST-PROJ") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INSTL-BVAR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INSTL-BVAR") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INSTL-SORT» [Level.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INSTL-SORT") := by
  row_intro; level_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INSTL-CONST» [Level.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INSTL-CONST") := by
  row_intro; level_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INSTL-APP» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INSTL-APP") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INSTL-LAM» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INSTL-LAM") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INSTL-PI» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INSTL-PI") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INSTL-LET» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INSTL-LET") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INSTL-NAT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INSTL-NAT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INSTL-STR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INSTL-STR") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-INSTL-PROJ» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-INSTL-PROJ") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LWF-BVAR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LWF-BVAR") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LWF-SORT» [Level.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LWF-SORT") := by
  row_intro; level_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LWF-CONST» [Level.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LWF-CONST") := by
  row_intro; level_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LWF-APP» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LWF-APP") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LWF-LAM» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LWF-LAM") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LWF-PI» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LWF-PI") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LWF-LET» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LWF-LET") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LWF-NAT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LWF-NAT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LWF-STR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LWF-STR") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-LWF-PROJ» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-LWF-PROJ") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CLOSED-BVAR» [Data.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CLOSED-BVAR") := by
  row_intro; data_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CLOSED-SORT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CLOSED-SORT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CLOSED-CONST» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CLOSED-CONST") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CLOSED-APP» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CLOSED-APP") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CLOSED-LAM» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CLOSED-LAM") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CLOSED-PI» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CLOSED-PI") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CLOSED-LET» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CLOSED-LET") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CLOSED-NAT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CLOSED-NAT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CLOSED-STR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CLOSED-STR") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CLOSED-PROJ» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CLOSED-PROJ") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-K-F» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-K-F") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-K-BVAR» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-K-BVAR") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-K-SORT» [Level.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-K-SORT") := by
  row_intro; level_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-K-CONST» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-K-CONST") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-K-APP» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-K-APP") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-K-LAM» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-K-LAM") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-K-PI» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-K-PI") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-K-LET» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-K-LET") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-K-NAT» [Data.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-K-NAT") := by
  row_intro; data_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-K-STR» [Term.Heads S h] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "E-EQB-K-STR") := by
  row_intro; term_heads; host_rels
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-K-PROJ» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-K-PROJ") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-AND-F» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-AND-F") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-AND-T» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-AND-T") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-LVS-F» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-LVS-F") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-LVS-T» [Level.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-LVS-T") := by
  row_intro; level_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-NAT-F» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-NAT-F") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-EQB-NAT-T» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-EQB-NAT-T") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HEAD» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HEAD") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HEAD-K-APP» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HEAD-K-APP") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HEAD-K-OTHER» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HEAD-K-OTHER") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HEADS-DIFFER» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HEADS-DIFFER") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HEADS-DIFFER-CC» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HEADS-DIFFER-CC") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HEADS-DIFFER-CO» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HEADS-DIFFER-CO") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HEADS-DIFFER-OC» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HEADS-DIFFER-OC") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HEADS-DIFFER-OO» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HEADS-DIFFER-OO") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-SPINE» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-SPINE") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-SPINE-K-APP» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-SPINE-K-APP") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-SPINE-K-OTHER» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-SPINE-K-OTHER") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-APPN-NIL» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-APPN-NIL") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-APPN-CONS» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-APPN-CONS") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «ES-LEN-NIL» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "ES-LEN-NIL") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «ES-LEN-CONS» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "ES-LEN-CONS") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «ES-TAKE-Z» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "ES-TAKE-Z") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «ES-TAKE-S-NIL» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "ES-TAKE-S-NIL") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «ES-TAKE-S-CONS» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "ES-TAKE-S-CONS") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «ES-APPEND-NIL» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "ES-APPEND-NIL") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «ES-APPEND-CONS» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "ES-APPEND-CONS") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «ES-GET-NIL» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "ES-GET-NIL") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «ES-GET-Z» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "ES-GET-Z") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «ES-GET-S» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "ES-GET-S") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «ES-GETD» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "ES-GETD") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «ES-PROJS-Z» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "ES-PROJS-Z") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «ES-PROJS-S» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "ES-PROJS-S") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-ETAEXPAND» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-ETAEXPAND") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HASLOOSE-BVAR» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HASLOOSE-BVAR") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HASLOOSE-SORT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HASLOOSE-SORT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HASLOOSE-CONST» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HASLOOSE-CONST") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HASLOOSE-APP» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HASLOOSE-APP") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HASLOOSE-LAM» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HASLOOSE-LAM") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HASLOOSE-PI» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HASLOOSE-PI") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HASLOOSE-LET» [Prim.Heads S] [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HASLOOSE-LET") := by
  row_intro; prim_heads; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HASLOOSE-NAT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HASLOOSE-NAT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HASLOOSE-STR» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HASLOOSE-STR") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-HASLOOSE-PROJ» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-HASLOOSE-PROJ") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CONSTNIL» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CONSTNIL") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CONSTNIL-K-F» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CONSTNIL-K-F") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CONSTNIL-K-NIL» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CONSTNIL-K-NIL") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-CONSTNIL-K-CONS» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-CONSTNIL-K-CONS") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-OPHEAD» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-OPHEAD") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-OPHEAD-K-F» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-OPHEAD-K-F") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-OPHEAD-K-T» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-OPHEAD-K-T") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-BINLIT» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-BINLIT") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-BINLIT-1-F» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-BINLIT-1-F") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-BINLIT-1-T» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-BINLIT-1-T") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-BINLIT-2-F» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-BINLIT-2-F") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-BINLIT-2-T» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-BINLIT-2-T") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-BINLIT-3-F» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-BINLIT-3-F") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-BINLIT-3-T» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-BINLIT-3-T") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-BINLIT-4-F» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-BINLIT-4-F") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-BINLIT-4-NONE» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-BINLIT-4-NONE") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «E-BINLIT-4-SOME» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "E-BINLIT-4-SOME") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «CTX-LOCALTY-C» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "CTX-LOCALTY-C") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «CTX-LOCALTY-L» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "CTX-LOCALTY-L") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «CTX-LOCALTY-S» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "CTX-LOCALTY-S") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «CTX-LOCALTY-NIL» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "CTX-LOCALTY-NIL") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «CTX-LOCALVAL-L» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "CTX-LOCALVAL-L") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «CTX-LOCALVAL-C» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "CTX-LOCALVAL-C") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «CTX-LOCALVAL-S» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "CTX-LOCALVAL-S") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «CTX-LOCALVAL-NIL» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "CTX-LOCALVAL-NIL") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OPT-MAPLIFT-NONE» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OPT-MAPLIFT-NONE") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OPT-MAPLIFT-SOME» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OPT-MAPLIFT-SOME") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OPT-MAPLIFT2-NONE» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OPT-MAPLIFT2-NONE") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OPT-MAPLIFT2-SOME» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OPT-MAPLIFT2-SOME") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OPT-ISNONE-NONE» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OPT-ISNONE-NONE") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OPT-ISNONE-SOME» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OPT-ISNONE-SOME") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OPT-ISSOME-NONE» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OPT-ISSOME-NONE") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OPT-ISSOME-SOME» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OPT-ISSOME-SOME") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OPT-GETD-NONE» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OPT-GETD-NONE") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OPT-GETD-SOME» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OPT-GETD-SOME") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OS-GET-NIL» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OS-GET-NIL") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OS-GET-Z» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OS-GET-Z") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OS-GET-S» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OS-GET-S") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OS-SET-NIL» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OS-SET-NIL") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OS-SET-Z» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OS-SET-Z") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OS-SET-S» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OS-SET-S") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OS-GETD» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OS-GETD") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OS-REPLICATE-Z» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OS-REPLICATE-Z") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «OS-REPLICATE-S» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "OS-REPLICATE-S") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «LOWERBY-Z» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "LOWERBY-Z") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

theorem «LOWERBY-S» [Term.Heads S h] :
    ValSoundW S H (kernel_row% "LOWERBY-S") := by
  row_intro; term_heads
  kclose [Term.tag, Bool.beq_eq_decide_eq, Term.eqB_eq_false_of_tag, Term.spine_of_tag,
    Term.fst_spine_cons, Term.headsDiffer_eq, Term.differ, Term.differ_co, Term.differ_oc,
    Term.differ_oo, Term.constNil, Term.constNil_of_tag, Term.opHead, Term.opHead_of_tag,
    Term.binLit, Term.binLit_of_tag, Term.binLit_app_of_tag, Term.binLit_app_lit_of_tag,
    Term.binLit_app_app, Term.binLit4, Term.binLit4_of_tag, Expr.liftN, Lean4Lean.liftVar,
    Expr.lift, Expr.inst, Expr.instVar, Expr.instL, Expr.LevelWF, Expr.ClosedN, Expr.eqB, litEqB,
    Read.name_eqB, spine, Expr.appN, Expr.hasLooseBVar, etaExpand, List.range_eq_range',
    List.range'_succ, localTy?, localVal?, lowerBy, Prim.compare_succ, Prim.eq_compare_iff,
    Prim.lt_compare_iff, Prim.gt_compare_iff, List.getD_eq_getElem?_getD, Nat.lt_asymm,
    Nat.ne_of_gt, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt, List.replicate_succ]

end Rows

end Mettapedia.Languages.Lean.KernelModule
