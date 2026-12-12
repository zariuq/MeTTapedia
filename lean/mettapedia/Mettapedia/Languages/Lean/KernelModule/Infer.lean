module

public import Mettapedia.Languages.Lean.KernelModule.Eta

/-!
# Inference and the sort of a type

Type inference (`infer`), inference as a sort oracle (`inferSort`), the sort of a type by the
checker (`sortRes`, `sortChecked`, `sortOf`), and the sort oracle the block check applies
(`so.ap`), read as the function it stands for (`Read.sortOracle`). Each head and each continuation
the module builds for them computes the specification's function of the same name from that point
on.

The module infers a former at a time and takes each former a step at a time. The steps are named
here, each by the cases of the specification (`inferApp`, `inferLam`, `inferPi`, `inferLet`,
`inferConst`, `inferNatRec`, `inferStrRec`), and a lemma says that past the fuel the
specification's inference is the step at the term's former (`infer_succ`, `infer_of_pos`). The
literals are inferred at the names the host gives for `Nat`, `String` and their constructors; a
step's specification speaks only of names of the shape it uses, as in `Cong`.
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Infer

/-- The type of a sort, given whether its level is well formed (`infer`). -/
def sortType (b : Bool) (l : VLevel) : Option Expr :=
  if b then some (.sort (.succ l)) else none

/-- Whether the record of a constant admits it at the levels `ls`, at `U` universe parameters and
the safety `safety` (`infer`). -/
def inferConstOK (U : ℕ) (safety : DefinitionSafety) (ls : List VLevel) (ci : ConstInfo) :
    Bool :=
  decide (constAllowed safety ci) && (decide (ci.type.LevelWF ci.uvars) &&
    (decide (∀ l ∈ ls, l.WF U) && decide (ls.length = ci.uvars)))

/-- The type of a constant at the levels `ls`, given whether its record admits it (`infer`). -/
def inferConst1 (b : Bool) (t : Expr) (ls : List VLevel) : Option Expr :=
  if b then some (t.instL ls) else none

/-- Inference at a constant, from its record if any (`infer`). -/
def inferConst (U : ℕ) (safety : DefinitionSafety) (ls : List VLevel) :
    Option ConstInfo → Option Expr
  | some ci => inferConst1 (inferConstOK U safety ls ci) ci.type ls
  | none => none

/-- Inference at an application, at the type inferred for the argument `a`, given the domain `A`
and the codomain `B` of the function's type (`infer`). -/
def inferArg (A B a : Expr) : Option Expr → Option Expr
  | some T => if T.eqB A then some (B.inst a) else none
  | none => none

/-- Inference at an application, at the type inferred for the function (`infer`). -/
def inferApp (inf : List LocalDecl → Expr → Option Expr) (Γ : List LocalDecl) (a : Expr) :
    Option Expr → Option Expr
  | some (.forallE A B) => inferArg A B a (inf Γ a)
  | _ => none

/-- Inference at an abstraction, given whether the type of its domain is a sort (`infer`). -/
def inferLam1 (c : Bool) (inf : List LocalDecl → Expr → Option Expr) (Γ : List LocalDecl)
    (A b : Expr) : Option Expr :=
  if c then (inf (.cdecl A :: Γ) b).map (.forallE A) else none

/-- Inference at an abstraction, at the type inferred for its domain (`infer`). -/
def inferLam (inf : List LocalDecl → Expr → Option Expr) (Γ : List LocalDecl) (A b : Expr) :
    Option Expr → Option Expr
  | some T => inferLam1 (decide (Term.tag T = 1)) inf Γ A b
  | none => none

/-- Inference at a product, at the type inferred for its body, given the sort of its domain
(`infer`). -/
def inferPi2 (u : VLevel) : Option Expr → Option Expr
  | some (.sort v) => some (.sort (.imax u v))
  | _ => none

/-- Inference at a product, at the types inferred for its domain and its body (`infer`). -/
def inferPi : Option Expr → Option Expr → Option Expr
  | some (.sort u), o => inferPi2 u o
  | _, _ => none

/-- Inference at a definition, given whether its value has its type: the type of the body, with
the value for the bound variable (`infer`). -/
def inferLet4 (c : Bool) (inf : List LocalDecl → Expr → Option Expr) (Γ : List LocalDecl)
    (A v b : Expr) : Option Expr :=
  if c then (inf (.ldecl A v :: Γ) b).map (·.inst v) else none

/-- Inference at a definition, at the type inferred for its value (`infer`). -/
def inferLet3 (inf : List LocalDecl → Expr → Option Expr) (Γ : List LocalDecl) (A v b : Expr) :
    Option Expr → Option Expr
  | some T => inferLet4 (T.eqB A) inf Γ A v b
  | none => none

/-- Inference at a definition, given whether the type of its type is a sort (`infer`). -/
def inferLet2 (c : Bool) (inf : List LocalDecl → Expr → Option Expr) (Γ : List LocalDecl)
    (A v b : Expr) : Option Expr :=
  if c then inferLet3 inf Γ A v b (inf Γ v) else none

/-- Inference at a definition, at the type inferred for its type (`infer`). -/
def inferLet1 (inf : List LocalDecl → Expr → Option Expr) (Γ : List LocalDecl) (A v b : Expr) :
    Option Expr → Option Expr
  | some T => inferLet2 (decide (Term.tag T = 1)) inf Γ A v b
  | none => none

/-- Inference at a definition, with the extensions when `ext` (`infer`). -/
def inferLet (ext : Bool) (inf : List LocalDecl → Expr → Option Expr) (Γ : List LocalDecl)
    (A v b : Expr) : Option Expr :=
  if ext then inferLet1 inf Γ A v b (inf Γ A) else none

/-- The type `t`, if it is the type inferred (`infer`). -/
def inferIs (t : Expr) : Option Expr → Option Expr
  | some T => if T.eqB t then some t else none
  | none => none

/-- Inference at a natural-number literal once the record of the type is checked, at the names of
`Nat`, `Nat.zero` and `Nat.succ` (`infer`). -/
def inferNatTyped (b : Bool) (inf : Expr → Option Expr) (nN nZ nS : Name) (n : ℕ) :
    Option Expr :=
  if b then inferIs (.const nN []) (inf (Answers.natCtorOf nZ nS n)) else none

/-- Inference at a natural-number literal, from the record of the type if any (`infer`). -/
def inferNatRec (ext : Bool) (inf : Expr → Option Expr) (nN nZ nS : Name) (n : ℕ) :
    Option ConstInfo → Option Expr
  | some ci =>
    inferNatTyped (ext && decide (ci = .inductInfo nN 0 (.sort (.succ .zero)) 0 0 0 [nN] [nZ, nS]
      true false false)) inf nN nZ nS n
  | none => none

/-- Inference at a string literal once the record of the type is checked, at the names of
`String`, `String.ofList`, `Char`, `Char.ofNat`, `List.nil` and `List.cons` (`infer`). -/
def inferStrTyped (b : Bool) (inf : Expr → Option Expr) (nS nOL nC nCO nLN nLC : Name)
    (s : String) : Option Expr :=
  if b then inferIs (.const nS []) (inf (Cong.strCtorWith nOL nC nCO nLN nLC s)) else none

/-- Inference at a string literal, from the record of the type if any (`infer`). -/
def inferStrRec (ext : Bool) (safety : DefinitionSafety) (inf : Expr → Option Expr)
    (nS nOL nC nCO nLN nLC : Name) (s : String) : Option ConstInfo → Option Expr
  | some ci =>
    inferStrTyped (ext && decide (constAllowed safety ci)) inf nS nOL nC nCO nLN nLC s
  | none => none

/-- Inference past the fuel, with `inf` the inference at the fuel left: the specification's case
for the term's former, by the steps above (`infer`). -/
def inferStep (ext : Bool) (E : Env) (U : ℕ) (safety : DefinitionSafety)
    (inf : List LocalDecl → Expr → Option Expr) (Γ : List LocalDecl) : Expr → Option Expr
  | .bvar i => localTy? Γ i
  | .sort l => sortType (decide (l.WF U)) l
  | .const c ls => inferConst U safety ls (E.lookup c)
  | .app f a => inferApp inf Γ a (inf Γ f)
  | .lam A b => inferLam inf Γ A b (inf Γ A)
  | .forallE A b => inferPi (inf Γ A) (inf (.cdecl A :: Γ) b)
  | .letE A v b => inferLet ext inf Γ A v b
  | .lit (.natVal n) =>
    inferNatRec ext (inf Γ) natName natZeroName natSuccName n (E.lookup natName)
  | .lit (.strVal s) =>
    inferStrRec ext safety (inf Γ) stringName stringOfListName charName charOfNatName listNilName
      listConsName s (E.lookup stringName)
  | .proj _ _ _ => none

/-- Inference as a sort oracle, at the type inferred: its sort, a refusal of a type that is not a
sort, or no answer when inference computes no type (`inferSort`). -/
def inferSortOf : Option Expr → Res VLevel
  | some (.sort u) => .ok u
  | some _ => .no
  | none => .out

/-- The sort of a type in the context `Γ`, by the checker: the type compares with itself at a type
that converts to a sort (`sortOf`, `sortRes`). -/
def sortOfCtx (rec : Task → Res Expr) (Γ : List LocalDecl) (T : Expr) : Res VLevel :=
  (rec (.synth Γ T T)).bind fun S => toSort rec Γ S

def chkInfer (h : Host) : HeadSpec
  | [k, f, g, e], w =>
    ∀ K Fu Γ E, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h e = some E → Read.opt (Read.expr h) w = some (infer K.ext K.E K.U K.safety Fu Γ E)
  | _, _ => False

def chkInferAtSort (h : Host) : HeadSpec
  | [b, l], w =>
    ∀ B L, Read.bool b = some B → Read.level l = some L →
      Read.opt (Read.expr h) w = some (sortType B L)
  | _, _ => False

def chkInferConst (h : Host) : HeadSpec
  | [o, u, s, ls], w =>
    ∀ O U Sf Ls, Read.opt (Read.ci h) o = some O → Read.nat u = some U → Read.safety s = some Sf →
      Read.levels ls = some Ls → Read.opt (Read.expr h) w = some (inferConst U Sf Ls O)
  | _, _ => False

def chkInferConst1 (h : Host) : HeadSpec
  | [b, t, ls], w =>
    ∀ B T Ls, Read.bool b = some B → Read.expr h t = some T → Read.levels ls = some Ls →
      Read.opt (Read.expr h) w = some (inferConst1 B T Ls)
  | _, _ => False

def chkInferApp (h : Host) : HeadSpec
  | [o, k, f, g, a], w =>
    ∀ O K Fu Γ A, Read.opt (Read.expr h) o = some O → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.opt (Read.expr h) w = some (inferApp (infer K.ext K.E K.U K.safety Fu) Γ A O)
  | _, _ => False

/-- Inference at an application, given whether the type inferred for the function is a product. -/
def chkInferApp1 (h : Host) : HeadSpec
  | [b, t, k, f, g, a], w =>
    ∀ B T K Fu Γ A, Read.bool b = some B → Read.expr h t = some T → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h a = some A →
      B = decide (Term.tag T = 5) →
      Read.opt (Read.expr h) w = some (inferApp (infer K.ext K.E K.U K.safety Fu) Γ A (some T))
  | _, _ => False

def chkInferApp2 (h : Host) : HeadSpec
  | [o, ty, bt, a], w =>
    ∀ O At Bt A, Read.opt (Read.expr h) o = some O → Read.expr h ty = some At →
      Read.expr h bt = some Bt → Read.expr h a = some A →
      Read.opt (Read.expr h) w = some (inferArg At Bt A O)
  | _, _ => False

def chkInferApp3 (h : Host) : HeadSpec
  | [c, bt, a], w =>
    ∀ C Bt A, Read.bool c = some C → Read.expr h bt = some Bt → Read.expr h a = some A →
      Read.opt (Read.expr h) w = some (if C then some (Bt.inst A) else none)
  | _, _ => False

def chkInferLam (h : Host) : HeadSpec
  | [o, k, f, g, a, bd], w =>
    ∀ O K Fu Γ A Bd, Read.opt (Read.expr h) o = some O → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.expr h bd = some Bd →
      Read.opt (Read.expr h) w = some (inferLam (infer K.ext K.E K.U K.safety Fu) Γ A Bd O)
  | _, _ => False

def chkInferLam1 (h : Host) : HeadSpec
  | [c, k, f, g, a, bd], w =>
    ∀ C K Fu Γ A Bd, Read.bool c = some C → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h bd = some Bd →
      Read.opt (Read.expr h) w = some (inferLam1 C (infer K.ext K.E K.U K.safety Fu) Γ A Bd)
  | _, _ => False

def chkInferLam2 (h : Host) : HeadSpec
  | [o, a], w =>
    ∀ O A, Read.opt (Read.expr h) o = some O → Read.expr h a = some A →
      Read.opt (Read.expr h) w = some (O.map (.forallE A))
  | _, _ => False

def chkInferPi (h : Host) : HeadSpec
  | [o1, o2], w =>
    ∀ O1 O2, Read.opt (Read.expr h) o1 = some O1 → Read.opt (Read.expr h) o2 = some O2 →
      Read.opt (Read.expr h) w = some (inferPi O1 O2)
  | _, _ => False

/-- Inference at a product, given whether the type inferred for its domain is a sort. -/
def chkInferPi1 (h : Host) : HeadSpec
  | [c, t, o], w =>
    ∀ C T O, Read.bool c = some C → Read.expr h t = some T → Read.opt (Read.expr h) o = some O →
      C = decide (Term.tag T = 1) → Read.opt (Read.expr h) w = some (inferPi (some T) O)
  | _, _ => False

def chkInferPi2 (h : Host) : HeadSpec
  | [o, l], w =>
    ∀ O L, Read.opt (Read.expr h) o = some O → Read.level l = some L →
      Read.opt (Read.expr h) w = some (inferPi2 L O)
  | _, _ => False

/-- Inference at a product, given whether the type inferred for its body is a sort. -/
def chkInferPi3 (h : Host) : HeadSpec
  | [c, l, t], w =>
    ∀ C L T, Read.bool c = some C → Read.level l = some L → Read.expr h t = some T →
      C = decide (Term.tag T = 1) → Read.opt (Read.expr h) w = some (inferPi2 L (some T))
  | _, _ => False

def chkInferLet (h : Host) : HeadSpec
  | [x, k, f, g, a, v, bd], w =>
    ∀ X K Fu Γ A V Bd, Read.bool x = some X → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h v = some V →
      Read.expr h bd = some Bd →
      Read.opt (Read.expr h) w = some (inferLet X (infer K.ext K.E K.U K.safety Fu) Γ A V Bd)
  | _, _ => False

def chkInferLet1 (h : Host) : HeadSpec
  | [o, k, f, g, a, v, bd], w =>
    ∀ O K Fu Γ A V Bd, Read.opt (Read.expr h) o = some O → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.expr h v = some V → Read.expr h bd = some Bd →
      Read.opt (Read.expr h) w = some (inferLet1 (infer K.ext K.E K.U K.safety Fu) Γ A V Bd O)
  | _, _ => False

def chkInferLet2 (h : Host) : HeadSpec
  | [c, k, f, g, a, v, bd], w =>
    ∀ C K Fu Γ A V Bd, Read.bool c = some C → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h v = some V →
      Read.expr h bd = some Bd →
      Read.opt (Read.expr h) w = some (inferLet2 C (infer K.ext K.E K.U K.safety Fu) Γ A V Bd)
  | _, _ => False

def chkInferLet3 (h : Host) : HeadSpec
  | [o, k, f, g, a, v, bd], w =>
    ∀ O K Fu Γ A V Bd, Read.opt (Read.expr h) o = some O → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h a = some A →
      Read.expr h v = some V → Read.expr h bd = some Bd →
      Read.opt (Read.expr h) w = some (inferLet3 (infer K.ext K.E K.U K.safety Fu) Γ A V Bd O)
  | _, _ => False

def chkInferLet4 (h : Host) : HeadSpec
  | [c, k, f, g, a, v, bd], w =>
    ∀ C K Fu Γ A V Bd, Read.bool c = some C → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h v = some V →
      Read.expr h bd = some Bd →
      Read.opt (Read.expr h) w = some (inferLet4 C (infer K.ext K.E K.U K.safety Fu) Γ A V Bd)
  | _, _ => False

def chkInferLet5 (h : Host) : HeadSpec
  | [o, v], w =>
    ∀ O V, Read.opt (Read.expr h) o = some O → Read.expr h v = some V →
      Read.opt (Read.expr h) w = some (O.map (·.inst V))
  | _, _ => False

def chkInferNat (h : Host) : HeadSpec
  | [o, k, f, g, n], w =>
    ∀ nN nZ nS _Ns K Fu Γ N, Read.opt (Read.names h) o = some (some (nN :: nZ :: nS :: _Ns)) →
      Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ → Read.num n = some N →
      Read.opt (Read.expr h) w =
        some (inferNatRec K.ext (infer K.ext K.E K.U K.safety Fu Γ) nN nZ nS N (K.E.lookup nN))
  | _, _ => False

def chkInferNat1 (h : Host) : HeadSpec
  | [o, ns, k, f, g, n], w =>
    ∀ O nN nZ nS _Ns K Fu Γ N, Read.opt (Read.ci h) o = some O →
      Read.names h ns = some (nN :: nZ :: nS :: _Ns) → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.num n = some N →
      Read.opt (Read.expr h) w =
        some (inferNatRec K.ext (infer K.ext K.E K.U K.safety Fu Γ) nN nZ nS N O)
  | _, _ => False

def chkInferNat2 (h : Host) : HeadSpec
  | [c, ns, k, f, g, n], w =>
    ∀ C nN nZ nS _Ns K Fu Γ N, Read.bool c = some C →
      Read.names h ns = some (nN :: nZ :: nS :: _Ns) → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.num n = some N →
      Read.opt (Read.expr h) w =
        some (inferNatTyped C (infer K.ext K.E K.U K.safety Fu Γ) nN nZ nS N)
  | _, _ => False

def chkInferNat3 (h : Host) : HeadSpec
  | [p, k, f, g], w =>
    ∀ P K Fu Γ, Read.pair (Read.expr h) (Read.expr h) p = some P → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.opt (Read.expr h) w = some (inferIs P.2 (infer K.ext K.E K.U K.safety Fu Γ P.1))
  | _, _ => False

def chkInferStr (h : Host) : HeadSpec
  | [o, k, f, g, t], w =>
    ∀ nS nOL nC nCO _nL nLN nLC _Ns K Fu Γ T,
      Read.opt (Read.names h) o = some (some (nS :: nOL :: nC :: nCO :: _nL :: nLN :: nLC :: _Ns)) →
      Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ → Read.text h t = some T →
      Read.opt (Read.expr h) w =
        some (inferStrRec K.ext K.safety (infer K.ext K.E K.U K.safety Fu Γ) nS nOL nC nCO nLN nLC
          T (K.E.lookup nS))
  | _, _ => False

def chkInferStr1 (h : Host) : HeadSpec
  | [o, ns, k, f, g, t], w =>
    ∀ O nS nOL nC nCO _nL nLN nLC _Ns K Fu Γ T, Read.opt (Read.ci h) o = some O →
      Read.names h ns = some (nS :: nOL :: nC :: nCO :: _nL :: nLN :: nLC :: _Ns) →
      Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ → Read.text h t = some T →
      Read.opt (Read.expr h) w =
        some (inferStrRec K.ext K.safety (infer K.ext K.E K.U K.safety Fu Γ) nS nOL nC nCO nLN nLC
          T O)
  | _, _ => False

def chkInferStr2 (h : Host) : HeadSpec
  | [c, ns, k, f, g, t], w =>
    ∀ C nS nOL nC nCO _nL nLN nLC _Ns K Fu Γ T, Read.bool c = some C →
      Read.names h ns = some (nS :: nOL :: nC :: nCO :: _nL :: nLN :: nLC :: _Ns) →
      Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ → Read.text h t = some T →
      Read.opt (Read.expr h) w =
        some (inferStrTyped C (infer K.ext K.E K.U K.safety Fu Γ) nS nOL nC nCO nLN nLC T)
  | _, _ => False

def chkInferIs (h : Host) : HeadSpec
  | [o, t], w =>
    ∀ O T, Read.opt (Read.expr h) o = some O → Read.expr h t = some T →
      Read.opt (Read.expr h) w = some (inferIs T O)
  | _, _ => False

def chkInferIs1 (h : Host) : HeadSpec
  | [c, t], w =>
    ∀ C T, Read.bool c = some C → Read.expr h t = some T →
      Read.opt (Read.expr h) w = some (if C then some T else none)
  | _, _ => False

def chkInferSort (h : Host) : HeadSpec
  | [k, f, g, t], w =>
    ∀ K Fu Γ T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T →
      Read.res Read.level w = some (inferSortOf (infer K.ext K.E K.U K.safety Fu Γ T))
  | _, _ => False

def chkInferSort1 (h : Host) : HeadSpec
  | [o], w => ∀ O, Read.opt (Read.expr h) o = some O → Read.res Read.level w = some (inferSortOf O)
  | _, _ => False

/-- Inference as a sort oracle, given whether the type inferred is a sort. -/
def chkInferSort2 (h : Host) : HeadSpec
  | [c, t], w =>
    ∀ C T, Read.bool c = some C → Read.expr h t = some T → C = decide (Term.tag T = 1) →
      Read.res Read.level w = some (inferSortOf (some T))
  | _, _ => False

def chkSortRes (h : Host) : HeadSpec
  | [k, f, t], w =>
    ∀ K Fu T, Read.kx h k = some K → Read.num f = some Fu → Read.expr h t = some T →
      Read.res Read.level w = some (sortRes K.ext K.pg K.E K.eqL K.arithL K.U K.safety Fu T)
  | _, _ => False

def chkSortChecked (h : Host) : HeadSpec
  | [k, f, t], w =>
    ∀ K Fu T, Read.kx h k = some K → Read.num f = some Fu → Read.expr h t = some T →
      Read.opt Read.level w = some (sortChecked K.ext K.pg K.E K.eqL K.arithL K.U K.safety Fu T)
  | _, _ => False

def chkSortOf (h : Host) : HeadSpec
  | [k, f, g, t], w =>
    ∀ K Fu Γ T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T → Read.res Read.level w = some (sortOfCtx (Conv.runK K Fu) Γ T)
  | _, _ => False

/-- A sort oracle applied to a number of universe parameters, a context and a type. -/
def soAp (h : Host) : HeadSpec
  | [so, u, g, a], w =>
    ∀ SO U G A, Read.sortOracle h so = some SO → Read.nat u = some U → Read.exprs h g = some G →
      Read.expr h a = some A → Read.res Read.level w = some (SO U G A)
  | _, _ => False

/-- After the type of the type in `sortRes`. -/
def kSortRes (h : Host) : HeadSpec
  | [k, f, s], w =>
    ∀ K Fu S, Read.kx h k = some K → Read.num f = some Fu → Read.expr h s = some S →
      Read.res Read.level w = some (toSort (Conv.runK K Fu) [] S)
  | _, _ => False

/-- After the type of the type in `sortOf`. -/
def kSortOf (h : Host) : HeadSpec
  | [k, f, g, s], w =>
    ∀ K Fu Γ S, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h s = some S → Read.res Read.level w = some (toSort (Conv.runK K Fu) Γ S)
  | _, _ => False

theorem infer_zero (ext : Bool) (E : Env) (U : ℕ) (safety : DefinitionSafety)
    (Γ : List LocalDecl) (e : Expr) : infer ext E U safety 0 Γ e = none := by
  cases e <;> rfl

theorem inferConstOK_eq (U : ℕ) (safety : DefinitionSafety) (ls : List VLevel) (ci : ConstInfo) :
    inferConstOK U safety ls ci = decide (constAllowed safety ci ∧ ci.type.LevelWF ci.uvars ∧
      (∀ l ∈ ls, l.WF U) ∧ ls.length = ci.uvars) := by
  simp only [inferConstOK, Bool.decide_and]

/-- The record of `Nat` checked as the specification checks it (`ConstInfo.isNatInductB`). -/
theorem decide_eq_natInduct (ci : ConstInfo) :
    decide (ci = .inductInfo natName 0 (.sort (.succ .zero)) 0 0 0 [natName]
      [natZeroName, natSuccName] true false false) = ci.isNatInductB := by
  rw [Consts.isNatInductB_eq]
  rfl

section Succ

variable (ext : Bool) (E : Env) (U : ℕ) (safety : DefinitionSafety) (fuel : ℕ)
  (Γ : List LocalDecl)

theorem infer_succ_sort (l : VLevel) :
    infer ext E U safety (fuel + 1) Γ (.sort l) = sortType (decide (l.WF U)) l := by
  by_cases hl : l.WF U <;> simp [infer, sortType, hl]

theorem infer_succ_const (c : Name) (ls : List VLevel) :
    infer ext E U safety (fuel + 1) Γ (.const c ls) = inferConst U safety ls (E.lookup c) := by
  simp only [infer]
  generalize E.lookup c = o
  rcases o with _ | ci
  · rfl
  · dsimp only [inferConst, inferConst1]
    rw [inferConstOK_eq]
    by_cases hc : constAllowed safety ci ∧ ci.type.LevelWF ci.uvars ∧ (∀ l ∈ ls, l.WF U) ∧
        ls.length = ci.uvars
    · rw [ite_eq_left hc, ite_eq_left (decide_eq_true hc)]
    · rw [ite_eq_right hc, ite_eq_right fun hd => hc (of_decide_eq_true hd)]

theorem infer_succ_app (f a : Expr) :
    infer ext E U safety (fuel + 1) Γ (.app f a) =
      inferApp (infer ext E U safety fuel) Γ a (infer ext E U safety fuel Γ f) := by
  simp only [infer]
  generalize infer ext E U safety fuel Γ f = o
  rcases o with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> try rfl
  rename_i A B
  simp only [inferApp]
  generalize infer ext E U safety fuel Γ a = o
  rcases o with _ | T
  · simp [inferArg]
  · by_cases hT : T = A <;> simp [inferArg, hT, Consts.eqB_eq_decide]

theorem infer_succ_lam (A b : Expr) :
    infer ext E U safety (fuel + 1) Γ (.lam A b) =
      inferLam (infer ext E U safety fuel) Γ A b (infer ext E U safety fuel Γ A) := by
  simp only [infer]
  generalize infer ext E U safety fuel Γ A = o
  rcases o with _ | (_ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _) <;> rfl

theorem infer_succ_pi (A b : Expr) :
    infer ext E U safety (fuel + 1) Γ (.forallE A b) =
      inferPi (infer ext E U safety fuel Γ A) (infer ext E U safety fuel (.cdecl A :: Γ) b) := by
  simp only [infer]
  generalize infer ext E U safety fuel Γ A = o₁
  generalize infer ext E U safety fuel (.cdecl A :: Γ) b = o₂
  rcases o₁ with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;>
    rcases o₂ with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

theorem infer_succ_let (A v b : Expr) :
    infer ext E U safety (fuel + 1) Γ (.letE A v b) =
      inferLet ext (infer ext E U safety fuel) Γ A v b := by
  simp only [infer, inferLet]
  cases ext
  · rfl
  · congr 1
    generalize infer true E U safety fuel Γ A = o
    rcases o with _ | (_ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _) <;> try rfl
    show _ = inferLet3 (infer true E U safety fuel) Γ A v b (infer true E U safety fuel Γ v)
    generalize infer true E U safety fuel Γ v = o
    rcases o with _ | T
    · simp [inferLet3]
    · by_cases hT : T = A <;> simp [inferLet3, inferLet4, hT, Consts.eqB_eq_decide]

theorem infer_succ_nat (n : ℕ) :
    infer ext E U safety (fuel + 1) Γ (.lit (.natVal n)) =
      inferNatRec ext (infer ext E U safety fuel Γ) natName natZeroName natSuccName n
        (E.lookup natName) := by
  simp only [infer]
  generalize E.lookup natName = o
  rcases o with _ | ci
  · rfl
  · simp only [inferNatRec, inferNatTyped, Answers.natCtorOf_eq, decide_eq_natInduct]
    generalize infer ext E U safety fuel Γ (natLitToConstructor n) = x
    generalize ci.isNatInductB = bN
    cases ext <;> cases bN <;> rcases x with _ | T
    all_goals first
      | (simp [inferIs]; done)
      | (by_cases hT : T = .const natName [] <;> simp [inferIs, hT, Consts.eqB_eq_decide])

theorem infer_succ_str (s : String) :
    infer ext E U safety (fuel + 1) Γ (.lit (.strVal s)) =
      inferStrRec ext safety (infer ext E U safety fuel Γ) stringName stringOfListName charName
        charOfNatName listNilName listConsName s (E.lookup stringName) := by
  simp only [infer]
  generalize E.lookup stringName = o
  rcases o with _ | ci
  · rfl
  · simp only [inferStrRec, inferStrTyped, Cong.strCtorWith, ← Consts.strLitToConstructor_eq]
    generalize infer ext E U safety fuel Γ (strLitToConstructor s) = x
    rcases x with _ | T
    · simp [inferIs]
    · by_cases hT : T = .const stringName [] <;> simp [inferIs, hT, Consts.eqB_eq_decide]

/-- Past the fuel, inference is its step at the term's former. -/
theorem infer_succ (e : Expr) :
    infer ext E U safety (fuel + 1) Γ e =
      inferStep ext E U safety (infer ext E U safety fuel) Γ e := by
  cases e with
  | sort l => exact infer_succ_sort ext E U safety fuel Γ l
  | const c ls => exact infer_succ_const ext E U safety fuel Γ c ls
  | app f a => exact infer_succ_app ext E U safety fuel Γ f a
  | lam A b => exact infer_succ_lam ext E U safety fuel Γ A b
  | forallE A b => exact infer_succ_pi ext E U safety fuel Γ A b
  | letE A v b => exact infer_succ_let ext E U safety fuel Γ A v b
  | lit l =>
    cases l with
    | natVal n => exact infer_succ_nat ext E U safety fuel Γ n
    | strVal s => exact infer_succ_str ext E U safety fuel Γ s
  | _ => rfl

end Succ

/-- At positive fuel, inference is its step at the term's former, with one less fuel. -/
theorem infer_of_pos {ext : Bool} {E : Env} {U : ℕ} {safety : DefinitionSafety} {fuel : ℕ}
    (hf : 0 < fuel) (Γ : List LocalDecl) (e : Expr) :
    infer ext E U safety fuel Γ e =
      inferStep ext E U safety (infer ext E U safety (fuel - 1)) Γ e := by
  cases fuel with
  | zero => exact absurd hf (Nat.lt_irrefl 0)
  | succ m => exact infer_succ ext E U safety m Γ e

theorem inferApp_of_tag {inf : List LocalDecl → Expr → Option Expr} {Γ : List LocalDecl}
    {a T : Expr} (h : ¬Term.tag T = 5) : inferApp inf Γ a (some T) = none := by
  rcases T with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> first | rfl | exact absurd rfl h

theorem inferPi_of_tag {T : Expr} {o : Option Expr} (h : ¬Term.tag T = 1) :
    inferPi (some T) o = none := by
  rcases T with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> first | rfl | exact absurd rfl h

theorem inferPi2_of_tag {u : VLevel} {T : Expr} (h : ¬Term.tag T = 1) :
    inferPi2 u (some T) = none := by
  rcases T with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> first | rfl | exact absurd rfl h

theorem inferSortOf_of_tag {T : Expr} (h : ¬Term.tag T = 1) : inferSortOf (some T) = .no := by
  rcases T with _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> first | rfl | exact absurd rfl h

/-- At the specification's contexts, the sort oracle by inference is `inferSortOf` at the type
inferred. -/
theorem inferSort_eq (ext : Bool) (E : Env) (safety : DefinitionSafety) (fuel U : ℕ)
    (Γ : List Expr) (A : Expr) :
    inferSort ext E safety fuel U Γ A =
      inferSortOf (infer ext E U safety fuel (Γ.map .cdecl) A) := by
  simp only [inferSort]
  generalize infer ext E U safety fuel (Γ.map .cdecl) A = o
  rcases o with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

theorem sortOf_eq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (safety : DefinitionSafety) (fuel U : ℕ) (Γ : List Expr) (A : Expr) :
    sortOf ext pg E eqL safety fuel U Γ A =
      sortOfCtx (run ext pg E eqL [] U safety fuel) (Γ.map .cdecl) A := rfl

theorem sortRes_eq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatLitArith.NatOp) (U : ℕ) (safety : DefinitionSafety) (fuel : ℕ) (T : Expr) :
    sortRes ext pg E eqL arithL U safety fuel T =
      sortOfCtx (run ext pg E eqL arithL U safety fuel) [] T := rfl

/-- The heads of `Infer` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) (F : KernelModule.Heads) : Prop where
  chkInfer : S "chk.infer" = Infer.chkInfer h
  chkInferAtSort : S "chk.infer.sort" = Infer.chkInferAtSort h
  chkInferConst : S "chk.infer.const" = Infer.chkInferConst h
  chkInferConst1 : S "chk.infer.const.1" = Infer.chkInferConst1 h
  chkInferApp : S "chk.infer.app" = Infer.chkInferApp h
  chkInferApp1 : S "chk.infer.app.1" = Infer.chkInferApp1 h
  chkInferApp2 : S "chk.infer.app.2" = Infer.chkInferApp2 h
  chkInferApp3 : S "chk.infer.app.3" = Infer.chkInferApp3 h
  chkInferLam : S "chk.infer.lam" = Infer.chkInferLam h
  chkInferLam1 : S "chk.infer.lam.1" = Infer.chkInferLam1 h
  chkInferLam2 : S "chk.infer.lam.2" = Infer.chkInferLam2 h
  chkInferPi : S "chk.infer.pi" = Infer.chkInferPi h
  chkInferPi1 : S "chk.infer.pi.1" = Infer.chkInferPi1 h
  chkInferPi2 : S "chk.infer.pi.2" = Infer.chkInferPi2 h
  chkInferPi3 : S "chk.infer.pi.3" = Infer.chkInferPi3 h
  chkInferLet : S "chk.infer.let" = Infer.chkInferLet h
  chkInferLet1 : S "chk.infer.let.1" = Infer.chkInferLet1 h
  chkInferLet2 : S "chk.infer.let.2" = Infer.chkInferLet2 h
  chkInferLet3 : S "chk.infer.let.3" = Infer.chkInferLet3 h
  chkInferLet4 : S "chk.infer.let.4" = Infer.chkInferLet4 h
  chkInferLet5 : S "chk.infer.let.5" = Infer.chkInferLet5 h
  chkInferNat : S "chk.infer.nat" = Infer.chkInferNat h
  chkInferNat1 : S "chk.infer.nat.1" = Infer.chkInferNat1 h
  chkInferNat2 : S "chk.infer.nat.2" = Infer.chkInferNat2 h
  chkInferNat3 : S "chk.infer.nat.3" = Infer.chkInferNat3 h
  chkInferStr : S "chk.infer.str" = Infer.chkInferStr h
  chkInferStr1 : S "chk.infer.str.1" = Infer.chkInferStr1 h
  chkInferStr2 : S "chk.infer.str.2" = Infer.chkInferStr2 h
  chkInferIs : S "chk.infer.is" = Infer.chkInferIs h
  chkInferIs1 : S "chk.infer.is.1" = Infer.chkInferIs1 h
  chkInferSort : S "chk.inferSort" = Infer.chkInferSort h
  chkInferSort1 : S "chk.inferSort.1" = Infer.chkInferSort1 h
  chkInferSort2 : S "chk.inferSort.2" = Infer.chkInferSort2 h
  chkSortRes : S "chk.sortRes" = Infer.chkSortRes h
  chkSortChecked : S "chk.sortChecked" = Infer.chkSortChecked h
  chkSortOf : S "chk.sortOf" = Infer.chkSortOf h
  soAp : S "so.ap" = Infer.soAp h
  kSortRes : F "k.sortRes" = Infer.kSortRes h
  kSortOf : F "k.sortOf" = Infer.kSortOf h

end Infer

set_option hygiene false in
/-- Rewrite the heads of `Infer` to their specifications, and unfold those. -/
macro "infer_heads" : tactic => `(tactic| try simp only [
  Infer.Heads.chkInfer (S := S) (h := h) (F := F),
  Infer.Heads.chkInferAtSort (S := S) (h := h) (F := F),
  Infer.Heads.chkInferConst (S := S) (h := h) (F := F),
  Infer.Heads.chkInferConst1 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferApp (S := S) (h := h) (F := F),
  Infer.Heads.chkInferApp1 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferApp2 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferApp3 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferLam (S := S) (h := h) (F := F),
  Infer.Heads.chkInferLam1 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferLam2 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferPi (S := S) (h := h) (F := F),
  Infer.Heads.chkInferPi1 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferPi2 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferPi3 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferLet (S := S) (h := h) (F := F),
  Infer.Heads.chkInferLet1 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferLet2 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferLet3 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferLet4 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferLet5 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferNat (S := S) (h := h) (F := F),
  Infer.Heads.chkInferNat1 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferNat2 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferNat3 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferStr (S := S) (h := h) (F := F),
  Infer.Heads.chkInferStr1 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferStr2 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferIs (S := S) (h := h) (F := F),
  Infer.Heads.chkInferIs1 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferSort (S := S) (h := h) (F := F),
  Infer.Heads.chkInferSort1 (S := S) (h := h) (F := F),
  Infer.Heads.chkInferSort2 (S := S) (h := h) (F := F),
  Infer.Heads.chkSortRes (S := S) (h := h) (F := F),
  Infer.Heads.chkSortChecked (S := S) (h := h) (F := F),
  Infer.Heads.chkSortOf (S := S) (h := h) (F := F), Infer.Heads.soAp (S := S) (h := h) (F := F),
  Infer.Heads.kSortRes (S := S) (h := h) (F := F),
  Infer.Heads.kSortOf (S := S) (h := h) (F := F), Infer.chkInfer, Infer.chkInferAtSort,
  Infer.chkInferConst, Infer.chkInferConst1, Infer.chkInferApp, Infer.chkInferApp1,
  Infer.chkInferApp2, Infer.chkInferApp3, Infer.chkInferLam, Infer.chkInferLam1,
  Infer.chkInferLam2, Infer.chkInferPi, Infer.chkInferPi1, Infer.chkInferPi2, Infer.chkInferPi3,
  Infer.chkInferLet, Infer.chkInferLet1, Infer.chkInferLet2, Infer.chkInferLet3,
  Infer.chkInferLet4, Infer.chkInferLet5, Infer.chkInferNat, Infer.chkInferNat1,
  Infer.chkInferNat2, Infer.chkInferNat3, Infer.chkInferStr, Infer.chkInferStr1,
  Infer.chkInferStr2, Infer.chkInferIs, Infer.chkInferIs1, Infer.chkInferSort,
  Infer.chkInferSort1, Infer.chkInferSort2, Infer.chkSortRes, Infer.chkSortChecked,
  Infer.chkSortOf, Infer.soAp, Infer.kSortRes, Infer.kSortOf, Answers.apF] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host} {F : KernelModule.Heads}

theorem «SORTRES» [Answers.Heads S h F] [Conv.Heads S h F] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "SORTRES") := by
  row_intro; answers_heads; conv_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.sortRes_eq,
    Infer.sortOfCtx, Conv.runK]

theorem «K-SORTRES» [Answers.Heads S h F] [Conv.Heads S h F] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "K-SORTRES") := by
  row_intro; answers_heads; conv_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «SORTCHECKED» [Answers.Heads S h F] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "SORTCHECKED") := by
  row_intro; answers_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Check.sortChecked]

theorem «SORTOF» [Answers.Heads S h F] [Conv.Heads S h F] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "SORTOF") := by
  row_intro; answers_heads; conv_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.sortOfCtx]

theorem «K-SORTOF» [Answers.Heads S h F] [Conv.Heads S h F] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "K-SORTOF") := by
  row_intro; answers_heads; conv_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFER-ZERO» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-ZERO") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.infer_of_pos,
    Infer.inferStep, Infer.infer_zero]

theorem «INFER-BVAR» [Term.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-BVAR") := by
  row_intro; term_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.infer_of_pos,
    Infer.inferStep, Infer.infer_zero]

theorem «INFER-SORT» [Level.Heads S] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-SORT") := by
  row_intro; level_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.infer_of_pos,
    Infer.inferStep, Infer.infer_zero]

theorem «INFER-SORT-T» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-SORT-T") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.sortType]

theorem «INFER-SORT-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-SORT-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.sortType]

theorem «INFER-CONST» [Consts.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-CONST") := by
  row_intro; consts_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.infer_of_pos,
    Infer.inferStep, Infer.infer_zero]

theorem «INFER-CONST-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-CONST-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferConst,
    Infer.inferConstOK]

theorem «INFER-CONST-SOME»
    [Prim.Heads S] [Level.Heads S] [Term.Heads S h] [Consts.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-CONST-SOME") := by
  row_intro; prim_heads; level_heads; term_heads; consts_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferConst,
    Infer.inferConstOK]

theorem «INFER-CONST-1-T» [Term.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-CONST-1-T") := by
  row_intro; term_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferConst1]

theorem «INFER-CONST-1-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-CONST-1-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferConst1]

theorem «INFER-APP» [Data.Heads S] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-APP") := by
  row_intro; data_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.infer_of_pos,
    Infer.inferStep, Infer.infer_zero]

theorem «INFER-APP-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-APP-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferApp]

theorem «INFER-APP-SOME» [Term.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-APP-SOME") := by
  row_intro; term_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferApp]

theorem «INFER-APP-1-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-APP-1-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferApp,
    Infer.inferApp_of_tag]

theorem «INFER-APP-1-T» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-APP-1-T") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferApp,
    Infer.inferApp_of_tag]

theorem «INFER-APP-2-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-APP-2-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferArg]

theorem «INFER-APP-2-SOME» [Term.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-APP-2-SOME") := by
  row_intro; term_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferArg]

theorem «INFER-APP-3-T» [Term.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-APP-3-T") := by
  row_intro; term_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFER-APP-3-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-APP-3-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFER-LAM» [Data.Heads S] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LAM") := by
  row_intro; data_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.infer_of_pos,
    Infer.inferStep, Infer.infer_zero]

theorem «INFER-LAM-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LAM-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLam]

theorem «INFER-LAM-SOME» [Term.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LAM-SOME") := by
  row_intro; term_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLam]

theorem «INFER-LAM-1-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LAM-1-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLam1]

theorem «INFER-LAM-1-T» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LAM-1-T") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLam1]

theorem «INFER-LAM-2-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LAM-2-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFER-LAM-2-SOME» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LAM-2-SOME") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFER-PI» [Data.Heads S] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-PI") := by
  row_intro; data_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.infer_of_pos,
    Infer.inferStep, Infer.infer_zero]

theorem «INFER-PI-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-PI-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferPi]

theorem «INFER-PI-SOME» [Term.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-PI-SOME") := by
  row_intro; term_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferPi]

theorem «INFER-PI-1-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-PI-1-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferPi,
    Infer.inferPi_of_tag]

theorem «INFER-PI-1-T» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-PI-1-T") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferPi,
    Infer.inferPi_of_tag]

theorem «INFER-PI-2-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-PI-2-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferPi2]

theorem «INFER-PI-2-SOME» [Term.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-PI-2-SOME") := by
  row_intro; term_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferPi2]

theorem «INFER-PI-3-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-PI-3-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferPi2,
    Infer.inferPi2_of_tag]

theorem «INFER-PI-3-T» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-PI-3-T") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferPi2,
    Infer.inferPi2_of_tag]

theorem «INFER-LET» [Data.Heads S] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LET") := by
  row_intro; data_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.infer_of_pos,
    Infer.inferStep, Infer.infer_zero]

theorem «INFER-LET-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LET-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLet]

theorem «INFER-LET-T» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LET-T") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLet]

theorem «INFER-LET-1-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LET-1-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLet1]

theorem «INFER-LET-1-SOME» [Term.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LET-1-SOME") := by
  row_intro; term_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLet1]

theorem «INFER-LET-2-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LET-2-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLet2]

theorem «INFER-LET-2-T» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LET-2-T") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLet2]

theorem «INFER-LET-3-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LET-3-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLet3]

theorem «INFER-LET-3-SOME» [Term.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LET-3-SOME") := by
  row_intro; term_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLet3]

theorem «INFER-LET-4-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LET-4-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLet4]

theorem «INFER-LET-4-T» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LET-4-T") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferLet4]

theorem «INFER-LET-5-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LET-5-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFER-LET-5-SOME» [Term.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-LET-5-SOME") := by
  row_intro; term_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFER-NAT» [Data.Heads S] [Consts.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-NAT") := by
  row_intro; data_heads; consts_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.infer_of_pos,
    Infer.inferStep, Infer.infer_zero]

theorem «INFER-NAT-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-NAT-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFER-NAT-SOME» [Consts.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-NAT-SOME") := by
  row_intro; consts_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFER-NAT-1-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-NAT-1-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferNatRec]

theorem «INFER-NAT-1-SOME» [Prim.Heads S] [Consts.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-NAT-1-SOME") := by
  row_intro; prim_heads; consts_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferNatRec]

theorem «INFER-NAT-2-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-NAT-2-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferNatTyped]

theorem «INFER-NAT-2-T» [Answers.Heads S h F] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-NAT-2-T") := by
  row_intro; answers_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferNatTyped]

theorem «INFER-NAT-3» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-NAT-3") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFER-STR» [Data.Heads S] [Consts.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-STR") := by
  row_intro; data_heads; consts_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.infer_of_pos,
    Infer.inferStep, Infer.infer_zero]

theorem «INFER-STR-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-STR-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFER-STR-SOME» [Consts.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-STR-SOME") := by
  row_intro; consts_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFER-STR-1-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-STR-1-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferStrRec]

theorem «INFER-STR-1-SOME» [Prim.Heads S] [Consts.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-STR-1-SOME") := by
  row_intro; prim_heads; consts_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferStrRec]

theorem «INFER-STR-2-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-STR-2-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferStrTyped,
    Cong.strCtorWith]

theorem «INFER-STR-2-T» [Consts.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-STR-2-T") := by
  row_intro; consts_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferStrTyped,
    Cong.strCtorWith]

theorem «INFER-PROJ» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-PROJ") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.infer_of_pos,
    Infer.inferStep, Infer.infer_zero]

theorem «INFER-IS-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-IS-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferIs]

theorem «INFER-IS-SOME» [Term.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-IS-SOME") := by
  row_intro; term_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferIs]

theorem «INFER-IS-1-T» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-IS-1-T") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFER-IS-1-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFER-IS-1-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFERSORT» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFERSORT") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide]

theorem «INFERSORT-1-NONE» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFERSORT-1-NONE") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferSortOf]

theorem «INFERSORT-1-SOME» [Term.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFERSORT-1-SOME") := by
  row_intro; term_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferSortOf]

theorem «INFERSORT-2-F» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFERSORT-2-F") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferSortOf,
    Infer.inferSortOf_of_tag]

theorem «INFERSORT-2-T» [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "INFERSORT-2-T") := by
  row_intro; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.inferSortOf,
    Infer.inferSortOf_of_tag]

theorem «SO-SORTOF» [Tel.Heads S h] [Infer.Heads S h F] :
    ValSoundW S H (kernel_row% "SO-SORTOF") := by
  row_intro; tel_heads; infer_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Consts.nameEqB_eq_decide, Infer.sortOf_eq, Conv.runK]

end Rows

end Mettapedia.Languages.Lean.KernelModule
