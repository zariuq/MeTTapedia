module

public import Mettapedia.Languages.Lean.KernelModule.Proj

/-!
# Congruence and literals

Two terms of the same former compared part by part (`cong`), a term against another at a type
(`closeJ`), and the literals read as their constructor forms (`natLitOK`, `strLitOK`). Each head
and each continuation the module builds for them computes the specification's function of the
same name from that point on.

The module asks its host for the names of `Nat` and `String` and of the constructors the literals
read as, and carries them along. The steps of `natLitOK` and `strLitOK` are named here at such
names (`natLitK`, `natLitTyped`, `natLitRec`, `strLitTyped`, `strLitRec`), and a lemma says the
specification's function is their composition at the specification's names (`natLitOK_eq`,
`strLitOK_eq`). A step's specification speaks only of names of the shape it uses: the host gives
the names of every key it is asked for.
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Cong

/-- `natLitOK` past the type of the zero, at the literal's value: a successor also needs the type
of the successor (`natLitOK`). The answer is the names the check came with. -/
def natLitK (rec : Task → Res Expr) (Γ : List LocalDecl) (nN nZ nS : Name) (ns : List Name) :
    ℕ → Res (List Name)
  | 0 => .ok (nN :: nZ :: nS :: ns)
  | _ + 1 =>
    (typedAt rec Γ (.const nS []) (.forallE (.const nN []) (.const nN []))).map fun _ =>
      nN :: nZ :: nS :: ns

/-- `natLitOK` once the record of the type is checked (`natLitOK`). -/
def natLitTyped (b : Bool) (rec : Task → Res Expr) (Γ : List LocalDecl) (nN nZ nS : Name)
    (ns : List Name) (n : ℕ) : Res (List Name) :=
  if b then
    (typedAt rec Γ (.const nZ []) (.const nN [])).bind fun _ => natLitK rec Γ nN nZ nS ns n
  else .no

/-- `natLitOK` from the record of the type, if any (`natLitOK`). -/
def natLitRec (ext : Bool) (rec : Task → Res Expr) (Γ : List LocalDecl) (nN nZ nS : Name)
    (ns : List Name) (n : ℕ) : Option ConstInfo → Res (List Name)
  | some ci =>
    natLitTyped (ext && decide (ci = .inductInfo nN 0 (.sort (.succ .zero)) 0 0 0 [nN] [nZ, nS]
      true false false)) rec Γ nN nZ nS ns n
  | none => .no

/-- The constructor form of a text, at names for `String.ofList`, `Char`, `Char.ofNat`, `List.nil`
and `List.cons` (`strLitToConstructor`). -/
def strCtorWith (nOL nC nCO nLN nLC : Name) (s : String) : Expr :=
  .app (.const nOL []) (Consts.charsWith nC nCO nLN nLC (s.toList.map Char.toNat))

/-- `strLitOK` once the record of the type is checked (`strLitOK`). -/
def strLitTyped (b : Bool) (rec : Task → Res Expr) (Γ : List LocalDecl)
    (nS nOL nC nCO nL nLN nLC : Name) (ns : List Name) (s : String) : Res (List Name) :=
  if b then
    (rec (.synth Γ (strCtorWith nOL nC nCO nLN nLC s) (strCtorWith nOL nC nCO nLN nLC s))).bind
      fun T => (conv rec Γ T (.const nS [])).map fun _ =>
        nS :: nOL :: nC :: nCO :: nL :: nLN :: nLC :: ns
  else .no

/-- `strLitOK` from the record of the type, if any (`strLitOK`). -/
def strLitRec (ext : Bool) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (nS nOL nC nCO nL nLN nLC : Name) (ns : List Name) (s : String) :
    Option ConstInfo → Res (List Name)
  | some ci =>
    strLitTyped (ext && decide (constAllowed safety ci)) rec Γ nS nOL nC nCO nL nLN nLC ns s
  | none => .no

def chkCong (h : Host) : HeadSpec
  | [k, f, g, a, b], w =>
    ∀ K Fu Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h b = some B →
      Read.res (Read.expr h) w = some (cong K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ A B)
  | _, _ => False

/-- Congruence, given whether the two terms have the same former. -/
def chkCong1 (h : Host) : HeadSpec
  | [c, k, f, g, a, b], w =>
    ∀ C K Fu Γ A B, Read.bool c = some C → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h b = some B →
      C = decide (Term.tag A = Term.tag B) →
      Read.res (Read.expr h) w = some (cong K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ A B)
  | _, _ => False

def chkCongNat (h : Host) : HeadSpec
  | [c, k, f, g, n], w =>
    ∀ C K Fu Γ N, Read.bool c = some C → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.num n = some N →
      Read.res (Read.expr h) w =
        some (if C then (natLitOK K.ext K.E (Conv.runK K Fu) Γ N).map (fun _ =>
          .const natName []) else .no)
  | _, _ => False

def chkCongStr (h : Host) : HeadSpec
  | [c, k, f, g, t], w =>
    ∀ C K Fu Γ T, Read.bool c = some C → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.text h t = some T →
      Read.res (Read.expr h) w =
        some (if C then (strLitOK K.ext K.E K.safety (Conv.runK K Fu) Γ T).map (fun _ =>
          .const stringName []) else .no)
  | _, _ => False

def chkCongBvar (h : Host) : HeadSpec
  | [c, g, i], w =>
    ∀ C Γ I, Read.bool c = some C → Read.ctx h g = some Γ → Read.nat i = some I →
      Read.res (Read.expr h) w = some (if C then .ofOption (localTy? Γ I) else .no)
  | _, _ => False

def chkCongSort (h : Host) : HeadSpec
  | [c, l, l2], w =>
    ∀ C L L2, Read.bool c = some C → Read.level l = some L → Read.level l2 = some L2 →
      Read.res (Read.expr h) w =
        some (if C then (if L ≈ L2 then .ok (.sort (.succ L)) else .no) else .no)
  | _, _ => False

def chkCongSortK (h : Host) : HeadSpec
  | [c, l], w =>
    ∀ C L, Read.bool c = some C → Read.level l = some L →
      Read.res (Read.expr h) w = some (if C then .ok (.sort (.succ L)) else .no)
  | _, _ => False

def chkCongConst (h : Host) : HeadSpec
  | [b, k, c, ls, ls2], w =>
    ∀ B K Cn Ls Ls2, Read.bool b = some B → Read.kx h k = some K → Read.name h c = some Cn →
      Read.levels ls = some Ls → Read.levels ls2 = some Ls2 →
      Read.res (Read.expr h) w =
        some (if B then .ofOption (constJ K.E K.U K.safety Cn Ls Ls2) else .no)
  | _, _ => False

def chkCongProj (h : Host) : HeadSpec
  | [c, k, f, g, tn, i, s, s2], w =>
    ∀ C K Fu Γ TN I S1 S2, Read.bool c = some C → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.name h tn = some TN → Read.nat i = some I →
      Read.expr h s = some S1 → Read.expr h s2 = some S2 →
      Read.res (Read.expr h) w =
        some (if C then projJ K.ext K.pg K.E K.U (Conv.runK K Fu) Γ TN I S1 S2 else .no)
  | _, _ => False

def chkCongLet (h : Host) : HeadSpec
  | [c, k, f, g, a, v, bd, a2, v2, b2], w =>
    ∀ C K Fu Γ A V Bd A2 V2 B2, Read.bool c = some C → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h a = some A → Read.expr h v = some V →
      Read.expr h bd = some Bd → Read.expr h a2 = some A2 → Read.expr h v2 = some V2 →
      Read.expr h b2 = some B2 →
      Read.res (Read.expr h) w =
        some (if C then (Conv.runK K Fu (.synth Γ A A2)).bind fun ST =>
          (toSort (Conv.runK K Fu) Γ ST).bind fun _ =>
          (Conv.runK K Fu (.synth Γ V V2)).bind fun T =>
          (conv (Conv.runK K Fu) Γ T A).bind fun _ =>
          (Conv.runK K Fu (.synth (.ldecl A V :: Γ) Bd B2)).map (·.inst V) else .no)
  | _, _ => False

def chkCloseJ (h : Host) : HeadSpec
  | [k, f, g, x, y, t], w =>
    ∀ K Fu Γ X Y T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h x = some X → Read.expr h y = some Y → Read.expr h t = some T →
      Read.res Read.unit w = some (closeJ K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ X Y T)
  | _, _ => False

/-- A term against another at a type, given whether the two are the same term. -/
def chkCloseJ1 (h : Host) : HeadSpec
  | [b, k, f, g, x, y, t], w =>
    ∀ B K Fu Γ X Y T, Read.bool b = some B → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.expr h x = some X → Read.expr h y = some Y →
      Read.expr h t = some T → B = X.eqB Y →
      Read.res Read.unit w = some (closeJ K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ X Y T)
  | _, _ => False

def chkNatLitOK (h : Host) : HeadSpec
  | [k, f, g, n], w =>
    ∀ K Fu Γ N, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.num n = some N →
      Read.res (Read.names h) w =
        some ((natLitOK K.ext K.E (Conv.runK K Fu) Γ N).map fun _ =>
          [natName, natZeroName, natSuccName])
  | _, _ => False

def chkNatLitOK1 (h : Host) : HeadSpec
  | [o, k, f, g, n], w =>
    ∀ nN nZ nS Ns K Fu Γ N, Read.opt (Read.names h) o = some (some (nN :: nZ :: nS :: Ns)) →
      Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ → Read.num n = some N →
      Read.res (Read.names h) w =
        some (natLitRec K.ext (Conv.runK K Fu) Γ nN nZ nS Ns N (K.E.lookup nN))
  | _, _ => False

def chkNatLitOK2 (h : Host) : HeadSpec
  | [o, ns, k, f, g, n], w =>
    ∀ O nN nZ nS Ns K Fu Γ N, Read.opt (Read.ci h) o = some O →
      Read.names h ns = some (nN :: nZ :: nS :: Ns) → Read.kx h k = some K → Read.num f = some Fu →
      Read.ctx h g = some Γ → Read.num n = some N →
      Read.res (Read.names h) w = some (natLitRec K.ext (Conv.runK K Fu) Γ nN nZ nS Ns N O)
  | _, _ => False

def chkNatLitOK3 (h : Host) : HeadSpec
  | [b, ns, k, f, g, n], w =>
    ∀ B nN nZ nS Ns K Fu Γ N, Read.bool b = some B → Read.names h ns = some (nN :: nZ :: nS :: Ns) →
      Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ → Read.num n = some N →
      Read.res (Read.names h) w = some (natLitTyped B (Conv.runK K Fu) Γ nN nZ nS Ns N)
  | _, _ => False

def chkStrLitOK (h : Host) : HeadSpec
  | [k, f, g, t], w =>
    ∀ K Fu Γ T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.text h t = some T →
      Read.res (Read.names h) w =
        some ((strLitOK K.ext K.E K.safety (Conv.runK K Fu) Γ T).map fun _ =>
          [stringName, stringOfListName, charName, charOfNatName, listName, listNilName,
            listConsName])
  | _, _ => False

def chkStrLitOK1 (h : Host) : HeadSpec
  | [o, k, f, g, t], w =>
    ∀ nS nOL nC nCO nL nLN nLC Ns K Fu Γ T,
      Read.opt (Read.names h) o = some (some (nS :: nOL :: nC :: nCO :: nL :: nLN :: nLC :: Ns)) →
      Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ → Read.text h t = some T →
      Read.res (Read.names h) w =
        some (strLitRec K.ext K.safety (Conv.runK K Fu) Γ nS nOL nC nCO nL nLN nLC Ns T (K.E.lookup
          nS))
  | _, _ => False

def chkStrLitOK2 (h : Host) : HeadSpec
  | [o, ns, k, f, g, t], w =>
    ∀ O nS nOL nC nCO nL nLN nLC Ns K Fu Γ T, Read.opt (Read.ci h) o = some O →
      Read.names h ns = some (nS :: nOL :: nC :: nCO :: nL :: nLN :: nLC :: Ns) →
      Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ → Read.text h t = some T →
      Read.res (Read.names h) w =
        some (strLitRec K.ext K.safety (Conv.runK K Fu) Γ nS nOL nC nCO nL nLN nLC Ns T O)
  | _, _ => False

def chkStrLitOK3 (h : Host) : HeadSpec
  | [b, ns, k, f, g, t], w =>
    ∀ B nS nOL nC nCO nL nLN nLC Ns K Fu Γ T, Read.bool b = some B →
      Read.names h ns = some (nS :: nOL :: nC :: nCO :: nL :: nLN :: nLC :: Ns) →
      Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ → Read.text h t = some T →
      Read.res (Read.names h) w =
        some (strLitTyped B (Conv.runK K Fu) Γ nS nOL nC nCO nL nLN nLC Ns T)
  | _, _ => False

/-- After the type of the function in `cong`. -/
def kCongApp (h : Host) : HeadSpec
  | [k, f, g, a, a2, t], w =>
    ∀ K Fu Γ A A2 T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h a2 = some A2 → Read.expr h t = some T →
      Read.res (Read.expr h) w = some (argJ (Conv.runK K Fu) Γ T A A2)
  | _, _ => False

/-- After the type of the domains in `cong`'s abstractions. -/
def kCongLam1 (h : Host) : HeadSpec
  | [k, f, g, a, bd, b2, st], w =>
    ∀ K Fu Γ A Bd B2 ST, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h bd = some Bd → Read.expr h b2 = some B2 →
      Read.expr h st = some ST →
      Read.res (Read.expr h) w =
        some ((toSort (Conv.runK K Fu) Γ ST).bind fun _ =>
          (Conv.runK K Fu (.synth (.cdecl A :: Γ) Bd B2)).map (.forallE A))
  | _, _ => False

/-- After the sort of the domains in `cong`'s abstractions. -/
def kCongLam2 (h : Host) : HeadSpec
  | [k, f, g, a, bd, b2, u], w =>
    ∀ K Fu Γ A Bd B2 _U, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h bd = some Bd → Read.expr h b2 = some B2 →
      Read.level u = some _U →
      Read.res (Read.expr h) w =
        some ((Conv.runK K Fu (.synth (.cdecl A :: Γ) Bd B2)).map (.forallE A))
  | _, _ => False

/-- After the type of the domains in `cong`'s products. -/
def kCongPi1 (h : Host) : HeadSpec
  | [k, f, g, a, bd, b2, st], w =>
    ∀ K Fu Γ A Bd B2 ST, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h bd = some Bd → Read.expr h b2 = some B2 →
      Read.expr h st = some ST →
      Read.res (Read.expr h) w =
        some ((toSort (Conv.runK K Fu) Γ ST).bind fun u =>
          (Conv.runK K Fu (.synth (.cdecl A :: Γ) Bd B2)).bind fun S' =>
          (toSort (Conv.runK K Fu) (.cdecl A :: Γ) S').map fun v => .sort (.imax u v))
  | _, _ => False

/-- After the sort of the domains in `cong`'s products. -/
def kCongPi2 (h : Host) : HeadSpec
  | [k, f, g, a, bd, b2, u], w =>
    ∀ K Fu Γ A Bd B2 U, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h bd = some Bd → Read.expr h b2 = some B2 →
      Read.level u = some U →
      Read.res (Read.expr h) w =
        some ((Conv.runK K Fu (.synth (.cdecl A :: Γ) Bd B2)).bind fun S' =>
          (toSort (Conv.runK K Fu) (.cdecl A :: Γ) S').map fun v => .sort (.imax U v))
  | _, _ => False

/-- After the type of the bodies in `cong`'s products. -/
def kCongPi3 (h : Host) : HeadSpec
  | [k, f, g, a, u, st], w =>
    ∀ K Fu Γ A U ST, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.level u = some U → Read.expr h st = some ST →
      Read.res (Read.expr h) w =
        some ((toSort (Conv.runK K Fu) (.cdecl A :: Γ) ST).map fun v => .sort (.imax U v))
  | _, _ => False

/-- After the type of the types in `cong`'s `let`s. -/
def kCongLet1 (h : Host) : HeadSpec
  | [k, f, g, a, v, bd, v2, b2, st], w =>
    ∀ K Fu Γ A V Bd V2 B2 ST, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h v = some V → Read.expr h bd = some Bd →
      Read.expr h v2 = some V2 → Read.expr h b2 = some B2 → Read.expr h st = some ST →
      Read.res (Read.expr h) w =
        some ((toSort (Conv.runK K Fu) Γ ST).bind fun _ =>
          (Conv.runK K Fu (.synth Γ V V2)).bind fun T =>
          (conv (Conv.runK K Fu) Γ T A).bind fun _ =>
          (Conv.runK K Fu (.synth (.ldecl A V :: Γ) Bd B2)).map (·.inst V))
  | _, _ => False

/-- After the sort of the types in `cong`'s `let`s. -/
def kCongLet2 (h : Host) : HeadSpec
  | [k, f, g, a, v, bd, v2, b2, u], w =>
    ∀ K Fu Γ A V Bd V2 B2 _U, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h v = some V → Read.expr h bd = some Bd →
      Read.expr h v2 = some V2 → Read.expr h b2 = some B2 → Read.level u = some _U →
      Read.res (Read.expr h) w =
        some ((Conv.runK K Fu (.synth Γ V V2)).bind fun T =>
          (conv (Conv.runK K Fu) Γ T A).bind fun _ =>
          (Conv.runK K Fu (.synth (.ldecl A V :: Γ) Bd B2)).map (·.inst V))
  | _, _ => False

/-- After the type of the values in `cong`'s `let`s. -/
def kCongLet3 (h : Host) : HeadSpec
  | [k, f, g, a, v, bd, b2, t], w =>
    ∀ K Fu Γ A V Bd B2 T, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h v = some V → Read.expr h bd = some Bd →
      Read.expr h b2 = some B2 → Read.expr h t = some T →
      Read.res (Read.expr h) w =
        some ((conv (Conv.runK K Fu) Γ T A).bind fun _ =>
          (Conv.runK K Fu (.synth (.ldecl A V :: Γ) Bd B2)).map (·.inst V))
  | _, _ => False

/-- After the values' type converts in `cong`'s `let`s. -/
def kCongLet4 (h : Host) : HeadSpec
  | [k, f, g, a, v, bd, b2, x], w =>
    ∀ K Fu Γ A V Bd B2 _X, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h v = some V → Read.expr h bd = some Bd →
      Read.expr h b2 = some B2 → Read.unit x = some _X →
      Read.res (Read.expr h) w =
        some ((Conv.runK K Fu (.synth (.ldecl A V :: Γ) Bd B2)).map (·.inst V))
  | _, _ => False

/-- Congruence, deferred. -/
def thCong (h : Host) : HeadSpec
  | [k, f, g, a, b], w =>
    ∀ K Fu Γ A B, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h a = some A → Read.expr h b = some B →
      Read.res (Read.expr h) w = some (cong K.ext K.pg K.E K.U K.safety (Conv.runK K Fu) Γ A B)
  | _, _ => False

/-- After the comparison by formers in `closeJ`. -/
def kCloseJ (h : Host) : HeadSpec
  | [k, f, g, t, t2], w =>
    ∀ K Fu Γ T T2, Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ →
      Read.expr h t = some T → Read.expr h t2 = some T2 →
      Read.res Read.unit w = some (conv (Conv.runK K Fu) Γ T2 T)
  | _, _ => False

/-- After the type of the zero in `natLitOK`. -/
def kNatLit (h : Host) : HeadSpec
  | [ns, k, f, g, n, x], w =>
    ∀ nN nZ nS Ns K Fu Γ N _X, Read.names h ns = some (nN :: nZ :: nS :: Ns) →
      Read.kx h k = some K → Read.num f = some Fu → Read.ctx h g = some Γ → Read.num n = some N →
      Read.unit x = some _X →
      Read.res (Read.names h) w = some (natLitK (Conv.runK K Fu) Γ nN nZ nS Ns N)
  | _, _ => False

/-- After the type of the constructor form in `strLitOK`. -/
def kStrLit (h : Host) : HeadSpec
  | [ns, k, f, g, y], w =>
    ∀ nS Ns K Fu Γ Y, Read.names h ns = some (nS :: Ns) → Read.kx h k = some K →
      Read.num f = some Fu → Read.ctx h g = some Γ → Read.expr h y = some Y →
      Read.res (Read.names h) w =
        some ((conv (Conv.runK K Fu) Γ Y (.const nS [])).map fun _ => nS :: Ns)
  | _, _ => False

theorem cong_of_tag {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {U : ℕ}
    {safety : DefinitionSafety} {rec : Task → Res Expr} {Γ : List LocalDecl} {A B : Expr}
    (hAB : ¬Term.tag A = Term.tag B) : cong ext pg E U safety rec Γ A B = .no := by
  unfold cong
  split <;> first | rfl | exact absurd rfl hAB

theorem map_bind {α β γ : Type} (x : Res α) (f : α → Res β) (g : β → γ) :
    (x.bind f).map g = x.bind fun a => (f a).map g := by
  cases x <;> rfl

theorem natLitK_of_pos {rec : Task → Res Expr} {Γ : List LocalDecl} {nN nZ nS : Name}
    {ns : List Name} {n : ℕ} (hn : 0 < n) :
    natLitK rec Γ nN nZ nS ns n =
      (typedAt rec Γ (.const nS []) (.forallE (.const nN []) (.const nN []))).map fun _ =>
        nN :: nZ :: nS :: ns := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rfl

/-- At the specification's names, the record of `Nat` is checked as the specification checks
it. -/
theorem natLitRec_some (ext : Bool) (rec : Task → Res Expr) (Γ : List LocalDecl) (n : ℕ)
    (ci : ConstInfo) :
    natLitRec ext rec Γ natName natZeroName natSuccName [] n (some ci) =
      natLitTyped (ext && ci.isNatInductB) rec Γ natName natZeroName natSuccName [] n := by
  rw [Consts.isNatInductB_eq]
  rfl

theorem natLitOK_eq (ext : Bool) (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl) (n : ℕ) :
    (natLitOK ext E rec Γ n).map (fun _ => [natName, natZeroName, natSuccName]) =
      natLitRec ext rec Γ natName natZeroName natSuccName [] n (E.lookup natName) := by
  unfold natLitOK
  generalize E.lookup natName = o
  rcases o with _ | ci
  · rfl
  · rw [natLitRec_some]
    unfold natLitTyped
    dsimp only
    by_cases hb : (ext && ci.isNatInductB) = true
    · rw [ite_eq_left hb, ite_eq_left hb, map_bind]
      cases n <;> rfl
    · rw [ite_eq_right hb, ite_eq_right hb]
      rfl

/-- `natLitOK_eq`, with the map unfolded. -/
theorem natLitOK_eq_bind (ext : Bool) (E : Env) (rec : Task → Res Expr) (Γ : List LocalDecl)
    (n : ℕ) :
    (natLitOK ext E rec Γ n).bind (fun _ => .ok [natName, natZeroName, natSuccName]) =
      natLitRec ext rec Γ natName natZeroName natSuccName [] n (E.lookup natName) :=
  natLitOK_eq ext E rec Γ n

theorem strLitOK_eq (ext : Bool) (E : Env) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List LocalDecl) (s : String) :
    (strLitOK ext E safety rec Γ s).map (fun _ => [stringName, stringOfListName, charName,
        charOfNatName, listName, listNilName, listConsName]) =
      strLitRec ext safety rec Γ stringName stringOfListName charName charOfNatName listName
        listNilName listConsName [] s (E.lookup stringName) := by
  unfold strLitOK
  generalize E.lookup stringName = o
  rcases o with _ | ci
  · rfl
  · simp only [strLitRec, strLitTyped]
    by_cases hb : (ext && decide (constAllowed safety ci)) = true
    · rw [ite_eq_left hb, ite_eq_left hb, Consts.strLitToConstructor_eq, map_bind]
      rfl
    · rw [ite_eq_right hb, ite_eq_right hb]
      rfl

/-- `strLitOK_eq`, with the map unfolded. -/
theorem strLitOK_eq_bind (ext : Bool) (E : Env) (safety : DefinitionSafety)
    (rec : Task → Res Expr) (Γ : List LocalDecl) (s : String) :
    (strLitOK ext E safety rec Γ s).bind (fun _ => .ok [stringName, stringOfListName, charName,
        charOfNatName, listName, listNilName, listConsName]) =
      strLitRec ext safety rec Γ stringName stringOfListName charName charOfNatName listName
        listNilName listConsName [] s (E.lookup stringName) :=
  strLitOK_eq ext E safety rec Γ s

/-- The heads of `Cong` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) (F : KernelModule.Heads) : Prop where
  chkCong : S "chk.cong" = Cong.chkCong h
  chkCong1 : S "chk.cong.1" = Cong.chkCong1 h
  chkCongNat : S "chk.cong.nat" = Cong.chkCongNat h
  chkCongStr : S "chk.cong.str" = Cong.chkCongStr h
  chkCongBvar : S "chk.cong.bvar" = Cong.chkCongBvar h
  chkCongSort : S "chk.cong.sort" = Cong.chkCongSort h
  chkCongSortK : S "chk.cong.sort.k" = Cong.chkCongSortK h
  chkCongConst : S "chk.cong.const" = Cong.chkCongConst h
  chkCongProj : S "chk.cong.proj" = Cong.chkCongProj h
  chkCongLet : S "chk.cong.let" = Cong.chkCongLet h
  chkCloseJ : S "chk.closeJ" = Cong.chkCloseJ h
  chkCloseJ1 : S "chk.closeJ.1" = Cong.chkCloseJ1 h
  chkNatLitOK : S "chk.natLitOK" = Cong.chkNatLitOK h
  chkNatLitOK1 : S "chk.natLitOK.1" = Cong.chkNatLitOK1 h
  chkNatLitOK2 : S "chk.natLitOK.2" = Cong.chkNatLitOK2 h
  chkNatLitOK3 : S "chk.natLitOK.3" = Cong.chkNatLitOK3 h
  chkStrLitOK : S "chk.strLitOK" = Cong.chkStrLitOK h
  chkStrLitOK1 : S "chk.strLitOK.1" = Cong.chkStrLitOK1 h
  chkStrLitOK2 : S "chk.strLitOK.2" = Cong.chkStrLitOK2 h
  chkStrLitOK3 : S "chk.strLitOK.3" = Cong.chkStrLitOK3 h
  kCongApp : F "k.cong.app" = Cong.kCongApp h
  kCongLam1 : F "k.cong.lam.1" = Cong.kCongLam1 h
  kCongLam2 : F "k.cong.lam.2" = Cong.kCongLam2 h
  kCongPi1 : F "k.cong.pi.1" = Cong.kCongPi1 h
  kCongPi2 : F "k.cong.pi.2" = Cong.kCongPi2 h
  kCongPi3 : F "k.cong.pi.3" = Cong.kCongPi3 h
  kCongLet1 : F "k.cong.let.1" = Cong.kCongLet1 h
  kCongLet2 : F "k.cong.let.2" = Cong.kCongLet2 h
  kCongLet3 : F "k.cong.let.3" = Cong.kCongLet3 h
  kCongLet4 : F "k.cong.let.4" = Cong.kCongLet4 h
  thCong : F "th.cong" = Cong.thCong h
  kCloseJ : F "k.closeJ" = Cong.kCloseJ h
  kNatLit : F "k.natLit" = Cong.kNatLit h
  kStrLit : F "k.strLit" = Cong.kStrLit h

end Cong

set_option hygiene false in
/-- Rewrite the heads of `Cong` to their specifications, and unfold those. -/
macro "cong_heads" : tactic => `(tactic| try simp only [
  Cong.Heads.chkCong (S := S) (h := h) (F := F), Cong.Heads.chkCong1 (S := S) (h := h) (F := F),
  Cong.Heads.chkCongNat (S := S) (h := h) (F := F),
  Cong.Heads.chkCongStr (S := S) (h := h) (F := F),
  Cong.Heads.chkCongBvar (S := S) (h := h) (F := F),
  Cong.Heads.chkCongSort (S := S) (h := h) (F := F),
  Cong.Heads.chkCongSortK (S := S) (h := h) (F := F),
  Cong.Heads.chkCongConst (S := S) (h := h) (F := F),
  Cong.Heads.chkCongProj (S := S) (h := h) (F := F),
  Cong.Heads.chkCongLet (S := S) (h := h) (F := F),
  Cong.Heads.chkCloseJ (S := S) (h := h) (F := F),
  Cong.Heads.chkCloseJ1 (S := S) (h := h) (F := F),
  Cong.Heads.chkNatLitOK (S := S) (h := h) (F := F),
  Cong.Heads.chkNatLitOK1 (S := S) (h := h) (F := F),
  Cong.Heads.chkNatLitOK2 (S := S) (h := h) (F := F),
  Cong.Heads.chkNatLitOK3 (S := S) (h := h) (F := F),
  Cong.Heads.chkStrLitOK (S := S) (h := h) (F := F),
  Cong.Heads.chkStrLitOK1 (S := S) (h := h) (F := F),
  Cong.Heads.chkStrLitOK2 (S := S) (h := h) (F := F),
  Cong.Heads.chkStrLitOK3 (S := S) (h := h) (F := F),
  Cong.Heads.kCongApp (S := S) (h := h) (F := F),
  Cong.Heads.kCongLam1 (S := S) (h := h) (F := F),
  Cong.Heads.kCongLam2 (S := S) (h := h) (F := F),
  Cong.Heads.kCongPi1 (S := S) (h := h) (F := F), Cong.Heads.kCongPi2 (S := S) (h := h) (F := F),
  Cong.Heads.kCongPi3 (S := S) (h := h) (F := F),
  Cong.Heads.kCongLet1 (S := S) (h := h) (F := F),
  Cong.Heads.kCongLet2 (S := S) (h := h) (F := F),
  Cong.Heads.kCongLet3 (S := S) (h := h) (F := F),
  Cong.Heads.kCongLet4 (S := S) (h := h) (F := F), Cong.Heads.thCong (S := S) (h := h) (F := F),
  Cong.Heads.kCloseJ (S := S) (h := h) (F := F), Cong.Heads.kNatLit (S := S) (h := h) (F := F),
  Cong.Heads.kStrLit (S := S) (h := h) (F := F), Cong.chkCong, Cong.chkCong1, Cong.chkCongNat,
  Cong.chkCongStr, Cong.chkCongBvar, Cong.chkCongSort, Cong.chkCongSortK, Cong.chkCongConst,
  Cong.chkCongProj, Cong.chkCongLet, Cong.chkCloseJ, Cong.chkCloseJ1, Cong.chkNatLitOK,
  Cong.chkNatLitOK1, Cong.chkNatLitOK2, Cong.chkNatLitOK3, Cong.chkStrLitOK, Cong.chkStrLitOK1,
  Cong.chkStrLitOK2, Cong.chkStrLitOK3, Cong.kCongApp, Cong.kCongLam1, Cong.kCongLam2,
  Cong.kCongPi1, Cong.kCongPi2, Cong.kCongPi3, Cong.kCongLet1, Cong.kCongLet2, Cong.kCongLet3,
  Cong.kCongLet4, Cong.thCong, Cong.kCloseJ, Cong.kNatLit, Cong.kStrLit, Answers.apF] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host} {F : KernelModule.Heads}

theorem «CONG» [Prim.Heads S] [Term.Heads S h] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG") := by
  row_intro; prim_heads; term_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-1-OTHER» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-1-OTHER") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.cong, Cong.cong_of_tag]

theorem «CONG-1-NAT» [Data.Heads S] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-1-NAT") := by
  row_intro; data_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.cong, Cong.cong_of_tag]

theorem «CONG-NAT-F» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-NAT-F") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-NAT-T» [Answers.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-NAT-T") := by
  row_intro; answers_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-1-STR» [Cong.Heads S h F] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "CONG-1-STR") := by
  row_intro; cong_heads; host_rels
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.cong, Cong.cong_of_tag]

theorem «CONG-STR-F» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-STR-F") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-STR-T» [Answers.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-STR-T") := by
  row_intro; answers_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-1-BVAR» [Prim.Heads S] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-1-BVAR") := by
  row_intro; prim_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.cong, Cong.cong_of_tag]

theorem «CONG-BVAR-T» [Term.Heads S h] [Answers.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-BVAR-T") := by
  row_intro; term_heads; answers_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-BVAR-F» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-BVAR-F") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-1-SORT» [Prim.Heads S] [Level.Heads S] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-1-SORT") := by
  row_intro; prim_heads; level_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.cong, Cong.cong_of_tag, ite_and]

theorem «CONG-SORT-F» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-SORT-F") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-SORT-T» [Level.Heads S] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-SORT-T") := by
  row_intro; level_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-SORT-K-T» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-SORT-K-T") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-SORT-K-F» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-SORT-K-F") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-1-CONST» [Prim.Heads S] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-1-CONST") := by
  row_intro; prim_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.cong, Cong.cong_of_tag]

theorem «CONG-CONST-T» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-CONST-T") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-CONST-F» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-CONST-F") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-1-APP» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-1-APP") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.cong, Cong.cong_of_tag]

theorem «K-CONG-APP» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CONG-APP") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-1-LAM» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-1-LAM") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.cong, Cong.cong_of_tag]

theorem «K-CONG-LAM-1» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CONG-LAM-1") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «K-CONG-LAM-2» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CONG-LAM-2") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-1-PI» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-1-PI") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.cong, Cong.cong_of_tag]

theorem «K-CONG-PI-1» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CONG-PI-1") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «K-CONG-PI-2» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CONG-PI-2") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «K-CONG-PI-3» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CONG-PI-3") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-1-PROJ» [Prim.Heads S] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-1-PROJ") := by
  row_intro; prim_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.cong, Cong.cong_of_tag]

theorem «CONG-PROJ-T» [Proj.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-PROJ-T") := by
  row_intro; proj_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-PROJ-F» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-PROJ-F") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-1-LET» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-1-LET") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.cong, Cong.cong_of_tag]

theorem «CONG-LET-F» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-LET-F") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CONG-LET-T» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CONG-LET-T") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «K-CONG-LET-1» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CONG-LET-1") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «K-CONG-LET-2» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CONG-LET-2") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «K-CONG-LET-3» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CONG-LET-3") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «K-CONG-LET-4» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CONG-LET-4") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CLOSEJ» [Term.Heads S h] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CLOSEJ") := by
  row_intro; term_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «CLOSEJ-1-SAME» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CLOSEJ-1-SAME") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.closeJ]

theorem «CLOSEJ-1-CONG» [Answers.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "CLOSEJ-1-CONG") := by
  row_intro; answers_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Check.closeJ]

theorem «K-CLOSEJ» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-CLOSEJ") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «TH-CONG» [Answers.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "TH-CONG") := by
  row_intro; answers_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «NATLITOK» [Consts.Heads S h] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "NATLITOK") := by
  row_intro; consts_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.natLitOK_eq, Cong.natLitOK_eq_bind]

theorem «NATLITOK-1-NONE» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "NATLITOK-1-NONE") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.natLitRec]

theorem «NATLITOK-1-SOME» [Consts.Heads S h] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "NATLITOK-1-SOME") := by
  row_intro; consts_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.natLitRec]

theorem «NATLITOK-2-NONE» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "NATLITOK-2-NONE") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.natLitRec]

theorem «NATLITOK-2-SOME» [Prim.Heads S] [Consts.Heads S h] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "NATLITOK-2-SOME") := by
  row_intro; prim_heads; consts_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.natLitRec]

theorem «NATLITOK-3-F» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "NATLITOK-3-F") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.natLitTyped]

theorem «NATLITOK-3-T» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "NATLITOK-3-T") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.natLitTyped]

theorem «K-NATLIT-ZERO» [Answers.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-NATLIT-ZERO") := by
  row_intro; answers_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.natLitK]

theorem «K-NATLIT-POS» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-NATLIT-POS") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.natLitK_of_pos]

theorem «STRLITOK» [Consts.Heads S h] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "STRLITOK") := by
  row_intro; consts_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.strLitOK_eq, Cong.strLitOK_eq_bind]

theorem «STRLITOK-1-NONE» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "STRLITOK-1-NONE") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «STRLITOK-1-SOME» [Consts.Heads S h] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "STRLITOK-1-SOME") := by
  row_intro; consts_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

theorem «STRLITOK-2-NONE» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "STRLITOK-2-NONE") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.strLitRec]

theorem «STRLITOK-2-SOME» [Prim.Heads S] [Consts.Heads S h] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "STRLITOK-2-SOME") := by
  row_intro; prim_heads; consts_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.strLitRec]

theorem «STRLITOK-3-F» [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "STRLITOK-3-F") := by
  row_intro; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.strLitTyped, Cong.strCtorWith]

theorem «STRLITOK-3-T»
    [Consts.Heads S h] [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "STRLITOK-3-T") := by
  row_intro; consts_heads; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard, Cong.strLitTyped, Cong.strCtorWith]

theorem «K-STRLIT» [Answers.Heads S h F] [Conv.Heads S h F] [Cong.Heads S h F] :
    ValSoundW S H (kernel_row% "K-STRLIT") := by
  row_intro; answers_heads; conv_heads; cong_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Res.bind, Res.map,
    Res.orElse, Res.bindElse, Res.ofOption, Res.guard]

end Rows

end Mettapedia.Languages.Lean.KernelModule
