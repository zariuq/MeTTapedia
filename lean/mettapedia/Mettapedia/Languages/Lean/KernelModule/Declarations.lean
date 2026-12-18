module

public import Mettapedia.Languages.Lean.KernelModule.Run

/-! # Declaration checks and their delayed Boolean premises -/

@[expose] public section
set_option autoImplicit false

open Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

open NatLitArith (NatOp)

namespace Declarations

def defnBody (s : DefinitionSafety) (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqL : List Equation) (ar : List NatOp) (f : ℕ) (n : Name) (u : ℕ) (t v : Expr) : Bool :=
  if s = .unsafe then
    decide (v.ClosedN 0) && (sortChecked ext pg E eqL ar u .unsafe f t).isSome &&
      check ext pg (extendN E (.defnInfo n u t v .unsafe)) eqL ar u .unsafe f [] v v t
  else
    (sortChecked ext pg E eqL ar u .safe f t).isSome &&
      check ext pg E eqL ar u .safe f [] v v t

def headsOK (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (ar : List NatOp) (f u : ℕ) (s : DefinitionSafety) (ds : List (Name × Expr × Expr)) : Bool :=
  ds.all fun d => !quotNameB d.1 && (E.lookup d.1).isNone && levelWFB u d.2.1 &&
    levelWFB u d.2.2 && decide (d.2.2.ClosedN 0) && (sortChecked ext pg E eqL ar u s f d.2.1).isSome

def valuesOK (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (ar : List NatOp) (f u : ℕ) (s : DefinitionSafety) (ds : List (Name × Expr × Expr)) : Bool :=
  ds.all fun d => check ext pg E eqL ar u s f [] d.2.2 d.2.2 d.2.1

def quotFresh (E : Env) (q mk lift ind : Name) : Bool :=
  (E.lookup q).isNone && (E.lookup mk).isNone &&
    (E.lookup lift).isNone && (E.lookup ind).isNone

theorem sort_test (v : Option VLevel) :
    DeclData.thmSortB v = match v with
      | some u => decide (u ≈ .zero)
      | none => false := by cases v <;> rfl

theorem blockSafety (p : AxiomPolicy) (u : Bool) :
    safetyAllowedB p (if u then .unsafe else .safe) = (!u || p.allowUnsafe) := by
  cases u <;> rfl

theorem codes_nodup (h : Host) (xs : List (List Bool)) :
    namesNodupB (xs.map h.name) = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [namesNodupB]
  | cons a xs ih =>
    simp [namesNodupB, ih, Consts.nameEqB_eq_decide, h.name_inj.eq_iff]
    grind

theorem freshQuot (E : Env) :
    (quotInfos.all fun ci => (E.lookup ci.name).isNone) =
      quotFresh E quotName quotMkName quotLiftName quotIndName := by
  simp [DeclData.quotInfos_eq, quotFresh, ConstInfo.name, Bool.and_assoc]

def declCheck (h : Host) : HeadSpec
  | [ext, pg, p, e, eqL, ar, f, d], w =>
    ∀ Ext Pg P E EqL Ar F D, Read.bool ext = some Ext → Read.pg pg = some Pg →
      Read.policy h p = some P → Read.env h e = some E → Read.eqns h eqL = some EqL →
      Read.ops ar = some Ar → Read.num f = some F → Read.decl h d = some D →
      Read.bool w = some (checkDecl Ext Pg P E EqL Ar F D)
  | _, _ => False

def btAxiomCanonical (h : Host) : HeadSpec
  | [ext, pg, ax, e, eqL, ar, f, n, u, t, x], w =>
    ∀ Ext Pg Ax E EqL Ar F N U T X, Read.bool ext = some Ext → Read.pg pg = some Pg →
      Read.opt (Read.names h) ax = some Ax → Read.env h e = some E → Read.eqns h eqL = some EqL →
      Read.ops ar = some Ar → Read.num f = some F → Read.name h n = some N → Read.nat u = some U →
      Read.expr h t = some T → Read.bool x = some X →
      Read.bool w = some ((Ax.isNone || stdCanonicalB E N U T) &&
        (sortChecked Ext Pg E EqL Ar U (if X then .unsafe else .safe) F T).isSome)
  | _, _ => False

def btAxiomSort (h : Host) : HeadSpec
  | [ext, pg, e, eqL, ar, f, u, t, x], w =>
    ∀ Ext Pg E EqL Ar F U T X, Read.bool ext = some Ext → Read.pg pg = some Pg →
      Read.env h e = some E → Read.eqns h eqL = some EqL → Read.ops ar = some Ar →
      Read.num f = some F → Read.nat u = some U → Read.expr h t = some T → Read.bool x = some X →
      Read.bool w = some ((sortChecked Ext Pg E EqL Ar U (if X then .unsafe else .safe) F T).isSome)
  | _, _ => False

def declDefnBody (h : Host) : HeadSpec
  | [s, ext, pg, e, eqL, ar, f, n, u, t, v], w =>
    ∀ Sf Ext Pg E EqL Ar F N U T V, Read.safety s = some Sf → Read.bool ext = some Ext →
      Read.pg pg = some Pg → Read.env h e = some E → Read.eqns h eqL = some EqL →
      Read.ops ar = some Ar → Read.num f = some F → Read.name h n = some N → Read.nat u = some U →
      Read.expr h t = some T → Read.expr h v = some V →
      Read.bool w = some (defnBody Sf Ext Pg E EqL Ar F N U T V)
  | _, _ => False

def btDefn (h : Host) : HeadSpec
  | [s, ext, pg, e, eqL, ar, f, n, u, t, v], w =>
    ∀ Sf Ext Pg E EqL Ar F N U T V, Read.safety s = some Sf → Read.bool ext = some Ext →
      Read.pg pg = some Pg → Read.env h e = some E → Read.eqns h eqL = some EqL →
      Read.ops ar = some Ar → Read.num f = some F → Read.name h n = some N → Read.nat u = some U →
      Read.expr h t = some T → Read.expr h v = some V →
      Read.bool w = some (defnBody Sf Ext Pg E EqL Ar F N U T V)
  | _, _ => False

def btDefnUnsafeSort (h : Host) : HeadSpec
  | [ext, pg, e, eqL, ar, f, n, u, t, v], w =>
    ∀ Ext Pg E EqL Ar F N U T V, Read.bool ext = some Ext → Read.pg pg = some Pg →
      Read.env h e = some E → Read.eqns h eqL = some EqL → Read.ops ar = some Ar →
      Read.num f = some F → Read.name h n = some N → Read.nat u = some U →
      Read.expr h t = some T → Read.expr h v = some V →
      Read.bool w = some ((sortChecked Ext Pg E EqL Ar U .unsafe F T).isSome &&
        check Ext Pg (extendN E (.defnInfo N U T V .unsafe)) EqL Ar U .unsafe F [] V V T)
  | _, _ => False

def btSortCheck (h : Host) : HeadSpec
  | [k, f, t, v], w =>
    ∀ K F T V, Read.kx h k = some K → Read.num f = some F → Read.expr h t = some T →
      Read.expr h v = some V →
      Read.bool w = some ((sortChecked K.ext K.pg K.E K.eqL K.arithL K.U K.safety F T).isSome &&
        check K.ext K.pg K.E K.eqL K.arithL K.U K.safety F [] V V T)
  | _, _ => False

def btCheck (h : Host) : HeadSpec
  | [k, f, v, t], w =>
    ∀ K F V T, Read.kx h k = some K → Read.num f = some F → Read.expr h v = some V →
      Read.expr h t = some T →
      Read.bool w = some (check K.ext K.pg K.E K.eqL K.arithL K.U K.safety F [] V V T)
  | _, _ => False

def btThm (h : Host) : HeadSpec
  | [k, f, t, v], w =>
    ∀ K F T V, Read.kx h k = some K → Read.num f = some F → Read.expr h t = some T →
      Read.expr h v = some V →
      Read.bool w = some (DeclData.thmSortB (sortChecked K.ext K.pg K.E K.eqL K.arithL K.U K.safety F T) &&
        check K.ext K.pg K.E K.eqL K.arithL K.U K.safety F [] V V T)
  | _, _ => False

def defsAllHead (h : Host) : HeadSpec
  | [ext, pg, e, eqL, ar, f, u, s, ds], w =>
    ∀ Ext Pg E EqL Ar F U Sf Ds, Read.bool ext = some Ext → Read.pg pg = some Pg →
      Read.env h e = some E → Read.eqns h eqL = some EqL → Read.ops ar = some Ar →
      Read.num f = some F → Read.nat u = some U → Read.safety s = some Sf →
      Read.defs h ds = some Ds →
      Read.bool w = some (headsOK Ext Pg E EqL Ar F U Sf Ds)
  | _, _ => False

def defsAllValues (h : Host) : HeadSpec
  | [ext, pg, e, eqL, ar, f, u, s, ds], w =>
    ∀ Ext Pg E EqL Ar F U Sf Ds, Read.bool ext = some Ext → Read.pg pg = some Pg →
      Read.env h e = some E → Read.eqns h eqL = some EqL → Read.ops ar = some Ar →
      Read.num f = some F → Read.nat u = some U → Read.safety s = some Sf →
      Read.defs h ds = some Ds →
      Read.bool w = some (valuesOK Ext Pg E EqL Ar F U Sf Ds)
  | _, _ => False

def btMutual (h : Host) : HeadSpec
  | [ext, pg, e, eqL, ar, f, u, s, ds], w =>
    ∀ Ext Pg E EqL Ar F U Sf Ds, Read.bool ext = some Ext → Read.pg pg = some Pg →
      Read.env h e = some E → Read.eqns h eqL = some EqL → Read.ops ar = some Ar →
      Read.num f = some F → Read.nat u = some U → Read.safety s = some Sf →
      Read.defs h ds = some Ds →
      Read.bool w = some (headsOK Ext Pg E EqL Ar F U Sf Ds && namesNodupB (Ds.map Prod.fst) &&
        valuesOK Ext Pg ((mutualRecords U Sf Ds).foldl extendN E) EqL Ar F U Sf Ds)
  | _, _ => False

def btMutualHead (h : Host) : HeadSpec
  | [ext, pg, e, eqL, ar, f, u, s, t, ds], w =>
    ∀ Ext Pg E EqL Ar F U Sf T Ds, Read.bool ext = some Ext → Read.pg pg = some Pg →
      Read.env h e = some E → Read.eqns h eqL = some EqL → Read.ops ar = some Ar →
      Read.num f = some F → Read.nat u = some U → Read.safety s = some Sf →
      Read.expr h t = some T → Read.defs h ds = some Ds →
      Read.bool w = some ((sortChecked Ext Pg E EqL Ar U Sf F T).isSome &&
        headsOK Ext Pg E EqL Ar F U Sf Ds)
  | _, _ => False

def btMutualHeads (h : Host) : HeadSpec
  | [ext, pg, e, eqL, ar, f, u, s, ds], w =>
    ∀ Ext Pg E EqL Ar F U Sf Ds, Read.bool ext = some Ext → Read.pg pg = some Pg →
      Read.env h e = some E → Read.eqns h eqL = some EqL → Read.ops ar = some Ar →
      Read.num f = some F → Read.nat u = some U → Read.safety s = some Sf →
      Read.defs h ds = some Ds →
      Read.bool w = some (headsOK Ext Pg E EqL Ar F U Sf Ds)
  | _, _ => False

def btMutualValues (h : Host) : HeadSpec
  | [ext, pg, e, eqL, ar, f, u, s, ds], w =>
    ∀ Ext Pg E EqL Ar F U Sf Ds, Read.bool ext = some Ext → Read.pg pg = some Pg →
      Read.env h e = some E → Read.eqns h eqL = some EqL → Read.ops ar = some Ar →
      Read.num f = some F → Read.nat u = some U → Read.safety s = some Sf →
      Read.defs h ds = some Ds →
      Read.bool w = some (valuesOK Ext Pg E EqL Ar F U Sf Ds)
  | _, _ => False

def btQuot (h : Host) : HeadSpec
  | [e, qn], w =>
    ∀ E Qn, Read.env h e = some E → Read.quotNames h qn = some Qn →
      Read.bool w = some (DeclData.eqInstalledAt E Qn.1 &&
        quotFresh E Qn.2.1 Qn.2.2.1 Qn.2.2.2.1 Qn.2.2.2.2)
  | _, _ => False

def btQuotFresh (h : Host) : HeadSpec
  | [e, q, mk, lift, ind], w =>
    ∀ E Q Mk Lf Ind, Read.env h e = some E → Read.name h q = some Q → Read.name h mk = some Mk →
      Read.name h lift = some Lf → Read.name h ind = some Ind →
      Read.bool w = some (quotFresh E Q Mk Lf Ind)
  | _, _ => False

def btInduct (h : Host) : HeadSpec
  | [ext, pg, e, eqL, s, f, bk, x], w =>
    ∀ Ext Pg E EqL Sf F Bk X, Read.bool ext = some Ext → Read.pg pg = some Pg →
      Read.env h e = some E → Read.eqns h eqL = some EqL → Read.safety s = some Sf →
      Read.num f = some F → Read.inductDecl h bk = some Bk → Read.bool x = some X →
      Read.bool w = some (checkB Ext Pg E ((Block.typeInfos Bk X).foldl extendN E) EqL Sf F Bk)
  | _, _ => False

class Heads (S : KernelModule.Heads) (h : Host) (F : KernelModule.Heads) : Prop where
  declCheck : S "decl.check" = Declarations.declCheck h
  btAxiomCanonical : F "bt.axiom.canonical" = Declarations.btAxiomCanonical h
  btAxiomSort : F "bt.axiom.sort" = Declarations.btAxiomSort h
  declDefnBody : S "decl.defn.body" = Declarations.declDefnBody h
  btDefn : F "bt.defn" = Declarations.btDefn h
  btDefnUnsafeSort : F "bt.defn.unsafe.sort" = Declarations.btDefnUnsafeSort h
  btSortCheck : F "bt.sort.check" = Declarations.btSortCheck h
  btCheck : F "bt.check" = Declarations.btCheck h
  btThm : F "bt.thm" = Declarations.btThm h
  defsAllHead : S "defs.allHead" = Declarations.defsAllHead h
  defsAllValues : S "defs.allValues" = Declarations.defsAllValues h
  btMutual : F "bt.mutual" = Declarations.btMutual h
  btMutualHead : F "bt.mutualHead" = Declarations.btMutualHead h
  btMutualHeads : F "bt.mutualHeads" = Declarations.btMutualHeads h
  btMutualValues : F "bt.mutualValues" = Declarations.btMutualValues h
  btQuot : F "bt.quot" = Declarations.btQuot h
  btQuotFresh : F "bt.quot.fresh" = Declarations.btQuotFresh h
  btInduct : F "bt.induct" = Declarations.btInduct h

end Declarations

set_option hygiene false in
macro "declarations_heads" : tactic => `(tactic| try simp only [
  Declarations.Heads.declCheck (S := S) (h := h) (F := F),
  Declarations.Heads.btAxiomCanonical (S := S) (h := h) (F := F),
  Declarations.Heads.btAxiomSort (S := S) (h := h) (F := F),
  Declarations.Heads.declDefnBody (S := S) (h := h) (F := F),
  Declarations.Heads.btDefn (S := S) (h := h) (F := F),
  Declarations.Heads.btDefnUnsafeSort (S := S) (h := h) (F := F),
  Declarations.Heads.btSortCheck (S := S) (h := h) (F := F),
  Declarations.Heads.btCheck (S := S) (h := h) (F := F),
  Declarations.Heads.btThm (S := S) (h := h) (F := F),
  Declarations.Heads.defsAllHead (S := S) (h := h) (F := F),
  Declarations.Heads.defsAllValues (S := S) (h := h) (F := F),
  Declarations.Heads.btMutual (S := S) (h := h) (F := F),
  Declarations.Heads.btMutualHead (S := S) (h := h) (F := F),
  Declarations.Heads.btMutualHeads (S := S) (h := h) (F := F),
  Declarations.Heads.btMutualValues (S := S) (h := h) (F := F),
  Declarations.Heads.btQuot (S := S) (h := h) (F := F),
  Declarations.Heads.btQuotFresh (S := S) (h := h) (F := F),
  Declarations.Heads.btInduct (S := S) (h := h) (F := F),
  Declarations.declCheck,
  Declarations.btAxiomCanonical,
  Declarations.btAxiomSort,
  Declarations.declDefnBody,
  Declarations.btDefn,
  Declarations.btDefnUnsafeSort,
  Declarations.btSortCheck,
  Declarations.btCheck,
  Declarations.btThm,
  Declarations.defsAllHead,
  Declarations.defsAllValues,
  Declarations.btMutual,
  Declarations.btMutualHead,
  Declarations.btMutualHeads,
  Declarations.btMutualValues,
  Declarations.btQuot,
  Declarations.btQuotFresh,
  Declarations.btInduct] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host} {F : KernelModule.Heads}

theorem «DECL-AXIOM» [Consts.Heads S h] [Term.Heads S h] [Prim.Heads S] [Answers.Heads S h F]
    [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DECL-AXIOM") := by
  row_intro; consts_heads; term_heads; prim_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, checkDecl, levelWFB]

theorem «BT-AXIOM-CANONICAL» [Consts.Heads S h] [Answers.Heads S h F]
    [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-AXIOM-CANONICAL") := by
  row_intro; consts_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc]

theorem «BT-AXIOM-SORT» [Consts.Heads S h] [Infer.Heads S h F] [Term.Heads S h]
    [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-AXIOM-SORT") := by
  row_intro; consts_heads; infer_heads; term_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc]

theorem «DECL-DEFN» [Consts.Heads S h] [Prim.Heads S] [Term.Heads S h] [Answers.Heads S h F]
    [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DECL-DEFN") := by
  row_intro; consts_heads; prim_heads; term_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.defnBody, checkDecl, levelWFB]

theorem «BT-DEFN» [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-DEFN") := by
  row_intro; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.defnBody]

theorem «DECL-DEFN-UNSAFE» [Term.Heads S h] [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DECL-DEFN-UNSAFE") := by
  row_intro; term_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.defnBody, checkDecl, levelWFB, extendN_eq]

theorem «BT-DEFN-UNSAFE-SORT» [Infer.Heads S h F] [Term.Heads S h] [Answers.Heads S h F]
    [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-DEFN-UNSAFE-SORT") := by
  row_intro; infer_heads; term_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.defnBody, extendN_eq]

theorem «DECL-DEFN-SAFE» [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DECL-DEFN-SAFE") := by
  row_intro; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.defnBody, checkDecl, levelWFB]

theorem «DECL-DEFN-PARTIAL» [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DECL-DEFN-PARTIAL") := by
  row_intro; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.defnBody, checkDecl, levelWFB]

theorem «BT-SORT-CHECK» [Infer.Heads S h F] [Term.Heads S h] [Answers.Heads S h F]
    [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-SORT-CHECK") := by
  row_intro; infer_heads; term_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc]

theorem «BT-CHECK» [Step.Heads S h F] [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-CHECK") := by
  row_intro; step_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc]

theorem «DECL-THM» [Consts.Heads S h] [Prim.Heads S] [Term.Heads S h] [Answers.Heads S h F]
    [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DECL-THM") := by
  row_intro; consts_heads; prim_heads; term_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.sort_test, checkDecl, levelWFB]
  split <;> split <;> grind

theorem «BT-THM» [Infer.Heads S h F] [DeclData.Heads S h] [Answers.Heads S h F]
    [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-THM") := by
  row_intro; infer_heads; decldata_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.sort_test]

theorem «DECL-OPAQUE» [Consts.Heads S h] [Prim.Heads S] [Term.Heads S h] [Answers.Heads S h F]
    [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DECL-OPAQUE") := by
  row_intro; consts_heads; prim_heads; term_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, checkDecl, levelWFB]

theorem «DECL-MUTUAL-NIL» [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DECL-MUTUAL-NIL") := by
  row_intro; declarations_heads
  kclose [Bool.and_assoc, Declarations.headsOK, Declarations.valuesOK, checkDecl, levelWFB,
    extendN_eq]

theorem «DECL-MUTUAL» [Consts.Heads S h] [Prim.Heads S] [Answers.Heads S h F]
    [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DECL-MUTUAL") := by
  row_intro; consts_heads; prim_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.headsOK, Declarations.valuesOK, checkDecl, levelWFB,
    extendN_eq]

theorem «BT-MUTUAL» [DeclData.Heads S h] [Data.Heads S] [Prim.Heads S] [Consts.Heads S h]
    [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-MUTUAL") := by
  row_intro; decldata_heads; data_heads; prim_heads; consts_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.headsOK, Declarations.valuesOK, extendN_eq]
  all_goals
    first
    | (apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, List.all_eq_true, Prod.forall]; grind [Declarations.codes_nodup])
    | grind [Declarations.codes_nodup]

theorem «DEFS-ALLHEAD-NIL» [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DEFS-ALLHEAD-NIL") := by
  row_intro; declarations_heads
  kclose [Bool.and_assoc, Declarations.headsOK, Declarations.valuesOK]

theorem «DEFS-ALLHEAD-CONS» [Consts.Heads S h] [Prim.Heads S] [Term.Heads S h]
    [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DEFS-ALLHEAD-CONS") := by
  row_intro; consts_heads; prim_heads; term_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.headsOK, Declarations.valuesOK, checkDecl,
    levelWFB]

theorem «BT-MUTUALHEAD» [Infer.Heads S h F] [Term.Heads S h] [Answers.Heads S h F]
    [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-MUTUALHEAD") := by
  row_intro; infer_heads; term_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.headsOK, Declarations.valuesOK, extendN_eq]

theorem «BT-MUTUALHEADS» [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-MUTUALHEADS") := by
  row_intro; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.headsOK, Declarations.valuesOK, extendN_eq]

theorem «DEFS-ALLVALUES-NIL» [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DEFS-ALLVALUES-NIL") := by
  row_intro; declarations_heads
  kclose [Bool.and_assoc, Declarations.headsOK, Declarations.valuesOK]

theorem «DEFS-ALLVALUES-CONS» [Step.Heads S h F] [Answers.Heads S h F]
    [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DEFS-ALLVALUES-CONS") := by
  row_intro; step_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.headsOK, Declarations.valuesOK]

theorem «BT-MUTUALVALUES» [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-MUTUALVALUES") := by
  row_intro; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.headsOK, Declarations.valuesOK, extendN_eq]

theorem «DECL-QUOT» [Consts.Heads S h] [Prim.Heads S] [DeclData.Heads S h]
    [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DECL-QUOT") := by
  row_intro; consts_heads; prim_heads; decldata_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, DeclData.eqInstalledB_eq, Declarations.freshQuot,
    Declarations.quotFresh, checkDecl, levelWFB]

theorem «BT-QUOT» [DeclData.Heads S h] [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-QUOT") := by
  row_intro; decldata_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, DeclData.eqInstalledB_eq, Declarations.freshQuot,
    Declarations.quotFresh]

theorem «BT-QUOT-FRESH» [Consts.Heads S h] [Prim.Heads S] [Answers.Heads S h F]
    [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-QUOT-FRESH") := by
  row_intro; consts_heads; prim_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, DeclData.eqInstalledB_eq, Declarations.freshQuot,
    Declarations.quotFresh]

theorem «DECL-INDUCT» [Consts.Heads S h] [Blocks.Heads S h] [Data.Heads S] [Prim.Heads S]
    [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "DECL-INDUCT") := by
  row_intro; consts_heads; blocks_heads; data_heads; prim_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.blockSafety, checkDecl, levelWFB,
    extendN_eq]
  all_goals
    first
    | (apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, List.all_eq_true]; grind [Declarations.codes_nodup])
    | grind [Declarations.codes_nodup]

theorem «BT-INDUCT» [Blocks.Heads S h] [Consts.Heads S h] [Claims.Heads S h F]
    [Answers.Heads S h F] [Declarations.Heads S h F] :
    ValSoundW S H (kernel_row% "BT-INDUCT") := by
  row_intro; blocks_heads; consts_heads; claims_heads; answers_heads; declarations_heads
  kclose [Bool.and_assoc, Declarations.blockSafety, extendN_eq]

end Rows
end Mettapedia.Languages.Lean.KernelModule
