module

public import Mettapedia.Languages.Lean.KernelModule.Blocks

/-!
# What a declaration adds, and the quotient

The kernel's heads on a declaration that need no checking: the records and equations a
declaration adds (`Decl.infos`, `Decl.eqns`), whether it is the quotient's, the
records and names of a block of mutual definitions; and the quotient's names, types, telescope,
computation rule, and the test that `Eq` is installed (`eqInstalledB`).

The module takes the names of `Eq` and of the quotient's constants from the host (`lean-name`), so
the quotient's terms are functions of these names here (`mkTypeOf`, `eqnOf`, ...); at the names
the specification uses, each is the specification's term (`mkType_eq`, `quotEqn_eq`, ...).
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace DeclData

/-- The names of `Eq` and of the quotient's constants, when the host names them all. -/
def namesOf : Option Name → Option Name → Option Name → Option Name → Option Name →
    Option (Name × Name × Name × Name × Name)
  | some a, some b, some c, some d, some e => some (a, b, c, d, e)
  | _, _, _, _, _ => none

/-- The type of `Eq.refl`, `Eq` named `eq` (`canonicalEqReflType`). -/
def eqReflTypeOf (eq : Name) : Expr :=
  .forallE (.sort (.param 0))
    (.forallE (.bvar 0) (.app (.app (.app (.const eq [.param 0]) (.bvar 1)) (.bvar 0)) (.bvar 0)))

/-- The type of `Quot.mk`, `Quot` named `q` (`canonicalQuotMkType`). -/
def mkTypeOf (q : Name) : Expr :=
  .forallE (.sort (.param 0))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.bvar 1) (.app (.app (.const q [.param 0]) (.bvar 2)) (.bvar 1))))

/-- The type of `Quot.lift`, `Eq` named `eq` and `Quot` named `q` (`canonicalQuotLiftType`). -/
def liftTypeOf (eq q : Name) : Expr :=
  let rTy := Expr.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let invTy :=
    Expr.forallE (.bvar 3)
      (.forallE (.bvar 4)
        (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.const eq [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
            (.app (.bvar 3) (.bvar 1)))))
  .forallE (.sort (.param 0))
    (.forallE rTy
      (.forallE (.sort (.param 1))
        (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE invTy
            (.forallE (.app (.app (.const q [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 3))))))

/-- The type of `Quot.ind`, `Quot` named `q` and `Quot.mk` named `mk` (`canonicalQuotIndType`). -/
def indTypeOf (q mk : Name) : Expr :=
  let rTy := Expr.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let qTy2 := Expr.app (.app (.const q [.param 0]) (.bvar 1)) (.bvar 0)
  let qTy4 := Expr.app (.app (.const q [.param 0]) (.bvar 3)) (.bvar 2)
  .forallE (.sort (.param 0))
    (.forallE rTy
      (.forallE (.forallE qTy2 (.sort .zero))
        (.forallE
          (.forallE (.bvar 2)
            (.app (.bvar 1)
              (.app (.app (.app (.const mk [.param 0]) (.bvar 3)) (.bvar 2)) (.bvar 0))))
          (.forallE qTy4 (.app (.bvar 2) (.bvar 0))))))

/-- The telescope of the quotient's computation rule, `Eq` named `eq` (`quotTel`). -/
def telOf (eq : Name) : List Expr :=
  [.sort (.param 0),
   .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)),
   .sort (.param 1),
   .forallE (.bvar 2) (.bvar 1),
   .forallE (.bvar 3)
     (.forallE (.bvar 4)
       (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
         (.app (.app (.app (.const eq [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
           (.app (.bvar 3) (.bvar 1))))),
   .bvar 4]

/-- The redex of the quotient's computation rule, `Quot.lift` named `lift` and `Quot.mk` named
`mk` (`quotLiftRedex`). -/
def liftRedexOf (lift mk : Name) : Expr :=
  .app (.app (.app (.app (.app (.app (.const lift [.param 0, .param 1]) (.bvar 5))
    (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))
    (.app (.app (.app (.const mk [.param 0]) (.bvar 5)) (.bvar 4)) (.bvar 0))

/-- The quotient's computation rule at the names of `Eq`, `Quot`, `Quot.mk`, `Quot.lift` and
`Quot.ind` (`quotEqn`). -/
def eqnOf (n : Name × Name × Name × Name × Name) : Equation where
  uvars := 2
  lhs := Expr.lamTel (telOf n.1) (liftRedexOf n.2.2.2.1 n.2.2.1)
  rhs := Expr.lamTel (telOf n.1) (.app (.bvar 2) (.bvar 0))
  type := Expr.forallTel (telOf n.1) (.bvar 3)

/-- Whether the record of `Eq.refl` is installed, `Eq` named `eq`. -/
def eqInst4 (eq : Name) : Option ConstInfo → Bool
  | some ci => decide (0 < ci.uvars) && ci.type.eqB (eqReflTypeOf eq)
  | none => false

/-- Whether a record is `Eq` as installed, `Eq` named `eq`. -/
def eqInst2 (E : Env) (eq : Name) : ConstInfo → Bool
  | .inductInfo n u t _ _ _ _ [c] _ _ _ =>
    (nameEqB n eq && u == 1 && t.eqB canonicalEqType) && eqInst4 eq (E.lookup c)
  | _ => false

/-- Whether a record, if any, is `Eq` as installed, `Eq` named `eq`. -/
def eqInst1 (E : Env) (eq : Name) : Option ConstInfo → Bool
  | some ci => eqInst2 E eq ci
  | none => false

/-- `Eq`, named `eq`, as the kernel checks it before installing the quotient (`eqInstalledB`). -/
def eqInstalledAt (E : Env) (eq : Name) : Bool := eqInst1 E eq (E.lookup eq)

/-- Whether the type of a theorem is a proposition, given its sort, if any (`checkDecl`). -/
def thmSortB : Option VLevel → Bool
  | some u => decide (u ≈ .zero)
  | none => false

/-- The names of `Eq` and of the quotient's constants. -/
def qNames (h : Host) : HeadSpec
  | [], w =>
    Read.opt (Read.quotNames h) w =
      some (some (eqName, quotName, quotMkName, quotLiftName, quotIndName))
  | _, _ => False

def qNames1 (h : Host) : HeadSpec
  | [a, b, c, d, e], w =>
    ∀ A B C D E, Read.opt (Read.name h) a = some A → Read.opt (Read.name h) b = some B →
      Read.opt (Read.name h) c = some C → Read.opt (Read.name h) d = some D →
      Read.opt (Read.name h) e = some E → Read.opt (Read.quotNames h) w = some (namesOf A B C D E)
  | _, _ => False

def qEqType (h : Host) : HeadSpec
  | [], w => Read.expr h w = some (canonicalEqType)
  | _, _ => False

def qEqReflType (h : Host) : HeadSpec
  | [eq], w => ∀ EQ, Read.name h eq = some EQ → Read.expr h w = some (eqReflTypeOf EQ)
  | _, _ => False

def qType (h : Host) : HeadSpec
  | [], w => Read.expr h w = some (canonicalQuotType)
  | _, _ => False

def qMkType (h : Host) : HeadSpec
  | [q], w => ∀ Q, Read.name h q = some Q → Read.expr h w = some (mkTypeOf Q)
  | _, _ => False

def qLiftType (h : Host) : HeadSpec
  | [eq, q], w =>
    ∀ EQ Q, Read.name h eq = some EQ → Read.name h q = some Q →
      Read.expr h w = some (liftTypeOf EQ Q)
  | _, _ => False

def qIndType (h : Host) : HeadSpec
  | [q, mk], w =>
    ∀ Q MK, Read.name h q = some Q → Read.name h mk = some MK →
      Read.expr h w = some (indTypeOf Q MK)
  | _, _ => False

def qTel (h : Host) : HeadSpec
  | [eq], w => ∀ EQ, Read.name h eq = some EQ → Read.exprs h w = some (telOf EQ)
  | _, _ => False

def qLiftRedex (h : Host) : HeadSpec
  | [lift, mk], w =>
    ∀ LIFT MK, Read.name h lift = some LIFT → Read.name h mk = some MK →
      Read.expr h w = some (liftRedexOf LIFT MK)
  | _, _ => False

def qEqn (h : Host) : HeadSpec
  | [qn], w => ∀ N, Read.quotNames h qn = some N → Read.eqn h w = some (eqnOf N)
  | _, _ => False

def qEqInstalled (h : Host) : HeadSpec
  | [e, eq], w =>
    ∀ E EQ, Read.env h e = some E → Read.name h eq = some EQ →
      Read.bool w = some (eqInstalledAt E EQ)
  | _, _ => False

def qEqInstalled1 (h : Host) : HeadSpec
  | [o, e, eq], w =>
    ∀ O E EQ, Read.opt (Read.ci h) o = some O → Read.env h e = some E → Read.name h eq = some EQ →
      Read.bool w = some (eqInst1 E EQ O)
  | _, _ => False

/-- Whether a record is `Eq` as installed, given whether it is an inductive type. -/
def qEqInstalled2 (h : Host) : HeadSpec
  | [b, ci, e, eq], w =>
    ∀ B C E EQ, Read.bool b = some B → Read.ci h ci = some C → Read.env h e = some E →
      Read.name h eq = some EQ → B = decide (Consts.tag C = 5) → Read.bool w = some (eqInst2 E EQ C)
  | _, _ => False

def qEqInstalled3 (h : Host) : HeadSpec
  | [b, e, c, eq], w =>
    ∀ B E C EQ, Read.bool b = some B → Read.env h e = some E → Read.name h c = some C →
      Read.name h eq = some EQ → Read.bool w = some (B && eqInst4 EQ (E.lookup C))
  | _, _ => False

def qEqInstalled4 (h : Host) : HeadSpec
  | [o, eq], w =>
    ∀ O EQ, Read.opt (Read.ci h) o = some O → Read.name h eq = some EQ →
      Read.bool w = some (eqInst4 EQ O)
  | _, _ => False

def defsRecords (h : Host) : HeadSpec
  | [u, s, ds], w =>
    ∀ U Sf Ds, Read.nat u = some U → Read.safety s = some Sf → Read.defs h ds = some Ds →
      Read.cis h w = some (mutualRecords U Sf Ds)
  | _, _ => False

def defsNames (h : Host) : HeadSpec
  | [ds], w => ∀ Ds, Read.defs h ds = some Ds → Read.names h w = some (Ds.map (·.1))
  | _, _ => False

def declThmSort : HeadSpec
  | [o], w => ∀ O, Read.opt Read.level o = some O → Read.bool w = some (thmSortB O)
  | _, _ => False

def declInfos (h : Host) : HeadSpec
  | [d], w => ∀ D, Read.decl h d = some D → Read.cis h w = some (D.infos)
  | _, _ => False

def declEqns (h : Host) : HeadSpec
  | [d], w => ∀ D, Read.decl h d = some D → Read.eqns h w = some (D.eqns)
  | _, _ => False

def declIsQuot (h : Host) : HeadSpec
  | [d], w => ∀ D, Read.decl h d = some D → Read.bool w = some (D.isQuot)
  | _, _ => False

theorem eqReflType_eq : canonicalEqReflType = eqReflTypeOf eqName := rfl

theorem mkType_eq : canonicalQuotMkType = mkTypeOf quotName := rfl

theorem liftType_eq : canonicalQuotLiftType = liftTypeOf eqName quotName := rfl

theorem indType_eq : canonicalQuotIndType = indTypeOf quotName quotMkName := rfl

theorem tel_eq : quotTel = telOf eqName := rfl

theorem liftRedex_eq : quotLiftRedex = liftRedexOf quotLiftName quotMkName := rfl

theorem quotEqn_eq : quotEqn = eqnOf (eqName, quotName, quotMkName, quotLiftName, quotIndName) :=
  rfl

theorem quotInfos_eq :
    quotInfos =
      [.quotInfo quotName 1 canonicalQuotType .type,
       .quotInfo quotMkName 1 (mkTypeOf quotName) .ctor,
       .quotInfo quotLiftName 2 (liftTypeOf eqName quotName) .lift,
       .quotInfo quotIndName 1 (indTypeOf quotName quotMkName) .ind] := rfl

theorem eqInstalledB_eq (E : Env) : eqInstalledB E = eqInstalledAt E eqName := by
  unfold eqInstalledB eqInstalledAt eqInst1
  rcases E.lookup eqName with _ | ci
  · rfl
  · rcases ci with _ | _ | _ | _ | _ | ⟨n, u, t, np, ni, nn, al, cs, r, rf, x⟩ | _ | _ <;> try rfl
    rcases cs with _ | ⟨c, _ | ⟨c', cs⟩⟩ <;> rfl

theorem eqInst2_of_tag (E : Env) (eq : Name) (C : ConstInfo) (hC : ¬Consts.tag C = 5) :
    eqInst2 E eq C = false := by
  cases C <;> simp_all [Consts.tag, eqInst2]

/-- The heads of `DeclData` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) : Prop where
  qNames : S "quot.names" = DeclData.qNames h
  qNames1 : S "quot.names.1" = DeclData.qNames1 h
  qEqType : S "quot.eqType" = DeclData.qEqType h
  qEqReflType : S "quot.eqReflType" = DeclData.qEqReflType h
  qType : S "quot.type" = DeclData.qType h
  qMkType : S "quot.mkType" = DeclData.qMkType h
  qLiftType : S "quot.liftType" = DeclData.qLiftType h
  qIndType : S "quot.indType" = DeclData.qIndType h
  qTel : S "quot.tel" = DeclData.qTel h
  qLiftRedex : S "quot.liftRedex" = DeclData.qLiftRedex h
  qEqn : S "quot.eqn" = DeclData.qEqn h
  qEqInstalled : S "quot.eqInstalled" = DeclData.qEqInstalled h
  qEqInstalled1 : S "quot.eqInstalled.1" = DeclData.qEqInstalled1 h
  qEqInstalled2 : S "quot.eqInstalled.2" = DeclData.qEqInstalled2 h
  qEqInstalled3 : S "quot.eqInstalled.3" = DeclData.qEqInstalled3 h
  qEqInstalled4 : S "quot.eqInstalled.4" = DeclData.qEqInstalled4 h
  defsRecords : S "defs.records" = DeclData.defsRecords h
  defsNames : S "defs.names" = DeclData.defsNames h
  declThmSort : S "decl.thm.sort" = DeclData.declThmSort
  declInfos : S "decl.infos" = DeclData.declInfos h
  declEqns : S "decl.eqns" = DeclData.declEqns h
  declIsQuot : S "decl.isQuot" = DeclData.declIsQuot h

end DeclData

set_option hygiene false in
/-- Rewrite the heads of `DeclData` to their specifications, and unfold those. -/
macro "decldata_heads" : tactic => `(tactic| try simp only [
  DeclData.Heads.qNames (S := S) (h := h), DeclData.Heads.qNames1 (S := S) (h := h),
  DeclData.Heads.qEqType (S := S) (h := h), DeclData.Heads.qEqReflType (S := S) (h := h),
  DeclData.Heads.qType (S := S) (h := h), DeclData.Heads.qMkType (S := S) (h := h),
  DeclData.Heads.qLiftType (S := S) (h := h), DeclData.Heads.qIndType (S := S) (h := h),
  DeclData.Heads.qTel (S := S) (h := h), DeclData.Heads.qLiftRedex (S := S) (h := h),
  DeclData.Heads.qEqn (S := S) (h := h), DeclData.Heads.qEqInstalled (S := S) (h := h),
  DeclData.Heads.qEqInstalled1 (S := S) (h := h), DeclData.Heads.qEqInstalled2 (S := S) (h := h),
  DeclData.Heads.qEqInstalled3 (S := S) (h := h), DeclData.Heads.qEqInstalled4 (S := S) (h := h),
  DeclData.Heads.defsRecords (S := S) (h := h), DeclData.Heads.defsNames (S := S) (h := h),
  DeclData.Heads.declThmSort (S := S) (h := h), DeclData.Heads.declInfos (S := S) (h := h),
  DeclData.Heads.declEqns (S := S) (h := h), DeclData.Heads.declIsQuot (S := S) (h := h),
  DeclData.qNames, DeclData.qNames1, DeclData.qEqType, DeclData.qEqReflType, DeclData.qType,
  DeclData.qMkType, DeclData.qLiftType, DeclData.qIndType, DeclData.qTel, DeclData.qLiftRedex,
  DeclData.qEqn, DeclData.qEqInstalled, DeclData.qEqInstalled1, DeclData.qEqInstalled2,
  DeclData.qEqInstalled3, DeclData.qEqInstalled4, DeclData.defsRecords, DeclData.defsNames,
  DeclData.declThmSort, DeclData.declInfos, DeclData.declEqns, DeclData.declIsQuot] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host}

theorem «DECL-THM-SORT-NONE» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "DECL-THM-SORT-NONE") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.thmSortB]

theorem «DECL-THM-SORT-SOME» [Level.Heads S] [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "DECL-THM-SORT-SOME") := by
  row_intro; level_heads; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.thmSortB]

theorem «DEFS-RECORDS-NIL» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "DEFS-RECORDS-NIL") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    mutualRecords]

theorem «DEFS-RECORDS-CONS» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "DEFS-RECORDS-CONS") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    mutualRecords]

theorem «DEFS-NAMES-NIL» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "DEFS-NAMES-NIL") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq]

theorem «DEFS-NAMES-CONS» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "DEFS-NAMES-CONS") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq]

theorem «QUOT-NAMES» [DeclData.Heads S h] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "QUOT-NAMES") := by
  row_intro; decldata_heads; host_rels
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.namesOf]

theorem «QUOT-NAMES-1» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-NAMES-1") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.namesOf]

theorem «QUOT-EQ-TYPE» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQ-TYPE") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    canonicalEqType]

theorem «QUOT-EQ-REFL-TYPE» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQ-REFL-TYPE") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.eqReflTypeOf]

theorem «QUOT-TYPE» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-TYPE") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    canonicalQuotType]

theorem «QUOT-MK-TYPE» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-MK-TYPE") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.mkTypeOf]

theorem «QUOT-LIFT-TYPE» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-LIFT-TYPE") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.liftTypeOf]

theorem «QUOT-IND-TYPE» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-IND-TYPE") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.indTypeOf]

theorem «QUOT-TEL» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-TEL") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.telOf]

theorem «QUOT-LIFT-REDEX» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-LIFT-REDEX") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.liftRedexOf]

theorem «QUOT-EQN» [Tel.Heads S h] [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQN") := by
  row_intro; tel_heads; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.eqnOf]

theorem «QUOT-EQINST» [Consts.Heads S h] [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQINST") := by
  row_intro; consts_heads; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.eqInstalledAt]

theorem «QUOT-EQINST-1-NONE» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQINST-1-NONE") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.eqInst1]

theorem «QUOT-EQINST-1-SOME» [Consts.Heads S h] [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQINST-1-SOME") := by
  row_intro; consts_heads; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.eqInst1]

theorem «QUOT-EQINST-2-F» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQINST-2-F") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.eqInst2, DeclData.eqInst2_of_tag]

theorem «QUOT-EQINST-2-ONE» [Prim.Heads S] [Term.Heads S h] [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQINST-2-ONE") := by
  row_intro; prim_heads; term_heads; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.eqInst2, DeclData.eqInst2_of_tag]

theorem «QUOT-EQINST-2-NONE» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQINST-2-NONE") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.eqInst2, DeclData.eqInst2_of_tag]

theorem «QUOT-EQINST-2-MANY» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQINST-2-MANY") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.eqInst2, DeclData.eqInst2_of_tag]

theorem «QUOT-EQINST-3-F» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQINST-3-F") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq]

theorem «QUOT-EQINST-3-T» [Consts.Heads S h] [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQINST-3-T") := by
  row_intro; consts_heads; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq]

theorem «QUOT-EQINST-4-NONE» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQINST-4-NONE") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.eqInst4]

theorem «QUOT-EQINST-4-SOME»
    [Prim.Heads S] [Data.Heads S] [Term.Heads S h] [Consts.Heads S h] [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "QUOT-EQINST-4-SOME") := by
  row_intro; prim_heads; data_heads; term_heads; consts_heads; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    DeclData.eqInst4]

theorem «INFOS-AXIOM» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "INFOS-AXIOM") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.infos, DeclData.quotInfos_eq]

theorem «INFOS-DEFN» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "INFOS-DEFN") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.infos, DeclData.quotInfos_eq]

theorem «INFOS-THM» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "INFOS-THM") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.infos, DeclData.quotInfos_eq]

theorem «INFOS-QUOT» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "INFOS-QUOT") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.infos, DeclData.quotInfos_eq]

theorem «INFOS-OPAQUE» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "INFOS-OPAQUE") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.infos, DeclData.quotInfos_eq]

theorem «INFOS-INDUCT» [Blocks.Heads S h] [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "INFOS-INDUCT") := by
  row_intro; blocks_heads; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.infos, DeclData.quotInfos_eq]

theorem «INFOS-MUTUAL» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "INFOS-MUTUAL") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.infos, DeclData.quotInfos_eq]

theorem «EQNS-AXIOM» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "EQNS-AXIOM") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.eqns, DeclData.quotEqn_eq]

theorem «EQNS-DEFN» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "EQNS-DEFN") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.eqns, DeclData.quotEqn_eq]

theorem «EQNS-THM» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "EQNS-THM") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.eqns, DeclData.quotEqn_eq]

theorem «EQNS-OPAQUE» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "EQNS-OPAQUE") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.eqns, DeclData.quotEqn_eq]

theorem «EQNS-MUTUAL» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "EQNS-MUTUAL") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.eqns, DeclData.quotEqn_eq]

theorem «EQNS-INDUCT» [Blocks.Heads S h] [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "EQNS-INDUCT") := by
  row_intro; blocks_heads; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.eqns, DeclData.quotEqn_eq]

theorem «EQNS-QUOT» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "EQNS-QUOT") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.eqns, DeclData.quotEqn_eq]

theorem «ISQUOT-AXIOM» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "ISQUOT-AXIOM") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.isQuot]

theorem «ISQUOT-DEFN» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "ISQUOT-DEFN") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.isQuot]

theorem «ISQUOT-THM» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "ISQUOT-THM") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.isQuot]

theorem «ISQUOT-OPAQUE» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "ISQUOT-OPAQUE") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.isQuot]

theorem «ISQUOT-INDUCT» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "ISQUOT-INDUCT") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.isQuot]

theorem «ISQUOT-MUTUAL» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "ISQUOT-MUTUAL") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.isQuot]

theorem «ISQUOT-QUOT» [DeclData.Heads S h] :
    ValSoundW S H (kernel_row% "ISQUOT-QUOT") := by
  row_intro; decldata_heads
  kclose [Function.comp_def, Bool.or_assoc, Bool.and_assoc, Read.name_eqB, Bool.beq_eq_decide_eq,
    Decl.isQuot]

end Rows

end Mettapedia.Languages.Lean.KernelModule
