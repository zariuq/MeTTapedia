module

public import Mettapedia.Languages.Lean.KernelModule.Tel

/-!
# The data of a block of inductive types

The kernel's heads on the parts of a block: its type formers (how many, how many are declared,
the one at a position, their names and constructors), their constructors and fields (names,
domains, types, the recursive fields, whether a field lies among the indices of the result,
whether a domain mentions a type former), the recursive fields, and containers.

A block's lists are indexed from an offset where the module counts along them: the constructors of
the type formers from the `D`-th on, the recursive fields from position `P` on, the fields from
the `I`-th on.
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace BlockData

/-- Whether the single type former of a block has a constructor whose fields are all proofs or
indices of its result, or none: the second way a block eliminates into every universe. -/
def oneElimCtors : List Constructor → Bool
  | [] => true
  | [c] => InductDecl.fieldsInRet c
  | _ :: _ :: _ => false

def oneElimTypes : List InductiveType → Bool
  | [t] => oneElimCtors t.ctors
  | [] | _ :: _ :: _ => false

/-- The single constructor of a list. -/
def singleCtor : List Constructor → Option Constructor
  | [c] => some c
  | [] | _ :: _ :: _ => none

/-- One constructor without fields: the shape of a target of the K-rule. -/
def kTargetCtors : List Constructor → Bool
  | [c] => c.fields.isEmpty
  | [] | _ :: _ :: _ => false

def kTargetTypes : List InductiveType → Bool
  | [t] => kTargetCtors t.ctors
  | [] | _ :: _ :: _ => false

/-- A field with its position, as a recursive field when it is one. -/
def recSel (p : Field × Nat) : Option (Nat × List Expr × Nat × List Expr) :=
  match p.1.kind with
  | .nonrecursive => none
  | .recursive xs j is => some (p.2, xs, j, is)

def itysLen (h : Host) : HeadSpec
  | [ts], w => ∀ Ts, Read.itypes h ts = some Ts → Read.nat w = some (Ts.length)
  | _, _ => False

/-- The number of leading type formers without a container: the declared ones. -/
def itysNorig (h : Host) : HeadSpec
  | [ts], w =>
    ∀ Ts, Read.itypes h ts = some Ts →
      Read.nat w = some ((Ts.takeWhile (·.container.isNone)).length)
  | _, _ => False

def itysGet (h : Host) : HeadSpec
  | [ts, j], w =>
    ∀ Ts J, Read.itypes h ts = some Ts → Read.nat j = some J →
      Read.opt (Read.itype h) w = some (Ts[J]?)
  | _, _ => False

/-- The constructors of type formers, each with the position of its type former, from `D` on. -/
def itysCtors (h : Host) : HeadSpec
  | [ts, d], w =>
    ∀ Ts D, Read.itypes h ts = some Ts → Read.nat d = some D →
      Read.dctors h w = some ((Ts.zipIdx D).flatMap fun p => p.1.ctors.map (p.2, ·))
  | _, _ => False

def dcsPrefix (h : Host) : HeadSpec
  | [d, cs, rest], w =>
    ∀ D Cs Rest, Read.nat d = some D → Read.ctors h cs = some Cs → Read.dctors h rest = some Rest →
      Read.dctors h w = some (Cs.map (D, ·) ++ Rest)
  | _, _ => False

def dcsLen (h : Host) : HeadSpec
  | [cs], w => ∀ Cs, Read.dctors h cs = some Cs → Read.nat w = some (Cs.length)
  | _, _ => False

/-- The names of the first `N` type formers. -/
def itysNames (h : Host) : HeadSpec
  | [ts, n], w =>
    ∀ Ts N, Read.itypes h ts = some Ts → Read.nat n = some N →
      Read.names h w = some ((Ts.take N).map (·.name))
  | _, _ => False

def itysOneElim (h : Host) : HeadSpec
  | [ts], w => ∀ Ts, Read.itypes h ts = some Ts → Read.bool w = some (oneElimTypes Ts)
  | _, _ => False

def ctorsOneElim (h : Host) : HeadSpec
  | [cs], w => ∀ Cs, Read.ctors h cs = some Cs → Read.bool w = some (oneElimCtors Cs)
  | _, _ => False

def ctorFieldsInRet (h : Host) : HeadSpec
  | [c], w => ∀ C, Read.ctor h c = some C → Read.bool w = some (InductDecl.fieldsInRet C)
  | _, _ => False

/-- Whether every field from the `I`-th on is a proof or occurs among the indices of the result. -/
def fieldsInRet (h : Host) : HeadSpec
  | [fs, i, n, ret], w =>
    ∀ Fs I N Ret, Read.fields h fs = some Fs → Read.nat i = some I → Read.nat n = some N →
      Read.exprs h ret = some Ret →
      Read.bool w =
        some ((Fs.zipIdx I).all fun p => decide (p.1.level ≈ .zero) ||
          Ret.contains (.bvar (N - (p.2 + 1))))
  | _, _ => False

def fieldsLen (h : Host) : HeadSpec
  | [fs], w => ∀ Fs, Read.fields h fs = some Fs → Read.nat w = some (Fs.length)
  | _, _ => False

def fieldsTypes (h : Host) : HeadSpec
  | [fs], w => ∀ Fs, Read.fields h fs = some Fs → Read.exprs h w = some (Fs.map (·.type))
  | _, _ => False

def fieldsDoms (h : Host) : HeadSpec
  | [fs], w => ∀ Fs, Read.fields h fs = some Fs → Read.exprs h w = some (Fs.map (·.dom))
  | _, _ => False

def fieldsGetD (h : Host) : HeadSpec
  | [fs, i], w =>
    ∀ Fs I, Read.fields h fs = some Fs → Read.nat i = some I →
      Read.field h w = some (Fs.getD I default)
  | _, _ => False

/-- The recursive fields, from position `P` on. -/
def fieldsRecFields (h : Host) : HeadSpec
  | [fs, p], w =>
    ∀ Fs P, Read.fields h fs = some Fs → Read.nat p = some P →
      Read.recFields h w = some ((Fs.zipIdx P).filterMap recSel)
  | _, _ => False

def fieldsAnyMentions (h : Host) : HeadSpec
  | [ns, fs], w =>
    ∀ Ns Fs, Read.names h ns = some Ns → Read.fields h fs = some Fs →
      Read.bool w = some (Fs.any (·.dom.mentions Ns))
  | _, _ => False

def rfsLen (h : Host) : HeadSpec
  | [rs], w => ∀ Rs, Read.recFields h rs = some Rs → Read.nat w = some (Rs.length)
  | _, _ => False

def rfsIsEmpty (h : Host) : HeadSpec
  | [rs], w => ∀ Rs, Read.recFields h rs = some Rs → Read.bool w = some (Rs.isEmpty)
  | _, _ => False

/-- Whether a recursive field binds arguments. -/
def rfsAnyBinders (h : Host) : HeadSpec
  | [rs], w =>
    ∀ Rs, Read.recFields h rs = some Rs → Read.bool w = some (Rs.any fun r => !r.2.1.isEmpty)
  | _, _ => False

/-- Whether a declared domain of a constructor mentions a name of the list. -/
def dcsAnyMentions (h : Host) : HeadSpec
  | [ns, cs], w =>
    ∀ Ns Cs, Read.names h ns = some Ns → Read.dctors h cs = some Cs →
      Read.bool w =
        some (Cs.any fun p => p.2.params.any (·.mentions Ns) || p.2.fields.any (·.dom.mentions Ns))
  | _, _ => False

def dcsNoRecFields (h : Host) : HeadSpec
  | [cs], w =>
    ∀ Cs, Read.dctors h cs = some Cs →
      Read.bool w = some (Cs.all fun p => (InductDecl.recFields p.2.fields).isEmpty)
  | _, _ => False

def dcsAnyReflexive (h : Host) : HeadSpec
  | [cs], w =>
    ∀ Cs, Read.dctors h cs = some Cs →
      Read.bool w =
        some (Cs.any fun p => (InductDecl.recFields p.2.fields).any fun r => !r.2.1.isEmpty)
  | _, _ => False

def ctorsSingle (h : Host) : HeadSpec
  | [cs], w => ∀ Cs, Read.ctors h cs = some Cs → Read.opt (Read.ctor h) w = some (singleCtor Cs)
  | _, _ => False

def itysKTarget (h : Host) : HeadSpec
  | [ts], w => ∀ Ts, Read.itypes h ts = some Ts → Read.bool w = some (kTargetTypes Ts)
  | _, _ => False

def ctorsKTarget (h : Host) : HeadSpec
  | [cs], w => ∀ Cs, Read.ctors h cs = some Cs → Read.bool w = some (kTargetCtors Cs)
  | _, _ => False

def ctorsNames (h : Host) : HeadSpec
  | [cs], w => ∀ Cs, Read.ctors h cs = some Cs → Read.names h w = some (Cs.map (·.name))
  | _, _ => False

def ctorsFindIdx (h : Host) : HeadSpec
  | [cs, n], w =>
    ∀ Cs N, Read.ctors h cs = some Cs → Read.name h n = some N →
      Read.nat w = some ((Cs.map (·.name)).findIdx (nameEqB · N))
  | _, _ => False

/-- The position of a name among the names of constructors after one, given whether it names
that one. -/
def ctorsFindIdxK (h : Host) : HeadSpec
  | [b, cs, n], w =>
    ∀ B Cs N, Read.bool b = some B → Read.ctors h cs = some Cs → Read.name h n = some N →
      Read.nat w = some (bif B then 0 else (Cs.map (·.name)).findIdx (nameEqB · N) + 1)
  | _, _ => False

def contIsNone (h : Host) : HeadSpec
  | [c], w => ∀ C, Read.container h c = some C → Read.bool w = some (C.isNone)
  | _, _ => False

theorem field_default :
    (default : Field) = ⟨.sort .zero, .sort .zero, .zero, .nonrecursive⟩ := rfl

theorem recFields_eq (fs : List Field) : InductDecl.recFields fs = (fs.zipIdx 0).filterMap recSel :=
  rfl

theorem fieldsInRet_eq (c : Constructor) :
    InductDecl.fieldsInRet c = (c.fields.zipIdx 0).all fun p =>
      decide (p.1.level ≈ .zero) || c.ret.contains (.bvar (c.fields.length - (p.2 + 1))) := by
  unfold InductDecl.fieldsInRet
  congr 1
  funext p
  rcases p with ⟨f, i⟩
  show (decide (f.level ≈ .zero) || c.ret.contains (.bvar (c.fields.length - 1 - i))) = _
  rw [Nat.sub_sub, Nat.add_comm 1 i]

/-- The heads of `BlockData` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) : Prop where
  itysLen : S "itys.len" = BlockData.itysLen h
  itysNorig : S "itys.norig" = BlockData.itysNorig h
  itysGet : S "itys.get" = BlockData.itysGet h
  itysCtors : S "itys.ctors" = BlockData.itysCtors h
  dcsPrefix : S "dcs.prefix" = BlockData.dcsPrefix h
  dcsLen : S "dcs.len" = BlockData.dcsLen h
  itysNames : S "itys.names" = BlockData.itysNames h
  itysOneElim : S "itys.oneElim" = BlockData.itysOneElim h
  ctorsOneElim : S "ctors.oneElim" = BlockData.ctorsOneElim h
  ctorFieldsInRet : S "ctor.fieldsInRet" = BlockData.ctorFieldsInRet h
  fieldsInRet : S "fields.inRet" = BlockData.fieldsInRet h
  fieldsLen : S "fields.len" = BlockData.fieldsLen h
  fieldsTypes : S "fields.types" = BlockData.fieldsTypes h
  fieldsDoms : S "fields.doms" = BlockData.fieldsDoms h
  fieldsGetD : S "fields.getD" = BlockData.fieldsGetD h
  fieldsRecFields : S "fields.recFields" = BlockData.fieldsRecFields h
  fieldsAnyMentions : S "fields.anyMentions" = BlockData.fieldsAnyMentions h
  rfsLen : S "rfs.len" = BlockData.rfsLen h
  rfsIsEmpty : S "rfs.isEmpty" = BlockData.rfsIsEmpty h
  rfsAnyBinders : S "rfs.anyBinders" = BlockData.rfsAnyBinders h
  dcsAnyMentions : S "dcs.anyMentions" = BlockData.dcsAnyMentions h
  dcsNoRecFields : S "dcs.noRecFields" = BlockData.dcsNoRecFields h
  dcsAnyReflexive : S "dcs.anyReflexive" = BlockData.dcsAnyReflexive h
  ctorsSingle : S "ctors.single" = BlockData.ctorsSingle h
  itysKTarget : S "itys.kTarget" = BlockData.itysKTarget h
  ctorsKTarget : S "ctors.kTarget" = BlockData.ctorsKTarget h
  ctorsNames : S "ctors.names" = BlockData.ctorsNames h
  ctorsFindIdx : S "ctors.findIdx" = BlockData.ctorsFindIdx h
  ctorsFindIdxK : S "ctors.findIdx.k" = BlockData.ctorsFindIdxK h
  contIsNone : S "cont.isNone" = BlockData.contIsNone h

end BlockData

set_option hygiene false in
/-- Rewrite the heads of `BlockData` to their specifications, and unfold those. -/
macro "blockdata_heads" : tactic => `(tactic| try simp only [
  BlockData.Heads.itysLen (S := S) (h := h), BlockData.Heads.itysNorig (S := S) (h := h),
  BlockData.Heads.itysGet (S := S) (h := h), BlockData.Heads.itysCtors (S := S) (h := h),
  BlockData.Heads.dcsPrefix (S := S) (h := h), BlockData.Heads.dcsLen (S := S) (h := h),
  BlockData.Heads.itysNames (S := S) (h := h), BlockData.Heads.itysOneElim (S := S) (h := h),
  BlockData.Heads.ctorsOneElim (S := S) (h := h),
  BlockData.Heads.ctorFieldsInRet (S := S) (h := h),
  BlockData.Heads.fieldsInRet (S := S) (h := h), BlockData.Heads.fieldsLen (S := S) (h := h),
  BlockData.Heads.fieldsTypes (S := S) (h := h), BlockData.Heads.fieldsDoms (S := S) (h := h),
  BlockData.Heads.fieldsGetD (S := S) (h := h),
  BlockData.Heads.fieldsRecFields (S := S) (h := h),
  BlockData.Heads.fieldsAnyMentions (S := S) (h := h), BlockData.Heads.rfsLen (S := S) (h := h),
  BlockData.Heads.rfsIsEmpty (S := S) (h := h), BlockData.Heads.rfsAnyBinders (S := S) (h := h),
  BlockData.Heads.dcsAnyMentions (S := S) (h := h),
  BlockData.Heads.dcsNoRecFields (S := S) (h := h),
  BlockData.Heads.dcsAnyReflexive (S := S) (h := h),
  BlockData.Heads.ctorsSingle (S := S) (h := h), BlockData.Heads.itysKTarget (S := S) (h := h),
  BlockData.Heads.ctorsKTarget (S := S) (h := h), BlockData.Heads.ctorsNames (S := S) (h := h),
  BlockData.Heads.ctorsFindIdx (S := S) (h := h),
  BlockData.Heads.ctorsFindIdxK (S := S) (h := h), BlockData.Heads.contIsNone (S := S) (h := h),
  BlockData.itysLen, BlockData.itysNorig, BlockData.itysGet, BlockData.itysCtors,
  BlockData.dcsPrefix, BlockData.dcsLen, BlockData.itysNames, BlockData.itysOneElim,
  BlockData.ctorsOneElim, BlockData.ctorFieldsInRet, BlockData.fieldsInRet, BlockData.fieldsLen,
  BlockData.fieldsTypes, BlockData.fieldsDoms, BlockData.fieldsGetD, BlockData.fieldsRecFields,
  BlockData.fieldsAnyMentions, BlockData.rfsLen, BlockData.rfsIsEmpty, BlockData.rfsAnyBinders,
  BlockData.dcsAnyMentions, BlockData.dcsNoRecFields, BlockData.dcsAnyReflexive,
  BlockData.ctorsSingle, BlockData.itysKTarget, BlockData.ctorsKTarget, BlockData.ctorsNames,
  BlockData.ctorsFindIdx, BlockData.ctorsFindIdxK, BlockData.contIsNone] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host}

theorem «ITYS-LEN-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-LEN-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-LEN-CONS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-LEN-CONS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-NORIG-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-NORIG-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-NORIG-NONE» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-NORIG-NONE") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-NORIG-SOME» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-NORIG-SOME") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-GET-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-GET-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-GET-Z» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-GET-Z") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-GET-S» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-GET-S") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-CTORS-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-CTORS-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-CTORS-CONS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-CTORS-CONS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «DCS-PREFIX-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "DCS-PREFIX-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «DCS-PREFIX-CONS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "DCS-PREFIX-CONS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «DCS-LEN-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "DCS-LEN-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «DCS-LEN-CONS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "DCS-LEN-CONS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-NAMES-Z» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-NAMES-Z") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-NAMES-S-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-NAMES-S-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-NAMES-S-CONS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-NAMES-S-CONS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-LEN-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-LEN-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-LEN-CONS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-LEN-CONS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-TYPES-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-TYPES-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-TYPES-CONS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-TYPES-CONS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-GETD-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-GETD-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-GETD-Z» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-GETD-Z") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-GETD-S» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-GETD-S") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTOR-FIELDSINRET» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTOR-FIELDSINRET") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-INRET-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-INRET-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-INRET-CONS»
    [Prim.Heads S] [Data.Heads S] [Level.Heads S] [Tel.Heads S h] [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-INRET-CONS") := by
  row_intro; prim_heads; data_heads; level_heads; tel_heads; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-ONEELIM-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-ONEELIM-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-ONEELIM-ONE» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-ONEELIM-ONE") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-ONEELIM-MORE» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-ONEELIM-MORE") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-ONEELIM-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-ONEELIM-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-ONEELIM-ONE» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-ONEELIM-ONE") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-ONEELIM-MORE» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-ONEELIM-MORE") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-RECFIELDS-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-RECFIELDS-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-RECFIELDS-NONREC» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-RECFIELDS-NONREC") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-RECFIELDS-REC» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-RECFIELDS-REC") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «RFS-LEN-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "RFS-LEN-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «RFS-LEN-CONS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "RFS-LEN-CONS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «RFS-ISEMPTY-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "RFS-ISEMPTY-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «RFS-ISEMPTY-CONS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "RFS-ISEMPTY-CONS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «DCS-ANYMENTIONS-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "DCS-ANYMENTIONS-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «DCS-ANYMENTIONS-CONS» [Prim.Heads S] [Tel.Heads S h] [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "DCS-ANYMENTIONS-CONS") := by
  row_intro; prim_heads; tel_heads; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-ANYMENTIONS-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-ANYMENTIONS-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-ANYMENTIONS-CONS» [Prim.Heads S] [Tel.Heads S h] [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-ANYMENTIONS-CONS") := by
  row_intro; prim_heads; tel_heads; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «DCS-NORECFIELDS-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "DCS-NORECFIELDS-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «DCS-NORECFIELDS-CONS» [Prim.Heads S] [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "DCS-NORECFIELDS-CONS") := by
  row_intro; prim_heads; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-SINGLE-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-SINGLE-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-SINGLE-ONE» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-SINGLE-ONE") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-SINGLE-MORE» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-SINGLE-MORE") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CONT-ISNONE-NONE» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CONT-ISNONE-NONE") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CONT-ISNONE-SOME» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CONT-ISNONE-SOME") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «DCS-ANYREFLEXIVE-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "DCS-ANYREFLEXIVE-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «DCS-ANYREFLEXIVE-CONS» [Prim.Heads S] [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "DCS-ANYREFLEXIVE-CONS") := by
  row_intro; prim_heads; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «RFS-ANYBINDERS-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "RFS-ANYBINDERS-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «RFS-ANYBINDERS-NOXS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "RFS-ANYBINDERS-NOXS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «RFS-ANYBINDERS-XS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "RFS-ANYBINDERS-XS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-KTARGET-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-KTARGET-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-KTARGET-ONE» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-KTARGET-ONE") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «ITYS-KTARGET-MORE» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "ITYS-KTARGET-MORE") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-KTARGET-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-KTARGET-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-KTARGET-NOFIELDS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-KTARGET-NOFIELDS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-KTARGET-FIELDS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-KTARGET-FIELDS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-KTARGET-MORE» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-KTARGET-MORE") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-NAMES-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-NAMES-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-NAMES-CONS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-NAMES-CONS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-FINDIDX-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-FINDIDX-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-FINDIDX-CONS» [Prim.Heads S] [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-FINDIDX-CONS") := by
  row_intro; prim_heads; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-FINDIDX-K-T» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-FINDIDX-K-T") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «CTORS-FINDIDX-K-F» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "CTORS-FINDIDX-K-F") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-DOMS-NIL» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-DOMS-NIL") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

theorem «FIELDS-DOMS-CONS» [BlockData.Heads S h] :
    ValSoundW S H (kernel_row% "FIELDS-DOMS-CONS") := by
  row_intro; blockdata_heads
  kclose [List.takeWhile_cons, List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons,
    BlockData.oneElimTypes, BlockData.oneElimCtors, BlockData.singleCtor, BlockData.kTargetCtors,
    BlockData.kTargetTypes, BlockData.recSel, BlockData.field_default, BlockData.fieldsInRet_eq,
    BlockData.recFields_eq, List.filterMap_cons, List.findIdx_cons, List.any_cons, List.all_cons,
    Read.name_eqB, Function.comp_def, Bool.or_assoc, Bool.and_assoc, Bool.beq_eq_decide_eq,
    Consts.eqB_eq_decide, List.contains_cons, Expr.mentions, Tel.any_names, Tel.any_decide_eq]

end Rows

end Mettapedia.Languages.Lean.KernelModule
