module

public import Mettapedia.Languages.Lean.KernelModule.Run

/-! # Diagnosing a failed declaration check -/

@[expose] public section
set_option autoImplicit false

open Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Diagnoses

abbrev Defs := List (Name × Expr × Expr)

def afterSort : Res VLevel → Diagnosis → Diagnosis
  | .ok _, next => next
  | .no, _ => .typeNo
  | .out, _ => .typeOut

def afterValue : Res Unit → Diagnosis → Diagnosis
  | .ok _, next => next
  | .no, _ => .valueNo
  | .out, _ => .valueOut

/-- The two incoming settings can be read independently. The declaration rule
supplies settings differing only in the environment. -/
def sorts (k kv : Setting) (f : ℕ) (all : Defs) : Defs → Diagnosis
  | [] => diagValues kv.ext kv.pg kv.E kv.eqL kv.arithL kv.U kv.safety f all
  | (_, ty, _) :: ds =>
    afterSort (sortRes k.ext k.pg k.E k.eqL k.arithL k.U k.safety f ty) (sorts k kv f all ds)

theorem sorts_eq (k : Setting) (e : Env) (f : ℕ) (all ds : Defs) :
    sorts k {k with E := e} f all ds =
      diagSorts k.ext k.pg k.E e k.eqL k.arithL k.U k.safety f all ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨_, ty, _⟩ := d
    rw [sorts, ih, diagSorts]
    cases sortRes k.ext k.pg k.E k.eqL k.arithL k.U k.safety f ty <;> rfl

theorem values_cons (k : Setting) (f : ℕ) (n : Name) (ty v : Expr) (ds : Defs) :
    diagValues k.ext k.pg k.E k.eqL k.arithL k.U k.safety f ((n, ty, v) :: ds) =
      afterValue (checkRes k.ext k.pg k.E k.eqL k.arithL k.U k.safety f [] v v ty)
        (diagValues k.ext k.pg k.E k.eqL k.arithL k.U k.safety f ds) := by
  rw [diagValues]
  cases checkRes k.ext k.pg k.E k.eqL k.arithL k.U k.safety f [] v v ty <;> rfl

def declDiagnose (h : Host) : HeadSpec
  | [ext, pg, e, eqL, ar, f, d], w =>
    ∀ Ext Pg E EqL Ar F D, Read.bool ext = some Ext → Read.pg pg = some Pg →
      Read.env h e = some E → Read.eqns h eqL = some EqL → Read.ops ar = some Ar →
      Read.num f = some F → Read.decl h d = some D →
      Read.diag w = some (diagnose Ext Pg E EqL Ar F D)
  | _, _ => False

def declDiagSort (h : Host) : HeadSpec
  | [rs, k, f, opt, t], w =>
    ∀ Rs K F V T, Read.res Read.level rs = some Rs → Read.kx h k = some K → Read.num f = some F →
      Read.opt (Read.expr h) opt = some V → Read.expr h t = some T →
      Read.diag w = some (diagSort K.ext K.pg K.E K.eqL K.arithL K.U K.safety F T Rs V)
  | _, _ => False

def declDiagValue : HeadSpec
  | [rv], w =>
    ∀ Rv, Read.res Read.unit rv = some Rv →
      Read.diag w = some (diagValue Rv)
  | _, _ => False

def declDiagInduct (h : Host) : HeadSpec
  | [b, ext, pg, e, et, eqL, s, f, bk], w =>
    ∀ B Ext Pg E Et EqL Sf F Bk, Read.bool b = some B → Read.bool ext = some Ext →
      Read.pg pg = some Pg → Read.env h e = some E → Read.env h et = some Et →
      Read.eqns h eqL = some EqL → Read.safety s = some Sf → Read.num f = some F →
      Read.inductDecl h bk = some Bk →
      Read.diag w = some (if B then Diagnosis.side else
        diagClaims Ext Pg E Et EqL Sf F (Block.blockClaims (sortOf Ext Pg E EqL Sf F)
          (sortOf Ext Pg Et EqL Sf F) Bk))
  | _, _ => False

def declDiagClaims (h : Host) : HeadSpec
  | [rc, ext, pg, e, et, eqL, s, f], w =>
    ∀ Rc Ext Pg E Et EqL Sf F, Read.res (Read.claimPair h) rc = some Rc →
      Read.bool ext = some Ext → Read.pg pg = some Pg → Read.env h e = some E →
      Read.env h et = some Et → Read.eqns h eqL = some EqL → Read.safety s = some Sf →
      Read.num f = some F →
      Read.diag w = some (diagClaims Ext Pg E Et EqL Sf F Rc)
  | _, _ => False

def declDiagClaimsK : HeadSpec
  | [b], w =>
    ∀ B, Read.bool b = some B →
      Read.diag w = some (if B then Diagnosis.blockOut else Diagnosis.block)
  | _, _ => False

def defsDiagSorts (h : Host) : HeadSpec
  | [k, kv, f, ds, all], w =>
    ∀ K Kv F Ds DsAll, Read.kx h k = some K → Read.kx h kv = some Kv → Read.num f = some F →
      Read.defs h ds = some Ds → Read.defs h all = some DsAll →
      Read.diag w = some (sorts K Kv F DsAll Ds)
  | _, _ => False

def defsDiagSortsK (h : Host) : HeadSpec
  | [rs, k, kv, f, ds, all], w =>
    ∀ Rs K Kv F Ds DsAll, Read.res Read.level rs = some Rs → Read.kx h k = some K →
      Read.kx h kv = some Kv → Read.num f = some F → Read.defs h ds = some Ds →
      Read.defs h all = some DsAll →
      Read.diag w = some (afterSort Rs (sorts K Kv F DsAll Ds))
  | _, _ => False

def defsDiagValues (h : Host) : HeadSpec
  | [k, f, ds], w =>
    ∀ K F Ds, Read.kx h k = some K → Read.num f = some F → Read.defs h ds = some Ds →
      Read.diag w = some (diagValues K.ext K.pg K.E K.eqL K.arithL K.U K.safety F Ds)
  | _, _ => False

def defsDiagValuesK (h : Host) : HeadSpec
  | [rv, k, f, ds], w =>
    ∀ Rv K F Ds, Read.res Read.unit rv = some Rv → Read.kx h k = some K → Read.num f = some F →
      Read.defs h ds = some Ds →
      Read.diag w = some (afterValue Rv (diagValues K.ext K.pg K.E K.eqL K.arithL K.U K.safety F Ds))
  | _, _ => False

class Heads (S : KernelModule.Heads) (h : Host) : Prop where
  declDiagnose : S "decl.diagnose" = Diagnoses.declDiagnose h
  declDiagSort : S "decl.diag.sort" = Diagnoses.declDiagSort h
  declDiagValue : S "decl.diag.value" = Diagnoses.declDiagValue
  declDiagInduct : S "decl.diag.induct" = Diagnoses.declDiagInduct h
  declDiagClaims : S "decl.diag.claims" = Diagnoses.declDiagClaims h
  declDiagClaimsK : S "decl.diag.claims.k" = Diagnoses.declDiagClaimsK
  defsDiagSorts : S "defs.diagSorts" = Diagnoses.defsDiagSorts h
  defsDiagSortsK : S "defs.diagSorts.k" = Diagnoses.defsDiagSortsK h
  defsDiagValues : S "defs.diagValues" = Diagnoses.defsDiagValues h
  defsDiagValuesK : S "defs.diagValues.k" = Diagnoses.defsDiagValuesK h

end Diagnoses

set_option hygiene false in
macro "diagnoses_heads" : tactic => `(tactic| try simp only [
  Diagnoses.Heads.declDiagnose (S := S) (h := h),
  Diagnoses.Heads.declDiagSort (S := S) (h := h),
  Diagnoses.Heads.declDiagValue (S := S) (h := h),
  Diagnoses.Heads.declDiagInduct (S := S) (h := h),
  Diagnoses.Heads.declDiagClaims (S := S) (h := h),
  Diagnoses.Heads.declDiagClaimsK (S := S) (h := h),
  Diagnoses.Heads.defsDiagSorts (S := S) (h := h),
  Diagnoses.Heads.defsDiagSortsK (S := S) (h := h),
  Diagnoses.Heads.defsDiagValues (S := S) (h := h),
  Diagnoses.Heads.defsDiagValuesK (S := S) (h := h),
  Diagnoses.declDiagnose,
  Diagnoses.declDiagSort,
  Diagnoses.declDiagValue,
  Diagnoses.declDiagInduct,
  Diagnoses.declDiagClaims,
  Diagnoses.declDiagClaimsK,
  Diagnoses.defsDiagSorts,
  Diagnoses.defsDiagSortsK,
  Diagnoses.defsDiagValues,
  Diagnoses.defsDiagValuesK] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host} {F : KernelModule.Heads}

theorem «DIAG-AXIOM» [Consts.Heads S h] [Infer.Heads S h F] [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-AXIOM") := by
  row_intro; consts_heads; infer_heads; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-DEFN-UNSAFE» [Infer.Heads S h F] [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-DEFN-UNSAFE") := by
  row_intro; infer_heads; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-DEFN-SAFE» [Infer.Heads S h F] [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-DEFN-SAFE") := by
  row_intro; infer_heads; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-DEFN-PARTIAL» [Infer.Heads S h F] [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-DEFN-PARTIAL") := by
  row_intro; infer_heads; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-THM» [Infer.Heads S h F] [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-THM") := by
  row_intro; infer_heads; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-OPAQUE» [Infer.Heads S h F] [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-OPAQUE") := by
  row_intro; infer_heads; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-MUTUAL» [DeclData.Heads S h] [Consts.Heads S h] [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-MUTUAL") := by
  row_intro; decldata_heads; consts_heads; diagnoses_heads
  kclose [diagnose, extendN_eq]
  exact Diagnoses.sorts_eq _ _ _ _ _

theorem «DIAG-DEFS-SORTS-NIL» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-DEFS-SORTS-NIL") := by
  row_intro; diagnoses_heads
  kclose [Diagnoses.sorts, Diagnoses.afterSort, Diagnoses.afterValue, diagValues]

theorem «DIAG-DEFS-SORTS-CONS» [Infer.Heads S h F] [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-DEFS-SORTS-CONS") := by
  row_intro; infer_heads; diagnoses_heads
  kclose [Diagnoses.sorts, Diagnoses.afterSort, Diagnoses.afterValue, diagValues]

theorem «DIAG-DEFS-SORTS-K-OK» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-DEFS-SORTS-K-OK") := by
  row_intro; diagnoses_heads
  kclose [Diagnoses.sorts, Diagnoses.afterSort, Diagnoses.afterValue, diagValues]

theorem «DIAG-DEFS-SORTS-K-NO» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-DEFS-SORTS-K-NO") := by
  row_intro; diagnoses_heads
  kclose [Diagnoses.sorts, Diagnoses.afterSort, Diagnoses.afterValue, diagValues]

theorem «DIAG-DEFS-SORTS-K-OUT» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-DEFS-SORTS-K-OUT") := by
  row_intro; diagnoses_heads
  kclose [Diagnoses.sorts, Diagnoses.afterSort, Diagnoses.afterValue, diagValues]

theorem «DIAG-DEFS-VALUES-NIL» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-DEFS-VALUES-NIL") := by
  row_intro; diagnoses_heads
  kclose [Diagnoses.sorts, Diagnoses.afterSort, Diagnoses.afterValue, diagValues]

theorem «DIAG-DEFS-VALUES-CONS» [Step.Heads S h F] [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-DEFS-VALUES-CONS") := by
  row_intro; step_heads; diagnoses_heads
  kclose [Diagnoses.values_cons]

theorem «DIAG-DEFS-VALUES-K-OK» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-DEFS-VALUES-K-OK") := by
  row_intro; diagnoses_heads
  kclose [Diagnoses.sorts, Diagnoses.afterSort, Diagnoses.afterValue, diagValues]

theorem «DIAG-DEFS-VALUES-K-NO» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-DEFS-VALUES-K-NO") := by
  row_intro; diagnoses_heads
  kclose [Diagnoses.sorts, Diagnoses.afterSort, Diagnoses.afterValue, diagValues]

theorem «DIAG-DEFS-VALUES-K-OUT» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-DEFS-VALUES-K-OUT") := by
  row_intro; diagnoses_heads
  kclose [Diagnoses.sorts, Diagnoses.afterSort, Diagnoses.afterValue, diagValues]

theorem «DIAG-QUOT» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-QUOT") := by
  row_intro; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-INDUCT» [Consts.Heads S h] [Blocks.Heads S h] [Claims.Heads S h F]
    [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-INDUCT") := by
  row_intro; consts_heads; blocks_heads; claims_heads; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-INDUCT-PASS» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-INDUCT-PASS") := by
  row_intro; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-INDUCT-FAIL» [Claims.Heads S h F] [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-INDUCT-FAIL") := by
  row_intro; claims_heads; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-CLAIMS-NO» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-CLAIMS-NO") := by
  row_intro; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-CLAIMS-OUT» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-CLAIMS-OUT") := by
  row_intro; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-CLAIMS-OK» [Claims.Heads S h F] [Prim.Heads S] [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-CLAIMS-OK") := by
  row_intro; claims_heads; prim_heads; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-CLAIMS-K-T» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-CLAIMS-K-T") := by
  row_intro; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-CLAIMS-K-F» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-CLAIMS-K-F") := by
  row_intro; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-SORT-OUT» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-SORT-OUT") := by
  row_intro; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-SORT-NO» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-SORT-NO") := by
  row_intro; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-SORT-OK-NONE» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-SORT-OK-NONE") := by
  row_intro; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-SORT-OK-SOME» [Step.Heads S h F] [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-SORT-OK-SOME") := by
  row_intro; step_heads; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-VALUE-OK» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-VALUE-OK") := by
  row_intro; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-VALUE-NO» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-VALUE-NO") := by
  row_intro; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

theorem «DIAG-VALUE-OUT» [Diagnoses.Heads S h] :
    ValSoundW S H (kernel_row% "DIAG-VALUE-OUT") := by
  row_intro; diagnoses_heads
  kclose [diagnose, diagSort, diagValue, diagClaims, extendN_eq]

end Rows
end Mettapedia.Languages.Lean.KernelModule
