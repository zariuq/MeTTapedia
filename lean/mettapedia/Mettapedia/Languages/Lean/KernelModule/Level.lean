module

public import Mettapedia.Languages.Lean.KernelModule.Data

/-!
# Levels

The kernel's heads on universe levels and lists of them: well-formedness below a bound,
instantiation of the parameters, length and lookup, structural equality (formers compared by
number first), and lean4lean's decision of equivalence: the bound of the parameters, the zeroness
patterns, the max stacks of atoms and their domination (`Lean4Lean.VLevel.leB`). The `.k` heads
continue a conjunction or a disjunction after its first operand; `lv.eq.k` receives whether the
formers agree.
-/

@[expose] public section

set_option autoImplicit false

open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Level

/-- The former of a level, by number: the module compares the formers of two levels before their
parts. -/
def tag : VLevel → ℕ
  | .zero => 0
  | .succ _ => 1
  | .max _ _ => 2
  | .imax _ _ => 3
  | .param _ => 4

/-- `VLevel.WF`, decided. -/
def lvWf : HeadSpec
  | [u, l], w =>
    ∀ U L, Read.nat u = some U → Read.level l = some L → Read.bool w = some (decide (L.WF U))
  | _, _ => False

def lvsWf : HeadSpec
  | [u, ls], w =>
    ∀ U Ls, Read.nat u = some U → Read.levels ls = some Ls →
      Read.bool w = some (decide (∀ l ∈ Ls, l.WF U))
  | _, _ => False

/-- `VLevel.inst`. -/
def lvInst : HeadSpec
  | [ls, l], w =>
    ∀ Ls L, Read.levels ls = some Ls → Read.level l = some L → Read.level w = some (L.inst Ls)
  | _, _ => False

def lvsInst : HeadSpec
  | [ls, us], w =>
    ∀ Ls Us, Read.levels ls = some Ls → Read.levels us = some Us →
      Read.levels w = some (Us.map (VLevel.inst Ls))
  | _, _ => False

def lvsGetD0 : HeadSpec
  | [ls, i], w =>
    ∀ Ls I, Read.levels ls = some Ls → Read.nat i = some I → Read.level w = some (Ls.getD I .zero)
  | _, _ => False

def lvsLen : HeadSpec
  | [ls], w => ∀ Ls, Read.levels ls = some Ls → Read.nat w = some (Ls.length)
  | _, _ => False

def lvTag : HeadSpec
  | [l], w => ∀ L, Read.level l = some L → Read.nat w = some (tag L)
  | _, _ => False

/-- Structural equality. -/
def lvEq : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.level a = some A → Read.level b = some B → Read.bool w = some (decide (A = B))
  | _, _ => False

/-- Structural equality, given whether the formers agree. -/
def lvEqK : HeadSpec
  | [c, a, b], w =>
    ∀ C A B, Read.bool c = some C → Read.level a = some A → Read.level b = some B →
      C = decide (tag A = tag B) → Read.bool w = some (decide (A = B))
  | _, _ => False

def lvsEq : HeadSpec
  | [a, b], w =>
    ∀ As Bs, Read.levels a = some As → Read.levels b = some Bs →
      Read.bool w = some (decide (As = Bs))
  | _, _ => False

/-- Equivalence, decided. -/
def lvEquiv : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.level a = some A → Read.level b = some B → Read.bool w = some (decide (A ≈ B))
  | _, _ => False

def lvEquivK : HeadSpec
  | [x, a, b], w =>
    ∀ X A B, Read.bool x = some X → Read.level a = some A → Read.level b = some B →
      Read.bool w = some (X && VLevel.leB B A)
  | _, _ => False

def lvsEquivB : HeadSpec
  | [a, b], w =>
    ∀ As Bs, Read.levels a = some As → Read.levels b = some Bs →
      Read.bool w = some (levelsEqvB As Bs)
  | _, _ => False

def lvsEquivBK : HeadSpec
  | [x, aa, bs], w =>
    ∀ X As Bs, Read.bool x = some X → Read.levels aa = some As → Read.levels bs = some Bs →
      Read.bool w = some (X && levelsEqvB As Bs)
  | _, _ => False

def lvLeB : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.level a = some A → Read.level b = some B → Read.bool w = some (VLevel.leB A B)
  | _, _ => False

def lvLeBAll : HeadSpec
  | [ps, a, b], w =>
    ∀ Ps A B, Read.patterns ps = some Ps → Read.level a = some A → Read.level b = some B →
      Read.bool w = some (Ps.all fun σ => VLevel.leStack (VLevel.flat σ A) (VLevel.flat σ B))
  | _, _ => False

def lvLeBAllK : HeadSpec
  | [x, ps, a, b], w =>
    ∀ X Ps A B, Read.bool x = some X → Read.patterns ps = some Ps → Read.level a = some A →
      Read.level b = some B →
      Read.bool w = some (X && Ps.all fun σ => VLevel.leStack (VLevel.flat σ A) (VLevel.flat σ B))
  | _, _ => False

def lvBound : HeadSpec
  | [l], w => ∀ L, Read.level l = some L → Read.nat w = some (L.bound)
  | _, _ => False

def lvPatterns : HeadSpec
  | [n], w => ∀ N, Read.nat n = some N → Read.patterns w = some (VLevel.patterns N)
  | _, _ => False

def bssExtend : HeadSpec
  | [ps], w =>
    ∀ Ps, Read.patterns ps = some Ps →
      Read.patterns w = some (Ps.flatMap fun σ => [false :: σ, true :: σ])
  | _, _ => False

def lvFlat : HeadSpec
  | [s, l], w =>
    ∀ σ L, Read.bools s = some σ → Read.level l = some L → Read.atoms w = some (VLevel.flat σ L)
  | _, _ => False

def lvFlatImax : HeadSpec
  | [b, s, l], w =>
    ∀ Bs σ L, Read.atoms b = some Bs → Read.bools s = some σ → Read.level l = some L →
      Read.atoms w = some (if Bs.isEmpty then [] else VLevel.flat σ L ++ Bs)
  | _, _ => False

def lvFlatParam : HeadSpec
  | [b, i], w =>
    ∀ B I, Read.bool b = some B → Read.nat i = some I →
      Read.atoms w = some (if B then [(some I, 0)] else [])
  | _, _ => False

def bsGetDf : HeadSpec
  | [s, i], w =>
    ∀ σ I, Read.bools s = some σ → Read.nat i = some I → Read.bool w = some (σ.getD I false)
  | _, _ => False

def atSucc : HeadSpec
  | [a], w => ∀ A, Read.atom a = some A → Read.atom w = some (A.succ)
  | _, _ => False

def atsMapSucc : HeadSpec
  | [aa], w => ∀ As, Read.atoms aa = some As → Read.atoms w = some (As.map VLevel.Atom.succ)
  | _, _ => False

def atsAppend : HeadSpec
  | [aa, bs], w =>
    ∀ As Bs, Read.atoms aa = some As → Read.atoms bs = some Bs → Read.atoms w = some (As ++ Bs)
  | _, _ => False

def atLe : HeadSpec
  | [a, b], w => ∀ A B, Read.atom a = some A → Read.atom b = some B → Read.bool w = some (A.le B)
  | _, _ => False

def atsLeStack : HeadSpec
  | [s, t], w =>
    ∀ Ss Ts, Read.atoms s = some Ss → Read.atoms t = some Ts →
      Read.bool w = some (VLevel.leStack Ss Ts)
  | _, _ => False

def atsLeStackK : HeadSpec
  | [x, s, t], w =>
    ∀ X Ss Ts, Read.bool x = some X → Read.atoms s = some Ss → Read.atoms t = some Ts →
      Read.bool w = some (X && VLevel.leStack Ss Ts)
  | _, _ => False

def atsAnyLe : HeadSpec
  | [t, a], w =>
    ∀ Ts A, Read.atoms t = some Ts → Read.atom a = some A → Read.bool w = some (Ts.any A.le)
  | _, _ => False

def atsAnyLeK : HeadSpec
  | [x, t, a], w =>
    ∀ X Ts A, Read.bool x = some X → Read.atoms t = some Ts → Read.atom a = some A →
      Read.bool w = some (X || Ts.any A.le)
  | _, _ => False

def lvNeverZero : HeadSpec
  | [l], w => ∀ L, Read.level l = some L → Read.bool w = some (levelNeverZero L)
  | _, _ => False

def pgNeverProp : HeadSpec
  | [pg, l], w =>
    ∀ P L, Read.pg pg = some P → Read.level l = some L → Read.bool w = some (neverPropB P L)
  | _, _ => False

theorem decide_eq_false_of_tag {a b : VLevel} (h : ¬tag a = tag b) : decide (a = b) = false :=
  decide_eq_false fun e => h (e ▸ rfl)

theorem decide_le (a b : VLevel) : decide (a ≤ b) = VLevel.leB a b := by
  rcases hb : VLevel.leB a b
  · exact decide_eq_false fun hab => by rw [VLevel.leB_iff.mpr hab] at hb; cases hb
  · exact decide_eq_true (VLevel.leB_iff.mp hb)

theorem decide_equiv (a b : VLevel) :
    decide (a ≈ b) = (VLevel.leB a b && VLevel.leB b a) := by
  rw [← decide_le, ← decide_le, ← Bool.decide_and]
  exact decide_eq_decide.mpr VLevel.le_antisymm_iff

/-- The heads of `Level` have their specifications. -/
class Heads (S : KernelModule.Heads) : Prop where
  lvWf : S "lv.wf" = Level.lvWf
  lvsWf : S "lvs.wf" = Level.lvsWf
  lvInst : S "lv.inst" = Level.lvInst
  lvsInst : S "lvs.inst" = Level.lvsInst
  lvsGetD0 : S "lvs.getD0" = Level.lvsGetD0
  lvsLen : S "lvs.len" = Level.lvsLen
  lvTag : S "lv.tag" = Level.lvTag
  lvEq : S "lv.eq" = Level.lvEq
  lvEqK : S "lv.eq.k" = Level.lvEqK
  lvsEq : S "lvs.eq" = Level.lvsEq
  lvEquiv : S "lv.equiv" = Level.lvEquiv
  lvEquivK : S "lv.equiv.k" = Level.lvEquivK
  lvsEquivB : S "lvs.equivB" = Level.lvsEquivB
  lvsEquivBK : S "lvs.equivB.k" = Level.lvsEquivBK
  lvLeB : S "lv.leB" = Level.lvLeB
  lvLeBAll : S "lv.leB.all" = Level.lvLeBAll
  lvLeBAllK : S "lv.leB.all.k" = Level.lvLeBAllK
  lvBound : S "lv.bound" = Level.lvBound
  lvPatterns : S "lv.patterns" = Level.lvPatterns
  bssExtend : S "bss.extend" = Level.bssExtend
  lvFlat : S "lv.flat" = Level.lvFlat
  lvFlatImax : S "lv.flat.imax" = Level.lvFlatImax
  lvFlatParam : S "lv.flat.param" = Level.lvFlatParam
  bsGetDf : S "bs.getDf" = Level.bsGetDf
  atSucc : S "at.succ" = Level.atSucc
  atsMapSucc : S "ats.mapSucc" = Level.atsMapSucc
  atsAppend : S "ats.append" = Level.atsAppend
  atLe : S "at.le" = Level.atLe
  atsLeStack : S "ats.leStack" = Level.atsLeStack
  atsLeStackK : S "ats.leStack.k" = Level.atsLeStackK
  atsAnyLe : S "ats.anyLe" = Level.atsAnyLe
  atsAnyLeK : S "ats.anyLe.k" = Level.atsAnyLeK
  lvNeverZero : S "lv.neverZero" = Level.lvNeverZero
  pgNeverProp : S "pg.neverProp" = Level.pgNeverProp

end Level

set_option hygiene false in
/-- Rewrite the heads of `Level` to their specifications, and unfold those. -/
macro "level_heads" : tactic => `(tactic| try simp only [
  Level.Heads.lvWf (S := S), Level.Heads.lvsWf (S := S), Level.Heads.lvInst (S := S),
  Level.Heads.lvsInst (S := S), Level.Heads.lvsGetD0 (S := S), Level.Heads.lvsLen (S := S),
  Level.Heads.lvTag (S := S), Level.Heads.lvEq (S := S), Level.Heads.lvEqK (S := S),
  Level.Heads.lvsEq (S := S), Level.Heads.lvEquiv (S := S), Level.Heads.lvEquivK (S := S),
  Level.Heads.lvsEquivB (S := S), Level.Heads.lvsEquivBK (S := S), Level.Heads.lvLeB (S := S),
  Level.Heads.lvLeBAll (S := S), Level.Heads.lvLeBAllK (S := S), Level.Heads.lvBound (S := S),
  Level.Heads.lvPatterns (S := S), Level.Heads.bssExtend (S := S), Level.Heads.lvFlat (S := S),
  Level.Heads.lvFlatImax (S := S), Level.Heads.lvFlatParam (S := S),
  Level.Heads.bsGetDf (S := S), Level.Heads.atSucc (S := S), Level.Heads.atsMapSucc (S := S),
  Level.Heads.atsAppend (S := S), Level.Heads.atLe (S := S), Level.Heads.atsLeStack (S := S),
  Level.Heads.atsLeStackK (S := S), Level.Heads.atsAnyLe (S := S),
  Level.Heads.atsAnyLeK (S := S), Level.Heads.lvNeverZero (S := S),
  Level.Heads.pgNeverProp (S := S), Level.lvWf, Level.lvsWf, Level.lvInst, Level.lvsInst,
  Level.lvsGetD0, Level.lvsLen, Level.lvTag, Level.lvEq, Level.lvEqK, Level.lvsEq, Level.lvEquiv,
  Level.lvEquivK, Level.lvsEquivB, Level.lvsEquivBK, Level.lvLeB, Level.lvLeBAll,
  Level.lvLeBAllK, Level.lvBound, Level.lvPatterns, Level.bssExtend, Level.lvFlat,
  Level.lvFlatImax, Level.lvFlatParam, Level.bsGetDf, Level.atSucc, Level.atsMapSucc,
  Level.atsAppend, Level.atLe, Level.atsLeStack, Level.atsLeStackK, Level.atsAnyLe,
  Level.atsAnyLeK, Level.lvNeverZero, Level.pgNeverProp] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels}

theorem «LV-WF-ZERO» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-WF-ZERO") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-WF-SUCC» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-WF-SUCC") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-WF-MAX» [Prim.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-WF-MAX") := by
  row_intro; prim_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-WF-IMAX» [Prim.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-WF-IMAX") := by
  row_intro; prim_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-WF-PARAM» [Data.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-WF-PARAM") := by
  row_intro; data_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-WF-NIL» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-WF-NIL") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-WF-CONS» [Prim.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-WF-CONS") := by
  row_intro; prim_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-INST-ZERO» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-INST-ZERO") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-INST-SUCC» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-INST-SUCC") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-INST-MAX» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-INST-MAX") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-INST-IMAX» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-INST-IMAX") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-INST-PARAM» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-INST-PARAM") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-GETD0-NIL» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-GETD0-NIL") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-GETD0-Z» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-GETD0-Z") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-GETD0-S» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-GETD0-S") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-INST-NIL» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-INST-NIL") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-INST-CONS» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-INST-CONS") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-LEN-NIL» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-LEN-NIL") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-LEN-CONS» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-LEN-CONS") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-TAG-ZERO» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-TAG-ZERO") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-TAG-SUCC» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-TAG-SUCC") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-TAG-MAX» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-TAG-MAX") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-TAG-IMAX» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-TAG-IMAX") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-TAG-PARAM» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-TAG-PARAM") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-EQ» [Prim.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-EQ") := by
  row_intro; prim_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-EQ-K-F» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-EQ-K-F") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-EQ-K-ZERO» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-EQ-K-ZERO") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-EQ-K-SUCC» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-EQ-K-SUCC") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-EQ-K-MAX» [Prim.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-EQ-K-MAX") := by
  row_intro; prim_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-EQ-K-IMAX» [Prim.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-EQ-K-IMAX") := by
  row_intro; prim_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-EQ-K-PARAM» [Prim.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-EQ-K-PARAM") := by
  row_intro; prim_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-EQ-NN» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-EQ-NN") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-EQ-NC» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-EQ-NC") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-EQ-CN» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-EQ-CN") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-EQ-CC» [Prim.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-EQ-CC") := by
  row_intro; prim_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-EQUIV» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-EQUIV") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-EQUIV-K-F» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-EQUIV-K-F") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-EQUIV-K-T» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-EQUIV-K-T") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-EQUIVB-NN» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-EQUIVB-NN") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-EQUIVB-NC» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-EQUIVB-NC") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-EQUIVB-CN» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-EQUIVB-CN") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-EQUIVB-CC» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-EQUIVB-CC") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-EQUIVB-K-F» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-EQUIVB-K-F") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LVS-EQUIVB-K-T» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LVS-EQUIVB-K-T") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-LEB» [Data.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-LEB") := by
  row_intro; data_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-LEB-ALL-NIL» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-LEB-ALL-NIL") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-LEB-ALL-CONS» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-LEB-ALL-CONS") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-LEB-ALL-K-F» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-LEB-ALL-K-F") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-LEB-ALL-K-T» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-LEB-ALL-K-T") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-BOUND-ZERO» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-BOUND-ZERO") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-BOUND-SUCC» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-BOUND-SUCC") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-BOUND-MAX» [Data.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-BOUND-MAX") := by
  row_intro; data_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-BOUND-IMAX» [Data.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-BOUND-IMAX") := by
  row_intro; data_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-BOUND-PARAM» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-BOUND-PARAM") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-PATTERNS-Z» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-PATTERNS-Z") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-PATTERNS-S» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-PATTERNS-S") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «BSS-EXTEND-NIL» [Level.Heads S] :
    ValSoundW S H (kernel_row% "BSS-EXTEND-NIL") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «BSS-EXTEND-CONS» [Level.Heads S] :
    ValSoundW S H (kernel_row% "BSS-EXTEND-CONS") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-FLAT-ZERO» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-FLAT-ZERO") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-FLAT-SUCC» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-FLAT-SUCC") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-FLAT-MAX» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-FLAT-MAX") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-FLAT-IMAX» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-FLAT-IMAX") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-FLAT-IMAX-NIL» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-FLAT-IMAX-NIL") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-FLAT-IMAX-CONS» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-FLAT-IMAX-CONS") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-FLAT-PARAM» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-FLAT-PARAM") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-FLAT-PARAM-T» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-FLAT-PARAM-T") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-FLAT-PARAM-F» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-FLAT-PARAM-F") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «BS-GETDF-NIL» [Level.Heads S] :
    ValSoundW S H (kernel_row% "BS-GETDF-NIL") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «BS-GETDF-Z» [Level.Heads S] :
    ValSoundW S H (kernel_row% "BS-GETDF-Z") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «BS-GETDF-S» [Level.Heads S] :
    ValSoundW S H (kernel_row% "BS-GETDF-S") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «AT-SUCC-C» [Level.Heads S] :
    ValSoundW S H (kernel_row% "AT-SUCC-C") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «AT-SUCC-P» [Level.Heads S] :
    ValSoundW S H (kernel_row% "AT-SUCC-P") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «ATS-MAPSUCC-NIL» [Level.Heads S] :
    ValSoundW S H (kernel_row% "ATS-MAPSUCC-NIL") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «ATS-MAPSUCC-CONS» [Level.Heads S] :
    ValSoundW S H (kernel_row% "ATS-MAPSUCC-CONS") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «ATS-APPEND-NIL» [Level.Heads S] :
    ValSoundW S H (kernel_row% "ATS-APPEND-NIL") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «ATS-APPEND-CONS» [Level.Heads S] :
    ValSoundW S H (kernel_row% "ATS-APPEND-CONS") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «AT-LE-CC» [Data.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "AT-LE-CC") := by
  row_intro; data_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «AT-LE-CP» [Data.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "AT-LE-CP") := by
  row_intro; data_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «AT-LE-PP» [Prim.Heads S] [Data.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "AT-LE-PP") := by
  row_intro; prim_heads; data_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «AT-LE-PC» [Level.Heads S] :
    ValSoundW S H (kernel_row% "AT-LE-PC") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «ATS-LESTACK-NIL» [Level.Heads S] :
    ValSoundW S H (kernel_row% "ATS-LESTACK-NIL") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «ATS-LESTACK-CONS» [Level.Heads S] :
    ValSoundW S H (kernel_row% "ATS-LESTACK-CONS") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «ATS-LESTACK-K-F» [Level.Heads S] :
    ValSoundW S H (kernel_row% "ATS-LESTACK-K-F") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «ATS-LESTACK-K-T» [Level.Heads S] :
    ValSoundW S H (kernel_row% "ATS-LESTACK-K-T") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «ATS-ANYLE-NIL» [Level.Heads S] :
    ValSoundW S H (kernel_row% "ATS-ANYLE-NIL") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «ATS-ANYLE-CONS» [Level.Heads S] :
    ValSoundW S H (kernel_row% "ATS-ANYLE-CONS") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «ATS-ANYLE-K-T» [Level.Heads S] :
    ValSoundW S H (kernel_row% "ATS-ANYLE-K-T") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «ATS-ANYLE-K-F» [Level.Heads S] :
    ValSoundW S H (kernel_row% "ATS-ANYLE-K-F") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-NEVERZERO-ZERO» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-NEVERZERO-ZERO") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-NEVERZERO-SUCC» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-NEVERZERO-SUCC") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-NEVERZERO-MAX» [Prim.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-NEVERZERO-MAX") := by
  row_intro; prim_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-NEVERZERO-IMAX» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-NEVERZERO-IMAX") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «LV-NEVERZERO-PARAM» [Level.Heads S] :
    ValSoundW S H (kernel_row% "LV-NEVERZERO-PARAM") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «PG-NEVERPROP-STRICT» [Level.Heads S] :
    ValSoundW S H (kernel_row% "PG-NEVERPROP-STRICT") := by
  row_intro; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

theorem «PG-NEVERPROP-SEM» [Prim.Heads S] [Level.Heads S] :
    ValSoundW S H (kernel_row% "PG-NEVERPROP-SEM") := by
  row_intro; prim_heads; level_heads
  kclose [Level.tag, Level.decide_eq_false_of_tag, Level.decide_equiv, VLevel.WF, VLevel.inst,
    VLevel.leB, VLevel.flat, VLevel.leStack, VLevel.patterns, VLevel.bound, VLevel.Atom.succ,
    VLevel.Atom.le, levelsEqvB, levelNeverZero, neverPropB]

end Rows

end Mettapedia.Languages.Lean.KernelModule
