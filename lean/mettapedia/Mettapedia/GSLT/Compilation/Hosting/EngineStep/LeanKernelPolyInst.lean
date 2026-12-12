module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConv
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypedSpec
public import Lean4Lean.Theory.Typing.Strong
import all Lean.Level

/-!
# Level-equivalent instantiation converts in well-formed environments

The conversion rules for constants in §4g of `LeanKernel.tcalc` (`cv/const`, `cv/delta`)
instantiate universe parameters with level simplification (`inst-lvls`), as Lean's kernel does;
`TypedDefEq` instantiates plainly (`substLevelsRaw`). The two instances agree up to level
equivalence (`RawAlphaEq`), and `LeanKernelConv.PolyInstConv` asks that they also convert. This
module proves that property for well-formed environments and discharges it from the soundness
theorems of `LeanKernelConv`.

* **Well-formed environments.** `venv` is an `Ordered` lean4lean environment that is exactly the
  erasure of the allowed part of `E`: `EnvSim` (every allowed constant, unfolding and equation of
  `E` is in `venv`) and its converse `EnvReadBack` (every object of `venv` comes from `E`).
* **Converse erasure** (`typedDefEq_of_isDefEqStrong`). A strong lean4lean derivation reads back
  as a `TypedDefEq` derivation: over every raw context erasing to its context, below any outer
  context, for all raw terms erasing to its three terms, whatever their binder names and binder
  information. Universe parameters are read back over the parameter list without repetitions
  (`dedupNames`, `vToRaw`).
* **`PolyInstConv`** (`polyInstConv_of_wellFormed`, from `instType_conv` and `instValue_conv`).
  lean4lean types the signature (`Ordered.constWF`, `Ordered.defEqWF`), instantiates it
  (`IsDefEq.instL`), passes to the level-equivalent instance (`IsDefEq.eqUpToLevels`), and the
  converse erasure reads the result back, in every context.
* **Soundness** (`convRules_sound_wf`, `convCoreRules_sound_wf`): `convRules_sound` and
  `convCoreRules_sound` with `PolyInstConv` discharged.
* **Controls.** Positive: the polymorphic identity at `Sort (max u u)`, whose level-simplified
  instances, with a renamed implicit binder, convert with the plain ones (`Control.idd_type_conv`,
  `Control.idd_value_conv`). Negative: an environment declaring `c.{u} : d.{max u u} Prop` without
  `d` is simulated by an `Ordered` lean4lean environment, yet `PolyInstConv` fails
  (`Control.polyInstConv_fails_without_readBack`), so `EnvReadBack` cannot be dropped.
-/
@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelPolyInst

open TCalcSpec.LeanKernel TCalcSpec.LeanKernel.Spec
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypedSpec
open Lean4Lean

/-! ## 1. Universe parameter lists without repetition -/

/-- The names of `l`, each kept once (at its last occurrence). -/
def dedupNames : List KName → List KName
  | [] => []
  | a :: l => if a ∈ l then dedupNames l else a :: dedupNames l

theorem mem_dedupNames {n : KName} : ∀ {l : List KName}, n ∈ dedupNames l ↔ n ∈ l
  | [] => Iff.rfl
  | a :: l => by
    unfold dedupNames
    split
    · rename_i ha
      rw [mem_dedupNames]
      constructor
      · exact List.mem_cons_of_mem a
      · intro h
        rcases List.mem_cons.mp h with rfl | h
        · exact ha
        · exact h
    · simp only [List.mem_cons, mem_dedupNames]

theorem nodup_dedupNames : ∀ l : List KName, (dedupNames l).Nodup
  | [] => List.nodup_nil
  | a :: l => by
    unfold dedupNames
    split
    · exact nodup_dedupNames l
    · rename_i ha
      exact List.nodup_cons.mpr ⟨fun h => ha (mem_dedupNames.mp h), nodup_dedupNames l⟩

theorem paramsInScope_mono {ps qs : List KName} (h : ∀ n, n ∈ ps → n ∈ qs) :
    ∀ {l : KLevel}, Level.paramsInScope ps l = true → Level.paramsInScope qs l = true
  | .zero, _ => rfl
  | .succ l, hl => paramsInScope_mono h (l := l) hl
  | .max a b, hl => by
      simp only [Level.paramsInScope, Bool.and_eq_true] at hl ⊢
      exact ⟨paramsInScope_mono h hl.1, paramsInScope_mono h hl.2⟩
  | .imax a b, hl => by
      simp only [Level.paramsInScope, Bool.and_eq_true] at hl ⊢
      exact ⟨paramsInScope_mono h hl.1, paramsInScope_mono h hl.2⟩
  | .param n, hl => by
      simp only [Level.paramsInScope, List.contains_eq_mem, decide_eq_true_eq] at hl ⊢
      exact h n hl

theorem exprLevelsInScope_mono {ps qs : List KName} (h : ∀ n, n ∈ ps → n ∈ qs) :
    ∀ {e : RawExpr}, exprLevelsInScope ps e = true → exprLevelsInScope qs e = true
  | .bvar _, _ | .fvar _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .sort l, he => paramsInScope_mono h (l := l) he
  | .const _ ls, he => by
      simp only [exprLevelsInScope, List.all_eq_true] at he ⊢
      exact fun l hl => paramsInScope_mono h (he l hl)
  | .app f a, he => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at he ⊢
      exact ⟨exprLevelsInScope_mono h he.1, exprLevelsInScope_mono h he.2⟩
  | .lam _ t b _, he => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at he ⊢
      exact ⟨exprLevelsInScope_mono h he.1, exprLevelsInScope_mono h he.2⟩
  | .forallE _ t b _, he => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at he ⊢
      exact ⟨exprLevelsInScope_mono h he.1, exprLevelsInScope_mono h he.2⟩
  | .letE _ t v b _, he => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at he ⊢
      exact ⟨⟨exprLevelsInScope_mono h he.1.1, exprLevelsInScope_mono h he.1.2⟩,
        exprLevelsInScope_mono h he.2⟩
  | .proj _ _ s, he => exprLevelsInScope_mono h (e := s) he

/-! ## 2. Reading lean4lean levels back -/

/-- A lean4lean level read back over the universe parameter names `ps`. -/
def vLevelToK (ps : List KName) : VLevel → KLevel
  | .zero => .zero
  | .succ l => .succ (vLevelToK ps l)
  | .max a b => .max (vLevelToK ps a) (vLevelToK ps b)
  | .imax a b => .imax (vLevelToK ps a) (vLevelToK ps b)
  | .param i => .param (ps.getD i .anonymous)

theorem getD_of_lt {ps : List KName} {i : Nat} (h : i < ps.length) (d : KName) :
    ps.getD i d = ps[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Over parameter names without repetition, reading back and erasing is the identity on
well-formed levels. -/
theorem kLevelToVLevel_vLevelToK {ps : List KName} (hnd : ps.Nodup) :
    ∀ {l : VLevel}, l.WF ps.length → kLevelToVLevel ps (vLevelToK ps l) = l
  | .zero, _ => rfl
  | .succ l, h => congrArg VLevel.succ (kLevelToVLevel_vLevelToK hnd (l := l) h)
  | .max a b, h => by
      simp only [vLevelToK, kLevelToVLevel, kLevelToVLevel_vLevelToK hnd h.1,
        kLevelToVLevel_vLevelToK hnd h.2]
  | .imax a b, h => by
      simp only [vLevelToK, kLevelToVLevel, kLevelToVLevel_vLevelToK hnd h.1,
        kLevelToVLevel_vLevelToK hnd h.2]
  | .param i, h => by
      have h' : i < ps.length := h
      simp only [vLevelToK, kLevelToVLevel, getD_of_lt h', hnd.idxOf_getElem i h']

theorem vLevelToK_scope {ps : List KName} :
    ∀ {l : VLevel}, l.WF ps.length → Level.paramsInScope ps (vLevelToK ps l) = true
  | .zero, _ => rfl
  | .succ l, h => vLevelToK_scope (l := l) h
  | .max a b, h => by
      simp only [vLevelToK, Level.paramsInScope, Bool.and_eq_true]
      exact ⟨vLevelToK_scope h.1, vLevelToK_scope h.2⟩
  | .imax a b, h => by
      simp only [vLevelToK, Level.paramsInScope, Bool.and_eq_true]
      exact ⟨vLevelToK_scope h.1, vLevelToK_scope h.2⟩
  | .param i, h => by
      have h' : i < ps.length := h
      simp only [vLevelToK, Level.paramsInScope, getD_of_lt h', List.contains_eq_mem,
        decide_eq_true_eq]
      exact List.getElem_mem h'

theorem eval_vLevelToK {ps : List KName} (ρ : KName → Nat) :
    ∀ {l : VLevel}, l.WF ps.length → Level.eval ρ (vLevelToK ps l) = l.eval (ps.map ρ)
  | .zero, _ => rfl
  | .succ l, h => by
      simp only [vLevelToK, Level.eval, VLevel.eval, eval_vLevelToK ρ (l := l) h]
  | .max a b, h => by
      simp only [vLevelToK, Level.eval, VLevel.eval, eval_vLevelToK ρ h.1, eval_vLevelToK ρ h.2]
  | .imax a b, h => by
      simp only [vLevelToK, Level.eval, VLevel.eval, eval_vLevelToK ρ h.1, eval_vLevelToK ρ h.2,
        Lean.Nat.imax]
  | .param i, h => by
      have h' : i < ps.length := h
      simp [vLevelToK, Level.eval, VLevel.eval, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h', List.getElem?_eq_getElem (List.length_map ρ ▸ h')]

theorem vLevelToK_semEq {ps : List KName} {l l' : VLevel} (hl : l.WF ps.length)
    (hl' : l'.WF ps.length) (h : l ≈ l') : Level.SemEq (vLevelToK ps l) (vLevelToK ps l') := by
  intro ρ
  rw [eval_vLevelToK ρ hl, eval_vLevelToK ρ hl']
  exact VLevel.equiv_def.mp h _

/-! ## 3. Erased levels: scope and equivalence -/

theorem scope_of_kLevelToVLevel_wf {ps : List KName} :
    ∀ {l : KLevel}, (kLevelToVLevel ps l).WF ps.length → Level.paramsInScope ps l = true
  | .zero, _ => rfl
  | .succ l, h => scope_of_kLevelToVLevel_wf (l := l) h
  | .max a b, h => by
      simp only [Level.paramsInScope, Bool.and_eq_true]
      exact ⟨scope_of_kLevelToVLevel_wf h.1, scope_of_kLevelToVLevel_wf h.2⟩
  | .imax a b, h => by
      simp only [Level.paramsInScope, Bool.and_eq_true]
      exact ⟨scope_of_kLevelToVLevel_wf h.1, scope_of_kLevelToVLevel_wf h.2⟩
  | .param n, h => by
      have h' : ps.idxOf n < ps.length := h
      simp only [Level.paramsInScope, List.contains_eq_mem, decide_eq_true_eq]
      exact List.idxOf_lt_length_iff.mp h'

theorem eval_levelAssign_map {ps : List KName} (ρ : KName → Nat) :
    ∀ {l : KLevel}, Level.paramsInScope ps l = true →
      Level.eval (levelAssign ps (ps.map ρ)) l = Level.eval ρ l
  | .zero, _ => rfl
  | .succ l, h => by simp only [Level.eval, eval_levelAssign_map ρ (l := l) h]
  | .max a b, h => by
      simp only [Level.paramsInScope, Bool.and_eq_true] at h
      simp only [Level.eval, eval_levelAssign_map ρ h.1, eval_levelAssign_map ρ h.2]
  | .imax a b, h => by
      simp only [Level.paramsInScope, Bool.and_eq_true] at h
      simp only [Level.eval, eval_levelAssign_map ρ h.1, eval_levelAssign_map ρ h.2]
  | .param n, h => by
      simp only [Level.paramsInScope, List.contains_eq_mem, decide_eq_true_eq] at h
      have hlt : ps.idxOf n < ps.length := List.idxOf_lt_length_of_mem h
      simp [Level.eval, levelAssign, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (List.length_map ρ ▸ hlt)]

/-- Scoped levels whose erasures are equivalent are semantically equal. -/
theorem semEq_of_erased_equiv {ps : List KName} {a b : KLevel}
    (ha : Level.paramsInScope ps a = true) (hb : Level.paramsInScope ps b = true)
    (h : kLevelToVLevel ps a ≈ kLevelToVLevel ps b) : Level.SemEq a b := by
  intro ρ
  rw [← eval_levelAssign_map ρ ha, ← eval_levelAssign_map ρ hb,
    ← vLevel_eval_kLevelToVLevel, ← vLevel_eval_kLevelToVLevel]
  exact VLevel.equiv_def.mp h _

/-! ## 4. Reading lean4lean terms back -/

/-- A lean4lean term read back as a `RawExpr` (anonymous binders, default binder information). -/
def vToRaw (ps : List KName) : VExpr → RawExpr
  | .bvar i => .bvar i
  | .sort l => .sort (vLevelToK ps l)
  | .const c ls => .const (nameToKName c) (ls.map (vLevelToK ps))
  | .app f a => .app (vToRaw ps f) (vToRaw ps a)
  | .lam A b => .lam an (vToRaw ps A) (vToRaw ps b) biD
  | .forallE A b => .forallE an (vToRaw ps A) (vToRaw ps b) biD

/-- Over parameter names without repetition, every level-well-formed lean4lean term is the
erasure of its reading back. -/
theorem rawToVExpr_vToRaw {ps : List KName} (hnd : ps.Nodup) :
    ∀ {e : VExpr}, e.LevelWF ps.length → rawToVExpr ps (vToRaw ps e) = some e
  | .bvar _, _ => rfl
  | .sort l, h => by
      simp only [vToRaw, rawToVExpr, kLevelToVLevel_vLevelToK hnd h]
  | .const c ls, h => by
      simp only [vToRaw, rawToVExpr, kNameToName_nameToKName, List.map_map, Option.some.injEq,
        VExpr.const.injEq, true_and]
      conv => rhs; rw [← List.map_id ls]
      exact List.map_congr_left fun l hl => kLevelToVLevel_vLevelToK hnd (h l hl)
  | .app f a, h => by
      simp [vToRaw, rawToVExpr, rawToVExpr_vToRaw hnd h.1, rawToVExpr_vToRaw hnd h.2]
  | .lam A b, h => by
      simp [vToRaw, rawToVExpr, rawToVExpr_vToRaw hnd h.1, rawToVExpr_vToRaw hnd h.2]
  | .forallE A b, h => by
      simp [vToRaw, rawToVExpr, rawToVExpr_vToRaw hnd h.1, rawToVExpr_vToRaw hnd h.2]

/-! ## 5. Inverting the erasure -/

section Inversion

variable {ps : List KName}

/-- The erasure of a binary node, as a statement about its two children. -/
theorem rawToVExpr_bind2 {f a : RawExpr} {g : VExpr → VExpr → VExpr} {v : VExpr}
    (h : (do pure (g (← rawToVExpr ps f) (← rawToVExpr ps a)) : Option VExpr) = some v) :
    ∃ vf va, rawToVExpr ps f = some vf ∧ rawToVExpr ps a = some va ∧ v = g vf va := by
  simp only [bind, Option.bind, pure] at h
  cases hf : rawToVExpr ps f with
  | none => simp [hf] at h
  | some vf =>
    cases ha : rawToVExpr ps a with
    | none => simp [hf, ha] at h
    | some va =>
      simp only [hf, ha, Option.some.injEq] at h
      exact ⟨vf, va, rfl, rfl, h.symm⟩

theorem rawToVExpr_bvar_inv {X : RawExpr} {i : Nat} (h : rawToVExpr ps X = some (.bvar i)) :
    X = .bvar i := by
  cases X with
  | bvar j => simp only [rawToVExpr, Option.some.injEq, VExpr.bvar.injEq] at h; rw [h]
  | app f a | lam _ f a _ | forallE _ f a _ =>
    obtain ⟨_, _, _, _, h⟩ := rawToVExpr_bind2 h; cases h
  | _ => simp [rawToVExpr] at h

theorem rawToVExpr_sort_inv {X : RawExpr} {u : VLevel} (h : rawToVExpr ps X = some (.sort u)) :
    ∃ l, X = .sort l ∧ kLevelToVLevel ps l = u := by
  cases X with
  | sort l => simp only [rawToVExpr, Option.some.injEq, VExpr.sort.injEq] at h; exact ⟨l, rfl, h⟩
  | app f a | lam _ f a _ | forallE _ f a _ =>
    obtain ⟨_, _, _, _, h⟩ := rawToVExpr_bind2 h; cases h
  | _ => simp [rawToVExpr] at h

theorem rawToVExpr_const_inv {X : RawExpr} {c : Lean.Name} {us : List VLevel}
    (h : rawToVExpr ps X = some (.const c us)) :
    ∃ c' ls, X = .const c' ls ∧ kNameToName c' = c ∧ ls.map (kLevelToVLevel ps) = us := by
  cases X with
  | const c' ls =>
    simp only [rawToVExpr, Option.some.injEq, VExpr.const.injEq] at h
    exact ⟨c', ls, rfl, h.1, h.2⟩
  | app f a | lam _ f a _ | forallE _ f a _ =>
    obtain ⟨_, _, _, _, h⟩ := rawToVExpr_bind2 h; cases h
  | _ => simp [rawToVExpr] at h

theorem rawToVExpr_app_inv {X : RawExpr} {f a : VExpr} (h : rawToVExpr ps X = some (.app f a)) :
    ∃ Xf Xa, X = .app Xf Xa ∧ rawToVExpr ps Xf = some f ∧ rawToVExpr ps Xa = some a := by
  cases X with
  | app Xf Xa =>
    obtain ⟨_, _, hf, ha, h⟩ := rawToVExpr_bind2 h
    cases h
    exact ⟨Xf, Xa, rfl, hf, ha⟩
  | lam _ f a _ | forallE _ f a _ =>
    obtain ⟨_, _, _, _, h⟩ := rawToVExpr_bind2 h; cases h
  | _ => simp [rawToVExpr] at h

theorem rawToVExpr_lam_inv {X : RawExpr} {A b : VExpr} (h : rawToVExpr ps X = some (.lam A b)) :
    ∃ n XA Xb bi, X = .lam n XA Xb bi ∧ rawToVExpr ps XA = some A ∧ rawToVExpr ps Xb = some b := by
  cases X with
  | lam n XA Xb bi =>
    obtain ⟨_, _, hA, hb, h⟩ := rawToVExpr_bind2 h
    cases h
    exact ⟨n, XA, Xb, bi, rfl, hA, hb⟩
  | app f a | forallE _ f a _ =>
    obtain ⟨_, _, _, _, h⟩ := rawToVExpr_bind2 h; cases h
  | _ => simp [rawToVExpr] at h

theorem rawToVExpr_forallE_inv {X : RawExpr} {A b : VExpr}
    (h : rawToVExpr ps X = some (.forallE A b)) :
    ∃ n XA Xb bi, X = .forallE n XA Xb bi ∧ rawToVExpr ps XA = some A ∧
      rawToVExpr ps Xb = some b := by
  cases X with
  | forallE n XA Xb bi =>
    obtain ⟨_, _, hA, hb, h⟩ := rawToVExpr_bind2 h
    cases h
    exact ⟨n, XA, Xb, bi, rfl, hA, hb⟩
  | app f a | lam _ f a _ =>
    obtain ⟨_, _, _, _, h⟩ := rawToVExpr_bind2 h; cases h
  | _ => simp [rawToVExpr] at h

/-- A term whose erasure is level-well-formed is scoped. -/
theorem scope_of_rawToVExpr :
    ∀ {X : RawExpr} {v : VExpr}, rawToVExpr ps X = some v → v.LevelWF ps.length →
      exprLevelsInScope ps X = true
  | .bvar _, _, _, _ => rfl
  | .sort l, _, h, hw => by
      simp only [rawToVExpr, Option.some.injEq] at h
      subst h
      exact scope_of_kLevelToVLevel_wf (l := l) hw
  | .const _ ls, _, h, hw => by
      simp only [rawToVExpr, Option.some.injEq] at h
      subst h
      simp only [exprLevelsInScope, List.all_eq_true]
      exact fun l hl => scope_of_kLevelToVLevel_wf (hw _ (List.mem_map_of_mem hl))
  | .app f a, _, h, hw => by
      obtain ⟨vf, va, hf, ha, rfl⟩ := rawToVExpr_bind2 h
      simp only [exprLevelsInScope, Bool.and_eq_true]
      exact ⟨scope_of_rawToVExpr hf hw.1, scope_of_rawToVExpr ha hw.2⟩
  | .lam _ t b _, _, h, hw => by
      obtain ⟨vt, vb, ht, hb, rfl⟩ := rawToVExpr_bind2 h
      simp only [exprLevelsInScope, Bool.and_eq_true]
      exact ⟨scope_of_rawToVExpr ht hw.1, scope_of_rawToVExpr hb hw.2⟩
  | .forallE _ t b _, _, h, hw => by
      obtain ⟨vt, vb, ht, hb, rfl⟩ := rawToVExpr_bind2 h
      simp only [exprLevelsInScope, Bool.and_eq_true]
      exact ⟨scope_of_rawToVExpr ht hw.1, scope_of_rawToVExpr hb hw.2⟩
  | .fvar _, _, h, _ | .letE .., _, h, _ | .natLit _, _, h, _ | .strLit _, _, h, _
  | .proj .., _, h, _ => by simp [rawToVExpr] at h

/-- A term whose erasure is a lifted term is itself a lifted term. -/
theorem rawToVExpr_unlift :
    ∀ {X : RawExpr} {v : VExpr} {k : Nat}, rawToVExpr ps X = some (v.liftN 1 k) →
      ∃ Y, X = Y.lift 1 k ∧ rawToVExpr ps Y = some v
  | .bvar i, v, k, h => by
      cases v with
      | bvar j =>
        simp only [rawToVExpr, VExpr.liftN, Option.some.injEq, VExpr.bvar.injEq] at h
        subst h
        refine ⟨.bvar j, ?_, rfl⟩
        by_cases hjk : j < k
        · simp [liftVar, RawExpr.lift, hjk]
        · have hge : j ≥ k := Nat.le_of_not_lt hjk
          simp [liftVar, RawExpr.lift, hjk, hge, Nat.add_comm]
      | _ => simp [rawToVExpr, VExpr.liftN] at h
  | .sort l, v, k, h => by
      cases v with
      | sort u =>
        simp only [rawToVExpr, VExpr.liftN] at h
        exact ⟨.sort l, rfl, h⟩
      | _ => simp [rawToVExpr, VExpr.liftN] at h
  | .const c ls, v, k, h => by
      cases v with
      | const c' us =>
        simp only [rawToVExpr, VExpr.liftN] at h
        exact ⟨.const c ls, rfl, h⟩
      | _ => simp [rawToVExpr, VExpr.liftN] at h
  | .app f a, v, k, h => by
      obtain ⟨vf, va, hf, ha, hv⟩ := rawToVExpr_bind2 h
      cases v with
      | app f' a' =>
        simp only [VExpr.liftN, VExpr.app.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        obtain ⟨Yf, rfl, hYf⟩ := rawToVExpr_unlift hf
        obtain ⟨Ya, rfl, hYa⟩ := rawToVExpr_unlift ha
        exact ⟨.app Yf Ya, rfl, by simp [rawToVExpr, hYf, hYa]⟩
      | _ => simp [VExpr.liftN] at hv
  | .lam n t b bi, v, k, h => by
      obtain ⟨vt, vb, ht, hb, hv⟩ := rawToVExpr_bind2 h
      cases v with
      | lam t' b' =>
        simp only [VExpr.liftN, VExpr.lam.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        obtain ⟨Yt, rfl, hYt⟩ := rawToVExpr_unlift ht
        obtain ⟨Yb, rfl, hYb⟩ := rawToVExpr_unlift hb
        exact ⟨.lam n Yt Yb bi, rfl, by simp [rawToVExpr, hYt, hYb]⟩
      | _ => simp [VExpr.liftN] at hv
  | .forallE n t b bi, v, k, h => by
      obtain ⟨vt, vb, ht, hb, hv⟩ := rawToVExpr_bind2 h
      cases v with
      | forallE t' b' =>
        simp only [VExpr.liftN, VExpr.forallE.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        obtain ⟨Yt, rfl, hYt⟩ := rawToVExpr_unlift ht
        obtain ⟨Yb, rfl, hYb⟩ := rawToVExpr_unlift hb
        exact ⟨.forallE n Yt Yb bi, rfl, by simp [rawToVExpr, hYt, hYb]⟩
      | _ => simp [VExpr.liftN] at hv
  | .fvar _, _, _, h | .letE .., _, _, h | .natLit _, _, _, h | .strLit _, _, _, h
  | .proj .., _, _, h => by simp [rawToVExpr] at h

end Inversion

/-! ## 6. Contexts -/

section Contexts

variable {ps : List KName}

theorem ctxToVEnv_cons {A : RawExpr} {vA : VExpr} {Δ : List RawLocalDecl} {Γ : List VExpr}
    (hA : rawToVExpr ps A = some vA) (hΔ : ctxToVEnv ps Δ = some Γ) :
    ctxToVEnv ps (.cdecl A :: Δ) = some (vA :: Γ) := by
  simp [ctxToVEnv, hA, hΔ]

theorem ctxToVEnv_cons_inv {Δ : List RawLocalDecl} {vA : VExpr} {Γ : List VExpr}
    (h : ctxToVEnv ps Δ = some (vA :: Γ)) :
    ∃ T Δ', Δ = .cdecl T :: Δ' ∧ rawToVExpr ps T = some vA ∧ ctxToVEnv ps Δ' = some Γ := by
  match Δ, h with
  | [], h => simp [ctxToVEnv] at h
  | .ldecl .. :: _, h => simp [ctxToVEnv] at h
  | .cdecl T :: Δ', h =>
    simp only [ctxToVEnv, bind, Option.bind, pure] at h
    cases hT : rawToVExpr ps T with
    | none => simp [hT] at h
    | some vT =>
      cases hΔ : ctxToVEnv ps Δ' with
      | none => simp [hT, hΔ] at h
      | some vΔ =>
        simp only [hT, hΔ, Option.some.injEq, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨T, Δ', rfl, hT, hΔ⟩

/-- A lean4lean lookup reads back as a lookup in every context that erases to it. -/
theorem lookup_readBack {Γ : List VExpr} {i : Nat} {vA : VExpr} (hl : Lookup Γ i vA) :
    ∀ {Δ : List RawLocalDecl}, ctxToVEnv ps Δ = some Γ →
      ∃ XA, LocalTyLookup Δ i XA ∧ rawToVExpr ps XA = some vA := by
  induction hl with
  | zero =>
    intro Δ hΔ
    obtain ⟨T, Δ', rfl, hT, _⟩ := ctxToVEnv_cons_inv hΔ
    exact ⟨T.lift 1 0, .zeroC, rawToVExpr_lift ps 1 T 0 _ hT⟩
  | succ _ ih =>
    intro Δ hΔ
    obtain ⟨T, Δ', rfl, _, hΔ'⟩ := ctxToVEnv_cons_inv hΔ
    obtain ⟨XA, hlk, hXA⟩ := ih hΔ'
    exact ⟨XA.lift 1 0, .succ hlk, rawToVExpr_lift ps 1 XA 0 _ hXA⟩

/-- A lookup stays a lookup below an outer context. -/
theorem localTyLookup_append {Δ : List RawLocalDecl} {i : Nat} {A : RawExpr}
    (h : LocalTyLookup Δ i A) (Δ₀ : List RawLocalDecl) : LocalTyLookup (Δ ++ Δ₀) i A := by
  induction h with
  | zeroC => exact .zeroC
  | zeroL => exact .zeroL
  | succ _ ih => exact .succ ih

end Contexts

/-! ## 7. Level lists -/

section LevelLists

variable {ps : List KName}

theorem scope_of_mem_map_wf {ls : List KLevel}
    (h : ∀ l ∈ ls.map (kLevelToVLevel ps), l.WF ps.length) :
    ∀ l ∈ ls, Level.paramsInScope ps l = true :=
  fun _ hl => scope_of_kLevelToVLevel_wf (h _ (List.mem_map_of_mem hl))

theorem wf_of_mem_map_scope {ls : List KLevel} (h : ∀ l ∈ ls, Level.paramsInScope ps l = true) :
    ∀ l ∈ ls.map (kLevelToVLevel ps), l.WF ps.length := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
  exact kLevelToVLevel_wf (h k hk)

theorem levelListSemEq_of_erased : ∀ {ls₁ ls₂ : List KLevel},
    (∀ l ∈ ls₁, Level.paramsInScope ps l = true) → (∀ l ∈ ls₂, Level.paramsInScope ps l = true) →
    List.Forall₂ (· ≈ ·) (ls₁.map (kLevelToVLevel ps)) (ls₂.map (kLevelToVLevel ps)) →
    LevelListSemEq ls₁ ls₂
  | [], [], _, _, _ => .nil
  | a :: l₁, b :: l₂, h₁, h₂, h => by
      simp only [List.map_cons, List.forall₂_cons] at h
      exact .cons (semEq_of_erased_equiv (h₁ a List.mem_cons_self) (h₂ b List.mem_cons_self) h.1)
        (levelListSemEq_of_erased (fun l hl => h₁ l (List.mem_cons_of_mem a hl))
          (fun l hl => h₂ l (List.mem_cons_of_mem b hl)) h.2)
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem map_kLevelToVLevel_vLevelToK (hnd : ps.Nodup) {ls : List VLevel}
    (h : ∀ l ∈ ls, l.WF ps.length) : (ls.map (vLevelToK ps)).map (kLevelToVLevel ps) = ls := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id ls]
  exact List.map_congr_left fun l hl => kLevelToVLevel_vLevelToK hnd (h l hl)

end LevelLists

/-! ## 8. Environments read back from `E` -/

/-- Every object of the lean4lean environment `venv` reads back from `E`: each constant is the
erasure of an allowed constant of `E`, and each equation is the unfolding of an allowed definition
of `E` or the erasure of an equation of `eqs`. With `EnvSim`, `venv` is exactly the erasure of the
allowed part of `E`. -/
structure EnvReadBack (E : RawEnv) (eqs : RawDefEq → Prop) (safety : Safety) (venv : VEnv) :
    Prop where
  const_back : ∀ {n : Lean.Name} {vci : VConstant}, venv.constants n = some vci →
    ∃ c ci, kNameToName c = n ∧ E.lookup c = some ci ∧ constAllowed safety ci ∧
      vci.uvars = ci.levelParams.length ∧ rawToVExpr ci.levelParams ci.type = some vci.type
  defeq_back : ∀ {vdf : VDefEq}, venv.defeqs vdf →
    (∃ c ci val, E.lookup c = some ci ∧ constAllowed safety ci ∧ ci.deltaValue? = some val ∧
      vdf.uvars = ci.levelParams.length ∧
      vdf.lhs = .const (kNameToName c) (VLevel.params ci.levelParams.length) ∧
      rawToVExpr ci.levelParams val = some vdf.rhs ∧
      rawToVExpr ci.levelParams ci.type = some vdf.type) ∨
    (∃ df, eqs df ∧ vdf.uvars = df.lparams.length ∧
      rawToVExpr df.lparams df.lhs = some vdf.lhs ∧
      rawToVExpr df.lparams df.rhs = some vdf.rhs ∧
      rawToVExpr df.lparams df.type = some vdf.type)

theorem EnvReadBack.empty (E : RawEnv) (eqs : RawDefEq → Prop) (safety : Safety) :
    EnvReadBack E eqs safety VEnv.empty where
  const_back h := by cases h
  defeq_back h := h.elim

/-! ## 9. Converse erasure: lean4lean derivations read back as `TypedDefEq` derivations -/

section Converse

variable {venv : VEnv} {E : RawEnv} {eqs : RawDefEq → Prop} {safety : Safety}
  {pg : ProjGuardPolicy} {ps kps : List KName}

/-- **Converse erasure.** In an `Ordered` lean4lean environment whose objects read back from `E`,
a strong lean4lean derivation over the parameter names `ps` (without repetition, contained in
`kps`) reads back as a `TypedDefEq` derivation: for every raw context `Δ` erasing to the
lean4lean context, every outer context `Δ₀`, and all raw terms erasing to the three terms, with
any binder names and binder information. -/
theorem typedDefEq_of_isDefEqStrong (henv : venv.Ordered) (hback : EnvReadBack E eqs safety venv)
    (hnd : ps.Nodup) (hps : ∀ n, n ∈ ps → n ∈ kps)
    {Γ : List VExpr} {e₁ e₂ A : VExpr} (H : venv.IsDefEqStrong ps.length Γ e₁ e₂ A) :
    OnCtx Γ (fun _ A => A.LevelWF ps.length) →
    ∀ {Δ : List RawLocalDecl}, ctxToVEnv ps Δ = some Γ →
    ∀ (Δ₀ : List RawLocalDecl) {X₁ X₂ XA : RawExpr},
      rawToVExpr ps X₁ = some e₁ → rawToVExpr ps X₂ = some e₂ → rawToVExpr ps XA = some A →
      TypedDefEq false pg E eqs kps safety (Δ ++ Δ₀) X₁ X₂ XA := by
  have hsc : ∀ {l : KLevel}, (kLevelToVLevel ps l).WF ps.length →
      Level.paramsInScope kps l = true :=
    fun h => paramsInScope_mono hps (scope_of_kLevelToVLevel_wf h)
  have hscL : ∀ {ls : List KLevel}, (∀ l ∈ ls.map (kLevelToVLevel ps), l.WF ps.length) →
      ∀ l ∈ ls, Level.paramsInScope kps l = true :=
    fun h l hl => paramsInScope_mono hps (scope_of_mem_map_wf h l hl)
  have hcan : ∀ {v : VExpr}, v.LevelWF ps.length → rawToVExpr ps (vToRaw ps v) = some v :=
    fun h => rawToVExpr_vToRaw hnd h
  have hcanS : ∀ {u : VLevel}, u.WF ps.length →
      rawToVExpr ps (.sort (vLevelToK ps u)) = some (.sort u) :=
    fun h => by simp [rawToVExpr, kLevelToVLevel_vLevelToK hnd h]
  induction H with
  | @bvar Γ i A u h1 h2 _ ih3 =>
    intro hW Δ hΔ Δ₀ X₁ X₂ XA hX₁ hX₂ hXA
    rw [rawToVExpr_bvar_inv hX₁, rawToVExpr_bvar_inv hX₂]
    obtain ⟨XA₀, hlk, hXA₀⟩ := lookup_readBack h1 hΔ
    exact .defeqDF (ih3 hW hΔ Δ₀ hXA₀ hXA (hcanS h2)) (.bvar (localTyLookup_append hlk Δ₀))
  | symm _ ih =>
    intro hW Δ hΔ Δ₀ X₁ X₂ XA hX₁ hX₂ hXA
    exact .symm (ih hW hΔ Δ₀ hX₂ hX₁ hXA)
  | @trans Γ e₁ e₂ A e₃ h1 _ ih1 ih2 =>
    intro hW Δ hΔ Δ₀ X₁ X₃ XA hX₁ hX₃ hXA
    have hw := (h1.defeq.levelWF hW).2.1
    exact .trans (ih1 hW hΔ Δ₀ hX₁ (hcan hw) hXA) (ih2 hW hΔ Δ₀ (hcan hw) hX₃ hXA)
  | @sortDF l l' Γ h1 h2 h3 =>
    intro hW Δ hΔ Δ₀ X₁ X₂ XA hX₁ hX₂ hXA
    obtain ⟨k₁, rfl, rfl⟩ := rawToVExpr_sort_inv hX₁
    obtain ⟨k₂, rfl, rfl⟩ := rawToVExpr_sort_inv hX₂
    obtain ⟨k₃, rfl, hk₃⟩ := rawToVExpr_sort_inv hXA
    cases k₃ with
    | succ k₃ =>
      simp only [kLevelToVLevel, VLevel.succ.injEq] at hk₃
      have hw₃ : (kLevelToVLevel ps k₃).WF ps.length := hk₃ ▸ h1
      have s₁ := scope_of_kLevelToVLevel_wf h1
      have s₂ := scope_of_kLevelToVLevel_wf h2
      have s₃ := scope_of_kLevelToVLevel_wf hw₃
      have e₁₂ := semEq_of_erased_equiv s₁ s₂ h3
      have e₁₃ : Level.SemEq k₁ k₃ :=
        semEq_of_erased_equiv s₁ s₃ (VLevel.equiv_def.mpr fun _ => by rw [hk₃])
      refine .defeqDF (u := .succ (.succ k₁)) ?_ (.sortDF (hsc h1) (hsc h2) e₁₂)
      exact .sortDF (l := .succ k₁) (l' := .succ k₃) (hsc h1) (hsc hw₃)
        (fun ρ => by simp only [Level.eval, e₁₃ ρ])
    | _ => simp [kLevelToVLevel] at hk₃
  | @constDF c ci ls ls' u Γ h1 h2 h3 h4 h5 h6 _ _ _ ih8 =>
    intro hW Δ hΔ Δ₀ X₁ X₂ XA hX₁ hX₂ hXA
    obtain ⟨c₁, ls₁, rfl, hc₁, rfl⟩ := rawToVExpr_const_inv hX₁
    obtain ⟨c₂, ls₂, rfl, hc₂, rfl⟩ := rawToVExpr_const_inv hX₂
    obtain ⟨c', ci', hc', hlk, hall, huv, hty⟩ := hback.const_back h1
    obtain rfl : c₁ = c' := kNameToName_injective (hc₁.trans hc'.symm)
    obtain rfl : c₂ = c₁ := kNameToName_injective (hc₂.trans hc₁.symm)
    obtain ⟨v, hv⟩ := henv.constWF h1
    have hscT : exprLevelsInScope ci'.levelParams ci'.type = true :=
      scope_of_rawToVExpr hty (huv ▸ (hv.levelWF trivial).1)
    have hlen : ls₁.length = ci'.levelParams.length := by
      rw [← huv, ← h4, List.length_map]
    have hsem : LevelListSemEq ls₁ ls₂ :=
      levelListSemEq_of_erased (scope_of_mem_map_wf h2) (scope_of_mem_map_wf h3) h5
    have hS := rawToVExpr_substLevelsRaw (qps := ps) hlen hscT hty
    have hY := hcan (VExpr.LevelWF.instL (e := ci.type) h3)
    exact .defeqDF ((ih8 hW hΔ Δ₀ hS hY (hcanS h6)).trans (ih8 hW hΔ Δ₀ hXA hY (hcanS h6)).symm)
      (.constDF hlk hall hscT (hscL h2) (hscL h3) hlen hsem)
  | @appDF Γ A u B v f f' a a' h1 h2 h3 h4 _ _ h7 _ _ ih5 ih6 ih7 =>
    intro hW Δ hΔ Δ₀ X₁ X₂ XT hX₁ hX₂ hXT
    obtain ⟨Xf, Xa, rfl, hXf, hXa⟩ := rawToVExpr_app_inv hX₁
    obtain ⟨Xf', Xa', rfl, hXf', hXa'⟩ := rawToVExpr_app_inv hX₂
    have hAw := (h3.defeq.levelWF hW).1
    have hBw := (h4.defeq.levelWF (Γ := A :: Γ) ⟨hW, hAw⟩).1
    have hBa'w := (h7.defeq.levelWF hW).2.1
    have hpi : rawToVExpr ps (.forallE an (vToRaw ps A) (vToRaw ps B) biD) = some (.forallE A B) :=
      by simp [rawToVExpr, hcan hAw, hcan hBw]
    have hBa := rawToVExpr_inst1 ps Xa a hXa (vToRaw ps B) 0 B (hcan hBw)
    exact .defeqDF
      ((ih7 hW hΔ Δ₀ hBa (hcan hBa'w) (hcanS h2)).trans
        (ih7 hW hΔ Δ₀ hXT (hcan hBa'w) (hcanS h2)).symm)
      (.appDF (ih5 hW hΔ Δ₀ hXf hXf' hpi) (ih6 hW hΔ Δ₀ hXa hXa' (hcan hAw)))
  | @lamDF Γ A A' u B v body body' h1 h2 h3 _ _ _ _ ih3 ih4 _ ih6 _ =>
    intro hW Δ hΔ Δ₀ X₁ X₂ XT hX₁ hX₂ hXT
    obtain ⟨n₁, XA₁, Xb₁, bi₁, rfl, hXA₁, hXb₁⟩ := rawToVExpr_lam_inv hX₁
    obtain ⟨n₂, XA₂, Xb₂, bi₂, rfl, hXA₂, hXb₂⟩ := rawToVExpr_lam_inv hX₂
    obtain ⟨n₃, XA₃, XB₃, bi₃, rfl, hXA₃, hXB₃⟩ := rawToVExpr_forallE_inv hXT
    have hAw := (h3.defeq.levelWF hW).1
    have hA'w := (h3.defeq.levelWF hW).2.1
    have hW' : OnCtx (A :: Γ) (fun _ A => A.LevelWF ps.length) := ⟨hW, hAw⟩
    have hΔ' := ctxToVEnv_cons hXA₁ hΔ
    have hA₁₃ := (ih3 hW hΔ Δ₀ hXA₁ (hcan hA'w) (hcanS h1)).trans
      (ih3 hW hΔ Δ₀ hXA₃ (hcan hA'w) (hcanS h1)).symm
    exact .defeqDF
      (.forallEDF (n₁ := n₁) (bi₁ := bi₁) hA₁₃ (ih4 hW' hΔ' Δ₀ hXB₃ hXB₃ (hcanS h2)))
      (.lamDF (ih3 hW hΔ Δ₀ hXA₁ hXA₂ (hcanS h1)) (ih6 hW' hΔ' Δ₀ hXb₁ hXb₂ hXB₃))
  | @forallEDF Γ A A' u body body' v _ _ h3 _ _ ih3 ih4 _ =>
    intro hW Δ hΔ Δ₀ X₁ X₂ XT hX₁ hX₂ hXT
    obtain ⟨n₁, XA₁, Xb₁, bi₁, rfl, hXA₁, hXb₁⟩ := rawToVExpr_forallE_inv hX₁
    obtain ⟨n₂, XA₂, Xb₂, bi₂, rfl, hXA₂, hXb₂⟩ := rawToVExpr_forallE_inv hX₂
    obtain ⟨k, rfl, hk⟩ := rawToVExpr_sort_inv hXT
    cases k with
    | imax k₁ k₂ =>
      simp only [kLevelToVLevel, VLevel.imax.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      have hAw := (h3.defeq.levelWF hW).1
      exact .forallEDF (ih3 hW hΔ Δ₀ hXA₁ hXA₂ rfl)
        (ih4 ⟨hW, hAw⟩ (ctxToVEnv_cons hXA₁ hΔ) Δ₀ hXb₁ hXb₂ rfl)
    | _ => simp [kLevelToVLevel] at hk
  | @defeqDF Γ A B u e1 e2 h1 h2 _ ih2 ih3 =>
    intro hW Δ hΔ Δ₀ X₁ X₂ XB hX₁ hX₂ hXB
    have hAw := (h2.defeq.levelWF hW).1
    exact .defeqDF (ih2 hW hΔ Δ₀ (hcan hAw) hXB (hcanS h1)) (ih3 hW hΔ Δ₀ hX₁ hX₂ (hcan hAw))
  | @beta Γ A u B v e e' h1 h2 h3 h4 _ _ _ _ _ _ ih5 ih6 ih7 ih8 =>
    intro hW Δ hΔ Δ₀ X₁ X₂ XT hX₁ hX₂ hXT
    obtain ⟨Xl, Xe', rfl, hXl, hXe'⟩ := rawToVExpr_app_inv hX₁
    obtain ⟨n, XA, Xe, bi, rfl, hXA, hXe⟩ := rawToVExpr_lam_inv hXl
    have hAw := (h3.defeq.levelWF hW).1
    have hBw := (h4.defeq.levelWF (Γ := A :: Γ) ⟨hW, hAw⟩).1
    have hinst := rawToVExpr_inst1 ps Xe' e' hXe' Xe 0 e hXe
    have hBinst := rawToVExpr_inst1 ps Xe' e' hXe' (vToRaw ps B) 0 B (hcan hBw)
    exact .defeqDF (ih7 hW hΔ Δ₀ hBinst hXT (hcanS h2))
      (.trans (.beta (n := n) (bi := bi)
          (ih5 ⟨hW, hAw⟩ (ctxToVEnv_cons hXA hΔ) Δ₀ hXe hXe (hcan hBw))
          (ih6 hW hΔ Δ₀ hXe' hXe' hXA))
        (ih8 hW hΔ Δ₀ hinst hX₂ hBinst))
  | @eta Γ A u B v e h1 h2 h3 h4 _ _ _ _ ih3 ih4 _ ih6 _ _ =>
    intro hW Δ hΔ Δ₀ X₁ X₂ XT hX₁ hX₂ hXT
    obtain ⟨n, XA, Xbody, bi, rfl, hXA, hXbody⟩ := rawToVExpr_lam_inv hX₁
    obtain ⟨Xel, Xb0, rfl, hXel, hXb0⟩ := rawToVExpr_app_inv hXbody
    obtain ⟨Ye, rfl, hYe⟩ := rawToVExpr_unlift (k := 0) hXel
    obtain rfl := rawToVExpr_bvar_inv hXb0
    obtain ⟨n', XA', XB', bi', rfl, hXA', hXB'⟩ := rawToVExpr_forallE_inv hXT
    have hAw := (h3.defeq.levelWF hW).1
    have hBw := (h4.defeq.levelWF (Γ := A :: Γ) ⟨hW, hAw⟩).1
    have hpi : rawToVExpr ps (.forallE n XA (vToRaw ps B) bi) = some (.forallE A B) := by
      simp [rawToVExpr, hXA, hcan hBw]
    exact .defeqDF
      (.forallEDF (ih3 hW hΔ Δ₀ hXA hXA' (hcanS h1))
        (ih4 ⟨hW, hAw⟩ (ctxToVEnv_cons hXA hΔ) Δ₀ (hcan hBw) hXB' (hcanS h2)))
      (.trans (.eta (ih6 hW hΔ Δ₀ hYe hYe hpi)) (ih6 hW hΔ Δ₀ hYe hX₂ hpi))
  | proofIrrel _ _ _ ih1 ih2 ih3 =>
    intro hW Δ hΔ Δ₀ X₁ X₂ XP hX₁ hX₂ hXP
    exact .proofIrrel (ih1 hW hΔ Δ₀ hXP hXP rfl) (ih2 hW hΔ Δ₀ hX₁ hX₁ hXP)
      (ih3 hW hΔ Δ₀ hX₂ hX₂ hXP)
  | @extra df ls u Γ h1 h2 h3 h4 _ _ _ _ _ ih5 _ _ ih8 ih9 =>
    intro hW Δ hΔ Δ₀ X₁ X₂ XT hX₁ hX₂ hXT
    obtain ⟨hl, hr⟩ := henv.defEqWF h1
    have hwl := hl.levelWF trivial
    have hwr := hr.levelWF trivial
    have hconv : ∀ {S : RawExpr}, rawToVExpr ps S = some (df.type.instL ls) →
        TypedDefEq false pg E eqs kps safety (Δ ++ Δ₀) S XT (.sort (vLevelToK ps u)) :=
      fun hS => ih5 trivial (Δ := []) rfl (Δ ++ Δ₀) hS hXT (hcanS h4)
    rcases hback.defeq_back h1 with
      ⟨c, ci, val, hlk, hall, hdv, huv, hlhs, hrhs, htype⟩ | ⟨dr, hdr, huv, hlhs, hrhs, htype⟩
    · have hlhs' : df.lhs.instL ls = .const (kNameToName c) ls := by
        rw [hlhs]
        simp only [VExpr.instL]
        rw [VLevel.inst_map_id (h3.trans huv)]
      rw [hlhs'] at hX₁ ih8
      obtain ⟨c₁, ls₁, rfl, hc₁, rfl⟩ := rawToVExpr_const_inv hX₁
      obtain rfl := kNameToName_injective hc₁
      have hscV := scope_of_rawToVExpr hrhs (huv ▸ hwr.1)
      have hscT := scope_of_rawToVExpr htype (huv ▸ hwr.2.2)
      have hlen : ls₁.length = ci.levelParams.length := by
        rw [← huv, ← h3, List.length_map]
      have hV := rawToVExpr_substLevelsRaw (qps := ps) hlen hscV hrhs
      have hT := rawToVExpr_substLevelsRaw (qps := ps) hlen hscT htype
      exact .defeqDF (hconv hT)
        (.trans (.delta hlk hall hdv hscT hscV (hscL h2) hlen) (ih9 hW hΔ Δ₀ hV hX₂ hT))
    · have hsl := scope_of_rawToVExpr hlhs (huv ▸ hwl.1)
      have hsr := scope_of_rawToVExpr hrhs (huv ▸ hwr.1)
      have hst := scope_of_rawToVExpr htype (huv ▸ hwl.2.2)
      have hlsX := map_kLevelToVLevel_vLevelToK hnd h2
      have hlen : (ls.map (vLevelToK ps)).length = dr.lparams.length := by
        rw [List.length_map, h3, huv]
      have hL := rawToVExpr_substLevelsRaw (qps := ps) hlen hsl hlhs
      have hR := rawToVExpr_substLevelsRaw (qps := ps) hlen hsr hrhs
      have hT := rawToVExpr_substLevelsRaw (qps := ps) hlen hst htype
      rw [hlsX] at hL hR hT
      have hlsc : ∀ l ∈ ls.map (vLevelToK ps), Level.paramsInScope kps l = true := by
        intro l hl
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
        exact paramsInScope_mono hps (vLevelToK_scope (h2 k hk))
      exact .defeqDF (hconv hT)
        (.trans (ih8 hW hΔ Δ₀ hX₁ hL hT)
          (.trans (.extra hdr hsl hsr hst hlsc hlen) (ih9 hW hΔ Δ₀ hR hX₂ hT)))

end Converse

/-! ## 10. Level-equivalent instantiations convert in well-formed environments -/

section PolyInst

open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConv

variable {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
  {kps : List KName} {safety : Safety} {venv : VEnv}

/-- A closed lean4lean judgment over the parameters of `kps` reads back as a `TypedDefEq`
judgment in every context, for raw terms erasing to its three terms. -/
theorem readBack_closed (henv : venv.Ordered) (hback : EnvReadBack E eqs safety venv)
    {e₁ e₂ A : VExpr} (H : venv.IsDefEq (dedupNames kps).length [] e₁ e₂ A)
    {X₁ X₂ XA : RawExpr} (h₁ : rawToVExpr (dedupNames kps) X₁ = some e₁)
    (h₂ : rawToVExpr (dedupNames kps) X₂ = some e₂) (hA : rawToVExpr (dedupNames kps) XA = some A)
    (Γ : List RawLocalDecl) : TypedDefEq ext pg E eqs kps safety Γ X₁ X₂ XA := by
  have hcore : TypedDefEq false pg E eqs kps safety Γ X₁ X₂ XA :=
    typedDefEq_of_isDefEqStrong henv hback (nodup_dedupNames kps) (fun _ h => mem_dedupNames.mp h)
      (VEnv.IsDefEq.strong (Γ := []) henv trivial H) trivial (Δ := []) rfl Γ h₁ h₂ hA
  cases ext
  · exact hcore
  · exact hcore.toExt

/-- The type of a constant of `E`, instantiated plainly and instantiated up to level
equivalence, converts at a sort. -/
theorem instType_conv (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv)
    {Γ : List RawLocalDecl} {c : KName} {ci : RawConstInfo} {ls : List KLevel} {T : RawExpr}
    (hc : E.lookup c = some ci) (ha : constAllowed safety ci)
    (hls : ∀ l ∈ ls, Level.paramsInScope kps l = true) (hlen : ls.length = ci.levelParams.length)
    (hal : RawAlphaEq T (substLevelsRaw ci.levelParams ls ci.type))
    (hT : exprLevelsInScope kps T = true) :
    ∃ u, TypedDefEq ext pg E eqs kps safety Γ
      (substLevelsRaw ci.levelParams ls ci.type) T (.sort u) := by
  have hkps : ∀ n, n ∈ kps → n ∈ dedupNames kps := fun _ h => mem_dedupNames.mpr h
  have hlsd : ∀ l ∈ ls, Level.paramsInScope (dedupNames kps) l = true :=
    fun l hl => paramsInScope_mono hkps (hls l hl)
  have hvls := wf_of_mem_map_scope hlsd
  obtain ⟨vty, hvty, hvc⟩ := hsim.const_sim hc ha
  obtain ⟨v, hv⟩ := henv.constWF hvc
  have hscT : exprLevelsInScope ci.levelParams ci.type = true :=
    scope_of_rawToVExpr hvty (hv.levelWF trivial).1
  have hS := rawToVExpr_substLevelsRaw (qps := dedupNames kps) hlen hscT hvty
  obtain ⟨vT, hvT, hEq⟩ := eqUpToLevels_of_rawAlphaEq hal.symm
    (substLevelsRaw_scope hlen hlsd hscT) (exprLevelsInScope_mono hkps hT) hS
  have hd := VEnv.IsDefEq.eqUpToLevels (Γ := []) henv trivial (hv.instL hvls) hEq
  have hu := VLevel.WF.inst (l := v) hvls
  refine ⟨vLevelToK (dedupNames kps) (v.inst (ls.map (kLevelToVLevel (dedupNames kps)))),
    readBack_closed henv hback hd hS hvT ?_ Γ⟩
  simp [rawToVExpr, kLevelToVLevel_vLevelToK (nodup_dedupNames kps) hu, VExpr.instL]

/-- The value of a definition of `E`, instantiated plainly and instantiated up to level
equivalence, converts at the plainly instantiated type. -/
theorem instValue_conv (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv)
    {Γ : List RawLocalDecl} {c : KName} {ci : RawConstInfo} {val : RawExpr} {ls : List KLevel}
    {V : RawExpr} (hc : E.lookup c = some ci) (ha : constAllowed safety ci)
    (hdv : ci.deltaValue? = some val)
    (hls : ∀ l ∈ ls, Level.paramsInScope kps l = true) (hlen : ls.length = ci.levelParams.length)
    (hal : RawAlphaEq V (substLevelsRaw ci.levelParams ls val))
    (hV : exprLevelsInScope kps V = true) :
    TypedDefEq ext pg E eqs kps safety Γ (substLevelsRaw ci.levelParams ls val) V
      (substLevelsRaw ci.levelParams ls ci.type) := by
  have hkps : ∀ n, n ∈ kps → n ∈ dedupNames kps := fun _ h => mem_dedupNames.mpr h
  have hlsd : ∀ l ∈ ls, Level.paramsInScope (dedupNames kps) l = true :=
    fun l hl => paramsInScope_mono hkps (hls l hl)
  have hvls := wf_of_mem_map_scope hlsd
  obtain ⟨vty, vval, hvty, hvval, hvdf⟩ := hsim.delta_sim hc ha hdv
  obtain ⟨_, hr⟩ := henv.defEqWF hvdf
  have hw := hr.levelWF trivial
  have hscV : exprLevelsInScope ci.levelParams val = true := scope_of_rawToVExpr hvval hw.1
  have hscT : exprLevelsInScope ci.levelParams ci.type = true := scope_of_rawToVExpr hvty hw.2.2
  have hSV := rawToVExpr_substLevelsRaw (qps := dedupNames kps) hlen hscV hvval
  have hST := rawToVExpr_substLevelsRaw (qps := dedupNames kps) hlen hscT hvty
  obtain ⟨vV, hvV, hEq⟩ := eqUpToLevels_of_rawAlphaEq hal.symm
    (substLevelsRaw_scope hlen hlsd hscV) (exprLevelsInScope_mono hkps hV) hSV
  exact readBack_closed henv hback
    (VEnv.IsDefEq.eqUpToLevels (Γ := []) henv trivial (hr.instL hvls) hEq)
    hSV hvV hST Γ

/-- **`PolyInstConv` holds in every well-formed environment**: one whose allowed part erases to
exactly an `Ordered` lean4lean environment (`EnvSim` and `EnvReadBack`). The level-normalizing
and the plain instantiation of a constant's type, and of a definition's value, convert. -/
theorem polyInstConv_of_wellFormed (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv) : PolyInstConv ext pg E eqs kps safety where
  type hc ha _ hls hlen hal hT := instType_conv henv hsim hback hc ha hls hlen hal hT
  value hc ha _ hdv hls hlen hal hV := instValue_conv henv hsim hback hc ha hdv hls hlen hal hV

end PolyInst

/-! ## 11. Soundness of the conversion rules in well-formed environments -/

section Soundness

open TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConv

/-- **Soundness of the fifteen §4g rules in well-formed environments**: `convRules_sound` with
`PolyInstConv` discharged by `polyInstConv_of_wellFormed`. -/
theorem convRules_sound_wf {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName}
    {safety : Safety} {venv : VEnv} (hst : StoreSim store E) (henv : venv.Ordered)
    (hsim : EnvSim E eqs safety venv) (hback : EnvReadBack E eqs safety venv)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {t s A : TTerm}
    (hd : SDerivable (ConvTheory maxNat store convRules) Γ (.app "conv" [t, s, A])) :
    ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ t s A :=
  convRules_sound hS hst (polyInstConv_of_wellFormed henv hsim hback) hΓ hd

/-- Soundness of the fourteen rules without `let` reduction, into the judgment for any `ext`, in
well-formed environments. -/
theorem convCoreRules_sound_wf {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName}
    {safety : Safety} {venv : VEnv} (hst : StoreSim store E) (henv : venv.Ordered)
    (hsim : EnvSim E eqs safety venv) (hback : EnvReadBack E eqs safety venv)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {t s A : TTerm}
    (hd : SDerivable (ConvTheory maxNat store convCoreRules) Γ (.app "conv" [t, s, A])) :
    ConvMeaning ext kps (TypedDefEq ext pg E eqs kps safety) Γ t s A :=
  convCoreRules_sound hS hst (polyInstConv_of_wellFormed henv hsim hback) hΓ hd

end Soundness

/-! ## 12. Positive control: a universe-polymorphic definition -/

namespace Control

section PositiveControl

open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConv

/-- The universe parameter of the controls. -/
def uName : KName := KName.mkSimple "u"

/-- The polymorphic identity's name. -/
def iddName : KName := KName.mkSimple "idd"

/-- `∀ (α : Sort l), α → α`, with the outer binder named `n` with information `bi`. -/
def polyIdType (l : KLevel) (n : KName) (bi : BinderInfo) : RawExpr :=
  .forallE n (.sort l) (.forallE an (.bvar 0) (.bvar 1) biD) bi

/-- `fun (α : Sort l) (a : α) => a`, with the outer binder named `n` with information `bi`. -/
def polyIdValue (l : KLevel) (n : KName) (bi : BinderInfo) : RawExpr :=
  .lam n (.sort l) (.lam an (.bvar 0) (.bvar 0) biD) bi

/-- `max u u`. -/
def maxUU : KLevel := .max (.param uName) (.param uName)

/-- `def idd.{u} : ∀ (α : Sort (max u u)), α → α := fun α a => a`. -/
def iddInfo : RawConstInfo :=
  .defnInfo iddName [uName] (polyIdType maxUU an biD) (polyIdValue maxUU an biD) .safe

/-- The environment holding only `idd`. -/
def EIdd : RawEnv := RawEnv.empty.extend iddInfo

/-- `∀ (α : Sort l), α → α` in lean4lean. -/
def vPolyIdType (l : VLevel) : VExpr := .forallE (.sort l) (.forallE (.bvar 0) (.bvar 1))

/-- `fun (α : Sort l) (a : α) => a` in lean4lean. -/
def vPolyIdValue (l : VLevel) : VExpr := .lam (.sort l) (.lam (.bvar 0) (.bvar 0))

/-- `max u u` in lean4lean. -/
def vMaxUU : VLevel := .max (.param 0) (.param 0)

/-- lean4lean's environment after adding the constant `idd`. -/
def venvIdd₀ : VEnv :=
  { VEnv.empty with
    constants := fun n =>
      if kNameToName iddName = n then some ⟨1, vPolyIdType vMaxUU⟩ else VEnv.empty.constants n }

/-- lean4lean's environment after adding `idd` and its unfolding. -/
def venvIdd : VEnv :=
  venvIdd₀.addDefEq
    ⟨1, .const (kNameToName iddName) (VLevel.params 1), vPolyIdValue vMaxUU, vPolyIdType vMaxUU⟩

theorem vPolyIdType_hasType {env : VEnv} {l : VLevel} (hl : l.WF 1) :
    env.HasType 1 [] (vPolyIdType l) (.sort (.imax (.succ l) (.imax l l))) :=
  .forallE (.sort hl) (.forallE (.bvar .zero) (.bvar (.succ .zero)))

theorem vPolyIdValue_hasType {env : VEnv} {l : VLevel} (hl : l.WF 1) :
    env.HasType 1 [] (vPolyIdValue l) (vPolyIdType l) :=
  .lam (.sort hl) (.lam (.bvar .zero) (.bvar .zero))

theorem vMaxUU_wf : vMaxUU.WF 1 := ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩

theorem venvIdd_ordered : venvIdd.Ordered := by
  refine .defeq (.const .empty ⟨_, vPolyIdType_hasType vMaxUU_wf⟩ rfl) ⟨?_, ?_⟩
  · refine .const (ci := ⟨1, vPolyIdType vMaxUU⟩) ?_ VLevel.params_wf VLevel.params_length
    simp [venvIdd₀]
  · exact vPolyIdValue_hasType vMaxUU_wf

theorem EIdd_lookup {c : KName} {ci : RawConstInfo} (h : EIdd.lookup c = some ci) :
    c = iddName ∧ ci = iddInfo := by
  by_cases hc : c = iddName
  · subst hc
    simp only [EIdd, RawEnv.extend, iddInfo, RawConstInfo.name, beq_self_eq_true, ↓reduceIte,
      Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · simp [EIdd, RawEnv.extend, RawEnv.empty, iddInfo, RawConstInfo.name, hc] at h

theorem iddInfo_allowed : constAllowed .safe iddInfo :=
  ⟨fun h => by simp [iddInfo, RawConstInfo.isUnsafe] at h,
    fun h => by simp [iddInfo, RawConstInfo.isPartial] at h⟩

theorem rawToVExpr_iddType :
    rawToVExpr iddInfo.levelParams iddInfo.type = some (vPolyIdType vMaxUU) := by
  simp [rawToVExpr, iddInfo, RawConstInfo.levelParams, RawConstInfo.type, polyIdType, maxUU,
    vPolyIdType, vMaxUU, kLevelToVLevel, an, biD]

theorem rawToVExpr_iddValue :
    rawToVExpr iddInfo.levelParams (polyIdValue maxUU an biD) = some (vPolyIdValue vMaxUU) := by
  simp [rawToVExpr, iddInfo, RawConstInfo.levelParams, polyIdValue, maxUU, vPolyIdValue, vMaxUU,
    kLevelToVLevel, an, biD]

theorem envSim_idd : EnvSim EIdd (fun _ => False) .safe venvIdd where
  const_sim h _ := by
    obtain ⟨rfl, rfl⟩ := EIdd_lookup h
    exact ⟨_, rawToVExpr_iddType, by simp [venvIdd, venvIdd₀, VEnv.addDefEq, iddInfo,
      RawConstInfo.levelParams]⟩
  delta_sim h _ hdv := by
    obtain ⟨rfl, rfl⟩ := EIdd_lookup h
    simp only [iddInfo, RawConstInfo.deltaValue?, Option.some.injEq] at hdv
    subst hdv
    exact ⟨_, _, rawToVExpr_iddType, rawToVExpr_iddValue, .inl rfl⟩
  extra_sim h := h.elim

theorem envReadBack_idd : EnvReadBack EIdd (fun _ => False) .safe venvIdd where
  const_back h := by
    simp only [venvIdd, venvIdd₀, VEnv.addDefEq, VEnv.empty] at h
    split at h
    · rename_i hn
      cases h
      refine ⟨iddName, iddInfo, hn, ?_, iddInfo_allowed, rfl, rawToVExpr_iddType⟩
      simp [EIdd, RawEnv.extend, iddInfo, RawConstInfo.name]
    · cases h
  defeq_back h := by
    rcases h with rfl | h
    · refine .inl ⟨iddName, iddInfo, polyIdValue maxUU an biD, ?_, iddInfo_allowed, rfl, rfl, rfl,
        rawToVExpr_iddValue, rawToVExpr_iddType⟩
      simp [EIdd, RawEnv.extend, iddInfo, RawConstInfo.name]
    · exact h.elim

/-- `idd` at universe `0`: the type instantiated with the level simplified (`max 0 0` to `0`) and
written with a named implicit binder converts with the plain instantiation. -/
theorem idd_type_conv (pg : ProjGuardPolicy) :
    ∃ u, TypedDefEq true pg EIdd (fun _ => False) [] .safe []
      (polyIdType (.max .zero .zero) an biD) (polyIdType .zero (KName.mkSimple "α") biI)
      (.sort u) := by
  have hpoly := polyInstConv_of_wellFormed (ext := true) (pg := pg) (kps := [])
    venvIdd_ordered envSim_idd envReadBack_idd
  have hsub : substLevelsRaw iddInfo.levelParams [.zero] iddInfo.type =
      polyIdType (.max .zero .zero) an biD := by
    simp [substLevelsRaw, substLevelRaw, iddInfo, RawConstInfo.levelParams, RawConstInfo.type,
      polyIdType, maxUU, Level.lookupParam]
  have := hpoly.type (Γ := []) (c := iddName) (ci := iddInfo) (ls := [.zero])
    (T := polyIdType .zero (KName.mkSimple "α") biI)
    (by simp [EIdd, RawEnv.extend, iddInfo, RawConstInfo.name]) iddInfo_allowed
    (by simp [iddInfo, RawConstInfo.levelParams]) (by simp [Level.paramsInScope]) rfl
    (by
      rw [hsub]
      exact .forallE _ _ _ _ (.sort _ _ fun ρ => by simp [Level.eval]) (RawAlphaEq.refl _))
    rfl
  rwa [hsub] at this

/-- `idd` at universe `0`: its value instantiated with the level simplified and written with a
named implicit binder converts with the plain instantiation, at the plainly instantiated type. -/
theorem idd_value_conv (pg : ProjGuardPolicy) :
    TypedDefEq true pg EIdd (fun _ => False) [] .safe []
      (polyIdValue (.max .zero .zero) an biD) (polyIdValue .zero (KName.mkSimple "α") biI)
      (polyIdType (.max .zero .zero) an biD) := by
  have hpoly := polyInstConv_of_wellFormed (ext := true) (pg := pg) (kps := [])
    venvIdd_ordered envSim_idd envReadBack_idd
  have hsubV : substLevelsRaw iddInfo.levelParams [.zero] (polyIdValue maxUU an biD) =
      polyIdValue (.max .zero .zero) an biD := by
    simp [substLevelsRaw, substLevelRaw, iddInfo, RawConstInfo.levelParams, polyIdValue, maxUU,
      Level.lookupParam]
  have hsubT : substLevelsRaw iddInfo.levelParams [.zero] iddInfo.type =
      polyIdType (.max .zero .zero) an biD := by
    simp [substLevelsRaw, substLevelRaw, iddInfo, RawConstInfo.levelParams, RawConstInfo.type,
      polyIdType, maxUU, Level.lookupParam]
  have := hpoly.value (Γ := []) (c := iddName) (ci := iddInfo) (ls := [.zero])
    (V := polyIdValue .zero (KName.mkSimple "α") biI)
    (by simp [EIdd, RawEnv.extend, iddInfo, RawConstInfo.name]) iddInfo_allowed
    (by simp [iddInfo, RawConstInfo.levelParams]) rfl (by simp [Level.paramsInScope])
    (by simp [iddInfo, RawConstInfo.levelParams])
    (by
      rw [hsubV]
      exact .lam _ _ _ _ (.sort _ _ fun ρ => by simp [Level.eval]) (RawAlphaEq.refl _))
    rfl
  rwa [hsubV, hsubT] at this

end PositiveControl

/-! ## 13. Negative control: `Ordered` and `EnvSim` alone do not give `PolyInstConv`

`E` declares `c.{u} : d.{max u u} Prop` without declaring `d`. A lean4lean environment that also
declares `d.{v} : Type → Type` is `Ordered` and simulates `E`, but does not read back from `E`. In
`TypedDefEq` over `E`, the constant `d` only ever occurs at a level `max l l`, so the
level-simplified instance `d.{0} Prop` of `c`'s type is not convertible with the plain one. -/

section NegativeControl

open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConv

/-- Every occurrence of the constant `d` carries the single level `max l l`, for some `l`. -/
def DMaxSelf (d : KName) : RawExpr → Prop
  | .const n ls => n = d → ∃ l, ls = [.max l l]
  | .app f a => DMaxSelf d f ∧ DMaxSelf d a
  | .lam _ t b _ => DMaxSelf d t ∧ DMaxSelf d b
  | .forallE _ t b _ => DMaxSelf d t ∧ DMaxSelf d b
  | .letE _ t v b _ => DMaxSelf d t ∧ DMaxSelf d v ∧ DMaxSelf d b
  | .proj _ _ s => DMaxSelf d s
  | .bvar _ | .fvar _ | .sort _ | .natLit _ | .strLit _ => True

theorem DMaxSelf.lift {d : KName} {n : Nat} :
    ∀ {e : RawExpr} {k : Nat}, DMaxSelf d e → DMaxSelf d (e.lift n k)
  | .bvar i, k, _ => by
      unfold RawExpr.lift
      split <;> trivial
  | .fvar _, _, h | .sort _, _, h | .const .., _, h | .natLit _, _, h | .strLit _, _, h => h
  | .app _ _, _, h => ⟨DMaxSelf.lift h.1, DMaxSelf.lift h.2⟩
  | .lam _ _ _ _, _, h => ⟨DMaxSelf.lift h.1, DMaxSelf.lift h.2⟩
  | .forallE _ _ _ _, _, h => ⟨DMaxSelf.lift h.1, DMaxSelf.lift h.2⟩
  | .letE _ _ _ _ _, _, h => ⟨DMaxSelf.lift h.1, DMaxSelf.lift h.2.1, DMaxSelf.lift h.2.2⟩
  | .proj _ _ s, _, h => DMaxSelf.lift (e := s) h

theorem DMaxSelf.instRev {d : KName} {args : List RawExpr} (hargs : ∀ a ∈ args, DMaxSelf d a) :
    ∀ {e : RawExpr} {k : Nat}, DMaxSelf d e → DMaxSelf d (e.instRev args k)
  | .bvar i, k, _ => by
      simp only [RawExpr.instRev]
      split
      · trivial
      · split
        · split
          · rename_i repl hrepl
            have hr := hargs repl (List.mem_of_getElem? hrepl)
            split
            · exact DMaxSelf.lift hr
            · exact hr
          · trivial
        · trivial
  | .fvar _, _, h | .sort _, _, h | .const .., _, h | .natLit _, _, h | .strLit _, _, h => h
  | .app _ _, _, h => ⟨DMaxSelf.instRev hargs h.1, DMaxSelf.instRev hargs h.2⟩
  | .lam _ _ _ _, _, h => ⟨DMaxSelf.instRev hargs h.1, DMaxSelf.instRev hargs h.2⟩
  | .forallE _ _ _ _, _, h => ⟨DMaxSelf.instRev hargs h.1, DMaxSelf.instRev hargs h.2⟩
  | .letE _ _ _ _ _, _, h =>
      ⟨DMaxSelf.instRev hargs h.1, DMaxSelf.instRev hargs h.2.1, DMaxSelf.instRev hargs h.2.2⟩
  | .proj _ _ s, _, h => DMaxSelf.instRev hargs (e := s) h

theorem DMaxSelf.inst1 {d : KName} {e a : RawExpr} {k : Nat} (he : DMaxSelf d e)
    (ha : DMaxSelf d a) : DMaxSelf d (e.inst1 a k) :=
  DMaxSelf.instRev (fun _ hx => by rw [List.mem_singleton.mp hx]; exact ha) he

theorem DMaxSelf.substLevels {d : KName} {ps : List KName} {us : List KLevel} :
    ∀ {e : RawExpr}, DMaxSelf d e → DMaxSelf d (substLevelsRaw ps us e)
  | .const _ _, h => fun hn => by
      obtain ⟨l, rfl⟩ := h hn
      exact ⟨substLevelRaw ps us l, rfl⟩
  | .bvar _, h | .fvar _, h | .sort _, h | .natLit _, h | .strLit _, h => h
  | .app _ _, h => ⟨DMaxSelf.substLevels h.1, DMaxSelf.substLevels h.2⟩
  | .lam _ _ _ _, h => ⟨DMaxSelf.substLevels h.1, DMaxSelf.substLevels h.2⟩
  | .forallE _ _ _ _, h => ⟨DMaxSelf.substLevels h.1, DMaxSelf.substLevels h.2⟩
  | .letE _ _ _ _ _, h =>
      ⟨DMaxSelf.substLevels h.1, DMaxSelf.substLevels h.2.1, DMaxSelf.substLevels h.2.2⟩
  | .proj _ _ s, h => DMaxSelf.substLevels (e := s) h

theorem DMaxSelf.lookup {d : KName} {Γ : List RawLocalDecl} {i : Nat} {A : RawExpr}
    (h : LocalTyLookup Γ i A) (hΓ : ∀ x ∈ Γ, DMaxSelf d x.type) : DMaxSelf d A := by
  induction h with
  | @zeroC ty Γ => exact DMaxSelf.lift (hΓ (.cdecl ty) List.mem_cons_self)
  | @zeroL ty val Γ => exact DMaxSelf.lift (hΓ (.ldecl ty val) List.mem_cons_self)
  | succ _ ih => exact DMaxSelf.lift (ih fun y hy => hΓ y (List.mem_cons_of_mem _ hy))

theorem DMaxSelf.cons {d : KName} {Γ : List RawLocalDecl} {A : RawExpr} (hA : DMaxSelf d A)
    (hΓ : ∀ x ∈ Γ, DMaxSelf d x.type) : ∀ x ∈ RawLocalDecl.cdecl A :: Γ, DMaxSelf d x.type := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hA
  · exact hΓ x hx

/-- In an environment where `d` is not a constant, every constant type satisfies `DMaxSelf d` and
nothing unfolds, every term of a `TypedDefEq` judgment (without extensions or equations) satisfies
`DMaxSelf d` when its context does. -/
theorem dMaxSelf_of_typedDefEq {pg : ProjGuardPolicy} {E : RawEnv} {kps : List KName}
    {safety : Safety} {d : KName}
    (hE : ∀ c ci, E.lookup c = some ci → c ≠ d ∧ DMaxSelf d ci.type ∧ ci.deltaValue? = none)
    {Γ : List RawLocalDecl} {e₁ e₂ A : RawExpr}
    (H : TypedDefEq false pg E (fun _ => False) kps safety Γ e₁ e₂ A) :
    (∀ x ∈ Γ, DMaxSelf d x.type) → DMaxSelf d e₁ ∧ DMaxSelf d e₂ ∧ DMaxSelf d A := by
  induction H with
  | bvar hl => exact fun hΓ => ⟨trivial, trivial, DMaxSelf.lookup hl hΓ⟩
  | symm _ ih => exact fun hΓ => ⟨(ih hΓ).2.1, (ih hΓ).1, (ih hΓ).2.2⟩
  | trans _ _ ih1 ih2 => exact fun hΓ => ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF => exact fun _ => ⟨trivial, trivial, trivial⟩
  | @constDF _ c ci _ _ hc =>
    exact fun _ => ⟨fun h => absurd h (hE c ci hc).1, fun h => absurd h (hE c ci hc).1,
      DMaxSelf.substLevels (hE c ci hc).2.1⟩
  | appDF _ _ ihf iha =>
    exact fun hΓ => ⟨⟨(ihf hΓ).1, (iha hΓ).1⟩, ⟨(ihf hΓ).2.1, (iha hΓ).2.1⟩,
      DMaxSelf.inst1 (ihf hΓ).2.2.2 (iha hΓ).1⟩
  | lamDF _ _ ihA ihb =>
    exact fun hΓ =>
      have hb := ihb (DMaxSelf.cons (ihA hΓ).1 hΓ)
      ⟨⟨(ihA hΓ).1, hb.1⟩, ⟨(ihA hΓ).2.1, hb.2.1⟩, ⟨(ihA hΓ).1, hb.2.2⟩⟩
  | forallEDF _ _ ihA ihb =>
    exact fun hΓ =>
      have hb := ihb (DMaxSelf.cons (ihA hΓ).1 hΓ)
      ⟨⟨(ihA hΓ).1, hb.1⟩, ⟨(ihA hΓ).2.1, hb.2.1⟩, trivial⟩
  | defeqDF _ _ ihAB ihe => exact fun hΓ => ⟨(ihe hΓ).1, (ihe hΓ).2.1, (ihAB hΓ).2.1⟩
  | beta _ _ ihe ihe' =>
    exact fun hΓ =>
      have he := ihe (DMaxSelf.cons (ihe' hΓ).2.2 hΓ)
      ⟨⟨⟨(ihe' hΓ).2.2, he.1⟩, (ihe' hΓ).1⟩, DMaxSelf.inst1 he.1 (ihe' hΓ).1,
        DMaxSelf.inst1 he.2.2 (ihe' hΓ).1⟩
  | eta _ ihe =>
    exact fun hΓ => ⟨⟨(ihe hΓ).2.2.1, DMaxSelf.lift (ihe hΓ).1, trivial⟩, (ihe hΓ).1,
      (ihe hΓ).2.2⟩
  | proofIrrel _ _ _ _ ih2 ih3 => exact fun hΓ => ⟨(ih2 hΓ).1, (ih3 hΓ).1, (ih2 hΓ).2.2⟩
  | @delta _ c ci _ _ hc _ hdv =>
    rw [(hE c ci hc).2.2] at hdv
    cases hdv
  | extra hdf => exact hdf.elim
  | bvarZeta h | letDF h | zeta h | natLitDF h | strLitDF h | quotLiftBeta h | projDF h
  | projBeta h | structEta h => cases h

/-- `d`. -/
def dName : KName := KName.mkSimple "d"

/-- `c`. -/
def cName : KName := KName.mkSimple "c"

/-- The assumption `c.{u} : d.{max u u} Prop` (an `axiomInfo` entry). -/
def cInfo : RawConstInfo :=
  .axiomInfo cName [uName] (.app (.const dName [maxUU]) (.sort .zero)) false

/-- The environment holding only `c`; `d` is not declared. -/
def EBad : RawEnv := RawEnv.empty.extend cInfo

/-- `Type → Type` in lean4lean. -/
def vdType : VExpr := .forallE (.sort (.succ .zero)) (.sort (.succ .zero))

/-- `d.{max u u} Prop` in lean4lean. -/
def vcType : VExpr := .app (.const (kNameToName dName) [vMaxUU]) (.sort .zero)

/-- lean4lean's environment with `d.{v} : Type → Type`. -/
def venvBad₀ : VEnv :=
  { VEnv.empty with
    constants := fun n =>
      if kNameToName dName = n then some ⟨1, vdType⟩ else VEnv.empty.constants n }

/-- lean4lean's environment with `d` and then `c.{u} : d.{max u u} Prop`. -/
def venvBad : VEnv :=
  { venvBad₀ with
    constants := fun n =>
      if kNameToName cName = n then some ⟨1, vcType⟩ else venvBad₀.constants n }

theorem venvBad_ordered : venvBad.Ordered := by
  have hdTy : VEnv.empty.HasType 1 [] vdType
      (.sort (.imax (.succ (.succ .zero)) (.succ (.succ .zero)))) := by
    refine .forallE (.sort ?_) (.sort ?_) <;> trivial
  have h₀ : venvBad₀.Ordered := .const .empty ⟨_, hdTy⟩ rfl
  have hd : venvBad₀.constants (kNameToName dName) = some ⟨1, vdType⟩ := by simp [venvBad₀]
  have hcTy : venvBad₀.HasType 1 [] vcType (.sort (.succ .zero)) := by
    refine .app (.const hd ?_ rfl) (.sort ?_)
    · intro l hl
      simp only [List.mem_singleton] at hl
      subst hl
      exact vMaxUU_wf
    · trivial
  have hc : venvBad₀.constants (kNameToName cName) = none := by
    simp [venvBad₀, VEnv.empty, kNameToName, cName, dName, KName.mkSimple]
  have hadd : venvBad₀.addConst (kNameToName cName) ⟨1, vcType⟩ = some venvBad := by
    simp only [VEnv.addConst, hc]
    rfl
  exact .const h₀ ⟨_, hcTy⟩ hadd

theorem EBad_lookup {c : KName} {ci : RawConstInfo} (h : EBad.lookup c = some ci) :
    c = cName ∧ ci = cInfo := by
  by_cases hc : c = cName
  · subst hc
    simp only [EBad, RawEnv.extend, cInfo, RawConstInfo.name, beq_self_eq_true, ↓reduceIte,
      Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · simp [EBad, RawEnv.extend, RawEnv.empty, cInfo, RawConstInfo.name, hc] at h

theorem envSim_bad (safety : Safety) : EnvSim EBad (fun _ => False) safety venvBad where
  const_sim h _ := by
    obtain ⟨rfl, rfl⟩ := EBad_lookup h
    refine ⟨vcType, ?_, by simp [venvBad, cInfo, RawConstInfo.levelParams]⟩
    simp [rawToVExpr, cInfo, RawConstInfo.levelParams, RawConstInfo.type, maxUU, vcType, vMaxUU,
      kLevelToVLevel]
  delta_sim h _ hdv := by
    obtain ⟨rfl, rfl⟩ := EBad_lookup h
    cases hdv
  extra_sim h := h.elim

/-- **Negative control.** The lean4lean environment is `Ordered` and simulates `E`, yet
`PolyInstConv` fails: the hypothesis `EnvReadBack` of `polyInstConv_of_wellFormed` cannot be
dropped, and `PolyInstConv` is not a theorem for ill-formed environments. -/
theorem polyInstConv_fails_without_readBack (pg : ProjGuardPolicy) (safety : Safety) :
    venvBad.Ordered ∧ EnvSim EBad (fun _ => False) safety venvBad ∧
      ¬ PolyInstConv false pg EBad (fun _ => False) [] safety := by
  refine ⟨venvBad_ordered, envSim_bad safety, fun hpoly => ?_⟩
  have hsub : substLevelsRaw cInfo.levelParams [.zero] cInfo.type =
      .app (.const dName [.max .zero .zero]) (.sort .zero) := by
    simp [substLevelsRaw, substLevelRaw, cInfo, RawConstInfo.levelParams, RawConstInfo.type,
      maxUU, Level.lookupParam]
  obtain ⟨u, h⟩ := hpoly.type (Γ := []) (c := cName) (ci := cInfo) (ls := [.zero])
    (T := .app (.const dName [.zero]) (.sort .zero))
    (by simp [EBad, RawEnv.extend, cInfo, RawConstInfo.name])
    ⟨fun h => by simp [cInfo, RawConstInfo.isUnsafe] at h,
      fun h => by simp [cInfo, RawConstInfo.isPartial] at h⟩
    (by simp [cInfo, RawConstInfo.levelParams]) (by simp [Level.paramsInScope])
    (by simp [cInfo, RawConstInfo.levelParams])
    (by
      rw [hsub]
      exact .app (.const _ _ _ (.cons (fun ρ => by simp [Level.eval]) .nil)) (RawAlphaEq.refl _))
    rfl
  have hE : ∀ c ci, EBad.lookup c = some ci →
      c ≠ dName ∧ DMaxSelf dName ci.type ∧ ci.deltaValue? = none := by
    intro c ci hc
    obtain ⟨rfl, rfl⟩ := EBad_lookup hc
    refine ⟨by simp [cName, dName, KName.mkSimple], ⟨fun _ => ⟨_, rfl⟩, trivial⟩, rfl⟩
  have hT := (dMaxSelf_of_typedDefEq hE h (by simp)).2.1
  obtain ⟨l, hl⟩ := hT.1 rfl
  simp at hl

/-- Consequently `venvBad` simulates `EBad` without reading back from it. -/
theorem envSim_not_readBack (safety : Safety) :
    ¬ EnvReadBack EBad (fun _ => False) safety venvBad := fun hback =>
  (polyInstConv_fails_without_readBack .strictNeverZero safety).2.2
    (polyInstConv_of_wellFormed venvBad_ordered (envSim_bad safety) hback)

end NegativeControl

end Control

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelPolyInst
