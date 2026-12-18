module

public import Mettapedia.Validation.Lean.MicromathBlocks
public import Mathlib.Data.List.Forall2
public import Mettapedia.Languages.Micromath.LeanModel.Pushes

/-!
# The fragment of the block reader

`PropBlock.Canonical P b` states, field by field, that the export record `b`
of an inductive block is the block of the constructors `P.ctors`: one
proposition without parameters, indices or universe parameters; constructors
`Π fields, I` whose fields do not mention `I`; and the recursor type and
computation rules that these constructors determine. The reader accepts a
block exactly when it is canonical (`ofBlock_eq_ok`).

On a canonical block whose field types the model translates, the compiler
produces every question's proof (`compileBlock_ok`, `ofBlock_compile_ok`):
the typing of the proposition, of each constructor and of the recursor, and
the truth of each computation rule, under the names of the block's questions.
The lemmas before them state that each step of the compiler returns a result,
and with which type. A block whose field types the model does not translate
is declined (`compileBlock_outside`).

The controls at the end give the record of a proposition with two proofs,
which the reader accepts and the compiler compiles in every library with the
menagerie, and records the reader refuses: a forged K flag, large
elimination, a forged computation rule, and a recursive argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.MicromathBlocks

open Lean4Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON

theorem unPi_piTel : (fs : List VExpr) → (b : VExpr) → unPi fs.length (piTel fs b) = some (fs, b)
  | [], _ => rfl
  | A :: As, b => by simp [unPi, piTel_cons, unPi_piTel As b]

theorem unPi_eq : (n : Nat) → (e : VExpr) → (fs : List VExpr) → (b : VExpr) →
    unPi n e = some (fs, b) → e = piTel fs b ∧ fs.length = n
  | 0, e, fs, b, h => by
    simp only [unPi, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | n+1, .forallE A B, fs, b, h => by
    cases hr : unPi n B with
    | none => simp [unPi, hr] at h
    | some p =>
      obtain ⟨As, body⟩ := p
      simp only [unPi, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨e1, e2⟩ := unPi_eq n B As body hr
      exact ⟨by rw [piTel_cons, e1], by simp [e2]⟩
  | _+1, .bvar _, _, _, h | _+1, .sort _, _, _, h | _+1, .const _ _, _, _, h
  | _+1, .app _ _, _, _, h | _+1, .lam _ _, _, _, h => by simp [unPi] at h

/-- The record of a constructor of the fragment. -/
def CtorRecord (I : Lean.Name) (c : ArenaCtorClaim) (cf : Lean.Name × List VExpr) : Prop :=
  c.name = cf.1 ∧ c.levelParams = [] ∧ c.numParams = 0 ∧ c.induct = I ∧ c.numFields = cf.2.length ∧
    c.type = piTel cf.2 (.const I []) ∧ ∀ F ∈ cf.2, mentions I F = false

theorem ctorsOf_eq_ok (I : Lean.Name) : (cs : List ArenaCtorClaim) → (ctors : List (Lean.Name × List VExpr)) →
    (ctorsOf I cs = .ok ctors ↔ List.Forall₂ (CtorRecord I) cs ctors)
  | [], ctors => by cases ctors <;> simp [ctorsOf]
  | c :: cs, ctors => by
    have ih := ctorsOf_eq_ok I cs
    rw [List.forall₂_cons_left_iff]
    unfold ctorsOf
    split_ifs with h1
    · split
      · rename_i fields body hu
        obtain ⟨ht, hn⟩ := unPi_eq _ _ _ _ hu
        -- a record determines the fields: they are the binders of its type
        have fieldsOf : ∀ cf : Lean.Name × List VExpr, CtorRecord I c cf → cf.2 = fields ∧ body = .const I [] := by
          intro cf hc
          obtain ⟨_, _, _, _, hn', ht', _⟩ := hc
          have := unPi_piTel cf.2 (.const I [])
          rw [← ht', ← hn', hu] at this
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          exact ⟨this.1.symm, this.2⟩
        split_ifs with h2 h3
        · subst h2
          cases hr : ctorsOf I cs with
          | error e =>
            simp only [Except.map, reduceCtorEq, false_iff, not_exists, not_and]
            intro cf rest hc hrest
            exact absurd ((ih rest).mpr hrest) (by rw [hr]; simp)
          | ok rest =>
            simp only [Except.map, Except.ok.injEq]
            constructor
            · rintro rfl
              exact ⟨(c.name, fields), rest, ⟨rfl, h1.1, h1.2.1, h1.2.2, hn.symm, ht, h3⟩, (ih rest).mp hr, rfl⟩
            · rintro ⟨cf, rest', hc, hrest, rfl⟩
              have e2 := (fieldsOf cf hc).1
              have e3 : rest = rest' := by
                have := (ih rest').mpr hrest
                rw [hr] at this
                simpa using this
              obtain ⟨a, b⟩ := cf
              have hname : c.name = a := hc.1
              simp only at e2
              rw [hname, e2, e3]
        · simp only [false_iff, not_exists, not_and]
          intro cf rest hc _ _
          have e2 := (fieldsOf cf hc).1
          exact h3 (e2 ▸ hc.2.2.2.2.2.2)
        · simp only [false_iff, not_exists, not_and]
          intro cf rest hc _ _
          exact h2 (fieldsOf cf hc).2
      · rename_i hu
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro cf rest hc _ _
        obtain ⟨_, _, _, _, hn', ht', _⟩ := hc
        rw [ht', hn', unPi_piTel] at hu
        simp at hu
    · simp only [false_iff, not_exists, not_and]
      intro cf rest hc _ _
      obtain ⟨_, hl, hp, hi, _⟩ := hc
      exact h1 ⟨hl, hp, hi⟩

/-- The export record of a block of the fragment: the block of the constructors
`P.ctors`, with the recursor and computation rules they determine. -/
structure PropBlock.Canonical (P : PropBlock) (b : ArenaInductBlock) : Prop where
  type : ∃ t, b.types = [t] ∧ t.name = P.name ∧ t.levelParams = [] ∧ t.numParams = 0 ∧ t.numIndices = 0 ∧
    t.type = .sort .zero ∧ t.ctors = P.ctors.map (·.1)
  ctors : List.Forall₂ (CtorRecord P.name) b.ctors P.ctors
  recursor : ∃ r, b.recs = [r] ∧ r.name = P.recursor ∧ r.levelParams = [] ∧ r.numParams = 0 ∧
    r.numIndices = 0 ∧ r.numMotives = 1 ∧ r.numMinors = P.ctors.length ∧ r.k = false ∧ r.type = P.recType ∧
    r.rules.map (fun ru => (ru.ctor, ru.nfields, ru.rhs)) = P.rules
  names : (P.name :: P.recursor :: P.ctors.map (·.1)).Nodup ∧
    ∀ cf ∈ P.ctors, ∀ F ∈ cf.2, ∀ n ∈ P.recursor :: P.ctors.map (·.1), mentions n F = false

theorem ofTypes_eq_ok {b : ArenaInductBlock} {P : PropBlock} :
    PropBlock.ofTypes b = .ok P ↔
      ∃ t r, b.types = [t] ∧ b.recs = [r] ∧ t.levelParams = [] ∧ t.numParams = 0 ∧ t.numIndices = 0 ∧
        t.type = .sort .zero ∧ ctorsOf t.name b.ctors = .ok P.ctors ∧ t.ctors = P.ctors.map (·.1) ∧
        r.levelParams = [] ∧ (t.name :: r.name :: P.ctors.map (·.1)).Nodup ∧
        (∀ cf ∈ P.ctors, ∀ F ∈ cf.2, ∀ n ∈ r.name :: P.ctors.map (·.1), mentions n F = false) ∧
        P.name = t.name ∧ P.recursor = r.name := by
  unfold PropBlock.ofTypes
  split
  · rename_i t r ht hr
    by_cases h1 : t.levelParams = [] ∧ t.numParams = 0 ∧ t.numIndices = 0
    · rw [ite_eq_left h1]
      by_cases h2 : t.type = .sort .zero
      · rw [ite_eq_left h2]
        cases hc : ctorsOf t.name b.ctors with
        | error e =>
          simp only [reduceCtorEq, false_iff, not_exists, not_and]
          intro t' r' ht' _ _ _ _ _ hc' _ _ _ _ _ _
          rw [ht] at ht'; cases ht'
          rw [hc] at hc'
          cases hc'
        | ok ctors =>
          simp only
          by_cases h3 : t.ctors = ctors.map (·.1)
          · rw [ite_eq_left h3]
            by_cases h4 : r.levelParams = []
            · rw [ite_eq_left h4]
              by_cases h5 : (t.name :: r.name :: ctors.map (·.1)).Nodup ∧
                  ∀ cf ∈ ctors, ∀ F ∈ cf.2, ∀ n ∈ r.name :: ctors.map (·.1), mentions n F = false
              · rw [ite_eq_left h5]
                simp only [Except.ok.injEq]
                constructor
                · rintro rfl
                  exact ⟨t, r, ht, hr, h1.1, h1.2.1, h1.2.2, h2, hc, h3, h4, h5.1, h5.2, rfl, rfl⟩
                · rintro ⟨t', r', ht', hr', _, _, _, _, hc', _, _, _, _, hn, hrn⟩
                  rw [ht] at ht'; cases ht'
                  rw [hr] at hr'; cases hr'
                  rw [hc] at hc'
                  obtain ⟨n, cs, rc⟩ := P
                  simp only [Except.ok.injEq] at hc' hn hrn
                  rw [hn, hc', hrn]
              · rw [ite_eq_right h5]
                simp only [reduceCtorEq, false_iff, not_exists, not_and]
                intro t' r' ht' hr' _ _ _ _ hc' _ _ hnd hm _ _
                rw [ht] at ht'; cases ht'
                rw [hr] at hr'; cases hr'
                rw [hc] at hc'
                simp only [Except.ok.injEq] at hc'
                subst hc'
                exact h5 ⟨hnd, hm⟩
            · rw [ite_eq_right h4]
              simp only [reduceCtorEq, false_iff, not_exists, not_and]
              intro t' r' ht' hr' _ _ _ _ _ _ hl _ _ _ _
              rw [hr] at hr'; cases hr'
              exact h4 hl
          · rw [ite_eq_right h3]
            simp only [reduceCtorEq, false_iff, not_exists, not_and]
            intro t' r' ht' hr' _ _ _ _ hc' hcs _ _ _ _ _
            rw [ht] at ht'; cases ht'
            rw [hc] at hc'
            simp only [Except.ok.injEq] at hc'
            exact h3 (hc' ▸ hcs)
      · rw [ite_eq_right h2]
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro t' r' ht' _ _ _ _ htt _ _ _ _ _ _ _
        rw [ht] at ht'; cases ht'
        exact h2 htt
    · rw [ite_eq_right h1]
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro t' r' ht' _ hl hp hi _ _ _ _ _ _ _ _
      rw [ht] at ht'; cases ht'
      exact h1 ⟨hl, hp, hi⟩
  · rename_i t ht hr
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro t' r' ht' hr'
    exact absurd hr' (hr r')
  · rename_i hs
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro t' r' ht' hr'
    exact absurd hr' (hs t' r' ht')

/-- The reader accepts a block exactly when it is canonical. -/
theorem ofBlock_eq_ok {b : ArenaInductBlock} {P : PropBlock} : PropBlock.ofBlock b = .ok P ↔ P.Canonical b := by
  constructor
  · intro h
    unfold PropBlock.ofBlock at h
    split at h
    · rename_i P' r hP hr
      split_ifs at h with h1 h2 h3
      simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨t, r', ht, hr', hl, hp, hi, htt, hc, hcs, hrl, hnd, hm, hn, hrn⟩ := ofTypes_eq_ok.mp hP
      rw [hr] at hr'; cases hr'
      exact ⟨⟨t, ht, hn.symm, hl, hp, hi, htt, hcs⟩, (ctorsOf_eq_ok _ _ _).mp (hn ▸ hc),
        ⟨r, hr, hrn.symm, hrl, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2, h3⟩,
        ⟨hn ▸ hrn ▸ hnd, hrn ▸ hm⟩⟩
    · simp at h
    · simp at h
  · rintro ⟨⟨t, ht, hn, hl, hp, hi, htt, hcs⟩, hc, ⟨r, hr, hrn, hrl, h1, h2, h3, h4, h5, h6, h7⟩, hnd, hm⟩
    have hT : PropBlock.ofTypes b = .ok P :=
      ofTypes_eq_ok.mpr ⟨t, r, ht, hr, hl, hp, hi, htt, (ctorsOf_eq_ok _ _ _).mpr (hn ▸ hc), hcs, hrl,
        hn ▸ hrn ▸ hnd, hrn ▸ hm, hn.symm, hrn.symm⟩
    unfold PropBlock.ofBlock
    rw [hT, hr]
    simp [h1, h2, h3, h4, h5, h6, h7]

/-- The types of a canonical block determine its proposition. -/
theorem PropBlock.Canonical.ofTypes_eq {b : ArenaInductBlock} {P : PropBlock} (hc : P.Canonical b) :
    PropBlock.ofTypes b = .ok P := by
  obtain ⟨⟨t, ht, hn, hl, hp, hi, htt, hcs⟩, hct, ⟨r, hr, hrn, hrl, -⟩, hnd, hm⟩ := hc
  exact ofTypes_eq_ok.mpr ⟨t, r, ht, hr, hl, hp, hi, htt, (ctorsOf_eq_ok _ _ _).mpr (hn ▸ hct), hcs, hrl,
    hn ▸ hrn ▸ hnd, hrn ▸ hm, hn.symm, hrn.symm⟩

end Mettapedia.Validation.Lean.MicromathBlocks


/-! ## Every step of the reader returns a result on the fragment -/

namespace Mettapedia.Validation.Lean.MicromathCompile

open Lean4Lean
open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.Terms
open Mettapedia.Languages.Micromath.LeanModel

variable {base : Facts} (L : Library base) (T : Lean.Name → Option (Library.Const base L.K.V))

theorem trEq_eq {e : VExpr} (d : Nat) (msg : String) (h : (tr L.K.V (cs L T L.noPoly) none e).isSome) :
    trEq L T L.noPoly (MicromathBlocks.mono L) d e msg = .ok ⟨_, (Option.some_get h).symm⟩ := by
  have e1 : trAt L T L.noPoly (MicromathBlocks.mono L) d e = tr L.K.V (cs L T L.noPoly) none e := rfl
  simp only [trEq, e1, h, dite_true]

theorem trCtxEq_eq {Γ : List VExpr} (msg : String) (h : (trCtx L.K.V (cs L T L.noPoly) none Γ).isSome) :
    trCtxEq L T L.noPoly (MicromathBlocks.mono L) Γ msg = .ok ⟨_, (Option.some_get h).symm⟩ := by
  have e1 : trCtxAt L T L.noPoly (MicromathBlocks.mono L) Γ = trCtx L.K.V (cs L T L.noPoly) none Γ := rfl
  simp only [trCtxEq, e1, h, dite_true]

theorem trCtx_isSome : (Γ : List VExpr) → (∀ A ∈ Γ, L.Pushes T A) → (trCtx L.K.V (cs L T L.noPoly) none Γ).isSome
  | [], _ => rfl
  | A :: Γ, h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (L.tr_isSome T A (h A List.mem_cons_self))
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (trCtx_isSome Γ (fun B hB => h B (List.mem_cons_of_mem _ hB)))
    simp [trCtx, cs, ha, hg]

/-- Variable `i` of a translatable context has a full reading, whose type is
the context's type weakened past the `i+1` binders above it. -/
theorem varFull_ok : (Γ : List VExpr) → (g : List MTerm) → (hg : trCtx L.K.V (cs L T L.noPoly) none Γ = some g) →
    (i : Nat) → (hi : i < Γ.length) → (∀ A ∈ Γ, L.Pushes T A) →
    ∃ r, varFull L T L.noPoly (MicromathBlocks.mono L) Γ g hg i = .ok r ∧ r.1 = (Γ[i]'hi).liftN (i+1)
  | A :: Γ, g', hg', 0, _, hp => by
    have hA : (tr L.K.V (cs L T L.noPoly) none A).isSome := L.tr_isSome T A (hp A List.mem_cons_self)
    have hG : (trCtx L.K.V (cs L T L.noPoly) none Γ).isSome := trCtx_isSome L T Γ (fun B hB => hp B (List.mem_cons_of_mem _ hB))
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp (L.shiftPush_isSome T A 0 (hp A List.mem_cons_self))
    have ep' : L.shiftPush T L.noPoly (LevelEnv.at (MicromathBlocks.mono L).ρ0 Γ.length) A 0 = some p := ep
    simp only [varFull, shiftType, trEq_eq L T _ _ hA, trCtxEq_eq L T _ hG, ep', need, bind, Except.bind, pure,
      Except.pure]
    exact ⟨_, rfl, rfl⟩
  | A :: Γ, g', hg', i+1, hi, hp => by
    have hA : (tr L.K.V (cs L T L.noPoly) none A).isSome := L.tr_isSome T A (hp A List.mem_cons_self)
    have hG : (trCtx L.K.V (cs L T L.noPoly) none Γ).isSome := trCtx_isSome L T Γ (fun B hB => hp B (List.mem_cons_of_mem _ hB))
    obtain ⟨⟨B, t, hB, ev⟩, er, eB⟩ := varFull_ok Γ _ (Option.some_get hG).symm i (by simpa using hi)
      (fun B hB => hp B (List.mem_cons_of_mem _ hB))
    have hBp : L.Pushes T B := by
      simp only at eB
      rw [eB]
      exact L.pushes_liftN T (i+1) _ 0 (hp _ (List.mem_cons_of_mem _ (List.getElem_mem _)))
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp (L.shiftPush_isSome T B 0 hBp)
    have ep' : L.shiftPush T L.noPoly (LevelEnv.at (MicromathBlocks.mono L).ρ0 Γ.length) B 0 = some p := ep
    simp only [varFull, shiftType, trEq_eq L T _ _ hA, trCtxEq_eq L T _ hG, er, ep', need, bind, Except.bind, pure,
      Except.pure]
    refine ⟨_, rfl, ?_⟩
    simp only at eB ⊢
    rw [eB]
    simp only [List.getElem_cons_succ, VExpr.lift]
    rw [VExpr.liftN'_liftN' (Nat.le_refl 0) (Nat.zero_le _)]

end Mettapedia.Validation.Lean.MicromathCompile

namespace Mettapedia.Validation.Lean.MicromathBlocks

open Lean4Lean

/-- Weakening past `n+1` binders above `m`, then instantiating `m` with variable
`n`, is weakening past `n` binders above `m`. -/
theorem liftN_succ_inst_bvar (n : Nat) : (e : VExpr) → (m : Nat) →
    (e.liftN (n+1) (m+1)).inst (.bvar n) m = e.liftN n m
  | .bvar i, m => by
    by_cases h : i < m + 1
    · simp only [VExpr.liftN, liftVar_lt h, VExpr.inst, VExpr.instVar]
      by_cases h' : i < m
      · simp [h', liftVar_lt h']
      · have : i = m := by omega
        subst this
        simp [liftVar, Nat.add_comm]
    · have h1 : liftVar (n+1) i (m+1) = n + 1 + i := liftVar_le (by omega)
      simp only [VExpr.liftN, h1, VExpr.inst, VExpr.instVar]
      have h2 : ¬ (n + 1 + i < m) := by omega
      have h3 : n + 1 + i ≠ m := by omega
      simp only [h2, ite_false, h3]
      rw [liftVar_le (by omega)]
      congr 1
      omega
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, m => by simp [VExpr.liftN, VExpr.inst, liftN_succ_inst_bvar n f m, liftN_succ_inst_bvar n a m]
  | .lam A b, m => by simp [VExpr.liftN, VExpr.inst, liftN_succ_inst_bvar n A m, liftN_succ_inst_bvar n b (m+1)]
  | .forallE A b, m => by simp [VExpr.liftN, VExpr.inst, liftN_succ_inst_bvar n A m, liftN_succ_inst_bvar n b (m+1)]


open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.Terms
open Mettapedia.Languages.Micromath.LeanModel
open Mettapedia.Validation.Lean.MicromathCompile

variable {base : Facts} (L : Library base) (T : Lean.Name → Option (Library.Const base L.K.V))
  (typings : Typings L) (types : Lean.Name → Option VExpr)

/-- A variable of a translatable context is typed by its weakened context type. -/
theorem spine_bvar (Γ : List VExpr) (g : List MTerm) (hg : trCtx L.K.V (cs L T L.noPoly) none Γ = some g) (i : Nat)
    (hi : i < Γ.length) (hp : ∀ A ∈ Γ, L.Pushes T A) :
    ∃ r, spine L T typings types Γ g hg (.bvar i) = .ok r ∧ r.1 = (Γ[i]'hi).liftN (i+1) := by
  obtain ⟨⟨A, t, hA, ev⟩, e, eA⟩ := varFull_ok L T Γ g hg i hi hp
  simp only [spine, e, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl, eA⟩

/-- An application is typed by the instantiated body of its function's product,
when the argument's type is the product's domain. -/
theorem spine_app (Γ : List VExpr) (g : List MTerm) (hg : trCtx L.K.V (cs L T L.noPoly) none Γ = some g) (f a A B : VExpr)
    (hf : ∃ r, spine L T typings types Γ g hg f = .ok r ∧ r.1 = .forallE A B)
    (ha : ∃ r, spine L T typings types Γ g hg a = .ok r ∧ r.1 = A)
    (pa : L.Pushes T a) (pB : L.Pushes T B) :
    ∃ r, spine L T typings types Γ g hg (.app f a) = .ok r ∧ r.1 = B.inst a := by
  obtain ⟨⟨fty, fT, hfT, ff⟩, ef, eft⟩ := hf
  obtain ⟨⟨aty, aT, haT, fa⟩, ea, eat⟩ := ha
  simp only at eft eat
  subst eft eat
  obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp
    (L.instPush_isSome T haT pa B 0 pB)
  simp only [spine, ef, ea, bind, Except.bind, pure, Except.pure, dite_true, need, ep]
  exact ⟨_, rfl, rfl⟩

theorem pushes_piTel {tel : List VExpr} {B : VExpr} (htel : ∀ A ∈ tel, L.Pushes T A) (hB : L.Pushes T B) :
    L.Pushes T (piTel tel B) := by
  induction tel with
  | nil => exact hB
  | cons A As ih =>
    rw [piTel_cons]
    exact ⟨htel A List.mem_cons_self, ih (fun C hC => htel C (List.mem_cons_of_mem _ hC))⟩

theorem pushes_piTel_inv {tel : List VExpr} {B : VExpr} (h : L.Pushes T (piTel tel B)) :
    (∀ A ∈ tel, L.Pushes T A) ∧ L.Pushes T B := by
  induction tel with
  | nil => exact ⟨fun _ h => absurd h (by simp), h⟩
  | cons A As ih =>
    rw [piTel_cons] at h
    obtain ⟨hA, hrest⟩ := h
    obtain ⟨h1, h2⟩ := ih hrest
    exact ⟨fun C hC => by
      rcases List.mem_cons.mp hC with rfl | hC
      · exact hA
      · exact h1 C hC, h2⟩

/-- Applying a term to the first `l` variables of a telescope that the context
binds above `k` further binders peels `l` binders off its type. -/
theorem spine_applyVars_partial (Γ : List VExpr) (g : List MTerm) (hg : trCtx L.K.V (cs L T L.noPoly) none Γ = some g)
    (tel : List VExpr) (B : VExpr) (k : Nat) (f : VExpr)
    (hctx : ∀ l (hl : l < tel.length), ∃ h : k + tel.length - 1 - l < Γ.length, Γ[k + tel.length - 1 - l] = tel[l])
    (hp : ∀ A ∈ Γ, L.Pushes T A) (htel : ∀ A ∈ tel, L.Pushes T A) (hB : L.Pushes T B)
    (hf : ∃ r, spine L T typings types Γ g hg f = .ok r ∧ r.1 = (piTel tel B).liftN (tel.length + k)) :
    ∀ l, l ≤ tel.length → ∃ r, spine L T typings types Γ g hg (applyVars f l (k + tel.length - l)) = .ok r ∧
      r.1 = (piTel (tel.drop l) B).liftN (tel.length - l + k)
  | 0, _ => by simpa [applyVars] using hf
  | l+1, hl => by
    have hl' : l < tel.length := hl
    obtain ⟨hj, hΓ⟩ := hctx l hl'
    have e1 : k + tel.length - (l+1) + 1 = k + tel.length - l := by omega
    have e2 : k + tel.length - 1 - l = k + tel.length - (l+1) := by omega
    have ih := spine_applyVars_partial Γ g hg tel B k f hctx hp htel hB hf l (Nat.le_of_lt hl')
    rw [← e1] at ih
    rw [show applyVars f (l+1) (k + tel.length - (l+1)) =
      .app (applyVars f l (k + tel.length - (l+1) + 1)) (.bvar (k + tel.length - (l+1))) from rfl]
    have hdrop : tel.drop l = tel[l] :: tel.drop (l+1) := List.drop_eq_getElem_cons hl'
    rw [hdrop, piTel_cons] at ih
    simp only [VExpr.liftN] at ih
    have hj' : k + tel.length - (l+1) < Γ.length := e2 ▸ hj
    obtain ⟨r, er, et⟩ := spine_app L T typings types Γ g hg _ _ _ _ ih
      (by
        obtain ⟨r, er, et⟩ := spine_bvar L T typings types Γ g hg _ hj' hp
        refine ⟨r, er, ?_⟩
        rw [et]
        have : Γ[k + tel.length - (l+1)] = tel[l] := by simpa [e2] using hΓ
        rw [this]
        congr 1
        omega)
      (show L.Pushes T (.bvar (k + tel.length - (l+1))) from trivial)
      (L.pushes_liftN T _ _ _ (pushes_piTel L T (fun C hC => htel C (List.mem_of_mem_drop hC)) hB))
    refine ⟨r, er, ?_⟩
    rw [et]
    have e3 : tel.length - l + k = (tel.length - (l+1) + k) + 1 := by omega
    have e4 : k + tel.length - (l+1) = tel.length - (l+1) + k := by omega
    rw [e3, e4, liftN_succ_inst_bvar]

/-- Applying a term to all the variables of the telescope. -/
theorem spine_applyVars (Γ : List VExpr) (g : List MTerm) (hg : trCtx L.K.V (cs L T L.noPoly) none Γ = some g)
    (tel : List VExpr) (B : VExpr) (k : Nat) (f : VExpr)
    (hctx : ∀ l (hl : l < tel.length), ∃ h : k + tel.length - 1 - l < Γ.length, Γ[k + tel.length - 1 - l] = tel[l])
    (hp : ∀ A ∈ Γ, L.Pushes T A) (htel : ∀ A ∈ tel, L.Pushes T A) (hB : L.Pushes T B)
    (hf : ∃ r, spine L T typings types Γ g hg f = .ok r ∧ r.1 = (piTel tel B).liftN (tel.length + k)) :
    ∃ r, spine L T typings types Γ g hg (applyVars f tel.length k) = .ok r ∧ r.1 = B.liftN k := by
  have h := spine_applyVars_partial L T typings types Γ g hg tel B k f hctx hp htel hB hf tel.length (Nat.le_refl _)
  simp only [List.drop_length, piTel, List.foldr_nil, Nat.sub_self, Nat.zero_add] at h
  have h' : ∀ j, j = k + tel.length - tel.length →
      ∃ r, spine L T typings types Γ g hg (applyVars f tel.length j) = .ok r ∧ r.1 = B.liftN k := by
    intro j hj
    subst hj
    exact h
  exact h' k (by omega)

end Mettapedia.Validation.Lean.MicromathBlocks

namespace Mettapedia.Validation.Lean.MicromathBlocks

open Lean4Lean
open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.Terms
open Mettapedia.Languages.Micromath.LeanModel
open Mettapedia.Validation.Lean.MicromathCompile

theorem mapTel_inst_liftN (n : Nat) : (j : Nat) → (As : List VExpr) →
    mapTel (fun k e => e.inst (.bvar n) k) j (mapTel (fun m e => e.liftN (n+1) m) (j+1) As) =
      mapTel (fun m e => e.liftN n m) j As
  | _, [] => rfl
  | j, A :: As => by
    simp only [mapTel, liftN_succ_inst_bvar, mapTel_inst_liftN n (j+1) As]

variable {base : Facts} (L : Library base) (T : Lean.Name → Option (Library.Const base L.K.V))
  (M : MenLaws base L.K)

theorem trEqM_eq {e : VExpr} (msg : String) (h : (tr L.K.V (cs L T L.noPoly) none e).isSome) :
    trEqM L T e msg = .ok ⟨_, (Option.some_get h).symm⟩ := by
  simp [trEqM, h]

theorem telPush_isSome (S : MTerm) (f : Nat → VExpr → VExpr)
    (leaf : (e : VExpr) → (k : Nat) →
      Option (Library.Pushed base L.K.V (cs L T L.noPoly) none e (ups L.K.V S k) (tr L.K.V (cs L T L.noPoly) none (f k e)))) :
    (tel : List VExpr) → (k : Nat) → (∀ l (hl : l < tel.length), (leaf tel[l] (k + l)).isSome) →
    (telPush L T M S f leaf tel k).isSome
  | [], _, _ => rfl
  | A :: As, k, h => by
    have h0 : (leaf A k).isSome := h 0 (by simp)
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp h0
    obtain ⟨⟨t, ht, u, hu, ev⟩, er⟩ := Option.isSome_iff_exists.mp
      (telPush_isSome S f leaf As (k+1) (fun l hl => by
        have := h (l+1) (by simp; omega)
        rw [show k + 1 + l = k + (l + 1) by omega]
        exact this))
    simp only [telPush, ep, er, Option.bind_eq_bind, Option.bind_some]
    rfl


theorem pushes_mapTel_liftN (n : Nat) : (j : Nat) → (As : List VExpr) → (∀ A ∈ As, L.Pushes T A) →
    ∀ e ∈ mapTel (fun m e => e.liftN n m) j As, L.Pushes T e
  | _, [], _, _, he => by simp [mapTel] at he
  | j, A :: As, h, e, he => by
    simp only [mapTel, List.mem_cons] at he
    rcases he with rfl | he
    · exact L.pushes_liftN T n A j (h A List.mem_cons_self)
    · exact pushes_mapTel_liftN n (j+1) As (fun B hB => h B (List.mem_cons_of_mem _ hB)) e he

theorem varAt_ok (Γ : List VExpr) (g : List MTerm) (hg : trCtx L.K.V (cs L T L.noPoly) none Γ = some g) (i : Nat)
    (hi : i < Γ.length) (hp : ∀ A ∈ Γ, L.Pushes T A) (ty : VExpr) (hty : ty = (Γ[i]'hi).liftN (i+1)) :
    ∃ r, varAt L T Γ g hg i ty = .ok r := by
  obtain ⟨⟨A, t, hA, ev⟩, e, eA⟩ := varFull_ok L T Γ g hg i hi hp
  simp only at eA
  subst eA
  simp only [varAt, e, bind, Except.bind, pure, Except.pure, hty, dite_true]
  exact ⟨_, rfl⟩

/-- The tuple of the variables of a telescope that the context binds on top is
a member of the telescope, weakened past its own binders. -/
theorem tuple_ok (Γ : List VExpr) (g : List MTerm) (hg : trCtx L.K.V (cs L T L.noPoly) none Γ = some g)
    (hp : ∀ A ∈ Γ, L.Pushes T A) : (tel : List VExpr) →
    (∀ l (hl : l < tel.length), ∃ h : tel.length - 1 - l < Γ.length, Γ[tel.length - 1 - l] = tel[l]) →
    (∀ A ∈ tel, L.Pushes T A) →
    ∃ r, tuple L T M Γ g hg ((List.range tel.length).reverse) (mapTel (fun m e => e.liftN tel.length m) 0 tel) = .ok r
  | [], _, _ => ⟨_, rfl⟩
  | A :: As, hctx, htel => by
    obtain ⟨h0, hΓ0⟩ := hctx 0 (by simp)
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero] at h0 hΓ0
    have hrange : (List.range (As.length + 1)).reverse = As.length :: (List.range As.length).reverse := by
      simp [List.range_succ]
    obtain ⟨⟨aT, hA, hx⟩, ex⟩ := varAt_ok L T Γ g hg As.length h0 hp (A.liftN (As.length + 1) 0)
      (by rw [hΓ0])
    have hrest : mapTel (fun k e => e.inst (.bvar As.length) k) 0
        (mapTel (fun m e => e.liftN (As.length + 1) m) 1 As) = mapTel (fun m e => e.liftN As.length m) 0 As :=
      mapTel_inst_liftN As.length 0 As
    obtain ⟨⟨y, u, hu, hy⟩, ey⟩ := tuple_ok Γ g hg hp As
      (fun l hl => by
        obtain ⟨h, hΓ⟩ := hctx (l+1) (by simp; omega)
        simp only [List.length_cons, List.getElem_cons_succ] at h hΓ
        exact ⟨by omega, by rw [← hΓ]; congr 1; omega⟩)
      (fun B hB => htel B (List.mem_cons_of_mem _ hB))
    have htelAs : ∀ B ∈ As, L.Pushes T B := fun B hB => htel B (List.mem_cons_of_mem _ hB)
    have ha : tr L.K.V (cs L T L.noPoly) none (.bvar As.length) = some (lifts L.K.V As.length) := rfl
    obtain ⟨⟨t, ht, u', hu', ev⟩, ep⟩ := Option.isSome_iff_exists.mp
      (telPush_isSome L T M (pair L.K.V (lifts L.K.V As.length) (ctxId L.K.V)) (fun k e => e.inst (.bvar As.length) k)
        (fun e k => L.instPush T L.noPoly none (.bvar As.length) (lifts L.K.V As.length) ha e k)
        (mapTel (fun m e => e.liftN (As.length + 1) m) 1 As) 0
        (fun l hl => L.instPush_isSome T ha trivial _ _
          (pushes_mapTel_liftN L T _ _ _ htelAs _ (List.getElem_mem hl))))
    obtain ⟨r', er'⟩ : ∃ r', tuple L T M Γ g hg (List.range As.length).reverse
        (mapTel (fun k e => e.inst (.bvar As.length) k) 0 (mapTel (fun m e => e.liftN (As.length + 1) m) 1 As)) =
          .ok r' := by
      rw [hrest]; exact ⟨_, ey⟩
    rw [List.length_cons, hrange]
    simp only [mapTel, tuple, ex, er', ep, need, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩

/-- The binder types of a closed product are closed at their depths. -/
theorem piTel_closed : (fs : List VExpr) → (b : VExpr) → (k : Nat) → (piTel fs b).ClosedN k →
    ∀ l (hl : l < fs.length), (fs[l]).ClosedN (k + l)
  | [], _, _, _, l, hl => absurd hl (by simp)
  | A :: As, b, k, h, l, hl => by
    rw [piTel_cons] at h
    obtain ⟨hA, hrest⟩ := h
    cases l with
    | zero => simpa using hA
    | succ l =>
      have := piTel_closed As b (k+1) hrest l (by simpa using hl)
      simpa [Nat.add_assoc, Nat.add_comm 1 l] using this

/-- Weakening above the depth of each type leaves a telescope of closed types unchanged. -/
theorem mapTel_liftN_closed (n : Nat) : (j : Nat) → (tel : List VExpr) →
    (∀ l (hl : l < tel.length), (tel[l]).ClosedN (j + l)) → mapTel (fun m e => e.liftN n m) j tel = tel
  | _, [], _ => rfl
  | j, A :: As, h => by
    simp only [mapTel]
    have hA : A.ClosedN j := by
      have := h 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using this
    rw [hA.liftN_eq (Nat.le_refl j), mapTel_liftN_closed n (j+1) As (fun l hl => by
      have := h (l+1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 l] using this)]

theorem inject_ok {g e : MTerm} : (tels : List (List VExpr)) → (i : Nat) → (S : MTerm) → (hS : sumTerm L T tels = some S) →
    (t : MTerm) → (ht : tels[i]?.bind (telTerm L T) = some t) → (he : L.Truth (readR L.K.V g e e t)) →
    ∃ r, inject L T M tels i S hS t ht he = .ok r
  | [], _, _, _, _, ht, _ => by simp at ht
  | _ :: _, 0, _, _, _, _, _ => ⟨_, rfl⟩
  | _ :: rest, i+1, _, hS, t, ht, he => by
    have := inject_ok rest i _ (splitSum L T hS).2.2.1 t (by simpa using ht) he
    obtain ⟨r, er⟩ := this
    simp only [inject, er, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩

/-- A product of a telescope of translatable types holds when the body's proof
is produced in the context those types extend. -/
theorem underPis_ok : (Γ : List VExpr) → (g : List MTerm) → (hg : trCtx L.K.V (cs L T L.noPoly) none Γ = some g) →
    (As : List VExpr) → (body : VExpr) →
    (k : (Δ : List VExpr) → (d : List MTerm) → trCtx L.K.V (cs L T L.noPoly) none Δ = some d →
      Except String ((t : MTerm) × (tr L.K.V (cs L T L.noPoly) none body = some t) ×' L.Holds (sat L.K.V L.K.V.T d) t)) →
    (∀ A ∈ As, L.Pushes T A) →
    (∀ Δ d hd, Δ = As.reverse ++ Γ → ∃ r, k Δ d hd = .ok r) →
    ∃ r, underPis L T M Γ g hg As body k = .ok r
  | Γ, g, hg, [], _, k, _, hk => hk Γ g hg rfl
  | Γ, g, hg, A :: As, body, k, hp, hk => by
    have hA : (tr L.K.V (cs L T L.noPoly) none A).isSome := L.tr_isSome T A (hp A List.mem_cons_self)
    obtain ⟨r, er⟩ := underPis_ok (A :: Γ) ((tr L.K.V (cs L T L.noPoly) none A).get hA :: g)
      (by obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hA; simp [trCtx, ha, hg]) As body k
      (fun B hB => hp B (List.mem_cons_of_mem _ hB))
      (fun Δ d hd e => hk Δ d hd (by rw [e]; simp))
    simp only [underPis, trEqM_eq L T _ hA, bind, Except.bind, pure, Except.pure]
    rw [er]
    exact ⟨_, rfl⟩

theorem liftN_piTel (n : Nat) : (fs : List VExpr) → (b : VExpr) → (j : Nat) →
    (piTel fs b).liftN n j = piTel (mapTel (fun l e => e.liftN n l) j fs) (b.liftN n (j + fs.length))
  | [], b, j => by simp [piTel, mapTel]
  | A :: As, b, j => by
    rw [piTel_cons]
    simp only [VExpr.liftN, mapTel, List.length_cons]
    rw [liftN_piTel n As b (j+1), piTel_cons, Nat.add_assoc, Nat.add_comm 1 As.length]

theorem liftN_applyVars (c : Lean.Name) (p : Nat) : (n m j : Nat) → m + n ≤ j →
    (applyVars (.const c []) n m).liftN p j = applyVars (.const c []) n m
  | 0, _, _, _ => rfl
  | n+1, m, j, h => by
    simp only [applyVars, VExpr.liftN, liftN_applyVars c p n (m+1) j (by omega), liftVar_lt (show m < j by omega)]

/-- The skeleton of translatable, closed telescopes does not depend on the context. -/
theorem sumClosed_isSome (S : MTerm) : (tels : List (List VExpr)) → (A : MTerm) → (h : sumTerm L T tels = some A) →
    (∀ tel ∈ tels, ∀ l (hl : l < tel.length), L.Pushes T tel[l] ∧ (tel[l]).ClosedN l) →
    (sumClosed L T M S tels A h).isSome
  | [], A, h, _ => by
    simp only [sumTerm, Option.some.injEq] at h
    subst h
    rfl
  | tel :: rest, A, h, hp => by
    obtain ⟨⟨t, ht, u, hu, ev⟩, ep⟩ := Option.isSome_iff_exists.mp
      (telPush_isSome L T M S (fun _ e => e) (fun e k => L.closedPush T L.noPoly S e k) tel 0 (fun l hl =>
        L.closedPush_isSome T S _ _ (hp tel List.mem_cons_self l hl).1
          (by simpa using (hp tel List.mem_cons_self l hl).2)))
    obtain ⟨er, eer⟩ := Option.isSome_iff_exists.mp
      (sumClosed_isSome S rest _ (splitSum L T h).2.2.1 (fun tel' h' => hp tel' (List.mem_cons_of_mem _ h')))
    simp only [sumClosed, ep, eer, Option.bind_eq_bind, Option.bind_some]
    rfl

/-- An abstraction of a telescope of translatable types over equal bodies is
equal when the bodies' equation is produced in the context those types extend. -/
theorem underLams_ok : (Γ : List VExpr) → (g : List MTerm) → (hg : trCtx L.K.V (cs L T L.noPoly) none Γ = some g) →
    (As : List VExpr) → (b b' : VExpr) →
    (k : (Δ : List VExpr) → (d : List MTerm) → trCtx L.K.V (cs L T L.noPoly) none Δ = some d →
      Except String ((bT : MTerm) × (tr L.K.V (cs L T L.noPoly) none b = some bT) ×' (bT' : MTerm) ×
        (tr L.K.V (cs L T L.noPoly) none b' = some bT') ×' L.Truth (readE L.K.V (sat L.K.V L.K.V.T d) bT bT'))) →
    (∀ A ∈ As, L.Pushes T A) →
    (∀ Δ d hd, Δ = As.reverse ++ Γ → ∃ r, k Δ d hd = .ok r) →
    ∃ r, underLams L T Γ g hg As b b' k = .ok r
  | Γ, g, hg, [], _, _, k, _, hk => hk Γ g hg rfl
  | Γ, g, hg, A :: As, b, b', k, hp, hk => by
    have hA : (tr L.K.V (cs L T L.noPoly) none A).isSome := L.tr_isSome T A (hp A List.mem_cons_self)
    obtain ⟨r, er⟩ := underLams_ok (A :: Γ) ((tr L.K.V (cs L T L.noPoly) none A).get hA :: g)
      (by obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hA; simp [trCtx, ha, hg]) As b b' k
      (fun B hB => hp B (List.mem_cons_of_mem _ hB))
      (fun Δ d hd e => hk Δ d hd (by rw [e]; simp))
    simp only [underLams, trEqM_eq L T _ hA, bind, Except.bind, pure, Except.pure]
    rw [er]
    exact ⟨_, rfl⟩

section Leaf
variable (P : PropBlock) (A : MTerm) (hI : tr L.K.V (cs L T L.noPoly) none P.former = some (trunc L.K.V A))
  (typings' : Typings L)

theorem motiveType_closed (P : PropBlock) : P.motiveType.ClosedN 0 := by
  simp [PropBlock.motiveType, PropBlock.former, VExpr.ClosedN]

/-- Below the fields of constructor `i`, the motive (variable `j`) holds at
`false`: the minor premise applied to the fields proves it. -/
theorem leaf_ok (Δ : List VExpr) (d : List MTerm) (hd : trCtx L.K.V (cs L T L.noPoly) none Δ = some d) (i : Nat)
    (c : Lean.Name) (fields : List VExpr) (j : Nat)
    (hp : ∀ B ∈ Δ, L.Pushes T B)
    (hcl : ∀ l (hl : l < fields.length), (fields[l]).ClosedN l)
    (hfields : ∀ l (hl : l < fields.length),
      ∃ h : 0 + fields.length - 1 - l < Δ.length, Δ[0 + fields.length - 1 - l] = fields[l])
    (hij : fields.length + i + 1 ≤ j)
    (hminor : ∃ h : j - 1 - i < Δ.length, Δ[j - 1 - i] = minorType i c fields)
    (hmotive : ∃ h : j < Δ.length, Δ[j] = P.motiveType)
    (hmajor : ∃ h : fields.length < Δ.length, Δ[fields.length] = P.former)
    (hc : tr L.K.V (cs L T L.noPoly) none (.const c []) = some (falsity L.K.V)) :
    ∃ r, leaf L T M P A hI typings' Δ d hd i c j fields.length = .ok r := by
  obtain ⟨hm, hΔm⟩ := hminor
  have hfieldsP : ∀ F ∈ fields, L.Pushes T F := by
    intro F hF
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hF
    obtain ⟨h, hΔ⟩ := hfields l hl
    exact hΔ ▸ hp _ (List.getElem_mem h)
  have hminP : L.Pushes T (minorType i c fields) := hΔm ▸ hp _ (List.getElem_mem hm)
  have hbody : L.Pushes T (.app (.bvar (fields.length + i)) (applyVars (.const c []) fields.length 0)) := by
    have := hminP
    simp only [minorType] at this
    exact (pushes_piTel_inv L T this).2
  set B := (VExpr.app (.bvar (fields.length + i)) (applyVars (.const c []) fields.length 0)).liftN
    (j - 1 - i + 1 - fields.length) fields.length with hB
  have hfix : mapTel (fun l e => e.liftN (j - 1 - i + 1) l) 0 fields = fields :=
    mapTel_liftN_closed _ 0 fields (fun l hl => by simpa using hcl l hl)
  have hfix' : mapTel (fun l e => e.liftN fields.length l) 0 fields = fields :=
    mapTel_liftN_closed _ 0 fields (fun l hl => by simpa using hcl l hl)
  obtain ⟨⟨ty, mT, hmT, fm⟩, es, ety⟩ := spine_applyVars L T typings' P.typeOf Δ d hd fields B 0
    (.bvar (j - 1 - i)) hfields hp hfieldsP (L.pushes_liftN T _ _ _ hbody) (by
      obtain ⟨r, er, et⟩ := spine_bvar L T typings' P.typeOf Δ d hd (j - 1 - i) hm hp
      refine ⟨r, er, ?_⟩
      rw [et, hΔm]
      simp only [minorType, Nat.add_zero]
      rw [liftN_piTel, liftN_piTel, hfix, hfix', hB, Nat.zero_add, VExpr.liftN'_liftN' (Nat.le_refl _) (by omega)]
      congr 2
      omega)
  have hty : ty = .app (.bvar j) (applyVars (.const c []) fields.length 0) := by
    simp only at ety
    rw [ety, hB]
    simp only [VExpr.liftN_zero, VExpr.liftN, liftVar_le (show fields.length ≤ fields.length + i by omega),
      liftN_applyVars c _ fields.length 0 fields.length (by omega)]
    congr 2
    omega
  have hcT : (tr L.K.V (cs L T L.noPoly) none (.const c [])).isSome := by rw [hc]; rfl
  have hcF : (tr L.K.V (cs L T L.noPoly) none (.const c [])).get hcT = falsity L.K.V := by simp [hc]
  obtain ⟨hj1, hΔj⟩ := hmotive
  obtain ⟨⟨_, hmt, hmot⟩, ev1⟩ := varAt_ok L T Δ d hd j hj1 hp P.motiveType
    (by rw [hΔj, (motiveType_closed P).liftN_eq (Nat.zero_le _)])
  obtain ⟨hk1, hΔk⟩ := hmajor
  obtain ⟨⟨_, hIT, hmaj⟩, ev2⟩ := varAt_ok L T Δ d hd fields.length hk1 hp P.former (by rw [hΔk]; rfl)
  simp only [leaf, es, trEqM_eq L T _ hcT, hcF, hty, dite_true, ev1, ev2, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

end Leaf

section RecCtx
variable (P : PropBlock)

theorem minors_length : P.minors.length = P.ctors.length := by simp [PropBlock.minors]

theorem recBinders_length : P.recBinders.length = P.ctors.length + 1 := by
  simp [PropBlock.recBinders, minors_length]

theorem recCtx_length : (P.recBinders ++ [P.former]).reverse.length = P.ctors.length + 2 := by
  simp [recBinders_length]

theorem recCtx_major : ∃ h : 0 < (P.recBinders ++ [P.former]).reverse.length,
    (P.recBinders ++ [P.former]).reverse[0] = P.former :=
  ⟨by simp, by simp⟩

theorem recCtx_motive : ∃ h : P.ctors.length + 1 < (P.recBinders ++ [P.former]).reverse.length,
    (P.recBinders ++ [P.former]).reverse[P.ctors.length + 1] = P.motiveType := by
  refine ⟨by simp [recBinders_length], ?_⟩
  rw [List.getElem_reverse]
  simp only [List.length_append, recBinders_length, List.length_singleton]
  have e : P.ctors.length + 1 + 1 - 1 - (P.ctors.length + 1) = 0 := by omega
  simp only [e]
  rw [List.getElem_append_left (by simp [recBinders_length])]
  simp [PropBlock.recBinders]

theorem recCtx_minor (i : Nat) (hi : i < P.ctors.length) :
    ∃ h : P.ctors.length - i < (P.recBinders ++ [P.former]).reverse.length,
      (P.recBinders ++ [P.former]).reverse[P.ctors.length - i] = minorType i (P.ctors[i]).1 (P.ctors[i]).2 := by
  refine ⟨by simp [recBinders_length]; omega, ?_⟩
  rw [List.getElem_reverse]
  simp only [List.length_append, recBinders_length, List.length_singleton]
  have e : P.ctors.length + 1 + 1 - 1 - (P.ctors.length - i) = i + 1 := by omega
  simp only [e]
  rw [List.getElem_append_left (by simp [recBinders_length]; omega)]
  simp [PropBlock.recBinders, PropBlock.minors]

end RecCtx

section Tel
variable (P : PropBlock) (A : MTerm) (hI : tr L.K.V (cs L T L.noPoly) none P.former = some (trunc L.K.V A))
  (typings' : Typings L)

theorem getElem_reverse_append_right {pre rest : List VExpr} {m idx : Nat} (e : idx = pre.length + m)
    (h : idx < (pre.reverse ++ rest).length) (h' : m < rest.length) : (pre.reverse ++ rest)[idx] = rest[m] := by
  subst e
  rw [List.getElem_append_right (by simp)]
  simp

/-- Over the remaining fields of constructor `i`, below the fields already
bound, the motive holds at `false`. -/
theorem telHolds_ok (i : Nat) (hi : i < P.ctors.length) (c : Lean.Name) (fields : List VExpr)
    (hcf : P.ctors[i] = (c, fields))
    (hc : tr L.K.V (cs L T L.noPoly) none (.const c []) = some (falsity L.K.V))
    (hΔ0 : ∀ B ∈ (P.recBinders ++ [P.former]).reverse, L.Pushes T B)
    (hfp : ∀ F ∈ fields, L.Pushes T F)
    (hcl : ∀ l (hl : l < fields.length), (fields[l]).ClosedN l) :
    ∀ (tel pre : List VExpr), fields = pre ++ tel →
    ∀ (Δ : List VExpr), Δ = pre.reverse ++ (P.recBinders ++ [P.former]).reverse →
    ∀ j, j = P.ctors.length + 1 + pre.length → ∀ k, k = pre.length →
    ∀ d hd, ∃ r, telHolds L T M P A hI typings' i c Δ d hd j k tel = .ok r
  | [], pre, e, Δ, hΔ, j, hj, k, hk, d, hd => by
    subst hΔ hj hk
    simp only [List.append_nil] at e
    have hp : ∀ B ∈ pre.reverse ++ (P.recBinders ++ [P.former]).reverse, L.Pushes T B := by
      intro B hB
      rcases List.mem_append.mp hB with hB | hB
      · exact hfp B (e ▸ List.mem_reverse.mp hB)
      · exact hΔ0 B hB
    have hcl' : ∀ l (hl : l < pre.length), (pre[l]).ClosedN l := fun l hl => by
      have := hcl l (by rw [e]; exact hl)
      simpa [e] using this
    obtain ⟨_, hmaj⟩ := recCtx_major P
    obtain ⟨_, hmot⟩ := recCtx_motive P
    obtain ⟨_, hmin⟩ := recCtx_minor P i hi
    rw [hcf] at hmin
    obtain ⟨h1, el⟩ := leaf_ok L T M P A hI typings' (pre.reverse ++ (P.recBinders ++ [P.former]).reverse) d hd i
      c pre (P.ctors.length + 1 + pre.length) hp hcl'
      (fun l hl => ⟨by simp; omega, by
        rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
        congr 1; omega⟩)
      (by omega)
      ⟨by simp [recBinders_length]; omega, by
        rw [getElem_reverse_append_right (m := P.ctors.length - i) (by omega) _ (by omega), hmin, e]⟩
      ⟨by simp [recBinders_length]; omega, by
        rw [getElem_reverse_append_right (m := P.ctors.length + 1) (by omega) _ (by omega), hmot]⟩
      ⟨by simp [recBinders_length], by
        rw [getElem_reverse_append_right (m := 0) (by omega) _ (by omega), hmaj]⟩
      hc
    simp only [telHolds, el, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  | B :: Bs, pre, e, Δ, hΔ, j, hj, k, hk, d, hd => by
    have hB : L.Pushes T B := hfp B (by rw [e]; simp)
    have hBt : (tr L.K.V (cs L T L.noPoly) none B).isSome := L.tr_isSome T B hB
    obtain ⟨r, er⟩ := telHolds_ok i hi c fields hcf hc hΔ0 hfp hcl Bs (pre ++ [B]) (by rw [e]; simp) (B :: Δ)
      (by rw [hΔ]; simp) (j+1) (by rw [hj]; simp; omega) (k+1) (by rw [hk]; simp)
      ((tr L.K.V (cs L T L.noPoly) none B).get hBt :: d) (by
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hBt
        simp [trCtx, ha, hd])
    simp only [telHolds, trEqM_eq L T _ hBt, bind, Except.bind, pure, Except.pure, er]
    exact ⟨_, rfl⟩

/-- Over the sum of the telescopes of the constructors from `i` on, the motive
holds at `false`. -/
theorem sumHolds_ok
    (hc : ∀ i (hi : i < P.ctors.length), tr L.K.V (cs L T L.noPoly) none (.const (P.ctors[i]).1 []) = some (falsity L.K.V))
    (hΔ0 : ∀ B ∈ (P.recBinders ++ [P.former]).reverse, L.Pushes T B)
    (hfp : ∀ i (hi : i < P.ctors.length), ∀ F ∈ (P.ctors[i]).2, L.Pushes T F)
    (hcl : ∀ i (hi : i < P.ctors.length), ∀ l (hl : l < (P.ctors[i]).2.length), ((P.ctors[i]).2[l]).ClosedN l)
    (d : List MTerm) (hd : trCtx L.K.V (cs L T L.noPoly) none (P.recBinders ++ [P.former]).reverse = some d) :
    ∀ (rest : List (Lean.Name × List VExpr)) (i : Nat), rest = P.ctors.drop i →
    ∃ r, sumHolds L T M P A hI typings' (P.recBinders ++ [P.former]).reverse d hd (P.ctors.length + 1) i rest = .ok r
  | [], _, _ => ⟨_, rfl⟩
  | (c, fields) :: rest, i, e => by
    have hi : i < P.ctors.length := by
      have := congrArg List.length e
      simp at this
      omega
    have hci : P.ctors[i] = (c, fields) := by
      have := congrArg List.head? e
      simp [List.head?_drop] at this
      obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp this.symm
      exact h
    have hci1 : (P.ctors[i]).1 = c := by rw [hci]
    have hci2 : (P.ctors[i]).2 = fields := by rw [hci]
    obtain ⟨r1, e1⟩ := telHolds_ok L T M P A hI typings' i hi c fields hci (hci1 ▸ hc i hi) hΔ0
      (hci2 ▸ hfp i hi) (fun l hl => by
        have := hcl i hi l (by rw [hci2]; exact hl)
        simpa [hci2] using this)
      fields [] (by simp) _ (by simp) (P.ctors.length + 1) (by simp) 0 (by simp) d hd
    obtain ⟨r2, e2⟩ := sumHolds_ok hc hΔ0 hfp hcl d hd rest (i+1) (by
      rw [← List.drop_drop]
      rw [← e]
      rfl)
    simp only [sumHolds, e1, e2, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩

end Tel

section Typings
variable (P : PropBlock) (A : MTerm) (hI : tr L.K.V (cs L T L.noPoly) none P.former = some (trunc L.K.V A))
  (hA : sumTerm L T (P.ctors.map (·.2)) = some A) (typings' : Typings L)

/-- The typing of a constructor whose fields translate and are closed at their
depths is produced. -/
theorem ctorTyping_ok (i : Nat) (fields : List VExpr) (hi : (P.ctors.map (·.2))[i]? = some fields)
    (hp : ∀ F ∈ fields, L.Pushes T F) (hcl : ∀ l (hl : l < fields.length), (fields[l]).ClosedN l) :
    ∃ r, ctorTyping L T M P A hI hA i fields hi = .ok r := by
  have hfix : fields = mapTel (fun m e => e.liftN fields.length m) 0 fields :=
    (mapTel_liftN_closed fields.length 0 fields (fun l hl => by simpa using hcl l hl)).symm
  obtain ⟨r, er⟩ := underPis_ok L T M [] [] rfl fields P.former (ctorWitness L T M P A hI hA i fields hi) hp
    (fun Δ d hd e => by
      subst e
      have hpΔ : ∀ B ∈ fields.reverse ++ [], L.Pushes T B := fun B hB => hp B (by simpa using hB)
      have hctx : ∀ l (hl : l < fields.length), ∃ h : fields.length - 1 - l < (fields.reverse ++ []).length,
          (fields.reverse ++ [])[fields.length - 1 - l] = fields[l] := fun l hl =>
        ⟨by simp; omega, by simp [List.getElem_reverse]; congr 1; omega⟩
      have key : ∀ tel', tel' = mapTel (fun m e => e.liftN fields.length m) 0 fields →
          ∃ r, tuple L T M (fields.reverse ++ []) d hd ((List.range fields.length).reverse) tel' = .ok r := by
        intro tel' e
        subst e
        exact tuple_ok L T M _ d hd hpΔ fields hctx hp
      obtain ⟨⟨v, tt, htel, hv⟩, et⟩ := key fields hfix
      obtain ⟨⟨w, hw⟩, ei⟩ := inject_ok L T M (P.ctors.map (·.2)) i A hA tt (by simp [hi, htel]) hv
      simp only [ctorWitness, et, ei, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩)
  simp only [ctorTyping, er, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- The typing of the recursor is produced. -/
theorem recTyping_ok
    (hc : ∀ i (hi : i < P.ctors.length), tr L.K.V (cs L T L.noPoly) none (.const (P.ctors[i]).1 []) = some (falsity L.K.V))
    (hΔ0 : ∀ B ∈ (P.recBinders ++ [P.former]).reverse, L.Pushes T B)
    (hfp : ∀ i (hi : i < P.ctors.length), ∀ F ∈ (P.ctors[i]).2, L.Pushes T F)
    (hcl : ∀ i (hi : i < P.ctors.length), ∀ l (hl : l < (P.ctors[i]).2.length), ((P.ctors[i]).2[l]).ClosedN l) :
    ∃ r, recTyping L T M P A hI hA typings' = .ok r := by
  obtain ⟨r, er⟩ := underPis_ok L T M [] [] rfl (P.recBinders ++ [P.former])
    (.app (.bvar (P.ctors.length + 1)) (.bvar 0)) (recBody L T M P A hI hA typings')
    (fun B hB => hΔ0 B (List.mem_reverse.mpr hB))
    (fun Δ d hd e => by
      subst e
      obtain ⟨⟨_, hIT, hmaj⟩, ev⟩ := varAt_ok L T _ d hd 0 (by simp) (fun B hB => hΔ0 B (by simpa using hB))
        P.former (by simp [PropBlock.former, VExpr.liftN])
      have hd' : trCtx L.K.V (cs L T L.noPoly) none (P.recBinders ++ [P.former]).reverse = some d := by simpa using hd
      obtain ⟨⟨S, hS, hq⟩, es⟩ := sumHolds_ok L T M P A hI typings' hc hΔ0 hfp hcl d hd' P.ctors 0 (by simp)
      have es' : ∃ r, sumHolds L T M P A hI typings' ((P.recBinders ++ [P.former]).reverse ++ []) d hd
          (P.ctors.length + 1) 0 P.ctors = .ok r := by
        simp only [List.append_nil]
        exact ⟨_, es⟩
      obtain ⟨r2, es2⟩ := es'
      simp only [recBody, ev, es2, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩)
  simp only [recTyping, er, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

end Typings

section Iota
variable (typings' : Typings L) (types : Lean.Name → Option VExpr)

/-- A constant with a type and a typing of the same terms is typed by its type. -/
theorem spine_const_ok (Γ : List VExpr) (g : List MTerm) (hg : trCtx L.K.V (cs L T L.noPoly) none Γ = some g)
    (c : Lean.Name) (ty : VExpr) (cv tv : MTerm) (p : L.Truth (mem L.K.V cv tv))
    (hty : types c = some ty) (hc : tr L.K.V (cs L T L.noPoly) none (.const c []) = some cv)
    (htv : tr L.K.V (cs L T L.noPoly) none ty = some tv) (htyp : typings' c = some ⟨cv, tv, p⟩) :
    ∃ r, spine L T typings' types Γ g hg (.const c []) = .ok r ∧ r.1 = ty := by
  have hcs : (tr L.K.V (cs L T L.noPoly) none (.const c [])).isSome := by rw [hc]; rfl
  have htys : (tr L.K.V (cs L T L.noPoly) none ty).isSome := by rw [htv]; rfl
  have e1 : (tr L.K.V (cs L T L.noPoly) none (.const c [])).get hcs = cv := by simp [hc]
  have e2 : (tr L.K.V (cs L T L.noPoly) none ty).get htys = tv := by simp [htv]
  simp only [spine, hty, trEqM_eq L T _ hcs, citedFull, htyp, trEq_eq L T _ _ htys, e1, e2, and_self, dite_true,
    bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl, rfl⟩

theorem typeOf_recursor (P : PropBlock) (h : P.recursor ≠ P.name) : P.typeOf P.recursor = some P.recType := by
  simp [PropBlock.typeOf, h]

theorem typeOf_ctor (P : PropBlock) (i : Nat) (hi : i < P.ctors.length) (c : Lean.Name) (fields : List VExpr)
    (hcf : P.ctors[i] = (c, fields)) (h1 : c ≠ P.name) (h2 : c ≠ P.recursor) (hnd : (P.ctors.map (·.1)).Nodup) :
    P.typeOf c = some (P.ctorType fields) := by
  simp only [PropBlock.typeOf, h1, h2, ite_false]
  have hfind : P.ctors.find? (·.1 == c) = some (c, fields) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, i, hi, hcf, fun j hj => ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    intro hjc
    have hj' : j < P.ctors.length := by omega
    have e : (P.ctors.map (·.1))[j]'(by simpa using hj') = (P.ctors.map (·.1))[i]'(by simpa using hi) := by
      simp [List.getElem_map, hjc, hcf]
    rw [hnd.getElem_inj_iff] at e
    omega
  rw [hfind]
  rfl

theorem piTel_append (as bs : List VExpr) (b : VExpr) : piTel (as ++ bs) b = piTel as (piTel bs b) := by
  simp [piTel, List.foldr_append]

theorem pushes_applyVars {f : VExpr} (hf : L.Pushes T f) : (n k : Nat) → L.Pushes T (applyVars f n k)
  | 0, _ => hf
  | n+1, k => ⟨pushes_applyVars hf n (k+1), trivial⟩

/-- Below the binders of the computation rule of constructor `i`, both sides
are typed by the motive at the constructor applied to the fields, a
proposition: their equation is produced. -/
theorem iotaBody_ok (P : PropBlock) (i : Nat) (hi : i < P.ctors.length) (c : Lean.Name) (fields : List VExpr)
    (hcf : P.ctors[i] = (c, fields))
    (hrecT : P.typeOf P.recursor = some P.recType) (hcT : P.typeOf c = some (P.ctorType fields))
    (hrecC : P.recType.ClosedN 0) (hctorC : (P.ctorType fields).ClosedN 0)
    (hcl : ∀ l (hl : l < fields.length), (fields[l]).ClosedN l)
    (hrecv : tr L.K.V (cs L T L.noPoly) none (.const P.recursor []) = some (falsity L.K.V))
    (hcv : tr L.K.V (cs L T L.noPoly) none (.const c []) = some (falsity L.K.V))
    (recT ctorT : MTerm) (hrecT' : tr L.K.V (cs L T L.noPoly) none P.recType = some recT)
    (hctorT' : tr L.K.V (cs L T L.noPoly) none (P.ctorType fields) = some ctorT)
    (precT : L.Truth (mem L.K.V (falsity L.K.V) recT)) (pctorT : L.Truth (mem L.K.V (falsity L.K.V) ctorT))
    (htypRec : typings' P.recursor = some ⟨falsity L.K.V, recT, precT⟩)
    (htypC : typings' c = some ⟨falsity L.K.V, ctorT, pctorT⟩)
    (hpRec : ∀ B ∈ P.recBinders, L.Pushes T B) (hpF : ∀ F ∈ fields, L.Pushes T F)
    (hpI : L.Pushes T P.former) (hpc : L.Pushes T (.const c []))
    (Δ : List VExpr) (hΔeq : Δ = fields.reverse ++ P.recBinders.reverse)
    (d : List MTerm) (hd : trCtx L.K.V (cs L T L.noPoly) none Δ = some d) :
    ∃ r, iotaBody L T P typings' i c fields Δ d hd = .ok r := by
  have hlenR : P.recBinders.length = P.ctors.length + 1 := recBinders_length P
  have hlenΔ : Δ.length = fields.length + (P.ctors.length + 1) := by rw [hΔeq]; simp [hlenR]
  have hp : ∀ B ∈ Δ, L.Pushes T B := by
    intro B hB
    rw [hΔeq] at hB
    rcases List.mem_append.mp hB with hB | hB
    · exact hpF B (List.mem_reverse.mp hB)
    · exact hpRec B (List.mem_reverse.mp hB)
  -- the variables of the fields, of the recursor's binders, of the minor and of the motive
  have hfields : ∀ l (hl : l < fields.length), ∃ h : 0 + fields.length - 1 - l < Δ.length, Δ[0 + fields.length - 1 - l] = fields[l] := fun l hl =>
    ⟨by omega, by
      simp only [hΔeq]
      rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
      congr 1; omega⟩
  have hrecb : ∀ l (hl : l < P.recBinders.length),
      ∃ h : fields.length + P.recBinders.length - 1 - l < Δ.length, Δ[fields.length + P.recBinders.length - 1 - l] = P.recBinders[l] :=
    fun l hl => ⟨by omega, by
      simp only [hΔeq]
      rw [List.getElem_append_right (by simp; omega), List.getElem_reverse]
      congr 1; simp; omega⟩
  have hminorIdx : ∃ h : fields.length + (P.ctors.length - 1 - i) < Δ.length, Δ[fields.length + (P.ctors.length - 1 - i)] = minorType i c fields := by
    obtain ⟨h, e⟩ := hrecb (i+1) (by omega)
    refine ⟨by omega, ?_⟩
    have : P.recBinders[i+1]'(by omega) = minorType i c fields := by
      simp [PropBlock.recBinders, PropBlock.minors, hcf]
    rw [← this, ← e]
    congr 1; omega
  have hmotiveIdx : ∃ h : P.ctors.length + fields.length < Δ.length, Δ[P.ctors.length + fields.length] = P.motiveType := by
    obtain ⟨h, e⟩ := hrecb 0 (by omega)
    refine ⟨by omega, ?_⟩
    have : P.recBinders[0]'(by omega) = P.motiveType := by simp [PropBlock.recBinders]
    rw [← this, ← e]
    congr 1; omega
  -- the constructor applied to the fields is a member of the proposition
  obtain ⟨⟨majT, majTm, hmaj, fmaj⟩, emaj, tmaj⟩ := spine_applyVars L T typings' P.typeOf Δ d hd fields P.former 0
    (.const c []) hfields hp hpF hpI (by
      obtain ⟨r, er, et⟩ := spine_const_ok L T typings' P.typeOf Δ d hd c _ _ _ pctorT hcT hcv hctorT' htypC
      exact ⟨r, er, by rw [et, Nat.add_zero]; exact (hctorC.liftN_eq (Nat.zero_le _)).symm⟩)
  -- the recursor applied to the motive and the minor premises
  have hbody0 : L.Pushes T (VExpr.app (.bvar (P.ctors.length + 1)) (.bvar 0)) := ⟨trivial, trivial⟩
  obtain ⟨⟨rT, rTm, hrT, frT⟩, erT, trT⟩ := spine_applyVars L T typings' P.typeOf Δ d hd P.recBinders
    (.forallE P.former (.app (.bvar (P.ctors.length + 1)) (.bvar 0))) fields.length (.const P.recursor []) hrecb hp hpRec ⟨hpI, hbody0⟩ (by
      obtain ⟨r, er, et⟩ := spine_const_ok L T typings' P.typeOf Δ d hd P.recursor _ _ _ precT hrecT hrecv hrecT'
        htypRec
      refine ⟨r, er, ?_⟩
      have e : piTel P.recBinders (.forallE P.former (.app (.bvar (P.ctors.length + 1)) (.bvar 0))) = P.recType := by
        simp [PropBlock.recType, piTel]
      rw [et, e, hrecC.liftN_eq (Nat.zero_le _)])
  have hmajP : L.Pushes T (applyVars (.const c []) fields.length 0) := pushes_applyVars L T hpc fields.length 0
  obtain ⟨⟨tyL, lT, hlT, fl⟩, el, tyLe⟩ := spine_app L T typings' P.typeOf Δ d hd _ _ (P.former.liftN fields.length 0)
    ((VExpr.app (.bvar (P.ctors.length + 1)) (.bvar 0)).liftN fields.length 1)
    ⟨_, erT, by rw [trT]; rfl⟩ ⟨_, emaj, by rw [tmaj]; rfl⟩ hmajP (L.pushes_liftN T _ _ _ hbody0)
  have htyL : tyL = .app (.bvar (P.ctors.length + fields.length)) (applyVars (.const c []) fields.length 0) := by
    simp only at tyLe
    rw [tyLe]
    simp only [VExpr.liftN, VExpr.inst, VExpr.instVar, liftVar_le (show 1 ≤ P.ctors.length + 1 by omega), liftVar_lt Nat.one_pos]
    simp only [show ¬ (fields.length + (P.ctors.length + 1) < 0) from by omega, ite_false, show fields.length + (P.ctors.length + 1) ≠ 0 from by omega,
      VExpr.liftN_zero]
    congr 2
    omega
  -- the minor premise applied to the fields
  obtain ⟨hm, hΔm⟩ := hminorIdx
  have hminP : L.Pushes T (minorType i c fields) := hΔm ▸ hp _ (List.getElem_mem hm)
  have hbodyi : L.Pushes T (.app (.bvar (fields.length + i)) (applyVars (.const c []) fields.length 0)) := by
    have := hminP
    simp only [minorType] at this
    exact (pushes_piTel_inv L T this).2
  have hfix : mapTel (fun l e => e.liftN (fields.length + (P.ctors.length - 1 - i) + 1) l) 0 fields = fields :=
    mapTel_liftN_closed _ 0 fields (fun l hl => by simpa using hcl l hl)
  have hfix' : mapTel (fun l e => e.liftN fields.length l) 0 fields = fields :=
    mapTel_liftN_closed _ 0 fields (fun l hl => by simpa using hcl l hl)
  obtain ⟨⟨tyR, rTm, hrTm, fr⟩, er, tyRe⟩ := spine_applyVars L T typings' P.typeOf Δ d hd fields
    ((VExpr.app (.bvar (fields.length + i)) (applyVars (.const c []) fields.length 0)).liftN (P.ctors.length - i) fields.length) 0
    (.bvar (fields.length + (P.ctors.length - 1 - i))) hfields hp hpF (L.pushes_liftN T _ _ _ hbodyi) (by
      obtain ⟨r, er, et⟩ := spine_bvar L T typings' P.typeOf Δ d hd _ hm hp
      refine ⟨r, er, ?_⟩
      rw [et, hΔm]
      simp only [minorType, Nat.add_zero]
      rw [liftN_piTel, liftN_piTel, hfix, hfix', Nat.zero_add, VExpr.liftN'_liftN' (Nat.le_refl _) (by omega)]
      congr 2
      omega)
  have htyR : tyR = .app (.bvar (P.ctors.length + fields.length)) (applyVars (.const c []) fields.length 0) := by
    simp only at tyRe
    rw [tyRe]
    simp only [VExpr.liftN_zero, VExpr.liftN, liftVar_le (show fields.length ≤ fields.length + i by omega),
      liftN_applyVars c _ fields.length 0 fields.length (by omega)]
    congr 2
    omega
  -- the motive at the constructor applied to the fields is a proposition
  obtain ⟨hmo, hΔmo⟩ := hmotiveIdx
  obtain ⟨⟨tyP, pTm, hpTm, fp⟩, ep, tyPe⟩ := spine_app L T typings' P.typeOf Δ d hd (.bvar (P.ctors.length + fields.length))
    (applyVars (.const c []) fields.length 0) P.former (.sort .zero)
    (by
      obtain ⟨r, er, et⟩ := spine_bvar L T typings' P.typeOf Δ d hd _ hmo hp
      refine ⟨r, er, ?_⟩
      rw [et, hΔmo, (motiveType_closed P).liftN_eq (Nat.zero_le _)]
      rfl)
    ⟨_, emaj, tmaj⟩ hmajP (show L.Pushes T (.sort .zero) from ⟨0, rfl, .inl rfl⟩)
  have hL : P.ruleLhsBody c fields = .app (applyVars (.const P.recursor []) P.recBinders.length fields.length)
      (applyVars (.const c []) fields.length 0) := by
    simp [PropBlock.ruleLhsBody, recBinders_length]
  obtain ⟨⟨tyL', lT', hlT', fl'⟩, el', etl⟩ : ∃ r, spine L T typings' P.typeOf Δ d hd (P.ruleLhsBody c fields) = .ok r ∧
      r.1 = .app (.bvar (P.ctors.length + fields.length)) (applyVars (.const c []) fields.length 0) := by
    rw [hL]; exact ⟨_, el, htyL⟩
  have er' : spine L T typings' P.typeOf Δ d hd (P.ruleRhsBody i fields) = .ok ⟨tyR, rTm, hrTm, fr⟩ := er
  have htyP : tyP = .sort .zero := by simp only at tyPe; rw [tyPe]; rfl
  simp only at etl
  subst etl htyR htyP
  simp only [iotaBody]
  rw [el', er']
  simp only [dite_true, ep, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- The computation rule of constructor `i` is produced. -/
theorem iota_ok (P : PropBlock) (i : Nat) (hi : i < P.ctors.length) (c : Lean.Name) (fields : List VExpr)
    (hcf : P.ctors[i] = (c, fields))
    (hrecT : P.typeOf P.recursor = some P.recType) (hcT : P.typeOf c = some (P.ctorType fields))
    (hrecC : P.recType.ClosedN 0) (hctorC : (P.ctorType fields).ClosedN 0)
    (hcl : ∀ l (hl : l < fields.length), (fields[l]).ClosedN l)
    (hrecv : tr L.K.V (cs L T L.noPoly) none (.const P.recursor []) = some (falsity L.K.V))
    (hcv : tr L.K.V (cs L T L.noPoly) none (.const c []) = some (falsity L.K.V))
    (recT ctorT : MTerm) (hrecT' : tr L.K.V (cs L T L.noPoly) none P.recType = some recT)
    (hctorT' : tr L.K.V (cs L T L.noPoly) none (P.ctorType fields) = some ctorT)
    (precT : L.Truth (mem L.K.V (falsity L.K.V) recT)) (pctorT : L.Truth (mem L.K.V (falsity L.K.V) ctorT))
    (htypRec : typings' P.recursor = some ⟨falsity L.K.V, recT, precT⟩)
    (htypC : typings' c = some ⟨falsity L.K.V, ctorT, pctorT⟩)
    (hpRec : ∀ B ∈ P.recBinders, L.Pushes T B) (hpF : ∀ F ∈ fields, L.Pushes T F)
    (hpI : L.Pushes T P.former) (hpc : L.Pushes T (.const c [])) :
    ∃ r, iota L T P typings' i c fields = .ok r := by
  obtain ⟨r, er⟩ := underLams_ok L T [] [] rfl (P.ruleBinders fields) (P.ruleLhsBody c fields) (P.ruleRhsBody i fields)
    (iotaBody L T P typings' i c fields)
    (fun B hB => by
      rcases List.mem_append.mp hB with hB | hB
      · exact hpRec B hB
      · exact hpF B hB)
    (fun Δ d hd e => iotaBody_ok L T typings' P i hi c fields hcf hrecT hcT hrecC hctorC hcl hrecv hcv recT ctorT
      hrecT' hctorT' precT pctorT htypRec htypC hpRec hpF hpI hpc Δ (by rw [e]; simp [PropBlock.ruleBinders]) d hd)
  simp only [iota, er, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

end Iota

section Tables

/-- The translation of an expression reads the table only at the constants the
expression mentions. -/
theorem tr_congr (V : Templates.Vocab) {cs cs' : Consts} : (e : VExpr) → (ρ : Option LevelEnv) →
    (∀ n, mentions n e = true → cs'.mono n = cs.mono n ∧ cs'.poly n = cs.poly n) →
    tr V cs' ρ e = tr V cs ρ e
  | .bvar _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const c [], _, h => by simpa [tr] using (h c (by simp [mentions])).1
  | .const c (_ :: _), _, h => by simp [tr, (h c (by simp [mentions])).2]
  | .app f a, ρ, h => by
    simp only [tr, tr_congr V f ρ (fun n hn => h n (by simp [mentions, hn])),
      tr_congr V a ρ (fun n hn => h n (by simp [mentions, hn]))]
  | .lam A b, ρ, h => by
    simp only [tr, tr_congr V A ρ (fun n hn => h n (by simp [mentions, hn])),
      tr_congr V b (LevelEnv.under ρ) (fun n hn => h n (by simp [mentions, hn]))]
  | .forallE A b, ρ, h => by
    simp only [tr, tr_congr V A ρ (fun n hn => h n (by simp [mentions, hn])),
      tr_congr V b (LevelEnv.under ρ) (fun n hn => h n (by simp [mentions, hn]))]

variable {T' : Lean.Name → Option (Library.Const base L.K.V)}

/-- Pushes reads the table only at the constants the expression mentions. -/
theorem pushes_congr : (e : VExpr) → (∀ n, mentions n e = true → T' n = T n) → L.Pushes T e → L.Pushes T' e
  | .bvar _, _, h => h
  | .sort _, _, h => h
  | .const c [], hT, h => by
    simp only [Library.Pushes] at h ⊢
    rw [hT c (by simp [mentions])]
    exact h
  | .const _ (_ :: _), _, h => h.elim
  | .app f a, hT, ⟨hf, ha⟩ =>
    ⟨pushes_congr f (fun n hn => hT n (by simp [mentions, hn])) hf,
      pushes_congr a (fun n hn => hT n (by simp [mentions, hn])) ha⟩
  | .lam A b, hT, ⟨hA, hb⟩ =>
    ⟨pushes_congr A (fun n hn => hT n (by simp [mentions, hn])) hA,
      pushes_congr b (fun n hn => hT n (by simp [mentions, hn])) hb⟩
  | .forallE A b, hT, ⟨hA, hb⟩ =>
    ⟨pushes_congr A (fun n hn => hT n (by simp [mentions, hn])) hA,
      pushes_congr b (fun n hn => hT n (by simp [mentions, hn])) hb⟩

theorem telTerm_congr : (tel : List VExpr) → (∀ F ∈ tel, ∀ n, mentions n F = true → T' n = T n) →
    telTerm L T' tel = telTerm L T tel
  | [], _ => rfl
  | A :: As, h => by
    have e1 : tr L.K.V (cs L T' L.noPoly) none A = tr L.K.V (cs L T L.noPoly) none A := tr_congr L.K.V A none
      (fun n hn => by simp [h A List.mem_cons_self n hn])
    simp only [telTerm, telTerm_congr As (fun F hF => h F (List.mem_cons_of_mem _ hF))]
    rw [e1]

theorem sumTerm_congr : (tels : List (List VExpr)) → (∀ tel ∈ tels, ∀ F ∈ tel, ∀ n, mentions n F = true → T' n = T n) →
    sumTerm L T' tels = sumTerm L T tels
  | [], _ => rfl
  | tel :: rest, h => by
    simp only [sumTerm, telTerm_congr L T tel (h tel List.mem_cons_self),
      sumTerm_congr rest (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem telTerm_isSome : (tel : List VExpr) → (∀ F ∈ tel, L.Pushes T F) → (telTerm L T tel).isSome
  | [], _ => rfl
  | A :: As, h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (L.tr_isSome T A (h A List.mem_cons_self))
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (telTerm_isSome As (fun F hF => h F (List.mem_cons_of_mem _ hF)))
    simp [telTerm, cs, ha, ht]

theorem sumTerm_isSome : (tels : List (List VExpr)) → (∀ tel ∈ tels, ∀ F ∈ tel, L.Pushes T F) →
    (sumTerm L T tels).isSome
  | [], _ => rfl
  | tel :: rest, h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (telTerm_isSome L T tel (h tel List.mem_cons_self))
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (sumTerm_isSome rest (fun t ht => h t (List.mem_cons_of_mem _ ht)))
    simp [sumTerm, ha, hr]

end Tables

section Whole
variable (P : PropBlock) (A : MTerm) (hI : tr L.K.V (cs L T L.noPoly) none P.former = some (trunc L.K.V A))
  (hA : sumTerm L T (P.ctors.map (·.2)) = some A)

/-- An entry is the typing of a constructor with these fields: the constructor
denotes `false`, a member of the translation of its type. -/
def CtorEntry (e : Lean.Name × Typing L) (cf : Lean.Name × List VExpr) : Prop :=
  e.1 = cf.1 ∧ ∃ (tT : MTerm) (p : L.Truth (mem L.K.V (falsity L.K.V) tT)),
    e.2 = ⟨_, tT, p⟩ ∧ tr L.K.V (cs L T L.noPoly) none (P.ctorType cf.2) = some tT

/-- The typings of the constructors are produced, one per constructor, in order. -/
theorem ctorTypings_ok (hp : ∀ cf ∈ P.ctors, ∀ F ∈ cf.2, L.Pushes T F)
    (hcl : ∀ cf ∈ P.ctors, ∀ l (hl : l < cf.2.length), (cf.2[l]).ClosedN l) :
    ∀ (rest : List (Lean.Name × List VExpr)) (j : Nat) (h : rest = P.ctors.drop j),
      ∃ r, ctorTypings L T M P A hI hA j rest h = .ok r ∧
        List.Forall₂ (CtorEntry L T P) r rest
  | [], _, _ => ⟨[], rfl, .nil⟩
  | (c, fields) :: rest, j, h => by
    obtain ⟨hj, e, hrest⟩ := drop_cons_getElem h
    have hmem : (c, fields) ∈ P.ctors := e ▸ List.getElem_mem hj
    have hi : (P.ctors.map (·.2))[j]? = some fields := by simp [hj, e]
    obtain ⟨⟨tT, htT, p⟩, ec⟩ := ctorTyping_ok L T M P A hI hA j fields hi (hp _ hmem) (hcl _ hmem)
    obtain ⟨more, em, hm⟩ := ctorTypings_ok hp hcl rest (j+1) hrest
    refine ⟨(c, ⟨_, tT, p⟩) :: more, ?_, .cons ⟨rfl, tT, p, rfl, htT⟩ hm⟩
    simp only [ctorTypings, ec, em, bind, Except.bind, pure, Except.pure]

theorem aligned_names {β γ : Type} {R : (Lean.Name × β) → (Lean.Name × γ) → Prop}
    (hR : ∀ e cf, R e cf → e.1 = cf.1) {es : List (Lean.Name × β)} {cfs : List (Lean.Name × γ)}
    (h : List.Forall₂ R es cfs) : ∀ k (h1 : k < es.length) (h2 : k < cfs.length), es[k].1 = cfs[k].1 := by
  intro k h1 h2
  have := (List.forall₂_iff_get.mp h).2 k h1 h2
  simpa using hR _ _ this

/-- In entries aligned with named items whose names do not repeat, the entry of
the `i`-th name is found at `i`. -/
theorem find?_aligned {β γ : Type} {R : (Lean.Name × β) → (Lean.Name × γ) → Prop}
    (hR : ∀ e cf, R e cf → e.1 = cf.1) {es : List (Lean.Name × β)} {cfs : List (Lean.Name × γ)}
    (h : List.Forall₂ R es cfs) (hnd : (cfs.map (·.1)).Nodup) (i : Nat) (hi : i < cfs.length) :
    ∃ hi' : i < es.length, es.find? (·.1 == cfs[i].1) = some es[i] := by
  have hlen : es.length = cfs.length := h.length_eq
  have hn := aligned_names hR h
  refine ⟨by omega, ?_⟩
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp [hn i (by omega) hi], i, by omega, rfl, fun j hj => ?_⟩
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
  intro hjc
  rw [hn j (by omega) (by omega)] at hjc
  have e : (cfs.map (·.1))[j]'(by simp; omega) = (cfs.map (·.1))[i]'(by simpa using hi) := by
    simp [List.getElem_map, hjc]
  rw [hnd.getElem_inj_iff] at e
  omega

theorem aligned_map {β γ : Type} {R : (Lean.Name × β) → (Lean.Name × γ) → Prop}
    (hR : ∀ e cf, R e cf → e.1 = cf.1) {es : List (Lean.Name × β)} {cfs : List (Lean.Name × γ)}
    (h : List.Forall₂ R es cfs) : es.map (·.1) = cfs.map (·.1) := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [hR _ _ hab, ih]

/-- No entry aligned with items of other names has this name. -/
theorem find?_aligned_none {β γ : Type} {R : (Lean.Name × β) → (Lean.Name × γ) → Prop}
    (hR : ∀ e cf, R e cf → e.1 = cf.1) {es : List (Lean.Name × β)} {cfs : List (Lean.Name × γ)}
    (h : List.Forall₂ R es cfs) (n : Lean.Name) (hn : n ∉ cfs.map (·.1)) : es.find? (·.1 == n) = none := by
  have hlen : es.length = cfs.length := h.length_eq
  rw [List.find?_eq_none]
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  simp only [beq_iff_eq]
  intro hen
  rw [aligned_names hR h k hk (by omega)] at hen
  exact hn (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), hen⟩)

/-- The computation rules of the constructors from `j` on are produced, when each is. -/
theorem iotaTruths_ok (P : PropBlock) (typings' : Typings L)
    (h : ∀ j (hj : j < P.ctors.length) c fields, P.ctors[j] = (c, fields) →
      ∃ r, iota L T P typings' j c fields = .ok r) :
    ∀ (rest : List (Lean.Name × List VExpr)) (j : Nat) (hr : rest = P.ctors.drop j),
      ∃ r, iotaTruths L T P typings' j rest hr = .ok r ∧ r.map (·.1) = rest.map (·.1)
  | [], _, _ => ⟨[], rfl, rfl⟩
  | (c, fields) :: rest, j, hr => by
    obtain ⟨hj, e, hrest⟩ := drop_cons_getElem hr
    obtain ⟨⟨l, hl, r, hr', p⟩, ei⟩ := h j hj c fields e
    obtain ⟨more, em, hm⟩ := iotaTruths_ok P typings' h rest (j+1) hrest
    refine ⟨(c, ⟨_, p⟩) :: more, ?_, by simp [hm]⟩
    simp only [iotaTruths, ei, em, bind, Except.bind, pure, Except.pure]

end Whole

section Extend
variable (P : PropBlock) (fc pc : Library.Const base L.K.V)

theorem extend_former : extend L T P fc pc P.name = some fc := by
  unfold extend
  rw [ite_eq_left rfl]

theorem extend_proof {n : Lean.Name} (h1 : n ≠ P.name) (h2 : n ∈ P.recursor :: P.ctors.map (·.1)) :
    extend L T P fc pc n = some pc := by
  unfold extend
  rw [ite_eq_right h1, ite_eq_left h2]

theorem extend_other {n : Lean.Name} (h1 : n ≠ P.name) (h2 : n ∉ P.recursor :: P.ctors.map (·.1)) :
    extend L T P fc pc n = T n := by
  unfold extend
  rw [ite_eq_right h1, ite_eq_right h2]

/-- A proof constant of the extended table translates to `false`. -/
theorem extend_proof_tr {n : Lean.Name} (h1 : n ≠ P.name) (h2 : n ∈ P.recursor :: P.ctors.map (·.1)) :
    tr L.K.V (cs L (extend L T P fc pc) L.noPoly) none (.const n []) = some pc.val := by
  simp only [tr, extend_proof L T P fc pc h1 h2, Option.map_some]

/-- The proof constant is pushed through by any substitution. -/
theorem pushes_proof {n : Lean.Name} (h1 : n ≠ P.name) (h2 : n ∈ P.recursor :: P.ctors.map (·.1)) :
    L.Pushes (extend L T P fc (proofConst L M)) (.const n []) :=
  ⟨_, extend_proof L T P fc _ h1 h2, fun _ => rfl⟩

end Extend

section Compile
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON

/-- The fields of a constructor of a canonical block are closed at their depths. -/
theorem canonical_fields_closed {P : PropBlock} {b : ArenaInductBlock} (hc : P.Canonical b) :
    ∀ cf ∈ P.ctors, ∀ l (hl : l < cf.2.length), (cf.2[l]).ClosedN l := by
  intro cf hcf l hl
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcf
  have hlen := hc.ctors.length_eq
  have hrec := (List.forall₂_iff_get.mp hc.ctors).2 k (by omega) hk
  simp only [List.get_eq_getElem] at hrec
  obtain ⟨_, _, _, _, _, ht, _⟩ := hrec
  have := (b.ctors[k]'(by omega)).typeClosed
  rw [ht] at this
  simpa using piTel_closed _ _ 0 this l hl

/-- The constructor types of a canonical block are closed. -/
theorem canonical_ctorType_closed {P : PropBlock} {b : ArenaInductBlock} (hc : P.Canonical b) :
    ∀ cf ∈ P.ctors, (P.ctorType cf.2).ClosedN 0 := by
  intro cf hcf
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcf
  have hlen := hc.ctors.length_eq
  have hrec := (List.forall₂_iff_get.mp hc.ctors).2 k (by omega) hk
  simp only [List.get_eq_getElem] at hrec
  obtain ⟨_, _, _, _, _, ht, _⟩ := hrec
  have := (b.ctors[k]'(by omega)).typeClosed
  rw [ht] at this
  exact this

/-- The recursor type of a canonical block is closed. -/
theorem canonical_recType_closed {P : PropBlock} {b : ArenaInductBlock} (hc : P.Canonical b) :
    P.recType.ClosedN 0 := by
  obtain ⟨r, hr, _, _, _, _, _, _, _, ht, _⟩ := hc.recursor
  have := r.typeClosed
  rwa [ht] at this

theorem withTypings_of_find {typings : Typings L} {entries : List (Lean.Name × Typing L)} {c a : Lean.Name}
    {e : Typing L} (h : entries.find? (·.1 == c) = some (a, e)) : withTypings L typings entries c = some e := by
  simp only [withTypings, h]

/-- The body of a block is produced: over a table that pushes substitutions
through the block's constants and translates its constructors and recursor to
`false`, a block with distinct names, translated and closed fields, and closed
types gets the typing of every constant and the truth of every computation
rule, under the names of the block's questions. -/
theorem compileBody_ok (typings : Typings L) (P : PropBlock) (A : MTerm)
    (hI : tr L.K.V (cs L T L.noPoly) none P.former = some (trunc L.K.V A)) (hA : sumTerm L T (P.ctors.map (·.2)) = some A)
    (hnd : (P.name :: P.recursor :: P.ctors.map (·.1)).Nodup)
    (hpF : ∀ cf ∈ P.ctors, ∀ F ∈ cf.2, L.Pushes T F)
    (hcl : ∀ cf ∈ P.ctors, ∀ l (hl : l < cf.2.length), (cf.2[l]).ClosedN l)
    (hctC : ∀ cf ∈ P.ctors, (P.ctorType cf.2).ClosedN 0) (hrecC : P.recType.ClosedN 0)
    (hpI : L.Pushes T P.former)
    (hpc : ∀ n ∈ P.recursor :: P.ctors.map (·.1), L.Pushes T (.const n []))
    (hv : ∀ n ∈ P.recursor :: P.ctors.map (·.1), tr L.K.V (cs L T L.noPoly) none (.const n []) = some (falsity L.K.V)) :
    ∃ r, compileBody L M T typings P A hI hA = .ok r ∧
      r.typings.map (·.1) = P.name :: P.ctors.map (·.1) ++ [P.recursor] ∧
      r.iotas.map (·.1) = P.ctors.map (·.1) := by
  have hndc : (P.ctors.map (·.1)).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
  have hIr : P.name ≠ P.recursor := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self)
  have hrc : P.recursor ∉ P.ctors.map (·.1) := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hmemc : ∀ cf ∈ P.ctors, cf.1 ∈ P.recursor :: P.ctors.map (·.1) :=
    fun cf hcf => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨cf, hcf, rfl⟩)
  have hcI : ∀ cf ∈ P.ctors, cf.1 ≠ P.name := fun cf hcf e => (List.nodup_cons.mp hnd).1 (e ▸ hmemc cf hcf)
  have hcR : ∀ cf ∈ P.ctors, cf.1 ≠ P.recursor := fun cf hcf e => hrc (e ▸ List.mem_map.mpr ⟨cf, hcf, rfl⟩)
  have hpMot : L.Pushes T P.motiveType := by
    show L.Pushes T (.forallE P.former (.sort .zero))
    exact ⟨hpI, 0, rfl, Or.inl rfl⟩
  have hpRec : ∀ B ∈ P.recBinders, L.Pushes T B := by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hpMot
    · simp only [PropBlock.minors, List.mem_mapIdx] at hB
      obtain ⟨j, hj, rfl⟩ := hB
      have hmem := List.getElem_mem hj
      exact pushes_piTel L T (hpF _ hmem) ⟨trivial, pushes_applyVars L T (hpc _ (hmemc _ hmem)) _ _⟩
  have hΔ0 : ∀ B ∈ (P.recBinders ++ [P.former]).reverse, L.Pushes T B := by
    intro B hB
    rcases List.mem_append.mp (List.mem_reverse.mp hB) with hB | hB
    · exact hpRec B hB
    · rw [List.mem_singleton.mp hB]; exact hpI
  obtain ⟨ctors, ec, hctors⟩ := ctorTypings_ok L T M P A hI hA hpF hcl P.ctors 0 (by simp)
  obtain ⟨⟨rT, hrT, rp⟩, er⟩ := recTyping_ok L T M P A hI hA typings
    (fun i hi => hv _ (hmemc _ (List.getElem_mem hi))) hΔ0
    (fun i hi => hpF _ (List.getElem_mem hi)) (fun i hi => hcl _ (List.getElem_mem hi))
  have hlen : ctors.length = P.ctors.length := hctors.length_eq
  have hname : ∀ (e : Lean.Name × Typing L) (cf : Lean.Name × List VExpr), CtorEntry L T P e cf → e.1 = cf.1 :=
    fun _ _ h => h.1
  have hfR : ((P.name, (⟨_, _, formerTyping L M A⟩ : Typing L)) :: ctors ++ [(P.recursor, (⟨_, rT, rp⟩ : Typing L))]).find?
      (·.1 == P.recursor) = some (P.recursor, (⟨_, rT, rp⟩ : Typing L)) := by
    have h0 : ¬ ((P.name == P.recursor) = true) := by simpa using hIr
    rw [List.find?_append, List.find?_cons_of_neg (p := fun x : Lean.Name × Typing L => x.1 == P.recursor)
      (a := (P.name, (⟨_, _, formerTyping L M A⟩ : Typing L))) h0, find?_aligned_none hname hctors _ hrc]
    simp
  obtain ⟨iotas, ei, hiotas⟩ := iotaTruths_ok L T P
    (withTypings L typings ((P.name, (⟨_, _, formerTyping L M A⟩ : Typing L)) :: ctors ++ [(P.recursor, (⟨_, rT, rp⟩ : Typing L))]))
    (fun j hj c fields hcf => by
      have hmem : (c, fields) ∈ P.ctors := hcf ▸ List.getElem_mem hj
      have hent := (List.forall₂_iff_get.mp hctors).2 j (by omega) hj
      simp only [List.get_eq_getElem] at hent
      obtain ⟨_, tT, p, e2, htT⟩ := hent
      rw [hcf] at htT
      obtain ⟨hj', hfind⟩ := find?_aligned hname hctors hndc j hj
      rw [hcf] at hfind
      have hfC : ((P.name, (⟨_, _, formerTyping L M A⟩ : Typing L)) :: ctors ++ [(P.recursor, (⟨_, rT, rp⟩ : Typing L))]).find?
          (·.1 == c) = some (ctors[j].1, (⟨_, tT, p⟩ : Typing L)) := by
        have h0 : ¬ ((P.name == c) = true) := by simpa using (hcI _ hmem).symm
        rw [List.find?_append, List.find?_cons_of_neg (p := fun x : Lean.Name × Typing L => x.1 == c)
          (a := (P.name, (⟨_, _, formerTyping L M A⟩ : Typing L))) h0, hfind, ← e2]
        rfl
      exact iota_ok L T _ P j hj c fields hcf (typeOf_recursor P hIr.symm)
        (typeOf_ctor P j hj c fields hcf (hcI _ hmem) (hcR _ hmem) hndc) hrecC (hctC _ hmem) (hcl _ hmem)
        (hv _ List.mem_cons_self) (hv _ (hmemc _ hmem)) rT tT hrT htT rp p (withTypings_of_find L hfR)
        (withTypings_of_find L hfC) hpRec (hpF _ hmem) hpI (hpc _ (hmemc _ hmem)))
    P.ctors 0 (by simp)
  refine ⟨⟨T, (P.name, (⟨_, _, formerTyping L M A⟩ : Typing L)) :: ctors ++
    [(P.recursor, (⟨_, rT, rp⟩ : Typing L))], iotas⟩, ?_, ?_, hiotas⟩
  · simp only [compileBody, ec, er, ei, bind, Except.bind, pure, Except.pure]
  · simp [aligned_map hname hctors]

/-- **Totality on the fragment.** The compiler compiles every canonical block
whose field types the model translates: the extended table, the typing of the
proposition, of each constructor and of the recursor, and the truth of each
computation rule, under the names of the block's questions. -/
theorem compileBlock_ok (typings : Typings L) (P : PropBlock) (b : ArenaInductBlock) (hc : P.Canonical b)
    (hp : ∀ cf ∈ P.ctors, ∀ F ∈ cf.2, L.Pushes T F) :
    ∃ r, compileBlock L M T typings P = .ok r ∧
      r.typings.map (·.1) = P.name :: P.ctors.map (·.1) ++ [P.recursor] ∧
      r.iotas.map (·.1) = P.ctors.map (·.1) := by
  obtain ⟨hnd, hmn⟩ := hc.names
  have hlen := hc.ctors.length_eq
  have hmI : ∀ cf ∈ P.ctors, ∀ F ∈ cf.2, mentions P.name F = false := by
    intro cf hcf F hF
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcf
    have hrec := (List.forall₂_iff_get.mp hc.ctors).2 k (by omega) hk
    simp only [List.get_eq_getElem] at hrec
    exact hrec.2.2.2.2.2.2 F hF
  have hcl := canonical_fields_closed hc
  have hpT : ∀ tel ∈ P.ctors.map (·.2), ∀ F ∈ tel, L.Pushes T F := by
    intro tel htel F hF
    obtain ⟨cf, hcf, rfl⟩ := List.mem_map.mp htel
    exact hp cf hcf F hF
  have hIn : ∀ n ∈ P.recursor :: P.ctors.map (·.1), n ≠ P.name :=
    fun n hn e => (List.nodup_cons.mp hnd).1 (e ▸ hn)
  unfold compileBlock
  split
  · rename_i hnone
    have := sumTerm_isSome L T _ hpT
    rw [hnone] at this
    exact absurd this (by simp)
  · rename_i A hA
    -- the extended table agrees with the old one on the fields
    have hagree : ∀ cf ∈ P.ctors, ∀ F ∈ cf.2, ∀ n, mentions n F = true →
        extend L T P (formerConst L T M (P.ctors.map (·.2)) A hA) (proofConst L M) n = T n := by
      intro cf hcf F hF n hn
      have h1 : n ≠ P.name := fun e => by rw [e, hmI cf hcf F hF] at hn; exact absurd hn (by simp)
      have h2 : n ∉ P.recursor :: P.ctors.map (·.1) := fun hmem => by
        rw [hmn cf hcf F hF n hmem] at hn; exact absurd hn (by simp)
      exact extend_other L T P _ _ h1 h2
    have hpF : ∀ cf ∈ P.ctors, ∀ F ∈ cf.2,
        L.Pushes (extend L T P (formerConst L T M (P.ctors.map (·.2)) A hA) (proofConst L M)) F :=
      fun cf hcf F hF => pushes_congr L T F (hagree cf hcf F hF) (hp cf hcf F hF)
    have hA' : sumTerm L (extend L T P (formerConst L T M (P.ctors.map (·.2)) A hA) (proofConst L M))
        (P.ctors.map (·.2)) = some A := by
      rw [sumTerm_congr L T _ (fun tel htel F hF n hn => by
        obtain ⟨cf, hcf, rfl⟩ := List.mem_map.mp htel
        exact hagree cf hcf F hF n hn)]
      exact hA
    have hI' : tr L.K.V (cs L (extend L T P (formerConst L T M (P.ctors.map (·.2)) A hA) (proofConst L M)) L.noPoly)
        none P.former = some (trunc L.K.V A) := by
      simp [tr, cs, Library.values, extend, PropBlock.former, formerConst]
    have hpI : L.Pushes (extend L T P (formerConst L T M (P.ctors.map (·.2)) A hA) (proofConst L M)) P.former := by
      show L.Pushes _ (.const P.name [])
      refine ⟨_, extend_former L T P _ _, fun S => ?_⟩
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (sumClosed_isSome L T M S _ A hA (fun tel htel l hl => by
        obtain ⟨cf, hcf, rfl⟩ := List.mem_map.mp htel
        exact ⟨hp cf hcf _ (List.getElem_mem hl), hcl cf hcf l hl⟩))
      simp [formerConst, he]
    dsimp only
    split
    · rename_i A' IT hA'' hI''
      have e1 : A' = A := same hA'' hA'
      have e2 : IT = trunc L.K.V A := same hI'' hI'
      rw [dite_eq_left ⟨e1, e2⟩]
      exact compileBody_ok L _ M typings P A _ _ hnd hpF hcl (canonical_ctorType_closed hc)
        (canonical_recType_closed hc) hpI (fun n hn => pushes_proof L T M P _ (hIn n hn) hn)
        (fun n hn => extend_proof_tr L T P _ _ (hIn n hn) hn)
    · rename_i hne
      exact (hne A (trunc L.K.V A) hA' hI').elim

/-- A block whose field types the model does not translate is declined. -/
theorem compileBlock_outside (typings : Typings L) (P : PropBlock) (h : sumTerm L T (P.ctors.map (·.2)) = none) :
    ∃ e, compileBlock L M T typings P = .error e := by
  unfold compileBlock
  split
  · exact ⟨_, rfl⟩
  · rename_i A hA
    rw [h] at hA
    cases hA

/-- **Totality of the block reader.** Every block the reader accepts, whose
field types the model translates, compiles, with a proof for each of its
questions. -/
theorem ofBlock_compile_ok (typings : Typings L) (b : ArenaInductBlock) (P : PropBlock)
    (hb : PropBlock.ofBlock b = .ok P) (hp : ∀ cf ∈ P.ctors, ∀ F ∈ cf.2, L.Pushes T F) :
    ∃ r, compileBlock L M T typings P = .ok r ∧
      r.typings.map (·.1) = P.name :: P.ctors.map (·.1) ++ [P.recursor] ∧
      r.iotas.map (·.1) = P.ctors.map (·.1) :=
  compileBlock_ok L T M typings P b (ofBlock_eq_ok.mp hb) hp

end Compile

/-! ## Controls -/

namespace Controls
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON

/-- `BoolProp : Prop` with proofs `a` and `b`. -/
def boolProp : PropBlock := ⟨`BoolProp, [(`BoolProp.a, []), (`BoolProp.b, [])], `BoolProp.rec⟩

theorem boolProp_recType_closed : boolProp.recType.ClosedN 0 := by
  simp [VExpr.ClosedN, PropBlock.recType, PropBlock.recBinders, PropBlock.motiveType, PropBlock.minors,
    PropBlock.former, boolProp, minorType, piTel, applyVars]

theorem boolProp_rhs_closed (i : Nat) (hi : i < 2) : (boolProp.ruleRhs i []).ClosedN 0 := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;>
  simp [VExpr.ClosedN, PropBlock.ruleRhs, PropBlock.ruleRhsBody, PropBlock.ruleBinders, lamTel,
    PropBlock.recBinders, PropBlock.motiveType, PropBlock.minors, PropBlock.former, boolProp, minorType, piTel,
    applyVars]

/-- A constructor without fields. -/
def ctorClaim (I c : Lean.Name) (j : Nat) : ArenaCtorClaim where
  name := c
  levelParams := []
  type := .const I []
  typeClosed := trivial
  induct := I
  cidx := j
  numParams := 0
  numFields := 0
  isUnsafe := false

/-- The export record of `BoolProp`, with the recursor's universe parameters
`us`, flag `k`, and the right sides of the rules of `a` and `b` taken from the
rules of constructors `ia` and `ib`. -/
def boolPropRecord (us : List Lean.Name) (k : Bool) (ia ib : Fin 2) : ArenaInductBlock where
  types := [{
    name := `BoolProp
    levelParams := []
    type := .sort .zero
    typeClosed := trivial
    numParams := 0
    numIndices := 0
    numNested := 0
    all := [`BoolProp]
    ctors := [`BoolProp.a, `BoolProp.b]
    isRec := false
    isReflexive := false
    isUnsafe := false }]
  ctors := [ctorClaim `BoolProp `BoolProp.a 0, ctorClaim `BoolProp `BoolProp.b 1]
  recs := [{
    name := `BoolProp.rec
    levelParams := us
    type := boolProp.recType
    typeClosed := boolProp_recType_closed
    all := [`BoolProp]
    numParams := 0
    numIndices := 0
    numMotives := 1
    numMinors := 2
    rules := [
      { ctor := `BoolProp.a, nfields := 0, rhs := boolProp.ruleRhs ia [], rhsClosed := boolProp_rhs_closed ia ia.2 },
      { ctor := `BoolProp.b, nfields := 0, rhs := boolProp.ruleRhs ib [], rhsClosed := boolProp_rhs_closed ib ib.2 }]
    k := k
    isUnsafe := false }]
  typesNonEmpty := by simp

/-- Positive control: the genuine record of `BoolProp` is canonical, so the
reader accepts it. -/
theorem boolProp_canonical : boolProp.Canonical (boolPropRecord [] false 0 1) where
  type := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  ctors := .cons ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩ (.cons ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩ .nil)
  recursor := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  names := ⟨by simp [boolProp], by simp [boolProp]⟩

example : PropBlock.ofBlock (boolPropRecord [] false 0 1) = .ok boolProp := ofBlock_eq_ok.mpr boolProp_canonical

/-- Negative control: a forged K flag is refused. -/
example (P : PropBlock) : PropBlock.ofBlock (boolPropRecord [] true 0 1) ≠ .ok P := by
  intro h
  obtain ⟨r, hr, -, -, -, -, -, -, hk, -⟩ := (ofBlock_eq_ok.mp h).recursor
  simp only [boolPropRecord, List.cons.injEq, and_true] at hr
  rw [← hr] at hk
  simp at hk

/-- Negative control: large elimination is refused. -/
example (P : PropBlock) : PropBlock.ofBlock (boolPropRecord [`u] false 0 1) ≠ .ok P := by
  intro h
  obtain ⟨r, hr, -, hl, -⟩ := (ofBlock_eq_ok.mp h).recursor
  simp only [boolPropRecord, List.cons.injEq, and_true] at hr
  rw [← hr] at hl
  simp at hl

/-- Negative control: a forged right side of a computation rule is refused. -/
example (P : PropBlock) : PropBlock.ofBlock (boolPropRecord [] false 1 1) ≠ .ok P := by
  intro h
  have hc := ofBlock_eq_ok.mp h
  have hP : P = boolProp := by
    have e : PropBlock.ofTypes (boolPropRecord [] false 1 1) = PropBlock.ofTypes (boolPropRecord [] false 0 1) := rfl
    have := hc.ofTypes_eq.symm.trans (e.trans boolProp_canonical.ofTypes_eq)
    simpa using this
  subst hP
  obtain ⟨r, hr, -, -, -, -, -, -, -, -, hrules⟩ := hc.recursor
  simp only [boolPropRecord, List.cons.injEq, and_true] at hr
  subst hr
  revert hrules
  simp [boolProp, PropBlock.rules, PropBlock.ruleRhs, PropBlock.ruleRhsBody, PropBlock.ruleBinders, lamTel,
    PropBlock.recBinders, PropBlock.motiveType, PropBlock.minors, PropBlock.former, minorType, piTel, applyVars]

/-- `Bad : Prop` with `mk : (Bad → Prop) → Bad`: a recursive argument. -/
def badRecord : ArenaInductBlock where
  types := [{
    name := `Bad
    levelParams := []
    type := .sort .zero
    typeClosed := trivial
    numParams := 0
    numIndices := 0
    numNested := 0
    all := [`Bad]
    ctors := [`Bad.mk]
    isRec := true
    isReflexive := false
    isUnsafe := false }]
  ctors := [{
    name := `Bad.mk
    levelParams := []
    type := .forallE (.forallE (.const `Bad []) (.sort .zero)) (.const `Bad [])
    typeClosed := by simp [VExpr.ClosedN]
    induct := `Bad
    cidx := 0
    numParams := 0
    numFields := 1
    isUnsafe := false }]
  recs := [{
    name := `Bad.rec
    levelParams := []
    type := .sort .zero
    typeClosed := trivial
    all := [`Bad]
    numParams := 0
    numIndices := 0
    numMotives := 1
    numMinors := 1
    rules := []
    k := false
    isUnsafe := false }]
  typesNonEmpty := by simp

/-- Negative control: a constructor with a recursive argument is refused. -/
example (P : PropBlock) : PropBlock.ofBlock badRecord ≠ .ok P := by
  intro h
  obtain ⟨I, ctors, rec⟩ := P
  have hc := ofBlock_eq_ok.mp h
  obtain ⟨t, ht, htn, -⟩ := hc.type
  simp only [badRecord, List.cons.injEq, and_true] at ht
  subst ht
  obtain _ | ⟨⟨-, -, -, -, hnf, hty, hm⟩, -⟩ := hc.ctors
  rename_i cf _
  obtain ⟨c, fs⟩ := cf
  match fs, hnf, hty, hm with
  | [F], _, hty, hm =>
    simp only [piTel, List.foldr, VExpr.forallE.injEq] at hty
    have := hm F (by simp)
    rw [← hty.1, ← htn] at this
    simp [mentions] at this

/-- Positive control: `BoolProp` compiles in every library with the menagerie,
with a proof for each of its questions. -/
example (typings : Typings L) :
    ∃ r, compileBlock L M T typings boolProp = .ok r ∧
      r.typings.map (·.1) = [`BoolProp, `BoolProp.a, `BoolProp.b, `BoolProp.rec] ∧
      r.iotas.map (·.1) = [`BoolProp.a, `BoolProp.b] := by
  simpa [boolProp] using compileBlock_ok L T M typings boolProp _ boolProp_canonical (by simp [boolProp])

/-- Negative control: a field type naming a constant outside the table is declined. -/
example (typings : Typings L) (hT : T `Foo = none) :
    ∃ e, compileBlock L M T typings ⟨`P, [(`P.mk, [.const `Foo []])], `P.rec⟩ = .error e :=
  compileBlock_outside L T M typings _ (by simp [sumTerm, telTerm, tr, hT])

end Controls
end Mettapedia.Validation.Lean.MicromathBlocks
