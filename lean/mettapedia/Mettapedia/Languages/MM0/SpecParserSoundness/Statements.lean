module

public import Mettapedia.Languages.MM0.SpecParserSoundness.Binders

public meta import Mettapedia.Languages.MM0.SpecParserSoundness.Binders
import all Mettapedia.Languages.MM0.SpecParserSoundness.Binders
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# MM0 Statement-Level Byte Parser Soundness (`MM0Spec.module` Stage 0/1/2)

Layer 5 of the MM0 specification parser soundness proof:
1. `elabVarBinders` variable-coverage lemma and singleton-arrow extraction for general `notation`.
2. `stmtGenNota` (`MM0Spec.module` lines 1875–1963) soundness against Stage 1 `statement_notation`
   and Stage 2 `StepStmt.notation_` (`Math.Env.addNotation`).
3. `SpecSuffixMeaning`, `parseSortModsBytes`, `nextDecl` (`MM0Spec.module` lines 2508–2640)
   soundness draining all non-exporting statements while rejecting forbidden directives/modifiers.
4. Declaration step functions (`stepSortBytes`, `stepTermBytes`, `stepDefBytes`,
   `stepDefBytesUnify`, `stepThmBytes`, `stepThmBytesUnify`, `stepFinishBytes`,
   `MM0Spec.module` lines 2646–2735) and their Stage 1 + Stage 2 soundness theorems.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Mettapedia.Languages.MM0.SpecParserSoundness

open Mettapedia.GSLT.Readers.MM0.Math
open Mettapedia.GSLT.Readers.TreeCheck
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.SpecGrammarStage1
open Mettapedia.Languages.MM0.SpecGrammarStage2
open Mettapedia.Languages.MM0.RuleModuleSpecSoundness

/-! ## Section 5b-3a: `elabVarBinders` Coverage & Singleton Arrow Extraction -/

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons p tl ih =>
      rcases p with ⟨a, b⟩
      simp only [List.lookup_cons] at h
      cases hka : (k == a) with
      | true =>
          simp only [hka, Option.some.injEq] at h
          have ha : k = a := eq_of_beq hka
          subst ha; subst h; exact List.mem_cons_self
      | false =>
          simp only [hka] at h
          exact List.mem_cons_of_mem _ (ih h)

private theorem lookup_zipIdx_iff {names : List String} (hnd : names.Nodup) (x : String) (i : Nat) :
    (names.zipIdx).lookup x = some i ↔ names.findIdx? (· == x) = some i := by
  have hgen : ∀ (xs : List String) (k : Nat), xs.Nodup →
      ((xs.zipIdx k).lookup x = some i ↔
        ∃ j, xs.findIdx? (· == x) = some j ∧ i = k + j) := by
    intro xs
    induction xs with
    | nil => intro k _; simp
    | cons hd tl ih =>
        intro k hnd'
        rw [List.nodup_cons] at hnd'
        simp only [List.zipIdx_cons, List.lookup_cons, List.findIdx?_cons]
        by_cases hxh : (x == hd) = true
        · have heq : x = hd := eq_of_beq hxh
          subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
          exact ⟨fun h => ⟨0, rfl, by omega⟩, fun ⟨j, hj, hi⟩ => by cases hj; omega⟩
        · have hne : x ≠ hd := fun h => hxh (beq_iff_eq.mpr h)
          have hhd_x : (hd == x) = false := beq_false_of_ne hne.symm
          simp only [hxh, hhd_x, Bool.false_eq_true, ↓reduceIte]
          rw [ih (k + 1) hnd'.2]
          constructor
          · rintro ⟨j, hj, hi⟩
            exact ⟨j + 1, by simp [hj], by omega⟩
          · rintro ⟨j, hj, hi⟩
            cases hfi : tl.findIdx? (· == x) with
            | none => simp [hfi] at hj
            | some j0 =>
                simp only [hfi, Option.map_some, Option.some.injEq] at hj
                exact ⟨j0, rfl, by omega⟩
  rw [hgen names 0 hnd]
  constructor
  · rintro ⟨j, hj, rfl⟩; simpa using hj
  · intro h; exact ⟨i, h, by omega⟩

private theorem elabVarBinders_addBs_coverage
    (sortIdx : List (String × Nat)) (origMap : List (String × Nat × Bool)) :
    ∀ (bs : List RawBinder)
      (fCtx fCtx' : List Binder) (aSigs aSigs' : List (String × Bool))
      (fMap fMap' : List (String × Nat × Bool)) (dVars dVars' : List (Option String × String)),
      elabVarBinders.go.addBs false sortIdx origMap bs fCtx aSigs fMap dVars =
        some (fCtx', aSigs', fMap', dVars') →
      fCtx.length ≤ fCtx'.length ∧
      dVars' = dVars ∧
      (∀ p ∈ fMap', p ∈ fMap ∨ (fCtx.length ≤ p.2.1 ∧ p.2.1 < fCtx'.length)) ∧
      ((fMap.map Prod.fst).Nodup → (fMap'.map Prod.fst).Nodup) ∧
      ((∀ p ∈ fMap, p.2.1 < fCtx.length) →
       (∀ j, fCtx.length ≤ j → j < fCtx'.length → ∃ nm b, (nm, j, b) ∈ fMap') →
       ∃ newNames,
         (bs.mapM fun b => if !b.dummy then b.name else none) = some newNames ∧
         newNames.length + fCtx.length = fCtx'.length ∧
         (fMap'.map fun p => (p.1, p.2.1)) =
           (fMap.map fun p => (p.1, p.2.1)) ++ newNames.zipIdx fCtx.length) := by
  intro bs
  induction bs with
  | nil =>
      intro fCtx fCtx' aSigs aSigs' fMap fMap' dVars dVars' h
      simp only [elabVarBinders.go.addBs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, rfl, fun _ hp => Or.inl hp, id,
        fun _ _ => ⟨[], rfl, by simp, by simp⟩⟩
  | cons b more ih =>
      intro fCtx fCtx' aSigs aSigs' fMap fMap' dVars dVars' h
      unfold elabVarBinders.go.addBs at h
      simp only [bind, Option.bind, pure] at h
      cases hsid : sortIdx.lookup b.sort with
      | none => simp [hsid] at h
      | some sid =>
          simp only [hsid] at h
          cases hdum : b.dummy with
          | true => simp [hdum] at h
          | false =>
              simp only [hdum, Bool.false_eq_true, ↓reduceIte] at h
              have hstep : ∃ binder : Binder,
                  (match b.name with
                   | none =>
                       elabVarBinders.go.addBs false sortIdx origMap more
                         (fCtx ++ [binder]) (aSigs ++ [(b.sort, b.bound)]) fMap dVars
                   | some nm =>
                       if fMap.any (·.1 == nm) then none
                       else elabVarBinders.go.addBs false sortIdx origMap more
                         (fCtx ++ [binder]) (aSigs ++ [(b.sort, b.bound)])
                         (fMap ++ [(nm, fCtx.length, b.bound)]) dVars) =
                  some (fCtx', aSigs', fMap', dVars') := by
                cases hbb : b.bound with
                | true =>
                    simp only [hbb, ↓reduceIte] at h
                    cases hde : b.deps with
                    | nil => simp only [hde, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact ⟨Binder.bound sid, h⟩
                    | cons _ _ => simp [hde] at h
                | false =>
                    simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
                    cases hrd : resolveDeps origMap b.deps with
                    | none => simp [hrd] at h
                    | some ds => simp only [hrd] at h; exact ⟨Binder.regular sid ds, h⟩
              obtain ⟨binder, hbStep⟩ := hstep
              cases hname : b.name with
              | none =>
                  simp only [hname] at hbStep
                  obtain ⟨hlen, hdEq, hmem, hnd, _⟩ := ih _ _ _ _ _ _ _ _ hbStep
                  simp only [List.length_append, List.length_singleton] at hlen hmem
                  refine ⟨by omega, hdEq, fun p hp => ?_, hnd, fun hlt hcov => ?_⟩
                  · rcases hmem p hp with hp0 | ⟨h1, h2⟩
                    · exact Or.inl hp0
                    · exact Or.inr ⟨by omega, h2⟩
                  · exfalso
                    obtain ⟨nm, bnd, hmemJ⟩ := hcov fCtx.length (Nat.le_refl _) (by omega)
                    rcases hmem (nm, fCtx.length, bnd) hmemJ with hp0 | ⟨h1, _⟩
                    · have := hlt _ hp0; dsimp only at this; omega
                    · dsimp only at h1; omega
              | some nm =>
                  simp only [hname] at hbStep
                  by_cases hdup : fMap.any (·.1 == nm) = true
                  · simp [hdup] at hbStep
                  · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hbStep
                    obtain ⟨hlen, hdEq, hmem, hnd, hnames⟩ := ih _ _ _ _ _ _ _ _ hbStep
                    simp only [List.length_append, List.length_singleton] at hlen hmem hnames
                    have hnotMem : nm ∉ fMap.map Prod.fst := by
                      intro hm
                      obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hm
                      exact hdup (List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hpf⟩)
                    refine ⟨by omega, hdEq, fun p hp => ?_, fun hnd0 => ?_, fun hlt hcov => ?_⟩
                    · rcases hmem p hp with hp1 | ⟨h1, h2⟩
                      · rcases List.mem_append.mp hp1 with hp0 | hsing
                        · exact Or.inl hp0
                        · rw [List.mem_singleton] at hsing; subst hsing
                          dsimp only; exact Or.inr ⟨Nat.le_refl _, by omega⟩
                      · exact Or.inr ⟨by omega, h2⟩
                    · apply hnd
                      rw [List.map_append, List.map_singleton, List.nodup_append]
                      exact ⟨hnd0, List.nodup_singleton nm,
                        fun x hx y hy => by rw [List.mem_singleton] at hy; subst hy; exact fun heq => hnotMem (heq ▸ hx)⟩
                    · have hlt1 : ∀ p ∈ fMap ++ [(nm, fCtx.length, b.bound)], p.2.1 < fCtx.length + 1 := by
                        intro p hp
                        rcases List.mem_append.mp hp with hp0 | hsing
                        · have := hlt p hp0; omega
                        · rw [List.mem_singleton] at hsing; subst hsing; dsimp only; omega
                      obtain ⟨moreNames, hmapM, hlenMore, hzipMore⟩ :=
                        hnames hlt1 (fun j hj1 hj2 => hcov j (by omega) hj2)
                      refine ⟨nm :: moreNames, ?_, by simp; omega, ?_⟩
                      · simp only [List.mapM_cons, hdum, hname, Bool.not_false, ↓reduceIte, bind, Option.bind, pure]
                        rw [hmapM]
                      · rw [hzipMore]
                        simp [List.map_append, List.zipIdx_cons, List.append_assoc]

private theorem elabVarBinders_go_hyps_sub
    (sortIdx : List (String × Nat)) :
    ∀ (groups : List RawGroup) (hadHyp : Bool)
      (fCtx : List Binder) (aSigs : List (String × Bool))
      (fMap : List (String × Nat × Bool)) (dVars : List (Option String × String))
      (hyps : List (Nat × String)) (bout : ElabBindersOut),
      elabVarBinders.go false sortIdx 0 groups hadHyp fCtx aSigs fMap dVars hyps = some bout →
      hyps.length ≤ bout.hypGroups.length := by
  intro groups
  induction groups with
  | nil =>
      intro hadHyp fCtx aSigs fMap dVars hyps bout h
      unfold elabVarBinders.go at h
      dsimp only at h
      split at h
      · cases h
      · cases Option.some.inj h; exact Nat.le_refl _
  | cons g rest ih =>
      intro hadHyp fCtx aSigs fMap dVars hyps bout h
      cases g with
      | hyps cnt m =>
          unfold elabVarBinders.go at h
          have := ih true fCtx aSigs fMap dVars (hyps ++ [(cnt, m)]) bout h
          simp at this; omega
      | vars bs =>
          unfold elabVarBinders.go at h
          cases hadHyp with
          | true => simp at h
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases hadd : elabVarBinders.go.addBs false sortIdx fMap bs fCtx aSigs fMap dVars with
              | none => simp [hadd] at h
              | some quad =>
                  rcases quad with ⟨fCtx', aSigs', fMap', dVars'⟩
                  simp only [hadd] at h
                  exact ih false fCtx' aSigs' fMap' dVars' hyps bout h

private theorem elabVarBinders_go_coverage
    (sortIdx : List (String × Nat)) :
    ∀ (groups : List RawGroup)
      (fCtx : List Binder) (aSigs : List (String × Bool))
      (fMap : List (String × Nat × Bool)) (bout : ElabBindersOut),
      elabVarBinders.go false sortIdx 0 groups false fCtx aSigs fMap [] [] = some bout →
      bout.hypGroups = [] →
      fCtx.length ≤ bout.formalCtx.length ∧
      (∀ p ∈ bout.varIdx, (∃ b, (p.1, p.2, b) ∈ fMap) ∨ (fCtx.length ≤ p.2 ∧ p.2 < bout.formalCtx.length)) ∧
      ((fMap.map Prod.fst).Nodup → (bout.varIdx.map Prod.fst).Nodup) ∧
      ((∀ p ∈ fMap, p.2.1 < fCtx.length) →
       (∀ j, fCtx.length ≤ j → j < bout.formalCtx.length → ∃ nm, (nm, j) ∈ bout.varIdx) →
       ∃ newNames,
         notationVarNames groups = some newNames ∧
         newNames.length + fCtx.length = bout.formalCtx.length ∧
         bout.varIdx = (fMap.map fun p => (p.1, p.2.1)) ++ newNames.zipIdx fCtx.length) := by
  intro groups
  induction groups with
  | nil =>
      intro fCtx aSigs fMap bout h _
      unfold elabVarBinders.go at h
      simp only [elabVarBinders.go.buildDummies, Option.some.injEq] at h
      subst h
      refine ⟨Nat.le_refl _, fun p hp => ?_, ?_, fun _ _ => ⟨[], by simp [notationVarNames], by simp, by simp⟩⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact Or.inl ⟨q.2.2, hq⟩
      · intro hnd
        simpa [List.map_map, Function.comp_def] using hnd
  | cons g rest ih =>
      intro fCtx aSigs fMap bout h hnoHyp
      cases g with
      | hyps cnt m =>
          unfold elabVarBinders.go at h
          have hlen := elabVarBinders_go_hyps_sub sortIdx rest true fCtx aSigs fMap [] [(cnt, m)] bout h
          rw [hnoHyp] at hlen; simp at hlen
      | vars bs =>
          unfold elabVarBinders.go at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hadd : elabVarBinders.go.addBs false sortIdx fMap bs fCtx aSigs fMap [] with
          | none => simp [hadd] at h
          | some quad =>
              rcases quad with ⟨fCtx1, aSigs1, fMap1, dVars1⟩
              simp only [hadd] at h
              obtain ⟨hlen1, hd1, hmem1, hnd1, hnames1⟩ :=
                elabVarBinders_addBs_coverage sortIdx fMap bs fCtx fCtx1 aSigs aSigs1 fMap fMap1 [] dVars1 hadd
              subst hd1
              obtain ⟨hlen2, hmem2, hnd2, hnames2⟩ := ih fCtx1 aSigs1 fMap1 bout h hnoHyp
              refine ⟨Nat.le_trans hlen1 hlen2, fun p hp => ?_, fun hnd0 => hnd2 (hnd1 hnd0), fun hlt hcov => ?_⟩
              · rcases hmem2 p hp with ⟨b, hp1⟩ | ⟨h1, h2⟩
                · rcases hmem1 (p.1, p.2, b) hp1 with hp0 | ⟨h1, h2⟩
                  · exact Or.inl ⟨b, hp0⟩
                  · exact Or.inr ⟨h1, Nat.lt_of_lt_of_le h2 hlen2⟩
                · exact Or.inr ⟨Nat.le_trans hlen1 h1, h2⟩
              · have hlt1 : ∀ p ∈ fMap1, p.2.1 < fCtx1.length := by
                  intro p hp
                  rcases hmem1 p hp with hp0 | ⟨_, h2⟩
                  · exact Nat.lt_of_lt_of_le (hlt p hp0) hlen1
                  · exact h2
                have hcov1 : ∀ j, fCtx.length ≤ j → j < fCtx1.length → ∃ nm b, (nm, j, b) ∈ fMap1 := by
                  intro j hj1 hj2
                  obtain ⟨nm, hmemJ⟩ := hcov j hj1 (Nat.lt_of_lt_of_le hj2 hlen2)
                  rcases hmem2 (nm, j) hmemJ with ⟨b, hb⟩ | ⟨hge, _⟩
                  · exact ⟨nm, b, hb⟩
                  · omega
                obtain ⟨bsNames, hbsMapM, hbsLen, hbsZip⟩ := hnames1 hlt hcov1
                obtain ⟨restNames, hrestNota, hrestLen, hrestZip⟩ :=
                  hnames2 hlt1 (fun j hj1 hj2 => hcov j (Nat.le_trans hlen1 hj1) hj2)
                refine ⟨bsNames ++ restNames, ?_, by simp; omega, ?_⟩
                · unfold notationVarNames at hrestNota ⊢
                  simp only [bind, Option.bind, pure] at hrestNota ⊢
                  split at hrestNota
                  · cases hrestNota
                  · next rlists hrm =>
                      cases Option.some.inj hrestNota
                      rw [List.mapM_cons]
                      simp only [bind, Option.bind, pure, hbsMapM, hrm, List.flatten_cons]
                · rw [hrestZip, hbsZip, List.append_assoc]
                  congr 1
                  rw [List.zipIdx_append, Nat.add_comm fCtx.length bsNames.length, hbsLen]

/-- If `elabVarBinders false sortIdx groups = some bout` with `bout.hypGroups = []` and every
index `i < nargs` is hit by `bout.varIdx.lookup`, then `nargs ≤ bout.formalCtx.length`; and when
`nargs = bout.formalCtx.length`, `notationVarNames groups` succeeds with `names` whose
`findIdx?` matches `bout.varIdx.lookup` identically. -/
theorem elabVarBinders_allIdx_notationVarNames
    {sortIdx : List (String × Nat)} {groups : List RawGroup} {bout : ElabBindersOut} {nargs : Nat}
    (hb : elabVarBinders false sortIdx groups = some bout)
    (hnoHyp : bout.hypGroups = [])
    (hhit : ∀ i, i < nargs → ∃ x, bout.varIdx.lookup x = some i) :
    nargs ≤ bout.formalCtx.length ∧
    (nargs = bout.formalCtx.length →
      ∃ names,
        notationVarNames groups = some names ∧
        names.length = nargs ∧
        names.Nodup ∧
        (∀ x i, bout.varIdx.lookup x = some i ↔ names.findIdx? (· == x) = some i)) := by
  have hgo : elabVarBinders.go false sortIdx 0 groups false [] [] [] [] [] = some bout := hb
  obtain ⟨_, hmem, hnd, hnames⟩ := elabVarBinders_go_coverage sortIdx groups [] [] [] bout hgo hnoHyp
  have hle : nargs ≤ bout.formalCtx.length := by
    cases nargs with
    | zero => exact Nat.zero_le _
    | succ n =>
        obtain ⟨x, hx⟩ := hhit n (Nat.lt_succ_self n)
        have hm := mem_of_lookup_eq_some hx
        rcases hmem (x, n) hm with ⟨_, hbad⟩ | ⟨_, hlt⟩
        · cases hbad
        · omega
  refine ⟨hle, fun heq => ?_⟩
  subst heq
  have hcov : ∀ j, 0 ≤ j → j < bout.formalCtx.length → ∃ nm, (nm, j) ∈ bout.varIdx := by
    intro j _ hj
    obtain ⟨x, hx⟩ := hhit j hj
    exact ⟨x, mem_of_lookup_eq_some hx⟩
  obtain ⟨names, hnota, hlen, hzip⟩ := hnames (fun _ hp => by cases hp) hcov
  have hndV : (bout.varIdx.map Prod.fst).Nodup := hnd List.nodup_nil
  have hzipEq : bout.varIdx = names.zipIdx := by simpa using hzip
  have hndNames : names.Nodup := by
    rw [hzipEq] at hndV
    have hmfst : (names.zipIdx).map Prod.fst = names := by
      have hgen : ∀ (xs : List String) (k : Nat), (xs.zipIdx k).map Prod.fst = xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons a tl ih => intro k; simp [List.zipIdx_cons, ih]
      exact hgen names 0
    simpa [hmfst] using hndV
  refine ⟨names, hnota, by simpa using hlen, hndNames, fun x i => ?_⟩
  rw [hzipEq]
  exact lookup_zipIdx_iff hndNames x i

/-- If `Derives mm0Stage1Grammar "arrow" toks tree` decodes to a singleton `[.type rs rds]`,
then `tree = .node "arrow_last" [typTree]` with `Derives mm0Stage1Grammar "typ" toks typTree`. -/
theorem arrow_singleton_to_typ {toks : List String} {tree : Tree} {rs : String} {rds : List String}
    (hder : Derives mm0Stage1Grammar "arrow" toks tree)
    (hdec : decodeArrow tree = some [.type rs rds]) :
    ∃ typTree,
      tree = .node "arrow_last" [typTree] ∧
      Derives mm0Stage1Grammar "typ" toks typTree ∧
      decodeTyp typTree = some (rs, rds) := by
  have hne : ∀ t xs, decodeArrow t = some xs → xs ≠ [] := by
    intro t xs hd
    cases t with
    | leaf _ _ => simp [decodeArrow] at hd
    | node lbl kids =>
        cases hlbl : lbl == "arrow_last" with
        | true =>
            have hl : lbl = "arrow_last" := eq_of_beq hlbl; subst hl
            cases kids with
            | nil => simp [decodeArrow] at hd
            | cons t0 rest0 =>
                cases rest0 with
                | cons _ _ => simp [decodeArrow] at hd
                | nil =>
                    unfold decodeArrow at hd
                    simp only [bind, Option.bind, pure] at hd
                    cases hdt : decodeTyp t0 with
                    | none => rw [hdt] at hd; cases hd
                    | some pr =>
                        rw [hdt] at hd
                        cases Option.some.inj hd; exact List.cons_ne_nil _ _
        | false =>
            cases hlbl2 : lbl == "arrow_more" with
            | true =>
                have hl : lbl = "arrow_more" := eq_of_beq hlbl2; subst hl
                cases kids with
                | nil => simp [decodeArrow] at hd
                | cons t0 rest0 =>
                    cases rest0 with
                    | nil => simp [decodeArrow] at hd
                    | cons t1 rest1 =>
                        cases rest1 with
                        | cons _ _ => simp [decodeArrow] at hd
                        | nil =>
                            unfold decodeArrow at hd
                            simp only [bind, Option.bind, pure] at hd
                            cases hdt : decodeTyp t0 with
                            | none => rw [hdt] at hd; cases hd
                            | some pr =>
                                rw [hdt] at hd
                                cases hda : decodeArrow t1 with
                                | none => rw [hda] at hd; cases hd
                                | some ys =>
                                    rw [hda] at hd
                                    cases Option.some.inj hd; exact List.cons_ne_nil _ _
            | false =>
                have h1 : lbl ≠ "arrow_last" := fun h => by subst h; simp at hlbl
                have h2 : lbl ≠ "arrow_more" := fun h => by subst h; simp at hlbl2
                unfold decodeArrow at hd
                split at hd
                · next _ heq => exact absurd (Tree.node.inj heq).1 h1
                · next _ _ heq => exact absurd (Tree.node.inj heq).1 h2
                · cases hd
  cases tree with
  | leaf _ _ => simp [decodeArrow] at hdec
  | node lbl kids =>
      unfold decodeArrow at hdec
      split at hdec
      · next typTree heq =>
          have hlk := Tree.node.inj heq
          rcases hlk with ⟨rfl, rfl⟩
          simp only [bind, Option.bind, pure] at hdec
          cases hdt : decodeTyp typTree with
          | none => rw [hdt] at hdec; cases hdec
          | some pr =>
              rcases pr with ⟨rs', rds'⟩
              rw [hdt] at hdec
              simp only [Option.some.injEq, List.cons.injEq, RawArrowItem.type.injEq, and_true] at hdec
              obtain ⟨rfl, rfl⟩ := hdec
              generalize htr : Tree.node "arrow_last" [typTree] = tr at hder
              generalize hnt : "arrow" = nt at hder
              cases hder with
              | leaf _ _ _ _ => cases htr
              | node prod hprod _ kids' items =>
                  have hlbl : prod.1 = "arrow_last" := (Tree.node.inj htr).1.symm
                  have hkids : kids' = [typTree] := (Tree.node.inj htr).2.symm
                  subst hkids
                  rw [hlbl] at hprod
                  have hp : prod = ⟨"arrow_last", "arrow", [.nt "typ"]⟩ := by
                    rw [stage1_prod_eq] at hprod; exact (Option.some.inj hprod).symm
                  subst hp
                  cases items with
                  | nt _ ht hr =>
                      cases hr
                      simp only [List.append_nil]
                      exact ⟨typTree, rfl, ht, hdt⟩
      · next t rest heq =>
          exfalso
          simp only [bind, Option.bind, pure] at hdec
          cases hdt : decodeTyp t with
          | none => rw [hdt] at hdec; cases hdec
          | some pr =>
              rw [hdt] at hdec
              cases hda : decodeArrow rest with
              | none => rw [hda] at hdec; cases hdec
              | some xs =>
                  rw [hda] at hdec
                  simp only [Option.some.injEq, List.cons.injEq] at hdec
                  exact hne rest xs hda hdec.2
      · cases hdec

/-! ## Section 5b-3b: `stmtGenNota` (`MM0Spec.module` lines 1875–1963) & Soundness -/

/-- Marking `tokens[c].iny := true` refines adding `cSym` to `env.infixy`. -/
theorem notationsRel_markInfixy
    {env : Env} {termMap tokMap : List (String × Nat)}
    {tokens : List SpecTok} {prefixes : List SpecPrefix} {infixes : List SpecInfix}
    {precAssoc : List (Nat × Bool)}
    {cSym : String} {c q : Nat} {tk : SpecTok}
    (hrel : SpecNotationsRel env termMap tokMap tokens prefixes infixes precAssoc)
    (htokLook : tokMap.lookup cSym = some c)
    (htkGet : tokens[c]? = some tk)
    (htkSym : tk.sym = cSym)
    (htkPrec : tk.prec = some q) :
    SpecNotationsRel
      { env with infixy := if env.infixy.contains cSym then env.infixy else env.infixy ++ [cSym] }
      termMap tokMap
      (tokens.set c { tk with iny := true })
      prefixes infixes precAssoc := by
  have hlt : c < tokens.length := (List.getElem?_eq_some_iff.mp htkGet).1
  have hconstsSome : (env.consts.lookup cSym).isSome = true := by
    have hpc := (hrel.tokPrecSome cSym c tk q htokLook htkGet).mp htkPrec
    simp [hpc.2]
  have hgetSet : ∀ idx, (tokens.set c { tk with iny := true })[idx]? =
      if idx == c then some { tk with iny := true } else tokens[idx]? := by
    intro idx
    by_cases h : idx = c
    · subst idx; simp [List.getElem?_set_self hlt]
    · simp [List.getElem?_set_ne (Ne.symm h), beq_false_of_ne h]
  refine
    { lparen := hrel.lparen
      rparen := hrel.rparen
      isConst := hrel.isConst
      tokMapDom := fun sym tid hl => by
        obtain ⟨tk0, hg0, hs0⟩ := hrel.tokMapDom sym tid hl
        rw [hgetSet]
        by_cases htc : tid = c
        · subst tid
          have hsymEq : sym = cSym := hrel.tokMapInj sym cSym c hl htokLook
          exact ⟨{ tk with iny := true }, by simp, by simp [htkSym, hsymEq]⟩
        · exact ⟨tk0, by simp [beq_false_of_ne htc, hg0], hs0⟩
      tokMapInj := hrel.tokMapInj
      tokSymMap := fun tid tk0 hg0 => by
        rw [hgetSet] at hg0
        by_cases htc : tid = c
        · subst tid; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg0
          subst hg0; simpa [htkSym] using htokLook
        · simp only [beq_false_of_ne htc, Bool.false_eq_true, ↓reduceIte] at hg0
          exact hrel.tokSymMap tid tk0 hg0
      infixyInConsts := fun sym hm => by
        dsimp only at hm
        split at hm
        · exact hrel.infixyInConsts sym hm
        · rcases List.mem_append.mp hm with hm0 | hsing
          · exact hrel.infixyInConsts sym hm0
          · rw [List.mem_singleton] at hsing; subst hsing; exact hconstsSome
      notaInConsts := hrel.notaInConsts
      infInConsts := hrel.infInConsts
      prefInRange := fun tid tk0 pid hg0 hp0 => by
        rw [hgetSet] at hg0
        by_cases htc : tid = c
        · subst tid; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg0
          subst hg0; exact hrel.prefInRange c tk pid htkGet hp0
        · simp only [beq_false_of_ne htc, Bool.false_eq_true, ↓reduceIte] at hg0
          exact hrel.prefInRange tid tk0 pid hg0 hp0
      infInRange := fun tid tk0 iid hg0 hi0 => by
        rw [hgetSet] at hg0
        by_cases htc : tid = c
        · subst tid; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg0
          subst hg0; exact hrel.infInRange c tk iid htkGet hi0
        · simp only [beq_false_of_ne htc, Bool.false_eq_true, ↓reduceIte] at hg0
          exact hrel.infInRange tid tk0 iid hg0 hi0
      tokPrecSome := fun sym tid tk0 p hl hg0 => by
        rw [hgetSet] at hg0
        by_cases htc : tid = c
        · subst tid; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg0
          subst hg0; exact hrel.tokPrecSome sym c tk p hl htkGet
        · simp only [beq_false_of_ne htc, Bool.false_eq_true, ↓reduceIte] at hg0
          exact hrel.tokPrecSome sym tid tk0 p hl hg0
      tokPrecNone := fun sym tid tk0 hl hg0 => by
        rw [hgetSet] at hg0
        by_cases htc : tid = c
        · subst tid; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg0
          subst hg0; exact hrel.tokPrecNone sym c tk hl htkGet
        · simp only [beq_false_of_ne htc, Bool.false_eq_true, ↓reduceIte] at hg0
          exact hrel.tokPrecNone sym tid tk0 hl hg0
      tokPrefIff := fun sym tid tk0 hl hg0 => by
        rw [hgetSet] at hg0
        by_cases htc : tid = c
        · subst tid; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg0
          subst hg0; exact hrel.tokPrefIff sym c tk hl htkGet
        · simp only [beq_false_of_ne htc, Bool.false_eq_true, ↓reduceIte] at hg0
          exact hrel.tokPrefIff sym tid tk0 hl hg0
      tokInfIff := fun sym tid tk0 hl hg0 => by
        rw [hgetSet] at hg0
        by_cases htc : tid = c
        · subst tid; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg0
          subst hg0; exact hrel.tokInfIff sym c tk hl htkGet
        · simp only [beq_false_of_ne htc, Bool.false_eq_true, ↓reduceIte] at hg0
          exact hrel.tokInfIff sym tid tk0 hl hg0
      tokInyIff := fun sym tid tk0 hl hg0 => by
        rw [hgetSet] at hg0
        by_cases htc : tid = c
        · subst tid; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg0
          subst hg0
          have hsymEq : sym = cSym := hrel.tokMapInj sym cSym c hl htokLook
          subst hsymEq
          dsimp only
          split
          · next hct => exact ⟨fun _ => List.mem_of_elem_eq_true hct, fun _ => rfl⟩
          · exact ⟨fun _ => by simp, fun _ => rfl⟩
        · simp only [beq_false_of_ne htc, Bool.false_eq_true, ↓reduceIte] at hg0
          have hsymNe : sym ≠ cSym := fun heq => htc (by rw [heq, htokLook] at hl; exact (Option.some.inj hl).symm)
          dsimp only
          rw [hrel.tokInyIff sym tid tk0 hl hg0]
          split
          · rfl
          · simp [hsymNe]
      precAssocSome := hrel.precAssocSome
      precAssocNone := hrel.precAssocNone
      tokPref := fun s tid tk0 pid tp pr hl hg0 hp0 hpr0 hpg => by
        rw [hgetSet] at hg0
        by_cases htc : tid = c
        · subst tid; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg0
          subst hg0; exact hrel.tokPref s c tk pid tp pr hl htkGet hp0 hpr0 hpg
        · simp only [beq_false_of_ne htc, Bool.false_eq_true, ↓reduceIte] at hg0
          exact hrel.tokPref s tid tk0 pid tp pr hl hg0 hp0 hpr0 hpg
      tokInf := fun s tid tk0 iid tp hl hg0 hi0 hpr0 => by
        rw [hgetSet] at hg0
        by_cases htc : tid = c
        · subst tid; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg0
          subst hg0; exact hrel.tokInf s c tk iid tp hl htkGet hi0 hpr0
        · simp only [beq_false_of_ne htc, Bool.false_eq_true, ↓reduceIte] at hg0
          exact hrel.tokInf s tid tk0 iid tp hl hg0 hi0 hpr0 }

/-- Exact transcription of `check.all-used` (`MM0Spec.module` lines 1876–1880). -/
def checkAllUsed (i nargs : Nat) (used : List Nat) : Bool :=
  if i ≥ nargs then true
  else if used.contains i then checkAllUsed (i + 1) nargs used
  else false
termination_by nargs - i

theorem checkAllUsed_spec (i nargs : Nat) (used : List Nat)
    (h : checkAllUsed i nargs used = true) :
    ∀ j, i ≤ j → j < nargs → j ∈ used := by
  suffices key : ∀ (N i : Nat), nargs - i ≤ N → checkAllUsed i nargs used = true →
      ∀ j, i ≤ j → j < nargs → j ∈ used from
    key (nargs - i) i (Nat.le_refl _) h
  intro N
  induction N with
  | zero =>
      intro i hle _ j hj1 hj2; omega
  | succ N ih =>
      intro i hle hrun j hj1 hj2
      unfold checkAllUsed at hrun
      have hnge : ¬ i ≥ nargs := by omega
      simp only [hnge, ↓reduceIte] at hrun
      by_cases hmem : used.contains i = true
      · simp only [hmem, ↓reduceIte] at hrun
        by_cases hji : j = i
        · subst hji; exact List.mem_of_elem_eq_true hmem
        · exact ih (i + 1) (by omega) hrun j (by omega) hj2
      · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hrun

private theorem tokSetPrec_rest_eq {tid p : Nat} {st st' : SpecByteState}
    (h : tokSetPrec tid p st = some st') : st'.rest = st.rest := by
  unfold tokSetPrec at h
  cases hg : st.tokens[tid]? with
  | none => simp [hg] at h
  | some tk =>
      simp only [hg] at h
      cases hp : tk.prec with
      | none => simp only [hp, Option.some.injEq] at h; rw [← h]
      | some oldp =>
          simp only [hp] at h
          split at h
          · rw [← Option.some.inj h]
          · cases h

private theorem lexNewTok_length_lt {st st1 : SpecByteState} {tid : Nat}
    (h : lexNewTok st = some (tid, st1)) : st1.rest.length < st.rest.length := by
  obtain ⟨_, _, _, _, _, _, _, hlen, _⟩ := lexNewTok_spec h
  exact hlen

set_option linter.unusedVariables false in
/-- Exact transcription of `stmt.gen-nota.loop` (`MM0Spec.module` lines 1913–1955), stopping at `;`
and returning `(revLitsFin, pendFin, usedFin, stAfterSemi)`. -/
def stmtGenNotaLoop (tok nargs : Nat) (vars : List (String × Nat))
    (revLits : List SpecNLit) (pend : Option Nat) (used : List Nat) (st : SpecByteState) :
    Option (List SpecNLit × Option Nat × List Nat × SpecByteState) :=
  match chOuter 0x3B st.rest with
  | some rSemi => some (revLits, pend, used, { st with rest := rSemi })
  | none =>
      match hlp : chOuter 0x28 st.rest with
      | some rLp =>
          match hnt : lexNewTok { st with rest := rLp } with
          | none => none
          | some (c, st1) =>
              match hcol : chOuter 0x3A st1.rest with
              | none => none
              | some rCol =>
                  match hpr : lexPrec rCol with
                  | none => none
                  | some (q, rPr) =>
                      match hrp : chOuter 0x29 rPr with
                      | none => none
                      | some rRp =>
                          match hsp : tokSetPrec c q { st1 with rest := rRp } with
                          | none => none
                          | some st2 =>
                              match pend with
                              | none =>
                                  stmtGenNotaLoop tok nargs vars (.const c :: revLits) none used st2
                              | some pv =>
                                  if q ≤ precLim then
                                    if c == tok then none
                                    else
                                      match st2.tokens[c]? with
                                      | none => none
                                      | some tk =>
                                          if tk.pref.isSome then none
                                          else
                                            let st3 := { st2 with tokens := st2.tokens.set c { tk with iny := true } }
                                            stmtGenNotaLoop tok nargs vars
                                              (.const c :: .var pv (q + 1) :: revLits) none used st3
                                  else none
      | none =>
          match hid : lexNamedIdent st.rest with
          | none => none
          | some (vname, rVar) =>
              match vars.lookup vname with
              | none => none
              | some v =>
                  if v < nargs && !used.contains v then
                    let revLits' := match pend with
                      | none => revLits
                      | some pv => .var pv precMax :: revLits
                    stmtGenNotaLoop tok nargs vars revLits' (some v) (v :: used) { st with rest := rVar }
                  else none
termination_by st.rest.length
decreasing_by
  · have h1 := (chOuter_spec (by decide : isSingleDelimByte 0x28 = true) hlp).1
    have h2 := lexNewTok_length_lt hnt
    have h3 := (chOuter_spec (by decide : isSingleDelimByte 0x3A = true) hcol).1
    have h4 := (lexPrec_spec hpr).1
    have h5 := (chOuter_spec (by decide : isSingleDelimByte 0x29 = true) hrp).1
    have h6 := congrArg List.length (tokSetPrec_rest_eq hsp)
    dsimp only at h2 h6; omega
  · have h1 := (chOuter_spec (by decide : isSingleDelimByte 0x28 = true) hlp).1
    have h2 := lexNewTok_length_lt hnt
    have h3 := (chOuter_spec (by decide : isSingleDelimByte 0x3A = true) hcol).1
    have h4 := (lexPrec_spec hpr).1
    have h5 := (chOuter_spec (by decide : isSingleDelimByte 0x29 = true) hrp).1
    have h6 := congrArg List.length (tokSetPrec_rest_eq hsp)
    dsimp only [st3] at h2 h6 ⊢; omega
  · have h1 := (lexNamedIdent_spec hid).1
    omega

/-- Exact transcription of `stmt.gen-nota` (`MM0Spec.module` lines 1882–1962). -/
def stmtGenNota (st : SpecByteState) : Option SpecByteState := do
  let (fname, r1) ← lexNamedIdent st.rest
  let tid ← st.termMap.lookup fname
  let decl ← st.termSig tid
  let nargs := decl.arguments.length
  let out ← parseBinders st .term decl.arguments (some (decl.resultSort, decl.dependencies)) r1
  let r2 ← chOuter 0x3D out.rest
  let r3 ← chOuter 0x28 r2
  let (tok, st1) ← lexNewTok { st with rest := r3 }
  let r4 ← chOuter 0x3A st1.rest
  let (p, r5) ← lexPrec r4
  let r6 ← chOuter 0x29 r5
  let st2 ← tokSetPrec tok p { st1 with rest := r6 }
  let tk0 ← st2.tokens[tok]?
  if tk0.pref.isSome || tk0.inf.isSome || tk0.iny then none
  let (revLits, pend, used, st3) ← stmtGenNotaLoop tok nargs out.vars [] none [] st2
  if !checkAllUsed 0 nargs used then none
  let (st4, finalRevLits) ← match pend with
    | none => some (st3, revLits)
    | some pv => do
        let st4 ← insertPrecAssoc p true st3
        pure (st4, .var pv p :: revLits)
  let tkFin ← st4.tokens[tok]?
  let pid := st4.prefixes.length
  some { st4 with
    tokens := st4.tokens.set tok { tkFin with pref := some pid }
    prefixes := st4.prefixes ++ [⟨tid, nargs, finalRevLits.reverse⟩] }

private theorem internTok_with_rest {sym : String} {st st1 : SpecByteState} {tid : Nat}
    {r0 r1 : List UInt8} (h : (tid, st1) = internTok sym { st with rest := r0 }) :
    internTok sym { st with rest := r1 } = (tid, { st1 with rest := r1 }) := by
  unfold internTok at h ⊢
  cases hlu : st.tokMap.lookup sym with
  | some tid0 =>
      simp only [hlu, Prod.mk.injEq] at h ⊢
      exact ⟨h.1.symm, by rw [h.2]⟩
  | none =>
      simp only [hlu, Prod.mk.injEq] at h ⊢
      exact ⟨h.1.symm, by rw [h.2]⟩

private theorem stmtGenNotaLoop_length_lt (tok nargs : Nat) (vars : List (String × Nat)) :
    ∀ (revLits : List SpecNLit) (pend : Option Nat) (used : List Nat)
      (st st' : SpecByteState) (revFin : List SpecNLit) (pendFin : Option Nat) (usedFin : List Nat),
      stmtGenNotaLoop tok nargs vars revLits pend used st = some (revFin, pendFin, usedFin, st') →
      st'.rest.length < st.rest.length := by
  suffices key : ∀ (N : Nat) (revLits : List SpecNLit) (pend : Option Nat) (used : List Nat)
      (st st' : SpecByteState) (revFin : List SpecNLit) (pendFin : Option Nat) (usedFin : List Nat),
      st.rest.length ≤ N →
      stmtGenNotaLoop tok nargs vars revLits pend used st = some (revFin, pendFin, usedFin, st') →
      st'.rest.length < st.rest.length from
    fun revLits pend used st st' revFin pendFin usedFin h =>
      key st.rest.length revLits pend used st st' revFin pendFin usedFin (Nat.le_refl _) h
  intro N
  induction N with
  | zero =>
      intro revLits pend used st st' revFin pendFin usedFin hlen h
      have hnil : st.rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      unfold stmtGenNotaLoop at h
      rw [hnil] at h
      simp [chOuter, lexNamedIdent, lexIdent] at h
  | succ N ih =>
      intro revLits pend used st st' revFin pendFin usedFin hlen h
      unfold stmtGenNotaLoop at h
      split at h
      · next rSemi hsemi =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, _, rfl⟩ := h
          exact (chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hsemi).1
      · split at h
        · next rLp hlp =>
            split at h
            · cases h
            · next c st1 hnt =>
                split at h
                · cases h
                · next rCol hcol =>
                    split at h
                    · cases h
                    · next q rPr hpr =>
                        split at h
                        · cases h
                        · next rRp hrp =>
                            split at h
                            · cases h
                            · next st2 hsp =>
                                have h1 := (chOuter_spec (by decide : isSingleDelimByte 0x28 = true) hlp).1
                                have h2 := lexNewTok_length_lt hnt
                                have h3 := (chOuter_spec (by decide : isSingleDelimByte 0x3A = true) hcol).1
                                have h4 := (lexPrec_spec hpr).1
                                have h5 := (chOuter_spec (by decide : isSingleDelimByte 0x29 = true) hrp).1
                                have h6 := congrArg List.length (tokSetPrec_rest_eq hsp)
                                dsimp only at h2 h6
                                split at h
                                · have hrec := ih _ _ _ st2 st' _ _ _ (by omega) h
                                  omega
                                · next pv _ =>
                                    split at h
                                    · split at h
                                      · cases h
                                      · split at h
                                        · cases h
                                        · next tk _ =>
                                            split at h
                                            · cases h
                                            · have hrec := ih _ _ _ { st2 with tokens := st2.tokens.set c { tk with iny := true } } st' _ _ _ (by dsimp only; omega) h
                                              dsimp only at hrec; omega
                                    · cases h
        · split at h
          · cases h
          · next vname rVar hid =>
              split at h
              · cases h
              · next v _ =>
                  split at h
                  · have h1 := (lexNamedIdent_spec hid).1
                    have hrec := ih _ _ _ { st with rest := rVar } st' _ _ _ (by dsimp only; omega) h
                    dsimp only at hrec; omega
                  · cases h

private theorem parseArrowDeps_length_le_raw (lim : Nat) (expectedArgs : List Binder)
    (vars : List (String × Nat)) :
    ∀ (bs : List UInt8) (acc deps : Finset Nat) (rest : List UInt8),
      parseArrowDeps lim expectedArgs vars bs acc = some (deps, rest) →
      rest.length ≤ bs.length := by
  suffices key : ∀ (N : Nat) (bs : List UInt8) (acc deps : Finset Nat) (rest : List UInt8),
      bs.length ≤ N → parseArrowDeps lim expectedArgs vars bs acc = some (deps, rest) →
      rest.length ≤ bs.length from
    fun bs acc deps rest h => key bs.length bs acc deps rest (Nat.le_refl _) h
  intro N
  induction N with
  | zero =>
      intro bs acc deps rest hlen h
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; unfold parseArrowDeps at h
      simp [isIdentStartHead] at h; rw [← h.2]
  | succ N ih =>
      intro bs acc deps rest hlen h
      unfold parseArrowDeps at h
      split at h
      · split at h
        · cases h
        · next d r1 hid =>
            split at h
            · cases h
            · split at h
              · split at h
                · have h1 := (lexNamedIdent_spec hid).1
                  have h2 := ih r1 _ deps rest (by omega) h
                  omega
                · cases h
              · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]

private theorem parseGrpDeps_length_lt_raw (closeByte : UInt8) (hcb : isSingleDelimByte closeByte = true)
    (allowDeps : Bool) (lim : Nat) (expectedArgs : List Binder) (vars : List (String × Nat)) :
    ∀ (bs : List UInt8) (acc deps : Finset Nat) (rest : List UInt8),
      parseGrpDeps closeByte allowDeps lim expectedArgs vars bs acc = some (deps, rest) →
      rest.length < bs.length := by
  suffices key : ∀ (N : Nat) (bs : List UInt8) (acc deps : Finset Nat) (rest : List UInt8),
      bs.length ≤ N → parseGrpDeps closeByte allowDeps lim expectedArgs vars bs acc = some (deps, rest) →
      rest.length < bs.length from
    fun bs acc deps rest h => key bs.length bs acc deps rest (Nat.le_refl _) h
  intro N
  induction N with
  | zero =>
      intro bs acc deps rest hlen h
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; unfold parseGrpDeps at h
      simp [chOuter, lexNamedIdent, lexIdent] at h
  | succ N ih =>
      intro bs acc deps rest hlen h
      unfold parseGrpDeps at h
      split at h
      · next afterClose hcl =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact (chOuter_spec hcb hcl).1
      · split at h
        · cases h
        · split at h
          · cases h
          · next d r1 hid =>
              split at h
              · cases h
              · split at h
                · split at h
                  · have h1 := (lexNamedIdent_spec hid).1
                    have h2 := ih r1 _ deps rest (by omega) h
                    omega
                  · cases h
                · cases h

private theorem parseArrowLoop_length_lt_raw (st : SpecByteState) (bk : BKind)
    (expectedArgs : List Binder) (expectedRet : Option (Nat × Finset Nat)) :
    ∀ (argIdx nvars : Nat) (hadHyp : Bool)
      (vars : List (String × Nat)) (varInfo : Nat → Option (Nat × Bool))
      (rhyps : List SExpr) (bs : List UInt8) (out : BinderOut),
      parseArrowLoop st bk expectedArgs expectedRet argIdx nvars hadHyp vars varInfo rhyps bs = some out →
      out.rest.length < bs.length := by
  suffices key : ∀ (N : Nat) (argIdx nvars : Nat) (hadHyp : Bool)
      (vars : List (String × Nat)) (varInfo : Nat → Option (Nat × Bool))
      (rhyps : List SExpr) (bs : List UInt8) (out : BinderOut),
      bs.length ≤ N →
      parseArrowLoop st bk expectedArgs expectedRet argIdx nvars hadHyp vars varInfo rhyps bs = some out →
      out.rest.length < bs.length from
    fun argIdx nvars hadHyp vars varInfo rhyps bs out h =>
      key bs.length argIdx nvars hadHyp vars varInfo rhyps bs out (Nat.le_refl _) h
  intro N
  induction N with
  | zero =>
      intro argIdx nvars hadHyp vars varInfo rhyps bs out hlen h
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; unfold parseArrowLoop at h
      simp [isDollarHead, lexNamedIdent, lexIdent] at h
  | succ N ih =>
      intro argIdx nvars hadHyp vars varInfo rhyps bs out hlen h
      unfold parseArrowLoop at h
      split at h
      · split at h
        · split at h
          · cases h
          · next e afterDol hpf =>
              have h1 := parseFormula_provable_bytes_lt hpf
              have hws := (wsOuter_spec afterDol).1
              dsimp only at h
              split at h
              · next afterGt hgt =>
                  have h2 := (chOuter_spec (by decide : isSingleDelimByte 0x3E = true) hgt).1
                  have h3 := ih _ _ _ _ _ _ afterGt out (by omega) h
                  omega
              · split at h
                · cases Option.some.inj h; dsimp only; omega
                · cases h
        · cases h
        · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · next sName rSort hid =>
              split at h
              · cases h
              · split at h
                · cases h
                · next deps rDeps hdp =>
                    have h1 := (lexNamedIdent_spec hid).1
                    have h2 := parseArrowDeps_length_le_raw argIdx expectedArgs vars rSort ∅ deps rDeps hdp
                    split at h
                    · next afterGt hgt =>
                        have h3 := (chOuter_spec (by decide : isSingleDelimByte 0x3E = true) hgt).1
                        split at h
                        · split at h
                          · split at h
                            · have h4 := ih _ _ _ _ _ _ afterGt out (by omega) h
                              omega
                            · cases h
                          · cases h
                        · cases h
                    · split at h
                      · split at h
                        · cases Option.some.inj h; dsimp only; omega
                        · cases h
                      · split at h
                        · cases Option.some.inj h; dsimp only; omega
                        · cases h
                      · cases h

private theorem parseBindersLoop_length_lt (st : SpecByteState) (bk : BKind)
    (expectedArgs : List Binder) (expectedRet : Option (Nat × Finset Nat)) :
    ∀ (argIdx nvars : Nat) (hadHyp : Bool)
      (vars : List (String × Nat)) (varInfo : Nat → Option (Nat × Bool))
      (rhyps : List SExpr) (bs : List UInt8) (out : BinderOut),
      parseBindersLoop st bk expectedArgs expectedRet argIdx nvars hadHyp vars varInfo rhyps bs = some out →
      out.rest.length < bs.length := by
  suffices key : ∀ (N : Nat) (argIdx nvars : Nat) (hadHyp : Bool)
      (vars : List (String × Nat)) (varInfo : Nat → Option (Nat × Bool))
      (rhyps : List SExpr) (bs : List UInt8) (out : BinderOut),
      bs.length ≤ N →
      parseBindersLoop st bk expectedArgs expectedRet argIdx nvars hadHyp vars varInfo rhyps bs = some out →
      out.rest.length < bs.length from
    fun argIdx nvars hadHyp vars varInfo rhyps bs out h =>
      key bs.length argIdx nvars hadHyp vars varInfo rhyps bs out (Nat.le_refl _) h
  intro N
  induction N with
  | zero =>
      intro argIdx nvars hadHyp vars varInfo rhyps bs out hlen h
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; unfold parseBindersLoop at h
      simp [chOuter] at h
  | succ N ih =>
      intro argIdx nvars hadHyp vars varInfo rhyps bs out hlen h
      unfold parseBindersLoop at h
      split at h
      · next afterCol hcol =>
          have h1 := (chOuter_spec (by decide : isSingleDelimByte 0x3A = true) hcol).1
          have h2 := parseArrowLoop_length_lt_raw st bk expectedArgs expectedRet _ _ _ _ _ _ afterCol out h
          omega
      · dsimp only at h
        split at h
        · cases h
        · next curly afterOpen hopen =>
            have h1 : afterOpen.length < bs.length := by
              cases hlp : chOuter 0x28 bs with
              | some r =>
                  rw [hlp] at hopen; cases Option.some.inj hopen
                  exact (chOuter_spec (by decide : isSingleDelimByte 0x28 = true) hlp).1
              | none =>
                  rw [hlp] at hopen
                  cases hlc : chOuter 0x7B bs with
                  | none => rw [hlc] at hopen; cases hopen
                  | some r =>
                      rw [hlc] at hopen; cases Option.some.inj hopen
                      exact (chOuter_spec (by decide : isSingleDelimByte 0x7B = true) hlc).1
            split at h
            · cases h
            · next bns isDol afterCol hbn =>
                have h2 := (parseBNames_spec afterOpen afterCol bns isDol hbn).1
                split at h
                · split at h
                  · split at h
                    · split at h
                      · cases h
                      · split at h
                        · cases h
                        · next e afterDol hpf =>
                            split at h
                            · cases h
                            · next afterClose hcl =>
                                have h3 := parseFormula_provable_bytes_lt hpf
                                have hws := (wsOuter_spec afterDol).1
                                have h4 := (chOuter_spec (by decide : isSingleDelimByte 0x29 = true) hcl).1
                                have h5 := ih _ _ _ _ _ _ afterClose out (by omega) h
                                omega
                    · cases h
                    · cases h
                  · cases h
                · split at h
                  · cases h
                  · split at h
                    · cases h
                    · next argIdx' nvars' vars' _ =>
                        split at h
                        · cases h
                        · next sName afterSort hid =>
                            split at h
                            · cases h
                            · next srt _ =>
                                have h3 := (lexNamedIdent_spec hid).1
                                have hcb : isSingleDelimByte (if curly then 0x7D else 0x29) = true := by
                                  cases curly <;> decide
                                split at h
                                · cases h
                                · next deps afterClose hdp =>
                                    have h4 := parseGrpDeps_length_lt_raw _ hcb _ _ _ _ _ _ _ _ hdp
                                    split at h
                                    · cases h
                                    · have h5 := ih _ _ _ _ _ _ afterClose out (by omega) h
                                      omega

theorem parseBinders_length_lt {st : SpecByteState} {bk : BKind}
    {expectedArgs : List Binder} {expectedRet : Option (Nat × Finset Nat)}
    {bs : List UInt8} {out : BinderOut}
    (h : parseBinders st bk expectedArgs expectedRet bs = some out) :
    out.rest.length < bs.length :=
  parseBindersLoop_length_lt st bk expectedArgs expectedRet 0 expectedArgs.length false [] (fun _ => none) [] bs out h

/-- Standalone length-shrink lemma for `stmtGenNota` (for `nextDeclLoop` termination). -/
theorem stmtGenNota_length_lt {st st' : SpecByteState} (h : stmtGenNota st = some st') :
    st'.rest.length < st.rest.length := by
  unfold stmtGenNota at h
  simp only [bind, Option.bind, pure] at h
  cases h1 : lexNamedIdent st.rest with
  | none => simp [h1] at h
  | some p1 =>
      rcases p1 with ⟨fname, r1⟩; simp only [h1] at h
      cases h2 : st.termMap.lookup fname with
      | none => simp [h2] at h
      | some tid =>
          simp only [h2] at h
          cases h3 : st.termSig tid with
          | none => simp [h3] at h
          | some decl =>
              simp only [h3] at h
              cases h4 : parseBinders st .term decl.arguments (some (decl.resultSort, decl.dependencies)) r1 with
              | none => simp [h4] at h
              | some out =>
                  simp only [h4] at h
                  cases h5 : chOuter 0x3D out.rest with
                  | none => simp [h5] at h
                  | some r2 =>
                      simp only [h5] at h
                      cases h6 : chOuter 0x28 r2 with
                      | none => simp [h6] at h
                      | some r3 =>
                          simp only [h6] at h
                          cases h7 : lexNewTok { st with rest := r3 } with
                          | none => simp [h7] at h
                          | some p7 =>
                              rcases p7 with ⟨tok, st1⟩; simp only [h7] at h
                              cases h8 : chOuter 0x3A st1.rest with
                              | none => simp [h8] at h
                              | some r4 =>
                                  simp only [h8] at h
                                  cases h9 : lexPrec r4 with
                                  | none => simp [h9] at h
                                  | some p9 =>
                                      rcases p9 with ⟨p, r5⟩; simp only [h9] at h
                                      cases h10 : chOuter 0x29 r5 with
                                      | none => simp [h10] at h
                                      | some r6 =>
                                          simp only [h10] at h
                                          cases h11 : tokSetPrec tok p { st1 with rest := r6 } with
                                          | none => simp [h11] at h
                                          | some st2 =>
                                              simp only [h11] at h
                                              cases h12 : st2.tokens[tok]? with
                                              | none => simp [h12] at h
                                              | some tk0 =>
                                                  simp only [h12] at h
                                                  split at h
                                                  · cases h
                                                  · cases h13 : stmtGenNotaLoop tok decl.arguments.length out.vars [] none [] st2 with
                                                    | none => simp [h13] at h
                                                    | some quad =>
                                                        rcases quad with ⟨revLits, pend, used, st3⟩
                                                        simp only [h13] at h
                                                        split at h
                                                        · cases h
                                                        · have hpa : ∃ (st4 : SpecByteState) (fLits : List SpecNLit),
                                                              st4.rest = st3.rest ∧
                                                              (st4.tokens[tok]?.bind fun tkFin => some { st4 with
                                                                   tokens := st4.tokens.set tok { tkFin with pref := some st4.prefixes.length }
                                                                   prefixes := st4.prefixes ++ [⟨tid, decl.arguments.length, fLits.reverse⟩] }) = some st' := by
                                                            cases pend with
                                                            | none => dsimp only at h; exact ⟨st3, revLits, rfl, h⟩
                                                            | some pv =>
                                                                dsimp only at h
                                                                cases hip : insertPrecAssoc p true st3 with
                                                                | none => rw [hip] at h; cases h
                                                                | some s4 =>
                                                                    rw [hip] at h; dsimp only at h
                                                                    unfold insertPrecAssoc at hip
                                                                    cases hil : insertPrecAssocList st3.precAssoc p true with
                                                                    | none => rw [hil] at hip; cases hip
                                                                    | some npas =>
                                                                        rw [hil] at hip
                                                                        cases Option.some.inj hip
                                                                        dsimp only at h
                                                                        exact ⟨{ st3 with precAssoc := npas }, .var pv p :: revLits, rfl, h⟩
                                                          obtain ⟨st4, fLits, hst4r, hfin⟩ := hpa
                                                          cases htkf : st4.tokens[tok]? with
                                                          | none => rw [htkf] at hfin; cases hfin
                                                          | some tkFin =>
                                                              rw [htkf] at hfin; cases Option.some.inj hfin
                                                              have hl1 := (lexNamedIdent_spec h1).1
                                                              have hl4 := parseBinders_length_lt h4
                                                              have hl5 := (chOuter_spec (by decide : isSingleDelimByte 0x3D = true) h5).1
                                                              have hl6 := (chOuter_spec (by decide : isSingleDelimByte 0x28 = true) h6).1
                                                              have hl7 := lexNewTok_length_lt h7
                                                              have hl8 := (chOuter_spec (by decide : isSingleDelimByte 0x3A = true) h8).1
                                                              have hl9 := (lexPrec_spec h9).1
                                                              have hl10 := (chOuter_spec (by decide : isSingleDelimByte 0x29 = true) h10).1
                                                              have hl11 := congrArg List.length (tokSetPrec_rest_eq h11)
                                                              have hl13 := stmtGenNotaLoop_length_lt _ _ _ _ _ _ _ _ _ _ _ h13
                                                              dsimp only at hl7 hl11 ⊢; rw [hst4r]; omega

/-- Helper: step function matching the `for item in items` loop of `Math.Env.addNotation`. -/
private def addNotaItemStep (head : String) (item : NLit) (st : Env × Option NLit) :
    Except String (ForInStep (Env × Option NLit)) :=
  match item, st.2 with
  | .const c q, some (.var _) =>
      if (st.1.notation? c).isSome || c == head then
        Except.error s!"{c} follows a variable and is a notation head"
      else
        match st.1.setPrec c q with
        | Except.error err => Except.error err
        | Except.ok v =>
            Except.ok (ForInStep.yield
              ({ v with infixy := if v.infixy.contains c then v.infixy else v.infixy ++ [c] },
               some item))
  | .const c q, _ =>
      match st.1.setPrec c q with
      | Except.error err => Except.error err
      | Except.ok v => Except.ok (ForInStep.yield (v, some item))
  | .var _, _ => Except.ok (ForInStep.yield (st.1, some item))

private def rawNLitToNLit : RawNLit → Option NLit
  | .const m rp =>
      match mathTokens [] [] (inside m) with
      | [c] => some (.const c (rawPrecToPrec rp))
      | _ => none
  | .var v => some (.var v)

private def optPendLit (p : Nat) : Option Nat → List SpecNLit
  | none => []
  | some pv => [.var pv p]

private theorem stmtGenNotaLoop_sound
    {tok nargs p : Nat} {headSym : String} {vars : List (String × Nat)}
    (hpRng : p ≤ precLim ∨ p = precMax) :
    ∀ (revLits : List SpecNLit) (pend : Option Nat) (used : List Nat)
      (st stFin : SpecByteState) (revFin : List SpecNLit) (pendFin : Option Nat) (usedFin : List Nat)
      (env : Env) (prev : Option NLit),
      st.bytesOk = true →
      BytesValid st.rest →
      st.tokMap.lookup headSym = some tok →
      SpecNotationsRel env st.termMap st.tokMap st.tokens st.prefixes st.infixes st.precAssoc →
      used.Nodup →
      (match pend, prev with
       | none, none => True
       | none, some (.const _ _) => True
       | some pv, some (.var pvName) => vars.lookup pvName = some pv ∧ pv < nargs ∧ pv ∈ used
       | _, _ => False) →
      stmtGenNotaLoop tok nargs vars revLits pend used st = some (revFin, pendFin, usedFin, stFin) →
      stFin.rest.length < st.rest.length ∧
      stFin.bytesOk = true ∧
      BytesValid stFin.rest ∧
      stFin.sortMap = st.sortMap ∧ stFin.termMap = st.termMap ∧ stFin.thmNames = st.thmNames ∧
      stFin.nsorts = st.nsorts ∧ stFin.nterms = st.nterms ∧ stFin.nthms = st.nthms ∧
      stFin.delims = st.delims ∧ stFin.coe = st.coe ∧ stFin.termSig = st.termSig ∧ stFin.theory = st.theory ∧
      stFin.prefixes = st.prefixes ∧ stFin.infixes = st.infixes ∧ stFin.precAssoc = st.precAssoc ∧
      (∀ s t, st.tokMap.lookup s = some t → stFin.tokMap.lookup s = some t) ∧
      (∀ u, u ∈ used → u ∈ usedFin) ∧
      (∀ u, u ∈ usedFin → u ∉ used → ∃ x, vars.lookup x = some u ∧ u < nargs) ∧
      ∃ (litsToks : List String) (litsTree : Tree) (rawLits : List RawNLit) (nlits : List NLit)
        (envEnd : Env) (prevEnd : Option NLit) (tailSlits : List SpecNLit),
        Derives mm0Stage1Grammar "nlits" litsToks litsTree ∧
        decodeNLits litsTree = some rawLits ∧
        rawLits.mapM rawNLitToNLit = some nlits ∧
        forIn nlits (env, prev) (addNotaItemStep headSym) = Except.ok (envEnd, prevEnd) ∧
        prevEnd = (nlits.getLast?).or prev ∧
        (match pendFin, prevEnd with
         | none, none => True
         | none, some (.const _ _) => True
         | some pv, some (.var pvName) => vars.lookup pvName = some pv ∧ pv < nargs ∧ pv ∈ usedFin
         | _, _ => False) ∧
        envEnd.left = env.left ∧ envEnd.right = env.right ∧
        envEnd.terms = env.terms ∧ envEnd.coercions = env.coercions ∧
        envEnd.sorts = env.sorts ∧ envEnd.notations = env.notations ∧
        envEnd.infixes = env.infixes ∧ envEnd.assoc = env.assoc ∧
        SpecNotationsRel envEnd stFin.termMap stFin.tokMap stFin.tokens stFin.prefixes stFin.infixes stFin.precAssoc ∧
        revFin = tailSlits.reverse ++ revLits ∧
        (∀ (names : List String),
          (∀ x i, vars.lookup x = some i ↔ names.findIdx? (· == x) = some i) →
          ∃ finalLits : List Lit,
            notationLits names (natToPrec p)
              (match prev with | some (.var pvName) => .var pvName :: nlits | _ => nlits) = .ok finalLits ∧
            SpecLitsRel stFin.tokMap
              (tailSlits ++ optPendLit p pendFin) finalLits ∧
            (∀ i,
              (finalLits.filter fun l => match l with | .var j _ => j == i | .const _ => false).length =
                (if pend = some i then 1 else 0) +
                (if i ∈ usedFin ∧ i ∉ used then 1 else 0))) ∧
        (∀ toks, LexesTo stFin.rest toks → LexesTo st.rest (litsToks ++ ";" :: toks)) := by
  suffices key : ∀ (N : Nat) (revLits : List SpecNLit) (pend : Option Nat) (used : List Nat)
      (st stFin : SpecByteState) (revFin : List SpecNLit) (pendFin : Option Nat) (usedFin : List Nat)
      (env : Env) (prev : Option NLit),
      st.rest.length ≤ N →
      st.bytesOk = true →
      BytesValid st.rest →
      st.tokMap.lookup headSym = some tok →
      SpecNotationsRel env st.termMap st.tokMap st.tokens st.prefixes st.infixes st.precAssoc →
      used.Nodup →
      (match pend, prev with
       | none, none => True
       | none, some (.const _ _) => True
       | some pv, some (.var pvName) => vars.lookup pvName = some pv ∧ pv < nargs ∧ pv ∈ used
       | _, _ => False) →
      stmtGenNotaLoop tok nargs vars revLits pend used st = some (revFin, pendFin, usedFin, stFin) →
      stFin.rest.length < st.rest.length ∧
      stFin.bytesOk = true ∧
      BytesValid stFin.rest ∧
      stFin.sortMap = st.sortMap ∧ stFin.termMap = st.termMap ∧ stFin.thmNames = st.thmNames ∧
      stFin.nsorts = st.nsorts ∧ stFin.nterms = st.nterms ∧ stFin.nthms = st.nthms ∧
      stFin.delims = st.delims ∧ stFin.coe = st.coe ∧ stFin.termSig = st.termSig ∧ stFin.theory = st.theory ∧
      stFin.prefixes = st.prefixes ∧ stFin.infixes = st.infixes ∧ stFin.precAssoc = st.precAssoc ∧
      (∀ s t, st.tokMap.lookup s = some t → stFin.tokMap.lookup s = some t) ∧
      (∀ u, u ∈ used → u ∈ usedFin) ∧
      (∀ u, u ∈ usedFin → u ∉ used → ∃ x, vars.lookup x = some u ∧ u < nargs) ∧
      ∃ (litsToks : List String) (litsTree : Tree) (rawLits : List RawNLit) (nlits : List NLit)
        (envEnd : Env) (prevEnd : Option NLit) (tailSlits : List SpecNLit),
        Derives mm0Stage1Grammar "nlits" litsToks litsTree ∧
        decodeNLits litsTree = some rawLits ∧
        rawLits.mapM rawNLitToNLit = some nlits ∧
        forIn nlits (env, prev) (addNotaItemStep headSym) = Except.ok (envEnd, prevEnd) ∧
        prevEnd = (nlits.getLast?).or prev ∧
        (match pendFin, prevEnd with
         | none, none => True
         | none, some (.const _ _) => True
         | some pv, some (.var pvName) => vars.lookup pvName = some pv ∧ pv < nargs ∧ pv ∈ usedFin
         | _, _ => False) ∧
        envEnd.left = env.left ∧ envEnd.right = env.right ∧
        envEnd.terms = env.terms ∧ envEnd.coercions = env.coercions ∧
        envEnd.sorts = env.sorts ∧ envEnd.notations = env.notations ∧
        envEnd.infixes = env.infixes ∧ envEnd.assoc = env.assoc ∧
        SpecNotationsRel envEnd stFin.termMap stFin.tokMap stFin.tokens stFin.prefixes stFin.infixes stFin.precAssoc ∧
        revFin = tailSlits.reverse ++ revLits ∧
        (∀ (names : List String),
          (∀ x i, vars.lookup x = some i ↔ names.findIdx? (· == x) = some i) →
          ∃ finalLits : List Lit,
            notationLits names (natToPrec p)
              (match prev with | some (.var pvName) => .var pvName :: nlits | _ => nlits) = .ok finalLits ∧
            SpecLitsRel stFin.tokMap
              (tailSlits ++ optPendLit p pendFin) finalLits ∧
            (∀ i,
              (finalLits.filter fun l => match l with | .var j _ => j == i | .const _ => false).length =
                (if pend = some i then 1 else 0) +
                (if i ∈ usedFin ∧ i ∉ used then 1 else 0))) ∧
        (∀ toks, LexesTo stFin.rest toks → LexesTo st.rest (litsToks ++ ";" :: toks)) from
    fun revLits pend used st stFin revFin pendFin usedFin env prev =>
      key st.rest.length revLits pend used st stFin revFin pendFin usedFin env prev (Nat.le_refl _)
  intro N
  induction N with
  | zero =>
      intro revLits pend used st stFin revFin pendFin usedFin env prev hlen _ _ _ _ _ _ hrun
      have hnil : st.rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      unfold stmtGenNotaLoop at hrun
      rw [hnil] at hrun
      simp [chOuter, lexNamedIdent, lexIdent] at hrun
  | succ N ih =>
      intro revLits pend used st stFin revFin pendFin usedFin env prev hlen hbok hbv hheadLook hnotRel hnd hpend hrun
      unfold stmtGenNotaLoop at hrun
      split at hrun
      · next rSemi hsemi =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hrun
          obtain ⟨hlenS, hbvS, hlexS⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hsemi
          have hvp : ValidSpecPrec p := hpRng.elim (fun h => Or.inl (Nat.le_succ_of_le h)) Or.inr
          refine ⟨hlenS, hbok, hbvS hbv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            fun _ _ h => h, fun _ hu => hu, fun _ hu hnu => absurd hu hnu,
            [], .node "nlits_empty" [], [], [], env, prev, [],
            Derives.node ⟨"nlits_empty", "nlits", []⟩ (by rw [stage1_prod_eq]; rfl) [] [] .nil,
            rfl, rfl, rfl, by simp, hpend,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnotRel, by simp, ?_, ?_⟩
          · intro names hnm
            cases pend with
            | none =>
                cases prev with
                | none =>
                    exact ⟨[], rfl, .nil, fun _ => by simp⟩
                | some pr =>
                    cases pr with
                    | var _ => cases hpend
                    | const _ _ =>
                        exact ⟨[], rfl, .nil, fun _ => by simp⟩
            | some pv =>
                cases prev with
                | none => cases hpend
                | some pr =>
                    cases pr with
                    | const _ _ => cases hpend
                    | var pvName =>
                        obtain ⟨hlu, _, _⟩ := hpend
                        have hfi := (hnm pvName pv).mp hlu
                        refine ⟨[.var pv (natToPrec p)], ?_, .var hvp rfl .nil, fun i => ?_⟩
                        · simp [notationLits, hfi]
                        · by_cases hpvi : pv = i
                          · subst hpvi; simp
                          · simp [beq_false_of_ne hpvi, hpvi]
          · intro toks ht; exact hlexS toks ht
      · split at hrun
        · next rLp hlp =>
            split at hrun
            · cases hrun
            · next c st1 hnt =>
                split at hrun
                · cases hrun
                · next rCol hcol =>
                    split at hrun
                    · cases hrun
                    · next q rPr hpr =>
                        split at hrun
                        · cases hrun
                        · next rRp hrp =>
                            split at hrun
                            · cases hrun
                            · next st2 hsp =>
                                obtain ⟨hlenLp, hbvLp, hlexLp⟩ := chOuter_spec (by decide : isSingleDelimByte 0x28 = true) hlp
                                obtain ⟨inner, tokBytes, after, _, hnoDol, _, _, hlenNt, hbvNt, hmtNt, hintEq, hc0, hc1, hlexNt⟩ :=
                                  lexNewTok_spec hnt
                                obtain ⟨hlenCol, hbvCol, hlexCol⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3A = true) hcol
                                obtain ⟨hlenPr, hbvPr, hqRng, pTok, pTree, rp, hpDer, hpDec, hqEq, hlexPr⟩ := lexPrec_spec hpr
                                obtain ⟨hlenRp, hbvRp, hlexRp⟩ := chOuter_spec (by decide : isSingleDelimByte 0x29 = true) hrp
                                let cSym := bytesToRawString tokBytes
                                let mStr := bytesToRawString (0x24 :: inner ++ [0x24])
                                have hbvR1 : BytesValid rLp := hbvLp hbv
                                have ⟨hbvSt1, hmTok⟩ := hbvNt hbvR1
                                have hbvR6 : BytesValid rRp := hbvRp (hbvPr (hbvCol hbvSt1))
                                have hintEq' : internTok cSym { st with rest := rRp } = (c, { st1 with rest := rRp }) :=
                                  internTok_with_rest hintEq
                                obtain ⟨env1, hsetPrecOk, h2rest, h2bok, h2s, h2t, h2th, h2ns, h2nt, h2nth, h2del, h2coe, h2tsig, h2thy,
                                  h2pref, h2inf, h2pa, h2cLook, ⟨tk2, htk2, htk2Sym, htk2Prec, htk2PrefIff, _, _⟩, h2mono, hnotRel1⟩ :=
                                  internAndSetPrec_refines (st := { st with rest := rRp }) hnotRel ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hqRng hintEq' hc0 hc1 hsp
                                have hheadLook2 : st2.tokMap.lookup headSym = some tok := h2mono headSym tok hheadLook
                                have h2rest' : st2.rest = rRp := h2rest
                                have h2bok' : st2.bytesOk = true := h2bok.trans hbok
                                have h2lenLt : st2.rest.length ≤ N := by rw [h2rest']; dsimp only at hlenNt; omega
                                rcases setPrec_fields hsetPrecOk with ⟨h1L, h1R, _, h1N, h1I, h1A, h1T, h1C, h1S⟩
                                have hpcDer : Derives mm0Stage1Grammar "prec_const" ["(", mStr, ":", pTok, ")"]
                                    (.node "prec_const_one" [.leaf "math_tok" mStr, pTree]) :=
                                  Derives.node ⟨"prec_const_one", "prec_const", [.lit "(", .tok "math_tok", .lit ":", .nt "prec", .lit ")"]⟩
                                    (by rw [stage1_prod_eq]; rfl) _ _
                                    (.lit "(" (.tok "math_tok" mStr
                                      (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                      (by simpa [mm0Stage1Grammar, inSortUtf8, mStr] using hmTok)
                                      (.lit ":" (.nt "prec" hpDer (.lit ")" .nil)))))
                                have hnlDer : Derives mm0Stage1Grammar "nlit" ["(", mStr, ":", pTok, ")"]
                                    (.node "nlit_const" [.node "prec_const_one" [.leaf "math_tok" mStr, pTree]]) :=
                                  Derives.node ⟨"nlit_const", "nlit", [.nt "prec_const"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
                                    (di_nt_last hpcDer)
                                cases pend with
                                | none =>
                                    have hnotRel1' : SpecNotationsRel env1 st2.termMap st2.tokMap st2.tokens st2.prefixes st2.infixes st2.precAssoc := by
                                      rw [h2t]; exact hnotRel1
                                    obtain ⟨hlenRec, hbokRec, hbvRec, hFs, hFt, hFth, hFns, hFnt, hFnth, hFdel, hFcoe, hFtsig, hFthy,
                                      hFpref, hFinf, hFpa, hFmono, hFusedSub, hFusedNew,
                                      litsToks', litsTree', rawLits', nlits', envEnd, prevEnd, tailSlits',
                                      hlDer', hlDec', hmapM', hfor', hprevEnd', hpendFin',
                                      heL', heR', heT', heC', heS', heN', heI', heA', hnotRelEnd, hrevFin', hnamesRec, hlexRec⟩ :=
                                      ih (.const c :: revLits) none used st2 stFin revFin pendFin usedFin env1
                                        (some (.const cSym (natToPrec q)))
                                        h2lenLt h2bok' (h2rest' ▸ hbvR6) hheadLook2 hnotRel1' hnd trivial hrun
                                    have hforFull : forIn (.const cSym (natToPrec q) :: nlits') (env, prev) (addNotaItemStep headSym) =
                                        Except.ok (envEnd, prevEnd) := by
                                      rw [List.forIn_cons]
                                      have hstep : addNotaItemStep headSym (.const cSym (natToPrec q)) (env, prev) =
                                          Except.ok (ForInStep.yield (env1, some (.const cSym (natToPrec q)))) := by
                                        cases prev with
                                        | none => simp [addNotaItemStep, hsetPrecOk]
                                        | some pr =>
                                            cases pr with
                                            | var _ => cases hpend
                                            | const _ _ => simp [addNotaItemStep, hsetPrecOk]
                                      rw [hstep]; exact hfor'
                                    have hprevEndEq : prevEnd = ((.const cSym (natToPrec q) :: nlits').getLast?).or prev := by
                                      rw [hprevEnd']
                                      cases nlits' with
                                      | nil => rfl
                                      | cons x xs => simp [List.getLast?_cons, Option.or]
                                    refine ⟨by rw [h2rest'] at hlenRec; dsimp only at hlenNt; omega, hbokRec, hbvRec,
                                      hFs.trans h2s, hFt.trans h2t, hFth.trans h2th,
                                      hFns.trans h2ns, hFnt.trans h2nt, hFnth.trans h2nth,
                                      hFdel.trans h2del, hFcoe.trans h2coe, hFtsig.trans h2tsig, hFthy.trans h2thy,
                                      hFpref.trans h2pref, hFinf.trans h2inf, hFpa.trans h2pa,
                                      fun s t hl => hFmono s t (h2mono s t hl),
                                      hFusedSub, hFusedNew,
                                      ["(", mStr, ":", pTok, ")"] ++ litsToks',
                                      .node "nlits_more" [.node "nlit_const" [.node "prec_const_one" [.leaf "math_tok" mStr, pTree]], litsTree'],
                                      .const mStr rp :: rawLits',
                                      .const cSym (natToPrec q) :: nlits',
                                      envEnd, prevEnd, .const c :: tailSlits',
                                      Derives.node ⟨"nlits_more", "nlits", [.nt "nlit", .nt "nlits"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
                                        (.nt "nlit" hnlDer (di_nt_last hlDer')),
                                      by simp [decodeNLits, decodeNLit, decodePrecConst, decodeLeaf, hpDec, hlDec'],
                                      by simp only [List.mapM_cons, rawNLitToNLit, hqEq, hmapM', cSym, mStr, bind, Option.bind, pure]; rw [hmtNt],
                                      hforFull, hprevEndEq, hpendFin',
                                      heL'.trans h1L, heR'.trans h1R, heT'.trans h1T, heC'.trans h1C, heS'.trans h1S,
                                      heN'.trans h1N, heI'.trans h1I, heA'.trans h1A,
                                      hnotRelEnd, by rw [hrevFin', List.reverse_cons, List.append_assoc]; rfl, ?_, ?_⟩
                                    · intro names hnm
                                      obtain ⟨finalLits', hnlRec, hslRec, hcntRec⟩ := hnamesRec names hnm
                                      have hcIff : ∀ s, stFin.tokMap.lookup s = some c ↔ s = cSym :=
                                        fun s => ⟨fun hs => hnotRelEnd.tokMapInj s cSym c hs (hFmono cSym c h2cLook),
                                          fun heq => heq ▸ hFmono cSym c h2cLook⟩
                                      cases prev with
                                      | none =>
                                          refine ⟨.const cSym :: finalLits', ?_, .const hcIff hslRec, fun i => ?_⟩
                                          · simp [notationLits, hnlRec]
                                          · simpa using hcntRec i
                                      | some pr =>
                                          cases pr with
                                          | var _ => cases hpend
                                          | const _ _ =>
                                              refine ⟨.const cSym :: finalLits', ?_, .const hcIff hslRec, fun i => ?_⟩
                                              · simp [notationLits, hnlRec]
                                              · simpa using hcntRec i
                                    · intro toks ht
                                      have hlex2 : LexesTo rRp (litsToks' ++ ";" :: toks) := h2rest' ▸ hlexRec toks ht
                                      have hlp0 := hlexNt _ (hlexCol _ (hlexPr _ (hlexRp _ hlex2)))
                                      dsimp only at hlp0
                                      have hlp1 := hlexLp _ hlp0
                                      have h40 : bytesToRawString [0x28] = "(" := rfl
                                      have h58 : bytesToRawString [0x3A] = ":" := rfl
                                      have h41 : bytesToRawString [0x29] = ")" := rfl
                                      rw [h40, h58, h41] at hlp1
                                      simpa [mStr, List.cons_append, List.append_assoc] using hlp1
                                | some pv =>
                                    cases prev with
                                    | none => cases hpend
                                    | some pr =>
                                        cases pr with
                                        | const _ _ => cases hpend
                                        | var pvName =>
                                            obtain ⟨hpvLu, hpvLt, hpvUsed⟩ := hpend
                                            by_cases hq : q ≤ precLim
                                            · simp only [hq, ↓reduceIte] at hrun
                                              by_cases hct : (c == tok) = true
                                              · simp [hct] at hrun
                                              · simp only [hct, Bool.false_eq_true, ↓reduceIte] at hrun
                                                rw [htk2] at hrun; dsimp only at hrun
                                                by_cases hnp : tk2.pref.isSome = true
                                                · simp [hnp] at hrun
                                                · simp only [hnp, Bool.false_eq_true, ↓reduceIte] at hrun
                                                  have hcNeTok : c ≠ tok := fun heq => hct (beq_iff_eq.mpr heq)
                                                  have hcSymNeHead : cSym ≠ headSym := by
                                                    intro heq; rw [heq, hheadLook2] at h2cLook
                                                    exact hcNeTok (Option.some.inj h2cLook).symm
                                                  have hcNotNota0 : (env.notation? cSym).isSome = false := by
                                                    cases hn0 : (env.notation? cSym).isSome with
                                                    | false => rfl
                                                    | true =>
                                                        exfalso
                                                        have hn1 : (env1.notation? cSym).isSome = true := by
                                                          unfold Env.notation? at hn0 ⊢; rw [h1N]; exact hn0
                                                        exact hnp (htk2PrefIff.mpr hn1)
                                                  let env2 : Env := { env1 with infixy := if env1.infixy.contains cSym then env1.infixy else env1.infixy ++ [cSym] }
                                                  have hnotRel2 : SpecNotationsRel env2 st2.termMap st2.tokMap
                                                      (st2.tokens.set c { tk2 with iny := true }) st2.prefixes st2.infixes st2.precAssoc := by
                                                    rw [h2t]; exact notationsRel_markInfixy hnotRel1 h2cLook htk2 htk2Sym htk2Prec
                                                  let st3 := { st2 with tokens := st2.tokens.set c { tk2 with iny := true } }
                                                  obtain ⟨hlenRec, hbokRec, hbvRec, hFs, hFt, hFth, hFns, hFnt, hFnth, hFdel, hFcoe, hFtsig, hFthy,
                                                    hFpref, hFinf, hFpa, hFmono, hFusedSub, hFusedNew,
                                                    litsToks', litsTree', rawLits', nlits', envEnd, prevEnd, tailSlits',
                                                    hlDer', hlDec', hmapM', hfor', hprevEnd', hpendFin',
                                                    heL', heR', heT', heC', heS', heN', heI', heA', hnotRelEnd, hrevFin', hnamesRec, hlexRec⟩ :=
                                                    ih (.const c :: .var pv (q + 1) :: revLits) none used st3 stFin revFin pendFin usedFin env2
                                                      (some (.const cSym (natToPrec q)))
                                                      h2lenLt h2bok' (h2rest' ▸ hbvR6) hheadLook2 hnotRel2 hnd trivial hrun
                                                  have hforFull : forIn (.const cSym (natToPrec q) :: nlits') (env, some (.var pvName))
                                                      (addNotaItemStep headSym) = Except.ok (envEnd, prevEnd) := by
                                                    rw [List.forIn_cons]
                                                    have hstep : addNotaItemStep headSym (.const cSym (natToPrec q)) (env, some (.var pvName)) =
                                                        Except.ok (ForInStep.yield (env2, some (.const cSym (natToPrec q)))) := by
                                                      simp [addNotaItemStep, hcNotNota0, beq_false_of_ne hcSymNeHead, hsetPrecOk, env2]
                                                    rw [hstep]; exact hfor'
                                                  have hprevEndEq : prevEnd = ((.const cSym (natToPrec q) :: nlits').getLast?).or (some (.var pvName)) := by
                                                    rw [hprevEnd']
                                                    cases nlits' with
                                                    | nil => rfl
                                                    | cons x xs => simp [List.getLast?_cons, Option.or]
                                                  have hqNat : natToPrec q = .num q := natToPrec_of_le_lim (Nat.le_succ_of_le hq)
                                                  have hq1Nat : natToPrec (q + 1) = .num (q + 1) := by
                                                    unfold natToPrec
                                                    have hne : q + 1 ≠ precMax := by unfold precLim precMax at *; omega
                                                    simp [hne]
                                                  have hq1Valid : ValidSpecPrec (q + 1) := Or.inl (Nat.add_le_add_right hq 1)
                                                  refine ⟨by dsimp only [st3] at hlenRec; rw [h2rest'] at hlenRec; dsimp only at hlenNt; omega, hbokRec, hbvRec,
                                                    hFs.trans h2s, hFt.trans h2t, hFth.trans h2th,
                                                    hFns.trans h2ns, hFnt.trans h2nt, hFnth.trans h2nth,
                                                    hFdel.trans h2del, hFcoe.trans h2coe, hFtsig.trans h2tsig, hFthy.trans h2thy,
                                                    hFpref.trans h2pref, hFinf.trans h2inf, hFpa.trans h2pa,
                                                    fun s t hl => hFmono s t (h2mono s t hl),
                                                    hFusedSub, hFusedNew,
                                                    ["(", mStr, ":", pTok, ")"] ++ litsToks',
                                                    .node "nlits_more" [.node "nlit_const" [.node "prec_const_one" [.leaf "math_tok" mStr, pTree]], litsTree'],
                                                    .const mStr rp :: rawLits',
                                                    .const cSym (natToPrec q) :: nlits',
                                                    envEnd, prevEnd, .var pv (q + 1) :: .const c :: tailSlits',
                                                    Derives.node ⟨"nlits_more", "nlits", [.nt "nlit", .nt "nlits"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
                                                      (.nt "nlit" hnlDer (di_nt_last hlDer')),
                                                    by simp [decodeNLits, decodeNLit, decodePrecConst, decodeLeaf, hpDec, hlDec'],
                                                    by simp only [List.mapM_cons, rawNLitToNLit, hqEq, hmapM', cSym, mStr, bind, Option.bind, pure]; rw [hmtNt],
                                                    hforFull, hprevEndEq, hpendFin',
                                                    heL'.trans h1L, heR'.trans h1R, heT'.trans h1T, heC'.trans h1C, heS'.trans h1S,
                                                    heN'.trans h1N, heI'.trans h1I, heA'.trans h1A,
                                                    hnotRelEnd, by rw [hrevFin']; simp [List.append_assoc], ?_, ?_⟩
                                                  · intro names hnm
                                                    obtain ⟨finalLits', hnlRec, hslRec, hcntRec⟩ := hnamesRec names hnm
                                                    have hfi := (hnm pvName pv).mp hpvLu
                                                    have hcIff : ∀ s, stFin.tokMap.lookup s = some c ↔ s = cSym :=
                                                      fun s => ⟨fun hs => hnotRelEnd.tokMapInj s cSym c hs (hFmono cSym c h2cLook),
                                                        fun heq => heq ▸ hFmono cSym c h2cLook⟩
                                                    refine ⟨.var pv (.num (q + 1)) :: .const cSym :: finalLits', ?_,
                                                      .var hq1Valid hq1Nat (.const hcIff hslRec), fun i => ?_⟩
                                                    · simp [notationLits, hfi, hqNat, hnlRec]
                                                    · have hci := hcntRec i
                                                      simp only [reduceCtorEq, ↓reduceIte, Nat.zero_add] at hci
                                                      by_cases hpvi : pv = i
                                                      · subst hpvi; simp [hci, Nat.add_comm]
                                                      · simp [beq_false_of_ne hpvi, hpvi, hci]
                                                  · intro toks ht
                                                    have hlex2 : LexesTo rRp (litsToks' ++ ";" :: toks) := h2rest' ▸ hlexRec toks ht
                                                    have hlp0 := hlexNt _ (hlexCol _ (hlexPr _ (hlexRp _ hlex2)))
                                                    dsimp only at hlp0
                                                    have hlp1 := hlexLp _ hlp0
                                                    have h40 : bytesToRawString [0x28] = "(" := rfl
                                                    have h58 : bytesToRawString [0x3A] = ":" := rfl
                                                    have h41 : bytesToRawString [0x29] = ")" := rfl
                                                    rw [h40, h58, h41] at hlp1
                                                    simpa [mStr, List.cons_append, List.append_assoc] using hlp1
                                            · simp [hq] at hrun
        · split at hrun
          · cases hrun
          · next vname rVar hid =>
              cases hlu : vars.lookup vname with
              | none => rw [hlu] at hrun; cases hrun
              | some v =>
                  rw [hlu] at hrun; dsimp only at hrun
                  by_cases hok : (v < nargs && !used.contains v) = true
                  · simp only [hok, ↓reduceIte] at hrun
                    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
                    obtain ⟨hvLt, hvNotUsed⟩ := hok
                    have hvNotMem : v ∉ used := fun hm =>
                      absurd (List.elem_eq_true_of_mem hm) (by simpa using hvNotUsed)
                    obtain ⟨hlenId, hbvId, hvIdTok, hlexId⟩ := lexNamedIdent_spec hid
                    have hnd1 : (v :: used).Nodup := List.nodup_cons.mpr ⟨hvNotMem, hnd⟩
                    let revLitsNext := match pend with | none => revLits | some pv => .var pv precMax :: revLits
                    obtain ⟨hlenRec, hbokRec, hbvRec, hFs, hFt, hFth, hFns, hFnt, hFnth, hFdel, hFcoe, hFtsig, hFthy,
                      hFpref, hFinf, hFpa, hFmono, hFusedSub, hFusedNew,
                      litsToks', litsTree', rawLits', nlits', envEnd, prevEnd, tailSlits',
                      hlDer', hlDec', hmapM', hfor', hprevEnd', hpendFin',
                      heL', heR', heT', heC', heS', heN', heI', heA', hnotRelEnd, hrevFin', hnamesRec, hlexRec⟩ :=
                      ih revLitsNext
                        (some v) (v :: used) { st with rest := rVar } stFin revFin pendFin usedFin env
                        (some (.var vname)) (by dsimp only; omega) hbok (hbvId hbv) hheadLook hnotRel hnd1
                        ⟨hlu, hvLt, List.mem_cons_self⟩ hrun
                    have hnlDer : Derives mm0Stage1Grammar "nlit" [vname] (.node "nlit_var" [.leaf "id_tok" vname]) :=
                      Derives.node ⟨"nlit_var", "nlit", [.tok "id_tok"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
                        (.tok "id_tok" vname (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                          (by simp [mm0Stage1Grammar, inSortUtf8, hvIdTok]) .nil)
                    have hforFull : forIn (.var vname :: nlits') (env, prev) (addNotaItemStep headSym) =
                        Except.ok (envEnd, prevEnd) := by
                      rw [List.forIn_cons]; simp [addNotaItemStep]; exact hfor'
                    have hprevEndEq : prevEnd = ((.var vname :: nlits').getLast?).or prev := by
                      rw [hprevEnd']
                      cases nlits' with
                      | nil => rfl
                      | cons x xs => simp [List.getLast?_cons, Option.or]
                    have hvInFin : v ∈ usedFin := hFusedSub v List.mem_cons_self
                    let tailSlitsFull := match pend with | none => tailSlits' | some pv => .var pv precMax :: tailSlits'
                    refine ⟨by dsimp only at hlenRec; omega, hbokRec, hbvRec,
                      hFs, hFt, hFth, hFns, hFnt, hFnth, hFdel, hFcoe, hFtsig, hFthy, hFpref, hFinf, hFpa, hFmono,
                      fun u hu => hFusedSub u (List.mem_cons_of_mem _ hu),
                      fun u hu hnu => by
                        by_cases huv : u = v
                        · subst huv; exact ⟨vname, hlu, hvLt⟩
                        · exact hFusedNew u hu (fun hm => by
                            rcases List.mem_cons.mp hm with rfl | hm'
                            · exact huv rfl
                            · exact hnu hm'),
                      vname :: litsToks',
                      .node "nlits_more" [.node "nlit_var" [.leaf "id_tok" vname], litsTree'],
                      .var vname :: rawLits',
                      .var vname :: nlits',
                      envEnd, prevEnd,
                      tailSlitsFull,
                      Derives.node ⟨"nlits_more", "nlits", [.nt "nlit", .nt "nlits"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
                        (.nt "nlit" hnlDer (di_nt_last hlDer')),
                      by simp [decodeNLits, decodeNLit, decodeLeaf, hlDec'],
                      by simp [rawNLitToNLit, hmapM'],
                      hforFull, hprevEndEq, hpendFin',
                      heL', heR', heT', heC', heS', heN', heI', heA',
                      hnotRelEnd, ?_, ?_, ?_⟩
                    · cases pend with
                      | none => exact hrevFin'
                      | some pv =>
                          dsimp only [tailSlitsFull]
                          rw [hrevFin']; dsimp only [revLitsNext]; rw [List.reverse_cons, List.append_assoc]; rfl
                    · intro names hnm
                      obtain ⟨finalLits', hnlRec, hslRec, hcntRec⟩ := hnamesRec names hnm
                      cases pend with
                      | none =>
                          dsimp only [tailSlitsFull]
                          have hcntNone : ∀ i,
                              (finalLits'.filter fun l => match l with | .var j _ => j == i | .const _ => false).length =
                              (if (none : Option Nat) = some i then 1 else 0) + (if i ∈ usedFin ∧ i ∉ used then 1 else 0) := by
                            intro i
                            have hci := hcntRec i
                            by_cases hiv : i = v
                            · subst hiv; simp [hvInFin, hvNotMem] at hci ⊢; exact hci
                            · have hm : (i ∈ v :: used) ↔ i ∈ used := by simp [hiv]
                              simp [Ne.symm hiv, hm] at hci ⊢; exact hci
                          cases prev with
                          | none => exact ⟨finalLits', hnlRec, hslRec, hcntNone⟩
                          | some pr =>
                              cases pr with
                              | var _ => cases hpend
                              | const _ _ => exact ⟨finalLits', hnlRec, hslRec, hcntNone⟩
                      | some pv =>
                          dsimp only [tailSlitsFull]
                          cases prev with
                          | none => cases hpend
                          | some pr =>
                              cases pr with
                              | const _ _ => cases hpend
                              | var pvName =>
                                  obtain ⟨hpvLu, _, hpvUsed⟩ := hpend
                                  have hpvNeV : pv ≠ v := fun heq => hvNotMem (heq ▸ hpvUsed)
                                  have hfi := (hnm pvName pv).mp hpvLu
                                  refine ⟨.var pv .max :: finalLits', ?_,
                                    .var (Or.inr rfl) (rfl : natToPrec precMax = .max) hslRec, fun i => ?_⟩
                                  · conv_lhs => unfold notationLits
                                    simp only [hfi, bind, Except.bind, pure, Except.pure, hnlRec]
                                  · have hci := hcntRec i
                                    by_cases hpvi : pv = i
                                    · subst hpvi
                                      simp [hpvNeV.symm, hpvUsed] at hci ⊢; omega
                                    · by_cases hiv : i = v
                                      · subst hiv
                                        simp [beq_false_of_ne hpvi, hpvi, hvInFin, hvNotMem] at hci ⊢; omega
                                      · have hm : (i ∈ v :: used) ↔ i ∈ used := by simp [hiv]
                                        simp [beq_false_of_ne hpvi, hpvi, Ne.symm hiv, hm] at hci ⊢; omega
                    · intro toks ht
                      exact hlexId _ (hlexRec toks ht)
                  · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

/-- **Soundness of `stmtGenNota`** (`MM0Spec.module` lines 1882–1962) against Stage 1
`statement_notation` and Stage 2 `StepStmt.notation_` (`Math.Env.addNotation`). -/
theorem stmtGenNota_sound
    {senv : SpecDeclEnv} {st st' : SpecByteState}
    (href : SpecStateRefines senv st)
    (hbok : st.bytesOk = true)
    (hrun : stmtGenNota st = some st') :
    ∃ senv' stmt stmtToks stmtTree,
      st'.rest.length < st.rest.length ∧
      st'.bytesOk = true ∧
      Derives mm0Stage1Grammar "statement" ("notation" :: stmtToks) stmtTree ∧
      decodeStmt stmtTree = some stmt ∧
      StepStmt senv stmt senv' none ∧
      SpecStateRefines senv' st' ∧
      (∀ toks, LexesTo st'.rest toks → LexesTo st.rest (stmtToks ++ toks)) := by
  have hbv0 : BytesValid st.rest := href.bytesValid hbok
  unfold stmtGenNota at hrun
  simp only [bind, Option.bind, pure] at hrun
  cases hid : lexNamedIdent st.rest with
  | none => simp [hid] at hrun
  | some p1 =>
      rcases p1 with ⟨fname, r1⟩; simp only [hid] at hrun
      cases htf : st.termMap.lookup fname with
      | none => simp [htf] at hrun
      | some tid =>
          simp only [htf] at hrun
          cases htsig : st.termSig tid with
          | none => simp [htsig] at hrun
          | some decl =>
              simp only [htsig] at hrun
              cases hbdr : parseBinders st .term decl.arguments (some (decl.resultSort, decl.dependencies)) r1 with
              | none => simp [hbdr] at hrun
              | some out =>
                  simp only [hbdr] at hrun
                  cases heqCh : chOuter 0x3D out.rest with
                  | none => simp [heqCh] at hrun
                  | some r2 =>
                      simp only [heqCh] at hrun
                      cases hlpCh : chOuter 0x28 r2 with
                      | none => simp [hlpCh] at hrun
                      | some r3 =>
                          simp only [hlpCh] at hrun
                          cases hnt : lexNewTok { st with rest := r3 } with
                          | none => simp [hnt] at hrun
                          | some p7 =>
                              rcases p7 with ⟨tok, st1⟩; simp only [hnt] at hrun
                              cases hcolCh : chOuter 0x3A st1.rest with
                              | none => simp [hcolCh] at hrun
                              | some r4 =>
                                  simp only [hcolCh] at hrun
                                  cases hpr : lexPrec r4 with
                                  | none => simp [hpr] at hrun
                                  | some p9 =>
                                      rcases p9 with ⟨p, r5⟩; simp only [hpr] at hrun
                                      cases hrpCh : chOuter 0x29 r5 with
                                      | none => simp [hrpCh] at hrun
                                      | some r6 =>
                                          simp only [hrpCh] at hrun
                                          cases hsp : tokSetPrec tok p { st1 with rest := r6 } with
                                          | none => simp [hsp] at hrun
                                          | some st2 =>
                                              simp only [hsp] at hrun
                                              cases htk0 : st2.tokens[tok]? with
                                              | none => simp [htk0] at hrun
                                              | some tk0 =>
                                                  simp only [htk0] at hrun
                                                  by_cases hbad0 : (tk0.pref.isSome || tk0.inf.isSome || tk0.iny) = true
                                                  · simp [hbad0] at hrun
                                                  · simp only [hbad0, Bool.false_eq_true, ↓reduceIte] at hrun
                                                    cases hloop : stmtGenNotaLoop tok decl.arguments.length out.vars [] none [] st2 with
                                                    | none => simp [hloop] at hrun
                                                    | some quad =>
                                                        rcases quad with ⟨revLits, pend, used, st3⟩
                                                        simp only [hloop] at hrun
                                                        by_cases hallUsed : checkAllUsed 0 decl.arguments.length used = true
                                                        · simp only [hallUsed, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
                                                          obtain ⟨hlenId, hbvId, hfIdTok, hlexId⟩ := lexNamedIdent_spec hid
                                                          have hbvR1 : BytesValid r1 := hbvId hbv0
                                                          obtain ⟨hlenBdr, hbvOut, grpToks, grpTree, groups, bout,
                                                            hgrpDer, hgrpDec, hvEq, _, _, _, hnoHyp, _, hbElab,
                                                            rs, rds, hretEq, aToks, aTree, arrow, extraBs, extraSigs, rsName,
                                                            haDer, haDec, haElab, hcat, _, _, _, haLex⟩ :=
                                                            parseBinders_sound href .term decl.arguments
                                                              (some (decl.resultSort, decl.dependencies)) hbvR1 hbdr
                                                          obtain ⟨hlenEq, hbvEq, hlexEq⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3D = true) heqCh
                                                          obtain ⟨hlenLp, hbvLp, hlexLp⟩ := chOuter_spec (by decide : isSingleDelimByte 0x28 = true) hlpCh
                                                          obtain ⟨inner, tokBytes, after, _, hnoDol, _, _, hlenNt, hbvNt, hmtNt, hintEq, ht0, ht1, hlexNt⟩ :=
                                                            lexNewTok_spec hnt
                                                          obtain ⟨hlenCol, hbvCol, hlexCol⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3A = true) hcolCh
                                                          obtain ⟨hlenPr, hbvPr, hpRng, pTok, pTree, rp, hpDer, hpDec, hpEq, hlexPr⟩ := lexPrec_spec hpr
                                                          obtain ⟨hlenRp, hbvRp, hlexRp⟩ := chOuter_spec (by decide : isSingleDelimByte 0x29 = true) hrpCh
                                                          let headSym := bytesToRawString tokBytes
                                                          let headMath := bytesToRawString (0x24 :: inner ++ [0x24])
                                                          have hbvR3 : BytesValid r3 := hbvLp (hbvEq hbvOut)
                                                          have ⟨hbvSt1, hmTokHead⟩ := hbvNt hbvR3
                                                          have hbvR6 : BytesValid r6 := hbvRp (hbvPr (hbvCol hbvSt1))
                                                          have hintEq' : internTok headSym { st with rest := r6 } = (tok, { st1 with rest := r6 }) :=
                                                            internTok_with_rest hintEq
                                                          obtain ⟨env1, hsetPrec0, h2rest, h2bok, h2s, h2t, h2th, h2ns, h2nt, h2nth,
                                                            h2del, h2coe, h2tsig, h2thy, h2pref, h2inf, h2pa, h2tokLook,
                                                            ⟨tk2, htk2, htk2Sym, htk2Prec, htk2PrefIff, htk2InfIff, htk2InyIff⟩,
                                                            h2mono, hnotRel1⟩ :=
                                                            internAndSetPrec_refines (st := { st with rest := r6 }) href.notas ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hpRng hintEq' ht0 ht1 hsp
                                                          rw [htk2] at htk0; cases Option.some.inj htk0
                                                          rcases setPrec_fields hsetPrec0 with ⟨h1L, h1R, h1Iny, h1N, h1I, _, h1T, h1C, h1S⟩
                                                          have htkPrefNone : tk0.pref = none := by
                                                            cases h : tk0.pref with | none => rfl | some _ => exact absurd (by simp [h]) hbad0
                                                          have htkInfNone : tk0.inf = none := by
                                                            cases h : tk0.inf with | none => rfl | some _ => exact absurd (by simp [h]) hbad0
                                                          have htkInyFalse : tk0.iny = false := by
                                                            cases h : tk0.iny with | false => rfl | true => exact absurd (by simp [h]) hbad0
                                                          have hnewHeadOk : senv.mathEnv.newHead headSym = .ok () := by
                                                            have hn0 : senv.mathEnv.notation? headSym = none := by
                                                              cases h : senv.mathEnv.notation? headSym with
                                                              | none => rfl
                                                              | some _ =>
                                                                  have h1 : (env1.notation? headSym).isSome = true := by
                                                                    unfold Env.notation? at h ⊢; rw [h1N, h]; rfl
                                                                  have h2 := htk2PrefIff.mpr h1; simp [htkPrefNone] at h2
                                                            have hi0 : senv.mathEnv.infix? headSym = none := by
                                                              cases h : senv.mathEnv.infix? headSym with
                                                              | none => rfl
                                                              | some _ =>
                                                                  have h1 : (env1.infix? headSym).isSome = true := by
                                                                    unfold Env.infix? at h ⊢; rw [h1I, h]; rfl
                                                                  have h2 := htk2InfIff.mpr h1; simp [htkInfNone] at h2
                                                            have hy0 : senv.mathEnv.infixy.contains headSym = false := by
                                                              cases h : senv.mathEnv.infixy.contains headSym with
                                                              | false => rfl
                                                              | true =>
                                                                  have h2 := htk2InyIff.mpr (h1Iny ▸ List.mem_of_elem_eq_true h)
                                                                  rw [htkInyFalse] at h2; cases h2
                                                            unfold Env.newHead Env.isHead; rw [hn0, hi0, hy0]; rfl
                                                          have h2bok' : st2.bytesOk = true := h2bok.trans hbok
                                                          have h2rest' : st2.rest = r6 := h2rest
                                                          have hnotRel1' : SpecNotationsRel env1 st2.termMap st2.tokMap st2.tokens st2.prefixes st2.infixes st2.precAssoc := by
                                                            rw [h2t]; exact hnotRel1
                                                          obtain ⟨hlenLoop, hbok3, hbv3, h3s, h3t, h3th, h3ns, h3nt, h3nth,
                                                            h3del, h3coe, h3tsig, h3thy, h3pref, h3inf, h3pa, h3mono, _, h3usedNew,
                                                            litsToks, litsTree, rawLits, nlits, env2, prevEnd, tailSlits,
                                                            hlDer, hlDec, hmapM, hfor2, hprevEnd, hpendFin,
                                                            h2L, h2R, h2T, h2C, h2S, h2N, h2I, h2A, hnotRel3, hrevFin, hnamesLoop, hlexLoop⟩ :=
                                                            stmtGenNotaLoop_sound hpRng [] none [] st2 st3 revLits pend used env1 none
                                                              h2bok' (h2rest' ▸ hbvR6) h2tokLook hnotRel1' List.nodup_nil trivial hloop
                                                          -- Coverage from checkAllUsed -> notationVarNames & extraBs = []
                                                          have hallHit : ∀ i, i < decl.arguments.length → ∃ x, bout.varIdx.lookup x = some i := by
                                                            intro i hi
                                                            have hmemU : i ∈ used := checkAllUsed_spec 0 decl.arguments.length used hallUsed i (Nat.zero_le _) hi
                                                            obtain ⟨x, hx, _⟩ := h3usedNew i hmemU (by simp)
                                                            exact ⟨x, (hvEq x).trans hx⟩
                                                          obtain ⟨hnargsLe, hnotaBuild⟩ :=
                                                            elabVarBinders_allIdx_notationVarNames hbElab hnoHyp hallHit
                                                          have hlenCat : bout.formalCtx.length + extraBs.length = decl.arguments.length := by
                                                            have := congrArg List.length hcat; simpa using this
                                                          have hformalEq : decl.arguments.length = bout.formalCtx.length := by omega
                                                          have hextraNil : extraBs = [] := List.eq_nil_of_length_eq_zero (by omega)
                                                          subst hextraNil
                                                          obtain ⟨names, hnotaNames, hnamesLen, _, hnamesLookup⟩ := hnotaBuild hformalEq
                                                          have harrowSing : ∃ rdsNames, arrow = [.type rsName rdsNames] := by
                                                            cases arrow with
                                                            | nil => simp [elabTermArrow] at haElab
                                                            | cons a0 ar =>
                                                                cases a0 with
                                                                | formula _ => simp [elabTermArrow] at haElab
                                                                | type s0 d0 =>
                                                                    cases ar with
                                                                    | nil =>
                                                                        unfold elabTermArrow at haElab
                                                                        simp only [bind, Option.bind, pure] at haElab
                                                                        cases hs0 : senv.sortIdx.lookup s0 with
                                                                        | none => rw [hs0] at haElab; cases haElab
                                                                        | some _ =>
                                                                            rw [hs0] at haElab
                                                                            cases hd0 : resolveDeps _ d0 with
                                                                            | none => rw [hd0] at haElab; cases haElab
                                                                            | some _ =>
                                                                                rw [hd0] at haElab
                                                                                simp only [Option.some.injEq, Prod.mk.injEq] at haElab
                                                                                rcases haElab with ⟨_, _, _, rfl, _⟩
                                                                                exact ⟨d0, rfl⟩
                                                                    | cons a1 ar' =>
                                                                        unfold elabTermArrow at haElab
                                                                        simp only [bind, Option.bind, pure] at haElab
                                                                        cases hs0 : senv.sortIdx.lookup s0 with
                                                                        | none => rw [hs0] at haElab; cases haElab
                                                                        | some _ =>
                                                                            rw [hs0] at haElab
                                                                            cases hd0 : resolveDeps _ d0 with
                                                                            | none => rw [hd0] at haElab; cases haElab
                                                                            | some _ =>
                                                                                rw [hd0] at haElab
                                                                                cases hrecA : elabTermArrow senv.sortIdx _ (a1 :: ar') with
                                                                                | none => rw [hrecA] at haElab; cases haElab
                                                                                | some q =>
                                                                                    rw [hrecA] at haElab
                                                                                    simp only [Option.some.injEq, Prod.mk.injEq] at haElab
                                                                                    exact absurd haElab.1 (List.cons_ne_nil _ _)
                                                          obtain ⟨rdsNames, harrowSing⟩ := harrowSing
                                                          rw [harrowSing] at haDec
                                                          obtain ⟨typTree, _, htypDer, htypDec⟩ := arrow_singleton_to_typ haDer haDec
                                                          -- Instantiate loop's notationLits & SpecLitsRel with `names`
                                                          have hvNames : ∀ x i, out.vars.lookup x = some i ↔ names.findIdx? (· == x) = some i :=
                                                            fun x i => (hvEq x ▸ hnamesLookup x i)
                                                          obtain ⟨finalLits, hnlOk, hslFinal, hcntFinal⟩ := hnamesLoop names hvNames
                                                          have hforOne : ∀ (is : List Nat) (f : Nat → PUnit → Except String (ForInStep PUnit)),
                                                              (∀ i ∈ is, f i PUnit.unit = Except.ok (ForInStep.yield PUnit.unit)) →
                                                              forIn is PUnit.unit f = Except.ok PUnit.unit := by
                                                            intro is f hf
                                                            induction is with
                                                            | nil => rfl
                                                            | cons i0 ir ihis =>
                                                                rw [List.forIn_cons, hf i0 List.mem_cons_self]
                                                                exact ihis (fun j hj => hf j (List.mem_cons_of_mem _ hj))
                                                          -- Lookup term `fname` in senv.mathEnv
                                                          obtain ⟨ts, decl0, htsFind, htsig0, hlenArgs, _, _⟩ :=
                                                            href.terms.2.2.2.2.1 fname tid (href.termMapEq ▸ htf)
                                                          rw [htsig] at htsig0; cases Option.some.inj htsig0
                                                          -- Handle optional trailing var precAssoc step
                                                          have hstepPA : ∃ (st4 : SpecByteState) (fRev : List SpecNLit) (env3 : Env),
                                                              (st4.tokens[tok]?.bind fun tkFin => some { st4 with
                                                                   tokens := st4.tokens.set tok { tkFin with pref := some st4.prefixes.length }
                                                                   prefixes := st4.prefixes ++ [⟨tid, decl.arguments.length, fRev.reverse⟩] }) = some st' ∧
                                                              (match nlits.getLast? with
                                                               | some (.var _) => env2.setAssoc (natToPrec p) true
                                                               | _ => Except.ok env2) = .ok env3 ∧
                                                              st4 = { st3 with precAssoc := st4.precAssoc } ∧
                                                              fRev.reverse = tailSlits ++ optPendLit p pend ∧
                                                              env3.left = senv.mathEnv.left ∧ env3.right = senv.mathEnv.right ∧
                                                              env3.terms = senv.mathEnv.terms ∧ env3.coercions = senv.mathEnv.coercions ∧
                                                              env3.sorts = senv.mathEnv.sorts ∧ env3.notations = senv.mathEnv.notations ∧
                                                              SpecNotationsRel env3 st4.termMap st4.tokMap st4.tokens st4.prefixes st4.infixes st4.precAssoc := by
                                                            have hglEq : prevEnd = nlits.getLast? := by simpa using hprevEnd
                                                            rw [hglEq] at hpendFin
                                                            cases pend with
                                                            | none =>
                                                                dsimp only [optPendLit] at *
                                                                have hglNonVar : (match nlits.getLast? with | some (.var _) => env2.setAssoc (natToPrec p) true | _ => Except.ok env2) = .ok env2 := by
                                                                  cases hgl : nlits.getLast? with
                                                                  | none => rfl
                                                                  | some it => cases it with | const _ _ => rfl | var _ => rw [hgl] at hpendFin; cases hpendFin
                                                                refine ⟨st3, revLits, env2, hrun, hglNonVar, rfl, by rw [hrevFin]; simp,
                                                                  h2L.trans h1L, h2R.trans h1R, h2T.trans h1T, h2C.trans h1C,
                                                                  h2S.trans h1S, h2N.trans h1N, hnotRel3⟩
                                                            | some pv =>
                                                                dsimp only [optPendLit] at *
                                                                cases hgl : nlits.getLast? with
                                                                | none => rw [hgl] at hpendFin; cases hpendFin
                                                                | some it =>
                                                                    cases it with
                                                                    | const _ _ => rw [hgl] at hpendFin; cases hpendFin
                                                                    | var pvName =>
                                                                        cases hipa : insertPrecAssoc p true st3 with
                                                                        | none => rw [hipa] at hrun; cases hrun
                                                                        | some st4 =>
                                                                            rw [hipa] at hrun; dsimp only at hrun
                                                                            obtain ⟨env3, hsaOk, hst4Eq, hnr4⟩ :=
                                                                              insertPrecAssoc_refines hnotRel3 hpRng hipa
                                                                            rcases setAssoc_fields hsaOk with ⟨h3L, h3R, _, _, h3N, _, h3T, h3C, h3S⟩
                                                                            refine ⟨st4, .var pv p :: revLits, env3, hrun, by simp [hsaOk],
                                                                              hst4Eq, by rw [hrevFin]; simp,
                                                                              h3L.trans (h2L.trans h1L), h3R.trans (h2R.trans h1R),
                                                                              h3T.trans (h2T.trans h1T), h3C.trans (h2C.trans h1C),
                                                                              h3S.trans (h2S.trans h1S), h3N.trans (h2N.trans h1N),
                                                                              by rw [hst4Eq]; exact hnr4⟩
                                                          obtain ⟨st4, fRev, env3, hrunFin, hlastOk, hst4Eq, hfRevEq,
                                                            h3L, h3R, h3T, h3C, h3S, h3N, hnotRel4⟩ := hstepPA
                                                          cases htkFin : st4.tokens[tok]? with
                                                          | none => rw [htkFin] at hrunFin; cases hrunFin
                                                          | some tkFin =>
                                                              rw [htkFin] at hrunFin
                                                              cases Option.some.inj hrunFin
                                                              have htokLook4 : st4.tokMap.lookup headSym = some tok := by
                                                                rw [hst4Eq]; exact h3mono headSym tok h2tokLook
                                                              obtain ⟨tk4', htk4', htk4Sym⟩ := hnotRel4.tokMapDom headSym tok htokLook4
                                                              rw [htkFin] at htk4'; cases Option.some.inj htk4'
                                                              have htkFinPrefNone : tkFin.pref = none := by
                                                                cases hp' : tkFin.pref with
                                                                | none => rfl
                                                                | some _ =>
                                                                    exfalso
                                                                    have h1 := (hnotRel4.tokPrefIff headSym tok tkFin htokLook4 htkFin).mp (by simp [hp'])
                                                                    have h2 : (env1.notation? headSym).isSome = true := by
                                                                      unfold Env.notation? at h1 ⊢; rw [h1N, ← h3N]; exact h1
                                                                    have h3 := htk2PrefIff.mpr h2; simp [htkPrefNone] at h3
                                                              have htkFinPrec : tkFin.prec = some p := by
                                                                have h1 : env1.consts.lookup headSym = some (natToPrec p) :=
                                                                  ((hnotRel1.tokPrecSome headSym tok tk0 p h2tokLook htk2).mp htk2Prec).2
                                                                have hconstsSub : ∀ (xs : List NLit) (e0 eEnd : Env) (p0 pEnd : Option NLit),
                                                                    forIn xs (e0, p0) (addNotaItemStep headSym) = Except.ok (eEnd, pEnd) →
                                                                    ∀ s v, e0.consts.lookup s = some v → eEnd.consts.lookup s = some v := by
                                                                  intro xs
                                                                  induction xs with
                                                                  | nil =>
                                                                      intro e0 eEnd p0 pEnd hf s v hlu
                                                                      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
                                                                      exact hf.1 ▸ hlu
                                                                  | cons x xr ihx =>
                                                                      intro e0 eEnd p0 pEnd hf s v hlu
                                                                      rw [List.forIn_cons] at hf
                                                                      cases x with
                                                                      | var _ => exact ihx e0 eEnd (some _) pEnd hf s v hlu
                                                                      | const c q =>
                                                                          have hstepSub : ∀ eMid, e0.setPrec c q = .ok eMid → eMid.consts.lookup s = some v := by
                                                                            intro eMid hsp'
                                                                            unfold Env.setPrec at hsp'
                                                                            split at hsp'
                                                                            · cases hsp'
                                                                            · cases hlc : e0.consts.lookup c with
                                                                              | none =>
                                                                                  simp only [hlc, Except.ok.injEq] at hsp'
                                                                                  subst eMid
                                                                                  rw [List.lookup_append, hlu]; rfl
                                                                              | some old =>
                                                                                  simp only [hlc] at hsp'; split at hsp'
                                                                                  · cases Except.ok.inj hsp'; exact hlu
                                                                                  · cases hsp'
                                                                          cases p0 with
                                                                          | none =>
                                                                              dsimp only [addNotaItemStep] at hf
                                                                              cases hsp' : e0.setPrec c q with
                                                                              | error _ => rw [hsp'] at hf; cases hf
                                                                              | ok eMid => rw [hsp'] at hf; exact ihx eMid eEnd _ pEnd hf s v (hstepSub eMid hsp')
                                                                          | some pr0 =>
                                                                              cases pr0 with
                                                                              | const _ _ =>
                                                                                  dsimp only [addNotaItemStep] at hf
                                                                                  cases hsp' : e0.setPrec c q with
                                                                                  | error _ => rw [hsp'] at hf; cases hf
                                                                                  | ok eMid => rw [hsp'] at hf; exact ihx eMid eEnd _ pEnd hf s v (hstepSub eMid hsp')
                                                                              | var _ =>
                                                                                  dsimp only [addNotaItemStep] at hf
                                                                                  split at hf
                                                                                  · cases hf
                                                                                  · cases hsp' : e0.setPrec c q with
                                                                                    | error _ => rw [hsp'] at hf; cases hf
                                                                                    | ok eMid =>
                                                                                        rw [hsp'] at hf
                                                                                        exact ihx { eMid with infixy := _ } eEnd _ pEnd hf s v (hstepSub eMid hsp')
                                                                have h2 : env2.consts.lookup headSym = some (natToPrec p) :=
                                                                  hconstsSub nlits env1 env2 none prevEnd hfor2 headSym (natToPrec p) h1
                                                                have h3 : env3.consts.lookup headSym = some (natToPrec p) := by
                                                                  cases hgl : nlits.getLast? with
                                                                  | none => rw [hgl] at hlastOk; cases Except.ok.inj hlastOk; exact h2
                                                                  | some it =>
                                                                      cases it with
                                                                      | const _ _ => rw [hgl] at hlastOk; cases Except.ok.inj hlastOk; exact h2
                                                                      | var _ =>
                                                                          rw [hgl] at hlastOk
                                                                          have hfc := (setAssoc_fields hlastOk).2.2.1
                                                                          rw [hfc]; exact h2
                                                                exact (hnotRel4.tokPrecSome headSym tok tkFin p htokLook4 htkFin).mpr ⟨hpRng, h3⟩
                                                              set env' : Env := { env3 with notations := env3.notations ++ [⟨headSym, natToPrec p, fname, finalLits⟩] }
                                                              have haddNotaOk : senv.mathEnv.addNotation fname names headSym (natToPrec p) nlits = .ok env' := by
                                                                unfold Env.addNotation
                                                                simp only [htsFind, hnamesLen, hlenArgs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                                                                  hnewHeadOk, hsetPrec0, hnlOk, bind, Except.bind, pure, Except.pure,
                                                                  throw, throwThe, MonadExceptOf.throw]
                                                                rw [hforOne (List.range ts.args.length) _ (fun i hi => by
                                                                  have hiLt : i < decl.arguments.length := hlenArgs ▸ List.mem_range.mp hi
                                                                  have hmemU := checkAllUsed_spec 0 decl.arguments.length used hallUsed i (Nat.zero_le _) hiLt
                                                                  have hci1 : (finalLits.filter fun l => match l with | .var j _ => j == i | .const _ => false).length = 1 := by
                                                                    simpa [hmemU] using hcntFinal i
                                                                  have hcongr : ∀ f g : Lit → Bool, (∀ l, f l = g l) → (finalLits.filter f).length = (finalLits.filter g).length :=
                                                                    fun _ _ h => congrArg List.length (List.filter_congr fun l _ => h l)
                                                                  rw [hcongr _ (fun l => match l with | .var j _ => j == i | .const _ => false)
                                                                    (fun l => by cases l <;> rfl), hci1]
                                                                  simp)]
                                                                dsimp only
                                                                have hfor2Eq : ∀ (xs : List NLit) (init : Env × Option NLit)
                                                                    (f g : NLit → Env × Option NLit → Except String (ForInStep (Env × Option NLit))),
                                                                    (∀ x s, f x s = g x s) → forIn xs init f = forIn xs init g := by
                                                                  intro xs init f g hfg
                                                                  induction xs generalizing init with
                                                                  | nil => rfl
                                                                  | cons x xr ihx =>
                                                                      rw [List.forIn_cons, List.forIn_cons, hfg]
                                                                      cases g x init with
                                                                      | error _ => rfl
                                                                      | ok stp => cases stp with
                                                                        | done _ => rfl
                                                                        | yield init' => exact ihx init'
                                                                rw [hfor2Eq nlits (env1, none) _ (addNotaItemStep headSym) (fun item s => by
                                                                  rcases s with ⟨e, pr⟩
                                                                  cases item with
                                                                  | var _ => rfl
                                                                  | const c q =>
                                                                      cases pr with
                                                                      | none =>
                                                                          dsimp only [addNotaItemStep]
                                                                          cases e.setPrec c q <;> rfl
                                                                      | some pr' => cases pr' with
                                                                        | const _ _ =>
                                                                            dsimp only [addNotaItemStep]
                                                                            cases e.setPrec c q <;> rfl
                                                                        | var _ =>
                                                                            dsimp only [addNotaItemStep]
                                                                            by_cases hcond : ((e.notation? c).isSome || c == headSym) = true
                                                                            · simp [hcond]
                                                                            · simp only [hcond]
                                                                              cases e.setPrec c q <;> rfl)]
                                                                rw [hfor2]; dsimp only
                                                                cases hgl : nlits.getLast? with
                                                                | none => rw [hgl] at hlastOk; cases Except.ok.inj hlastOk; rfl
                                                                | some it =>
                                                                    cases it with
                                                                    | const _ _ => rw [hgl] at hlastOk; cases Except.ok.inj hlastOk; rfl
                                                                    | var _ => rw [hgl] at hlastOk; dsimp only at hlastOk ⊢; rw [hlastOk]
                                                              have hwf' : EnvWF env' := envWF_addNotation href.envWF haddNotaOk
                                                              have htsFind3 : env3.term? fname = some ts := by
                                                                unfold Env.term?; rw [h3T]; exact htsFind
                                                              have htf4 : st4.termMap.lookup fname = some tid := by
                                                                rw [hst4Eq, h3t, h2t]; exact htf
                                                              have hslFinal4 : SpecLitsRel st4.tokMap fRev.reverse finalLits := by
                                                                rw [hst4Eq, hfRevEq]; exact hslFinal
                                                              have hnrFin := notationsRel_installPrefix hnotRel4 htf4 htsFind3 hlenArgs
                                                                htokLook4 htkFin htk4Sym htkFinPrefNone htkFinPrec hpRng hslFinal4
                                                              have hpcDer : Derives mm0Stage1Grammar "prec_const" ["(", headMath, ":", pTok, ")"]
                                                                  (.node "prec_const_one" [.leaf "math_tok" headMath, pTree]) :=
                                                                Derives.node ⟨"prec_const_one", "prec_const", [.lit "(", .tok "math_tok", .lit ":", .nt "prec", .lit ")"]⟩
                                                                  (by rw [stage1_prod_eq]; rfl) _ _
                                                                  (.lit "(" (.tok "math_tok" headMath
                                                                    (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                                                    (by simpa [mm0Stage1Grammar, inSortUtf8, headMath] using hmTokHead)
                                                                    (.lit ":" (.nt "prec" hpDer (.lit ")" .nil)))))
                                                              let stmtToks := fname :: (grpToks ++ ":" :: aToks ++ ["=", "(", headMath, ":", pTok, ")"] ++ litsToks ++ [";"])
                                                              let stmtTree := Tree.node "statement_notation"
                                                                [.leaf "id_tok" fname, grpTree, typTree,
                                                                 .node "prec_const_one" [.leaf "math_tok" headMath, pTree], litsTree]
                                                              refine ⟨{ senv with mathEnv := env' },
                                                                .notation fname groups rsName rdsNames headMath rp rawLits,
                                                                stmtToks, stmtTree,
                                                                ?_, by rw [hst4Eq]; exact hbok3, ?_, ?_, ?_, ?_, ?_⟩
                                                              · rw [hst4Eq]; rw [h2rest'] at hlenLoop; dsimp only at hlenNt ⊢; omega
                                                              · refine Derives.node ⟨"statement_notation", "statement",
                                                                  [.lit "notation", .tok "id_tok", .nt "tbinders", .lit ":", .nt "typ",
                                                                   .lit "=", .nt "prec_const", .nt "nlits", .lit ";"]⟩
                                                                  (by rw [stage1_prod_eq]; rfl) ("notation" :: stmtToks) _ ?_
                                                                simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using
                                                                  DerivesItems.lit "notation" (.tok "id_tok" fname
                                                                    (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                                                    (by simp [mm0Stage1Grammar, inSortUtf8, hfIdTok])
                                                                    (.nt "tbinders" hgrpDer (.lit ":" (.nt "typ" htypDer
                                                                      (.lit "=" (.nt "prec_const" hpcDer
                                                                        (.nt "nlits" hlDer (.lit ";" .nil))))))))
                                                              · simp only [stmtTree, decodeStmt, decodeLeaf, decodePrecConst, htypDec, hpDec, hlDec,
                                                                  bind, Option.bind, pure]
                                                                have hgrpDec' : decodeTBinders grpTree = some groups := hgrpDec
                                                                rw [hgrpDec']; rfl
                                                              · exact StepStmt.notation_ hnotaNames hmtNt hmapM (by rw [hpEq]; exact haddNotaOk)
                                                              · refine
                                                                  { bytesValid := fun _ => hst4Eq ▸ hbv3
                                                                    sortMapEq := by rw [hst4Eq, h3s, h2s]; exact href.sortMapEq
                                                                    termMapEq := by rw [hst4Eq, h3t, h2t]; exact href.termMapEq
                                                                    thmNamesEq := by rw [hst4Eq, h3th, h2th]; exact href.thmNamesEq
                                                                    nsortsEq := by rw [hst4Eq, h3ns, h2ns]; exact href.nsortsEq
                                                                    ntermsEq := by rw [hst4Eq, h3nt, h2nt]; exact href.ntermsEq
                                                                    nthmsEq := by rw [hst4Eq, h3nth, h2nth]; exact href.nthmsEq
                                                                    envWF := hwf'
                                                                    sorts := by rw [hst4Eq, h3ns, h2ns]; simpa [SortMapRel, env', h3S] using href.sorts
                                                                    terms := by rw [hst4Eq, h3tsig, h2tsig, h3nt, h2nt]; simpa [TermMapRel, Env.term?, env', h3T] using href.terms
                                                                    coe := by
                                                                      rw [hst4Eq, h3coe, h2coe, h3ns, h2ns]
                                                                      exact coeStateRel_of_env_eq href.coe h3C h3S
                                                                    delims := by rw [hst4Eq, h3del, h2del]; simpa [env', h3L, h3R] using href.delims
                                                                    notas := hnrFin }
                                                              · intro toks ht
                                                                have hst4r : st4.rest = st3.rest := by rw [hst4Eq]
                                                                have hlexL := hlexLoop toks (hst4r ▸ ht)
                                                                have hlexR6 : LexesTo r6 (litsToks ++ ";" :: toks) := h2rest' ▸ hlexL
                                                                have hlexStep := hlexId _ (haLex _ (hlexEq _ (hlexLp _ (hlexNt _ (hlexCol _ (hlexPr _ (hlexRp _ hlexR6)))))))
                                                                have h61 : bytesToRawString [0x3D] = "=" := rfl
                                                                have h40 : bytesToRawString [0x28] = "(" := rfl
                                                                have h58 : bytesToRawString [0x3A] = ":" := rfl
                                                                have h41 : bytesToRawString [0x29] = ")" := rfl
                                                                rw [h61, h40, h58, h41] at hlexStep
                                                                simpa only [stmtToks, headMath, List.cons_append, List.append_assoc, List.nil_append] using hlexStep
                                                        · simp [hallUsed] at hrun


/-! ### Section 5b-3c: `SpecSuffixMeaning`, Sort Modifiers, and `nextDecl` (`MM0Spec.module` lines 2508–2639) -/

/-- Declarative Stage 0/1/2 meaning of a remaining `.mm0` suffix starting in environment `senv`. -/
def SpecSuffixMeaning (senv : SpecDeclEnv) (bs : List UInt8) (entries : List SpecificationEntry) : Prop :=
  ∃ stmts toks tree,
    BytesValid bs ∧ LexesTo bs toks ∧
    Derives mm0Stage1Grammar "mm0_file" toks tree ∧
    decodeFileTree tree = some stmts ∧
    StepStmts senv stmts entries

theorem specSuffixMeaning_nil (senv : SpecDeclEnv) :
    SpecSuffixMeaning senv [] [] :=
  ⟨[], [], .node "file_empty" [], ⟨.nil, fun _ h => by cases h⟩, .nil,
   Derives.node ⟨"file_empty", "mm0_file", []⟩ (by rw [stage1_prod_eq]; rfl) [] [] .nil,
   rfl, .nil senv⟩

theorem specSuffixMeaning_consNone
    {senv senv' : SpecDeclEnv} {bs rest : List UInt8} {stmt : RawStmt}
    {stmtToks : List String} {stmtTree : Tree} {entries : List SpecificationEntry}
    (hbv : BytesValid bs)
    (hder : Derives mm0Stage1Grammar "statement" stmtToks stmtTree)
    (hdec : decodeStmt stmtTree = some stmt)
    (hstep : StepStmt senv stmt senv' none)
    (hlex : ∀ toks, LexesTo rest toks → LexesTo bs (stmtToks ++ toks))
    (htail : SpecSuffixMeaning senv' rest entries) :
    SpecSuffixMeaning senv bs entries := by
  obtain ⟨stmts, toks, tree, _, hlexTail, hderTail, hdecTail, hstepsTail⟩ := htail
  exact ⟨stmt :: stmts, stmtToks ++ toks, .node "file_more" [stmtTree, tree],
    hbv, hlex toks hlexTail,
    Derives.node ⟨"file_more", "mm0_file", [.nt "statement", .nt "mm0_file"]⟩
      (by rw [stage1_prod_eq]; rfl) (stmtToks ++ toks) [stmtTree, tree]
      (.nt "statement" hder (di_nt_last hderTail)),
    by simp [decodeFileTree, hdec, hdecTail],
    .consNone hstep hstepsTail⟩

theorem specSuffixMeaning_consSome
    {senv senv' : SpecDeclEnv} {bs rest : List UInt8} {stmt : RawStmt}
    {stmtToks : List String} {stmtTree : Tree} {entry : SpecificationEntry}
    {entries : List SpecificationEntry}
    (hbv : BytesValid bs)
    (hder : Derives mm0Stage1Grammar "statement" stmtToks stmtTree)
    (hdec : decodeStmt stmtTree = some stmt)
    (hstep : StepStmt senv stmt senv' (some entry))
    (hlex : ∀ toks, LexesTo rest toks → LexesTo bs (stmtToks ++ toks))
    (htail : SpecSuffixMeaning senv' rest entries) :
    SpecSuffixMeaning senv bs (entry :: entries) := by
  obtain ⟨stmts, toks, tree, _, hlexTail, hderTail, hdecTail, hstepsTail⟩ := htail
  exact ⟨stmt :: stmts, stmtToks ++ toks, .node "file_more" [stmtTree, tree],
    hbv, hlex toks hlexTail,
    Derives.node ⟨"file_more", "mm0_file", [.nt "statement", .nt "mm0_file"]⟩
      (by rw [stage1_prod_eq]; rfl) (stmtToks ++ toks) [stmtTree, tree]
      (.nt "statement" hder (di_nt_last hderTail)),
    by simp [decodeFileTree, hdec, hdecTail],
    .consSome hstep hstepsTail⟩

theorem specSuffixMeaning_of_wsOuter
    {senv : SpecDeclEnv} {bs : List UInt8} {entries : List SpecificationEntry}
    (hbv : BytesValid bs)
    (h : SpecSuffixMeaning senv (wsOuter bs) entries) :
    SpecSuffixMeaning senv bs entries := by
  obtain ⟨stmts, toks, tree, _, hlexW, hder, hdec, hsteps⟩ := h
  exact ⟨stmts, toks, tree, hbv, (wsOuter_spec bs).2.2 toks hlexW, hder, hdec, hsteps⟩

theorem specFileMeaning_of_suffix
    {bs : List UInt8} {entries : List SpecificationEntry}
    (h : SpecSuffixMeaning SpecDeclEnv.empty bs entries) :
    SpecFileMeaning bs entries := by
  obtain ⟨stmts, toks, tree, hbv, hlex, hder, hdec, hsteps⟩ := h
  exact ⟨stmts, ⟨toks, tree, ⟨hbv.1, hbv.2, hlex⟩, hder, hdec⟩, hsteps⟩

/-- Declaration kind expected by `next.decl` (`MM0Spec.module` `Want` sort). -/
inductive WantDecl where
  | sort_
  | term_
  | axiom_
  | thm_
  | end_
  deriving DecidableEq, Repr

/-- Exact transcription of `next.decl.mods` (`MM0Spec.module` lines 2516–2566):
strict `mm0.md` sort modifier order `pure(1) < strict(2) < provable(4) < free(8)`. -/
def parseSortModsBytes (prev : Nat) (mods : SortInfo) (bs : List UInt8) :
    Option (OuterKw × Bool × SortInfo × List UInt8) :=
  match lexKw bs with
  | (.pure, nrest) =>
      if prev < 1 then parseSortModsBytes 1 { mods with pure := true } nrest else none
  | (.strict, nrest) =>
      if prev < 2 then parseSortModsBytes 2 { mods with strict := true } nrest else none
  | (.provable, nrest) =>
      if prev < 4 then parseSortModsBytes 4 { mods with provable := true } nrest else none
  | (.free, nrest) =>
      if prev < 8 then parseSortModsBytes 8 { mods with free := true } nrest else none
  | (k, nrest) => some (k, prev != 0, mods, nrest)
termination_by 8 - prev

private theorem mod_pure_derives (b : Bool) :
    ∃ toks tree,
      Derives mm0Stage1Grammar "mod_pure" toks tree ∧
      decodeFlag "pure_yes" "pure_no" tree = some b ∧
      toks = if b then ["pure"] else [] := by
  cases b with
  | false =>
      exact ⟨[], .node "pure_no" [],
        Derives.node ⟨"pure_no", "mod_pure", []⟩ (by rw [stage1_prod_eq]; rfl) [] [] .nil, rfl, rfl⟩
  | true =>
      exact ⟨["pure"], .node "pure_yes" [],
        Derives.node ⟨"pure_yes", "mod_pure", [.lit "pure"]⟩ (by rw [stage1_prod_eq]; rfl) ["pure"] [] (.lit "pure" .nil),
        rfl, rfl⟩

private theorem mod_strict_derives (b : Bool) :
    ∃ toks tree,
      Derives mm0Stage1Grammar "mod_strict" toks tree ∧
      decodeFlag "strict_yes" "strict_no" tree = some b ∧
      toks = if b then ["strict"] else [] := by
  cases b with
  | false =>
      exact ⟨[], .node "strict_no" [],
        Derives.node ⟨"strict_no", "mod_strict", []⟩ (by rw [stage1_prod_eq]; rfl) [] [] .nil, rfl, rfl⟩
  | true =>
      exact ⟨["strict"], .node "strict_yes" [],
        Derives.node ⟨"strict_yes", "mod_strict", [.lit "strict"]⟩ (by rw [stage1_prod_eq]; rfl) ["strict"] [] (.lit "strict" .nil),
        rfl, rfl⟩

private theorem mod_provable_derives (b : Bool) :
    ∃ toks tree,
      Derives mm0Stage1Grammar "mod_provable" toks tree ∧
      decodeFlag "provable_yes" "provable_no" tree = some b ∧
      toks = if b then ["provable"] else [] := by
  cases b with
  | false =>
      exact ⟨[], .node "provable_no" [],
        Derives.node ⟨"provable_no", "mod_provable", []⟩ (by rw [stage1_prod_eq]; rfl) [] [] .nil, rfl, rfl⟩
  | true =>
      exact ⟨["provable"], .node "provable_yes" [],
        Derives.node ⟨"provable_yes", "mod_provable", [.lit "provable"]⟩ (by rw [stage1_prod_eq]; rfl) ["provable"] [] (.lit "provable" .nil),
        rfl, rfl⟩

private theorem mod_free_derives (b : Bool) :
    ∃ toks tree,
      Derives mm0Stage1Grammar "mod_free" toks tree ∧
      decodeFlag "free_yes" "free_no" tree = some b ∧
      toks = if b then ["free"] else [] := by
  cases b with
  | false =>
      exact ⟨[], .node "free_no" [],
        Derives.node ⟨"free_no", "mod_free", []⟩ (by rw [stage1_prod_eq]; rfl) [] [] .nil, rfl, rfl⟩
  | true =>
      exact ⟨["free"], .node "free_yes" [],
        Derives.node ⟨"free_yes", "mod_free", [.lit "free"]⟩ (by rw [stage1_prod_eq]; rfl) ["free"] [] (.lit "free" .nil),
        rfl, rfl⟩

private def sortModTokens (prev : Nat) (m : SortInfo) : List String :=
  (if prev < 1 && m.pure then ["pure"] else []) ++
  (if prev < 2 && m.strict then ["strict"] else []) ++
  (if prev < 4 && m.provable then ["provable"] else []) ++
  (if prev < 8 && m.free then ["free"] else [])

private theorem parseSortModsBytes_monotone :
    ∀ (N : Nat) (prev : Nat) (mods : SortInfo) (bs : List UInt8)
      (k : OuterKw) (anyMod : Bool) (modsOut : SortInfo) (nrest : List UInt8),
      8 - prev ≤ N →
      parseSortModsBytes prev mods bs = some (k, anyMod, modsOut, nrest) →
      (1 ≤ prev → modsOut.pure = mods.pure) ∧
      (2 ≤ prev → modsOut.strict = mods.strict) ∧
      (4 ≤ prev → modsOut.provable = mods.provable) ∧
      (8 ≤ prev → modsOut.free = mods.free) := by
  intro N
  induction N with
  | zero =>
      intro prev mods bs k anyMod modsOut nrest hN h
      have hge1 : ¬ prev < 1 := by omega
      have hge2 : ¬ prev < 2 := by omega
      have hge4 : ¬ prev < 4 := by omega
      have hge8 : ¬ prev < 8 := by omega
      unfold parseSortModsBytes at h
      rcases hlk : lexKw bs with ⟨k0, r0⟩; rw [hlk] at h
      cases k0 with
      | pure => simp [hge1] at h
      | strict => simp [hge2] at h
      | provable => simp [hge4] at h
      | free => simp [hge8] at h
      | _ =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, _, rfl, _⟩
          exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | succ N ih =>
      intro prev mods bs k anyMod modsOut nrest hN h
      unfold parseSortModsBytes at h
      rcases hlk : lexKw bs with ⟨k0, r0⟩; rw [hlk] at h
      cases k0 with
      | pure =>
          by_cases hlt : prev < 1
          · simp only [hlt, ↓reduceIte] at h
            exact ⟨fun h1 => by omega, fun h2 => by omega, fun h4 => by omega, fun h8 => by omega⟩
          · simp [hlt] at h
      | strict =>
          by_cases hlt : prev < 2
          · simp only [hlt, ↓reduceIte] at h
            have hrec := ih 2 { mods with strict := true } r0 k anyMod modsOut nrest (by omega) h
            exact ⟨fun _ => hrec.1 (by omega), fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
          · simp [hlt] at h
      | provable =>
          by_cases hlt : prev < 4
          · simp only [hlt, ↓reduceIte] at h
            have hrec := ih 4 { mods with provable := true } r0 k anyMod modsOut nrest (by omega) h
            exact ⟨fun _ => hrec.1 (by omega), fun _ => hrec.2.1 (by omega), fun _ => by omega, fun _ => by omega⟩
          · simp [hlt] at h
      | free =>
          by_cases hlt : prev < 8
          · simp only [hlt, ↓reduceIte] at h
            have hrec := ih 8 { mods with free := true } r0 k anyMod modsOut nrest (by omega) h
            exact ⟨fun _ => hrec.1 (by omega), fun _ => hrec.2.1 (by omega),
              fun _ => hrec.2.2.1 (by omega), fun _ => by omega⟩
          · simp [hlt] at h
      | _ =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, _, rfl, _⟩
          exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem parseSortModsBytes_spec :
    ∀ (N : Nat) (prev : Nat) (mods : SortInfo) (bs : List UInt8)
      (k : OuterKw) (anyMod : Bool) (modsOut : SortInfo) (nrest : List UInt8),
      8 - prev ≤ N →
      (prev < 1 → mods.pure = false) →
      (prev < 2 → mods.strict = false) →
      (prev < 4 → mods.provable = false) →
      (prev < 8 → mods.free = false) →
      parseSortModsBytes prev mods bs = some (k, anyMod, modsOut, nrest) →
      (anyMod = false → prev = 0 ∧ modsOut = mods ∧
        (k = .none → nrest = bs) ∧
        (k ≠ .none → nrest.length < bs.length ∧ (BytesValid bs → BytesValid nrest) ∧
          (∀ toks, LexesTo nrest toks → LexesTo bs (k.toToken :: toks)))) ∧
      (k ≠ .none →
        nrest.length < bs.length ∧
        (BytesValid bs → BytesValid nrest) ∧
        (∀ toks, LexesTo nrest toks → LexesTo bs (sortModTokens prev modsOut ++ k.toToken :: toks))) := by
  intro N
  induction N with
  | zero =>
      intro prev mods bs k anyMod modsOut nrest hN hp1 hp2 hp4 hp8 h
      have hge8 : ¬ prev < 8 := by omega
      have hge4 : ¬ prev < 4 := by omega
      have hge2 : ¬ prev < 2 := by omega
      have hge1 : ¬ prev < 1 := by omega
      unfold parseSortModsBytes at h
      rcases hlk : lexKw bs with ⟨k0, r0⟩
      rw [hlk] at h
      have hsp := lexKw_spec hlk
      cases k0 with
      | pure => simp [hge1] at h
      | strict => simp [hge2] at h
      | provable => simp [hge4] at h
      | free => simp [hge8] at h
      | _ =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨fun hnf => by simp at hnf; omega, fun hne => ?_⟩
          obtain ⟨hl, hv, hlx⟩ := hsp.2 hne
          refine ⟨hl, hv, fun toks ht => ?_⟩
          have hmt : sortModTokens prev mods = [] := by
            simp [sortModTokens, hge1, hge2, hge4, hge8]
          rw [hmt]; exact hlx toks ht
  | succ N ih =>
      intro prev mods bs k anyMod modsOut nrest hN hp1 hp2 hp4 hp8 h
      unfold parseSortModsBytes at h
      rcases hlk : lexKw bs with ⟨k0, r0⟩
      rw [hlk] at h
      have hsp := lexKw_spec hlk
      cases k0 with
      | pure =>
          by_cases hlt : prev < 1
          · simp only [hlt, ↓reduceIte] at h
            obtain ⟨hl0, hv0, hlx0⟩ := hsp.2 (by decide)
            obtain ⟨hfalse, hneRec⟩ := ih 1 { mods with pure := true } r0 k anyMod modsOut nrest
              (by omega) (by omega) (fun _ => hp2 (by omega)) (fun _ => hp4 (by omega)) (fun _ => hp8 (by omega)) h
            have hmo := parseSortModsBytes_monotone 8 1 { mods with pure := true } r0 k anyMod modsOut nrest (by omega) h
            have hmoPure : modsOut.pure = true := hmo.1 (Nat.le_refl _)
            refine ⟨fun hnf => by have := (hfalse hnf).1; omega, fun hne => ?_⟩
            obtain ⟨hl1, hv1, hlx1⟩ := hneRec hne
            refine ⟨by omega, fun hv => hv1 (hv0 hv), fun toks ht => ?_⟩
            have hprev0 : prev = 0 := by omega
            subst hprev0
            have htok : sortModTokens 0 modsOut = "pure" :: sortModTokens 1 modsOut := by
              simp [sortModTokens, hmoPure]
            rw [htok]; exact hlx0 _ (hlx1 toks ht)
          · simp [hlt] at h
      | strict =>
          by_cases hlt : prev < 2
          · simp only [hlt, ↓reduceIte] at h
            obtain ⟨hl0, hv0, hlx0⟩ := hsp.2 (by decide)
            obtain ⟨hfalse, hneRec⟩ := ih 2 { mods with strict := true } r0 k anyMod modsOut nrest
              (by omega) (by omega) (by omega) (fun _ => hp4 (by omega)) (fun _ => hp8 (by omega)) h
            have hmo := parseSortModsBytes_monotone 8 2 { mods with strict := true } r0 k anyMod modsOut nrest (by omega) h
            have hmoP : modsOut.pure = mods.pure := hmo.1 (by omega)
            have hmoS : modsOut.strict = true := hmo.2.1 (Nat.le_refl _)
            refine ⟨fun hnf => by have := (hfalse hnf).1; omega, fun hne => ?_⟩
            obtain ⟨hl1, hv1, hlx1⟩ := hneRec hne
            refine ⟨by omega, fun hv => hv1 (hv0 hv), fun toks ht => ?_⟩
            have hnoP : (prev < 1 && modsOut.pure) = false := by
              by_cases h1 : prev < 1
              · rw [hmoP, hp1 h1]; simp
              · simp [h1]
            have htok : sortModTokens prev modsOut = "strict" :: sortModTokens 2 modsOut := by
              have h4 : prev < 4 := by omega
              have h8 : prev < 8 := by omega
              unfold sortModTokens; rw [hnoP]; simp [hlt, h4, h8, hmoS]
            rw [htok]; exact hlx0 _ (hlx1 toks ht)
          · simp [hlt] at h
      | provable =>
          by_cases hlt : prev < 4
          · simp only [hlt, ↓reduceIte] at h
            obtain ⟨hl0, hv0, hlx0⟩ := hsp.2 (by decide)
            obtain ⟨hfalse, hneRec⟩ := ih 4 { mods with provable := true } r0 k anyMod modsOut nrest
              (by omega) (by omega) (by omega) (by omega) (fun _ => hp8 (by omega)) h
            have hmo := parseSortModsBytes_monotone 8 4 { mods with provable := true } r0 k anyMod modsOut nrest (by omega) h
            have hmoP : modsOut.pure = mods.pure := hmo.1 (by omega)
            have hmoS : modsOut.strict = mods.strict := hmo.2.1 (by omega)
            have hmoPr : modsOut.provable = true := hmo.2.2.1 (Nat.le_refl _)
            refine ⟨fun hnf => by have := (hfalse hnf).1; omega, fun hne => ?_⟩
            obtain ⟨hl1, hv1, hlx1⟩ := hneRec hne
            refine ⟨by omega, fun hv => hv1 (hv0 hv), fun toks ht => ?_⟩
            have hnoP : (prev < 1 && modsOut.pure) = false := by
              by_cases h1 : prev < 1; · rw [hmoP, hp1 h1]; simp
              · simp [h1]
            have hnoS : (prev < 2 && modsOut.strict) = false := by
              by_cases h2 : prev < 2; · rw [hmoS, hp2 h2]; simp
              · simp [h2]
            have htok : sortModTokens prev modsOut = "provable" :: sortModTokens 4 modsOut := by
              have h8 : prev < 8 := by omega
              unfold sortModTokens; rw [hnoP, hnoS]; simp [hlt, h8, hmoPr]
            rw [htok]; exact hlx0 _ (hlx1 toks ht)
          · simp [hlt] at h
      | free =>
          by_cases hlt : prev < 8
          · simp only [hlt, ↓reduceIte] at h
            obtain ⟨hl0, hv0, hlx0⟩ := hsp.2 (by decide)
            obtain ⟨hfalse, hneRec⟩ := ih 8 { mods with free := true } r0 k anyMod modsOut nrest
              (by omega) (by omega) (by omega) (by omega) (by omega) h
            have hmo := parseSortModsBytes_monotone 8 8 { mods with free := true } r0 k anyMod modsOut nrest (by omega) h
            have hmoP : modsOut.pure = mods.pure := hmo.1 (by omega)
            have hmoS : modsOut.strict = mods.strict := hmo.2.1 (by omega)
            have hmoPr : modsOut.provable = mods.provable := hmo.2.2.1 (by omega)
            have hmoF : modsOut.free = true := hmo.2.2.2 (Nat.le_refl _)
            refine ⟨fun hnf => by have := (hfalse hnf).1; omega, fun hne => ?_⟩
            obtain ⟨hl1, hv1, hlx1⟩ := hneRec hne
            refine ⟨by omega, fun hv => hv1 (hv0 hv), fun toks ht => ?_⟩
            have hnoP : (prev < 1 && modsOut.pure) = false := by
              by_cases h1 : prev < 1; · rw [hmoP, hp1 h1]; simp
              · simp [h1]
            have hnoS : (prev < 2 && modsOut.strict) = false := by
              by_cases h2 : prev < 2; · rw [hmoS, hp2 h2]; simp
              · simp [h2]
            have hnoPr : (prev < 4 && modsOut.provable) = false := by
              by_cases h4 : prev < 4; · rw [hmoPr, hp4 h4]; simp
              · simp [h4]
            have htok : sortModTokens prev modsOut = "free" :: sortModTokens 8 modsOut := by
              unfold sortModTokens; rw [hnoP, hnoS, hnoPr]; simp [hlt, hmoF]
            rw [htok]; exact hlx0 _ (hlx1 toks ht)
          · simp [hlt] at h
      | _ =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨fun hnf => ?_, fun hne => ?_⟩
          · have hp0 : prev = 0 := by simp at hnf; exact hnf
            exact ⟨hp0, rfl, hsp.1, hsp.2⟩
          · obtain ⟨hl, hv, hlx⟩ := hsp.2 hne
            refine ⟨hl, hv, fun toks ht => ?_⟩
            have hnoP : (prev < 1 && mods.pure) = false := by
              by_cases h1 : prev < 1; · rw [hp1 h1]; simp
              · simp [h1]
            have hnoS : (prev < 2 && mods.strict) = false := by
              by_cases h2 : prev < 2; · rw [hp2 h2]; simp
              · simp [h2]
            have hnoPr : (prev < 4 && mods.provable) = false := by
              by_cases h4 : prev < 4; · rw [hp4 h4]; simp
              · simp [h4]
            have hnoF : (prev < 8 && mods.free) = false := by
              by_cases h8 : prev < 8; · rw [hp8 h8]; simp
              · simp [h8]
            have hmt : sortModTokens prev mods = [] := by
              unfold sortModTokens; rw [hnoP, hnoS, hnoPr, hnoF]; rfl
            rw [hmt]; exact hlx toks ht

/-- Structurally recursive fuel-bounded loop for `next.decl.loop` (`MM0Spec.module` lines 2515–2639).
Since every non-exporting statement consumes at least one keyword token (`> 0` bytes),
`fuel := st.rest.length + 1` is always sufficient. -/
def nextDeclLoopAux : Nat → WantDecl → SpecByteState →
    Option (OuterKw × SortInfo × SpecByteState)
  | 0, _, _ => none
  | fuel + 1, want, st =>
      match parseSortModsBytes 0 ⟨false, false, false, false⟩ st.rest with
      | none => none
      | some (k, anyMod, mods, nrest) =>
          let st1 : SpecByteState := { st with rest := nrest }
          match k with
          | .sort =>
              if want == .sort_ then some (.sort, mods, st1) else none
          | .term =>
              if !anyMod && want == .term_ then some (.term, mods, st1) else none
          | .def_ =>
              if !anyMod && want == .term_ then some (.def_, mods, st1) else none
          | .axiom_ =>
              if !anyMod && want == .axiom_ then some (.axiom_, mods, st1) else none
          | .theorem_ =>
              if !anyMod && want == .thm_ then some (.theorem_, mods, st1) else none
          | .delimiter =>
              if anyMod then none
              else (stmtDelimiter st1).bind (nextDeclLoopAux fuel want)
          | .prefix_ =>
              if anyMod then none
              else (stmtSimpleNota .prefix_ st1).bind (nextDeclLoopAux fuel want)
          | .infixl_ =>
              if anyMod then none
              else (stmtSimpleNota .infixl_ st1).bind (nextDeclLoopAux fuel want)
          | .infixr_ =>
              if anyMod then none
              else (stmtSimpleNota .infixr_ st1).bind (nextDeclLoopAux fuel want)
          | .notation_ =>
              if anyMod then none
              else (stmtGenNota st1).bind (nextDeclLoopAux fuel want)
          | .coercion =>
              if anyMod then none
              else (stmtCoercion st1).bind (nextDeclLoopAux fuel want)
          | .none =>
              if !anyMod && want == .end_ && nrest.isEmpty then some (.none, mods, st1) else none
          | _ => none

/-- Exact transcription of `next.decl` (`MM0Spec.module` lines 2510–2514): runs the Stage 0 byte
validity gate (`specCheckBytes` + `wsOuter`) once, then advances past non-exporting statements. -/
def nextDecl (want : WantDecl) (st : SpecByteState) :
    Option (OuterKw × SortInfo × SpecByteState) :=
  if st.bytesOk then nextDeclLoopAux (st.rest.length + 1) want st
  else if specCheckBytes st.rest then
    let r := wsOuter st.rest
    nextDeclLoopAux (r.length + 1) want { st with rest := r, bytesOk := true }
  else none

/-- Continuation property delivered by `nextDecl` / `nextDeclLoopAux`: every non-exporting statement
skipped ahead of the wanted declaration is already wired into `SpecSuffixMeaning`. -/
def NextDeclCont (want : WantDecl) (senv : SpecDeclEnv) (bs : List UInt8)
    (k : OuterKw) (mods : SortInfo) (senv' : SpecDeclEnv) (st' : SpecByteState) : Prop :=
  match want with
  | .end_ =>
      k = .none ∧ st'.rest = [] ∧ SpecSuffixMeaning senv bs []
  | .sort_ =>
      k = .sort ∧
      ∃ mpT msT mprT mfT mpTr msTr mprTr mfTr,
        Derives mm0Stage1Grammar "mod_pure" mpT mpTr ∧
        decodeFlag "pure_yes" "pure_no" mpTr = some mods.pure ∧
        Derives mm0Stage1Grammar "mod_strict" msT msTr ∧
        decodeFlag "strict_yes" "strict_no" msTr = some mods.strict ∧
        Derives mm0Stage1Grammar "mod_provable" mprT mprTr ∧
        decodeFlag "provable_yes" "provable_no" mprTr = some mods.provable ∧
        Derives mm0Stage1Grammar "mod_free" mfT mfTr ∧
        decodeFlag "free_yes" "free_no" mfTr = some mods.free ∧
        (∀ stmt stmtToks stmtTree senv'' entry rest entries,
          Derives mm0Stage1Grammar "statement" (mpT ++ msT ++ mprT ++ mfT ++ "sort" :: stmtToks) stmtTree →
          decodeStmt stmtTree = some stmt →
          StepStmt senv' stmt senv'' (some entry) →
          (∀ toks, LexesTo rest toks → LexesTo st'.rest (stmtToks ++ toks)) →
          SpecSuffixMeaning senv'' rest entries →
          SpecSuffixMeaning senv bs (entry :: entries))
  | .term_ =>
      (k = .term ∨ k = .def_) ∧
      (∀ stmt stmtToks stmtTree senv'' entry rest entries,
        Derives mm0Stage1Grammar "statement" (k.toToken :: stmtToks) stmtTree →
        decodeStmt stmtTree = some stmt →
        StepStmt senv' stmt senv'' (some entry) →
        (∀ toks, LexesTo rest toks → LexesTo st'.rest (stmtToks ++ toks)) →
        SpecSuffixMeaning senv'' rest entries →
        SpecSuffixMeaning senv bs (entry :: entries))
  | .axiom_ =>
      k = .axiom_ ∧
      (∀ stmt stmtToks stmtTree senv'' entry rest entries,
        Derives mm0Stage1Grammar "statement" ("axiom" :: stmtToks) stmtTree →
        decodeStmt stmtTree = some stmt →
        StepStmt senv' stmt senv'' (some entry) →
        (∀ toks, LexesTo rest toks → LexesTo st'.rest (stmtToks ++ toks)) →
        SpecSuffixMeaning senv'' rest entries →
        SpecSuffixMeaning senv bs (entry :: entries))
  | .thm_ =>
      k = .theorem_ ∧
      (∀ stmt stmtToks stmtTree senv'' entry rest entries,
        Derives mm0Stage1Grammar "statement" ("theorem" :: stmtToks) stmtTree →
        decodeStmt stmtTree = some stmt →
        StepStmt senv' stmt senv'' (some entry) →
        (∀ toks, LexesTo rest toks → LexesTo st'.rest (stmtToks ++ toks)) →
        SpecSuffixMeaning senv'' rest entries →
        SpecSuffixMeaning senv bs (entry :: entries))

private theorem nextDeclCont_consNone
    {want : WantDecl} {senv senvMid senv' : SpecDeclEnv} {bs rest : List UInt8}
    {stmt : RawStmt} {stmtToks : List String} {stmtTree : Tree}
    {k : OuterKw} {mods : SortInfo} {st' : SpecByteState}
    (hbv : BytesValid bs)
    (hder : Derives mm0Stage1Grammar "statement" stmtToks stmtTree)
    (hdec : decodeStmt stmtTree = some stmt)
    (hstep : StepStmt senv stmt senvMid none)
    (hlex : ∀ toks, LexesTo rest toks → LexesTo bs (stmtToks ++ toks))
    (hc : NextDeclCont want senvMid rest k mods senv' st') :
    NextDeclCont want senv bs k mods senv' st' := by
  cases want with
  | end_ =>
      obtain ⟨hk, hr, hsm⟩ := hc
      exact ⟨hk, hr, specSuffixMeaning_consNone hbv hder hdec hstep hlex hsm⟩
  | sort_ =>
      obtain ⟨hk, mpT, msT, mprT, mfT, mpTr, msTr, mprTr, mfTr,
        h1, h2, h3, h4, h5, h6, h7, h8, hcont⟩ := hc
      exact ⟨hk, mpT, msT, mprT, mfT, mpTr, msTr, mprTr, mfTr,
        h1, h2, h3, h4, h5, h6, h7, h8,
        fun stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail =>
          specSuffixMeaning_consNone hbv hder hdec hstep hlex
            (hcont stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail)⟩
  | term_ =>
      obtain ⟨hk, hcont⟩ := hc
      exact ⟨hk, fun stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail =>
        specSuffixMeaning_consNone hbv hder hdec hstep hlex
          (hcont stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail)⟩
  | axiom_ =>
      obtain ⟨hk, hcont⟩ := hc
      exact ⟨hk, fun stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail =>
        specSuffixMeaning_consNone hbv hder hdec hstep hlex
          (hcont stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail)⟩
  | thm_ =>
      obtain ⟨hk, hcont⟩ := hc
      exact ⟨hk, fun stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail =>
        specSuffixMeaning_consNone hbv hder hdec hstep hlex
          (hcont stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail)⟩

private theorem nextDeclCont_of_wsOuter
    {want : WantDecl} {senv senv' : SpecDeclEnv} {bs : List UInt8}
    {k : OuterKw} {mods : SortInfo} {st' : SpecByteState}
    (hbv : BytesValid bs)
    (hc : NextDeclCont want senv (wsOuter bs) k mods senv' st') :
    NextDeclCont want senv bs k mods senv' st' := by
  cases want with
  | end_ =>
      obtain ⟨hk, hr, hsm⟩ := hc
      exact ⟨hk, hr, specSuffixMeaning_of_wsOuter hbv hsm⟩
  | sort_ =>
      obtain ⟨hk, mpT, msT, mprT, mfT, mpTr, msTr, mprTr, mfTr,
        h1, h2, h3, h4, h5, h6, h7, h8, hcont⟩ := hc
      exact ⟨hk, mpT, msT, mprT, mfT, mpTr, msTr, mprTr, mfTr,
        h1, h2, h3, h4, h5, h6, h7, h8,
        fun stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail =>
          specSuffixMeaning_of_wsOuter hbv
            (hcont stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail)⟩
  | term_ =>
      obtain ⟨hk, hcont⟩ := hc
      exact ⟨hk, fun stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail =>
        specSuffixMeaning_of_wsOuter hbv
          (hcont stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail)⟩
  | axiom_ =>
      obtain ⟨hk, hcont⟩ := hc
      exact ⟨hk, fun stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail =>
        specSuffixMeaning_of_wsOuter hbv
          (hcont stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail)⟩
  | thm_ =>
      obtain ⟨hk, hcont⟩ := hc
      exact ⟨hk, fun stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail =>
        specSuffixMeaning_of_wsOuter hbv
          (hcont stmt1 st1 tr1 se2 ent r1 ents hd1 hdc1 hs1 hlx1 htail)⟩

private theorem specStateRefines_with_rest
    {senv : SpecDeclEnv} {st : SpecByteState} {r : List UInt8}
    (href : SpecStateRefines senv st)
    (hbv : BytesValid r) :
    SpecStateRefines senv { st with rest := r, bytesOk := true } :=
  { bytesValid := fun _ => hbv
    sortMapEq := href.sortMapEq
    termMapEq := href.termMapEq
    thmNamesEq := href.thmNamesEq
    nsortsEq := href.nsortsEq
    ntermsEq := href.ntermsEq
    nthmsEq := href.nthmsEq
    envWF := href.envWF
    sorts := href.sorts
    terms := href.terms
    coe := href.coe
    delims := href.delims
    notas := href.notas }

private theorem stepStmt_none_preserves_terms
    {senv senv' : SpecDeclEnv} {stmt : RawStmt}
    (h : StepStmt senv stmt senv' none) :
    senv'.termIdx = senv.termIdx ∧ senv'.mathEnv.terms = senv.mathEnv.terms := by
  cases h with
  | @delimiter _ _ _ hadd =>
      unfold Env.addDelimiters at hadd
      simp only [bind, Except.bind, pure, Except.pure] at hadd
      split at hadd; · cases hadd
      split at hadd; · cases hadd
      cases Except.ok.inj hadd; exact ⟨rfl, rfl⟩
  | @prefix_ f _ tok rp _ _ hadd =>
      unfold Env.addPrefix at hadd
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hadd
      cases htf : senv.mathEnv.term? f with
      | none => simp [htf] at hadd
      | some t =>
          simp only [htf] at hadd
          cases hnh : senv.mathEnv.newHead tok with
          | error _ => simp [hnh] at hadd
          | ok _ =>
              simp only [hnh] at hadd
              cases hsp : senv.mathEnv.setPrec tok (rawPrecToPrec rp) with
              | error _ => simp [hsp] at hadd
              | ok e1 =>
                  simp only [hsp] at hadd
                  have he1T := (setPrec_fields hsp).2.2.2.2.2.2.1
                  by_cases hgt : 0 < t.args.length
                  · simp only [hgt, ↓reduceIte] at hadd
                    cases hsa : e1.setAssoc (rawPrecToPrec rp) true with
                    | error _ => simp [hsa] at hadd
                    | ok e2 =>
                        simp only [hsa, Except.ok.injEq] at hadd; subst hadd
                        exact ⟨rfl, (setAssoc_fields hsa).2.2.2.2.2.2.1.trans he1T⟩
                  · simp only [hgt, ↓reduceIte, Except.ok.injEq] at hadd; subst hadd
                    exact ⟨rfl, he1T⟩
  | @infix_ right f _ tok rp _ _ hadd =>
      unfold Env.addInfix at hadd
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hadd
      cases htf : senv.mathEnv.term? f with
      | none => simp [htf] at hadd
      | some t =>
          simp only [htf] at hadd
          split at hadd; · cases hadd
          split at hadd
          · split at hadd; · cases hadd
            cases hsp : senv.mathEnv.setPrec tok (rawPrecToPrec rp) with
            | error _ => simp [hsp] at hadd
            | ok e1 =>
                simp only [hsp] at hadd
                cases hsa : e1.setAssoc (rawPrecToPrec rp) right with
                | error _ => simp [hsa] at hadd
                | ok e2 =>
                    simp only [hsa, Except.ok.injEq] at hadd; subst hadd
                    exact ⟨rfl, (setAssoc_fields hsa).2.2.2.2.2.2.1.trans (setPrec_fields hsp).2.2.2.2.2.2.1⟩
          · cases hadd
  | @coercion f a b _ hadd =>
      unfold Env.addCoercion at hadd
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hadd
      cases htf : senv.mathEnv.term? f with
      | none => simp [htf] at hadd
      | some t =>
          simp only [htf] at hadd
          split at hadd; · cases hadd
          split at hadd; · cases hadd
          split at hadd; · cases hadd
          cases Except.ok.inj hadd; exact ⟨rfl, rfl⟩
  | @notation_ f _ _ _ _ headTok headPrec _ names nlits _ _ _ _ hadd =>
      unfold Env.addNotation at hadd
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hadd
      cases htf : senv.mathEnv.term? f with
      | none => simp [htf] at hadd
      | some t =>
          simp only [htf] at hadd
          split at hadd; · cases hadd
          cases hnh : senv.mathEnv.newHead headTok with
          | error _ => simp [hnh] at hadd
          | ok _ =>
              simp only [hnh] at hadd
              cases hsp : senv.mathEnv.setPrec headTok (rawPrecToPrec headPrec) with
              | error _ => simp [hsp] at hadd
              | ok e1 =>
                  simp only [hsp] at hadd
                  cases hnl : notationLits names (rawPrecToPrec headPrec) nlits with
                  | error _ => simp [hnl] at hadd
                  | ok flits =>
                      simp only [hnl] at hadd
                      split at hadd; · cases hadd
                      split at hadd
                      · cases hadd
                      · next res hfor =>
                          rcases res with ⟨resE, resP⟩
                          have htermsFor : ∀ (f : NLit → Env × Option NLit → Except String (ForInStep (Env × Option NLit))),
                              (∀ item s e' p',
                                (f item s = Except.ok (ForInStep.yield (e', p')) ∨
                                 f item s = Except.ok (ForInStep.done (e', p'))) →
                                e'.terms = s.1.terms) →
                              ∀ (xs : List NLit) (e0 eEnd : Env) (p0 pEnd : Option NLit),
                                forIn xs (e0, p0) f = Except.ok (eEnd, pEnd) →
                                eEnd.terms = e0.terms := by
                            intro f hpres xs
                            induction xs with
                            | nil =>
                                intro e0 eEnd p0 pEnd hf
                                simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
                                exact hf.1.symm ▸ rfl
                            | cons x xr ihx =>
                                intro e0 eEnd p0 pEnd hf
                                rw [List.forIn_cons] at hf
                                cases hfx : f x (e0, p0) with
                                | error _ => simp [hfx, bind, Except.bind] at hf
                                | ok step =>
                                    cases step with
                                    | done stDone =>
                                        simp only [hfx, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hf
                                        subst hf
                                        exact hpres x (e0, p0) eEnd pEnd (Or.inr hfx)
                                    | yield stNext =>
                                        rcases stNext with ⟨eN, pN⟩
                                        simp only [hfx, bind, Except.bind] at hf
                                        exact (ihx eN eEnd pN pEnd hf).trans
                                          (hpres x (e0, p0) eN pN (Or.inl hfx))
                          have hresT : resE.terms = e1.terms := by
                            refine htermsFor _ ?_ nlits e1 resE none resP hfor
                            intro item s e' p' hstep
                            rcases s with ⟨eS, pS⟩
                            cases item with
                            | var _ =>
                                rcases hstep with hstep | hstep <;>
                                  simp only [Except.ok.injEq, ForInStep.yield.injEq, reduceCtorEq, Prod.mk.injEq] at hstep
                                exact hstep.1.symm ▸ rfl
                            | const c q =>
                                cases pS with
                                | none =>
                                    cases h1 : eS.setPrec c q with
                                    | error _ => rcases hstep with hstep | hstep <;> simp [h1] at hstep
                                    | ok v =>
                                        rcases hstep with hstep | hstep <;>
                                          simp only [h1, Except.ok.injEq, ForInStep.yield.injEq, reduceCtorEq, Prod.mk.injEq] at hstep
                                        exact hstep.1.symm ▸ (setPrec_fields h1).2.2.2.2.2.2.1
                                | some pr =>
                                    cases pr with
                                    | const _ _ =>
                                        cases h1 : eS.setPrec c q with
                                        | error _ => rcases hstep with hstep | hstep <;> simp [h1] at hstep
                                        | ok v =>
                                            rcases hstep with hstep | hstep <;>
                                              simp only [h1, Except.ok.injEq, ForInStep.yield.injEq, reduceCtorEq, Prod.mk.injEq] at hstep
                                            exact hstep.1.symm ▸ (setPrec_fields h1).2.2.2.2.2.2.1
                                    | var _ =>
                                        dsimp only at hstep
                                        split at hstep
                                        · rcases hstep with hstep | hstep <;> cases hstep
                                        · cases h1 : eS.setPrec c q with
                                          | error _ => rcases hstep with hstep | hstep <;> simp [h1] at hstep
                                          | ok v =>
                                              rcases hstep with hstep | hstep <;>
                                                simp only [h1, Except.ok.injEq, ForInStep.yield.injEq, reduceCtorEq, Prod.mk.injEq] at hstep
                                              exact hstep.1.symm ▸ (setPrec_fields h1).2.2.2.2.2.2.1
                          have he1T : e1.terms = senv.mathEnv.terms := (setPrec_fields hsp).2.2.2.2.2.2.1
                          split at hadd
                          · cases hsa : resE.setAssoc (rawPrecToPrec headPrec) true with
                            | error _ => simp [hsa] at hadd
                            | ok e3 =>
                                simp only [hsa, Except.ok.injEq] at hadd; subst hadd
                                exact ⟨rfl, (setAssoc_fields hsa).2.2.2.2.2.2.1.trans (hresT.trans he1T)⟩
                          · simp only [Except.ok.injEq] at hadd; subst hadd
                            exact ⟨rfl, hresT.trans he1T⟩

theorem nextDeclLoopAux_sound
    {want : WantDecl} {k : OuterKw} {mods : SortInfo} {st' : SpecByteState} :
    ∀ (fuel : Nat) (senv : SpecDeclEnv) (st : SpecByteState),
      SpecStateRefines senv st →
      st.bytesOk = true →
      nextDeclLoopAux fuel want st = some (k, mods, st') →
      ∃ senv',
        st'.bytesOk = true ∧
        senv'.termIdx = senv.termIdx ∧
        senv'.mathEnv.terms = senv.mathEnv.terms ∧
        SpecStateRefines senv' st' ∧
        NextDeclCont want senv st.rest k mods senv' st' := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [nextDeclLoopAux] at h
  | succ fuel ih =>
      intro senv st href hbok hrun
      have hbv0 : BytesValid st.rest := href.bytesValid hbok
      unfold nextDeclLoopAux at hrun
      cases hm : parseSortModsBytes 0 ⟨false, false, false, false⟩ st.rest with
      | none => simp [hm] at hrun
      | some quad =>
          rcases quad with ⟨k0, anyMod, m0, nrest⟩
          simp only [hm] at hrun
          have hsp := parseSortModsBytes_spec 8 0 _ st.rest k0 anyMod m0 nrest
            (by omega) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hm
          cases k0 with
          | sort =>
              by_cases hw : (want == .sort_) = true
              · have hweq : want = .sort_ := beq_iff_eq.mp hw
                subst hweq
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
                rcases hrun with ⟨rfl, rfl, rfl⟩
                obtain ⟨_, hv1, hlx1⟩ := hsp.2 (by decide)
                obtain ⟨mpT, mpTr, hmpD, hmpF, hmpE⟩ := mod_pure_derives m0.pure
                obtain ⟨msT, msTr, hmsD, hmsF, hmsE⟩ := mod_strict_derives m0.strict
                obtain ⟨mprT, mprTr, hmprD, hmprF, hmprE⟩ := mod_provable_derives m0.provable
                obtain ⟨mfT, mfTr, hmfD, hmfF, hmfE⟩ := mod_free_derives m0.free
                refine ⟨senv, hbok, rfl, rfl, by simpa [hbok] using specStateRefines_with_rest href (hv1 hbv0),
                  rfl, mpT, msT, mprT, mfT, mpTr, msTr, mprTr, mfTr,
                  hmpD, hmpF, hmsD, hmsF, hmprD, hmprF, hmfD, hmfF, ?_⟩
                intro stmt stmtToks stmtTree senv'' entry rest entries hd hdc hst hlxR htail
                have htoksEq : sortModTokens 0 m0 = mpT ++ msT ++ mprT ++ mfT := by
                  simp [sortModTokens, hmpE, hmsE, hmprE, hmfE]
                exact specSuffixMeaning_consSome hbv0 hd hdc hst
                  (fun toks ht => by
                    have h := hlx1 (stmtToks ++ toks) (hlxR toks ht)
                    rw [htoksEq] at h
                    simpa [OuterKw.toToken, List.append_assoc] using h)
                  htail
              · simp [hw] at hrun
          | term =>
              by_cases hcond : (!anyMod && want == .term_) = true
              · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
                rcases hrun with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
                rcases hcond with ⟨hany, rfl⟩
                obtain ⟨_, hv1, hlx1⟩ := (hsp.1 hany).2.2.2 (by decide)
                refine ⟨senv, hbok, rfl, rfl, by simpa [hbok] using specStateRefines_with_rest href (hv1 hbv0),
                  Or.inl rfl, fun stmt stmtToks stmtTree senv'' entry rest entries hd hdc hst hlxR htail =>
                    specSuffixMeaning_consSome hbv0 hd hdc hst
                      (fun toks ht => by simpa [OuterKw.toToken] using hlx1 (stmtToks ++ toks) (hlxR toks ht))
                      htail⟩
              · simp [hcond] at hrun
          | def_ =>
              by_cases hcond : (!anyMod && want == .term_) = true
              · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
                rcases hrun with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
                rcases hcond with ⟨hany, rfl⟩
                obtain ⟨_, hv1, hlx1⟩ := (hsp.1 hany).2.2.2 (by decide)
                refine ⟨senv, hbok, rfl, rfl, by simpa [hbok] using specStateRefines_with_rest href (hv1 hbv0),
                  Or.inr rfl, fun stmt stmtToks stmtTree senv'' entry rest entries hd hdc hst hlxR htail =>
                    specSuffixMeaning_consSome hbv0 hd hdc hst
                      (fun toks ht => by simpa [OuterKw.toToken] using hlx1 (stmtToks ++ toks) (hlxR toks ht))
                      htail⟩
              · simp [hcond] at hrun
          | axiom_ =>
              by_cases hcond : (!anyMod && want == .axiom_) = true
              · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
                rcases hrun with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
                rcases hcond with ⟨hany, rfl⟩
                obtain ⟨_, hv1, hlx1⟩ := (hsp.1 hany).2.2.2 (by decide)
                refine ⟨senv, hbok, rfl, rfl, by simpa [hbok] using specStateRefines_with_rest href (hv1 hbv0),
                  rfl, fun stmt stmtToks stmtTree senv'' entry rest entries hd hdc hst hlxR htail =>
                    specSuffixMeaning_consSome hbv0 hd hdc hst
                      (fun toks ht => by simpa [OuterKw.toToken] using hlx1 (stmtToks ++ toks) (hlxR toks ht))
                      htail⟩
              · simp [hcond] at hrun
          | theorem_ =>
              by_cases hcond : (!anyMod && want == .thm_) = true
              · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
                rcases hrun with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
                rcases hcond with ⟨hany, rfl⟩
                obtain ⟨_, hv1, hlx1⟩ := (hsp.1 hany).2.2.2 (by decide)
                refine ⟨senv, hbok, rfl, rfl, by simpa [hbok] using specStateRefines_with_rest href (hv1 hbv0),
                  rfl, fun stmt stmtToks stmtTree senv'' entry rest entries hd hdc hst hlxR htail =>
                    specSuffixMeaning_consSome hbv0 hd hdc hst
                      (fun toks ht => by simpa [OuterKw.toToken] using hlx1 (stmtToks ++ toks) (hlxR toks ht))
                      htail⟩
              · simp [hcond] at hrun
          | delimiter =>
              cases anyMod with
              | true => simp at hrun
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hrun
                  cases hd : stmtDelimiter { st with rest := nrest } with
                  | none => simp [hd] at hrun
                  | some st2 =>
                      simp only [hd, Option.bind_some] at hrun
                      obtain ⟨_, hv1, hlx1⟩ := (hsp.1 rfl).2.2.2 (by decide)
                      have href1 : SpecStateRefines senv { st with rest := nrest } := by
                        simpa [hbok] using specStateRefines_with_rest href (hv1 hbv0)
                      obtain ⟨senvMid, stmt, stmtToks, stmtTree, _, hbok2, hder, hdec, hstep, href2, hlx2⟩ :=
                        stmtDelimiter_sound href1 hbok hd
                      obtain ⟨htIdxMid, htEnvMid⟩ := stepStmt_none_preserves_terms hstep
                      obtain ⟨senv', hbok', htIdx', htEnv', href', hcont⟩ := ih senvMid st2 href2 hbok2 hrun
                      exact ⟨senv', hbok', htIdx'.trans htIdxMid, htEnv'.trans htEnvMid, href',
                        nextDeclCont_consNone hbv0 hder hdec hstep
                          (fun toks ht => by simpa [OuterKw.toToken] using hlx1 _ (hlx2 toks ht)) hcont⟩
          | prefix_ =>
              cases anyMod with
              | true => simp at hrun
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hrun
                  cases hd : stmtSimpleNota .prefix_ { st with rest := nrest } with
                  | none => simp [hd] at hrun
                  | some st2 =>
                      simp only [hd, Option.bind_some] at hrun
                      obtain ⟨_, hv1, hlx1⟩ := (hsp.1 rfl).2.2.2 (by decide)
                      have href1 : SpecStateRefines senv { st with rest := nrest } := by
                        simpa [hbok] using specStateRefines_with_rest href (hv1 hbv0)
                      obtain ⟨senvMid, stmt, stmtToks, stmtTree, _, hbok2, hder, hdec, hstep, href2, hlx2⟩ :=
                        stmtSimpleNota_sound href1 hbok hd
                      obtain ⟨htIdxMid, htEnvMid⟩ := stepStmt_none_preserves_terms hstep
                      obtain ⟨senv', hbok', htIdx', htEnv', href', hcont⟩ := ih senvMid st2 href2 hbok2 hrun
                      exact ⟨senv', hbok', htIdx'.trans htIdxMid, htEnv'.trans htEnvMid, href',
                        nextDeclCont_consNone hbv0 hder hdec hstep
                          (fun toks ht => by simpa [OuterKw.toToken, SimpleNotaKind.toToken] using hlx1 _ (hlx2 toks ht)) hcont⟩
          | infixl_ =>
              cases anyMod with
              | true => simp at hrun
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hrun
                  cases hd : stmtSimpleNota .infixl_ { st with rest := nrest } with
                  | none => simp [hd] at hrun
                  | some st2 =>
                      simp only [hd, Option.bind_some] at hrun
                      obtain ⟨_, hv1, hlx1⟩ := (hsp.1 rfl).2.2.2 (by decide)
                      have href1 : SpecStateRefines senv { st with rest := nrest } := by
                        simpa [hbok] using specStateRefines_with_rest href (hv1 hbv0)
                      obtain ⟨senvMid, stmt, stmtToks, stmtTree, _, hbok2, hder, hdec, hstep, href2, hlx2⟩ :=
                        stmtSimpleNota_sound href1 hbok hd
                      obtain ⟨htIdxMid, htEnvMid⟩ := stepStmt_none_preserves_terms hstep
                      obtain ⟨senv', hbok', htIdx', htEnv', href', hcont⟩ := ih senvMid st2 href2 hbok2 hrun
                      exact ⟨senv', hbok', htIdx'.trans htIdxMid, htEnv'.trans htEnvMid, href',
                        nextDeclCont_consNone hbv0 hder hdec hstep
                          (fun toks ht => by simpa [OuterKw.toToken, SimpleNotaKind.toToken] using hlx1 _ (hlx2 toks ht)) hcont⟩
          | infixr_ =>
              cases anyMod with
              | true => simp at hrun
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hrun
                  cases hd : stmtSimpleNota .infixr_ { st with rest := nrest } with
                  | none => simp [hd] at hrun
                  | some st2 =>
                      simp only [hd, Option.bind_some] at hrun
                      obtain ⟨_, hv1, hlx1⟩ := (hsp.1 rfl).2.2.2 (by decide)
                      have href1 : SpecStateRefines senv { st with rest := nrest } := by
                        simpa [hbok] using specStateRefines_with_rest href (hv1 hbv0)
                      obtain ⟨senvMid, stmt, stmtToks, stmtTree, _, hbok2, hder, hdec, hstep, href2, hlx2⟩ :=
                        stmtSimpleNota_sound href1 hbok hd
                      obtain ⟨htIdxMid, htEnvMid⟩ := stepStmt_none_preserves_terms hstep
                      obtain ⟨senv', hbok', htIdx', htEnv', href', hcont⟩ := ih senvMid st2 href2 hbok2 hrun
                      exact ⟨senv', hbok', htIdx'.trans htIdxMid, htEnv'.trans htEnvMid, href',
                        nextDeclCont_consNone hbv0 hder hdec hstep
                          (fun toks ht => by simpa [OuterKw.toToken, SimpleNotaKind.toToken] using hlx1 _ (hlx2 toks ht)) hcont⟩
          | notation_ =>
              cases anyMod with
              | true => simp at hrun
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hrun
                  cases hd : stmtGenNota { st with rest := nrest } with
                  | none => simp [hd] at hrun
                  | some st2 =>
                      simp only [hd, Option.bind_some] at hrun
                      obtain ⟨_, hv1, hlx1⟩ := (hsp.1 rfl).2.2.2 (by decide)
                      have href1 : SpecStateRefines senv { st with rest := nrest } := by
                        simpa [hbok] using specStateRefines_with_rest href (hv1 hbv0)
                      obtain ⟨senvMid, stmt, stmtToks, stmtTree, _, hbok2, hder, hdec, hstep, href2, hlx2⟩ :=
                        stmtGenNota_sound href1 hbok hd
                      obtain ⟨htIdxMid, htEnvMid⟩ := stepStmt_none_preserves_terms hstep
                      obtain ⟨senv', hbok', htIdx', htEnv', href', hcont⟩ := ih senvMid st2 href2 hbok2 hrun
                      exact ⟨senv', hbok', htIdx'.trans htIdxMid, htEnv'.trans htEnvMid, href',
                        nextDeclCont_consNone hbv0 hder hdec hstep
                          (fun toks ht => by simpa [OuterKw.toToken] using hlx1 _ (hlx2 toks ht)) hcont⟩
          | coercion =>
              cases anyMod with
              | true => simp at hrun
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hrun
                  cases hd : stmtCoercion { st with rest := nrest } with
                  | none => simp [hd] at hrun
                  | some st2 =>
                      simp only [hd, Option.bind_some] at hrun
                      obtain ⟨_, hv1, hlx1⟩ := (hsp.1 rfl).2.2.2 (by decide)
                      have href1 : SpecStateRefines senv { st with rest := nrest } := by
                        simpa [hbok] using specStateRefines_with_rest href (hv1 hbv0)
                      obtain ⟨senvMid, stmt, stmtToks, stmtTree, _, hbok2, hder, hdec, hstep, href2, hlx2⟩ :=
                        stmtCoercion_sound href1 hbok hd
                      obtain ⟨htIdxMid, htEnvMid⟩ := stepStmt_none_preserves_terms hstep
                      obtain ⟨senv', hbok', htIdx', htEnv', href', hcont⟩ := ih senvMid st2 href2 hbok2 hrun
                      exact ⟨senv', hbok', htIdx'.trans htIdxMid, htEnv'.trans htEnvMid, href',
                        nextDeclCont_consNone hbv0 hder hdec hstep
                          (fun toks ht => by simpa [OuterKw.toToken] using hlx1 _ (hlx2 toks ht)) hcont⟩
          | none =>
              by_cases hcond : (!anyMod && want == .end_ && nrest.isEmpty) = true
              · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
                rcases hrun with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff] at hcond
                rcases hcond with ⟨⟨hany, rfl⟩, hnrest⟩
                have hreq := (hsp.1 hany).2.2.1 rfl
                rw [hnrest] at hreq
                refine ⟨senv, hbok, rfl, rfl, by simpa [hnrest, hreq] using href, rfl, hnrest, ?_⟩
                rw [← hreq]; exact specSuffixMeaning_nil senv
              · simp [hcond] at hrun
          | free | import_ | input_ | max | output_ | prec | provable | pure | strict =>
              simp at hrun

/-- **Soundness of `nextDecl`** (`MM0Spec.module` lines 2510–2639): handles the one-shot Stage 0
byte validity check + whitespace skip when `st.bytesOk = false`, then runs `nextDeclLoopAux_sound`. -/
theorem nextDecl_sound
    {want : WantDecl} {senv : SpecDeclEnv} {st st' : SpecByteState}
    {k : OuterKw} {mods : SortInfo}
    (href : SpecStateRefines senv st)
    (hrun : nextDecl want st = some (k, mods, st')) :
    ∃ senv',
      st'.bytesOk = true ∧
      senv'.termIdx = senv.termIdx ∧
      senv'.mathEnv.terms = senv.mathEnv.terms ∧
      SpecStateRefines senv' st' ∧
      NextDeclCont want senv st.rest k mods senv' st' := by
  unfold nextDecl at hrun
  cases hbok : st.bytesOk with
  | true =>
      simp only [hbok, ↓reduceIte] at hrun
      exact nextDeclLoopAux_sound (st.rest.length + 1) senv st href hbok hrun
  | false =>
      simp only [hbok, Bool.false_eq_true, ↓reduceIte] at hrun
      cases hchk : specCheckBytes st.rest with
      | false => simp [hchk] at hrun
      | true =>
          simp only [hchk, ↓reduceIte] at hrun
          have hbv0 : BytesValid st.rest := specCheckBytes_sound st.rest hchk
          have hbvW : BytesValid (wsOuter st.rest) := (wsOuter_spec st.rest).2.1 hbv0
          have hrefW : SpecStateRefines senv { st with rest := wsOuter st.rest, bytesOk := true } :=
            specStateRefines_with_rest href hbvW
          obtain ⟨senv', hbok', htIdx', htEnv', href', hcont⟩ :=
            nextDeclLoopAux_sound ((wsOuter st.rest).length + 1) senv _ hrefW rfl hrun
          exact ⟨senv', hbok', htIdx', htEnv', href', nextDeclCont_of_wsOuter hbv0 hcont⟩

/-! ### Section 5b-3d: Declaration Steps (`spec.step-{sort,term,thm,finish}`, `MM0Spec.module` lines 2646–2735) -/

private theorem specStateRefines_addSort
    {senv : SpecDeclEnv} {st : SpecByteState} {name : String} {isProv : Bool} {r : List UInt8}
    (href : SpecStateRefines senv st)
    (hfresh : st.sortMap.lookup name = none)
    (hbvR : BytesValid r) :
    ∃ env',
      envAddSort senv.mathEnv name isProv = .ok env' ∧
      SpecStateRefines
        { senv with mathEnv := env', sortIdx := senv.sortIdx ++ [(name, senv.nextSort)], nextSort := senv.nextSort + 1 }
        { st with
          rest := r, bytesOk := true,
          sortMap := st.sortMap ++ [(name, st.nsorts)],
          nsorts := st.nsorts + 1,
          coe := if isProv then st.coe.setProv st.nsorts st.nsorts else st.coe } := by
  have hfreshIdx : senv.sortIdx.lookup name = none := href.sortMapEq ▸ hfresh
  have hnoSort : senv.mathEnv.sorts.any (·.1 == name) = false := by
    cases h : senv.mathEnv.sorts.any (·.1 == name) with
    | false => rfl
    | true =>
        obtain ⟨⟨sn, pr⟩, hmem, heq⟩ := List.any_eq_true.mp h
        have hsn : sn = name := beq_iff_eq.mp heq
        subst hsn
        have hs := (href.sorts.2.2.2.2 sn).mpr ⟨pr, hmem⟩
        simp [hfreshIdx] at hs
  set env' : Env := { senv.mathEnv with sorts := senv.mathEnv.sorts ++ [(name, isProv)] }
  have hadd : envAddSort senv.mathEnv name isProv = .ok env' := by
    unfold envAddSort; simp [hnoSort, env']
  have hwf' : EnvWF env' := envWF_addSort href.envWF hadd
  obtain ⟨hsmap', hcoe'⟩ := coeStateRel_addSort href.envWF href.sorts href.coe hadd
  have hlookupOld : ∀ s sid, senv.sortIdx.lookup s = some sid →
      (senv.sortIdx ++ [(name, st.nsorts)]).lookup s = some sid := by
    intro s sid hl; rw [List.lookup_append, hl]; rfl
  refine ⟨env', hadd,
    { bytesValid := fun _ => hbvR
      sortMapEq := by simp [href.sortMapEq, href.nsortsEq]
      termMapEq := href.termMapEq
      thmNamesEq := href.thmNamesEq
      nsortsEq := by simp [href.nsortsEq]
      ntermsEq := href.ntermsEq
      nthmsEq := href.nthmsEq
      envWF := hwf'
      sorts := by simpa [href.nsortsEq] using hsmap'
      terms := by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := href.terms
        refine ⟨h1, h2, h3, h4, fun f tid hf => ?_, fun f hf => h6 f hf⟩
        obtain ⟨ts, decl, htf, htsig, hlen, hargs, hret⟩ := h5 f tid hf
        refine ⟨ts, decl, htf, htsig, hlen, fun i hi => ?_, by rw [← href.nsortsEq]; exact hlookupOld _ _ hret⟩
        have ha := hargs i hi
        dsimp only at ha ⊢
        cases hdi : decl.arguments[i]? with
        | none => rw [hdi] at ha; exact ha
        | some b =>
            rw [hdi] at ha
            cases b with
            | bound s => exact ⟨ha.1, by rw [← href.nsortsEq]; exact hlookupOld _ _ ha.2⟩
            | regular s ds => exact ⟨ha.1, by rw [← href.nsortsEq]; exact hlookupOld _ _ ha.2⟩
      coe := by simpa [href.nsortsEq] using hcoe'
      delims := href.delims
      notas := notationsRel_of_env_eq href.notas rfl rfl rfl rfl rfl rfl }⟩

private theorem specStateRefines_addTerm
    {senv : SpecDeclEnv} {st : SpecByteState} {name : String} {r : List UInt8}
    {decl : TermDecl} {argSigs : List (String × Bool)} {rsName : String}
    (href : SpecStateRefines senv st)
    (hfresh : st.termMap.lookup name = none)
    (hbvR : BytesValid r)
    (hargLen : argSigs.length = decl.arguments.length)
    (hrsLu : senv.sortIdx.lookup rsName = some decl.resultSort)
    (hallSigs : ∀ i, i < decl.arguments.length →
      ∃ sn sid bnd, argSigs[i]? = some (sn, bnd) ∧ senv.sortIdx.lookup sn = some sid ∧
        ((bnd = true ∧ decl.arguments[i]? = some (.bound sid)) ∨
         (bnd = false ∧ ∃ ds, decl.arguments[i]? = some (.regular sid ds)))) :
    ∃ env',
      envAddTerm senv.mathEnv ⟨name, argSigs, rsName⟩ = .ok env' ∧
      SpecStateRefines
        { senv with mathEnv := env', termIdx := senv.termIdx ++ [(name, senv.nextTerm)], nextTerm := senv.nextTerm + 1 }
        { st with
          rest := r, bytesOk := true,
          termMap := st.termMap ++ [(name, st.nterms)],
          nterms := st.nterms + 1,
          termSig := fun i => if i == st.nterms then some decl else st.termSig i } := by
  have hfreshIdx : senv.termIdx.lookup name = none := href.termMapEq ▸ hfresh
  have hnoTerm : senv.mathEnv.terms.any (·.name == name) = false := by
    cases h : senv.mathEnv.terms.any (·.name == name) with
    | false => rfl
    | true =>
        obtain ⟨t, htMem, htEq⟩ := List.any_eq_true.mp h
        have hfind : (senv.mathEnv.term? name).isSome = true := by
          unfold Env.term?
          cases hf : senv.mathEnv.terms.find? (·.name == name) with
          | some _ => rfl
          | none =>
              have hne := List.find?_eq_none.mp hf t htMem
              rw [htEq] at hne; exact absurd rfl hne
        have hlu := href.terms.2.2.2.2.2 name hfind
        simp [hfreshIdx] at hlu
  have hnoFind : senv.mathEnv.terms.find? (·.name == name) = none := by
    apply List.find?_eq_none.mpr
    intro t ht heq
    have : senv.mathEnv.terms.any (·.name == name) = true := List.any_eq_true.mpr ⟨t, ht, heq⟩
    rw [hnoTerm] at this; cases this
  have hsortAny : ∀ sn sid, senv.sortIdx.lookup sn = some sid → senv.mathEnv.sorts.any (·.1 == sn) = true := by
    intro sn sid hlu
    obtain ⟨pr, hmem⟩ := (href.sorts.2.2.2.2 sn).mp (by simp [hlu])
    exact List.any_eq_true.mpr ⟨(sn, pr), hmem, beq_self_eq_true sn⟩
  have hretAny : senv.mathEnv.sorts.any (·.1 == rsName) = true := hsortAny rsName decl.resultSort hrsLu
  have hargsAll : argSigs.all (fun a => senv.mathEnv.sorts.any (·.1 == a.1)) = true := by
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨i, hi, haEq⟩ := List.getElem_of_mem ha
    obtain ⟨sn, sid, bnd, hgi, hslu, _⟩ := hallSigs i (by omega)
    rw [List.getElem?_eq_getElem hi, haEq] at hgi
    cases Option.some.inj hgi
    exact hsortAny sn sid hslu
  let ts : TermSig := ⟨name, argSigs, rsName⟩
  set env' : Env := { senv.mathEnv with terms := senv.mathEnv.terms ++ [ts] }
  have hadd : envAddTerm senv.mathEnv ts = .ok env' := by
    unfold envAddTerm; simp [ts, hnoTerm, hretAny, hargsAll, env']
  have hwf' : EnvWF env' := envWF_addTerm href.envWF hadd
  have hcoe' := coeStateRel_addTerm (nterms := senv.nextTerm) href.coe hadd
  have htm' : TermMapRel env' senv.sortIdx (senv.termIdx ++ [(name, senv.nextTerm)])
      (fun i => if i == st.nterms then some decl else st.termSig i) (st.nterms + 1) := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := href.terms
    refine ⟨by simp [h1], fun f tid hlu => ?_, fun f1 f2 tid hl1 hl2 => ?_, fun tid hlt => ?_, fun f tid hlu => ?_, fun f hf => ?_⟩
    · rw [List.lookup_append] at hlu
      cases ho : senv.termIdx.lookup f with
      | some t0 =>
          simp only [ho, Option.or, Option.some.injEq] at hlu; subst hlu
          have := h2 f t0 ho; omega
      | none =>
          simp only [ho, Option.or, List.lookup_cons] at hlu
          cases hfn : (f == name) with
          | true => simp [hfn] at hlu; subst tid; have := href.ntermsEq; omega
          | false => simp [hfn] at hlu
    · rw [List.lookup_append] at hl1 hl2
      cases ho1 : senv.termIdx.lookup f1 with
      | some t1 =>
          simp only [ho1, Option.or, Option.some.injEq] at hl1; subst t1
          have ht1Lt := h2 f1 tid ho1
          cases ho2 : senv.termIdx.lookup f2 with
          | some t2 =>
              simp only [ho2, Option.or, Option.some.injEq] at hl2; subst t2
              exact h3 f1 f2 tid ho1 ho2
          | none =>
              simp only [ho2, Option.or, List.lookup_cons] at hl2
              cases hfn : (f2 == name) <;> simp [hfn] at hl2
              have := href.ntermsEq; omega
      | none =>
          simp only [ho1, Option.or, List.lookup_cons] at hl1
          cases hf1n : (f1 == name) with
          | false => simp [hf1n] at hl1
          | true =>
              simp [hf1n] at hl1; subst tid
              cases ho2 : senv.termIdx.lookup f2 with
              | some t2 =>
                  simp only [ho2, Option.or, Option.some.injEq] at hl2
                  have := h2 f2 t2 ho2; have := href.ntermsEq; omega
              | none =>
                  simp only [ho2, Option.or, List.lookup_cons] at hl2
                  cases hf2n : (f2 == name) with
                  | false => simp [hf2n] at hl2
                  | true => exact (beq_iff_eq.mp hf1n).trans (beq_iff_eq.mp hf2n).symm
    · by_cases hlt' : tid < st.nterms
      · obtain ⟨f, hf⟩ := h4 tid hlt'
        exact ⟨f, by rw [List.lookup_append, hf]; rfl⟩
      · have heq : tid = st.nterms := by omega
        subst heq
        exact ⟨name, by rw [List.lookup_append, hfreshIdx]; simp [href.ntermsEq]⟩
    · rw [List.lookup_append] at hlu
      cases ho : senv.termIdx.lookup f with
      | some t0 =>
          simp only [ho, Option.or, Option.some.injEq] at hlu; subst hlu
          have ht0Lt := h2 f t0 ho
          obtain ⟨ts0, decl0, htf0, htsig0, hlen0, hargs0, hret0⟩ := h5 f t0 ho
          refine ⟨ts0, decl0, ?_, by simp [beq_false_of_ne (by omega : t0 ≠ st.nterms), htsig0], hlen0, hargs0, hret0⟩
          unfold Env.term? at htf0 ⊢; dsimp only [env']; rw [List.find?_append, htf0]; rfl
      | none =>
          simp only [ho, Option.or, List.lookup_cons] at hlu
          cases hfn : (f == name) with
          | false => simp [hfn] at hlu
          | true =>
              simp [hfn] at hlu; subst tid
              have hfeq : f = name := beq_iff_eq.mp hfn
              subst hfeq
              refine ⟨ts, decl, ?_, by simp [href.ntermsEq], hargLen.symm, fun i hi => ?_, hrsLu⟩
              · unfold Env.term?; dsimp only [env']; rw [List.find?_append, hnoFind]; simp [ts]
              · have hiA : i < argSigs.length := hi
                obtain ⟨sn, sid, bnd, hgi, hslu, hbr⟩ := hallSigs i (by omega)
                have hge : ts.args[i] = (sn, bnd) := by
                  have h1' : argSigs[i]? = some argSigs[i] := List.getElem?_eq_getElem hiA
                  rw [h1'] at hgi; exact Option.some.inj hgi
                rw [hge]; dsimp only
                rcases hbr with ⟨rfl, hdi⟩ | ⟨rfl, ds, hdi⟩
                · rw [hdi]; exact ⟨rfl, hslu⟩
                · rw [hdi]; exact ⟨rfl, hslu⟩
    · unfold Env.term? at hf; dsimp only [env'] at hf; rw [List.find?_append] at hf
      cases ho : senv.mathEnv.terms.find? (·.name == f) with
      | some _ =>
          have hl := h6 f (by unfold Env.term?; simp [ho])
          cases hlu : senv.termIdx.lookup f with
          | none => simp [hlu] at hl
          | some _ => rw [List.lookup_append, hlu]; rfl
      | none =>
          simp only [ho, List.find?_cons, ts] at hf
          cases hfn : (name == f) with
          | false => simp [hfn] at hf
          | true =>
              have hfeq : f = name := (beq_iff_eq.mp hfn).symm
              subst hfeq
              rw [List.lookup_append, hfreshIdx]; simp
  have hnotas' : SpecNotationsRel env' (st.termMap ++ [(name, st.nterms)]) st.tokMap st.tokens
      st.prefixes st.infixes st.precAssoc :=
    { href.notas with
      tokPref := fun s tokId tk pid tp pr hl hg hp hpr hpg => by
        obtain ⟨n, hnf, hv, hteq, htlu, ⟨ts0, htf0, hna⟩, hsl⟩ :=
          href.notas.tokPref s tokId tk pid tp pr hl hg hp hpr hpg
        refine ⟨n, hnf, hv, hteq, by rw [List.lookup_append, htlu]; rfl,
          ⟨ts0, by unfold Env.term? at htf0 ⊢; dsimp only [env']; rw [List.find?_append, htf0]; rfl, hna⟩, hsl⟩
      tokInf := fun s tokId tk iid tp hl hg hi hpr => by
        obtain ⟨inf, op, hig, hif, hle, heq, hra, htlu⟩ :=
          href.notas.tokInf s tokId tk iid tp hl hg hi hpr
        exact ⟨inf, op, hig, hif, hle, heq, hra, by rw [List.lookup_append, htlu]; rfl⟩ }
  refine ⟨env', hadd,
    { bytesValid := fun _ => hbvR
      sortMapEq := href.sortMapEq
      termMapEq := by simp [href.termMapEq, href.ntermsEq]
      thmNamesEq := href.thmNamesEq
      nsortsEq := href.nsortsEq
      ntermsEq := by simp [href.ntermsEq]
      nthmsEq := href.nthmsEq
      envWF := hwf'
      sorts := href.sorts
      terms := htm'
      coe := hcoe'
      delims := href.delims
      notas := hnotas' }⟩

/-- Exact transcription of `spec.step-sort` (`MM0Spec.module` lines 2647–2662). -/
def stepSortBytes (st : SpecByteState) (idx : Nat) (emods : SortInfo) : Option SpecByteState := do
  let (_, mods, st1) ← nextDecl .sort_ st
  let (name, r1) ← lexNamedIdent st1.rest
  if idx != st1.nsorts || mods != emods || (st1.sortMap.lookup name).isSome then none
  let r2 ← chOuter 0x3B r1
  let coe' := if mods.provable then st1.coe.setProv idx idx else st1.coe
  some { st1 with
    rest := r2
    sortMap := st1.sortMap ++ [(name, idx)]
    nsorts := st1.nsorts + 1
    coe := coe' }

/-- **Soundness of `stepSortBytes`:** consumes one `sort` statement (plus any preceding non-exporting
statements), preserving `SpecStateRefines` and prepending `.sort idx emods` to `SpecSuffixMeaning`. -/
theorem stepSortBytes_sound
    {senv : SpecDeclEnv} {st st' : SpecByteState} {idx : Nat} {emods : SortInfo}
    (href : SpecStateRefines senv st)
    (hrun : stepSortBytes st idx emods = some st') :
    ∃ senv',
      st'.bytesOk = true ∧
      SpecStateRefines senv' st' ∧
      (∀ entries, SpecSuffixMeaning senv' st'.rest entries →
        SpecSuffixMeaning senv st.rest (.sort idx emods :: entries)) := by
  unfold stepSortBytes at hrun
  simp only [bind, Option.bind] at hrun
  cases hnd : nextDecl .sort_ st with
  | none => simp [hnd] at hrun
  | some t1 =>
      rcases t1 with ⟨k, mods, st1⟩; simp only [hnd] at hrun
      cases hid : lexNamedIdent st1.rest with
      | none => simp [hid] at hrun
      | some p1 =>
          rcases p1 with ⟨name, r1⟩; simp only [hid] at hrun
          by_cases hbad : (idx != st1.nsorts || mods != emods || (st1.sortMap.lookup name).isSome) = true
          · simp [hbad] at hrun
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hrun
            cases hsemi : chOuter 0x3B r1 with
            | none => simp [hsemi] at hrun
            | some r2 =>
                simp only [hsemi, Option.some.injEq] at hrun; subst st'
                have hidxEq : idx = st1.nsorts := by
                  by_contra hne; exact hbad (by simp [bne_iff_ne, hne])
                have hmodsEq : mods = emods := by
                  by_contra hne; exact hbad (by simp [bne_iff_ne, hne])
                have hfresh : st1.sortMap.lookup name = none := by
                  cases hlu : st1.sortMap.lookup name with
                  | none => rfl
                  | some _ => exfalso; exact hbad (by simp [hlu])
                subst hmodsEq
                obtain ⟨senv1, hbok1, _, _, href1, _, mpT, msT, mprT, mfT, mpTr, msTr, mprTr, mfTr,
                  hmpD, hmpF, hmsD, hmsF, hmprD, hmprF, hmfD, hmfF, hcont⟩ := nextDecl_sound href hnd
                have hbv1 : BytesValid st1.rest := href1.bytesValid hbok1
                obtain ⟨_, hvId, hIdTok, hlxId⟩ := lexNamedIdent_spec hid
                obtain ⟨_, hvSemi, hlxSemi⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hsemi
                have hbv2 : BytesValid r2 := hvSemi (hvId hbv1)
                obtain ⟨env', hadd, href2⟩ := specStateRefines_addSort (isProv := mods.provable) href1 hfresh hbv2
                have hstmtDer : Derives mm0Stage1Grammar "statement"
                    (mpT ++ msT ++ mprT ++ mfT ++ "sort" :: [name, ";"])
                    (.node "statement_sort" [mpTr, msTr, mprTr, mfTr, .leaf "id_tok" name]) := by
                  refine Derives.node ⟨"statement_sort", "statement",
                    [.nt "mod_pure", .nt "mod_strict", .nt "mod_provable", .nt "mod_free",
                     .lit "sort", .tok "id_tok", .lit ";"]⟩
                    (by rw [stage1_prod_eq]; rfl) _ _ ?_
                  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                    DerivesItems.nt "mod_pure" hmpD (.nt "mod_strict" hmsD (.nt "mod_provable" hmprD
                      (.nt "mod_free" hmfD (.lit "sort" (.tok "id_tok" name
                        (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                        (by simp [mm0Stage1Grammar, inSortUtf8, hIdTok])
                        (.lit ";" .nil))))))
                have hstmtDec : decodeStmt (.node "statement_sort" [mpTr, msTr, mprTr, mfTr, .leaf "id_tok" name]) =
                    some (.sort name mods.pure mods.strict mods.provable mods.free) := by
                  simp [decodeStmt, decodeLeaf, hmpF, hmsF, hmprF, hmfF]
                have hidxSenv : idx = senv1.nextSort := hidxEq.trans href1.nsortsEq
                refine ⟨_, hbok1, by simpa [hidxEq, hbok1] using href2, fun entries htail => ?_⟩
                rw [hidxSenv]
                exact hcont _ [name, ";"] _ _ (.sort senv1.nextSort mods) r2 entries
                  hstmtDer hstmtDec (StepStmt.sort hadd)
                  (fun toks ht => by
                    have h59 : bytesToRawString [0x3B] = ";" := rfl
                    have hlx := hlxId _ (hlxSemi toks ht)
                    rw [h59] at hlx; exact hlx)
                  htail

/-- Exact transcription of `spec.step-term` (`MM0Spec.module` lines 2665–2704) for `is_def = false`. -/
def stepTermBytes (st : SpecByteState) (idx : Nat) (decl : TermDecl) : Option SpecByteState := do
  let (k, _, st1) ← nextDecl .term_ st
  if k != .term || idx != st1.nterms then none
  let (name, r1) ← lexNamedIdent st1.rest
  let out ← parseBinders st1 .term decl.arguments (some (decl.resultSort, decl.dependencies)) r1
  if (st1.termMap.lookup name).isSome then none
  let r2 ← chOuter 0x3B out.rest
  some { st1 with
    rest := r2
    termMap := st1.termMap ++ [(name, idx)]
    nterms := st1.nterms + 1
    termSig := fun i => if i == idx then some decl else st1.termSig i }

/-- **Soundness of `stepTermBytes`:** consumes one `term` statement, preserving `SpecStateRefines`
and prepending `.term idx decl` to `SpecSuffixMeaning`. -/
theorem stepTermBytes_sound
    {senv : SpecDeclEnv} {st st' : SpecByteState} {idx : Nat} {decl : TermDecl}
    (href : SpecStateRefines senv st)
    (hrun : stepTermBytes st idx decl = some st') :
    ∃ senv',
      st'.bytesOk = true ∧
      SpecStateRefines senv' st' ∧
      (∀ entries, SpecSuffixMeaning senv' st'.rest entries →
        SpecSuffixMeaning senv st.rest (.term idx decl :: entries)) := by
  unfold stepTermBytes at hrun
  simp only [bind, Option.bind] at hrun
  cases hnd : nextDecl .term_ st with
  | none => simp [hnd] at hrun
  | some t1 =>
      rcases t1 with ⟨k, mods, st1⟩; simp only [hnd] at hrun
      by_cases hbad1 : (k != .term || idx != st1.nterms) = true
      · simp [hbad1] at hrun
      · simp only [hbad1, Bool.false_eq_true, ↓reduceIte] at hrun
        have hkEq : k = .term := by by_contra hne; exact hbad1 (by simp [bne_iff_ne, hne])
        have hidxEq : idx = st1.nterms := by by_contra hne; exact hbad1 (by simp [bne_iff_ne, hne])
        subst hkEq
        cases hid : lexNamedIdent st1.rest with
        | none => simp [hid] at hrun
        | some p1 =>
            rcases p1 with ⟨name, r1⟩; simp only [hid] at hrun
            cases hpb : parseBinders st1 .term decl.arguments (some (decl.resultSort, decl.dependencies)) r1 with
            | none => simp [hpb] at hrun
            | some out =>
                simp only [hpb] at hrun
                by_cases hdup : (st1.termMap.lookup name).isSome = true
                · simp [hdup] at hrun
                · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hrun
                  have hfresh : st1.termMap.lookup name = none := by
                    cases hl : st1.termMap.lookup name with | none => rfl | some _ => simp [hl] at hdup
                  cases hsemi : chOuter 0x3B out.rest with
                  | none => simp [hsemi] at hrun
                  | some r2 =>
                      simp only [hsemi, Option.some.injEq] at hrun; subst st'
                      obtain ⟨senv1, hbok1, _, _, href1, _, hcont⟩ := nextDecl_sound href hnd
                      have hbv1 : BytesValid st1.rest := href1.bytesValid hbok1
                      obtain ⟨_, hvId, hIdTok, hlxId⟩ := lexNamedIdent_spec hid
                      obtain ⟨_, hbvOut, grpToks, grpTree, groups, bout, hgrpDer, hgrpDec,
                        _, _, _, _, hnoHyp, _, hbElab, rs, rds, hretOpt,
                        aToks, aTree, arrow, extraBs, extraSigs, rsName,
                        haDer, haDec, haElab, hcat, hlenTot, hrsLu, hallSigs, haLex⟩ :=
                        parseBinders_sound href1 .term decl.arguments
                          (some (decl.resultSort, decl.dependencies)) (hvId hbv1) hpb
                      cases Option.some.inj hretOpt
                      obtain ⟨_, hvSemi, hlxSemi⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hsemi
                      have hbv2 : BytesValid r2 := hvSemi hbvOut
                      obtain ⟨env', hadd, href2⟩ := specStateRefines_addTerm href1 hfresh hbv2 hlenTot hrsLu hallSigs
                      let stmtToks := name :: (grpToks ++ ":" :: (aToks ++ [";"]))
                      have hstmtDer : Derives mm0Stage1Grammar "statement" ("term" :: stmtToks)
                          (.node "statement_term" [.leaf "id_tok" name, grpTree, aTree]) := by
                        refine Derives.node ⟨"statement_term", "statement",
                          [.lit "term", .tok "id_tok", .nt "tbinders", .lit ":", .nt "arrow", .lit ";"]⟩
                          (by rw [stage1_prod_eq]; rfl) _ _ ?_
                        simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using
                          DerivesItems.lit "term" (.tok "id_tok" name
                            (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                            (by simp [mm0Stage1Grammar, inSortUtf8, hIdTok])
                            (.nt "tbinders" hgrpDer (.lit ":" (.nt "arrow" haDer (.lit ";" .nil)))))
                      have hstmtDec : decodeStmt (.node "statement_term" [.leaf "id_tok" name, grpTree, aTree]) =
                          some (.term name groups arrow) := by
                        have hg' : decodeTBinders grpTree = some groups := hgrpDec
                        simp [decodeStmt, decodeLeaf, hg', haDec]
                      have hidxSenv : idx = senv1.nextTerm := hidxEq.trans href1.ntermsEq
                      have hdeclEq : (⟨bout.formalCtx ++ extraBs, decl.resultSort, decl.dependencies⟩ : TermDecl) = decl := by
                        cases decl; simp only [TermDecl.mk.injEq, and_true]; exact hcat
                      refine ⟨_, hbok1, by simpa [hidxEq, hbok1] using href2, fun entries htail => ?_⟩
                      rw [hidxSenv, ← hdeclEq]
                      exact hcont _ stmtToks _ _ _ r2 entries hstmtDer hstmtDec
                        (StepStmt.term hnoHyp hbElab haElab hadd)
                        (fun toks ht => by
                          have h59 : bytesToRawString [0x3B] = ";" := rfl
                          have hlx := hlxId _ (haLex _ (hlxSemi toks ht))
                          rw [h59] at hlx
                          simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using hlx)
                        htail

/-! #### Arity, Formal-Range, and `canonicalizeDefBody` Bridge Helpers -/

mutual
private def EExprAritiesOk (env : Env) : EExpr → Prop
  | .var _ => True
  | .app f args =>
      (∃ ts, env.term? f = some ts ∧ args.length = ts.args.length) ∧
      EExprListAritiesOk env args

private def EExprListAritiesOk (env : Env) : List EExpr → Prop
  | [] => True
  | a :: ar => EExprAritiesOk env a ∧ EExprListAritiesOk env ar
end

private theorem eexprListAritiesOk_iff {env : Env} {args : List EExpr} :
    EExprListAritiesOk env args ↔ ∀ a ∈ args, EExprAritiesOk env a := by
  induction args with
  | nil => exact ⟨fun _ _ h => (by cases h), fun _ => trivial⟩
  | cons a ar ih =>
      constructor
      · intro ⟨ha, har⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hmr
        · exact ha
        · exact ih.mp har x hmr
      · intro hall
        exact ⟨hall a List.mem_cons_self, ih.mpr (fun x hx => hall x (List.mem_cons_of_mem _ hx))⟩

private theorem eexpr_aritiesOk_of_coePath {env : Env} (hwf : EnvWF env) :
    ∀ (fuel : Nat) (s target : String) (path : List String),
      coePath env.coercions fuel s target = some path →
      ∀ f ∈ path, ∃ ts, env.term? f = some ts ∧ ts.args.length = 1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro s target path h f hf
      unfold coePath at h; split at h
      · cases Option.some.inj h; cases hf
      · cases h
  | succ fuel ih =>
      intro s target path h f hf
      unfold coePath at h; split at h
      · cases Option.some.inj h; cases hf
      · obtain ⟨c, hcMem, hres⟩ := List.exists_of_findSome?_eq_some h
        split at hres
        · cases hcp : coePath env.coercions fuel c.tgt target with
          | none => simp [hcp] at hres
          | some rest =>
              simp only [hcp, Option.map_some, Option.some.injEq] at hres
              subst path
              rcases List.mem_cons.mp hf with rfl | hmemR
              · obtain ⟨t, htMem, htNm, htArgs, _⟩ := hwf.coe_sigs c hcMem
                have htf : env.term? t.name = some t := by
                  unfold Env.term?
                  cases hfd : env.terms.find? (·.name == t.name) with
                  | none =>
                      have := List.find?_eq_none.mp hfd t htMem
                      simp at this
                  | some t' =>
                      have ht'Mem := List.mem_of_find?_eq_some hfd
                      have ht'Eq : t'.name = t.name := beq_iff_eq.mp (by simpa using List.find?_some hfd)
                      have hteq : t' = t := eq_of_map_nodup hwf.terms_nodup ht'Mem htMem ht'Eq
                      rw [hteq]
                exact ⟨t, htNm ▸ htf, by simp [htArgs]⟩
              · exact ih c.tgt target rest hcp f hmemR
        · cases hres

private theorem eexpr_aritiesOk_of_applyPath {env : Env} {path : List String}
    (hpath : ∀ f ∈ path, ∃ ts, env.term? f = some ts ∧ ts.args.length = 1)
    {e : EExpr} (he : EExprAritiesOk env e) :
    EExprAritiesOk env (applyPath e path) := by
  induction path generalizing e with
  | nil => exact he
  | cons f rest ih =>
      apply ih (fun g hg => hpath g (List.mem_cons_of_mem _ hg))
      obtain ⟨ts, htf, hlen⟩ := hpath f List.mem_cons_self
      exact ⟨⟨ts, htf, by simp [hlen]⟩, he, trivial⟩

private theorem eexpr_aritiesOk_of_coerce {env : Env} (hwf : EnvWF env)
    {e eC : EExpr} {s target : String}
    (he : EExprAritiesOk env e) (hcoe : env.coerce e s target = .ok eC) :
    EExprAritiesOk env eC := by
  unfold Env.coerce at hcoe
  cases hcp : coePath env.coercions env.coercions.length s target with
  | none => simp [hcp] at hcoe
  | some path =>
      simp only [hcp, Except.ok.injEq] at hcoe; subst eC
      exact eexpr_aritiesOk_of_applyPath (eexpr_aritiesOk_of_coePath hwf _ s target path hcp) he

private theorem eexpr_aritiesOk_of_envArgs {env : Env} (hwf : EnvWF env)
    {scope : List Var} {t : TermSig} {xs : List ((EExpr × String) × Nat)} {argEs : List EExpr}
    (hxs : ∀ p ∈ xs, EExprAritiesOk env p.1.1)
    (hargs : env.args scope t xs = .ok argEs) :
    argEs.length = t.args.length ∧ ∀ a ∈ argEs, EExprAritiesOk env a := by
  unfold Env.args at hargs
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hargs
  split at hargs
  · cases hargs
  · next hlen =>
    have hlenEq : xs.length = t.args.length := by
      by_contra hne; exact hlen (bne_iff_ne.mpr hne)
    have hmapM : ∀ (f : ((EExpr × String) × Nat) → Except String EExpr)
        (ys : List ((EExpr × String) × Nat)) (as : List EExpr),
        (∀ p a, EExprAritiesOk env p.1.1 → f p = Except.ok a → EExprAritiesOk env a) →
        (∀ p ∈ ys, EExprAritiesOk env p.1.1) →
        ys.mapM f = Except.ok as →
        as.length = ys.length ∧ ∀ a ∈ as, EExprAritiesOk env a := by
      intro f ys
      induction ys with
      | nil =>
          intro as _ _ hm
          simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
          subst as; exact ⟨rfl, fun _ h => by cases h⟩
      | cons y yr ihy =>
          intro as hf hys hm
          rw [List.mapM_cons] at hm
          simp only [bind, Except.bind, pure, Except.pure] at hm
          cases h1 : f y with
          | error _ => simp [h1] at hm
          | ok a0 =>
              simp only [h1] at hm
              cases h2 : yr.mapM f with
              | error _ => simp [h2] at hm
              | ok ar =>
                  simp only [h2, Except.ok.injEq] at hm; subst as
                  obtain ⟨hlr, har⟩ := ihy ar hf (fun p hp => hys p (List.mem_cons_of_mem _ hp)) h2
                  refine ⟨by simp [hlr], fun a ha => ?_⟩
                  rcases List.mem_cons.mp ha with rfl | hmr
                  · exact hf y a (hys y List.mem_cons_self) h1
                  · exact har a hmr
    obtain ⟨hl, ha⟩ := hmapM _ xs argEs (fun p a hp h1 => by
      split at h1
      · cases hp1 : p.1.1 with
        | var nm =>
            rw [hp1] at h1; dsimp only at h1; split at h1
            · cases Except.ok.inj h1; trivial
            · cases h1
        | app _ _ => rw [hp1] at h1; cases h1
      · exact eexpr_aritiesOk_of_coerce hwf hp h1) hxs hargs
    exact ⟨hl.trans hlenEq, ha⟩

private theorem eexpr_aritiesOk_of_elabTree {env : Env} (hwf : EnvWF env) {scope : List Var} :
    ∀ (t : Tree) (e : EExpr) (s : String),
      elabTree env scope t = .ok (e, s) → EExprAritiesOk env e := by
  suffices key : ∀ (N : Nat) (t : Tree) (e : EExpr) (s : String),
      sizeOf t ≤ N → elabTree env scope t = .ok (e, s) → EExprAritiesOk env e from
    fun t e s h => key (sizeOf t) t e s (Nat.le_refl _) h
  intro N
  induction N with
  | zero => intro t _ _ hN _; cases t <;> simp at hN
  | succ N ih =>
      intro t e s hN h
      cases t with
      | leaf _ _ => simp [elabTree] at h
      | node label kids =>
          unfold elabTree at h
          by_cases hvar : (label == "var") = true
          · simp only [hvar, ↓reduceIte] at h
            split at h
            · split at h
              · cases Except.ok.inj h; trivial
              · cases h
            · cases h
          · simp only [hvar, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
            cases hes : elabTrees env scope kids with
            | error _ => simp [hes] at h
            | ok es =>
                simp only [hes] at h
                have hesOk : ∀ p ∈ es, EExprAritiesOk env p.1 := by
                  have hkidsLt : ∀ k ∈ kids, sizeOf k ≤ N := by
                    intro k hk; have := List.sizeOf_lt_of_mem hk; simp at hN; omega
                  clear h hN hvar
                  induction kids generalizing es with
                  | nil =>
                      simp only [elabTrees, Except.ok.injEq] at hes; subst es; intro _ hm; cases hm
                  | cons k kr ihk =>
                      unfold elabTrees at hes
                      simp only [bind, Except.bind, pure, Except.pure] at hes
                      cases h1 : elabTree env scope k with
                      | error _ => simp [h1] at hes
                      | ok p0 =>
                          simp only [h1] at hes
                          cases h2 : elabTrees env scope kr with
                          | error _ => simp [h2] at hes
                          | ok er =>
                              simp only [h2, Except.ok.injEq] at hes; subst es
                              intro p hp
                              rcases List.mem_cons.mp hp with rfl | hmr
                              · exact ih k p.1 p.2 (hkidsLt k List.mem_cons_self) h1
                              · exact ihk er h2 (fun k' hk' => hkidsLt k' (List.mem_cons_of_mem _ hk')) p hmr
                unfold Env.elabNode at h
                by_cases hpl : (label == "paren" || env.isLift label) = true
                · simp only [hpl, ↓reduceIte] at h
                  cases es with
                  | nil => simp at h
                  | cons p0 er =>
                      cases er with
                      | cons _ _ => simp at h
                      | nil =>
                          simp only [Except.ok.injEq] at h; subst h
                          exact hesOk (e, s) List.mem_cons_self
                · simp only [hpl, Bool.false_eq_true, ↓reduceIte] at h
                  cases hft : env.terms.find? (termLabel ·.name == label) with
                  | some tm =>
                      simp only [hft, bind, Except.bind, pure, Except.pure] at h
                      cases hargs : env.args scope tm (es.zip (List.range es.length)) with
                      | error _ => simp [hargs] at h
                      | ok argEs =>
                          simp only [hargs, Except.ok.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, _⟩
                          have htmMem := List.mem_of_find?_eq_some hft
                          have htf : env.term? tm.name = some tm := by
                            unfold Env.term?
                            cases hfd : env.terms.find? (·.name == tm.name) with
                            | none => have := List.find?_eq_none.mp hfd tm htmMem; simp at this
                            | some t' =>
                                have := eq_of_map_nodup hwf.terms_nodup (List.mem_of_find?_eq_some hfd) htmMem
                                  (beq_iff_eq.mp (by simpa using List.find?_some hfd))
                                rw [this]
                          obtain ⟨hl, ha⟩ := eexpr_aritiesOk_of_envArgs hwf
                            (fun p hp => hesOk p.1 (List.of_mem_zip hp).1) hargs
                          exact ⟨⟨tm, htf, hl⟩, eexprListAritiesOk_iff.mpr ha⟩
                  | none =>
                      simp only [hft] at h
                      cases hfn : env.notations.find? (notaLabel ·.head == label) with
                      | some n =>
                          simp only [hfn, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
                          cases htf : env.term? n.term with
                          | none => simp [htf] at h
                          | some tm =>
                              simp only [htf] at h
                              have hnmEq : tm.name = n.term := beq_iff_eq.mp (by simpa using List.find?_some htf)
                              split at h
                              · cases h
                              · next argEs hargs =>
                                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨rfl, _⟩
                                  have hordOk : ∀ p ∈ ((List.range tm.args.length).filterMap fun i =>
                                      (es.zip (n.lits.filterMap fun l => match l with | .var j _ => some j | .const _ => none)).find? (·.2 == i)),
                                      EExprAritiesOk env p.1.1 := by
                                    intro p hp
                                    obtain ⟨i, _, hfd⟩ := List.mem_filterMap.mp hp
                                    exact hesOk p.1 (List.of_mem_zip (List.mem_of_find?_eq_some hfd)).1
                                  obtain ⟨hl, ha⟩ := eexpr_aritiesOk_of_envArgs hwf hordOk hargs
                                  exact ⟨⟨tm, hnmEq ▸ htf, hl⟩, eexprListAritiesOk_iff.mpr ha⟩
                      | none =>
                          simp only [hfn] at h
                          cases hfi : env.infixes.find? (infixLabel ·.tok == label) with
                          | none => simp [hfi] at h
                          | some op =>
                              simp only [hfi, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
                              cases htf : env.term? op.term with
                              | none => simp [htf] at h
                              | some tm =>
                                  simp only [htf] at h
                                  have hnmEq : tm.name = op.term := beq_iff_eq.mp (by simpa using List.find?_some htf)
                                  cases hargs : env.args scope tm (es.zip [0, 1]) with
                                  | error _ => simp [hargs] at h
                                  | ok argEs =>
                                      simp only [hargs, Except.ok.injEq, Prod.mk.injEq] at h
                                      rcases h with ⟨rfl, _⟩
                                      obtain ⟨hl, ha⟩ := eexpr_aritiesOk_of_envArgs hwf
                                        (fun p hp => hesOk p.1 (List.of_mem_zip hp).1) hargs
                                      exact ⟨⟨tm, hnmEq ▸ htf, hl⟩, eexprListAritiesOk_iff.mpr ha⟩

private theorem sexpr_aritiesOk_of_eexprToSExpr
    {env : Env} {termIdx : List (String × Nat)}
    {arity : Nat → Option Nat} {varIdx : String → Option Nat}
    (har : ∀ f tid ts, termIdx.lookup f = some tid → env.term? f = some ts →
      arity tid = some ts.args.length) :
    ∀ (e : EExpr) (se : SExpr),
      EExprAritiesOk env e →
      eexprToSExpr (fun k => termIdx.lookup k) varIdx e = some se →
      se.AritiesOk arity := by
  suffices key : ∀ (N : Nat) (e : EExpr) (se : SExpr),
      sizeOf e ≤ N → EExprAritiesOk env e →
      eexprToSExpr (fun k => termIdx.lookup k) varIdx e = some se → se.AritiesOk arity from
    fun e se ha he => key (sizeOf e) e se (Nat.le_refl _) ha he
  intro N
  induction N with
  | zero => intro e _ hN _ _; cases e <;> simp at hN
  | succ N ih =>
      intro e se hN ha he
      cases e with
      | var x =>
          unfold eexprToSExpr at he
          cases hv : varIdx x with
          | none => simp [hv] at he
          | some v => simp [hv] at he; subst se; trivial
      | app f args =>
          unfold eexprToSExpr at he
          simp only [bind, Option.bind, pure] at he
          cases htid : termIdx.lookup f with
          | none => simp [htid] at he
          | some tid =>
              simp only [htid] at he
              cases hargs : eexprToSExpr.eexprListToSExpr (fun k => termIdx.lookup k) varIdx args with
              | none => simp [hargs] at he
              | some ses =>
                  simp only [hargs, Option.some.injEq] at he; subst se
                  obtain ⟨⟨ts, htf, hlen⟩, haArgsL⟩ := ha
                  have haArgs := eexprListAritiesOk_iff.mp haArgsL
                  have hlist : ses.length = args.length ∧ SExpr.ListAritiesOk arity ses := by
                    have hltArgs : ∀ a ∈ args, sizeOf a ≤ N := by
                      intro a hm; have := List.sizeOf_lt_of_mem hm; simp at hN; omega
                    clear hN htid htf hlen haArgsL
                    induction args generalizing ses with
                    | nil =>
                        simp only [eexprToSExpr.eexprListToSExpr, Option.some.injEq] at hargs
                        subst ses; exact ⟨rfl, trivial⟩
                    | cons a ar iha =>
                        unfold eexprToSExpr.eexprListToSExpr at hargs
                        simp only [bind, Option.bind, pure] at hargs
                        cases h1 : eexprToSExpr (fun k => termIdx.lookup k) varIdx a with
                        | none => simp [h1] at hargs
                        | some s1 =>
                            simp only [h1] at hargs
                            cases h2 : eexprToSExpr.eexprListToSExpr (fun k => termIdx.lookup k) varIdx ar with
                            | none => simp [h2] at hargs
                            | some sr =>
                                simp only [h2, Option.some.injEq] at hargs; subst ses
                                obtain ⟨hlr, harR⟩ := iha sr h2
                                  (fun x hx => haArgs x (List.mem_cons_of_mem _ hx))
                                  (fun x hx => hltArgs x (List.mem_cons_of_mem _ hx))
                                exact ⟨by simp [hlr],
                                  ih a s1 (hltArgs a List.mem_cons_self) (haArgs a List.mem_cons_self) h1, harR⟩
                  exact ⟨by rw [har f tid ts htid htf, hlist.1, hlen], hlist.2⟩

private theorem sexpr_allFormal_of_eexprToSExpr
    {termIdx varIdx : String → Option Nat} {bound : Nat}
    (hvar : ∀ x v, varIdx x = some v → v < bound) :
    ∀ (e : EExpr) (se : SExpr),
      eexprToSExpr termIdx varIdx e = some se → se.AllFormal bound := by
  suffices key : ∀ (N : Nat) (e : EExpr) (se : SExpr),
      sizeOf e ≤ N → eexprToSExpr termIdx varIdx e = some se → se.AllFormal bound from
    fun e se h => key (sizeOf e) e se (Nat.le_refl _) h
  intro N
  induction N with
  | zero => intro e _ hN _; cases e <;> simp at hN
  | succ N ih =>
      intro e se hN h
      cases e with
      | var x =>
          unfold eexprToSExpr at h
          cases hv : varIdx x with
          | none => simp [hv] at h
          | some v => simp [hv] at h; subst se; exact hvar x v hv
      | app f args =>
          unfold eexprToSExpr at h
          simp only [bind, Option.bind, pure] at h
          cases htid : termIdx f with
          | none => rw [htid] at h; cases h
          | some tid =>
              rw [htid] at h
              cases hargs : eexprToSExpr.eexprListToSExpr termIdx varIdx args with
              | none => rw [hargs] at h; cases h
              | some ses =>
                  rw [hargs] at h; cases Option.some.inj h
                  have hltArgs : ∀ a ∈ args, sizeOf a ≤ N := by
                    intro a hm; have := List.sizeOf_lt_of_mem hm; simp at hN; omega
                  clear h hN htid
                  induction args generalizing ses with
                  | nil =>
                      simp only [eexprToSExpr.eexprListToSExpr, Option.some.injEq] at hargs
                      subst ses; trivial
                  | cons a ar iha =>
                      unfold eexprToSExpr.eexprListToSExpr at hargs
                      simp only [bind, Option.bind, pure] at hargs
                      cases h1 : eexprToSExpr termIdx varIdx a with
                      | none => rw [h1] at hargs; cases hargs
                      | some s1 =>
                          rw [h1] at hargs
                          cases h2 : eexprToSExpr.eexprListToSExpr termIdx varIdx ar with
                          | none => rw [h2] at hargs; cases hargs
                          | some sr =>
                              rw [h2] at hargs; cases Option.some.inj hargs
                              exact ⟨ih a s1 (hltArgs a List.mem_cons_self) h1,
                                iha sr h2 (fun x hx => hltArgs x (List.mem_cons_of_mem _ hx))⟩

private theorem elabVarBinders_false_varIdx_lt
    {sortIdx : List (String × Nat)} {groups : List RawGroup} {bout : ElabBindersOut}
    (h : elabVarBinders false sortIdx groups = some bout) :
    ∀ x v, bout.varIdx.lookup x = some v → v < bout.formalCtx.length := by
  suffices key : ∀ (gs : List RawGroup) (hadHyp : Bool)
      (fCtx : List Binder) (aSigs : List (String × Bool))
      (fMap : List (String × Nat × Bool)) (hyps : List (Nat × String)),
      (∀ p ∈ fMap, p.2.1 < fCtx.length) →
      elabVarBinders.go false sortIdx 0 gs hadHyp fCtx aSigs fMap [] hyps = some bout →
      ∀ x v, bout.varIdx.lookup x = some v → v < bout.formalCtx.length from
    key groups false [] [] [] [] (fun _ h => by cases h) h
  intro gs
  induction gs with
  | nil =>
      intro hadHyp fCtx aSigs fMap hyps hlt hgo x v hlu
      unfold elabVarBinders.go at hgo
      cases Option.some.inj hgo
      dsimp only at hlu ⊢
      have hmem := mem_of_lookup_eq_some hlu
      obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp hmem
      have hv : p.2.1 = v := (Prod.mk.inj hpEq).2
      rw [← hv]; exact hlt p hpMem
  | cons g rest ih =>
      intro hadHyp fCtx aSigs fMap hyps hlt hgo
      cases g with
      | hyps cnt m => exact ih true fCtx aSigs fMap (hyps ++ [(cnt, m)]) hlt hgo
      | vars bs =>
          unfold elabVarBinders.go at hgo
          cases hadHyp with
          | true => simp at hgo
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hgo
              cases hadd : elabVarBinders.go.addBs false sortIdx fMap bs fCtx aSigs fMap [] with
              | none => simp [hadd] at hgo
              | some quad =>
                  rcases quad with ⟨fCtx', aSigs', fMap', dVars'⟩
                  simp only [hadd] at hgo
                  obtain ⟨hlen, hdEq, hmem, _, _⟩ := elabVarBinders_addBs_coverage sortIdx fMap bs
                    fCtx fCtx' aSigs aSigs' fMap fMap' [] dVars' hadd
                  subst hdEq
                  exact ih false fCtx' aSigs' fMap' hyps
                    (fun p hp => (hmem p hp).elim (fun h0 => Nat.lt_of_lt_of_le (hlt p h0) hlen) (fun h1 => h1.2))
                    hgo

private theorem firstOccDummiesAcc_mem_range (nargs nvars : Nat) :
    ∀ (e : SExpr) (acc : List Nat),
      e.AllFormal nvars →
      (∀ k ∈ acc, nargs ≤ k ∧ k < nvars) →
      ∀ k ∈ firstOccDummiesAcc nargs acc e, nargs ≤ k ∧ k < nvars := by
  suffices key : ∀ (N : Nat) (e : SExpr) (acc : List Nat),
      sizeOf e ≤ N → e.AllFormal nvars →
      (∀ k ∈ acc, nargs ≤ k ∧ k < nvars) →
      ∀ k ∈ firstOccDummiesAcc nargs acc e, nargs ≤ k ∧ k < nvars from
    fun e acc hf ha => key (sizeOf e) e acc (Nat.le_refl _) hf ha
  intro N
  induction N with
  | zero => intro e _ hN _ _ _ _; cases e <;> simp at hN
  | succ N ih =>
      intro e acc hN hf ha k hk
      cases e with
      | var v =>
          unfold firstOccDummiesAcc at hk
          by_cases hc : (nargs ≤ v && !acc.contains v) = true
          · simp only [hc, ↓reduceIte] at hk
            rcases List.mem_append.mp hk with h0 | h1
            · exact ha k h0
            · rw [List.mem_singleton] at h1; subst k
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact ⟨hc.1, hf⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hk
            exact ha k hk
      | app tid args =>
          unfold firstOccDummiesAcc at hk
          have hltArgs : ∀ a ∈ args, sizeOf a ≤ N := by
            intro a hm; have := List.sizeOf_lt_of_mem hm; simp at hN; omega
          have hfArgs : SExpr.ListAllFormal nvars args := hf
          clear hN hf
          induction args generalizing acc with
          | nil => exact ha k hk
          | cons a ar iha =>
              simp only [List.foldl_cons] at hk
              exact iha (firstOccDummiesAcc nargs acc a)
                (fun j hj => ih a acc (hltArgs a List.mem_cons_self) hfArgs.1 ha j hj)
                hk (fun x hx => hltArgs x (List.mem_cons_of_mem _ hx)) hfArgs.2

private theorem mapM_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xr, h => by
      simp only [List.mapM_cons, h x List.mem_cons_self,
        mapM_congr_mem xr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem canonicalizeDefBody_congr_vs {nargs nvars : Nat} {vs1 vs2 : Nat → Option Nat}
    {e : SExpr} (hf : e.AllFormal nvars)
    (heq : ∀ k, nargs ≤ k → k < nvars → vs1 k = vs2 k) :
    canonicalizeDefBody nargs vs1 e = canonicalizeDefBody nargs vs2 e := by
  unfold canonicalizeDefBody
  dsimp only
  have hmem : ∀ k ∈ firstOccDummies nargs e, vs1 k = vs2 k := fun k hk => by
    have ⟨h1, h2⟩ := firstOccDummiesAcc_mem_range nargs nvars e [] hf (fun _ h => by cases h) k hk
    exact heq k h1 h2
  rw [mapM_congr_mem (firstOccDummies nargs e) hmem]

/-- Shared header + binder + optional `= $ body $` parser for `def` statements
(`MM0Spec.module` lines 2665–2690, `is_def = true`). -/
def stepDefBytesCore (st : SpecByteState) (idx : Nat) (decl : TermDecl) :
    Option (String × Option SExpr × (Nat → Option (Nat × Bool)) × List UInt8 × SpecByteState) := do
  let (k, _, st1) ← nextDecl .term_ st
  if k != .def_ || idx != st1.nterms then none
  let (name, r1) ← lexNamedIdent st1.rest
  let out ← parseBinders st1 .def_ decl.arguments (some (decl.resultSort, decl.dependencies)) r1
  match chOuter 0x3D out.rest with
  | none => some (name, none, out.varInfo, out.rest, st1)
  | some rEq =>
      let (bodySe, rAfter) ←
        parseFormula (st1.toParseCtx out.vars out.varInfo) (rEq.length * 4 + 16) rEq (some decl.resultSort)
      some (name, some bodySe, out.varInfo, wsOuter rAfter, st1)

private theorem stepDefBytesCore_sound
    {senv : SpecDeclEnv} {st st1 : SpecByteState} {idx : Nat} {decl : TermDecl}
    {name : String} {optBodySe : Option SExpr} {varInfo : Nat → Option (Nat × Bool)} {rAfter : List UInt8}
    (href : SpecStateRefines senv st)
    (hcore : stepDefBytesCore st idx decl = some (name, optBodySe, varInfo, rAfter, st1)) :
    ∃ senv1 groups arrow bout extraBs extraSigs rsName grpToks grpTree aToks aTree,
      idx = st1.nterms ∧
      st1.bytesOk = true ∧
      senv1.termIdx = senv.termIdx ∧
      senv1.mathEnv.terms = senv.mathEnv.terms ∧
      SpecStateRefines senv1 st1 ∧
      BytesValid rAfter ∧
      isIdTok name = true ∧
      bout.hypGroups = [] ∧
      elabVarBinders true senv1.sortIdx groups (arrow.length - 1) = some bout ∧
      elabTermArrow senv1.sortIdx
        (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
        arrow = some (extraBs, extraSigs, decl.resultSort, rsName, decl.dependencies) ∧
      bout.formalCtx ++ extraBs = decl.arguments ∧
      (bout.argSigs ++ extraSigs).length = decl.arguments.length ∧
      senv1.sortIdx.lookup rsName = some decl.resultSort ∧
      (∀ i, i < decl.arguments.length →
        ∃ sn sid bnd, (bout.argSigs ++ extraSigs)[i]? = some (sn, bnd) ∧
          senv1.sortIdx.lookup sn = some sid ∧
          ((bnd = true ∧ decl.arguments[i]? = some (.bound sid)) ∨
           (bnd = false ∧ ∃ ds, decl.arguments[i]? = some (.regular sid ds)))) ∧
      Derives mm0Stage1Grammar "dbinders" grpToks grpTree ∧
      decodeDBinders grpTree = some groups ∧
      Derives mm0Stage1Grammar "arrow" aToks aTree ∧
      decodeArrow aTree = some arrow ∧
      (∀ stmt stmtToks stmtTree senv2 entry rest entries,
        Derives mm0Stage1Grammar "statement" ("def" :: stmtToks) stmtTree →
        decodeStmt stmtTree = some stmt →
        StepStmt senv1 stmt senv2 (some entry) →
        (∀ toks, LexesTo rest toks → LexesTo st1.rest (stmtToks ++ toks)) →
        SpecSuffixMeaning senv2 rest entries →
        SpecSuffixMeaning senv st.rest (entry :: entries)) ∧
      match optBodySe with
      | none =>
          ∀ toks, LexesTo rAfter toks → LexesTo st1.rest (name :: (grpToks ++ ":" :: (aToks ++ toks)))
      | some bodySe =>
          ∃ mathStr e0 eC s0 nvars,
            isMathTokUtf8 mathStr = true ∧
            ElabMathExpr senv1.mathEnv bout.mathScope mathStr e0 s0 ∧
            senv1.mathEnv.coerce e0 s0 rsName = .ok eC ∧
            EExprAritiesOk senv1.mathEnv eC ∧
            eexprToSExpr (fun k => senv1.termIdx.lookup k) (fun k => bout.varIdx.lookup k) eC = some bodySe ∧
            bodySe.AllFormal nvars ∧
            (∀ k, decl.arguments.length ≤ k → k < nvars →
              (varInfo k).map Prod.fst = bout.dummySorts.lookup k) ∧
            (∀ toks, LexesTo rAfter toks →
              LexesTo st1.rest (name :: (grpToks ++ ":" :: (aToks ++ "=" :: mathStr :: toks)))) := by
  unfold stepDefBytesCore at hcore
  simp only [bind, Option.bind] at hcore
  cases hnd : nextDecl .term_ st with
  | none => simp [hnd] at hcore
  | some t1 =>
      rcases t1 with ⟨k, mods, st1'⟩; simp only [hnd] at hcore
      by_cases hbad : (k != .def_ || idx != st1'.nterms) = true
      · simp [hbad] at hcore
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hcore
        have hkEq : k = .def_ := by by_contra hne; exact hbad (by simp [bne_iff_ne, hne])
        have hidxEq : idx = st1'.nterms := by by_contra hne; exact hbad (by simp [bne_iff_ne, hne])
        subst hkEq
        cases hid : lexNamedIdent st1'.rest with
        | none => simp [hid] at hcore
        | some p1 =>
            rcases p1 with ⟨nm, r1⟩; simp only [hid] at hcore
            cases hpb : parseBinders st1' .def_ decl.arguments (some (decl.resultSort, decl.dependencies)) r1 with
            | none => simp [hpb] at hcore
            | some out =>
                simp only [hpb] at hcore
                obtain ⟨senv1, hbok1, htIdx1, htEnv1, href1, _, hcont⟩ := nextDecl_sound href hnd
                have hbv1 : BytesValid st1'.rest := href1.bytesValid hbok1
                obtain ⟨_, hvId, hIdTok, hlxId⟩ := lexNamedIdent_spec hid
                obtain ⟨_, hbvOut, grpToks, grpTree, groups, bout, hgrpDer, hgrpDec,
                  hvEq, hvInj, hvRel, hscHas, hnoHyp, _, hdumEq, _, hvRng,
                  rs, rds, hretOpt, aToks, aTree, arrow, extraBs, extraSigs, rsName,
                  hbElab, haDer, haDec, haElab, hcat, hlenTot, hrsLu, hallSigs, haLex⟩ :=
                  parseBinders_sound href1 .def_ decl.arguments
                    (some (decl.resultSort, decl.dependencies)) (hvId hbv1) hpb
                cases Option.some.inj hretOpt
                cases heqCh : chOuter 0x3D out.rest with
                | none =>
                    simp only [heqCh, Option.some.injEq, Prod.mk.injEq] at hcore
                    rcases hcore with ⟨rfl, rfl, rfl, rfl, rfl⟩
                    exact ⟨senv1, groups, arrow, bout, extraBs, extraSigs, rsName, grpToks, grpTree, aToks, aTree,
                      hidxEq, hbok1, htIdx1, htEnv1, href1, hbvOut, hIdTok, hnoHyp, hbElab, haElab, hcat,
                      hlenTot, hrsLu, hallSigs, hgrpDer, hgrpDec, haDer, haDec, hcont,
                      fun toks ht => hlxId _ (haLex toks ht)⟩
                | some rEq =>
                    simp only [heqCh] at hcore
                    cases hpf : parseFormula (st1'.toParseCtx out.vars out.varInfo) (rEq.length * 4 + 16) rEq
                        (some decl.resultSort) with
                    | none => simp [hpf] at hcore
                    | some p2 =>
                        rcases p2 with ⟨bodySe, rAf⟩
                        simp only [hpf, Option.some.injEq, Prod.mk.injEq] at hcore
                        rcases hcore with ⟨rfl, rfl, rfl, rfl, rfl⟩
                        obtain ⟨_, hvEqB, hlxEq⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3D = true) heqCh
                        have hctx := specStateRefines_toParseCtx href1 hvInj hvRel hscHas
                        obtain ⟨inner, e0, eC, s0, hrEqDef, hnoDol, helab, hcoe, hse⟩ :=
                          parseFormula_target_sound hctx hrsLu hpf
                        obtain ⟨_, hbvW, hmTok, hlxM⟩ := parseFormula_lex_and_valid hrEqDef hnoDol (hvEqB hbvOut)
                        have hse' : eexprToSExpr (fun k => senv1.termIdx.lookup k)
                            (fun k => bout.varIdx.lookup k) eC = some bodySe := by
                          simpa [SpecByteState.toParseCtx, href1.termMapEq, hvEq] using hse
                        have he0Ar : EExprAritiesOk senv1.mathEnv e0 := by
                          obtain ⟨_, t, _, _, hel⟩ := helab
                          exact eexpr_aritiesOk_of_elabTree href1.envWF t e0 s0 hel
                        have heCAr : EExprAritiesOk senv1.mathEnv eC :=
                          eexpr_aritiesOk_of_coerce href1.envWF he0Ar hcoe
                        have hbodyFm : bodySe.AllFormal out.nvars :=
                          sexpr_allFormal_of_eexprToSExpr (fun x v hv => hvRng x v (hvEq x ▸ hv)) eC bodySe hse'
                        refine ⟨senv1, groups, arrow, bout, extraBs, extraSigs, rsName, grpToks, grpTree, aToks, aTree,
                          hidxEq, hbok1, htIdx1, htEnv1, href1, hbvW, hIdTok, hnoHyp, hbElab, haElab, hcat,
                          hlenTot, hrsLu, hallSigs, hgrpDer, hgrpDec, haDer, haDec, hcont,
                          bytesToRawString (0x24 :: inner ++ [0x24]), e0, eC, s0, out.nvars,
                          hmTok, helab, hcoe, heCAr, hse', hbodyFm, ?_, ?_⟩
                        · intro k hlo hhi
                          obtain ⟨sid, hds, hvi⟩ := hdumEq k hlo hhi
                          simp [hds, hvi]
                        · intro toks ht
                          have h61 : bytesToRawString [0x3D] = "=" := rfl
                          have hlx := hlxId _ (haLex _ (hlxEq _ (hlxM toks ht)))
                          rw [h61] at hlx
                          simpa only [List.cons_append, List.append_assoc] using hlx

/-- Exact transcription of `spec.step-term` (`is_def = true`) checked directly against a kernel
`Definition.Body` (`Kernel.ProofDeclaration` path). -/
def stepDefBytes (st : SpecByteState) (idx : Nat) (decl : TermDecl) (expectedBody : Definition.Body) :
    Option SpecByteState := do
  let (name, optBodySe, varInfo, rAfter, st1) ← stepDefBytesCore st idx decl
  if (st1.termMap.lookup name).isSome then none
  match optBodySe with
  | none => pure ()
  | some bodySe =>
      let body ← canonicalizeDefBody decl.arguments.length (fun k => (varInfo k).map Prod.fst) bodySe
      if body != expectedBody then none else pure ()
  let r2 ← chOuter 0x3B rAfter
  some { st1 with
    rest := r2
    termMap := st1.termMap ++ [(name, idx)]
    nterms := st1.nterms + 1
    termSig := fun i => if i == idx then some decl else st1.termSig i }

/-- **Soundness of `stepDefBytes`:** consumes one abstract or concrete `def` statement, preserving
`SpecStateRefines` and prepending `.definition idx decl optBody` with `optBody = none ∨ optBody = some expectedBody`. -/
theorem stepDefBytes_sound
    {senv : SpecDeclEnv} {st st' : SpecByteState} {idx : Nat} {decl : TermDecl}
    {expectedBody : Definition.Body}
    (href : SpecStateRefines senv st)
    (hrun : stepDefBytes st idx decl expectedBody = some st') :
    ∃ senv' optBody,
      (optBody = none ∨ optBody = some expectedBody) ∧
      st'.bytesOk = true ∧
      SpecStateRefines senv' st' ∧
      (∀ entries, SpecSuffixMeaning senv' st'.rest entries →
        SpecSuffixMeaning senv st.rest (.definition idx decl optBody :: entries)) := by
  unfold stepDefBytes at hrun
  simp only [bind, Option.bind] at hrun
  cases hc : stepDefBytesCore st idx decl with
  | none => simp [hc] at hrun
  | some q =>
      rcases q with ⟨name, optBodySe, varInfo, rAfter, st1⟩; simp only [hc] at hrun
      by_cases hdup : (st1.termMap.lookup name).isSome = true
      · simp [hdup] at hrun
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hrun
        have hfresh : st1.termMap.lookup name = none := by
          cases hl : st1.termMap.lookup name with | none => rfl | some _ => simp [hl] at hdup
        obtain ⟨senv1, groups, arrow, bout, extraBs, extraSigs, rsName, grpToks, grpTree, aToks, aTree,
          hidxEq, hbok1, _, _, href1, hbvAf, hIdTok, hnoHyp, hbElab, haElab, hcat,
          hlenTot, hrsLu, hallSigs, hgrpDer, hgrpDec, haDer, haDec, hcont, hbodyCase⟩ :=
          stepDefBytesCore_sound href hc
        have hidxSenv : idx = senv1.nextTerm := hidxEq.trans href1.ntermsEq
        have hdeclEq : (⟨bout.formalCtx ++ extraBs, decl.resultSort, decl.dependencies⟩ : TermDecl) = decl := by
          cases decl; simp only [TermDecl.mk.injEq, and_true]; exact hcat
        cases optBodySe with
        | none =>
            cases hsemi : chOuter 0x3B rAfter with
            | none => simp [hsemi] at hrun
            | some r2 =>
                simp only [hsemi, Option.some.injEq] at hrun; subst st'
                obtain ⟨_, hvSemi, hlxSemi⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hsemi
                obtain ⟨env', hadd, href2⟩ := specStateRefines_addTerm href1 hfresh (hvSemi hbvAf) hlenTot hrsLu hallSigs
                let stmtToks := name :: (grpToks ++ ":" :: (aToks ++ [";"]))
                have hstmtDer : Derives mm0Stage1Grammar "statement" ("def" :: stmtToks)
                    (.node "statement_def_abstract" [.leaf "id_tok" name, grpTree, aTree]) := by
                  refine Derives.node ⟨"statement_def_abstract", "statement",
                    [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit ";"]⟩
                    (by rw [stage1_prod_eq]; rfl) _ _ ?_
                  simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using
                    DerivesItems.lit "def" (.tok "id_tok" name
                      (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                      (by simp [mm0Stage1Grammar, inSortUtf8, hIdTok])
                      (.nt "dbinders" hgrpDer (.lit ":" (.nt "arrow" haDer (.lit ";" .nil)))))
                have hstmtDec : decodeStmt (.node "statement_def_abstract" [.leaf "id_tok" name, grpTree, aTree]) =
                    some (.def_ name groups arrow none) := by
                  simp [decodeStmt, decodeLeaf, hgrpDec, haDec]
                refine ⟨_, none, Or.inl rfl, hbok1, by simpa [hidxEq, hbok1] using href2, fun entries htail => ?_⟩
                rw [hidxSenv, ← hdeclEq]
                exact hcont _ stmtToks _ _ _ r2 entries hstmtDer hstmtDec
                  (StepStmt.defAbstract hnoHyp hbElab haElab hadd)
                  (fun toks ht => by
                    have h59 : bytesToRawString [0x3B] = ";" := rfl
                    have hlx := hbodyCase _ (hlxSemi toks ht)
                    rw [h59] at hlx; simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using hlx)
                  htail
        | some bodySe =>
            cases hcan : canonicalizeDefBody decl.arguments.length (fun k => (varInfo k).map Prod.fst) bodySe with
            | none => simp [hcan] at hrun
            | some body =>
                simp only [hcan] at hrun
                by_cases hne : (body != expectedBody) = true
                · simp [hne] at hrun
                · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hrun
                  have hbe : body = expectedBody := by by_contra h'; exact hne (bne_iff_ne.mpr h')
                  subst hbe
                  cases hsemi : chOuter 0x3B rAfter with
                  | none => simp [hsemi] at hrun
                  | some r2 =>
                      simp only [hsemi, Option.some.injEq] at hrun; subst st'
                      obtain ⟨mathStr, e0, eC, s0, nvars, hmTok, helab, hcoe, _, hse, hfm, hviEq, hlxBody⟩ := hbodyCase
                      obtain ⟨_, hvSemi, hlxSemi⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hsemi
                      obtain ⟨env', hadd, href2⟩ := specStateRefines_addTerm href1 hfresh (hvSemi hbvAf) hlenTot hrsLu hallSigs
                      have hcanStage2 : canonicalizeDefBody (bout.formalCtx.length + extraBs.length)
                          (fun k => bout.dummySorts.lookup k) bodySe = some body := by
                        have hlenSum : bout.formalCtx.length + extraBs.length = decl.arguments.length := by
                          rw [← List.length_append, hcat]
                        rw [hlenSum, ← canonicalizeDefBody_congr_vs hfm hviEq]
                        exact hcan
                      let stmtToks := name :: (grpToks ++ ":" :: (aToks ++ ["=", mathStr, ";"]))
                      have hstmtDer : Derives mm0Stage1Grammar "statement" ("def" :: stmtToks)
                          (.node "statement_def_value" [.leaf "id_tok" name, grpTree, aTree, .leaf "math_tok" mathStr]) := by
                        refine Derives.node ⟨"statement_def_value", "statement",
                          [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow",
                           .lit "=", .tok "math_tok", .lit ";"]⟩
                          (by rw [stage1_prod_eq]; rfl) _ _ ?_
                        simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using
                          DerivesItems.lit "def" (.tok "id_tok" name
                            (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                            (by simp [mm0Stage1Grammar, inSortUtf8, hIdTok])
                            (.nt "dbinders" hgrpDer (.lit ":" (.nt "arrow" haDer
                              (.lit "=" (.tok "math_tok" mathStr
                                (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                (by simp [mm0Stage1Grammar, inSortUtf8, hmTok])
                                (.lit ";" .nil)))))))
                      have hstmtDec : decodeStmt (.node "statement_def_value"
                          [.leaf "id_tok" name, grpTree, aTree, .leaf "math_tok" mathStr]) =
                          some (.def_ name groups arrow (some mathStr)) := by
                        simp [decodeStmt, decodeLeaf, hgrpDec, haDec]
                      refine ⟨_, some body, Or.inr rfl, hbok1, by simpa [hidxEq, hbok1] using href2, fun entries htail => ?_⟩
                      rw [hidxSenv, ← hdeclEq]
                      exact hcont _ stmtToks _ _ _ r2 entries hstmtDer hstmtDec
                        (StepStmt.defValue hnoHyp hbElab haElab helab hcoe hse hcanStage2 hadd)
                        (fun toks ht => by
                          have h59 : bytesToRawString [0x3B] = ";" := rfl
                          have hlx := hlxBody _ (hlxSemi toks ht)
                          rw [h59] at hlx; simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using hlx)
                        htail

/-- Exact transcription of `spec.step-term` (`is_def = true`) checking an MMB unify stream via
`MM0Spec.module`'s `checkExpr` (`MM0Spec.module` lines 2682–2704). -/
def stepDefBytesUnify (st : SpecByteState) (idx : Nat) (decl : TermDecl) (ucmds : List UnifyCmd) :
    Option SpecByteState := do
  let (name, optBodySe, varInfo, rAfter, st1) ← stepDefBytesCore st idx decl
  if (st1.termMap.lookup name).isSome then none
  match optBodySe with
  | none => pure ()
  | some bodySe =>
      let _ ← checkExpr decl.arguments.length (fun k => (varInfo k).map Prod.fst) ucmds bodySe []
      pure ()
  let r2 ← chOuter 0x3B rAfter
  some { st1 with
    rest := r2
    termMap := st1.termMap ++ [(name, idx)]
    nterms := st1.nterms + 1
    termSig := fun i => if i == idx then some decl else st1.termSig i }

/-- **Soundness of `stepDefBytesUnify`:** bridges `MM0Spec.module`'s `checkExpr` on `def` unify
streams to BOTH `Formats.MMB.Statements.decodeExpr` and Stage 2 `StepStmt.defValue` via
`CheckAndCoercion.checkExpr_def_eq_canonicalizeDefBody`. -/
theorem stepDefBytesUnify_sound
    {senv : SpecDeclEnv} {st st' : SpecByteState} {idx : Nat} {decl : TermDecl}
    {ucmds : List UnifyCmd} {terms : List TermEntry}
    (href : SpecStateRefines senv st)
    (har : ∀ tid d, st.termSig tid = some d → Statements.arityOf terms tid = some d.arguments.length)
    (hrun : stepDefBytesUnify st idx decl ucmds = some st') :
    ∃ senv' optBody,
      (optBody = none ∨
        ∃ pt dec,
          Statements.decodeExpr (Statements.arityOf terms) decl.arguments.length (2 * ucmds.length + 2)
            (Statements.initial decl.arguments.length) ucmds = some (pt, dec, []) ∧
          optBody = some ⟨dec.dummies, pt⟩) ∧
      st'.bytesOk = true ∧
      SpecStateRefines senv' st' ∧
      (∀ entries, SpecSuffixMeaning senv' st'.rest entries →
        SpecSuffixMeaning senv st.rest (.definition idx decl optBody :: entries)) := by
  unfold stepDefBytesUnify at hrun
  simp only [bind, Option.bind] at hrun
  cases hc : stepDefBytesCore st idx decl with
  | none => simp [hc] at hrun
  | some q =>
      rcases q with ⟨name, optBodySe, varInfo, rAfter, st1⟩; simp only [hc] at hrun
      by_cases hdup : (st1.termMap.lookup name).isSome = true
      · simp [hdup] at hrun
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hrun
        have hfresh : st1.termMap.lookup name = none := by
          cases hl : st1.termMap.lookup name with | none => rfl | some _ => simp [hl] at hdup
        obtain ⟨senv1, groups, arrow, bout, extraBs, extraSigs, rsName, grpToks, grpTree, aToks, aTree,
          hidxEq, hbok1, htIdx1, htEnv1, href1, hbvAf, hIdTok, hnoHyp, hbElab, haElab, hcat,
          hlenTot, hrsLu, hallSigs, hgrpDer, hgrpDec, haDer, haDec, hcont, hbodyCase⟩ :=
          stepDefBytesCore_sound href hc
        have hidxSenv : idx = senv1.nextTerm := hidxEq.trans href1.ntermsEq
        have hdeclEq : (⟨bout.formalCtx ++ extraBs, decl.resultSort, decl.dependencies⟩ : TermDecl) = decl := by
          cases decl; simp only [TermDecl.mk.injEq, and_true]; exact hcat
        cases optBodySe with
        | none =>
            cases hsemi : chOuter 0x3B rAfter with
            | none => simp [hsemi] at hrun
            | some r2 =>
                simp only [hsemi, Option.some.injEq] at hrun; subst st'
                obtain ⟨_, hvSemi, hlxSemi⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hsemi
                obtain ⟨env', hadd, href2⟩ := specStateRefines_addTerm href1 hfresh (hvSemi hbvAf) hlenTot hrsLu hallSigs
                let stmtToks := name :: (grpToks ++ ":" :: (aToks ++ [";"]))
                have hstmtDer : Derives mm0Stage1Grammar "statement" ("def" :: stmtToks)
                    (.node "statement_def_abstract" [.leaf "id_tok" name, grpTree, aTree]) := by
                  refine Derives.node ⟨"statement_def_abstract", "statement",
                    [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit ";"]⟩
                    (by rw [stage1_prod_eq]; rfl) _ _ ?_
                  simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using
                    DerivesItems.lit "def" (.tok "id_tok" name
                      (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                      (by simp [mm0Stage1Grammar, inSortUtf8, hIdTok])
                      (.nt "dbinders" hgrpDer (.lit ":" (.nt "arrow" haDer (.lit ";" .nil)))))
                have hstmtDec : decodeStmt (.node "statement_def_abstract" [.leaf "id_tok" name, grpTree, aTree]) =
                    some (.def_ name groups arrow none) := by
                  simp [decodeStmt, decodeLeaf, hgrpDec, haDec]
                refine ⟨_, none, Or.inl rfl, hbok1, by simpa [hidxEq, hbok1] using href2, fun entries htail => ?_⟩
                rw [hidxSenv, ← hdeclEq]
                exact hcont _ stmtToks _ _ _ r2 entries hstmtDer hstmtDec
                  (StepStmt.defAbstract hnoHyp hbElab haElab hadd)
                  (fun toks ht => by
                    have h59 : bytesToRawString [0x3B] = ";" := rfl
                    have hlx := hbodyCase _ (hlxSemi toks ht)
                    rw [h59] at hlx; simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using hlx)
                  htail
        | some bodySe =>
            cases hce : checkExpr decl.arguments.length (fun k => (varInfo k).map Prod.fst) ucmds bodySe [] with
            | none => simp [hce] at hrun
            | some dids =>
                simp only [hce] at hrun
                cases hsemi : chOuter 0x3B rAfter with
                | none => simp [hsemi] at hrun
                | some r2 =>
                    simp only [hsemi, Option.some.injEq] at hrun; subst st'
                    obtain ⟨mathStr, e0, eC, s0, nvars, hmTok, helab, hcoe, heCAr, hse, hfm, hviEq, hlxBody⟩ := hbodyCase
                    have har1 : ∀ f tid ts, senv1.termIdx.lookup f = some tid →
                        senv1.mathEnv.term? f = some ts →
                        Statements.arityOf terms tid = some ts.args.length := by
                      intro f tid ts hlu htf
                      rw [htIdx1] at hlu
                      unfold Env.term? at htf; rw [htEnv1] at htf
                      obtain ⟨ts0, d0, htf0, htsig0, hdLen, _, _⟩ := href.terms.2.2.2.2.1 f tid hlu
                      unfold Env.term? at htf0; rw [htf] at htf0; cases Option.some.inj htf0
                      rw [har tid d0 htsig0, hdLen]
                    have hbodyAr : bodySe.AritiesOk (Statements.arityOf terms) :=
                      sexpr_aritiesOk_of_eexprToSExpr har1 eC bodySe heCAr hse
                    obtain ⟨_, pt, dec, hdecExpr, hcanVi⟩ :=
                      checkExpr_def_eq_canonicalizeDefBody terms decl.arguments.length
                        (fun k => (varInfo k).map Prod.fst) ucmds bodySe dids hbodyAr hce
                    obtain ⟨_, hvSemi, hlxSemi⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hsemi
                    obtain ⟨env', hadd, href2⟩ := specStateRefines_addTerm href1 hfresh (hvSemi hbvAf) hlenTot hrsLu hallSigs
                    have hcanStage2 : canonicalizeDefBody (bout.formalCtx.length + extraBs.length)
                        (fun k => bout.dummySorts.lookup k) bodySe = some ⟨dec.dummies, pt⟩ := by
                      have hlenSum : bout.formalCtx.length + extraBs.length = decl.arguments.length := by
                        rw [← List.length_append, hcat]
                      rw [hlenSum, ← canonicalizeDefBody_congr_vs hfm hviEq]
                      exact hcanVi
                    let stmtToks := name :: (grpToks ++ ":" :: (aToks ++ ["=", mathStr, ";"]))
                    have hstmtDer : Derives mm0Stage1Grammar "statement" ("def" :: stmtToks)
                        (.node "statement_def_value" [.leaf "id_tok" name, grpTree, aTree, .leaf "math_tok" mathStr]) := by
                      refine Derives.node ⟨"statement_def_value", "statement",
                        [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow",
                         .lit "=", .tok "math_tok", .lit ";"]⟩
                        (by rw [stage1_prod_eq]; rfl) _ _ ?_
                      simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using
                        DerivesItems.lit "def" (.tok "id_tok" name
                          (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                          (by simp [mm0Stage1Grammar, inSortUtf8, hIdTok])
                          (.nt "dbinders" hgrpDer (.lit ":" (.nt "arrow" haDer
                            (.lit "=" (.tok "math_tok" mathStr
                              (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                              (by simp [mm0Stage1Grammar, inSortUtf8, hmTok])
                              (.lit ";" .nil)))))))
                    have hstmtDec : decodeStmt (.node "statement_def_value"
                        [.leaf "id_tok" name, grpTree, aTree, .leaf "math_tok" mathStr]) =
                        some (.def_ name groups arrow (some mathStr)) := by
                      simp [decodeStmt, decodeLeaf, hgrpDec, haDec]
                    refine ⟨_, some ⟨dec.dummies, pt⟩, Or.inr ⟨pt, dec, hdecExpr, rfl⟩,
                      hbok1, by simpa [hidxEq, hbok1] using href2, fun entries htail => ?_⟩
                    rw [hidxSenv, ← hdeclEq]
                    exact hcont _ stmtToks _ _ _ r2 entries hstmtDer hstmtDec
                      (StepStmt.defValue hnoHyp hbElab haElab helab hcoe hse hcanStage2 hadd)
                      (fun toks ht => by
                        have h59 : bytesToRawString [0x3B] = ";" := rfl
                        have hlx := hlxBody _ (hlxSemi toks ht)
                        rw [h59] at hlx; simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using hlx)
                      htail

/-- Shared header + binder + formula-arrow parser for `axiom` and `theorem` statements
(`MM0Spec.module` lines 2707–2717). -/
def stepThmBytesCore (st : SpecByteState) (idx : Nat) (isAxiom : Bool) (args : List Binder) :
    Option (String × SExpr × List SExpr × (Nat → Option (Nat × Bool)) × List UInt8 × SpecByteState) := do
  let (_, _, st1) ← nextDecl (if isAxiom then .axiom_ else .thm_) st
  if idx != st1.nthms then none
  let (name, r1) ← lexNamedIdent st1.rest
  let out ← parseBinders st1 .thm args none r1
  match out.rhyps with
  | [] => none
  | conclSe :: revHypsSe =>
      if st1.thmNames.contains name then none
      else some (name, conclSe, revHypsSe, out.varInfo, out.rest, st1)

private theorem eexpr_aritiesOk_of_elabFormula {env : Env} (hwf : EnvWF env) {scope : List Var}
    {math : String} {e : EExpr} (hf : ElabFormula env scope math e) : EExprAritiesOk env e := by
  obtain ⟨e0, s, ⟨_, t, _, _, hel⟩, hprov⟩ := hf
  unfold Env.toProvable at hprov
  cases hpr : env.provableReach s with
  | nil => simp [hpr] at hprov
  | cons p pr =>
      cases pr with
      | cons _ _ => simp [hpr] at hprov
      | nil =>
          simp only [hpr] at hprov
          exact eexpr_aritiesOk_of_coerce hwf (eexpr_aritiesOk_of_elabTree hwf t e0 s hel) hprov

private theorem list_arities_allFormal_of_elabFormulas
    {env : Env} {termIdx varIdx : List (String × Nat)} {arity : Nat → Option Nat} {bound : Nat}
    (har : ∀ f tid ts, termIdx.lookup f = some tid → env.term? f = some ts →
      arity tid = some ts.args.length)
    (hvar : ∀ x v, varIdx.lookup x = some v → v < bound) :
    ∀ (ses : List SExpr),
      (∀ se ∈ ses, ∃ e, EExprAritiesOk env e ∧
        eexprToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k) e = some se) →
      SExpr.ListAritiesOk arity ses ∧ SExpr.ListAllFormal bound ses := by
  intro ses
  induction ses with
  | nil => intro _; exact ⟨trivial, trivial⟩
  | cons s sr ih =>
      intro hex
      obtain ⟨e, heAr, heSe⟩ := hex s List.mem_cons_self
      obtain ⟨harR, hfmR⟩ := ih (fun x hx => hex x (List.mem_cons_of_mem _ hx))
      exact ⟨⟨sexpr_aritiesOk_of_eexprToSExpr har e s heAr heSe, harR⟩,
        ⟨sexpr_allFormal_of_eexprToSExpr hvar e s heSe, hfmR⟩⟩

private theorem sexpr_toPreterm_inj : ∀ {e1 e2 : SExpr}, e1.toPreterm = e2.toPreterm → e1 = e2 := by
  suffices key : ∀ (N : Nat) (e1 e2 : SExpr), sizeOf e1 ≤ N → e1.toPreterm = e2.toPreterm → e1 = e2 from
    fun {e1 e2} h => key (sizeOf e1) e1 e2 (Nat.le_refl _) h
  intro N
  induction N with
  | zero => intro e1 _ hN _; cases e1 <;> simp at hN
  | succ N ih =>
      have happHead : ∀ (t1 t2 : Nat) (a1 a2 : List Preterm),
          Preterm.applyArgs (.term t1) a1 = Preterm.applyArgs (.term t2) a2 → t1 = t2 ∧ a1 = a2 := by
        intro t1 t2 a1
        induction a1 using List.reverseRecOn with
        | nil =>
            intro a2 h
            cases a2 using List.reverseRecOn with
            | nil => simp [Preterm.applyArgs] at h; exact ⟨h, rfl⟩
            | append_singleton b2 y2 => rw [Preterm.applyArgs_append] at h; simp [Preterm.applyArgs] at h
        | append_singleton b1 y1 ih1 =>
            intro a2 h
            cases a2 using List.reverseRecOn with
            | nil => rw [Preterm.applyArgs_append] at h; simp [Preterm.applyArgs] at h
            | append_singleton b2 y2 =>
                rw [Preterm.applyArgs_append, Preterm.applyArgs_append] at h
                simp only [Preterm.applyArgs, Preterm.app.injEq] at h
                obtain ⟨rfl, rfl⟩ := ih1 b2 h.1
                exact ⟨rfl, by rw [h.2]⟩
      have happNeVar : ∀ (t : Nat) (args : List Preterm) (v : Nat),
          Preterm.applyArgs (.term t) args ≠ .var v := by
        intro t args v
        cases args using List.reverseRecOn with
        | nil => simp [Preterm.applyArgs]
        | append_singleton b y => rw [Preterm.applyArgs_append]; simp [Preterm.applyArgs]
      intro e1 e2 hN h
      cases e1 with
      | var v1 =>
          cases e2 with
          | var v2 => simp [SExpr.toPreterm] at h; exact congrArg SExpr.var h
          | app t2 a2 => exact absurd h.symm (happNeVar t2 (SExpr.toPretermList a2) v1)
      | app t1 a1 =>
          cases e2 with
          | var v2 => exact absurd h (happNeVar t1 (SExpr.toPretermList a1) v2)
          | app t2 a2 =>
              unfold SExpr.toPreterm at h
              have hm1 : SExpr.toPretermList a1 = a1.map SExpr.toPreterm := by
                clear h hN; induction a1 with | nil => rfl | cons x xr ihx => simp [SExpr.toPretermList, ihx]
              have hm2 : SExpr.toPretermList a2 = a2.map SExpr.toPreterm := by
                clear h hN; induction a2 with | nil => rfl | cons x xr ihx => simp [SExpr.toPretermList, ihx]
              rw [hm1, hm2] at h
              obtain ⟨rfl, hmapEq⟩ := happHead t1 t2 _ _ h
              congr 1
              have hlt1 : ∀ x ∈ a1, sizeOf x ≤ N := by
                intro x hx; have := List.sizeOf_lt_of_mem hx; simp at hN; omega
              clear h hN hm1 hm2
              induction a1 generalizing a2 with
              | nil => cases a2 with | nil => rfl | cons _ _ => simp at hmapEq
              | cons x1 r1 ihr =>
                  cases a2 with
                  | nil => simp at hmapEq
                  | cons x2 r2 =>
                      simp only [List.map_cons, List.cons.injEq] at hmapEq
                      exact congrArg₂ List.cons (ih x1 x2 (hlt1 x1 List.mem_cons_self) hmapEq.1)
                        (ihr r2 hmapEq.2 (fun y hy => hlt1 y (List.mem_cons_of_mem _ hy)))

private theorem elabFormulas_sexprs_witness
    {env : Env} (hwf : EnvWF env) {scope : List Var} {termIdx varIdx : String → Option Nat} :
    ∀ {ms : List String} {ses : List SExpr},
      ElabFormulas env scope termIdx varIdx ms (ses.map SExpr.toPreterm) →
      ∀ se ∈ ses, ∃ e, EExprAritiesOk env e ∧ eexprToSExpr termIdx varIdx e = some se := by
  intro ms ses h
  generalize hp : ses.map SExpr.toPreterm = pts at h
  induction h generalizing ses with
  | nil =>
      cases ses with
      | nil => intro _ hm; cases hm
      | cons _ _ => simp at hp
  | @cons m mr e se0 pts' hf hse hrest ih =>
      cases ses with
      | nil => simp at hp
      | cons s0 sr =>
          simp only [List.map_cons, List.cons.injEq] at hp
          have hsEq : s0 = se0 := sexpr_toPreterm_inj hp.1
          subst hsEq
          intro se hmem
          rcases List.mem_cons.mp hmem with rfl | hmr
          · exact ⟨e, eexpr_aritiesOk_of_elabFormula hwf hf, hse⟩
          · exact ih hp.2 se hmr

private theorem list_arities_reverse {arity : Nat → Option Nat} {xs : List SExpr} :
    SExpr.ListAritiesOk arity xs → SExpr.ListAritiesOk arity xs.reverse := by
  have happ : ∀ a b, SExpr.ListAritiesOk arity a → SExpr.ListAritiesOk arity b →
      SExpr.ListAritiesOk arity (a ++ b) := by
    intro a b ha hb
    induction a with
    | nil => exact hb
    | cons x xr ih => exact ⟨ha.1, ih ha.2⟩
  induction xs with
  | nil => intro _; trivial
  | cons x xr ih => intro h; rw [List.reverse_cons]; exact happ _ _ (ih h.2) ⟨h.1, trivial⟩

private theorem list_allFormal_reverse {bound : Nat} {xs : List SExpr} :
    SExpr.ListAllFormal bound xs → SExpr.ListAllFormal bound xs.reverse := by
  have happ : ∀ a b, SExpr.ListAllFormal bound a → SExpr.ListAllFormal bound b →
      SExpr.ListAllFormal bound (a ++ b) := by
    intro a b ha hb
    induction a with
    | nil => exact hb
    | cons x xr ih => exact ⟨ha.1, ih ha.2⟩
  induction xs with
  | nil => intro _; trivial
  | cons x xr ih => intro h; rw [List.reverse_cons]; exact happ _ _ (ih h.2) ⟨h.1, trivial⟩

private theorem stepThmBytesCore_sound
    {senv : SpecDeclEnv} {st st1 : SpecByteState} {idx : Nat} {isAxiom : Bool} {args : List Binder}
    {name : String} {conclSe : SExpr} {revHypsSe : List SExpr}
    {varInfo : Nat → Option (Nat × Bool)} {rAfter : List UInt8}
    (href : SpecStateRefines senv st)
    (hcore : stepThmBytesCore st idx isAxiom args = some (name, conclSe, revHypsSe, varInfo, rAfter, st1)) :
    ∃ senv1 groups arrow bout extraBs arrowHyps conclMath conclE grpToks grpTree aToks aTree,
      idx = st1.nthms ∧
      st1.bytesOk = true ∧
      senv1.termIdx = senv.termIdx ∧
      senv1.mathEnv.terms = senv.mathEnv.terms ∧
      SpecStateRefines senv1 st1 ∧
      BytesValid rAfter ∧
      isIdTok name = true ∧
      name ∉ senv1.thmNames ∧
      elabVarBinders false senv1.sortIdx groups = some bout ∧
      elabFormulaArrow senv1.sortIdx
        (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
        (!bout.hypGroups.isEmpty) arrow = some (extraBs, arrowHyps, conclMath) ∧
      bout.formalCtx ++ extraBs = args ∧
      ElabFormulas senv1.mathEnv bout.mathScope (fun k => senv1.termIdx.lookup k) (fun k => bout.varIdx.lookup k)
        (expandHypGroups bout.hypGroups ++ arrowHyps) (revHypsSe.reverse.map SExpr.toPreterm) ∧
      ElabFormula senv1.mathEnv bout.mathScope conclMath conclE ∧
      eexprToSExpr (fun k => senv1.termIdx.lookup k) (fun k => bout.varIdx.lookup k) conclE = some conclSe ∧
      (∀ x v, bout.varIdx.lookup x = some v → v < args.length) ∧
      Derives mm0Stage1Grammar "fbinders" grpToks grpTree ∧
      decodeFBinders grpTree = some groups ∧
      Derives mm0Stage1Grammar "farrow" aToks aTree ∧
      decodeFArrow aTree = some arrow ∧
      (∀ toks, LexesTo rAfter toks → LexesTo st1.rest (name :: (grpToks ++ ":" :: (aToks ++ toks)))) ∧
      (∀ stmt stmtToks stmtTree senv2 entry rest entries,
        Derives mm0Stage1Grammar "statement" ((if isAxiom then "axiom" else "theorem") :: stmtToks) stmtTree →
        decodeStmt stmtTree = some stmt →
        StepStmt senv1 stmt senv2 (some entry) →
        (∀ toks, LexesTo rest toks → LexesTo st1.rest (stmtToks ++ toks)) →
        SpecSuffixMeaning senv2 rest entries →
        SpecSuffixMeaning senv st.rest (entry :: entries)) := by
  unfold stepThmBytesCore at hcore
  simp only [bind, Option.bind] at hcore
  cases hnd : nextDecl (if isAxiom then .axiom_ else .thm_) st with
  | none => simp [hnd] at hcore
  | some t1 =>
      rcases t1 with ⟨k, mods, st1'⟩; simp only [hnd] at hcore
      by_cases hidxBad : (idx != st1'.nthms) = true
      · simp [hidxBad] at hcore
      · simp only [hidxBad, Bool.false_eq_true, ↓reduceIte] at hcore
        have hidxEq : idx = st1'.nthms := by by_contra hne; exact hidxBad (bne_iff_ne.mpr hne)
        cases hid : lexNamedIdent st1'.rest with
        | none => simp [hid] at hcore
        | some p1 =>
            rcases p1 with ⟨nm, r1⟩; simp only [hid] at hcore
            cases hpb : parseBinders st1' .thm args none r1 with
            | none => simp [hpb] at hcore
            | some out =>
                simp only [hpb] at hcore
                cases hrhy : out.rhyps with
                | nil => simp [hrhy] at hcore
                | cons cSe rHyps =>
                    simp only [hrhy] at hcore
                    split at hcore
                    · cases hcore
                    · next hdup =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hcore
                      rcases hcore with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                      obtain ⟨senv1, hbok1, htIdx1, htEnv1, href1, hcont⟩ := nextDecl_sound href hnd
                      have hbv1 : BytesValid st1'.rest := href1.bytesValid hbok1
                      obtain ⟨_, hvId, hIdTok, hlxId⟩ := lexNamedIdent_spec hid
                      obtain ⟨_, hbvOut, grpToks, grpTree, groups, bout, hgrpDer, hgrpDec,
                        _, _, _, _, hbElab, aToks, aTree, arrow, extraBs, arrowHyps, conclMath,
                        allHypSes, conclSe0, haDer, haDec, haElab, hcat, hallHyps, ⟨conclE, hconcl, hconclSe⟩,
                        hrhypsOut, haLex⟩ :=
                        parseBinders_sound href1 .thm args none (hvId hbv1) hpb
                      rw [hrhy] at hrhypsOut
                      rcases List.cons.inj hrhypsOut with ⟨rfl, hrevEq⟩
                      have hhypsEq : rHyps.reverse = allHypSes := by
                        rw [hrevEq, List.reverse_reverse]
                      have hfresh : nm ∉ senv1.thmNames := by
                        intro hm
                        have hmem : nm ∈ st1'.thmNames := href1.thmNamesEq.symm ▸ hm
                        exact hdup (List.contains_iff_mem.mpr hmem)
                      have hvarLt : ∀ x v, bout.varIdx.lookup x = some v → v < args.length := by
                        intro x v hv
                        have h1 := elabVarBinders_false_varIdx_lt hbElab x v hv
                        have h2 : bout.formalCtx.length ≤ args.length := by rw [← hcat]; simp
                        omega
                      have hcontAx : ∀ stmt stmtToks stmtTree senv2 entry rest entries,
                          Derives mm0Stage1Grammar "statement" ((if isAxiom then "axiom" else "theorem") :: stmtToks) stmtTree →
                          decodeStmt stmtTree = some stmt →
                          StepStmt senv1 stmt senv2 (some entry) →
                          (∀ toks, LexesTo rest toks → LexesTo st1'.rest (stmtToks ++ toks)) →
                          SpecSuffixMeaning senv2 rest entries →
                          SpecSuffixMeaning senv st.rest (entry :: entries) := by
                        cases isAxiom with
                        | true => exact hcont.2
                        | false => exact hcont.2
                      exact ⟨senv1, groups, arrow, bout, extraBs, arrowHyps, conclMath, conclE,
                        grpToks, grpTree, aToks, aTree, hidxEq, hbok1, htIdx1, htEnv1, href1, hbvOut,
                        hIdTok, hfresh, hbElab, haElab, hcat, by rw [hhypsEq]; exact hallHyps,
                        hconcl, hconclSe, hvarLt, hgrpDer, hgrpDec, haDer, haDec,
                        fun toks ht => hlxId _ (haLex toks ht), hcontAx⟩

private theorem specStateRefines_addThm
    {senv : SpecDeclEnv} {st : SpecByteState} {name : String} {r : List UInt8}
    (href : SpecStateRefines senv st) (hbvR : BytesValid r) :
    SpecStateRefines
      { senv with thmNames := senv.thmNames ++ [name], nextThm := senv.nextThm + 1 }
      { st with rest := r, bytesOk := true, thmNames := st.thmNames ++ [name], nthms := st.nthms + 1 } :=
  { bytesValid := fun _ => hbvR
    sortMapEq := href.sortMapEq
    termMapEq := href.termMapEq
    thmNamesEq := by simp [href.thmNamesEq]
    nsortsEq := href.nsortsEq
    ntermsEq := href.ntermsEq
    nthmsEq := by simp [href.nthmsEq]
    envWF := href.envWF
    sorts := href.sorts
    terms := href.terms
    coe := href.coe
    delims := href.delims
    notas := href.notas }

/-- Exact transcription of `spec.step-thm` (`MM0Spec.module` lines 2707–2729) checked directly
against a kernel `TheoremDecl` (`Kernel.ProofDeclaration` path). -/
def stepThmBytes (st : SpecByteState) (idx : Nat) (isAxiom : Bool) (decl : TheoremDecl) :
    Option SpecByteState := do
  let (name, conclSe, revHypsSe, _, rAfter, st1) ← stepThmBytesCore st idx isAxiom decl.arguments
  if conclSe.toPreterm != decl.conclusion ||
      revHypsSe.reverse.map SExpr.toPreterm != decl.hypotheses then none
  let r2 ← chOuter 0x3B rAfter
  some { st1 with
    rest := r2
    thmNames := st1.thmNames ++ [name]
    nthms := st1.nthms + 1 }

/-- **Soundness of `stepThmBytes`:** consumes one `axiom` or `theorem` statement, preserving
`SpecStateRefines` and prepending `.axiomDecl idx decl` or `.theoremDecl idx decl`. -/
theorem stepThmBytes_sound
    {senv : SpecDeclEnv} {st st' : SpecByteState} {idx : Nat} {isAxiom : Bool} {decl : TheoremDecl}
    (href : SpecStateRefines senv st)
    (hrun : stepThmBytes st idx isAxiom decl = some st') :
    ∃ senv',
      st'.bytesOk = true ∧
      SpecStateRefines senv' st' ∧
      (∀ entries, SpecSuffixMeaning senv' st'.rest entries →
        SpecSuffixMeaning senv st.rest ((if isAxiom then .axiomDecl idx decl else .theoremDecl idx decl) :: entries)) := by
  unfold stepThmBytes at hrun
  simp only [bind, Option.bind] at hrun
  cases hc : stepThmBytesCore st idx isAxiom decl.arguments with
  | none => simp [hc] at hrun
  | some q =>
      rcases q with ⟨name, conclSe, revHypsSe, varInfo, rAfter, st1⟩; simp only [hc] at hrun
      split at hrun
      · cases hrun
      · next hbad =>
        have hconclEq : conclSe.toPreterm = decl.conclusion := by
          by_contra hne
          exact hbad (by simp only [Bool.or_eq_true, bne_iff_ne]; exact Or.inl hne)
        have hhypsEq : revHypsSe.reverse.map SExpr.toPreterm = decl.hypotheses := by
          by_contra hne
          exact hbad (by simp only [Bool.or_eq_true, bne_iff_ne]; exact Or.inr hne)
        cases hsemi : chOuter 0x3B rAfter with
        | none => simp [hsemi] at hrun
        | some r2 =>
            simp only [hsemi, Option.some.injEq] at hrun; subst st'
            obtain ⟨senv1, groups, arrow, bout, extraBs, arrowHyps, conclMath, conclE,
              grpToks, grpTree, aToks, aTree, hidxEq, hbok1, _, _, href1, hbvAf,
              hIdTok, hfresh, hbElab, haElab, hcat, hallHyps, hconcl, hconclSe, _,
              hgrpDer, hgrpDec, haDer, haDec, hlxCore, hcont⟩ :=
              stepThmBytesCore_sound href hc
            obtain ⟨_, hvSemi, hlxSemi⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hsemi
            have href2 := specStateRefines_addThm (name := name) href1 (hvSemi hbvAf)
            have hidxSenv : idx = senv1.nextThm := hidxEq.trans href1.nthmsEq
            have hdeclEq : (⟨bout.formalCtx ++ extraBs, revHypsSe.reverse.map SExpr.toPreterm, conclSe.toPreterm⟩ : TheoremDecl) = decl := by
              cases decl; simp only [TheoremDecl.mk.injEq]; exact ⟨hcat, hhypsEq, hconclEq⟩
            let stmtToks := name :: (grpToks ++ ":" :: (aToks ++ [";"]))
            refine ⟨_, hbok1, by simpa [hbok1] using href2, fun entries htail => ?_⟩
            rw [hidxSenv, ← hdeclEq]
            cases isAxiom with
            | true =>
                have hstmtDer : Derives mm0Stage1Grammar "statement" ("axiom" :: stmtToks)
                    (.node "statement_axiom" [.leaf "id_tok" name, grpTree, aTree]) := by
                  refine Derives.node ⟨"statement_axiom", "statement",
                    [.lit "axiom", .tok "id_tok", .nt "fbinders", .lit ":", .nt "farrow", .lit ";"]⟩
                    (by rw [stage1_prod_eq]; rfl) _ _ ?_
                  simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using
                    DerivesItems.lit "axiom" (.tok "id_tok" name
                      (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                      (by simp [mm0Stage1Grammar, inSortUtf8, hIdTok])
                      (.nt "fbinders" hgrpDer (.lit ":" (.nt "farrow" haDer (.lit ";" .nil)))))
                have hstmtDec : decodeStmt (.node "statement_axiom" [.leaf "id_tok" name, grpTree, aTree]) =
                    some (.axiom_ name groups arrow) := by
                  simp [decodeStmt, decodeLeaf, hgrpDec, haDec]
                exact hcont _ stmtToks _ _ _ r2 entries hstmtDer hstmtDec
                  (StepStmt.axiom_ hfresh hbElab haElab hallHyps hconcl hconclSe)
                  (fun toks ht => by
                    have h59 : bytesToRawString [0x3B] = ";" := rfl
                    have hlx := hlxCore _ (hlxSemi toks ht)
                    rw [h59] at hlx; simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using hlx)
                  htail
            | false =>
                have hstmtDer : Derives mm0Stage1Grammar "statement" ("theorem" :: stmtToks)
                    (.node "statement_theorem" [.leaf "id_tok" name, grpTree, aTree]) := by
                  refine Derives.node ⟨"statement_theorem", "statement",
                    [.lit "theorem", .tok "id_tok", .nt "fbinders", .lit ":", .nt "farrow", .lit ";"]⟩
                    (by rw [stage1_prod_eq]; rfl) _ _ ?_
                  simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using
                    DerivesItems.lit "theorem" (.tok "id_tok" name
                      (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                      (by simp [mm0Stage1Grammar, inSortUtf8, hIdTok])
                      (.nt "fbinders" hgrpDer (.lit ":" (.nt "farrow" haDer (.lit ";" .nil)))))
                have hstmtDec : decodeStmt (.node "statement_theorem" [.leaf "id_tok" name, grpTree, aTree]) =
                    some (.theorem_ name groups arrow) := by
                  simp [decodeStmt, decodeLeaf, hgrpDec, haDec]
                exact hcont _ stmtToks _ _ _ r2 entries hstmtDer hstmtDec
                  (StepStmt.theorem_ hfresh hbElab haElab hallHyps hconcl hconclSe)
                  (fun toks ht => by
                    have h59 : bytesToRawString [0x3B] = ";" := rfl
                    have hlx := hlxCore _ (hlxSemi toks ht)
                    rw [h59] at hlx; simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using hlx)
                  htail

/-- Exact transcription of `spec.step-thm` (`MM0Spec.module` lines 2707–2729) checking an MMB
theorem unify stream via `MM0Spec.module`'s `checkExpr`. -/
def stepThmBytesUnify (st : SpecByteState) (idx : Nat) (isAxiom : Bool)
    (args : List Binder) (ucmds : List UnifyCmd) : Option SpecByteState := do
  let (name, conclSe, revHypsSe, varInfo, rAfter, st1) ← stepThmBytesCore st idx isAxiom args
  let _ ← checkExpr args.length (fun k => (varInfo k).map Prod.fst) ucmds conclSe revHypsSe
  let r2 ← chOuter 0x3B rAfter
  some { st1 with
    rest := r2
    thmNames := st1.thmNames ++ [name]
    nthms := st1.nthms + 1 }

/-- **Soundness of `stepThmBytesUnify`:** bridges `MM0Spec.module`'s `checkExpr` on `axiom`/`theorem`
unify streams to BOTH `Formats.MMB.Statements.theoremDecl` and Stage 2 `StepStmt.axiom_`/`.theorem_`
via `RuleModuleSpecSoundness.checkExpr_thm_refines_theoremDecl`. -/
theorem stepThmBytesUnify_sound
    {senv : SpecDeclEnv} {st st' : SpecByteState} {idx : Nat} {isAxiom : Bool}
    {terms : List TermEntry} {entry : ThmEntry}
    (href : SpecStateRefines senv st)
    (har : ∀ tid d, st.termSig tid = some d → Statements.arityOf terms tid = some d.arguments.length)
    (hrun : stepThmBytesUnify st idx isAxiom (Statements.context entry.args) entry.unify = some st') :
    ∃ senv' decl,
      Statements.theoremDecl terms entry = some decl ∧
      st'.bytesOk = true ∧
      SpecStateRefines senv' st' ∧
      (∀ entries, SpecSuffixMeaning senv' st'.rest entries →
        SpecSuffixMeaning senv st.rest ((if isAxiom then .axiomDecl idx decl else .theoremDecl idx decl) :: entries)) := by
  unfold stepThmBytesUnify at hrun
  simp only [bind, Option.bind] at hrun
  cases hc : stepThmBytesCore st idx isAxiom (Statements.context entry.args) with
  | none => simp [hc] at hrun
  | some q =>
      rcases q with ⟨name, conclSe, revHypsSe, varInfo, rAfter, st1⟩; simp only [hc] at hrun
      cases hce : checkExpr (Statements.context entry.args).length (fun k => (varInfo k).map Prod.fst)
          entry.unify conclSe revHypsSe with
      | none => simp [hce] at hrun
      | some dids =>
          simp only [hce] at hrun
          cases hsemi : chOuter 0x3B rAfter with
          | none => simp [hsemi] at hrun
          | some r2 =>
              simp only [hsemi, Option.some.injEq] at hrun; subst st'
              obtain ⟨senv1, groups, arrow, bout, extraBs, arrowHyps, conclMath, conclE,
                grpToks, grpTree, aToks, aTree, hidxEq, hbok1, htIdx1, htEnv1, href1, hbvAf,
                hIdTok, hfresh, hbElab, haElab, hcat, hallHyps, hconcl, hconclSe, hvarLt,
                hgrpDer, hgrpDec, haDer, haDec, hlxCore, hcont⟩ :=
                stepThmBytesCore_sound href hc
              have hctxLen : (Statements.context entry.args).length = entry.args.length := by
                simp [Statements.context]
              have har1 : ∀ f tid ts, senv1.termIdx.lookup f = some tid →
                  senv1.mathEnv.term? f = some ts →
                  Statements.arityOf terms tid = some ts.args.length := by
                intro f tid ts hlu htf
                rw [htIdx1] at hlu
                unfold Env.term? at htf; rw [htEnv1] at htf
                obtain ⟨ts0, d0, htf0, htsig0, hdLen, _, _⟩ := href.terms.2.2.2.2.1 f tid hlu
                unfold Env.term? at htf0; rw [htf] at htf0; cases Option.some.inj htf0
                rw [har tid d0 htsig0, hdLen]
              have hconclAr : conclSe.AritiesOk (Statements.arityOf terms) :=
                sexpr_aritiesOk_of_eexprToSExpr har1 conclE conclSe
                  (eexpr_aritiesOk_of_elabFormula href1.envWF hconcl) hconclSe
              have hvarLt' : ∀ x v, bout.varIdx.lookup x = some v → v < entry.args.length :=
                fun x v hv => hctxLen ▸ hvarLt x v hv
              have hconclFm : conclSe.AllFormal entry.args.length :=
                sexpr_allFormal_of_eexprToSExpr hvarLt' conclE conclSe hconclSe
              have hhypsBoth := list_arities_allFormal_of_elabFormulas har1 hvarLt'
                revHypsSe.reverse (elabFormulas_sexprs_witness href1.envWF hallHyps)
              have hhypsAr : SExpr.ListAritiesOk (Statements.arityOf terms) revHypsSe := by
                simpa using list_arities_reverse hhypsBoth.1
              have hhypsFm : SExpr.ListAllFormal entry.args.length revHypsSe := by
                simpa using list_allFormal_reverse hhypsBoth.2
              have hce' : checkExpr entry.args.length (fun k => (varInfo k).map Prod.fst)
                  entry.unify conclSe revHypsSe = some dids := by
                rw [← hctxLen]; exact hce
              obtain ⟨_, hthmDecl⟩ := checkExpr_thm_refines_theoremDecl terms entry
                (fun k => (varInfo k).map Prod.fst) conclSe revHypsSe dids
                hconclAr hhypsAr hconclFm hhypsFm hce'
              obtain ⟨_, hvSemi, hlxSemi⟩ := chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hsemi
              have href2 := specStateRefines_addThm (name := name) href1 (hvSemi hbvAf)
              have hidxSenv : idx = senv1.nextThm := hidxEq.trans href1.nthmsEq
              let decl : TheoremDecl :=
                ⟨Statements.context entry.args, revHypsSe.reverse.map SExpr.toPreterm, conclSe.toPreterm⟩
              have hdeclEq : (⟨bout.formalCtx ++ extraBs, revHypsSe.reverse.map SExpr.toPreterm, conclSe.toPreterm⟩ : TheoremDecl) = decl := by
                simp only [decl, TheoremDecl.mk.injEq, and_true]; exact hcat
              let stmtToks := name :: (grpToks ++ ":" :: (aToks ++ [";"]))
              refine ⟨_, decl, hthmDecl, hbok1, by simpa [hbok1] using href2, fun entries htail => ?_⟩
              rw [hidxSenv, ← hdeclEq]
              cases isAxiom with
              | true =>
                  have hstmtDer : Derives mm0Stage1Grammar "statement" ("axiom" :: stmtToks)
                      (.node "statement_axiom" [.leaf "id_tok" name, grpTree, aTree]) := by
                    refine Derives.node ⟨"statement_axiom", "statement",
                      [.lit "axiom", .tok "id_tok", .nt "fbinders", .lit ":", .nt "farrow", .lit ";"]⟩
                      (by rw [stage1_prod_eq]; rfl) _ _ ?_
                    simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using
                      DerivesItems.lit "axiom" (.tok "id_tok" name
                        (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                        (by simp [mm0Stage1Grammar, inSortUtf8, hIdTok])
                        (.nt "fbinders" hgrpDer (.lit ":" (.nt "farrow" haDer (.lit ";" .nil)))))
                  have hstmtDec : decodeStmt (.node "statement_axiom" [.leaf "id_tok" name, grpTree, aTree]) =
                      some (.axiom_ name groups arrow) := by
                    simp [decodeStmt, decodeLeaf, hgrpDec, haDec]
                  exact hcont _ stmtToks _ _ _ r2 entries hstmtDer hstmtDec
                    (StepStmt.axiom_ hfresh hbElab haElab hallHyps hconcl hconclSe)
                    (fun toks ht => by
                      have h59 : bytesToRawString [0x3B] = ";" := rfl
                      have hlx := hlxCore _ (hlxSemi toks ht)
                      rw [h59] at hlx; simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using hlx)
                    htail
              | false =>
                  have hstmtDer : Derives mm0Stage1Grammar "statement" ("theorem" :: stmtToks)
                      (.node "statement_theorem" [.leaf "id_tok" name, grpTree, aTree]) := by
                    refine Derives.node ⟨"statement_theorem", "statement",
                      [.lit "theorem", .tok "id_tok", .nt "fbinders", .lit ":", .nt "farrow", .lit ";"]⟩
                      (by rw [stage1_prod_eq]; rfl) _ _ ?_
                    simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using
                      DerivesItems.lit "theorem" (.tok "id_tok" name
                        (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                        (by simp [mm0Stage1Grammar, inSortUtf8, hIdTok])
                        (.nt "fbinders" hgrpDer (.lit ":" (.nt "farrow" haDer (.lit ";" .nil)))))
                  have hstmtDec : decodeStmt (.node "statement_theorem" [.leaf "id_tok" name, grpTree, aTree]) =
                      some (.theorem_ name groups arrow) := by
                    simp [decodeStmt, decodeLeaf, hgrpDec, haDec]
                  exact hcont _ stmtToks _ _ _ r2 entries hstmtDer hstmtDec
                    (StepStmt.theorem_ hfresh hbElab haElab hallHyps hconcl hconclSe)
                    (fun toks ht => by
                      have h59 : bytesToRawString [0x3B] = ";" := rfl
                      have hlx := hlxCore _ (hlxSemi toks ht)
                      rw [h59] at hlx; simpa only [stmtToks, List.cons_append, List.append_assoc, List.nil_append] using hlx)
                    htail

/-- Exact transcription of `spec.step-finish` (`MM0Spec.module` lines 2732–2734): drains any
trailing non-exporting statements and requires exact EOF (`b.nil()`). -/
def stepFinishBytes (st : SpecByteState) : Option SpecByteState :=
  (nextDecl .end_ st).map fun (_, _, st') => st'

/-- **Soundness of `stepFinishBytes`:** establishes `SpecSuffixMeaning senv st.rest []`. -/
theorem stepFinishBytes_sound
    {senv : SpecDeclEnv} {st st' : SpecByteState}
    (href : SpecStateRefines senv st)
    (hrun : stepFinishBytes st = some st') :
    SpecSuffixMeaning senv st.rest [] := by
  unfold stepFinishBytes at hrun
  cases hnd : nextDecl .end_ st with
  | none => simp [hnd] at hrun
  | some t =>
      rcases t with ⟨k, mods, st1⟩
      obtain ⟨_, _, _, _, _, _, _, hsm⟩ := nextDecl_sound href hnd
      exact hsm

end Mettapedia.Languages.MM0.SpecParserSoundness


end
