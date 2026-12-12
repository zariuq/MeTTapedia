module

public import TCalcSpec.Theory

/-!
# What the solver records of a firing that makes no name

`hoStepSolveFuel` opens a firing's terms, finds the atoms its takes and reads use, solves its
equations and asks its guards, and records what it did (`HOSolved`). The check then reads that
record. For a firing that makes no name, whose guards are of the base kinds and whose store keeps
no schema, the record is the firing's own data (`SolvedRecord`, `hoStepSolveFuel_record`):
* opening changes no term (`openTerm_self`);
* each take and read is paired with the label of the atom it uses, in order;
* the told equations, made atoms, disequations and guards are the firing's own;
* the identifiers the firing takes are distinct, nonzero and present, those it reads are present
  and not taken, and the identifiers it names for its made atoms are distinct, nonzero and never
  born.

The identifiers the made occurrences get, named or automatic, are distinct and never born
(`hoMakeOccs_ids_fresh`, with `freshAutoId_not_mem`), there is one per made atom, the occurrences
carry them (`hoMakeOccs_entries`), and they depend only on the identifiers the made atoms name
(`hoMakeOccs_ids_congr`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification

open TCalcSpec
open TCalcSpec.HigherOrder

/-! ## Opening a firing that makes no name changes no term -/

mutual
/-- **Opening changes no term of a firing that makes no name.** -/
theorem openTerm_self {st : State} {f : Firing} {base maxLoc : Nat} (noFresh : f.fresh = 0) :
    ∀ {t t' : Term}, openTerm st f base maxLoc t = some t' → t' = t
  | .var i, t', opened => by
      simp only [openTerm] at opened
      split at opened
      · exact (Option.some.inj opened).symm
      · cases opened
  | .name i, t', opened => by
      simp only [openTerm] at opened
      split at opened
      · exact (Option.some.inj opened).symm
      · cases opened
  | .loc i, t', opened => by
      simp only [openTerm] at opened
      split at opened
      · exact (Option.some.inj opened).symm
      · cases opened
  | .fresh i, t', opened => by
      simp only [openTerm, noFresh] at opened
      split at opened
      · omega
      · cases opened
  | .lam b, t', opened => by
      simp only [openTerm, Option.map_eq_some_iff] at opened
      obtain ⟨b', inner, rfl⟩ := opened
      rw [openTerm_self noFresh inner]
  | .app g args, t', opened => by
      simp only [openTerm, Option.map_eq_some_iff] at opened
      obtain ⟨args', inner, rfl⟩ := opened
      rw [openTermList_self noFresh inner]
  | .code _, t', opened | .str _, t', opened | .bvar _, t', opened => by
      simp only [openTerm, Option.some.injEq] at opened
      exact opened.symm

theorem openTermList_self {st : State} {f : Firing} {base maxLoc : Nat} (noFresh : f.fresh = 0) :
    ∀ {ts ts' : List Term}, openTermList st f base maxLoc ts = some ts' → ts' = ts
  | [], ts', opened => by
      simp only [openTermList, Option.some.injEq] at opened
      exact opened.symm
  | t :: ts, ts', opened => by
      simp only [openTermList] at opened
      split at opened
      · next t' rest' first rest =>
          simp only [Option.some.injEq] at opened
          rw [← opened, openTerm_self noFresh first, openTermList_self noFresh rest]
      · cases opened
end

/-- A `mapM` in `Option` whose function gives back each element it gives anything for gives back
the list. -/
theorem mapM_eq_self {α : Type} {g : α → Option α} (back : ∀ x y, g x = some y → y = x) :
    ∀ {xs ys : List α}, xs.mapM g = some ys → ys = xs
  | [], ys, mapped => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at mapped
      exact mapped.symm
  | x :: xs, ys, mapped => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at mapped
      obtain ⟨y, first, ys', rest, rfl⟩ := mapped
      rw [back x y first, mapM_eq_self back rest]

/-- **Opening changes no guard of a firing that makes no name.** -/
theorem openCheck_self {st : State} {f : Firing} {base : Nat} (noFresh : f.fresh = 0) :
    ∀ {c c' : Check}, openCheck st f base c = some c' → c' = c := by
  intro c c' opened
  cases c <;>
    simp only [openCheck, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at opened
  all_goals first
    | (obtain ⟨a, ha, b, hb, rfl⟩ := opened
       rw [openTerm_self noFresh ha, openTerm_self noFresh hb])
    | (obtain ⟨a, ha, rfl⟩ := opened
       rw [openTerm_self noFresh ha])

/-- **Opening changes no guard of any kind of a firing that makes no name.** -/
theorem openHOCheck_self {st : State} {f : Firing} {base : Nat} (noFresh : f.fresh = 0) :
    ∀ (c c' : HOCheck), openHOCheck st f base c = some c' → c' = c := by
  intro c c' opened
  cases c with
  | base c₀ =>
      simp only [openHOCheck, Option.map_eq_some_iff] at opened
      obtain ⟨c₁, step, rfl⟩ := opened
      rw [openCheck_self noFresh step]
  | declQuery sp pat seen =>
      simp only [openHOCheck, Option.map_eq_some_iff] at opened
      obtain ⟨pat', step, rfl⟩ := opened
      rw [openTerm_self noFresh step]
  | declAgg sp pat sarg agg =>
      simp only [openHOCheck, Option.bind_eq_bind, Option.bind_eq_some_iff] at opened
      obtain ⟨pat', step, rest⟩ := opened
      rw [openTerm_self noFresh step] at rest
      cases agg with
      | aggBag xs =>
          simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at rest
          obtain ⟨xs', mapped, rfl⟩ := rest
          rw [mapM_eq_self (fun x y back => openTerm_self noFresh back) mapped]
      | aggSize _ | aggSum _ | aggMin _ | aggMax _ =>
          simp only [Option.pure_def, Option.some.injEq] at rest
          exact rest.symm
  | declBest sp pat cand sarg strict =>
      simp only [openHOCheck, Option.map_eq_some_iff] at opened
      obtain ⟨pat', step, rfl⟩ := opened
      rw [openTerm_self noFresh step]

/-! ## Finding the atoms a firing uses -/

/-- Where a `filterMap` keeps the length, every element finds something. -/
theorem isSome_of_filterMap_length {α β : Type} {g : α → Option β} :
    ∀ {xs : List α}, (xs.filterMap g).length = xs.length → ∀ x ∈ xs, (g x).isSome
  | [], _, _, inside => by simp at inside
  | x :: xs, counted, y, inside => by
      have shorter := List.length_filterMap_le g xs
      cases found : g x with
      | none =>
          simp only [List.filterMap_cons, found, List.length_cons] at counted
          omega
      | some b =>
          simp only [List.filterMap_cons, found, List.length_cons, Nat.add_right_cancel_iff]
            at counted
          rcases List.mem_cons.mp inside with rfl | later
          · simp [found]
          · exact isSome_of_filterMap_length counted y later

/-- Pairing each pattern with the label of the atom it uses, where no atom keeps a schema, keeps
the order. -/
theorem foldl_usePairs (evalFuel : Nat) :
    ∀ (entries : List (Term × OccEntry)) (acc : List (Term × Term)) (nl : Nat),
      (∀ e ∈ entries, e.2.schemaLocals = 0) →
      (entries.foldl (fun (accNl : List (Term × Term) × Nat) (e : Term × OccEntry) =>
          if e.2.schemaLocals > 0 then
            ((e.1, hoOpenSchemaFuel accNl.2 evalFuel e.2.label) :: accNl.1,
              accNl.2 + e.2.schemaLocals)
          else ((e.1, e.2.label) :: accNl.1, accNl.2)) (acc, nl)).1.reverse =
        acc.reverse ++ entries.map fun e => (e.1, e.2.label)
  | [], acc, nl, _ => by simp
  | e :: es, acc, nl, noSchema => by
      have zero : ¬ e.2.schemaLocals > 0 := by
        rw [noSchema e List.mem_cons_self]
        exact Nat.lt_irrefl 0
      simp only [List.foldl_cons, zero, ↓reduceIte]
      rw [foldl_usePairs evalFuel es _ nl
        (fun e' inside => noSchema e' (List.mem_cons_of_mem _ inside))]
      simp

/-! ## The record -/

/-- **What the solver records of a firing**, as the firing's own data: each take and read paired
with the label of the atom it uses, in order; the firing's own told equations, made atoms,
disequations and guards; and the facts about identifiers the solver checked. -/
structure SolvedRecord (hst : HOState) (hf : HOFiring) (s : HOSolved) : Prop where
  uses : s.usePairs = (hf.base.takes ++ hf.base.reads).filterMap fun q =>
    (hst.base.occs.find? (·.id == q.2)).map fun o => (q.1, o.label)
  found : ∀ q ∈ hf.base.takes ++ hf.base.reads, (hst.base.occs.find? (·.id == q.2)).isSome
  tells : s.otells = hf.base.tells
  makes : s.omakes = hf.base.makes
  apart : s.oapart = hf.base.apart
  checks : s.ochecks = hf.base.checks.map .base
  takeIds : s.takeIds = hf.base.takes.map Prod.snd
  explicitIds : s.explicitIds0 = hf.base.makes.filterMap (·.id)
  guardApart : s.guardApart = match hf.base.askCut with
    | .askAfterTells => hf.base.apart ++ hst.base.apart
    | .askBeforeTells => hst.base.apart
  baseName : s.baseName = hst.base.nnames
  initLocalLvls : s.initLocalLvls = initLocalLevelsOf hf.base.locals hf.localLevels
  initNameLvls : s.initNameLvls =
    initNameLevelsOf hst.base.nnames hf.base.fresh hf.freshLevels hst.nameLevels
  takesDistinct : hasDupNat (hf.base.takes.map Prod.snd) = false
  takesNonzero : ∀ q ∈ hf.base.takes, q.2 ≠ 0
  explicitDistinct : hasDupNat (hf.base.makes.filterMap (·.id)) = false
  explicitNonzero : ∀ id ∈ hf.base.makes.filterMap (·.id), id ≠ 0
  readsApart : ∀ q ∈ hf.base.reads, q.2 ∉ hf.base.takes.map Prod.snd
  explicitUnborn : ∀ id ∈ hf.base.makes.filterMap (·.id), id ∉ hst.base.born

/-- **The solver's record of a firing that makes no name** is the firing's own data
(`SolvedRecord`), when its guards are of the base kinds and no atom of the store keeps a schema. -/
theorem hoStepSolveFuel_record {evalFuel : Nat} {hst : HOState} {hf : HOFiring} {s : HOSolved}
    (noFresh : hf.base.fresh = 0) (baseGuards : hf.hoChecks = [])
    (noSchema : ∀ o ∈ hst.base.occs, o.schemaLocals = 0)
    (solved : hoStepSolveFuel evalFuel hst hf = .ok s) : SolvedRecord hst hf s := by
  unfold hoStepSolveFuel at solved
  simp only at solved
  split at solved
  · cases solved
  · next shapes =>
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at shapes
    split at solved
    · cases solved
    · next otakes oreads omakes otells oapart ochecks opened =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at opened
      obtain ⟨a0, h0, a1, h1, a2, h2, a3, h3, a4, h4, a5, h5, rfl, rfl, rfl, rfl, rfl, rfl⟩ := opened
      have e0 : a0 = hf.base.takes := mapM_eq_self (fun x y step => by
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at step
        obtain ⟨p, hp, rfl⟩ := step
        rw [openTerm_self noFresh hp]) h0
      have e1 : a1 = hf.base.reads := mapM_eq_self (fun x y step => by
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at step
        obtain ⟨p, hp, rfl⟩ := step
        rw [openTerm_self noFresh hp]) h1
      have e2 : a2 = hf.base.makes := mapM_eq_self (fun m m' step => by
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at step
        obtain ⟨l, hl, rfl⟩ := step
        rw [openTerm_self noFresh hl]) h2
      have e3 : a3 = hf.base.tells := mapM_eq_self (fun x y step => by
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at step
        obtain ⟨a, ha, b, hb, rfl⟩ := step
        rw [openTerm_self noFresh ha, openTerm_self noFresh hb]) h3
      have e4 : a4 = hf.base.apart := mapM_eq_self (fun x y step => by
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at step
        obtain ⟨a, ha, b, hb, rfl⟩ := step
        rw [openTerm_self noFresh ha, openTerm_self noFresh hb]) h4
      have e5 : a5 = hf.base.checks.map .base := by
        simp only [baseGuards, List.isEmpty_nil, ↓reduceIte] at h5
        exact mapM_eq_self (openHOCheck_self noFresh) h5
      subst e0 e1 e2 e3 e4 e5
      split at solved
      · cases solved
      · split at solved
        · cases solved
        · split at solved
          · cases solved
          · cases solved
          · split at solved
            · cases solved
            · next fits =>
              split at solved
              · cases solved
              · cases solved
              · next record run =>
                have built := (Except.ok.inj solved).symm
                subst built
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not,
                  Bool.not_eq_true] at fits
                obtain ⟨⟨⟨takeLen, readLen⟩, overlap⟩, conflict⟩ := fits
                obtain ⟨⟨⟨takesDistinct, takesNonzero⟩, explicitDistinct⟩, explicitNonzero⟩ := shapes
                have entrySchema : ∀ (xs : List (Term × OccId)), ∀ e ∈ xs.filterMap (fun x =>
                    Option.map (fun o => (x.fst, o)) (hst.base.occs.find? fun o => o.id == x.snd)),
                    e.2.schemaLocals = 0 := by
                  intro xs e inside
                  obtain ⟨x, -, found⟩ := List.mem_filterMap.mp inside
                  obtain ⟨o, findO, rfl⟩ := Option.map_eq_some_iff.mp found
                  exact noSchema o (List.mem_of_find?_eq_some findO)
                refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, takesDistinct, ?_,
                  explicitDistinct, ?_, ?_, ?_⟩
                · rw [foldl_usePairs evalFuel _ [] _ (entrySchema _),
                    foldl_usePairs evalFuel _ [] _ (entrySchema _)]
                  simp only [List.reverse_nil, List.nil_append, List.filterMap_append,
                    List.map_filterMap, Option.map_map, Function.comp_def]
                · intro q inside
                  rcases List.mem_append.mp inside with taken | read
                  · have some := isSome_of_filterMap_length takeLen q taken
                    simpa using some
                  · have some := isSome_of_filterMap_length readLen q read
                    simpa using some
                · intro q inside zero
                  simp only [List.any_eq_false, List.mem_map] at takesNonzero
                  exact takesNonzero _ ⟨q, inside, rfl⟩ (by simp [zero])
                · intro id inside zero
                  simp only [List.any_eq_false] at explicitNonzero
                  exact explicitNonzero id inside (by simp [zero])
                · intro q inside member
                  simp only [List.any_eq_false] at overlap
                  exact overlap q inside (List.contains_iff_mem.mpr member)
                · intro id inside member
                  simp only [List.any_eq_false] at conflict
                  exact conflict id inside (List.contains_iff_mem.mpr member)

/-! ## Distinct identifiers -/

theorem nodup_of_hasDupNat_go : ∀ (seen xs : List Nat), hasDupNat.go seen xs = false →
    xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen
  | _, [], _ => ⟨List.nodup_nil, by simp⟩
  | seen, x :: rest, free => by
      simp only [hasDupNat.go] at free
      split at free
      · cases free
      · next fresh =>
          obtain ⟨nodup, apart⟩ := nodup_of_hasDupNat_go (x :: seen) rest free
          refine ⟨List.nodup_cons.mpr ⟨fun inside => apart x inside List.mem_cons_self, nodup⟩, ?_⟩
          intro y inside
          rcases List.mem_cons.mp inside with rfl | later
          · simpa using fresh
          · exact fun member => apart y later (List.mem_cons_of_mem _ member)

/-- **No duplicate found means distinct.** -/
theorem nodup_of_hasDupNat {xs : List Nat} (free : hasDupNat xs = false) : xs.Nodup :=
  (nodup_of_hasDupNat_go [] xs free).1

/-! ## No bindings, no values -/

/-- Under no bindings every unknown stands for itself. -/
theorem hoSolutionOfBinds_nil (pairLaws : Bool) (n : Nat) :
    hoSolutionOfBinds pairLaws n [] [] = fun _ => none := by
  funext k
  cases k <;> simp [hoSolutionOfBinds, hoTableSolution, hoPromoted, lookupVar]

/-! ## The identifiers of the made atoms -/

/-- A `mapM` in a state monad whose step keeps the identifier of a made atom keeps the
identifiers. -/
theorem mapM_ids {σs : Type} {h : MakeSpec → StateM σs MakeSpec}
    (keeps : ∀ m st, ((h m).run st).1.id = m.id) :
    ∀ (xs : List MakeSpec) (st : σs), ((xs.mapM h).run st).1.map (·.id) = xs.map (·.id)
  | [], _ => rfl
  | x :: xs, st => by
      simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure]
      show (((h x).run st).1 :: ((xs.mapM h).run ((h x).run st).2).1).map (·.id) = _
      rw [List.map_cons, List.map_cons, keeps x st, mapM_ids keeps xs]

theorem hoWrittenOf_makes
    (r : (List (Nat × Term) × List MakeSpec × List (Term × Term) × List Term × Bool) ×
      (List (Nat × Nat) × Nat)) :
    (hoWrittenOf r).makes = r.1.2.1 := by
  obtain ⟨⟨_, _, _, _, _⟩, _, _⟩ := r
  rfl

/-- **Writing a firing out keeps the identifiers of its made atoms.** -/
theorem hoWriteFinite_makes_ids (evalFuel : Nat) (wantLocals : Bool) (hst : HOState)
    (hf : HOFiring) (s : HOSolved) :
    (hoWriteFinite evalFuel wantLocals hst hf s).makes.map (·.id) = s.omakes.map (·.id) := by
  unfold hoWriteFinite
  rw [hoWrittenOf_makes]
  let settleMake : MakeSpec → StateM (List (Nat × Nat) × Nat) MakeSpec := fun m => do
    pure { m with label := ← hoSettleTerm evalFuel s.finalEnv (decide (m.schemaLocals > 0)) m.label }
  have keeps : ∀ m st, ((settleMake m).run st).1.id = m.id := fun _ _ => rfl
  cases wantLocals <;> exact mapM_ids keeps s.omakes _

/-! ## The identifiers of made atoms, named or automatic -/

/-- The born identifiers at or above `n`, counted with repetition. -/
def bornAbove (born : List OccId) (n : Nat) : Nat := (born.filter fun x => decide (n ≤ x)).length

theorem bornAbove_succ_le (n : Nat) : ∀ born : List OccId, bornAbove born (n + 1) ≤ bornAbove born n
  | [] => Nat.le_refl 0
  | x :: xs => by
      have rest := bornAbove_succ_le n xs
      unfold bornAbove at rest ⊢
      by_cases above : n + 1 ≤ x
      · have also : n ≤ x := by omega
        simp [above, also]
        omega
      · by_cases at_ : n ≤ x
        · simp [above, at_]
          omega
        · simp [above, at_]
          omega

theorem bornAbove_succ_lt {n : Nat} : ∀ {born : List OccId}, n ∈ born →
    bornAbove born (n + 1) < bornAbove born n
  | [], inside => by simp at inside
  | x :: xs, inside => by
      unfold bornAbove
      rcases List.mem_cons.mp inside with rfl | later
      · have rest := bornAbove_succ_le n xs
        unfold bornAbove at rest
        simp
        omega
      · have rest := bornAbove_succ_lt later
        unfold bornAbove at rest
        by_cases above : n + 1 ≤ x
        · have also : n ≤ x := by omega
          simp [above, also]
          omega
        · by_cases at_ : n ≤ x
          · simp [above, at_]
            omega
          · simp [above, at_]
            omega

/-- **A searched identifier is never born**, given at least as many steps as the born identifiers
at or above the start. -/
theorem freshAutoIdAux_not_mem (born : List OccId) :
    ∀ (k n : Nat), bornAbove born n ≤ k → freshAutoIdAux born k n ∉ born
  | 0, n, count => by
      intro inside
      simp only [freshAutoIdAux] at inside
      have positive : 0 < bornAbove born n := by
        unfold bornAbove
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨inside, by simp⟩)
      omega
  | k + 1, n, count => by
      simp only [freshAutoIdAux]
      split
      · next isBorn =>
          apply freshAutoIdAux_not_mem born k (n + 1)
          have := bornAbove_succ_lt (List.contains_iff_mem.mp isBorn)
          omega
      · next notBorn =>
          intro inside
          exact notBorn (List.contains_iff_mem.mpr inside)

theorem freshAutoId_not_mem (born : List OccId) (n : OccId) : freshAutoId born n ∉ born :=
  freshAutoIdAux_not_mem born born.length n (List.length_filter_le _ _)

/-- **The identifiers a firing makes are distinct and were never born**, when its explicit ones are
distinct and never born: an automatic identifier is searched past every identifier born so far and
every explicit one. -/
theorem hoMakeOccs_ids_fresh (explicitIds0 : List OccId) (st : State) :
    ∀ (makes : List MakeSpec) (acc : List OccEntry × List OccId × OccId × List OccId)
      (rest : List OccId),
      rest = makes.filterMap (·.id) → (explicitIds0.Nodup) → (∀ x ∈ rest, x ∈ explicitIds0) →
      rest.Nodup → (∀ x ∈ rest, x ∉ st.born) → (∀ x ∈ st.born, x ∈ acc.2.2.2) →
      acc.2.1.Nodup → (∀ x ∈ acc.2.1, x ∈ acc.2.2.2 ∧ x ∉ st.born ∧ x ∉ rest) →
      ((makes.foldl (hoMakeOccStep explicitIds0) acc).2.1.Nodup ∧
        ∀ x ∈ (makes.foldl (hoMakeOccStep explicitIds0) acc).2.1, x ∉ st.born)
  | [], acc, _, _, _, _, _, _, _, nodup, facts => ⟨nodup, fun x inside => (facts x inside).2.1⟩
  | m :: makes, acc, rest, restIs, explicitNodup, restExplicit, restNodup, restUnborn, bornIn,
      nodup, facts => by
      rw [List.foldl_cons]
      cases known : m.id with
      | some eid =>
          have restCons : rest = eid :: makes.filterMap (·.id) := by
            rw [restIs, List.filterMap_cons, known]
          subst restCons
          obtain ⟨eidFresh, tailNodup⟩ := List.nodup_cons.mp restNodup
          apply hoMakeOccs_ids_fresh explicitIds0 st makes _ (makes.filterMap (·.id)) rfl
            explicitNodup (fun x inside => restExplicit x (List.mem_cons_of_mem _ inside)) tailNodup
            (fun x inside => restUnborn x (List.mem_cons_of_mem _ inside))
          · intro x inside
            simp only [hoMakeOccStep, known]
            exact List.mem_cons_of_mem _ (bornIn x inside)
          · simp only [hoMakeOccStep, known]
            exact List.nodup_cons.mpr ⟨fun inside => (facts eid inside).2.2 List.mem_cons_self, nodup⟩
          · intro x inside
            simp only [hoMakeOccStep, known, List.mem_cons] at inside ⊢
            rcases inside with rfl | earlier
            · exact ⟨Or.inl rfl, restUnborn x List.mem_cons_self, eidFresh⟩
            · obtain ⟨inBorn, unborn, notRest⟩ := facts x earlier
              exact ⟨Or.inr inBorn, unborn, fun later => notRest (List.mem_cons_of_mem _ later)⟩
      | none =>
          have restSame : rest = makes.filterMap (·.id) := by
            rw [restIs, List.filterMap_cons, known]
          subst restSame
          have fresh := freshAutoId_not_mem (explicitIds0 ++ acc.2.2.2) acc.2.2.1
          rw [List.mem_append, not_or] at fresh
          apply hoMakeOccs_ids_fresh explicitIds0 st makes _ (makes.filterMap (·.id)) rfl
            explicitNodup restExplicit restNodup restUnborn
          · intro x inside
            simp only [hoMakeOccStep, known]
            exact List.mem_cons_of_mem _ (bornIn x inside)
          · simp only [hoMakeOccStep, known]
            exact List.nodup_cons.mpr ⟨fun inside => fresh.2 (facts _ inside).1, nodup⟩
          · intro x inside
            simp only [hoMakeOccStep, known, List.mem_cons] at inside ⊢
            rcases inside with rfl | earlier
            · exact ⟨Or.inl rfl, fun born => fresh.2 (bornIn _ born),
                fun inRest => fresh.1 (restExplicit _ inRest)⟩
            · obtain ⟨inBorn, unborn, notRest⟩ := facts x earlier
              exact ⟨Or.inr inBorn, unborn, notRest⟩

/-- The occurrences a firing makes carry the identifiers it reports, and there are as many as its
made atoms. -/
theorem hoMakeOccs_entries (explicitIds0 : List OccId) :
    ∀ (makes : List MakeSpec) (acc : List OccEntry × List OccId × OccId × List OccId),
      acc.1.map (·.id) = acc.2.1 →
      (makes.foldl (hoMakeOccStep explicitIds0) acc).1.map (·.id) =
          (makes.foldl (hoMakeOccStep explicitIds0) acc).2.1 ∧
        (makes.foldl (hoMakeOccStep explicitIds0) acc).2.1.length = acc.2.1.length + makes.length
  | [], _, same => ⟨same, rfl⟩
  | m :: makes, acc, same => by
      rw [List.foldl_cons]
      obtain ⟨ids, counted⟩ := hoMakeOccs_entries explicitIds0 makes (hoMakeOccStep explicitIds0 acc m)
        (by simp only [hoMakeOccStep, List.map_cons, same])
      refine ⟨ids, ?_⟩
      rw [counted]
      simp only [hoMakeOccStep, List.length_cons, List.length_cons]
      omega

/-- The identifiers of the made occurrences depend only on the identifiers the made atoms name. -/
theorem hoMakeOccs_ids_congr (explicitIds0 : List OccId) :
    ∀ (makes makes' : List MakeSpec) (acc : List OccEntry × List OccId × OccId × List OccId),
      makes.map (·.id) = makes'.map (·.id) →
      (makes.foldl (hoMakeOccStep explicitIds0) acc).2 =
        (makes'.foldl (hoMakeOccStep explicitIds0) acc).2
  | [], [], _, _ => rfl
  | [], _ :: _, _, same => by simp at same
  | _ :: _, [], _, same => by simp at same
  | m :: makes, m' :: makes', acc, same => by
      simp only [List.map_cons, List.cons.injEq] at same
      rw [List.foldl_cons, List.foldl_cons]
      have step : (hoMakeOccStep explicitIds0 acc m).2 = (hoMakeOccStep explicitIds0 acc m').2 := by
        simp only [hoMakeOccStep, same.1]
      have rebuilt := hoMakeOccs_ids_congr explicitIds0 makes makes' (hoMakeOccStep explicitIds0 acc m)
        same.2
      rw [rebuilt]
      -- the fold reads the accumulator's entries only to extend them
      suffices tail : ∀ (ms : List MakeSpec) (a b : List OccEntry × List OccId × OccId × List OccId),
          a.2 = b.2 → (ms.foldl (hoMakeOccStep explicitIds0) a).2 =
            (ms.foldl (hoMakeOccStep explicitIds0) b).2 from tail makes' _ _ step
      intro ms
      induction ms with
      | nil => intro a b same'; exact same'
      | cons x xs ih =>
          intro a b same'
          rw [List.foldl_cons, List.foldl_cons]
          apply ih
          obtain ⟨a1, a2⟩ := a
          obtain ⟨b1, b2⟩ := b
          simp only at same'
          subst same'
          rfl

#print axioms freshAutoId_not_mem
#print axioms hoMakeOccs_ids_fresh
#print axioms hoMakeOccs_entries
#print axioms hoMakeOccs_ids_congr
#print axioms openTerm_self
#print axioms openHOCheck_self
#print axioms hoStepSolveFuel_record
#print axioms nodup_of_hasDupNat
#print axioms hoWriteFinite_makes_ids

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification
