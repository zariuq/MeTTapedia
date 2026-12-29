module

public import Mettapedia.Tools.Formats.Lean.ArenaNDJSON
public import Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
public import Mettapedia.Languages.MM0.LeanLogic.ArenaStatement

/-!
# Shared Inductive Admission Pass (`admitInductBlocks5a`)

Shared by both `scripts/arena_statements.lean` (independent public MM0 statement generator)
and `scripts/arena_mm0.lean` (producer, license checker, and replay driver). Imports only
`ArenaNDJSON`, `InductiveAdmission`, and `ArenaStatement` (zero dependency on
`ArenaReconstruct`, `AlphaCompiler`, or MM1 rendering).

Verdict discipline:
- Untrusted source-only elaboration (`elaborateInductBlock5a`) failures map to `.declined` (exit 2).
- `Spec.Check.verdict` `.out` (fuel) and `.no` (refusal) BOTH map to `.declined` (exit 2), because
  `checkDecl` is incomplete.
- Only AFTER `Spec.Check.verdict` returns `.ok ()` (verifying `v.WF`) does a disagreement in
  `exportMatchesVInduct b v` emit `.rejected` (exit 1) with `exportMismatchReason`.
- Duplicate inductive block primary names also emit `.rejected` (exit 1).

`admitInductBlocks5a_allAdmitted` proves that any export accepted by `admitInductBlocks5a`
satisfies `InductiveAdmission.AllInductsAdmitted (blockMapOfList blocks) fuel decls`, matching
the exact premise of `LeanAlphaConservativity.shipped_mmb_replay_decl_history_isErasure`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit

open Lean4Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Languages.Lean
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement

/-- Outcome error for inductive admission, separating justified refutations (`.rejected`, exit 1)
from incomplete-checker / out-of-scope refusals (`.declined`, exit 2). -/
inductive InductAdmitError where
  | declined (reason : String)
  | rejected (reason : String)
deriving Repr

/-- Convert an admitted block association list into a `BlockMap`. -/
def blockMapOfList (blocks : List (Lean.Name × VInductDecl)) : BlockMap :=
  fun nm => (blocks.find? fun p => p.1 == nm).map Prod.snd

/-- Runtime decidable closedness check for an `AdmittedEntry`, used to construct
`AdmittedEntryClosed` evidence for admitted inductive blocks. -/
def checkAdmittedEntryClosed (e : AdmittedEntry) : Bool :=
  e.consts.all (fun p => closedN 0 p.2.type) &&
    e.defEqs.all (fun df => closedN 0 df.lhs && closedN 0 df.rhs && closedN 0 df.type)

theorem checkAdmittedEntryClosed_sound {e : AdmittedEntry}
    (h : checkAdmittedEntryClosed e = true) :
    (∀ p ∈ e.consts, p.2.type.ClosedN 0) ∧
    (∀ df ∈ e.defEqs, df.lhs.ClosedN 0 ∧ df.rhs.ClosedN 0 ∧ df.type.ClosedN 0) := by
  simp only [checkAdmittedEntryClosed, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨?_, ?_⟩
  · intro p hp
    exact (closedN_iff 0 p.2.type).mp (h.1 p hp)
  · intro df hdf
    obtain ⟨⟨h1, h2⟩, h3⟩ := h.2 df hdf
    exact ⟨(closedN_iff 0 df.lhs).mp h1, (closedN_iff 0 df.rhs).mp h2, (closedN_iff 0 df.type).mp h3⟩

/-- Thread safe-core Spec state `(rcis, eqL, quotInit)` and admitted inductive blocks across `rest`. -/
def admitInductBlocks5aAux (fuel : Nat)
    (rcis : List Spec.ConstInfo) (eqL : List Spec.Equation) (quotInit : Bool)
    (blocks : List (Lean.Name × VInductDecl)) :
    List ArenaDecl → Except InductAdmitError (List (Lean.Name × VInductDecl))
  | [] => .ok blocks
  | .thm t :: rest =>
    let ci : Spec.ConstInfo :=
      .opaqueInfo t.name t.levelParams.length (Spec.ofV t.type) (Spec.ofV t.value) false
    admitInductBlocks5aAux fuel (ci :: rcis) eqL quotInit blocks rest
  | .defn d :: rest =>
    let ci : Spec.ConstInfo :=
      if d.isOpaque then
        .opaqueInfo d.name d.levelParams.length (Spec.ofV d.type) (Spec.ofV d.value) false
      else
        .defnInfo d.name d.levelParams.length (Spec.ofV d.type) (Spec.ofV d.value) .safe
    admitInductBlocks5aAux fuel (ci :: rcis) eqL quotInit blocks rest
  | .axm a :: rest =>
    let ci : Spec.ConstInfo :=
      .axiomInfo a.name a.levelParams.length (Spec.ofV a.type) false
    admitInductBlocks5aAux fuel (ci :: rcis) eqL quotInit blocks rest
  | .induct b :: rest =>
    if blocks.any (fun p => Spec.nameEqB p.1 b.primaryName) then
      .error (.rejected s!"duplicate inductive block '{b.primaryName}'")
    else
      match elaborateInductBlock5a (Spec.Check.envOf rcis quotInit) eqL fuel b.source with
      | .declined reason => .error (.declined reason)
      | .ok v =>
        if !Spec.Block.parametersB (.ofV v) then
          .error (.rejected s!"the type of '{b.primaryName}' is not written with its parameters")
        else match Spec.Check.verdict false .semEqZero arenaAxiomPolicy
            (Spec.Check.envOf rcis quotInit) eqL [] fuel (.inductDecl false (.ofV v)) with
        | .out => .error (.declined s!"inductive admission fuel exhausted on '{b.primaryName}'")
        | .no =>
          .error (.declined s!"inductive admission checker refused '{b.primaryName}' (incomplete checker verdict = DECLINE)")
        | .ok () =>
          if !exportMatchesVInduct b v then
            let msg := (exportMismatchReason b v).getD
              s!"exported inductive block '{b.primaryName}' disagrees with recomputed Block.blockInfos"
            .error (.rejected msg)
          else
            let rcis' := (Spec.Block.blockInfos (.ofV v) false).reverse ++ rcis
            let eqL' := eqL ++ Spec.Block.blockEqns (.ofV v) false
            admitInductBlocks5aAux fuel rcis' eqL' quotInit (blocks ++ [(b.primaryName, v)]) rest
  | .quot q :: rest =>
    let E := Spec.Check.envOf rcis quotInit
    if !exportMatchesQuot q then
      .error (.rejected "exported quotient declaration disagrees with canonical Spec.quotInfos")
    else if quotInit then
      .error (.rejected "duplicate quotient declaration")
    else if Spec.quotInfos.any fun ci => (E.lookup ci.name).isSome then
      .error (.rejected "quotient constant name already declared")
    else if (E.lookup Spec.eqName).isNone then
      .error (.declined "Eq not admitted yet before quotient declaration")
    else if !Spec.Check.eqInstalledB E then
      .error (.rejected "Eq is not the standard inductive type required by quotient declaration")
    else
      match Spec.Check.verdict false .semEqZero arenaAxiomPolicy E eqL [] fuel .quotDecl with
      | .out => .error (.declined "quotient admission fuel exhausted")
      | .no => .error (.declined "quotient admission checker refused declaration")
      | .ok () =>
        let rcis' := Spec.quotInfos.reverse ++ rcis
        let eqL' := eqL ++ [Spec.quotEqn]
        admitInductBlocks5aAux fuel rcis' eqL' true blocks rest

/-- Admit all inductive and quotient blocks in `decls`, returning the verified
`(primaryName, VInductDecl)` association list. -/
def admitInductBlocks5a (decls : List ArenaDecl) (fuel : Nat := 256) :
    Except InductAdmitError (List (Lean.Name × VInductDecl)) :=
  admitInductBlocks5aAux fuel [] [] false [] decls

private theorem admitInductBlocks5aAux_extends {fuel : Nat}
    {rcis : List Spec.ConstInfo} {eqL : List Spec.Equation} {quotInit : Bool}
    {blocks finalBlocks : List (Lean.Name × VInductDecl)} {rest : List ArenaDecl}
    (hok : admitInductBlocks5aAux fuel rcis eqL quotInit blocks rest = .ok finalBlocks) :
    ∃ more, finalBlocks = blocks ++ more := by
  induction rest generalizing rcis eqL quotInit blocks with
  | nil =>
    simp only [admitInductBlocks5aAux, Except.ok.injEq] at hok
    exact ⟨[], by simpa using hok.symm⟩
  | cons d rest ih =>
    cases d with
    | thm t => exact ih hok
    | defn dfn => exact ih hok
    | axm a => exact ih hok
    | induct b =>
      unfold admitInductBlocks5aAux at hok
      split at hok
      · cases hok
      · cases helab : elaborateInductBlock5a (Spec.Check.envOf rcis quotInit) eqL fuel b.source with
        | declined _ => simp [helab] at hok
        | ok v =>
          simp only [helab] at hok
          split at hok
          · cases hok
          cases hv : Spec.Check.verdict false .semEqZero arenaAxiomPolicy
              (Spec.Check.envOf rcis quotInit) eqL [] fuel (.inductDecl false (.ofV v)) with
          | out => simp [hv] at hok
          | no => simp [hv] at hok
          | ok u =>
            cases u
            simp only [hv] at hok
            split at hok
            · cases hok
            · obtain ⟨more, hmore⟩ := ih hok
              exact ⟨(b.primaryName, v) :: more, by simpa [List.append_assoc] using hmore⟩
    | quot q =>
      unfold admitInductBlocks5aAux at hok
      dsimp only at hok
      split at hok
      · cases hok
      split at hok
      · cases hok
      split at hok
      · cases hok
      split at hok
      · cases hok
      split at hok
      · cases hok
      cases hv : Spec.Check.verdict false .semEqZero arenaAxiomPolicy
          (Spec.Check.envOf rcis quotInit) eqL [] fuel .quotDecl with
      | out => simp [hv] at hok
      | no => simp [hv] at hok
      | ok u =>
        cases u
        simp only [hv] at hok
        exact ih hok

private theorem blockMapOfList_mem_nodup {blocks more : List (Lean.Name × VInductDecl)}
    {nm : Lean.Name} {v : VInductDecl}
    (hnd : (blocks.map Prod.fst).Nodup)
    (hmem : (nm, v) ∈ blocks) :
    blockMapOfList (blocks ++ more) nm = some v := by
  unfold blockMapOfList
  have hfind : blocks.find? (fun p => p.1 == nm) = some (nm, v) := by
    induction blocks with
    | nil => cases hmem
    | cons p rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp
      · have hne : p.1 ≠ nm := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(nm, v), htl, rfl⟩)
        have hbeq : (p.1 == nm) = false := beq_false_of_ne hne
        simp [hbeq, ih hnd.2 htl]
  rw [List.find?_append, hfind]
  rfl

private theorem verdict_ok_implies_checkDecl_true
    {E : Spec.Env} {eqL : List Spec.Equation} {fuel : Nat} {d : Spec.Check.Decl}
    (h : Spec.Check.verdict false .semEqZero arenaAxiomPolicy E eqL [] fuel d = .ok ()) :
    Spec.Check.checkDecl false .semEqZero arenaAxiomPolicy E eqL [] fuel d = true := by
  unfold Spec.Check.verdict at h
  by_cases hc : Spec.Check.checkDecl false .semEqZero arenaAxiomPolicy E eqL [] fuel d = true
  · exact hc
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h

private theorem admitInductBlocks5aAux_allAdmitted {fuel : Nat}
    {earlier rest : List ArenaDecl}
    {rcis : List Spec.ConstInfo} {eqL : List Spec.Equation} {quotInit : Bool}
    {blocks finalBlocks : List (Lean.Name × VInductDecl)}
    (hnd : (blocks.map Prod.fst).Nodup)
    (hPreSpec : ∀ more, specStateOfDecls (blockMapOfList (blocks ++ more)) earlier = some (rcis, eqL, quotInit))
    (hPreAdm : ∀ more, AllInductsAdmitted (blockMapOfList (blocks ++ more)) fuel earlier)
    (hok : admitInductBlocks5aAux fuel rcis eqL quotInit blocks rest = .ok finalBlocks) :
    AllInductsAdmitted (blockMapOfList finalBlocks) fuel (earlier ++ rest) := by
  induction rest generalizing earlier rcis eqL quotInit blocks with
  | nil =>
    simp only [admitInductBlocks5aAux, Except.ok.injEq] at hok
    subst finalBlocks
    simpa using hPreAdm []
  | cons d rest ih =>
    have hsplitEq : earlier ++ d :: rest = (earlier ++ [d]) ++ rest := by
      simp [List.append_assoc]
    rw [hsplitEq]
    cases d with
    | thm t =>
      refine ih (earlier := earlier ++ [.thm t]) hnd ?_ ?_ hok
      · intro more
        rw [specStateOfDecls_append_singleton, hPreSpec more]
        simp [specInfosOfDecl, specEqnsOfDecl, ArenaDecl.isQuot]
      · intro more
        refine ⟨?_, ?_⟩
        · intro e b l hsp
          cases l using List.reverseRecOn with
          | nil =>
            have h1 := congrArg List.getLast? hsp
            simp at h1
          | append_singleton l' x =>
            have h1 : earlier ++ [.thm t] = (e ++ .induct b :: l') ++ [x] := by
              simpa [List.append_assoc] using hsp
            have hEqPre : earlier = e ++ .induct b :: l' := List.append_inj_left' h1 rfl
            exact (hPreAdm more).1 e b l' hEqPre
        · intro e q l hsp
          cases l using List.reverseRecOn with
          | nil =>
            have h1 := congrArg List.getLast? hsp
            simp at h1
          | append_singleton l' x =>
            have h1 : earlier ++ [.thm t] = (e ++ .quot q :: l') ++ [x] := by
              simpa [List.append_assoc] using hsp
            have hEqPre : earlier = e ++ .quot q :: l' := List.append_inj_left' h1 rfl
            exact (hPreAdm more).2 e q l' hEqPre
    | defn dfn =>
      refine ih (earlier := earlier ++ [.defn dfn]) hnd ?_ ?_ hok
      · intro more
        rw [specStateOfDecls_append_singleton, hPreSpec more]
        simp [specInfosOfDecl, specEqnsOfDecl, ArenaDecl.isQuot]
      · intro more
        refine ⟨?_, ?_⟩
        · intro e b l hsp
          cases l using List.reverseRecOn with
          | nil =>
            have h1 := congrArg List.getLast? hsp
            simp at h1
          | append_singleton l' x =>
            have h1 : earlier ++ [.defn dfn] = (e ++ .induct b :: l') ++ [x] := by
              simpa [List.append_assoc] using hsp
            have hEqPre : earlier = e ++ .induct b :: l' := List.append_inj_left' h1 rfl
            exact (hPreAdm more).1 e b l' hEqPre
        · intro e q l hsp
          cases l using List.reverseRecOn with
          | nil =>
            have h1 := congrArg List.getLast? hsp
            simp at h1
          | append_singleton l' x =>
            have h1 : earlier ++ [.defn dfn] = (e ++ .quot q :: l') ++ [x] := by
              simpa [List.append_assoc] using hsp
            have hEqPre : earlier = e ++ .quot q :: l' := List.append_inj_left' h1 rfl
            exact (hPreAdm more).2 e q l' hEqPre
    | axm a =>
      refine ih (earlier := earlier ++ [.axm a]) hnd ?_ ?_ hok
      · intro more
        rw [specStateOfDecls_append_singleton, hPreSpec more]
        simp [specInfosOfDecl, specEqnsOfDecl, ArenaDecl.isQuot]
      · intro more
        refine ⟨?_, ?_⟩
        · intro e b l hsp
          cases l using List.reverseRecOn with
          | nil =>
            have h1 := congrArg List.getLast? hsp
            simp at h1
          | append_singleton l' x =>
            have h1 : earlier ++ [.axm a] = (e ++ .induct b :: l') ++ [x] := by
              simpa [List.append_assoc] using hsp
            have hEqPre : earlier = e ++ .induct b :: l' := List.append_inj_left' h1 rfl
            exact (hPreAdm more).1 e b l' hEqPre
        · intro e q l hsp
          cases l using List.reverseRecOn with
          | nil =>
            have h1 := congrArg List.getLast? hsp
            simp at h1
          | append_singleton l' x =>
            have h1 : earlier ++ [.axm a] = (e ++ .quot q :: l') ++ [x] := by
              simpa [List.append_assoc] using hsp
            have hEqPre : earlier = e ++ .quot q :: l' := List.append_inj_left' h1 rfl
            exact (hPreAdm more).2 e q l' hEqPre
    | induct b =>
      unfold admitInductBlocks5aAux at hok
      split at hok
      · cases hok
      · rename_i hnotDup
        cases helab : elaborateInductBlock5a (Spec.Check.envOf rcis quotInit) eqL fuel b.source with
        | declined _ => simp [helab] at hok
        | ok v =>
          simp only [helab] at hok
          split at hok
          · cases hok
          rename_i shown
          have written : Spec.Block.parametersB (.ofV v) = true := by simpa using shown
          cases hv : Spec.Check.verdict false .semEqZero arenaAxiomPolicy
              (Spec.Check.envOf rcis quotInit) eqL [] fuel (.inductDecl false (.ofV v)) with
          | out => simp [hv] at hok
          | no => simp [hv] at hok
          | ok u =>
            cases u
            simp only [hv] at hok
            split at hok
            · cases hok
            · rename_i hmatchNeg
              have hmatch : exportMatchesVInduct b v = true := by
                cases hm : exportMatchesVInduct b v with
                | true => rfl
                | false => simp [hm] at hmatchNeg
              have hfresh : b.primaryName ∉ blocks.map Prod.fst := by
                intro hmem
                obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp hmem
                exact hnotDup (List.any_eq_true.mpr ⟨p, hpMem, Spec.nameEqB_iff.mpr hpEq⟩)
              have hnd' : ((blocks ++ [(b.primaryName, v)]).map Prod.fst).Nodup := by
                rw [List.map_append, List.map_singleton, List.nodup_append]
                exact ⟨hnd, List.nodup_singleton _, fun a ha _ hb hEq => by
                  rw [List.mem_singleton] at hb; subst hb; dsimp only at hEq; exact hfresh (hEq ▸ ha)⟩
              have hchkTrue := verdict_ok_implies_checkDecl_true hv
              refine ih (earlier := earlier ++ [.induct b]) hnd' ?_ ?_ hok
              · intro more
                have hSpecPre : specStateOfDecls
                    (blockMapOfList ((blocks ++ [(b.primaryName, v)]) ++ more)) earlier =
                    some (rcis, eqL, quotInit) := by
                  rw [List.append_assoc]
                  exact hPreSpec ((b.primaryName, v) :: more)
                have hbv : blockMapOfList ((blocks ++ [(b.primaryName, v)]) ++ more) b.primaryName = some v :=
                  blockMapOfList_mem_nodup hnd' (List.mem_append_right _ List.mem_cons_self)
                rw [specStateOfDecls_append_singleton, hSpecPre]
                simp only [specInfosOfDecl, specEqnsOfDecl, hbv, ArenaDecl.isQuot, Bool.or_false,
                  Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
              · intro more
                refine ⟨?_, ?_⟩
                · intro e b' l hsp
                  cases l using List.reverseRecOn with
                  | nil =>
                    have h1 : earlier ++ [.induct b] = e ++ [.induct b'] := by simpa using hsp
                    have hEqE : earlier = e := List.append_inj_left' h1 rfl
                    have hEqB : [ArenaDecl.induct b] = [ArenaDecl.induct b'] := List.append_inj_right' h1 rfl
                    cases hEqB
                    subst hEqE
                    have hbv : blockMapOfList ((blocks ++ [(b.primaryName, v)]) ++ more) b.primaryName = some v :=
                      blockMapOfList_mem_nodup hnd' (List.mem_append_right _ List.mem_cons_self)
                    refine ⟨v, hbv, hmatch, ?_⟩
                    unfold checkInductStep
                    have hSpecPre : specStateOfDecls
                        (blockMapOfList ((blocks ++ [(b.primaryName, v)]) ++ more)) earlier =
                        some (rcis, eqL, quotInit) := by
                      rw [List.append_assoc]
                      exact hPreSpec ((b.primaryName, v) :: more)
                    rw [hSpecPre]
                    exact Bool.and_eq_true_iff.mpr ⟨hchkTrue, written⟩
                  | append_singleton l' x =>
                    have h1 : earlier ++ [.induct b] = (e ++ .induct b' :: l') ++ [x] := by
                      simpa [List.append_assoc] using hsp
                    have hEqPre : earlier = e ++ .induct b' :: l' := List.append_inj_left' h1 rfl
                    rw [List.append_assoc]
                    exact (hPreAdm ((b.primaryName, v) :: more)).1 e b' l' hEqPre
                · intro e q l hsp
                  cases l using List.reverseRecOn with
                  | nil =>
                    have h1 := congrArg List.getLast? hsp
                    simp at h1
                  | append_singleton l' x =>
                    have h1 : earlier ++ [.induct b] = (e ++ .quot q :: l') ++ [x] := by
                      simpa [List.append_assoc] using hsp
                    have hEqPre : earlier = e ++ .quot q :: l' := List.append_inj_left' h1 rfl
                    rw [List.append_assoc]
                    exact (hPreAdm ((b.primaryName, v) :: more)).2 e q l' hEqPre
    | quot q =>
      unfold admitInductBlocks5aAux at hok
      dsimp only at hok
      split at hok
      · cases hok
      rename_i hmatchNeg
      split at hok
      · cases hok
      split at hok
      · cases hok
      split at hok
      · cases hok
      split at hok
      · cases hok
      cases hv : Spec.Check.verdict false .semEqZero arenaAxiomPolicy
          (Spec.Check.envOf rcis quotInit) eqL [] fuel .quotDecl with
      | out => simp [hv] at hok
      | no => simp [hv] at hok
      | ok u =>
        cases u
        simp only [hv] at hok
        have hmatch : exportMatchesQuot q = true := by
          cases hm : exportMatchesQuot q with
          | true => rfl
          | false => simp [hm] at hmatchNeg
        have hchkTrue := verdict_ok_implies_checkDecl_true hv
        refine ih (earlier := earlier ++ [.quot q]) hnd ?_ ?_ hok
        · intro more
          rw [specStateOfDecls_append_singleton, hPreSpec more]
          simp [specInfosOfDecl, specEqnsOfDecl, ArenaDecl.isQuot]
        · intro more
          refine ⟨?_, ?_⟩
          · intro e b l hsp
            cases l using List.reverseRecOn with
            | nil =>
              have h1 := congrArg List.getLast? hsp
              simp at h1
            | append_singleton l' x =>
              have h1 : earlier ++ [.quot q] = (e ++ .induct b :: l') ++ [x] := by
                simpa [List.append_assoc] using hsp
              have hEqPre : earlier = e ++ .induct b :: l' := List.append_inj_left' h1 rfl
              exact (hPreAdm more).1 e b l' hEqPre
          · intro e q' l hsp
            cases l using List.reverseRecOn with
            | nil =>
              have h1 : earlier ++ [.quot q] = e ++ [.quot q'] := by simpa using hsp
              have hEqE : earlier = e := List.append_inj_left' h1 rfl
              have hEqQ : [ArenaDecl.quot q] = [ArenaDecl.quot q'] := List.append_inj_right' h1 rfl
              cases hEqQ
              subst hEqE
              refine ⟨hmatch, ?_⟩
              unfold checkQuotStep
              rw [hPreSpec more]
              exact hchkTrue
            | append_singleton l' x =>
              have h1 : earlier ++ [.quot q] = (e ++ .quot q' :: l') ++ [x] := by
                simpa [List.append_assoc] using hsp
              have hEqPre : earlier = e ++ .quot q' :: l' := List.append_inj_left' h1 rfl
              exact (hPreAdm more).2 e q' l' hEqPre

/-- **Soundness of `admitInductBlocks5a`**: any export admitted by `admitInductBlocks5a`
satisfies `InductiveAdmission.AllInductsAdmitted (blockMapOfList blocks) fuel decls`. -/
theorem admitInductBlocks5a_allAdmitted {decls : List ArenaDecl} {fuel : Nat}
    {blocks : List (Lean.Name × VInductDecl)}
    (hok : admitInductBlocks5a decls fuel = .ok blocks) :
    AllInductsAdmitted (blockMapOfList blocks) fuel decls :=
  admitInductBlocks5aAux_allAdmitted (earlier := []) (blocks := []) .nil
    (fun _ => rfl)
    (fun _ => ⟨(fun e _ _ h => by cases e <;> cases h), (fun e _ _ h => by cases e <;> cases h)⟩) hok

#print axioms checkAdmittedEntryClosed_sound
#print axioms admitInductBlocks5a_allAdmitted

/-! ## End-to-end `admitInductBlocks5a` regression controls for masked family occurrences -/

section MaskedWrapAdmissionControls

open InductiveAdmission.MaskedWrapControls

/-- Positive control: `admitInductBlocks5a` accepts `Nat`, `discardType`, and `MaskedWrap`,
yielding verified `AllInductsAdmitted` evidence via `admitInductBlocks5a_allAdmitted`. -/
theorem pos_admitInductBlocks5a_maskedWrap :
    admitInductBlocks5a [.induct natBlock, .defn discardDefn, .induct maskedBlock] 32 =
      .ok [(`Nat, natDecl), (maskedWrapName, maskedExpectedV)] :=
  rfl

theorem pos_maskedWrap_allInductsAdmitted :
    AllInductsAdmitted (blockMapOfList [(`Nat, natDecl), (maskedWrapName, maskedExpectedV)]) 32
      [.induct natBlock, .defn discardDefn, .induct maskedBlock] :=
  admitInductBlocks5a_allAdmitted pos_admitInductBlocks5a_maskedWrap

/-- Negative control: tampered `isRec := false` on `MaskedWrap` is `.rejected`. -/
theorem neg_admitInductBlocks5a_maskedWrap_tampered_isRec :
    (match admitInductBlocks5a [.induct natBlock, .defn discardDefn, .induct maskedBlockTamperedIsRec] 32 with
     | .error (.rejected _) => true
     | _ => false) = true :=
  rfl

/-- Negative control: tampered recursor binding reduced `Nat` instead of `discardType MaskedWrap`
is `.rejected`. -/
theorem neg_admitInductBlocks5a_maskedWrap_tampered_rec :
    (match admitInductBlocks5a [.induct natBlock, .defn discardDefn, .induct maskedBlockTamperedRec] 32 with
     | .error (.rejected _) => true
     | _ => false) = true :=
  rfl

/-- Negative control: direct non-strictly-positive `BadNeg` is `.declined`. -/
theorem neg_admitInductBlocks5a_badNeg :
    (match admitInductBlocks5a [.induct natBlock, .induct badNegBlock] 32 with
     | .error (.declined _) => true
     | _ => false) = true :=
  rfl

/-- Negative control: definition-masked non-strictly-positive `BadNeg` is `.declined`. -/
theorem neg_admitInductBlocks5a_maskedBadNeg :
    (match admitInductBlocks5a [.induct natBlock, .defn idTyDefn, .induct maskedBadNegBlock] 32 with
     | .error (.declined _) => true
     | _ => false) = true :=
  rfl

#print axioms pos_admitInductBlocks5a_maskedWrap
#print axioms pos_maskedWrap_allInductsAdmitted
#print axioms neg_admitInductBlocks5a_maskedWrap_tampered_isRec
#print axioms neg_admitInductBlocks5a_maskedWrap_tampered_rec
#print axioms neg_admitInductBlocks5a_badNeg
#print axioms neg_admitInductBlocks5a_maskedBadNeg

end MaskedWrapAdmissionControls

end Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
