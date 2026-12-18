module

public import Lean4Lean.Theory.Typing.Env
public import Mettapedia.Languages.MM0.Formats.MMB.ProofEncodingCorrectness
public import Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct

/-!
# Replay of public MM0 equalities in a Lean export

The preceding declarations determine the world. The exported equality
for each declaration is proved over the same fixed MM0 library. Its
hypotheses refer only to constants from that precise preceding history.

This is a theorem about replay of typed equalities. Declaring a theorem
also requires that its type is a proposition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ArenaReplay

open Lean4Lean Kernel
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.LeanLogic
open SpecTables AlphaSoundness ApartEncoding ArenaStatement ArenaReconstruct WorldHypBridge
open Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence (WorldHypReady)

def history (ds : List ArenaTheorem) : List (Lean.Name × VConstant) :=
  ds.map fun d => (d.name, d.constantInfo)

private theorem next_statement {hist : List (Lean.Name × VConstant)} {seen : List String}
    {d : ArenaTheorem} {ds : List ArenaTheorem} {ss : List PublicStatement}
    (ok : buildStatementsAux hist seen (d :: ds) = .ok ss) :
    ∃ s rest, ss = s :: rest ∧ mkPublicStatement hist d = .ok s ∧
      mm0Label d.name = .ok s.label ∧ s.label ∉ seen ∧ s.formationLabel ∉ seen ∧
      buildStatementsAux (hist ++ [(d.name,d.constantInfo)])
        (s.formationLabel :: s.label :: seen) ds = .ok rest := by
  unfold buildStatementsAux at ok
  cases h : mkPublicStatement hist d with
  | error e => simp [h] at ok
  | ok s =>
    simp only [h] at ok
    split at ok
    · cases ok
    · rename_i fresh
      cases ht : buildStatementsAux (hist ++ [(d.name,d.constantInfo)])
          (s.formationLabel :: s.label :: seen) ds with
      | error e => simp [ht] at ok
      | ok rest =>
        simp only [ht, Except.ok.injEq] at ok
        have hnot : s.label ∉ seen ∧ s.formationLabel ∉ seen := by
          simpa [Bool.or_eq_true] using fresh
        refine ⟨s, rest, ok.symm, rfl, ?_, hnot.1, hnot.2, ht⟩
        unfold mkPublicStatement at h
        split at h
        · cases h
        · cases h; assumption

/-- Distinct labels imply distinct constant names, even though the label
printer itself can have collisions. -/
theorem names_nodup {hist : List (Lean.Name × VConstant)} {seen : List String}
    {ds : List ArenaTheorem} {ss : List PublicStatement}
    (ok : buildStatementsAux hist seen ds = .ok ss) :
    (ds.map (·.name)).Nodup ∧
      ∀ d ∈ ds, ∀ label ∈ seen, mm0Label d.name ≠ .ok label := by
  induction ds generalizing hist seen ss with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨s,rest,_,_,name,fresh,_,tail⟩ := next_statement ok
    obtain ⟨distinct, unused⟩ := ih tail
    constructor
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_,distinct⟩
      intro dup
      obtain ⟨e,he,eq⟩ := List.mem_map.mp dup
      exact unused e he _ (List.mem_cons_of_mem _ List.mem_cons_self) (by rw [eq,name])
    · intro e he l hl h
      rcases List.mem_cons.mp he with rfl | later
      · rw [name] at h
        cases h
        exact fresh hl
      · exact unused _ later l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl)) h

/-- Selecting a statement by a split of the source list recovers the
exact history used by the independent generator. -/
theorem statement_at {hist : List (Lean.Name × VConstant)} {seen : List String}
    {earlier later : List ArenaTheorem} {d : ArenaTheorem} {ss : List PublicStatement}
    (ok : buildStatementsAux hist seen (earlier ++ d :: later) = .ok ss) :
    ∃ s ∈ ss, mkPublicStatement (hist ++ history earlier) d = .ok s := by
  induction earlier generalizing hist seen ss with
  | nil =>
    obtain ⟨s,rest,rfl,head,_⟩ := next_statement ok
    exact ⟨s, List.mem_cons_self, by simpa [history] using head⟩
  | cons a xs ih =>
    obtain ⟨s,rest,rfl,_,_,_,_,tail⟩ := next_statement ok
    obtain ⟨t,mt,ht⟩ := ih tail
    exact ⟨t, List.mem_cons_of_mem _ mt, by simpa [history] using ht⟩

private theorem lookup {hist : List (Lean.Name × VConstant)}
    (distinct : (hist.map Prod.fst).Nodup) {c : Lean.Name} {ci : VConstant}
    (mem : (c,ci) ∈ hist) : (envOfHistory hist).constants c = some ci := by
  change (hist.find? (fun p => p.1 == c)).map Prod.snd = some ci
  induction hist with
  | nil => cases mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    rw [List.map_cons, List.nodup_cons] at distinct
    have ne : a.1 ≠ c := fun eq =>
      distinct.1 (List.mem_map.mpr ⟨(c,ci), later, eq.symm⟩)
    simpa [ne] using ih distinct.2 later

theorem licensed {earlier : List ArenaTheorem} {d : ArenaTheorem}
    (distinct : (earlier.map (·.name)).Nodup) :
    LicensedApart (envOfHistory (history earlier))
      ((citedAdmitted (history earlier) d).map (fun (c,ci) => worldHas c ci)) := by
  intro f hf
  obtain ⟨⟨c,ci⟩, hc,rfl⟩ := List.mem_map.mp hf
  exact Or.inl ⟨c,ci,lookup (by simpa [history, Function.comp_def] using distinct)
    (citedAdmitted_mem hc), worldHas_eq_declarationApart _ _⟩

theorem licensed_type {earlier : List ArenaTheorem} {d : ArenaTheorem}
    (distinct : (earlier.map (·.name)).Nodup) :
    LicensedApart (envOfHistory (history earlier))
      ((citedTypeAdmitted (history earlier) d).map (fun (c,ci) => worldHas c ci)) := by
  intro f hf
  obtain ⟨⟨c,ci⟩, hc, rfl⟩ := List.mem_map.mp hf
  exact Or.inl ⟨c, ci, lookup (by simpa [history, Function.comp_def] using distinct)
    (citedTypeAdmitted_mem hc), worldHas_eq_declarationApart _ _⟩

/-- Replay of both the formation claim (`d.type : Prop`) and the value claim
(`d.value : d.type`) at an arbitrary position in source order from `publicTheoremDecls`. -/
theorem replay_at_with_formation {earlier later : List ArenaTheorem} {d : ArenaTheorem}
    {ss : List PublicStatement} {file : ByteArray} {result : Tables × List Decode.DecodedStatement}
    (built : buildStatements (earlier ++ d :: later) = .ok ss)
    (checked : ProofEncoding.readExport? leanAlphaTheory allRuleNames.size file
      (publicTheoremDecls ss) = some result) :
    let prior := history earlier
    let formCited := citedTypeAdmitted prior d
    let formFacts := formCited.map fun (c,ci) => worldHas c ci
    let kForm := statementFormationBound formCited d
    let cited := citedAdmitted prior d
    let facts := cited.map fun (c,ci) => worldHas c ci
    let k := statementBound cited d
    LeanCore.EnvClosed (envOfHistory prior) ∧
    LicensedApart (envOfHistory prior) formFacts ∧
    (∀ f ∈ formFacts, WorldHypReady (pubCtx kForm) f) ∧
    binderCount d.type ≤ kForm ∧
    (∃ dsForm : List Nat, (∀ s ∈ dsForm, GSLTCompleteness.DummyAllowedVal leanAlphaTheory s) ∧
      Kernel.Derives leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx kForm ++ dsForm.map Binder.bound)
        formFacts (statementFormation d)) ∧
    LicensedApart (envOfHistory prior) facts ∧
    (∀ f ∈ facts, WorldHypReady (pubCtx k) f) ∧
    binderCount d.value ≤ k ∧ binderCount d.type ≤ k ∧
    ∃ ds : List Nat, (∀ s ∈ ds, GSLTCompleteness.DummyAllowedVal leanAlphaTheory s) ∧
      Kernel.Derives leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx k ++ ds.map Binder.bound)
        facts (statementConclusion d) := by
  obtain ⟨s, mem, made⟩ := statement_at (earlier := earlier) (d := d) (later := later)
    (hist := []) (seen := []) built
  have nd := (names_nodup (hist := []) (seen := []) (ds := earlier ++ d :: later) built).1
  rw [List.map_append, List.nodup_append] at nd
  have formReady := buildStatements_formation_worldHypReady built s mem
  have formBound := ((buildStatements_formation_spec built) s mem).2.2.1
  have ready := buildStatements_worldHypReady built s mem
  have bound := ((buildStatements_spec built).2 s mem).2.2.1
  have hmemForm : (⟨pubCtx s.formationBound, s.formationFacts, s.formationConclusion⟩ : TheoremDecl) ∈
      publicTheoremDecls ss :=
    List.mem_flatMap.mpr ⟨s, mem, List.mem_cons_self⟩
  have hmemVal : (⟨pubCtx s.bound, s.facts, s.conclusion⟩ : TheoremDecl) ∈
      publicTheoremDecls ss :=
    List.mem_flatMap.mpr ⟨s, mem, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have proofForm := ProofEncoding.readExport_derives_with_sorts checked hmemForm
  have proofVal := ProofEncoding.readExport_derives_with_sorts checked hmemVal
  rw [List.nil_append] at made
  unfold mkPublicStatement at made
  split at made
  · cases made
  · cases made
    refine ⟨envClosed_of_history ?_, licensed_type nd.1, formReady, formBound, proofForm,
      licensed nd.1, ready, Nat.le_trans (Nat.le_max_left _ _) bound,
      Nat.le_trans (Nat.le_max_right _ _) bound, proofVal⟩
    intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    exact e.typeClosed


/-- Replay at an arbitrary position in source order. The library used
by the proof is independent of that position. The world used by its
hypotheses depends only on the preceding declarations. -/
theorem replay_at_with_sorts {earlier later : List ArenaTheorem} {d : ArenaTheorem}
    {ss : List PublicStatement} {file : ByteArray} {result : Tables × List Decode.DecodedStatement}
    (built : buildStatements (earlier ++ d :: later) = .ok ss)
    (checked : ProofEncoding.readExport? leanAlphaTheory allRuleNames.size file
      (ss.map fun s => ⟨pubCtx s.bound, s.facts, s.conclusion⟩) = some result) :
    let prior := history earlier
    let cited := citedAdmitted prior d
    let facts := cited.map fun (c,ci) => worldHas c ci
    let k := statementBound cited d
    LeanCore.EnvClosed (envOfHistory prior) ∧
    LicensedApart (envOfHistory prior) facts ∧
    (∀ f ∈ facts, WorldHypReady (pubCtx k) f) ∧
    binderCount d.value ≤ k ∧ binderCount d.type ≤ k ∧
    ∃ ds : List Nat, (∀ s ∈ ds, GSLTCompleteness.DummyAllowedVal leanAlphaTheory s) ∧
      Kernel.Derives leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx k ++ ds.map Binder.bound)
      facts (statementConclusion d) := by
  obtain ⟨s,mem,made⟩ := statement_at (earlier := earlier) (d := d) (later := later)
    (hist := []) (seen := []) built
  have nd := (names_nodup (hist := []) (seen := []) (ds := earlier ++ d :: later) built).1
  rw [List.map_append, List.nodup_append] at nd
  have ready := buildStatements_worldHypReady built s mem
  have bound := ((buildStatements_spec built).2 s mem).2.2.1
  have proof := ProofEncoding.readExport_derives_with_sorts checked
    (List.mem_map_of_mem (f := fun s : PublicStatement =>
      (⟨pubCtx s.bound, s.facts, s.conclusion⟩ : TheoremDecl)) mem)
  rw [List.nil_append] at made
  unfold mkPublicStatement at made
  split at made
  · cases made
  · cases made
    refine ⟨envClosed_of_history ?_, licensed nd.1, ready,
      Nat.le_trans (Nat.le_max_left _ _) bound, Nat.le_trans (Nat.le_max_right _ _) bound, proof⟩
    intro p hp
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
    exact e.typeClosed


theorem replay_at {earlier later : List ArenaTheorem} {d : ArenaTheorem}
    {ss : List PublicStatement} {file : ByteArray} {result : Tables × List Decode.DecodedStatement}
    (built : buildStatements (earlier ++ d :: later) = .ok ss)
    (checked : ProofEncoding.readExport? leanAlphaTheory allRuleNames.size file
      (ss.map fun s => ⟨pubCtx s.bound, s.facts, s.conclusion⟩) = some result) :
    let prior := history earlier
    let cited := citedAdmitted prior d
    let facts := cited.map fun (c,ci) => worldHas c ci
    let k := statementBound cited d
    LeanCore.EnvClosed (envOfHistory prior) ∧
    LicensedApart (envOfHistory prior) facts ∧
    (∀ f ∈ facts, WorldHypReady (pubCtx k) f) ∧
    binderCount d.value ≤ k ∧ binderCount d.type ≤ k ∧
    ∃ ds : List Nat, Kernel.Derives leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx k ++ ds.map Binder.bound)
      facts (statementConclusion d) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,ds,_,proof⟩ := replay_at_with_sorts built checked
  exact ⟨h₁,h₂,h₃,h₄,h₅,ds,proof⟩

/-! ## The additional judgment needed by theorem admission -/

open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical

/-- Successful reconstruction also checks the formation judgment for the
theorem type. A positive replay of the value equality alone does not
supply this evidence. The level comparison yields the conversion to Prop. -/
theorem reconstruction_formation {hist : List (Lean.Name × VConstant)}
    {closed : ∀ p ∈ hist, p.2.type.ClosedN 0} {d : ArenaTheorem} {fuel : Nat}
    {deriv : LeanHypothetical.Derives (envOfHistory hist) d.levelParams.length
      (leanSeq [] (eqJ d.value d.value d.type))}
    (ok : reconstructTheorem hist closed d fuel = .ok deriv) :
    LeanLogicSource.derives (envOfHistory hist) d.levelParams.length LeanLogicSource.source
      (leanSeq [] (eqJ d.type d.type (.sort .zero))) := by
  unfold reconstructTheorem at ok
  cases h : reconstructTheoremWithFormation hist closed d fuel with
  | error _ => simp [h, Except.map] at ok
  | ok res => exact (reconstructTheoremWithFormation_leanLogicSource h).1


/-! ## Installation of an opaque theorem history

The Arena reconstructor makes earlier theorem types available for
lookup and adds no unfolding equations. This is lean4lean's opaque
extension. Formation as a proposition was proved separately above.
-/

def opaqueTheorem (d : ArenaTheorem) : VDefVal :=
  ⟨⟨d.constantInfo,d.name⟩, d.value⟩

theorem history_closed (ds : List ArenaTheorem) :
    ∀ p ∈ history ds, p.2.type.ClosedN 0 := by
  intro p hp
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
  exact e.typeClosed

theorem install_opaque {ds : List ArenaTheorem} {d : ArenaTheorem}
    (fresh : d.name ∉ ds.map (·.name)) :
    (envOfHistory (history ds)).addConst d.name d.constantInfo =
      some (envOfHistory (history (ds ++ [d]))) := by
  have absent : (history ds).find? (fun p => p.1 == d.name) = none := by
    apply List.find?_eq_none.mpr
    intro p hp eq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact fresh (List.mem_map.mpr ⟨e, he, eq_of_beq eq⟩)
  unfold VEnv.addConst
  simp only [envOfHistory, absent, Option.map_none]
  congr 1
  apply VEnv.ext
  · funext name
    change (if d.name = name then some d.constantInfo else
      ((history ds).find? (fun p => p.1 == name)).map Prod.snd) =
        ((history (ds ++ [d])).find? (fun p => p.1 == name)).map Prod.snd
    rw [show history (ds ++ [d]) = history ds ++ [(d.name,d.constantInfo)] from
      by simp [history], List.find?_append]
    by_cases h : d.name = name
    · subst name; simp [absent]
    · simp [h]
  · rfl

/-- Each reconstruction is checked against its own prefix. Declarations
are recorded in reverse chronological order by lean4lean. -/
theorem history_wf {ds : List ArenaTheorem}
    (distinct : (ds.map (·.name)).Nodup)
    (checks : ∀ earlier d later, ds = earlier ++ d :: later →
      ∃ fuel deriv, reconstructTheorem (history earlier) (history_closed earlier) d fuel = .ok deriv) :
    (envOfHistory (history ds)).WF' (ds.reverse.map fun d => .opaque (opaqueTheorem d)) := by
  induction ds using List.reverseRecOn with
  | nil => exact .empty
  | append_singleton ds d ih =>
    rw [List.map_append, List.nodup_append] at distinct
    have fresh : d.name ∉ ds.map (·.name) :=
      fun h => distinct.2.2 _ h _ List.mem_cons_self rfl
    obtain ⟨fuel,deriv,ok⟩ := checks ds d [] rfl
    have wf : (opaqueTheorem d).WF (envOfHistory (history ds)) := reconstructTheorem_sound ok
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    refine .decl (.opaque wf (install_opaque fresh)) (ih distinct.1 ?_)
    intro earlier a later split
    apply checks earlier a (later ++ [d])
    rw [split,List.append_assoc,List.cons_append]

/-! ## Mixed declaration (`thm` + `def` + `axiom` + `induct`) replay and `VEnv.WF'` installation -/

open InductiveAdmission

def declHistoryWithBlocks (vOf : BlockMap) (ds : List ArenaDecl) : Option (List AdmittedEntry) :=
  ds.mapM (AdmittedEntry.ofDeclWithBlocks vOf)

theorem declHistoryWithBlocks_nil (vOf : BlockMap) :
    declHistoryWithBlocks vOf [] = some [] := rfl

theorem declHistoryWithBlocks_append (vOf : BlockMap) (ds₁ ds₂ : List ArenaDecl) :
    declHistoryWithBlocks vOf (ds₁ ++ ds₂) = (do
      let h₁ ← declHistoryWithBlocks vOf ds₁
      let h₂ ← declHistoryWithBlocks vOf ds₂
      pure (h₁ ++ h₂)) := by
  induction ds₁ with
  | nil => simp [declHistoryWithBlocks]
  | cons d ds₁ ih =>
    simp only [List.cons_append, declHistoryWithBlocks, List.mapM_cons] at ih ⊢
    cases h0 : AdmittedEntry.ofDeclWithBlocks vOf d with
    | none => simp
    | some e =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rw [ih]
      cases h1 : List.mapM (AdmittedEntry.ofDeclWithBlocks vOf) ds₁ with
      | none => simp
      | some a =>
        cases h2 : List.mapM (AdmittedEntry.ofDeclWithBlocks vOf) ds₂ with
        | none => simp
        | some b => rfl

def declHistory (ds : List ArenaDecl) : List AdmittedEntry :=
  ds.map AdmittedEntry.ofDecl

theorem declHistory_closed (ds : List ArenaDecl) :
    ∀ e ∈ declHistory ds, AdmittedEntryClosed e := by
  intro e he
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp he
  exact admittedEntryClosed_ofDecl d

theorem declHistory_wf (ds : List ArenaDecl) :
    ∀ e ∈ declHistory ds, AdmittedEntryWF e :=
  declHistory_closed ds

private theorem next_decl_statement_withBlocks {vOf : BlockMap}
    {hist : List AdmittedEntry} {seen : List String}
    {d : ArenaDecl} {ds : List ArenaDecl} {ss : List PublicDeclStatement}
    (ok : buildDeclStatementsWithBlocksAux vOf hist seen (d :: ds) = .ok ss) :
    ∃ s entry rest, ss = s :: rest ∧
      mkPublicDeclStatementWithBlocks vOf hist d = .ok s ∧
      AdmittedEntry.ofDeclWithBlocks vOf d = some entry ∧
      entry.names.Nodup ∧
      (∀ c ∈ entry.names, c ∉ hist.flatMap AdmittedEntry.names) ∧
      buildDeclStatementsWithBlocksAux vOf (hist ++ [entry])
        (s.allLabels ++ seen) ds = .ok rest := by
  unfold buildDeclStatementsWithBlocksAux at ok
  cases h : mkPublicDeclStatementWithBlocks vOf hist d with
  | error _ => simp [h] at ok
  | ok s =>
    simp only [h] at ok
    cases he : AdmittedEntry.ofDeclWithBlocks vOf d with
    | none => simp [he] at ok
    | some entry =>
      simp only [he] at ok
      split at ok
      · cases ok
      · rename_i hdup
        split at ok
        · cases ok
        · rename_i hfresh
          split at ok
          · cases ok
          · cases ht : buildDeclStatementsWithBlocksAux vOf (hist ++ [entry])
                (s.allLabels ++ seen) ds with
            | error _ => simp [ht] at ok
            | ok rest =>
              simp only [ht, Except.ok.injEq] at ok
              have hndEntry : entry.names.Nodup :=
                (hasDuplicateNames_false_iff_nodup entry.names).mp (Bool.eq_false_iff.mpr hdup)
              have hfrEntry : ∀ c ∈ entry.names, c ∉ hist.flatMap AdmittedEntry.names := by
                intro c hc hmem
                apply hfresh
                exact List.any_eq_true.mpr ⟨c, hc, List.contains_iff_mem.mpr hmem⟩
              exact ⟨s, entry, rest, ok.symm, rfl, rfl, hndEntry, hfrEntry, ht⟩

/-- Successful `buildDeclStatementsWithBlocksAux` yields `declHistoryWithBlocks` and proves that
every constant name installed across `hist ++ histTail` is distinct. -/
theorem decl_history_and_nodup_aux {vOf : BlockMap}
    {hist : List AdmittedEntry} {seen : List String}
    {ds : List ArenaDecl} {ss : List PublicDeclStatement}
    (hndHist : (hist.flatMap AdmittedEntry.names).Nodup)
    (ok : buildDeclStatementsWithBlocksAux vOf hist seen ds = .ok ss) :
    ∃ histTail, declHistoryWithBlocks vOf ds = some histTail ∧
      ((hist ++ histTail).flatMap AdmittedEntry.names).Nodup := by
  induction ds generalizing hist seen ss with
  | nil =>
    exact ⟨[], rfl, by simpa using hndHist⟩
  | cons d ds ih =>
    obtain ⟨s, entry, rest, _, _, hent, hndE, hfrE, tail⟩ := next_decl_statement_withBlocks ok
    have hndNext : ((hist ++ [entry]).flatMap AdmittedEntry.names).Nodup := by
      rw [List.flatMap_append, List.flatMap_singleton, List.nodup_append]
      exact ⟨hndHist, hndE, fun a ha b hb hEq => hfrE b hb (hEq ▸ ha)⟩
    obtain ⟨tailEntries, htail, hndAll⟩ := ih hndNext tail
    refine ⟨entry :: tailEntries, ?_, ?_⟩
    · unfold declHistoryWithBlocks at htail ⊢
      simp [List.mapM_cons, hent, htail]
    · simpa [List.append_assoc] using hndAll

theorem decl_history_and_nodup {vOf : BlockMap} {ds : List ArenaDecl} {ss : List PublicDeclStatement}
    (ok : buildDeclStatementsWithBlocks vOf ds = .ok ss) :
    ∃ histEntries, declHistoryWithBlocks vOf ds = some histEntries ∧
      (histEntries.flatMap AdmittedEntry.names).Nodup :=
  decl_history_and_nodup_aux (hist := []) .nil ok

theorem decl_statement_at_withBlocks {vOf : BlockMap}
    {hist : List AdmittedEntry} {seen : List String}
    {earlier later : List ArenaDecl} {d : ArenaDecl} {ss : List PublicDeclStatement}
    (ok : buildDeclStatementsWithBlocksAux vOf hist seen (earlier ++ d :: later) = .ok ss) :
    ∃ priorTail s, declHistoryWithBlocks vOf earlier = some priorTail ∧
      s ∈ ss ∧ mkPublicDeclStatementWithBlocks vOf (hist ++ priorTail) d = .ok s := by
  induction earlier generalizing hist seen ss with
  | nil =>
    obtain ⟨s, _, _, rfl, head, _⟩ := next_decl_statement_withBlocks ok
    exact ⟨[], s, rfl, List.mem_cons_self, by simpa using head⟩
  | cons a xs ih =>
    obtain ⟨s, entry, rest, rfl, _, hent, _, _, tail⟩ := next_decl_statement_withBlocks ok
    obtain ⟨pt, t, hpt, mt, ht⟩ := ih tail
    refine ⟨entry :: pt, t, ?_, List.mem_cons_of_mem _ mt, by simpa [List.append_assoc] using ht⟩
    unfold declHistoryWithBlocks at hpt ⊢
    simp [List.mapM_cons, hent, hpt]

private theorem decl_lookup {hist : List AdmittedEntry}
    (distinct : (hist.flatMap AdmittedEntry.names).Nodup) {e : AdmittedEntry}
    {c : Lean.Name} {ci : VConstant}
    (mem : e ∈ hist) (hc : (c, ci) ∈ e.consts) :
    (envOfDeclHistory hist).constants c = some ci := by
  change (((hist.flatMap (·.consts)).find? fun p => p.1 == c).map Prod.snd) = some ci
  have hnd : ((hist.flatMap (·.consts)).map Prod.fst).Nodup := by
    have hm : (hist.flatMap (·.consts)).map Prod.fst = hist.flatMap AdmittedEntry.names := by
      rw [List.map_flatMap]; rfl
    rw [hm]; exact distinct
  rw [find?_pair_eq_some_of_mem_nodup hnd (List.mem_flatMap.mpr ⟨e, mem, hc⟩)]
  rfl

theorem licensed_decl_facts_withBlocks {prior cited : List AdmittedEntry}
    (distinct : (prior.flatMap AdmittedEntry.names).Nodup)
    (hsub : ∀ e ∈ cited, e ∈ prior) :
    LicensedApart (envOfDeclHistory prior) (cited.flatMap AdmittedEntry.facts) := by
  intro f hf
  obtain ⟨e, heCited, hfMem⟩ := List.mem_flatMap.mp hf
  have heHist : e ∈ prior := hsub e heCited
  unfold AdmittedEntry.facts at hfMem
  rcases List.mem_append.mp hfMem with hConst | hEqn
  · obtain ⟨⟨c, ci⟩, hcMem, rfl⟩ := List.mem_map.mp hConst
    exact .inl ⟨c, ci, decl_lookup distinct heHist hcMem, worldHas_eq_declarationApart _ _⟩
  · obtain ⟨df, hdfMem, rfl⟩ := List.mem_map.mp hEqn
    exact .inr ⟨df, ⟨e, heHist, hdfMem⟩, rfl⟩

private theorem mem_zipIdx_of_mem {α : Type _} {xs : List α} {x : α} (hx : x ∈ xs) :
    ∃ idx, (x, idx) ∈ xs.zipIdx := by
  have hgo : ∀ (ys : List α) (k : Nat), x ∈ ys → ∃ idx, (x, idx) ∈ ys.zipIdx k := by
    intro ys
    induction ys with
    | nil => intro _ h; cases h
    | cons y ys ih =>
      intro k h
      rcases List.mem_cons.mp h with rfl | htl
      · exact ⟨k, List.mem_cons_self⟩
      · obtain ⟨idx, hidx⟩ := ih (k + 1) htl
        exact ⟨idx, List.mem_cons_of_mem _ hidx⟩
  exact hgo xs 0 hx

/-- Replay at an arbitrary position `earlier ++ d :: later` in a mixed `thm`+`def`+`axiom`+`induct`
export from `publicDeclTheoremDeclsWithLevels ss axLevels`, given closedness of the preceding
admitted entries `prior`.
- For `.thm`/`.defn`/`.axm`: yields `EnvClosed`, `LicensedApart`, `WorldHypReady`, `declBinderBase ≤ k`,
  `Kernel.Derives` for the main claim, optional Prop-formation (`.thm`), and every `letObligation`.
- For `.induct b`: yields the matched `v : VInductDecl` (`vOf b.primaryName = some v` and
  `exportMatchesVInduct b v = true`). -/
theorem replay_decl_at_withBlocks {vOf : BlockMap}
    {earlier later : List ArenaDecl} {d : ArenaDecl} {prior : List AdmittedEntry}
    {ss : List PublicDeclStatement} {file : ByteArray} {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (built : buildDeclStatementsWithBlocks vOf (earlier ++ d :: later) = .ok ss)
    (hPrior : declHistoryWithBlocks vOf earlier = some prior)
    (hclPrior : ∀ e ∈ prior, AdmittedEntryClosed e)
    (checked : ProofEncoding.readExport? leanAlphaTheory allRuleNames.size file
      (publicDeclTheoremDeclsWithLevels ss axLevels) = some result) :
    LeanCore.EnvClosed (envOfDeclHistory prior) ∧
    (prior.flatMap AdmittedEntry.names).Nodup ∧
    match d with
    | .induct b =>
      ∃ v : VInductDecl, vOf b.primaryName = some v ∧ exportMatchesVInduct b v = true
    | .quot q =>
      exportMatchesQuot q = true
    | .thm _ | .defn _ | .axm _ =>
      let cited := citedDeclAdmitted prior d
      let facts := cited.flatMap AdmittedEntry.facts
      let k := declStatementBound cited d
      LicensedApart (envOfDeclHistory prior) facts ∧
      (∀ f ∈ facts, WorldHypReady (pubCtx k) f) ∧
      declBinderBase d ≤ k ∧
      (∃ ds : List Nat, (∀ s ∈ ds, GSLTCompleteness.DummyAllowedVal leanAlphaTheory s) ∧
        Kernel.Derives leanAlphaTheory.termSignature (fun _ => none)
          leanAlphaTheory.theoremSignature (pubCtx k ++ ds.map Binder.bound)
          facts ((declClaim d).resolveTotal axLevels)) ∧
      (∀ t, d = .thm t →
        let formCited := citedDeclTypeAdmitted prior (.thm t)
        let formFacts := formCited.flatMap AdmittedEntry.facts
        let kForm := declFormationBound formCited (.thm t)
        LicensedApart (envOfDeclHistory prior) formFacts ∧
        (∀ f ∈ formFacts, WorldHypReady (pubCtx kForm) f) ∧
        binderCount t.type ≤ kForm ∧
        ∃ dsForm : List Nat, (∀ s ∈ dsForm, GSLTCompleteness.DummyAllowedVal leanAlphaTheory s) ∧
          Kernel.Derives leanAlphaTheory.termSignature (fun _ => none)
            leanAlphaTheory.theoremSignature (pubCtx kForm ++ dsForm.map Binder.bound)
            formFacts (declFormation (.thm t))) ∧
      (∀ ob ∈ d.letObligations,
        let letCited := citedLetAdmitted prior ob
        let letFacts := letCited.flatMap AdmittedEntry.facts
        let H := letFactsBound letCited
        let kLet := letClaimBound H ob
        LicensedApart (envOfDeclHistory prior) letFacts ∧
        (∀ f ∈ letFacts, WorldHypReady (pubCtx H) f) ∧
        ∃ dsLet : List Nat, (∀ s ∈ dsLet, GSLTCompleteness.DummyAllowedVal leanAlphaTheory s) ∧
          Kernel.Derives leanAlphaTheory.termSignature (fun _ => none)
            leanAlphaTheory.theoremSignature (pubCtx kLet ++ dsLet.map Binder.bound)
            letFacts (letClaimConclusion d.levelParams.length H ob)) := by
  obtain ⟨prior', s, hPrior', mem, made⟩ :=
    decl_statement_at_withBlocks (vOf := vOf) (hist := []) (seen := []) built
  rw [hPrior] at hPrior'; cases hPrior'
  rw [List.nil_append] at made
  obtain ⟨allEntries, hAll, hndAll⟩ := decl_history_and_nodup built
  have hndPrior : (prior.flatMap AdmittedEntry.names).Nodup := by
    rw [declHistoryWithBlocks_append, hPrior] at hAll
    cases hTail : declHistoryWithBlocks vOf (d :: later) with
    | none => simp [hTail] at hAll
    | some tail =>
      simp only [hTail, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hAll
      subst hAll
      rw [List.flatMap_append, List.nodup_append] at hndAll
      exact hndAll.1
  have spec := (buildDeclStatementsWithBlocks_spec built).2 s mem
  refine ⟨envClosed_of_declHistory hclPrior, hndPrior, ?_⟩
  cases d with
  | induct b =>
    unfold mkPublicDeclStatementWithBlocks at made
    cases hv : vOf b.primaryName with
    | none => simp [hv] at made
    | some v =>
      simp only [hv] at made
      split at made
      · rename_i hmatch
        exact ⟨v, hv, hmatch⟩
      · cases made
  | quot q =>
    unfold mkPublicDeclStatementWithBlocks at made
    dsimp only at made
    split at made
    · rename_i hmatch
      exact hmatch
    · cases made
  | thm t =>
    unfold mkPublicDeclStatementWithBlocks at made
    cases hl : mm0Label (ArenaDecl.thm t).name with
    | error _ => simp [hl] at made
    | ok lbl =>
      simp only [hl, Except.ok.injEq] at made
      subst s
      have hReadyMain : ∀ f ∈ (citedDeclAdmitted prior (.thm t)).flatMap AdmittedEntry.facts,
          WorldHypReady (pubCtx (declStatementBound (citedDeclAdmitted prior (.thm t)) (.thm t))) f := by
        intro f hf
        obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
        exact admittedEntry_facts_worldHypReady (hclPrior e (citedDeclAdmitted_mem he))
          (spec.2.2.2.1 e he) f hfe
      have hmemMain : (⟨pubCtx (declStatementBound (citedDeclAdmitted prior (.thm t)) (.thm t)),
          (citedDeclAdmitted prior (.thm t)).flatMap AdmittedEntry.facts,
          (declClaim (.thm t)).resolveTotal axLevels⟩ : TheoremDecl) ∈
          publicDeclTheoremDeclsWithLevels ss axLevels :=
        List.mem_flatMap.mpr ⟨_, mem, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      have proofMain := ProofEncoding.readExport_derives_with_sorts checked hmemMain
      refine ⟨licensed_decl_facts_withBlocks hndPrior (fun _ h => citedDeclAdmitted_mem h),
        hReadyMain, spec.2.2.1, proofMain, ?_, ?_⟩
      · intro t' ht'
        cases ht'
        have hfcSpec := spec.2.2.2.2.2.1 _ rfl
        have hReadyForm : ∀ f ∈ (citedDeclTypeAdmitted prior (.thm t)).flatMap AdmittedEntry.facts,
            WorldHypReady (pubCtx (declFormationBound (citedDeclTypeAdmitted prior (.thm t)) (.thm t))) f := by
          intro f hf
          obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
          exact admittedEntry_facts_worldHypReady (hclPrior e (citedDeclTypeAdmitted_mem he))
            (hfcSpec.2.2.2.1 e he) f hfe
        have hmemForm : (⟨pubCtx (declFormationBound (citedDeclTypeAdmitted prior (.thm t)) (.thm t)),
            (citedDeclTypeAdmitted prior (.thm t)).flatMap AdmittedEntry.facts,
            declFormation (.thm t)⟩ : TheoremDecl) ∈
            publicDeclTheoremDeclsWithLevels ss axLevels :=
          List.mem_flatMap.mpr ⟨_, mem, List.mem_append_right _ List.mem_cons_self⟩
        exact ⟨licensed_decl_facts_withBlocks hndPrior (fun _ h => citedDeclTypeAdmitted_mem h),
          hReadyForm, hfcSpec.2.2.1, ProofEncoding.readExport_derives_with_sorts checked hmemForm⟩
      · intro ob hob
        obtain ⟨idx, hidx⟩ := mem_zipIdx_of_mem hob
        let lc := mkLetClaim prior (ArenaDecl.thm t).levelParams.length lbl idx ob
        have hlcMem : lc ∈ (ArenaDecl.thm t).letObligations.zipIdx.map (fun (ob, i) =>
            mkLetClaim prior (ArenaDecl.thm t).levelParams.length lbl i ob) :=
          List.mem_map.mpr ⟨(ob, idx), hidx, rfl⟩
        have hlcSpec := spec.2.2.2.2.2.2.2 lc hlcMem
        have hReadyLet : ∀ f ∈ (citedLetAdmitted prior ob).flatMap AdmittedEntry.facts,
            WorldHypReady (pubCtx (letFactsBound (citedLetAdmitted prior ob))) f := by
          intro f hf
          obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
          exact admittedEntry_facts_worldHypReady (hclPrior e (citedLetAdmitted_mem he))
            (hlcSpec.2.2.2.2.1 e he) f hfe
        have hmemLet : (⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩ : TheoremDecl) ∈
            publicDeclTheoremDeclsWithLevels ss axLevels :=
          List.mem_flatMap.mpr ⟨_, mem, List.mem_append_left _ (List.mem_map.mpr ⟨lc, hlcMem, rfl⟩)⟩
        exact ⟨licensed_decl_facts_withBlocks hndPrior (fun _ h => citedLetAdmitted_mem h),
          hReadyLet, ProofEncoding.readExport_derives_with_sorts checked hmemLet⟩
  | defn dfn =>
    unfold mkPublicDeclStatementWithBlocks at made
    cases hl : mm0Label (ArenaDecl.defn dfn).name with
    | error _ => simp [hl] at made
    | ok lbl =>
      simp only [hl, Except.ok.injEq] at made
      subst s
      have hReadyMain : ∀ f ∈ (citedDeclAdmitted prior (.defn dfn)).flatMap AdmittedEntry.facts,
          WorldHypReady (pubCtx (declStatementBound (citedDeclAdmitted prior (.defn dfn)) (.defn dfn))) f := by
        intro f hf
        obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
        exact admittedEntry_facts_worldHypReady (hclPrior e (citedDeclAdmitted_mem he))
          (spec.2.2.2.1 e he) f hfe
      have hmemMain : (⟨pubCtx (declStatementBound (citedDeclAdmitted prior (.defn dfn)) (.defn dfn)),
          (citedDeclAdmitted prior (.defn dfn)).flatMap AdmittedEntry.facts,
          (declClaim (.defn dfn)).resolveTotal axLevels⟩ : TheoremDecl) ∈
          publicDeclTheoremDeclsWithLevels ss axLevels :=
        List.mem_flatMap.mpr ⟨_, mem, List.mem_append_right _ List.mem_cons_self⟩
      have proofMain := ProofEncoding.readExport_derives_with_sorts checked hmemMain
      refine ⟨licensed_decl_facts_withBlocks hndPrior (fun _ h => citedDeclAdmitted_mem h),
        hReadyMain, spec.2.2.1, proofMain, (fun _ h => by cases h), ?_⟩
      intro ob hob
      obtain ⟨idx, hidx⟩ := mem_zipIdx_of_mem hob
      let lc := mkLetClaim prior (ArenaDecl.defn dfn).levelParams.length lbl idx ob
      have hlcMem : lc ∈ (ArenaDecl.defn dfn).letObligations.zipIdx.map (fun (ob, i) =>
          mkLetClaim prior (ArenaDecl.defn dfn).levelParams.length lbl i ob) :=
        List.mem_map.mpr ⟨(ob, idx), hidx, rfl⟩
      have hlcSpec := spec.2.2.2.2.2.2.2 lc hlcMem
      have hReadyLet : ∀ f ∈ (citedLetAdmitted prior ob).flatMap AdmittedEntry.facts,
          WorldHypReady (pubCtx (letFactsBound (citedLetAdmitted prior ob))) f := by
        intro f hf
        obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
        exact admittedEntry_facts_worldHypReady (hclPrior e (citedLetAdmitted_mem he))
          (hlcSpec.2.2.2.2.1 e he) f hfe
      have hmemLet : (⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩ : TheoremDecl) ∈
          publicDeclTheoremDeclsWithLevels ss axLevels :=
        List.mem_flatMap.mpr ⟨_, mem, List.mem_append_left _ (List.mem_map.mpr ⟨lc, hlcMem, rfl⟩)⟩
      exact ⟨licensed_decl_facts_withBlocks hndPrior (fun _ h => citedLetAdmitted_mem h),
        hReadyLet, ProofEncoding.readExport_derives_with_sorts checked hmemLet⟩
  | axm a =>
    unfold mkPublicDeclStatementWithBlocks at made
    cases hl : mm0Label (ArenaDecl.axm a).name with
    | error _ => simp [hl] at made
    | ok lbl =>
      simp only [hl, Except.ok.injEq] at made
      subst s
      have hReadyMain : ∀ f ∈ (citedDeclAdmitted prior (.axm a)).flatMap AdmittedEntry.facts,
          WorldHypReady (pubCtx (declStatementBound (citedDeclAdmitted prior (.axm a)) (.axm a))) f := by
        intro f hf
        obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
        exact admittedEntry_facts_worldHypReady (hclPrior e (citedDeclAdmitted_mem he))
          (spec.2.2.2.1 e he) f hfe
      have hmemMain : (⟨pubCtx (declStatementBound (citedDeclAdmitted prior (.axm a)) (.axm a)),
          (citedDeclAdmitted prior (.axm a)).flatMap AdmittedEntry.facts,
          (declClaim (.axm a)).resolveTotal axLevels⟩ : TheoremDecl) ∈
          publicDeclTheoremDeclsWithLevels ss axLevels :=
        List.mem_flatMap.mpr ⟨_, mem, List.mem_append_right _ List.mem_cons_self⟩
      have proofMain := ProofEncoding.readExport_derives_with_sorts checked hmemMain
      refine ⟨licensed_decl_facts_withBlocks hndPrior (fun _ h => citedDeclAdmitted_mem h),
        hReadyMain, spec.2.2.1, proofMain, (fun _ h => by cases h), ?_⟩
      intro ob hob
      obtain ⟨idx, hidx⟩ := mem_zipIdx_of_mem hob
      let lc := mkLetClaim prior (ArenaDecl.axm a).levelParams.length lbl idx ob
      have hlcMem : lc ∈ (ArenaDecl.axm a).letObligations.zipIdx.map (fun (ob, i) =>
          mkLetClaim prior (ArenaDecl.axm a).levelParams.length lbl i ob) :=
        List.mem_map.mpr ⟨(ob, idx), hidx, rfl⟩
      have hlcSpec := spec.2.2.2.2.2.2.2 lc hlcMem
      have hReadyLet : ∀ f ∈ (citedLetAdmitted prior ob).flatMap AdmittedEntry.facts,
          WorldHypReady (pubCtx (letFactsBound (citedLetAdmitted prior ob))) f := by
        intro f hf
        obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
        exact admittedEntry_facts_worldHypReady (hclPrior e (citedLetAdmitted_mem he))
          (hlcSpec.2.2.2.2.1 e he) f hfe
      have hmemLet : (⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩ : TheoremDecl) ∈
          publicDeclTheoremDeclsWithLevels ss axLevels :=
        List.mem_flatMap.mpr ⟨_, mem, List.mem_append_left _ (List.mem_map.mpr ⟨lc, hlcMem, rfl⟩)⟩
      exact ⟨licensed_decl_facts_withBlocks hndPrior (fun _ h => citedLetAdmitted_mem h),
        hReadyLet, ProofEncoding.readExport_derives_with_sorts checked hmemLet⟩

/-- Map a decoded `ArenaDecl` to `lean4lean`'s `VDecl`:
- `.thm t` → `.opaque ⟨⟨t.constantInfo, t.name⟩, t.value⟩` (no unfolding equation);
- `.defn d` → `.def ⟨⟨d.constantInfo, d.name⟩, d.value⟩` (adds constant + `d.defEq`);
- `.axm a` → `.axiom ⟨a.constantInfo, a.name⟩` (adds constant only, no unfolding equation);
- `.induct b` → `(vOf b.primaryName).map .induct` (adds `allConsts v` + `iotaRules ++ etaRules`). -/
def toVDeclWithBlocks (vOf : BlockMap) : ArenaDecl → Option VDecl
  | .thm t => some (.opaque (opaqueTheorem t))
  | .defn d =>
    some (if d.isOpaque then .opaque ⟨⟨d.constantInfo, d.name⟩, d.value⟩
          else .def ⟨⟨d.constantInfo, d.name⟩, d.value⟩)
  | .axm a => some (.axiom ⟨a.constantInfo, a.name⟩)
  | .induct b => (vOf b.primaryName).map VDecl.induct
  | .quot _ => some .quot

def toVDeclsWithBlocks (vOf : BlockMap) (ds : List ArenaDecl) : Option (List VDecl) :=
  ds.mapM (toVDeclWithBlocks vOf)

theorem toVDeclsWithBlocks_append (vOf : BlockMap) (ds₁ ds₂ : List ArenaDecl) :
    toVDeclsWithBlocks vOf (ds₁ ++ ds₂) = (do
      let v₁ ← toVDeclsWithBlocks vOf ds₁
      let v₂ ← toVDeclsWithBlocks vOf ds₂
      pure (v₁ ++ v₂)) := by
  induction ds₁ with
  | nil => simp [toVDeclsWithBlocks]
  | cons d ds₁ ih =>
    simp only [List.cons_append, toVDeclsWithBlocks, List.mapM_cons] at ih ⊢
    cases h0 : toVDeclWithBlocks vOf d with
    | none => simp
    | some vd =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rw [ih]
      cases h1 : List.mapM (toVDeclWithBlocks vOf) ds₁ with
      | none => simp
      | some a =>
        cases h2 : List.mapM (toVDeclWithBlocks vOf) ds₂ with
        | none => simp
        | some b => rfl

/-- Add a single constant `(name, ci)` to a `VEnv` built from an `AdmittedEntry` history. -/
theorem addConst_envOfDeclHistory {prior : List AdmittedEntry}
    {name : Lean.Name} {ci : VConstant}
    (fresh : name ∉ prior.flatMap AdmittedEntry.names) :
    (envOfDeclHistory prior).addConst name ci =
      some ⟨fun c => (((prior.flatMap (·.consts)) ++ [(name, ci)]).find? fun p => p.1 == c).map Prod.snd,
            (envOfDeclHistory prior).defeqs⟩ := by
  have absent : (prior.flatMap (·.consts)).find? (fun p => p.1 == name) = none := by
    apply List.find?_eq_none.mpr
    intro p hp eq
    obtain ⟨e, he, hpm⟩ := List.mem_flatMap.mp hp
    exact fresh (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨p, hpm, eq_of_beq eq⟩⟩)
  unfold VEnv.addConst
  simp only [envOfDeclHistory, absent, Option.map_none]
  congr 1
  apply VEnv.ext
  · funext c
    change (if name = c then some ci else
      ((prior.flatMap (·.consts)).find? fun p => p.1 == c).map Prod.snd) =
        (((prior.flatMap (·.consts) ++ [(name, ci)]).find? fun p => p.1 == c).map Prod.snd)
    rw [List.find?_append]
    by_cases h : name = c
    · subst c; simp [absent]
    · simp [h]
  · rfl

/-- Helper: `addConstList` appends fresh distinct constants onto an explicit constant list. -/
private theorem addConstList_find_eq :
    ∀ {base cs : List (Lean.Name × VConstant)} {defeqs : VDefEq → Prop},
      (cs.map Prod.fst).Nodup →
      (∀ p ∈ cs, p.1 ∉ base.map Prod.fst) →
      (⟨fun c => (base.find? fun p => p.1 == c).map Prod.snd, defeqs⟩ : VEnv).addConstList cs =
        some ⟨fun c => ((base ++ cs).find? fun p => p.1 == c).map Prod.snd, defeqs⟩
  | base, [], defeqs, _, _ => by simp [VEnv.addConstList]
  | base, (nm, ci) :: rest, defeqs, hnd, hfr => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have habs : base.find? (fun p => p.1 == nm) = none := by
      apply List.find?_eq_none.mpr
      intro p hp eq
      exact hfr (nm, ci) (List.mem_cons_self ..) (List.mem_map.mpr ⟨p, hp, eq_of_beq eq⟩)
    have hstep : (⟨fun c => (base.find? fun p => p.1 == c).map Prod.snd, defeqs⟩ : VEnv).addConst nm ci =
        some ⟨fun c => ((base ++ [(nm, ci)]).find? fun p => p.1 == c).map Prod.snd, defeqs⟩ := by
      unfold VEnv.addConst
      simp only [habs, Option.map_none]
      congr 1
      apply VEnv.ext
      · funext c
        change (if nm = c then some ci else (base.find? fun p => p.1 == c).map Prod.snd) =
          ((base ++ [(nm, ci)]).find? fun p => p.1 == c).map Prod.snd
        rw [List.find?_append]
        by_cases h : nm = c
        · subst c; simp [habs]
        · simp [h]
      · rfl
    have hfrRest : ∀ p ∈ rest, p.1 ∉ (base ++ [(nm, ci)]).map Prod.fst := by
      intro p hp hm
      rw [List.map_append, List.mem_append] at hm
      rcases hm with hB | hS
      · exact hfr p (List.mem_cons_of_mem _ hp) hB
      · simp only [List.map_singleton, List.mem_singleton] at hS
        exact hnd.1 (hS ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hstepRest := addConstList_find_eq (base := base ++ [(nm, ci)])
      (cs := rest) (defeqs := defeqs) hnd.2 hfrRest
    simp only [VEnv.addConstList, List.foldlM_cons, hstep, Option.bind_eq_bind, Option.bind_some]
    unfold VEnv.addConstList at hstepRest
    simpa [List.append_assoc] using hstepRest

private theorem foldl_addDefEq_defeqs_iff :
    ∀ {env : VEnv} {dfs : List VDefEq} {df : VDefEq},
      (dfs.foldl VEnv.addDefEq env).defeqs df ↔ env.defeqs df ∨ df ∈ dfs
  | _, [], _ => by simp
  | env, d :: ds, df => by
    simp only [List.foldl_cons, foldl_addDefEq_defeqs_iff, VEnv.addDefEq, List.mem_cons]
    tauto

/-- **Exact `VEnv.addInduct` parity with `envOfDeclHistory`**: adding a fresh, distinct inductive
block `v : VInductDecl` via `VEnv.addInduct` produces the exact environment of
`prior ++ [AdmittedEntry.ofVInduct v]`. -/
theorem addInduct_envOfDeclHistory {prior : List AdmittedEntry} {v : VInductDecl}
    (hnd : ((Mettapedia.Languages.Lean.Spec.allConsts v).map Prod.fst).Nodup)
    (hfr : ∀ p ∈ Mettapedia.Languages.Lean.Spec.allConsts v,
      p.1 ∉ prior.flatMap AdmittedEntry.names) :
    (envOfDeclHistory prior).addInduct v =
      some (envOfDeclHistory (prior ++ [AdmittedEntry.ofVInduct v])) := by
  have hfrBase : ∀ p ∈ Mettapedia.Languages.Lean.Spec.allConsts v,
      p.1 ∉ (prior.flatMap (·.consts)).map Prod.fst := by
    intro p hp hm
    have heq : (prior.flatMap (·.consts)).map Prod.fst = prior.flatMap AdmittedEntry.names := by
      rw [List.map_flatMap]; rfl
    rw [heq] at hm
    exact hfr p hp hm
  simp only [Mettapedia.Languages.Lean.Spec.allConsts, List.map_append, List.nodup_append] at hnd
  obtain ⟨⟨ndT, ndC, dTC⟩, ndR, dTCR⟩ := hnd
  let base := prior.flatMap (·.consts)
  let eqs0 := (envOfDeclHistory prior).defeqs
  have hT := addConstList_find_eq (base := base) (cs := v.typeConstants) (defeqs := eqs0) ndT
    (fun p hp => hfrBase p (by simp [Mettapedia.Languages.Lean.Spec.allConsts, hp]))
  have hfrC : ∀ p ∈ v.ctorConstants, p.1 ∉ (base ++ v.typeConstants).map Prod.fst := by
    intro p hp hm
    rw [List.map_append, List.mem_append] at hm
    rcases hm with hB | hT'
    · exact hfrBase p (by simp [Mettapedia.Languages.Lean.Spec.allConsts, hp]) hB
    · exact dTC _ hT' _ (List.mem_map_of_mem hp) rfl
  have hC := addConstList_find_eq (base := base ++ v.typeConstants) (cs := v.ctorConstants)
    (defeqs := eqs0) ndC hfrC
  have hfrR : ∀ p ∈ v.recConstants,
      p.1 ∉ (base ++ v.typeConstants ++ v.ctorConstants).map Prod.fst := by
    intro p hp hm
    rw [List.map_append, List.map_append, List.mem_append, List.mem_append] at hm
    rcases hm with (hB | hT') | hC'
    · exact hfrBase p (by simp [Mettapedia.Languages.Lean.Spec.allConsts, hp]) hB
    · exact dTCR _ (List.mem_append_left _ hT') _ (List.mem_map_of_mem hp) rfl
    · exact dTCR _ (List.mem_append_right _ hC') _ (List.mem_map_of_mem hp) rfl
  have hR := addConstList_find_eq (base := base ++ v.typeConstants ++ v.ctorConstants)
    (cs := v.recConstants) (defeqs := eqs0) ndR hfrR
  unfold VEnv.addInduct
  show (do
    let env ← (⟨fun c => (base.find? fun (p : Lean.Name × VConstant) => p.1 == c).map Prod.snd, eqs0⟩ : VEnv).addConstList v.typeConstants
    let env ← env.addConstList v.ctorConstants
    let env ← env.addConstList v.recConstants
    return (v.iotaRules ++ v.etaRules).foldl VEnv.addDefEq env) = _
  rw [hT]; simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hC]; simp only [Option.bind_some]
  rw [hR]; simp only [Option.bind_some, Option.pure_def]
  congr 1
  apply VEnv.ext
  · rw [Mettapedia.Languages.Lean.Spec.foldl_addDefEq_constants]
    funext c
    simp [envOfDeclHistory, base, AdmittedEntry.ofVInduct,
      Mettapedia.Languages.Lean.Spec.allConsts, List.append_assoc]
  · funext df
    apply propext
    rw [foldl_addDefEq_defeqs_iff]
    simp only [eqs0, envOfDeclHistory, List.mem_append, List.mem_singleton, AdmittedEntry.ofVInduct]
    constructor
    · rintro (⟨e, he, hdf⟩ | hdf)
      · exact ⟨e, .inl he, hdf⟩
      · exact ⟨AdmittedEntry.ofVInduct v, .inr rfl, List.mem_append.mpr hdf⟩
    · rintro ⟨e, he | rfl, hdf⟩
      · exact .inl ⟨e, he, hdf⟩
      · exact .inr (List.mem_append.mp hdf)

/-- **Exact `VEnv.addQuot` parity with `envOfDeclHistory`**: adding the canonical quotient
declaration via `VEnv.addQuot` at fresh names produces the exact environment of
`prior ++ [AdmittedEntry.ofQuot]`. -/
theorem addQuot_envOfDeclHistory {prior : List AdmittedEntry}
    (hfr : ∀ p ∈ AdmittedEntry.ofQuot.consts,
      p.1 ∉ prior.flatMap AdmittedEntry.names) :
    (envOfDeclHistory prior).addQuot =
      some (envOfDeclHistory (prior ++ [AdmittedEntry.ofQuot])) := by
  have hfrBase : ∀ p ∈ AdmittedEntry.ofQuot.consts,
      p.1 ∉ (prior.flatMap (·.consts)).map Prod.fst := by
    intro p hp hm
    have heq : (prior.flatMap (·.consts)).map Prod.fst = prior.flatMap AdmittedEntry.names := by
      rw [List.map_flatMap]; rfl
    rw [heq] at hm
    exact hfr p hp hm
  have hnd : (AdmittedEntry.ofQuot.consts.map Prod.fst).Nodup := by
    simp [AdmittedEntry.ofQuot]
  let base := prior.flatMap (·.consts)
  let eqs0 := (envOfDeclHistory prior).defeqs
  have hCs := addConstList_find_eq (base := base) (cs := AdmittedEntry.ofQuot.consts)
    (defeqs := eqs0) hnd hfrBase
  have hQuotEq : (envOfDeclHistory prior).addQuot =
      ((envOfDeclHistory prior).addConstList AdmittedEntry.ofQuot.consts).map
        (fun env => env.addDefEq quotDefEq) := by
    simp only [VEnv.addQuot, VEnv.addConstList, AdmittedEntry.ofQuot, List.foldlM_cons,
      List.foldlM_nil, Bind.bind, Option.bind, Option.map, Pure.pure]
    cases (envOfDeclHistory prior).addConst ``Quot quotConst with
    | none => rfl
    | some e1 =>
      dsimp only
      cases e1.addConst ``Quot.mk quotMkConst with
      | none => rfl
      | some e2 =>
        dsimp only
        cases e2.addConst ``Quot.lift quotLiftConst with
        | none => rfl
        | some e3 =>
          dsimp only
          cases e3.addConst ``Quot.ind quotIndConst with
          | none => rfl
          | some e4 => rfl
  rw [hQuotEq]
  change ((⟨fun c => (base.find? fun p => p.1 == c).map Prod.snd, eqs0⟩ : VEnv).addConstList
    AdmittedEntry.ofQuot.consts).map (fun env => env.addDefEq quotDefEq) = _
  rw [hCs]
  simp only [Option.map_some]
  congr 1
  apply VEnv.ext
  · funext c
    simp [VEnv.addDefEq, envOfDeclHistory, base]
  · funext df
    apply propext
    simp only [VEnv.addDefEq, eqs0, envOfDeclHistory, List.mem_append, List.mem_singleton,
      AdmittedEntry.ofQuot]
    constructor
    · rintro (rfl | ⟨e, he, hdf⟩)
      · exact ⟨AdmittedEntry.ofQuot, .inr rfl, List.mem_singleton.mpr rfl⟩
      · exact ⟨e, .inl he, hdf⟩
    · rintro ⟨e, he | rfl, hdf⟩
      · exact .inr ⟨e, he, hdf⟩
      · exact .inl (List.mem_singleton.mp hdf)

theorem envOfDeclHistory_nil : envOfDeclHistory [] = VEnv.empty := by
  apply VEnv.ext
  · rfl
  · funext df
    exact propext ⟨(fun ⟨_, h, _⟩ => nomatch h), False.elim⟩

end Mettapedia.Languages.MM0.LeanLogic.ArenaReplay
