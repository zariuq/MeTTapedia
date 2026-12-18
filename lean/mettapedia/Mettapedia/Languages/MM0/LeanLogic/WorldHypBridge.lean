module

public import Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
public import Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
public import Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence
public import Mettapedia.Languages.MM0.LeanLogic.UniverseCompleteness
public import Mettapedia.Languages.MM0.Kernel.ContextExtension

/-!
# Bridge from `ApartEncoding` / `ArenaStatement` to `WorldHypReady` and Checked MM0 Witnesses

1. Establishes the proved bridge from globally binder-apart encoded expressions
   (`ApartEncoding.exprApart`, `declarationApart`, `equationApart`, and
   `ArenaStatement.buildStatements`) to Package 2a's sharp premise `GSLTEquivalence.InstReady`
   and `GSLTEquivalence.WorldHypReady`.
2. Provides checked-witness (`Kernel.ProofWitness.Checks`) infrastructure against the
   byte-certified `SpecTables.leanAlphaTheory` table, including:
   - context monotonicity on `pubCtx k` (`lchecks_pubCtx_mono`);
   - zero-, one-, and two-bound-variable firing helpers (`fireReg`, `fireOneBound`, `fireTwoBound`);
   - total checked witness synthesis for `Universe.prove` (`universe_prove_checks`),
     `levelListTotal` (`levelListTotal_checks`), and `instExprProofApart`
     (`instExprProofApart_checks`), eliminating the `instLam`/`instPi` DV failure on
     higher-order constant types such as `useAgain`.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge

open Lean4Lean Kernel
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence
open Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement

/-! ## Canonical public context `pubCtx k` and `Occurs` equivalence -/

/-- Canonical MM0 context for a theorem with `(E : world)` and `{x0 .. x_{k-1} : expr}`. -/
def pubCtx (k : Nat) : Context :=
  .regular worldSortIdx ∅ :: List.replicate k (.bound exprSortIdx)

theorem pubCtx_length (k : Nat) : (pubCtx k).length = k + 1 := by
  simp [pubCtx]

theorem pubCtx_ground (k : Nat) : GroundRegular (pubCtx k) := by
  intro b hb s deps heq
  simp only [pubCtx, List.mem_cons, List.mem_replicate] at hb
  rcases hb with rfl | ⟨_, rfl⟩
  · cases heq; rfl
  · cases heq

theorem pubCtx_zero (k : Nat) : (pubCtx k)[0]? = some (.regular worldSortIdx ∅) := rfl

theorem pubCtx_bound {k x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ k) :
    (pubCtx k)[x]? = some (.bound exprSortIdx) := by
  cases x with
  | zero => omega
  | succ i =>
    simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate]
    have hi : i < k := by omega
    simp [hi]

theorem pubCtx_append_dummies (k d : Nat) :
    pubCtx k ++ List.replicate d (.bound exprSortIdx) = pubCtx (k + d) := by
  simp only [pubCtx, List.cons_append, List.replicate_add]

theorem pubCtx_world_typed (k : Nat) : LHasType (pubCtx k) world worldSortIdx :=
  .var (binder := .regular worldSortIdx ∅) (pubCtx_zero k)

theorem occurs_iff_pretermOccurs (v : Nat) (t : Preterm) :
    AlphaSoundness.Occurs v t ↔ Preterm.Occurs v t := by
  induction t with
  | var i =>
    constructor
    · intro h; simp only [AlphaSoundness.Occurs] at h; subst h; exact .var
    · intro h; cases h; rfl
  | term _ =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | app f a ihf iha =>
    constructor
    · rintro (hf | ha)
      · exact .function (ihf.mp hf)
      · exact .argument (iha.mp ha)
    · intro h; cases h with
      | function hf => exact .inl (ihf.mpr hf)
      | argument ha => exact .inr (iha.mpr ha)

/-! ## Typing of ground atomic MM0 encodings in `leanAlphaTheory` -/

theorem hasType_num {ctx : Context} (n : Nat) : LHasType ctx (num n) numSortIdx := by
  induction n with
  | zero => exact .term (rfl : leanAlphaTheory.termSignature 0 = some ⟨[], numSortIdx, ∅⟩)
  | succ n ih =>
    exact hasType_applyArgs_of_fits
      (rfl : leanAlphaTheory.termSignature 1 = some ⟨[.regular numSortIdx ∅], numSortIdx, ∅⟩)
      (.cons (.regular ih) .nil)

theorem hasType_word {ctx : Context} (n : Nat) : LHasType ctx (word n) wordSortIdx := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [word]
      exact .term (rfl : leanAlphaTheory.termSignature 2 = some ⟨[], wordSortIdx, ∅⟩)
    | succ k =>
      rw [word]
      have hsub := ih ((k + 1) / 2) (by omega)
      split
      · exact hasType_applyArgs_of_fits
          (rfl : leanAlphaTheory.termSignature 3 = some ⟨[.regular wordSortIdx ∅], wordSortIdx, ∅⟩)
          (.cons (.regular hsub) .nil)
      · exact hasType_applyArgs_of_fits
          (rfl : leanAlphaTheory.termSignature 4 = some ⟨[.regular wordSortIdx ∅], wordSortIdx, ∅⟩)
          (.cons (.regular hsub) .nil)

theorem hasType_encodeName {ctx : Context} (n : Lean.Name) :
    LHasType ctx (encodeName n) nameSortIdx := by
  induction n with
  | anonymous => exact .term (rfl : leanAlphaTheory.termSignature 5 = some ⟨[], nameSortIdx, ∅⟩)
  | str p s ih =>
    exact hasType_applyArgs_of_fits
      (rfl : leanAlphaTheory.termSignature 6 = some ⟨[.regular nameSortIdx ∅, .regular wordSortIdx ∅], nameSortIdx, ∅⟩)
      (.cons (.regular ih) (.cons (.regular (hasType_word _)) .nil))
  | num p k ih =>
    exact hasType_applyArgs_of_fits
      (rfl : leanAlphaTheory.termSignature 7 = some ⟨[.regular nameSortIdx ∅, .regular wordSortIdx ∅], nameSortIdx, ∅⟩)
      (.cons (.regular ih) (.cons (.regular (hasType_word _)) .nil))

theorem hasType_level {ctx : Context} (l : VLevel) : LHasType ctx (level l) levelSortIdx := by
  induction l with
  | zero => exact .term (rfl : leanAlphaTheory.termSignature 8 = some ⟨[], levelSortIdx, ∅⟩)
  | param i =>
    exact hasType_applyArgs_of_fits
      (rfl : leanAlphaTheory.termSignature 9 = some ⟨[.regular numSortIdx ∅], levelSortIdx, ∅⟩)
      (.cons (.regular (hasType_num i)) .nil)
  | succ l ih =>
    exact hasType_applyArgs_of_fits
      (rfl : leanAlphaTheory.termSignature 10 = some ⟨[.regular levelSortIdx ∅], levelSortIdx, ∅⟩)
      (.cons (.regular ih) .nil)
  | max a b iha ihb =>
    exact hasType_applyArgs_of_fits
      (rfl : leanAlphaTheory.termSignature 11 = some ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅], levelSortIdx, ∅⟩)
      (.cons (.regular iha) (.cons (.regular ihb) .nil))
  | imax a b iha ihb =>
    exact hasType_applyArgs_of_fits
      (rfl : leanAlphaTheory.termSignature 12 = some ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅], levelSortIdx, ∅⟩)
      (.cons (.regular iha) (.cons (.regular ihb) .nil))

theorem hasType_levels {ctx : Context} (ls : List VLevel) :
    LHasType ctx (levels ls) levelsSortIdx := by
  induction ls with
  | nil => exact .term (rfl : leanAlphaTheory.termSignature 13 = some ⟨[], levelsSortIdx, ∅⟩)
  | cons l ls ih =>
    exact hasType_applyArgs_of_fits
      (rfl : leanAlphaTheory.termSignature 14 = some ⟨[.regular levelSortIdx ∅, .regular levelsSortIdx ∅], levelsSortIdx, ∅⟩)
      (.cons (.regular (hasType_level l)) (.cons (.regular ih) .nil))

theorem hasType_mask {ctx : Context} (m : List Bool) :
    LHasType ctx (Universe.mask m) maskSortIdx := by
  induction m with
  | nil => exact .term (rfl : leanAlphaTheory.termSignature 22 = some ⟨[], maskSortIdx, ∅⟩)
  | cons b bs ih =>
    cases b
    · exact hasType_applyArgs_of_fits
        (rfl : leanAlphaTheory.termSignature 23 = some ⟨[.regular maskSortIdx ∅], maskSortIdx, ∅⟩)
        (.cons (.regular ih) .nil)
    · exact hasType_applyArgs_of_fits
        (rfl : leanAlphaTheory.termSignature 24 = some ⟨[.regular maskSortIdx ∅], maskSortIdx, ∅⟩)
        (.cons (.regular ih) .nil)

/-! ## Proved bridge: `ApartExpr` / `declarationApart` / `ArenaStatement` → `InstReady` / `WorldHypReady` -/

theorem instReady_of_apartExpr {k : Nat} {t : Term}
    (hap : ApartExpr t) (hvars : AllVarsIn 1 (k + 1) t) :
    InstReady (pubCtx k) t := by
  induction hap with
  | var hx =>
    exact .var (pubCtx_bound hvars.1 (by have := hvars.2; omega))
  | sort l => exact .univ (hasType_level l)
  | const c ls => exact .const (hasType_encodeName c) (hasType_levels ls)
  | app _ _ ihf iha =>
    exact .app (ihf hvars.1.2) (iha hvars.2)
  | lam hx hno _ _ ihA ihb =>
    have hxB := pubCtx_bound (k := k) hvars.1.1.2.1 (by have := hvars.1.1.2.2; omega)
    have hnoP : ¬ Preterm.Occurs _ _ := fun h => hno ((occurs_iff_pretermOccurs _ _).mpr h)
    exact .lam hxB hnoP (ihA hvars.1.2) (ihb hvars.2)
  | pi hx hno _ _ ihA ihb =>
    have hxB := pubCtx_bound (k := k) hvars.1.1.2.1 (by have := hvars.1.1.2.2; omega)
    have hnoP : ¬ Preterm.Occurs _ _ := fun h => hno ((occurs_iff_pretermOccurs _ _).mpr h)
    exact .pi hxB hnoP (ihA hvars.1.2) (ihb hvars.2)

/-- Every closed `VExpr` encoded via `exprApart` satisfies `GSLTEquivalence.InstReady`
in `pubCtx k` whenever `binderCount e ≤ k`. -/
theorem exprApart_instReady {k : Nat} {e : VExpr}
    (hcl : e.ClosedN 0) (hk : binderCount e ≤ k) :
    InstReady (pubCtx k) (exprApart e) :=
  instReady_of_apartExpr (exprApart_apartExpr hcl)
    (allVarsIn_mono le_rfl (by omega) (exprApart_allVarsIn hcl))

/-- **Proved bridge from apart-encoded constant world facts to `GSLTEquivalence.WorldHypReady`**:
holds unconditionally for every closed constant type (including higher-order nested domain binders
such as `thmProof` / `useAgain`). -/
theorem declarationApart_worldHypReady {k : Nat} {c : Lean.Name} {ci : VConstant}
    (hcl : ci.type.ClosedN 0) (hk : binderCount ci.type ≤ k) :
    WorldHypReady (pubCtx k) (declarationApart c ci) :=
  .has (pubCtx_world_typed k) (hasType_encodeName c) (hasType_num ci.uvars)
    (exprApart_instReady hcl hk)

/-- Proved bridge from apart-encoded definitional-equation world facts to `WorldHypReady`. -/
theorem equationApart_worldHypReady {k : Nat} {df : VDefEq}
    (hl : df.lhs.ClosedN 0) (hr : df.rhs.ClosedN 0) (ht : df.type.ClosedN 0)
    (hkl : binderCount df.lhs ≤ k) (hkr : binderCount df.rhs ≤ k) (hkt : binderCount df.type ≤ k) :
    WorldHypReady (pubCtx k) (equationApart df) :=
  .equation (pubCtx_world_typed k) (hasType_num df.uvars)
    (exprApart_instReady hl hkl) (exprApart_instReady hr hkr) (exprApart_instReady ht hkt)

/-- **End-to-end bridge from `ArenaStatement.buildStatements` to Package 2a's `WorldHypReady`**:
every world hypothesis of every public statement generated from an Arena NDJSON export
automatically satisfies `WorldHypReady (pubCtx s.bound)`. -/
theorem buildStatements_worldHypReady
    {decls : List Mettapedia.Tools.Formats.Lean.ArenaNDJSON.ArenaTheorem}
    {stmts : List PublicStatement}
    (h : buildStatements decls = .ok stmts) :
    ∀ s ∈ stmts, ∀ f ∈ s.facts, WorldHypReady (pubCtx s.bound) f := by
  obtain ⟨_, hspec⟩ := buildStatements_spec h
  intro s hs f hf
  obtain ⟨_, hfacts, _, hcbd, hcite⟩ := hspec s hs
  rw [hfacts] at hf
  obtain ⟨⟨c, ci⟩, hmem, rfl⟩ := List.mem_map.mp hf
  obtain ⟨d', _, hd'eq⟩ := hcite (c, ci) hmem
  have hcl : ci.type.ClosedN 0 := by
    have : ci = d'.constantInfo := (Prod.mk.inj hd'eq).2
    rw [this]
    exact d'.typeClosed
  exact declarationApart_worldHypReady hcl (hcbd (c, ci) hmem)

/-- Every world hypothesis of every public formation statement generated by
`ArenaStatement.buildStatements` satisfies `WorldHypReady (pubCtx s.formationBound)`. -/
theorem buildStatements_formation_worldHypReady
    {decls : List Mettapedia.Tools.Formats.Lean.ArenaNDJSON.ArenaTheorem}
    {stmts : List PublicStatement}
    (h : buildStatements decls = .ok stmts) :
    ∀ s ∈ stmts, ∀ f ∈ s.formationFacts, WorldHypReady (pubCtx s.formationBound) f := by
  have hspec := buildStatements_formation_spec h
  intro s hs f hf
  obtain ⟨_, hfacts, _, hcbd, hcite⟩ := hspec s hs
  rw [hfacts] at hf
  obtain ⟨⟨c, ci⟩, hmem, rfl⟩ := List.mem_map.mp hf
  obtain ⟨d', _, hd'eq⟩ := hcite (c, ci) hmem
  have hcl : ci.type.ClosedN 0 := by
    have : ci = d'.constantInfo := (Prod.mk.inj hd'eq).2
    rw [this]
    exact d'.typeClosed
  exact declarationApart_worldHypReady hcl (hcbd (c, ci) hmem)

/-- Ordered list of public MM0 `TheoremDecl`s for a list of `PublicStatement`s:
for each declaration, formation (`d.type : Prop`) first, then value (`d.value : d.type`). -/
def publicTheoremDecls (stmts : List PublicStatement) : List TheoremDecl :=
  stmts.flatMap fun s =>
    [⟨pubCtx s.formationBound, s.formationFacts, s.formationConclusion⟩,
     ⟨pubCtx s.bound, s.facts, s.conclusion⟩]

/-- Closedness predicate for a block-atomic `AdmittedEntry` (all constant types and equations). -/
def AdmittedEntryClosed (e : AdmittedEntry) : Prop :=
  (∀ p ∈ e.consts, p.2.type.ClosedN 0) ∧
  (∀ df ∈ e.defEqs, df.lhs.ClosedN 0 ∧ df.rhs.ClosedN 0 ∧ df.type.ClosedN 0)

theorem admittedEntryClosed_ofQuot : AdmittedEntryClosed AdmittedEntry.ofQuot := by
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [AdmittedEntry.ofQuot, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact (Mettapedia.Tools.Formats.Lean.ArenaNDJSON.closedN_iff 0 _).mp rfl
  · intro df hdf
    simp only [AdmittedEntry.ofQuot, List.mem_singleton] at hdf
    subst hdf
    exact ⟨(Mettapedia.Tools.Formats.Lean.ArenaNDJSON.closedN_iff 0 _).mp rfl,
      (Mettapedia.Tools.Formats.Lean.ArenaNDJSON.closedN_iff 0 _).mp rfl,
      (Mettapedia.Tools.Formats.Lean.ArenaNDJSON.closedN_iff 0 _).mp rfl⟩

theorem admittedEntryClosed_ofDecl (d : Mettapedia.Tools.Formats.Lean.ArenaNDJSON.ArenaDecl) :
    AdmittedEntryClosed (AdmittedEntry.ofDecl d) := by
  cases d with
  | thm t =>
    exact ⟨fun p hp => by simp [AdmittedEntry.ofDecl] at hp; rw [hp]; exact t.typeClosed,
      fun _ h => by simp [AdmittedEntry.ofDecl] at h⟩
  | defn dfn =>
    exact ⟨fun p hp => by simp [AdmittedEntry.ofDecl] at hp; rw [hp]; exact dfn.typeClosed,
      fun df hdf => by
        simp only [AdmittedEntry.ofDecl] at hdf
        cases hOpq : dfn.isOpaque <;> simp [hOpq] at hdf
        rw [hdf]; exact dfn.defEqClosed⟩
  | axm a =>
    exact ⟨fun p hp => by simp [AdmittedEntry.ofDecl] at hp; rw [hp]; exact a.typeClosed,
      fun _ h => by simp [AdmittedEntry.ofDecl] at h⟩
  | induct _ =>
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | quot _ =>
    exact admittedEntryClosed_ofQuot

theorem admittedEntryClosed_ofDeclWithBlocks_none
    {d : Mettapedia.Tools.Formats.Lean.ArenaNDJSON.ArenaDecl} {e : AdmittedEntry}
    (h : AdmittedEntry.ofDeclWithBlocks (fun _ => none) d = some e) :
    AdmittedEntryClosed e := by
  cases d with
  | thm t => cases h; exact admittedEntryClosed_ofDecl (.thm t)
  | defn dfn => cases h; exact admittedEntryClosed_ofDecl (.defn dfn)
  | axm a => cases h; exact admittedEntryClosed_ofDecl (.axm a)
  | induct _ => simp [AdmittedEntry.ofDeclWithBlocks] at h
  | quot _ => cases h; exact admittedEntryClosed_ofQuot

/-- Every world hypothesis (`has` and `equation`) contributed by a closed `AdmittedEntry`
satisfies `WorldHypReady (pubCtx k)` whenever `e.binderBound ≤ k`. -/
theorem admittedEntry_facts_worldHypReady {k : Nat} {e : AdmittedEntry}
    (hcl : AdmittedEntryClosed e) (hk : e.binderBound ≤ k) :
    ∀ f ∈ e.facts, WorldHypReady (pubCtx k) f := by
  intro f hf
  unfold AdmittedEntry.facts at hf
  rcases List.mem_append.mp hf with hconst | heqn
  · obtain ⟨⟨c, ci⟩, hcMem, rfl⟩ := List.mem_map.mp hconst
    exact declarationApart_worldHypReady (hcl.1 (c, ci) hcMem)
      (Nat.le_trans (AdmittedEntry.binderCount_const_le_binderBound hcMem) hk)
  · obtain ⟨df, hdfMem, rfl⟩ := List.mem_map.mp heqn
    have hdfc := hcl.2 df hdfMem
    have hbd : AdmittedEntry.defEqBinderBound df ≤ k :=
      Nat.le_trans (AdmittedEntry.defEqBinderBound_le_binderBound hdfMem) hk
    unfold AdmittedEntry.defEqBinderBound at hbd
    exact equationApart_worldHypReady hdfc.1 hdfc.2.1 hdfc.2.2
      (Nat.le_trans (Nat.le_max_left _ _) hbd)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hbd))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hbd))

/-- Every world hypothesis of every public value, formation, and `letE`-obligation statement
built by `ArenaStatement.buildDeclStatementsWithBlocks` satisfies `WorldHypReady` whenever every
admitted entry is closed. -/
theorem buildDeclStatementsWithBlocks_worldHypReady
    {vOf : InductiveAdmission.BlockMap}
    {decls : List Mettapedia.Tools.Formats.Lean.ArenaNDJSON.ArenaDecl}
    {stmts : List PublicDeclStatement}
    (h : buildDeclStatementsWithBlocks vOf decls = .ok stmts)
    (hcl : ∀ d ∈ decls, ∀ e, AdmittedEntry.ofDeclWithBlocks vOf d = some e → AdmittedEntryClosed e) :
    ∀ s ∈ stmts,
      (∀ f ∈ s.facts, WorldHypReady (pubCtx s.bound) f) ∧
      (∀ fc, s.formation? = some fc → ∀ f ∈ fc.facts, WorldHypReady (pubCtx fc.bound) f) ∧
      (∀ lc ∈ s.letClaims, ∀ f ∈ lc.facts, WorldHypReady (pubCtx lc.factsBound) f) := by
  obtain ⟨_, hspec⟩ := buildDeclStatementsWithBlocks_spec h
  intro s hs
  obtain ⟨_, hfacts, _, hcbd, hcite, hform, hlets⟩ := hspec s hs
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    rw [hfacts] at hf
    obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
    obtain ⟨d', hd', hde⟩ := hcite e he
    exact admittedEntry_facts_worldHypReady (hcl d' hd' e hde) (hcbd _ he) f hfe
  · intro fc hfc f hf
    obtain ⟨_, hffacts, _, hfcbd, hfcite⟩ := hform fc hfc
    rw [hffacts] at hf
    obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
    obtain ⟨d', hd', hde⟩ := hfcite e he
    exact admittedEntry_facts_worldHypReady (hcl d' hd' e hde) (hfcbd _ he) f hfe
  · intro lc hlc f hf
    obtain ⟨hlfacts, _, _, _, hlcbd, hlcite⟩ := hlets.2 lc hlc
    rw [hlfacts] at hf
    obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
    obtain ⟨d', hd', hde⟩ := hlcite e he
    exact admittedEntry_facts_worldHypReady (hcl d' hd' e hde) (hlcbd _ he) f hfe

/-- Every world hypothesis of every public value, formation, and `letE`-obligation statement
built by `ArenaStatement.buildDeclStatements` (non-inductive exports) automatically satisfies
`WorldHypReady`. -/
theorem buildDeclStatements_worldHypReady
    {decls : List Mettapedia.Tools.Formats.Lean.ArenaNDJSON.ArenaDecl}
    {stmts : List PublicDeclStatement}
    (h : buildDeclStatements decls = .ok stmts) :
    ∀ s ∈ stmts,
      (∀ f ∈ s.facts, WorldHypReady (pubCtx s.bound) f) ∧
      (∀ fc, s.formation? = some fc → ∀ f ∈ fc.facts, WorldHypReady (pubCtx fc.bound) f) ∧
      (∀ lc ∈ s.letClaims, ∀ f ∈ lc.facts, WorldHypReady (pubCtx lc.factsBound) f) :=
  buildDeclStatementsWithBlocks_worldHypReady h
    (fun _ _ _ he => admittedEntryClosed_ofDeclWithBlocks_none he)

/-- Ordered list of public MM0 `TheoremDecl`s for mixed `thm` + `def` + `axiom` + `induct`
declarations (including any `letE` typing-obligation claims) given producer-chosen sort levels
`axLevels`:
- For `.inductBlock`: 0 MM0 theorems (verified by `Check.checkDecl`, while licensing `has` and
  `equation` facts for later declarations);
- Otherwise: `letClaims` first, then 2 for `thm` (Prop-formation then value), 1 for `def`, or
  1 for `axiom`. -/
def publicDeclTheoremDeclsWithLevels (stmts : List PublicDeclStatement)
    (axLevels : Lean.Name → VLevel) : List TheoremDecl :=
  stmts.flatMap fun s =>
    let letDecls := s.letClaims.map fun lc => ⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩
    let mainDecls := match s.claim with
      | .inductBlock _ _ | .quotBlock _ => []
      | _ =>
        match s.formation? with
        | some fc =>
          [⟨pubCtx fc.bound, fc.facts, fc.conclusion⟩,
           ⟨pubCtx s.bound, s.facts, s.claim.resolveTotal axLevels⟩]
        | none =>
          [⟨pubCtx s.bound, s.facts, s.claim.resolveTotal axLevels⟩]
    letDecls ++ mainDecls

/-- Checked public `TheoremDecl` list returning `none` if any `axiom` lacks a well-scoped level
in `axLevels`. -/
def publicDeclTheoremDecls? (stmts : List PublicDeclStatement)
    (axLevels : Lean.Name → Option VLevel) : Option (List TheoremDecl) := do
  let blocks ← stmts.mapM fun s => do
    let letDecls := s.letClaims.map fun lc => ⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩
    match s.claim with
    | .inductBlock _ _ | .quotBlock _ => pure letDecls
    | _ =>
      let concl ← s.claim.resolve? axLevels
      let mainDecls := match s.formation? with
        | some fc =>
          [⟨pubCtx fc.bound, fc.facts, fc.conclusion⟩,
           ⟨pubCtx s.bound, s.facts, concl⟩]
        | none =>
          [⟨pubCtx s.bound, s.facts, concl⟩]
      pure (letDecls ++ mainDecls)
  return blocks.flatten

/-- Axiom-free shorthand for `publicDeclTheoremDeclsWithLevels`. -/
def publicDeclTheoremDecls (stmts : List PublicDeclStatement) : List TheoremDecl :=
  publicDeclTheoremDeclsWithLevels stmts (fun _ => .zero)

/-! ## Checked-witness (`ProofWitness.Checks`) helpers against `leanAlphaTheory` -/

abbrev LChecks (ctx : Context) (hs : List Preterm) (pf : ProofWitness) (concl : Preterm) : Prop :=
  ProofWitness.Checks leanAlphaTheory.termSignature (fun _ => none)
    leanAlphaTheory.theoremSignature ctx hs pf concl

abbrev LChecksList (ctx : Context) (hs : List Preterm) (ps : List ProofWitness)
    (concls : List Preterm) : Prop :=
  ProofWitness.ChecksList leanAlphaTheory.termSignature (fun _ => none)
    leanAlphaTheory.theoremSignature ctx hs ps concls

theorem lchecks_weakenContext {ctx extra : Context} {hs : List Preterm}
    {pf : ProofWitness} {concl : Preterm}
    (h : LChecks ctx hs pf concl) : LChecks (ctx ++ extra) hs pf concl :=
  h.weakenContext extra

theorem lchecks_pubCtx_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {hs : List Preterm}
    {pf : ProofWitness} {concl : Preterm}
    (h : LChecks (pubCtx k₁) hs pf concl) : LChecks (pubCtx k₂) hs pf concl := by
  have heq : pubCtx k₁ ++ List.replicate (k₂ - k₁) (.bound exprSortIdx) = pubCtx k₂ := by
    rw [pubCtx_append_dummies, show k₁ + (k₂ - k₁) = k₂ by omega]
  rw [← heq]
  exact lchecks_weakenContext h

private theorem mem_of_mem_zipIdx {α : Type _} :
    ∀ {xs : List α} {start : Nat} {u : α × Nat}, u ∈ xs.zipIdx start → u.1 ∈ xs
  | [], _, _, h => by simp [List.zipIdx] at h
  | x :: xs, start, u, h => by
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | htl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx htl)

/-- Fire any zero-bound-variable axiom in `leanAlphaTheory` as a checked `ProofWitness`. -/
theorem fireReg {idx : Nat} {decl : TheoremDecl} {ctx : Context} {hs : List Preterm}
    {args : List Preterm} {ps : List ProofWitness} {hyps : List Preterm} {concl : Preterm}
    (hsig : leanAlphaTheory.theoremSignature idx = some decl)
    (hnoBound : ∀ b ∈ decl.arguments, ∀ s, b ≠ .bound s)
    (hfits : List.Forall₂ (Preterm.FitsBinder leanAlphaTheory.termSignature ctx) args decl.arguments)
    (hhyps : Substitution.substituteList (args[·]?) decl.hypotheses = some hyps)
    (hconcl : Preterm.substitute (args[·]?) decl.conclusion = some concl)
    (hps : LChecksList ctx hs ps hyps) :
    LChecks ctx hs (.theoremApp idx args ps) concl := by
  have hadm : Substitution.Admissible leanAlphaTheory.termSignature decl.arguments ctx args := by
    refine ⟨hfits, ?_⟩
    intro entry hmem s _ heq
    unfold Substitution.entries at hmem
    have hpair := mem_of_mem_zipIdx hmem
    have hbMem : entry.1.1 ∈ decl.arguments := (List.of_mem_zip hpair).1
    exact absurd (congrArg Prod.fst heq) (hnoBound _ hbMem s)
  exact .theoremApp (instantiation := ⟨hyps, concl⟩) hsig
    ⟨hadm, (Substitution.substituteList_eq_some_iff _ _ _).mp hhyps,
      (Preterm.substitute_eq_some_iff _ _ _).mp hconcl⟩ hps

/-- Fire any axiom whose sole bound variable is at position `0` (regular binders in `rest`),
checking DV conditions via `¬ Preterm.Occurs x e` on every regular arg lacking `0 ∈ deps`. -/
theorem fireOneBound {idx : Nat} {decl : TheoremDecl} {k x : Nat}
    {rest : Context} {hs : List Preterm} {restArgs : List Preterm}
    {ps : List ProofWitness} {hyps : List Preterm} {concl : Preterm}
    (hsig : leanAlphaTheory.theoremSignature idx = some decl)
    (hbind : decl.arguments = .bound exprSortIdx :: rest)
    (hrestNoBound : ∀ b ∈ rest, ∀ s, b ≠ .bound s)
    (hx : (pubCtx k)[x]? = some (.bound exprSortIdx))
    (hfits : List.Forall₂ (Preterm.FitsBinder leanAlphaTheory.termSignature (pubCtx k)) restArgs rest)
    (hdv : ∀ b e, (b, e) ∈ rest.zip restArgs → ∀ s deps, b = .regular s deps →
      0 ∉ deps → ¬ Preterm.Occurs x e)
    (hhyps : Substitution.substituteList ((Preterm.var x :: restArgs)[·]?) decl.hypotheses = some hyps)
    (hconcl : Preterm.substitute ((Preterm.var x :: restArgs)[·]?) decl.conclusion = some concl)
    (hps : LChecksList (pubCtx k) hs ps hyps) :
    LChecks (pubCtx k) hs (.theoremApp idx (.var x :: restArgs) ps) concl := by
  have hadm : Substitution.Admissible leanAlphaTheory.termSignature decl.arguments (pubCtx k)
      (.var x :: restArgs) := by
    rw [hbind]
    refine ⟨.cons (.bound hx) hfits, ?_⟩
    intro entry hmem s img heq other hoth hndep hhv
    unfold Substitution.entries at hmem hoth
    rw [List.zip_cons_cons, List.zipIdx_cons] at hmem hoth
    rcases List.mem_cons.mp hmem with rfl | hmemRest
    · simp only [Prod.mk.injEq, Binder.bound.injEq, Preterm.var.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rcases List.mem_cons.mp hoth with rfl | hothRest
      · exact hndep (by simp [Binder.DependsOn])
      · have hpair := mem_of_mem_zipIdx hothRest
        cases hoth1 : other.1.1 with
        | bound s' =>
          have hbMem : Binder.bound s' ∈ rest := by
            rw [← hoth1]
            exact (List.of_mem_zip hpair).1
          exact absurd rfl (hrestNoBound _ hbMem s')
        | regular s' deps =>
          have h0 : 0 ∉ deps := by
            intro hmem0
            exact hndep (by simp [Binder.DependsOn, hoth1, hmem0])
          have hoc := (hasVar_iff_occurs_of_groundRegular (pubCtx_ground k) hx other.1.2).mp hhv
          exact hdv other.1.1 other.1.2 hpair s' deps hoth1 h0 hoc
    · have hpair := mem_of_mem_zipIdx hmemRest
      have hbMem : entry.1.1 ∈ rest := (List.of_mem_zip hpair).1
      exact absurd (congrArg Prod.fst heq) (hrestNoBound _ hbMem s)
  exact .theoremApp (instantiation := ⟨hyps, concl⟩) hsig
    ⟨hadm, (Substitution.substituteList_eq_some_iff _ _ _).mp hhyps,
      (Preterm.substitute_eq_some_iff _ _ _).mp hconcl⟩ hps

/-- Fire any axiom whose sole bound variables are at positions `0` and `1` (`x ≠ y`),
checking DV conditions via `¬ Preterm.Occurs` on every regular arg lacking `0`/`1 ∈ deps`. -/
theorem fireTwoBound {idx : Nat} {decl : TheoremDecl} {k x y : Nat}
    {rest : Context} {hs : List Preterm} {restArgs : List Preterm}
    {ps : List ProofWitness} {hyps : List Preterm} {concl : Preterm}
    (hsig : leanAlphaTheory.theoremSignature idx = some decl)
    (hbind : decl.arguments = .bound exprSortIdx :: .bound exprSortIdx :: rest)
    (hrestNoBound : ∀ b ∈ rest, ∀ s, b ≠ .bound s)
    (hx : (pubCtx k)[x]? = some (.bound exprSortIdx))
    (hy : (pubCtx k)[y]? = some (.bound exprSortIdx))
    (hxy : x ≠ y)
    (hfits : List.Forall₂ (Preterm.FitsBinder leanAlphaTheory.termSignature (pubCtx k)) restArgs rest)
    (hdv0 : ∀ b e, (b, e) ∈ rest.zip restArgs → ∀ s deps, b = .regular s deps →
      0 ∉ deps → ¬ Preterm.Occurs x e)
    (hdv1 : ∀ b e, (b, e) ∈ rest.zip restArgs → ∀ s deps, b = .regular s deps →
      1 ∉ deps → ¬ Preterm.Occurs y e)
    (hhyps : Substitution.substituteList ((Preterm.var x :: Preterm.var y :: restArgs)[·]?) decl.hypotheses = some hyps)
    (hconcl : Preterm.substitute ((Preterm.var x :: Preterm.var y :: restArgs)[·]?) decl.conclusion = some concl)
    (hps : LChecksList (pubCtx k) hs ps hyps) :
    LChecks (pubCtx k) hs (.theoremApp idx (.var x :: .var y :: restArgs) ps) concl := by
  have hadm : Substitution.Admissible leanAlphaTheory.termSignature decl.arguments (pubCtx k)
      (.var x :: .var y :: restArgs) := by
    rw [hbind]
    refine ⟨.cons (.bound hx) (.cons (.bound hy) hfits), ?_⟩
    intro entry hmem s img heq other hoth hndep hhv
    unfold Substitution.entries at hmem hoth
    rw [List.zip_cons_cons, List.zip_cons_cons, List.zipIdx_cons, List.zipIdx_cons] at hmem hoth
    rcases List.mem_cons.mp hmem with rfl | hmem1
    · simp only [Prod.mk.injEq, Binder.bound.injEq, Preterm.var.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rcases List.mem_cons.mp hoth with rfl | hoth1
      · exact hndep (by simp [Binder.DependsOn])
      · rcases List.mem_cons.mp hoth1 with rfl | hothRest
        · have hoc := (hasVar_iff_occurs_of_groundRegular (pubCtx_ground k) hx (.var y)).mp hhv
          cases hoc; exact hxy rfl
        · have hpair := mem_of_mem_zipIdx hothRest
          cases hoth1' : other.1.1 with
          | bound s' =>
            exact absurd rfl (hrestNoBound _ (hoth1' ▸ (List.of_mem_zip hpair).1) s')
          | regular s' deps =>
            have h0 : 0 ∉ deps := fun hm => hndep (by simp [Binder.DependsOn, hoth1', hm])
            have hoc := (hasVar_iff_occurs_of_groundRegular (pubCtx_ground k) hx other.1.2).mp hhv
            exact hdv0 other.1.1 other.1.2 hpair s' deps hoth1' h0 hoc
    · rcases List.mem_cons.mp hmem1 with rfl | hmemRest
      · simp only [Prod.mk.injEq, Binder.bound.injEq, Preterm.var.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        rcases List.mem_cons.mp hoth with rfl | hoth1
        · have hoc := (hasVar_iff_occurs_of_groundRegular (pubCtx_ground k) hy (.var x)).mp hhv
          cases hoc; exact hxy rfl
        · rcases List.mem_cons.mp hoth1 with rfl | hothRest
          · exact hndep (by simp [Binder.DependsOn])
          · have hpair := mem_of_mem_zipIdx hothRest
            cases hoth1' : other.1.1 with
            | bound s' =>
              exact absurd rfl (hrestNoBound _ (hoth1' ▸ (List.of_mem_zip hpair).1) s')
            | regular s' deps =>
              have h1 : 1 ∉ deps := fun hm => hndep (by simp [Binder.DependsOn, hoth1', hm])
              have hoc := (hasVar_iff_occurs_of_groundRegular (pubCtx_ground k) hy other.1.2).mp hhv
              exact hdv1 other.1.1 other.1.2 hpair s' deps hoth1' h1 hoc
      · have hpair := mem_of_mem_zipIdx hmemRest
        exact absurd (congrArg Prod.fst heq) (hrestNoBound _ (List.of_mem_zip hpair).1 s)
  exact .theoremApp (instantiation := ⟨hyps, concl⟩) hsig
    ⟨hadm, (Substitution.substituteList_eq_some_iff _ _ _).mp hhyps,
      (Preterm.substitute_eq_some_iff _ _ _).mp hconcl⟩ hps

/-! ## Total checked proof witnesses for `Universe` and `Instantiation` -/

private theorem noBound_forall_reg {bs : Context}
    (h : bs.all (fun b => match b with | .bound _ => false | .regular _ _ => true) = true) :
    ∀ b ∈ bs, ∀ s, b ≠ .bound s := by
  intro b hb s heq
  have h1 := List.all_eq_true.mp h b hb
  rw [heq] at h1; simp at h1

theorem below_checks {ctx : Context} {hs : List Preterm} {i n : Nat} {pf : Proof}
    (h : Universe.below i n = some pf) :
    LChecks ctx hs pf (op .below [num i, num n]) := by
  induction n generalizing i pf with
  | zero => cases i <;> simp [Universe.below] at h
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Universe.below, Option.some.injEq] at h; subst pf
      exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 29 = some ⟨[.regular numSortIdx ∅], [], op .below [op .zero, op .next [.var 0]]⟩)
        (noBound_forall_reg rfl) (.cons (.regular (hasType_num n)) .nil) rfl rfl .nil
    | succ i =>
      cases hsub : Universe.below i n with
      | none => simp [Universe.below, hsub] at h
      | some p =>
        simp only [Universe.below, hsub, Option.map_some, Option.some.injEq] at h; subst pf
        exact fireReg
          (rfl : leanAlphaTheory.theoremSignature 30 = some
            ⟨[.regular numSortIdx ∅, .regular numSortIdx ∅], [op .below [.var 0, .var 1]],
              op .below [op .next [.var 0], op .next [.var 1]]⟩)
          (noBound_forall_reg rfl)
          (.cons (.regular (hasType_num i)) (.cons (.regular (hasType_num n)) .nil))
          rfl rfl (.cons (ih hsub) .nil)

theorem reflexive_checks {ctx : Context} {hs : List Preterm} {n : Nat} {a : VLevel} {pf : Proof}
    (h : Universe.reflexive n a = some pf) :
    LChecks ctx hs pf (op .equiv [num n, level a, level a]) := by
  induction a generalizing pf with
  | zero =>
    simp only [Universe.reflexive, Option.some.injEq] at h; subst pf
    exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 31 = some
        ⟨[.regular numSortIdx ∅], [], op .equiv [.var 0, op .base, op .base]⟩)
      (noBound_forall_reg rfl) (.cons (.regular (hasType_num n)) .nil) rfl rfl .nil
  | param i =>
    cases hb : Universe.below i n with
    | none => simp [Universe.reflexive, hb] at h
    | some p =>
      simp only [Universe.reflexive, hb, Option.map_some, Option.some.injEq] at h; subst pf
      exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 32 = some
          ⟨[.regular numSortIdx ∅, .regular numSortIdx ∅], [op .below [.var 0, .var 1]],
            op .equiv [.var 1, op .param [.var 0], op .param [.var 0]]⟩)
        (noBound_forall_reg rfl)
        (.cons (.regular (hasType_num i)) (.cons (.regular (hasType_num n)) .nil))
        rfl rfl (.cons (below_checks hb) .nil)
  | succ a ih =>
    cases hr : Universe.reflexive n a with
    | none => simp [Universe.reflexive, hr] at h
    | some p =>
      simp only [Universe.reflexive, hr, Option.map_some, Option.some.injEq] at h; subst pf
      exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 33 = some
          ⟨[.regular numSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅],
            [op .equiv [.var 0, .var 1, .var 2]],
            op .equiv [.var 0, op .succ [.var 1], op .succ [.var 2]]⟩)
        (noBound_forall_reg rfl)
        (.cons (.regular (hasType_num n)) (.cons (.regular (hasType_level a))
          (.cons (.regular (hasType_level a)) .nil)))
        rfl rfl (.cons (ih hr) .nil)
  | max a b iha ihb =>
    cases ha : Universe.reflexive n a with
    | none => simp [Universe.reflexive, ha] at h
    | some pa =>
      cases hb : Universe.reflexive n b with
      | none => simp [Universe.reflexive, ha, hb] at h
      | some pb =>
        simp only [Universe.reflexive, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h; subst pf
        exact fireReg
          (rfl : leanAlphaTheory.theoremSignature 34 = some
            ⟨[.regular numSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅,
              .regular levelSortIdx ∅, .regular levelSortIdx ∅],
              [op .equiv [.var 0, .var 1, .var 2], op .equiv [.var 0, .var 3, .var 4]],
              op .equiv [.var 0, op .join [.var 1, .var 3], op .join [.var 2, .var 4]]⟩)
          (noBound_forall_reg rfl)
          (.cons (.regular (hasType_num n)) (.cons (.regular (hasType_level a))
            (.cons (.regular (hasType_level a)) (.cons (.regular (hasType_level b))
              (.cons (.regular (hasType_level b)) .nil)))))
          rfl rfl (.cons (iha ha) (.cons (ihb hb) .nil))
  | imax a b iha ihb =>
    cases ha : Universe.reflexive n a with
    | none => simp [Universe.reflexive, ha] at h
    | some pa =>
      cases hb : Universe.reflexive n b with
      | none => simp [Universe.reflexive, ha, hb] at h
      | some pb =>
        simp only [Universe.reflexive, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h; subst pf
        exact fireReg
          (rfl : leanAlphaTheory.theoremSignature 35 = some
            ⟨[.regular numSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅,
              .regular levelSortIdx ∅, .regular levelSortIdx ∅],
              [op .equiv [.var 0, .var 1, .var 2], op .equiv [.var 0, .var 3, .var 4]],
              op .equiv [.var 0, op .imax [.var 1, .var 3], op .imax [.var 2, .var 4]]⟩)
          (noBound_forall_reg rfl)
          (.cons (.regular (hasType_num n)) (.cons (.regular (hasType_level a))
            (.cons (.regular (hasType_level a)) (.cons (.regular (hasType_level b))
              (.cons (.regular (hasType_level b)) .nil)))))
          rfl rfl (.cons (iha ha) (.cons (ihb hb) .nil))

theorem bit_checks {ctx : Context} {hs : List Preterm} {m : List Bool} {i : Nat}
    {b : Bool} {pf : Proof} (h : Universe.bit m i = some (b, pf)) :
    LChecks ctx hs pf (op .atBit [Universe.mask m, num i, level (if b then .succ (.param i) else .zero)]) := by
  induction m generalizing i b pf with
  | nil => simp [Universe.bit] at h
  | cons c m ih =>
    cases i with
    | zero =>
      simp only [Universe.bit, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases c
      · exact fireReg
          (rfl : leanAlphaTheory.theoremSignature 0 = some
            ⟨[.regular maskSortIdx ∅], [], op .atBit [op .off [.var 0], op .zero, op .base]⟩)
          (noBound_forall_reg rfl) (.cons (.regular (hasType_mask m)) .nil) rfl rfl .nil
      · exact fireReg
          (rfl : leanAlphaTheory.theoremSignature 1 = some
            ⟨[.regular maskSortIdx ∅], [], op .atBit [op .on [.var 0], op .zero, op .succ [op .param [op .zero]]]⟩)
          (noBound_forall_reg rfl) (.cons (.regular (hasType_mask m)) .nil) rfl rfl .nil
    | succ i =>
      cases hsub : Universe.bit m i with
      | none => simp [Universe.bit, hsub] at h
      | some res =>
        obtain ⟨act, p⟩ := res
        simp only [Universe.bit, hsub, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hch := ih hsub
        cases act <;> cases c
        · exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 2 = some
              ⟨[.regular maskSortIdx ∅, .regular numSortIdx ∅],
                [op .atBit [.var 0, .var 1, op .base]],
                op .atBit [op .off [.var 0], op .next [.var 1], op .base]⟩)
            (noBound_forall_reg rfl)
            (.cons (.regular (hasType_mask m)) (.cons (.regular (hasType_num i)) .nil))
            rfl rfl (.cons hch .nil)
        · exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 3 = some
              ⟨[.regular maskSortIdx ∅, .regular numSortIdx ∅],
                [op .atBit [.var 0, .var 1, op .base]],
                op .atBit [op .on [.var 0], op .next [.var 1], op .base]⟩)
            (noBound_forall_reg rfl)
            (.cons (.regular (hasType_mask m)) (.cons (.regular (hasType_num i)) .nil))
            rfl rfl (.cons hch .nil)
        · exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 4 = some
              ⟨[.regular maskSortIdx ∅, .regular numSortIdx ∅],
                [op .atBit [.var 0, .var 1, op .succ [op .param [.var 1]]]],
                op .atBit [op .off [.var 0], op .next [.var 1], op .succ [op .param [op .next [.var 1]]]]⟩)
            (noBound_forall_reg rfl)
            (.cons (.regular (hasType_mask m)) (.cons (.regular (hasType_num i)) .nil))
            rfl rfl (.cons hch .nil)
        · exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 5 = some
              ⟨[.regular maskSortIdx ∅, .regular numSortIdx ∅],
                [op .atBit [.var 0, .var 1, op .succ [op .param [.var 1]]]],
                op .atBit [op .on [.var 0], op .next [.var 1], op .succ [op .param [op .next [.var 1]]]]⟩)
            (noBound_forall_reg rfl)
            (.cons (.regular (hasType_mask m)) (.cons (.regular (hasType_num i)) .nil))
            rfl rfl (.cons hch .nil)

theorem raiseProof_checks {ctx : Context} {hs : List Preterm} (a : VLevel) :
    LChecks ctx hs (Universe.raiseProof a).1 (op .successor [level a, level (Universe.raiseLevel a)]) ∧
    LChecks ctx hs (Universe.raiseProof a).2 (op .positive [level (Universe.raiseLevel a)]) := by
  induction a with
  | max a b iha ihb =>
    simp only [Universe.raiseProof, Universe.raiseLevel]
    constructor
    · exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 12 = some
          ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅,
            .regular levelSortIdx ∅, .regular levelSortIdx ∅],
            [op .successor [.var 0, .var 2], op .successor [.var 1, .var 3]],
            op .successor [op .join [.var 0, .var 1], op .join [.var 2, .var 3]]⟩)
        (noBound_forall_reg rfl)
        (.cons (.regular (hasType_level a)) (.cons (.regular (hasType_level b))
          (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level _)) .nil))))
        rfl rfl (.cons iha.1 (.cons ihb.1 .nil))
    · exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 9 = some
          ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅],
            [op .positive [.var 0]], op .positive [op .join [.var 0, .var 1]]⟩)
        (noBound_forall_reg rfl)
        (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level _)) .nil))
        rfl rfl (.cons iha.2 .nil)
  | zero | param _ | succ _ | imax _ _ =>
    simp only [Universe.raiseProof, Universe.raiseLevel]
    constructor
    · exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 11 = some
          ⟨[.regular levelSortIdx ∅], [], op .successor [.var 0, op .succ [.var 0]]⟩)
        (noBound_forall_reg rfl) (.cons (.regular (hasType_level _)) .nil) rfl rfl .nil
    · exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 8 = some
          ⟨[.regular levelSortIdx ∅], [], op .positive [op .succ [.var 0]]⟩)
        (noBound_forall_reg rfl) (.cons (.regular (hasType_level _)) .nil) rfl rfl .nil

private theorem combine_sign_checks {ctx : Context} {hs : List Preterm}
    {x y : Universe.Branch} {pr : Proof}
    (hx : LChecks ctx hs x.sign (if x.pos then op .positive [level x.result] else op .vanishes [level x.result]))
    (hy : LChecks ctx hs y.sign (if y.pos then op .positive [level y.result] else op .vanishes [level y.result])) :
    LChecks ctx hs (Universe.combine x y pr).sign
      (if (Universe.combine x y pr).pos then op .positive [level (Universe.combine x y pr).result]
       else op .vanishes [level (Universe.combine x y pr).result]) := by
  cases hxp : x.pos <;> cases hyp : y.pos <;> simp only [Universe.combine, hxp, hyp, Bool.false_or, Bool.true_or, ↓reduceIte] at hx hy ⊢
  · exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 7 = some
        ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅],
          [op .vanishes [.var 0], op .vanishes [.var 1]],
          op .vanishes [op .join [.var 0, .var 1]]⟩)
      (noBound_forall_reg rfl)
      (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level _)) .nil))
      rfl rfl (.cons hx (.cons hy .nil))
  · exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 10 = some
        ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅],
          [op .positive [.var 1]], op .positive [op .join [.var 0, .var 1]]⟩)
      (noBound_forall_reg rfl)
      (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level _)) .nil))
      rfl rfl (.cons hy .nil)
  · exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 9 = some
        ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅],
          [op .positive [.var 0]], op .positive [op .join [.var 0, .var 1]]⟩)
      (noBound_forall_reg rfl)
      (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level _)) .nil))
      rfl rfl (.cons hx .nil)
  · exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 9 = some
        ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅],
          [op .positive [.var 0]], op .positive [op .join [.var 0, .var 1]]⟩)
      (noBound_forall_reg rfl)
      (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level _)) .nil))
      rfl rfl (.cons hx .nil)

theorem branch_checks {ctx : Context} {hs : List Preterm} {m : List Bool} {a : VLevel}
    {br : Universe.Branch} (h : Universe.branch m a = some br) :
    LChecks ctx hs br.proof (op .branch [Universe.mask m, level a, level br.result]) ∧
    LChecks ctx hs br.sign (if br.pos then op .positive [level br.result] else op .vanishes [level br.result]) := by
  induction a generalizing br with
  | zero =>
    simp only [Universe.branch, Option.some.injEq] at h; subst br
    constructor
    · exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 13 = some
          ⟨[.regular maskSortIdx ∅], [], op .branch [.var 0, op .base, op .base]⟩)
        (noBound_forall_reg rfl) (.cons (.regular (hasType_mask m)) .nil) rfl rfl .nil
    · exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 6 = some ⟨[], [], op .vanishes [op .base]⟩)
        (noBound_forall_reg rfl) .nil rfl rfl .nil
  | param i =>
    cases hb : Universe.bit m i with
    | none => simp [Universe.branch, hb] at h
    | some res =>
      obtain ⟨p, bp⟩ := res
      simp only [Universe.branch, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst br
      constructor
      · exact fireReg
          (rfl : leanAlphaTheory.theoremSignature 14 = some
            ⟨[.regular maskSortIdx ∅, .regular numSortIdx ∅, .regular levelSortIdx ∅],
              [op .atBit [.var 0, .var 1, .var 2]], op .branch [.var 0, op .param [.var 1], .var 2]⟩)
          (noBound_forall_reg rfl)
          (.cons (.regular (hasType_mask m)) (.cons (.regular (hasType_num i))
            (.cons (.regular (hasType_level _)) .nil)))
          rfl rfl (.cons (bit_checks hb) .nil)
      · cases p
        · exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 6 = some ⟨[], [], op .vanishes [op .base]⟩)
            (noBound_forall_reg rfl) .nil rfl rfl .nil
        · exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 8 = some
              ⟨[.regular levelSortIdx ∅], [], op .positive [op .succ [.var 0]]⟩)
            (noBound_forall_reg rfl) (.cons (.regular (hasType_level _)) .nil) rfl rfl .nil
  | succ a ih =>
    cases hx : Universe.branch m a with
    | none => simp [Universe.branch, hx] at h
    | some x =>
      simp only [Universe.branch, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst br
      obtain ⟨hxp, _⟩ := ih hx
      obtain ⟨hr1, hr2⟩ := raiseProof_checks (ctx := ctx) (hs := hs) x.result
      refine ⟨?_, hr2⟩
      exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 15 = some
          ⟨[.regular maskSortIdx ∅, .regular levelSortIdx ∅,
            .regular levelSortIdx ∅, .regular levelSortIdx ∅],
            [op .branch [.var 0, .var 1, .var 2], op .successor [.var 2, .var 3]],
            op .branch [.var 0, op .succ [.var 1], .var 3]⟩)
        (noBound_forall_reg rfl)
        (.cons (.regular (hasType_mask m)) (.cons (.regular (hasType_level a))
          (.cons (.regular (hasType_level x.result)) (.cons (.regular (hasType_level _)) .nil))))
        rfl rfl (.cons hxp (.cons hr1 .nil))
  | max a b iha ihb =>
    cases hx : Universe.branch m a with
    | none => simp [Universe.branch, hx] at h
    | some x =>
      cases hy : Universe.branch m b with
      | none => simp [Universe.branch, hx, hy] at h
      | some y =>
        simp only [Universe.branch, hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst br
        obtain ⟨hxp, hxs⟩ := iha hx
        obtain ⟨hyp, hys⟩ := ihb hy
        refine ⟨?_, combine_sign_checks hxs hys⟩
        exact fireReg
          (rfl : leanAlphaTheory.theoremSignature 16 = some
            ⟨[.regular maskSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅,
              .regular levelSortIdx ∅, .regular levelSortIdx ∅],
              [op .branch [.var 0, .var 1, .var 3], op .branch [.var 0, .var 2, .var 4]],
              op .branch [.var 0, op .join [.var 1, .var 2], op .join [.var 3, .var 4]]⟩)
          (noBound_forall_reg rfl)
          (.cons (.regular (hasType_mask m)) (.cons (.regular (hasType_level a))
            (.cons (.regular (hasType_level b)) (.cons (.regular (hasType_level x.result))
              (.cons (.regular (hasType_level y.result)) .nil)))))
          rfl rfl (.cons hxp (.cons hyp .nil))
  | imax a b iha ihb =>
    cases hx : Universe.branch m a with
    | none => simp [Universe.branch, hx] at h
    | some x =>
      cases hy : Universe.branch m b with
      | none => simp [Universe.branch, hx, hy] at h
      | some y =>
        simp only [Universe.branch, hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        obtain ⟨hxp, hxs⟩ := iha hx
        obtain ⟨hyp, hys⟩ := ihb hy
        cases hyp_pos : y.pos
        · simp only [hyp_pos] at h hys
          subst br
          constructor
          · exact fireReg
              (rfl : leanAlphaTheory.theoremSignature 17 = some
                ⟨[.regular maskSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅,
                  .regular levelSortIdx ∅, .regular levelSortIdx ∅],
                  [op .branch [.var 0, .var 1, .var 3], op .branch [.var 0, .var 2, .var 4],
                   op .vanishes [.var 4]],
                  op .branch [.var 0, op .imax [.var 1, .var 2], op .base]⟩)
              (noBound_forall_reg rfl)
              (.cons (.regular (hasType_mask m)) (.cons (.regular (hasType_level a))
                (.cons (.regular (hasType_level b)) (.cons (.regular (hasType_level x.result))
                  (.cons (.regular (hasType_level y.result)) .nil)))))
              rfl rfl (.cons hxp (.cons hyp (.cons hys .nil)))
          · exact fireReg
              (rfl : leanAlphaTheory.theoremSignature 6 = some ⟨[], [], op .vanishes [op .base]⟩)
              (noBound_forall_reg rfl) .nil rfl rfl .nil
        · simp only [hyp_pos] at h hys
          subst br
          refine ⟨?_, combine_sign_checks hxs (by simpa [hyp_pos] using hys)⟩
          exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 18 = some
              ⟨[.regular maskSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅,
                .regular levelSortIdx ∅, .regular levelSortIdx ∅],
                [op .branch [.var 0, .var 1, .var 3], op .branch [.var 0, .var 2, .var 4],
                 op .positive [.var 4]],
                op .branch [.var 0, op .imax [.var 1, .var 2], op .join [.var 3, .var 4]]⟩)
            (noBound_forall_reg rfl)
            (.cons (.regular (hasType_mask m)) (.cons (.regular (hasType_level a))
              (.cons (.regular (hasType_level b)) (.cons (.regular (hasType_level x.result))
                (.cons (.regular (hasType_level y.result)) .nil)))))
            rfl rfl (.cons hxp (.cons hyp (.cons hys .nil)))

theorem order_checks {ctx : Context} {hs : List Preterm} {steps : Nat} {a b : VLevel} {pf : Proof}
    (h : Universe.order steps a b = some pf) :
    LChecks ctx hs pf (op .le [level a, level b]) := by
  induction steps generalizing a b pf with
  | zero => simp [Universe.order] at h
  | succ n ih =>
    cases a with
    | zero =>
      simp only [Universe.order, Option.some.injEq] at h; subst pf
      exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 19 = some
          ⟨[.regular levelSortIdx ∅], [], op .le [op .base, .var 0]⟩)
        (noBound_forall_reg rfl) (.cons (.regular (hasType_level b)) .nil) rfl rfl .nil
    | max a₁ a₂ =>
      cases h1 : Universe.order n a₁ b with
      | none => simp [Universe.order, h1] at h
      | some p1 =>
        cases h2 : Universe.order n a₂ b with
        | none => simp [Universe.order, h1, h2] at h
        | some p2 =>
          simp only [Universe.order, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at h; subst pf
          exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 23 = some
              ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅],
                [op .le [.var 0, .var 2], op .le [.var 1, .var 2]],
                op .le [op .join [.var 0, .var 1], .var 2]⟩)
            (noBound_forall_reg rfl)
            (.cons (.regular (hasType_level a₁)) (.cons (.regular (hasType_level a₂))
              (.cons (.regular (hasType_level b)) .nil)))
            rfl rfl (.cons (ih h1) (.cons (ih h2) .nil))
    | param i =>
      cases b with
      | param j =>
        simp only [Universe.order] at h
        split at h
        · rename_i heq; subst heq; cases h
          exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 20 = some
              ⟨[.regular numSortIdx ∅], [], op .le [op .param [.var 0], op .param [.var 0]]⟩)
            (noBound_forall_reg rfl) (.cons (.regular (hasType_num i)) .nil) rfl rfl .nil
        · cases h
      | max b₁ b₂ =>
        cases h1 : Universe.order n (.param i) b₁ with
        | some p1 =>
          simp only [Universe.order, h1, Option.map_some, HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at h
          subst pf
          exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 24 = some
              ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅],
                [op .le [.var 0, .var 1]], op .le [.var 0, op .join [.var 1, .var 2]]⟩)
            (noBound_forall_reg rfl)
            (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level b₁))
              (.cons (.regular (hasType_level b₂)) .nil)))
            rfl rfl (.cons (ih h1) .nil)
        | none =>
          cases h2 : Universe.order n (.param i) b₂ with
          | none => simp [Universe.order, h1, h2] at h
          | some p2 =>
            simp only [Universe.order, h1, h2, Option.map_none, Option.map_some, HOrElse.hOrElse, OrElse.orElse, Option.orElse,
              Option.some.injEq] at h; subst pf
            exact fireReg
              (rfl : leanAlphaTheory.theoremSignature 25 = some
                ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅],
                  [op .le [.var 0, .var 2]], op .le [.var 0, op .join [.var 1, .var 2]]⟩)
              (noBound_forall_reg rfl)
              (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level b₁))
                (.cons (.regular (hasType_level b₂)) .nil)))
              rfl rfl (.cons (ih h2) .nil)
      | succ b' =>
        cases h1 : Universe.order n (.param i) b' with
        | none => simp [Universe.order, h1] at h
        | some p1 =>
          simp only [Universe.order, h1, Option.map_some, Option.some.injEq] at h; subst pf
          exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 22 = some
              ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅],
                [op .le [.var 0, .var 1]], op .le [.var 0, op .succ [.var 1]]⟩)
            (noBound_forall_reg rfl)
            (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level b')) .nil))
            rfl rfl (.cons (ih h1) .nil)
      | zero | imax _ _ => simp [Universe.order] at h
    | succ a' =>
      cases b with
      | max b₁ b₂ =>
        cases h1 : Universe.order n (.succ a') b₁ with
        | some p1 =>
          simp only [Universe.order, h1, Option.map_some, HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at h
          subst pf
          exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 24 = some
              ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅],
                [op .le [.var 0, .var 1]], op .le [.var 0, op .join [.var 1, .var 2]]⟩)
            (noBound_forall_reg rfl)
            (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level b₁))
              (.cons (.regular (hasType_level b₂)) .nil)))
            rfl rfl (.cons (ih h1) .nil)
        | none =>
          cases h2 : Universe.order n (.succ a') b₂ with
          | none => simp [Universe.order, h1, h2] at h
          | some p2 =>
            simp only [Universe.order, h1, h2, Option.map_none, Option.map_some, HOrElse.hOrElse, OrElse.orElse, Option.orElse,
              Option.some.injEq] at h; subst pf
            exact fireReg
              (rfl : leanAlphaTheory.theoremSignature 25 = some
                ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅],
                  [op .le [.var 0, .var 2]], op .le [.var 0, op .join [.var 1, .var 2]]⟩)
              (noBound_forall_reg rfl)
              (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level b₁))
                (.cons (.regular (hasType_level b₂)) .nil)))
              rfl rfl (.cons (ih h2) .nil)
      | succ b' =>
        cases h1 : Universe.order n a' b' with
        | none => simp [Universe.order, h1] at h
        | some p1 =>
          simp only [Universe.order, h1, Option.map_some, Option.some.injEq] at h; subst pf
          exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 21 = some
              ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅],
                [op .le [.var 0, .var 1]], op .le [op .succ [.var 0], op .succ [.var 1]]⟩)
            (noBound_forall_reg rfl)
            (.cons (.regular (hasType_level a')) (.cons (.regular (hasType_level b')) .nil))
            rfl rfl (.cons (ih h1) .nil)
      | zero | param _ | imax _ _ => simp [Universe.order] at h
    | imax a₁ a₂ =>
      cases b with
      | max b₁ b₂ =>
        cases h1 : Universe.order n (.imax a₁ a₂) b₁ with
        | some p1 =>
          simp only [Universe.order, h1, Option.map_some, HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at h
          subst pf
          exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 24 = some
              ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅],
                [op .le [.var 0, .var 1]], op .le [.var 0, op .join [.var 1, .var 2]]⟩)
            (noBound_forall_reg rfl)
            (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level b₁))
              (.cons (.regular (hasType_level b₂)) .nil)))
            rfl rfl (.cons (ih h1) .nil)
        | none =>
          cases h2 : Universe.order n (.imax a₁ a₂) b₂ with
          | none => simp [Universe.order, h1, h2] at h
          | some p2 =>
            simp only [Universe.order, h1, h2, Option.map_none, Option.map_some, HOrElse.hOrElse, OrElse.orElse, Option.orElse,
              Option.some.injEq] at h; subst pf
            exact fireReg
              (rfl : leanAlphaTheory.theoremSignature 25 = some
                ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅],
                  [op .le [.var 0, .var 2]], op .le [.var 0, op .join [.var 1, .var 2]]⟩)
              (noBound_forall_reg rfl)
              (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level b₁))
                (.cons (.regular (hasType_level b₂)) .nil)))
              rfl rfl (.cons (ih h2) .nil)
      | succ b' =>
        cases h1 : Universe.order n (.imax a₁ a₂) b' with
        | none => simp [Universe.order, h1] at h
        | some p1 =>
          simp only [Universe.order, h1, Option.map_some, Option.some.injEq] at h; subst pf
          exact fireReg
            (rfl : leanAlphaTheory.theoremSignature 22 = some
              ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅],
                [op .le [.var 0, .var 1]], op .le [.var 0, op .succ [.var 1]]⟩)
            (noBound_forall_reg rfl)
            (.cons (.regular (hasType_level _)) (.cons (.regular (hasType_level b')) .nil))
            rfl rfl (.cons (ih h1) .nil)
      | zero | param _ | imax _ _ => simp [Universe.order] at h

theorem split_checks {ctx : Context} {hs : List Preterm} {a b : VLevel} {k : Nat}
    {m : List Bool} {pf : Proof} (h : Universe.split a b k m = some pf) :
    LChecks ctx hs pf (op .split [num k, Universe.mask m, level a, level b]) := by
  induction k generalizing m pf with
  | zero =>
    cases hx : Universe.branch m a with
    | none => simp [Universe.split, hx] at h
    | some x =>
      cases hy : Universe.branch m b with
      | none => simp [Universe.split, hx, hy] at h
      | some y =>
        let steps := 2 * (Universe.weight x.result + Universe.weight y.result)
        cases hxy : Universe.order steps x.result y.result with
        | none => simp [Universe.split, hx, hy, steps, hxy] at h
        | some pxy =>
          cases hyx : Universe.order steps y.result x.result with
          | none => simp [Universe.split, hx, hy, steps, hxy, hyx] at h
          | some pyx =>
            simp only [Universe.split, hx, hy, steps, hxy, hyx, Option.bind_eq_bind, Option.bind_some,
              Option.pure_def, Option.some.injEq] at h; subst pf
            exact fireReg
              (rfl : leanAlphaTheory.theoremSignature 26 = some
                ⟨[.regular maskSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅,
                  .regular levelSortIdx ∅, .regular levelSortIdx ∅],
                  [op .branch [.var 0, .var 1, .var 3], op .branch [.var 0, .var 2, .var 4],
                   op .le [.var 3, .var 4], op .le [.var 4, .var 3]],
                  op .split [op .zero, .var 0, .var 1, .var 2]⟩)
              (noBound_forall_reg rfl)
              (.cons (.regular (hasType_mask m)) (.cons (.regular (hasType_level a))
                (.cons (.regular (hasType_level b)) (.cons (.regular (hasType_level x.result))
                  (.cons (.regular (hasType_level y.result)) .nil)))))
              rfl rfl (.cons (branch_checks hx).1 (.cons (branch_checks hy).1
                (.cons (order_checks hxy) (.cons (order_checks hyx) .nil))))
  | succ k ih =>
    cases hf : Universe.split a b k (false :: m) with
    | none => simp [Universe.split, hf] at h
    | some pf0 =>
      cases ht : Universe.split a b k (true :: m) with
      | none => simp [Universe.split, hf, ht] at h
      | some pf1 =>
        simp only [Universe.split, hf, ht, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h; subst pf
        exact fireReg
          (rfl : leanAlphaTheory.theoremSignature 27 = some
            ⟨[.regular numSortIdx ∅, .regular maskSortIdx ∅,
              .regular levelSortIdx ∅, .regular levelSortIdx ∅],
              [op .split [.var 0, op .off [.var 1], .var 2, .var 3],
               op .split [.var 0, op .on [.var 1], .var 2, .var 3]],
              op .split [op .next [.var 0], .var 1, .var 2, .var 3]⟩)
          (noBound_forall_reg rfl)
          (.cons (.regular (hasType_num k)) (.cons (.regular (hasType_mask m))
            (.cons (.regular (hasType_level a)) (.cons (.regular (hasType_level b)) .nil))))
          rfl rfl (.cons (ih hf) (.cons (ih ht) .nil))

theorem universe_prove_checks_some {ctx : Context} {hs : List Preterm} {U : Nat} {a b : VLevel}
    {pf : Proof} (h : Universe.prove U a b = some pf) :
    LChecks ctx hs pf (op .equiv [num U, level a, level b]) := by
  unfold Universe.prove at h
  split at h
  · rename_i heq
    obtain rfl := Universe.level_injective heq
    exact reflexive_checks h
  · cases hs' : Universe.split a b U [] with
    | none => simp [hs'] at h
    | some p =>
      simp only [hs', Option.map_some, Option.some.injEq] at h; subst pf
      exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 28 = some
          ⟨[.regular numSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅],
            [op .split [.var 0, op .start, .var 1, .var 2]],
            op .equiv [.var 0, .var 1, .var 2]⟩)
        (noBound_forall_reg rfl)
        (.cons (.regular (hasType_num U)) (.cons (.regular (hasType_level a))
          (.cons (.regular (hasType_level b)) .nil)))
        rfl rfl (.cons (split_checks hs') .nil)

/-- **Total checked universe proof synthesis**: for any well-formed equivalent universe levels
`a ≈ b` under `U`, `Universe.prove U a b` succeeds and produces a `ProofWitness` checked
against `leanAlphaTheory`. -/
def universeProveTotal (U : Nat) (a b : VLevel)
    (ha : a.WF U) (hb : b.WF U) (heq : a ≈ b) : Proof :=
  (Universe.prove U a b).get ((Universe.prove_iff U a b).mpr ⟨ha, hb, heq⟩)

theorem universeProveTotal_checks {ctx : Context} {hs : List Preterm} {U : Nat} {a b : VLevel}
    (ha : a.WF U) (hb : b.WF U) (heq : a ≈ b) :
    LChecks ctx hs (universeProveTotal U a b ha hb heq) (op .equiv [num U, level a, level b]) :=
  universe_prove_checks_some (Option.some_get _).symm

/-- Total checked `sameLevels` witness synthesis for lists of well-formed equivalent levels. -/
def levelListTotal (U : Nat) : (ls ms : List VLevel) →
    (∀ l ∈ ls, l.WF U) → (∀ m ∈ ms, m.WF U) → List.Forall₂ (· ≈ ·) ls ms → Proof
  | [], [], _, _, _ => fire .levelsNil [num U]
  | a :: xs, b :: ys, hls, hms, heq =>
    have hcons := List.forall₂_cons.mp heq
    fire .levelsCons [num U, num xs.length, level a, level b, levels xs, levels ys]
      [universeProveTotal U a b (hls a (List.mem_cons_self ..)) (hms b (List.mem_cons_self ..)) hcons.1,
       levelListTotal U xs ys
         (fun l hl => hls l (List.mem_cons_of_mem _ hl))
         (fun m hm => hms m (List.mem_cons_of_mem _ hm)) hcons.2]
  | [], _ :: _, _, _, heq => absurd heq (by simp)
  | _ :: _, [], _, _, heq => absurd heq (by simp)

theorem levelListTotal_checks {ctx : Context} {hs : List Preterm} {U : Nat}
    {ls ms : List VLevel}
    (hls : ∀ l ∈ ls, l.WF U) (hms : ∀ m ∈ ms, m.WF U) (heq : List.Forall₂ (· ≈ ·) ls ms) :
    LChecks ctx hs (levelListTotal U ls ms hls hms heq)
      (op .sameLevels [num U, num ls.length, levels ls, levels ms]) := by
  induction ls generalizing ms with
  | nil =>
    cases ms with
    | cons _ _ => cases heq
    | nil =>
      exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 36 = some
          ⟨[.regular numSortIdx ∅], [], op .sameLevels [.var 0, op .zero, op .nil, op .nil]⟩)
        (noBound_forall_reg rfl) (.cons (.regular (hasType_num U)) .nil) rfl rfl .nil
  | cons a xs ih =>
    cases ms with
    | nil => cases heq
    | cons b ys =>
      have hcons := List.forall₂_cons.mp heq
      exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 37 = some
          ⟨[.regular numSortIdx ∅, .regular numSortIdx ∅, .regular levelSortIdx ∅,
            .regular levelSortIdx ∅, .regular levelsSortIdx ∅, .regular levelsSortIdx ∅],
            [op .equiv [.var 0, .var 2, .var 3], op .sameLevels [.var 0, .var 1, .var 4, .var 5]],
            op .sameLevels [.var 0, op .next [.var 1], op .cons [.var 2, .var 4], op .cons [.var 3, .var 5]]⟩)
        (noBound_forall_reg rfl)
        (.cons (.regular (hasType_num U)) (.cons (.regular (hasType_num xs.length))
          (.cons (.regular (hasType_level a)) (.cons (.regular (hasType_level b))
            (.cons (.regular (hasType_levels xs)) (.cons (.regular (hasType_levels ys)) .nil))))))
        rfl rfl
        (.cons (universeProveTotal_checks _ _ hcons.1)
          (.cons (ih (fun l hl => hls l (List.mem_cons_of_mem _ hl))
                     (fun m hm => hms m (List.mem_cons_of_mem _ hm)) hcons.2) .nil))

theorem select_checks {ctx : Context} {hs : List Preterm} (ls : List VLevel) (i : Nat) :
    LChecks ctx hs (Instantiation.select ls i) (op .select [levels ls, num i, level (ls.getD i .zero)]) := by
  induction ls generalizing i with
  | nil =>
    exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 38 = some
        ⟨[.regular numSortIdx ∅], [], op .select [op .nil, .var 0, op .base]⟩)
      (noBound_forall_reg rfl) (.cons (.regular (hasType_num i)) .nil) rfl rfl .nil
  | cons a xs ih =>
    cases i with
    | zero =>
      exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 39 = some
          ⟨[.regular levelSortIdx ∅, .regular levelsSortIdx ∅], [],
            op .select [op .cons [.var 0, .var 1], op .zero, .var 0]⟩)
        (noBound_forall_reg rfl)
        (.cons (.regular (hasType_level a)) (.cons (.regular (hasType_levels xs)) .nil))
        rfl rfl .nil
    | succ i =>
      exact fireReg
        (rfl : leanAlphaTheory.theoremSignature 40 = some
          ⟨[.regular numSortIdx ∅, .regular levelSortIdx ∅,
            .regular levelSortIdx ∅, .regular levelsSortIdx ∅],
            [op .select [.var 3, .var 0, .var 2]],
            op .select [op .cons [.var 1, .var 3], op .next [.var 0], .var 2]⟩)
        (noBound_forall_reg rfl)
        (.cons (.regular (hasType_num i)) (.cons (.regular (hasType_level a))
          (.cons (.regular (hasType_level (xs.getD i .zero))) (.cons (.regular (hasType_levels xs)) .nil))))
        rfl rfl (.cons (ih i) .nil)

theorem universeProof_checks {ctx : Context} {hs : List Preterm} (ls : List VLevel) (l : VLevel) :
    LChecks ctx hs (Instantiation.universeProof ls l) (mkInst (levels ls) (level l) (level (l.inst ls))) := by
  induction l with
  | zero =>
    exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 41 = some
        ⟨[.regular levelsSortIdx ∅], [], mkInst (.var 0) (op .base) (op .base)⟩)
      (noBound_forall_reg rfl) (.cons (.regular (hasType_levels ls)) .nil) rfl rfl .nil
  | param i =>
    exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 42 = some
        ⟨[.regular levelsSortIdx ∅, .regular numSortIdx ∅, .regular levelSortIdx ∅],
          [op .select [.var 0, .var 1, .var 2]], mkInst (.var 0) (op .param [.var 1]) (.var 2)⟩)
      (noBound_forall_reg rfl)
      (.cons (.regular (hasType_levels ls)) (.cons (.regular (hasType_num i))
        (.cons (.regular (hasType_level (ls.getD i .zero))) .nil)))
      rfl rfl (.cons (select_checks ls i) .nil)
  | succ a ih =>
    exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 43 = some
        ⟨[.regular levelsSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅],
          [mkInst (.var 0) (.var 1) (.var 2)],
          mkInst (.var 0) (op .succ [.var 1]) (op .succ [.var 2])⟩)
      (noBound_forall_reg rfl)
      (.cons (.regular (hasType_levels ls)) (.cons (.regular (hasType_level a))
        (.cons (.regular (hasType_level (a.inst ls))) .nil)))
      rfl rfl (.cons ih .nil)
  | max a b iha ihb =>
    exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 44 = some
        ⟨[.regular levelsSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅,
          .regular levelSortIdx ∅, .regular levelSortIdx ∅],
          [mkInst (.var 0) (.var 1) (.var 2), mkInst (.var 0) (.var 3) (.var 4)],
          mkInst (.var 0) (op .join [.var 1, .var 3]) (op .join [.var 2, .var 4])⟩)
      (noBound_forall_reg rfl)
      (.cons (.regular (hasType_levels ls)) (.cons (.regular (hasType_level a))
        (.cons (.regular (hasType_level (a.inst ls))) (.cons (.regular (hasType_level b))
          (.cons (.regular (hasType_level (b.inst ls))) .nil)))))
      rfl rfl (.cons iha (.cons ihb .nil))
  | imax a b iha ihb =>
    exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 45 = some
        ⟨[.regular levelsSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅,
          .regular levelSortIdx ∅, .regular levelSortIdx ∅],
          [mkInst (.var 0) (.var 1) (.var 2), mkInst (.var 0) (.var 3) (.var 4)],
          mkInst (.var 0) (op .imax [.var 1, .var 3]) (op .imax [.var 2, .var 4])⟩)
      (noBound_forall_reg rfl)
      (.cons (.regular (hasType_levels ls)) (.cons (.regular (hasType_level a))
        (.cons (.regular (hasType_level (a.inst ls))) (.cons (.regular (hasType_level b))
          (.cons (.regular (hasType_level (b.inst ls))) .nil)))))
      rfl rfl (.cons iha (.cons ihb .nil))

theorem listProof_checks {ctx : Context} {hs : List Preterm} (ls xs : List VLevel) :
    LChecks ctx hs (Instantiation.listProof ls xs)
      (mkInstList (levels ls) (levels xs) (levels (xs.map (·.inst ls)))) := by
  induction xs with
  | nil =>
    exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 46 = some
        ⟨[.regular levelsSortIdx ∅], [], mkInstList (.var 0) (op .nil) (op .nil)⟩)
      (noBound_forall_reg rfl) (.cons (.regular (hasType_levels ls)) .nil) rfl rfl .nil
  | cons a xs ih =>
    exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 47 = some
        ⟨[.regular levelsSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅,
          .regular levelsSortIdx ∅, .regular levelsSortIdx ∅],
          [mkInst (.var 0) (.var 1) (.var 2), mkInstList (.var 0) (.var 3) (.var 4)],
          mkInstList (.var 0) (op .cons [.var 1, .var 3]) (op .cons [.var 2, .var 4])⟩)
      (noBound_forall_reg rfl)
      (.cons (.regular (hasType_levels ls)) (.cons (.regular (hasType_level a))
        (.cons (.regular (hasType_level (a.inst ls))) (.cons (.regular (hasType_levels xs))
          (.cons (.regular (hasType_levels (xs.map (·.inst ls)))) .nil)))))
      rfl rfl (.cons (universeProof_checks ls a) (.cons ih .nil))

/-! ## Total checked `instExpr` witness for binder-apart encoded expressions -/

/-- Construct a `core.mm0` proof of `instExpr ls (apartTerm σ next e).1 (apartTerm σ next (e.instL ls)).1`,
using the exact globally distinct binders allocated by `apartTerm`. Never fails DV checks! -/
def instExprProofApartAux (ls : List VLevel) (σ : Nat → Term) (next : Nat) : VExpr → Proof
  | .bvar i => fire .instVar [σ i, levels ls]
  | .sort a => fire .instSort [levels ls, level a, level (a.inst ls)] [Instantiation.universeProof ls a]
  | .const c xs =>
    fire .instConst [levels ls, encodeName c, levels xs, levels (xs.map (·.inst ls))]
      [Instantiation.listProof ls xs]
  | .app f a =>
    let (tf, _) := apartTerm σ next f
    let (tf', _) := apartTerm σ next (f.instL ls)
    let (ta, _) := apartTerm σ next a
    let (ta', _) := apartTerm σ next (a.instL ls)
    fire .instApp [levels ls, tf, tf', ta, ta']
      [instExprProofApartAux ls σ next f, instExprProofApartAux ls σ next a]
  | .lam A b =>
    let (tA, _) := apartTerm σ (next + 1) A
    let (tA', _) := apartTerm σ (next + 1) (A.instL ls)
    let σ' := bind (.var next) σ
    let (tb, _) := apartTerm σ' (next + 1) b
    let (tb', _) := apartTerm σ' (next + 1) (b.instL ls)
    fire .instLam [.var next, levels ls, tA, tA', tb, tb']
      [instExprProofApartAux ls σ (next + 1) A, instExprProofApartAux ls σ' (next + 1) b]
  | .forallE A b =>
    let (tA, _) := apartTerm σ (next + 1) A
    let (tA', _) := apartTerm σ (next + 1) (A.instL ls)
    let σ' := bind (.var next) σ
    let (tb, _) := apartTerm σ' (next + 1) b
    let (tb', _) := apartTerm σ' (next + 1) (b.instL ls)
    fire .instPi [.var next, levels ls, tA, tA', tb, tb']
      [instExprProofApartAux ls σ (next + 1) A, instExprProofApartAux ls σ' (next + 1) b]

def instExprProofApart (ls : List VLevel) (e : VExpr) : Proof :=
  instExprProofApartAux ls (fun _ => .var 1) 1 e

theorem hasType_apartTerm {k m next : Nat} {σ : Nat → Term} {e : VExpr}
    (hnext : 1 ≤ next) (hcl : e.ClosedN m)
    (hσ : ∀ i < m, ∃ v, σ i = .var v ∧ 1 ≤ v ∧ v < next)
    (hk : next + binderCount e ≤ k + 1) :
    LHasType (pubCtx k) (apartTerm σ next e).1 exprSortIdx := by
  have hσIn : ∀ i < m, AllVarsIn 1 next (σ i) := fun i hi => by
    obtain ⟨v, hv, h1, h2⟩ := hσ i hi; rw [hv]; exact ⟨h1, h2⟩
  exact (instReady_of_apartExpr (apartTerm_apartExpr hnext hcl hσ)
    (allVarsIn_mono le_rfl hk (apartTerm_allVarsIn hnext hcl hσIn))).hasType

theorem instExprProofApartAux_checks {k m next : Nat} {hs : List Preterm}
    (ls : List VLevel) {σ : Nat → Term} {e : VExpr}
    (hnext : 1 ≤ next) (hcl : e.ClosedN m)
    (hσ : ∀ i < m, ∃ v, σ i = .var v ∧ 1 ≤ v ∧ v < next)
    (hk : next + binderCount e ≤ k + 1) :
    LChecks (pubCtx k) hs (instExprProofApartAux ls σ next e)
      (mkInstExpr (levels ls) (apartTerm σ next e).1 (apartTerm σ next (e.instL ls)).1) := by
  have hσIn : ∀ i < m, AllVarsIn 1 next (σ i) := fun i hi => by
    obtain ⟨v, hv, h1, h2⟩ := hσ i hi; rw [hv]; exact ⟨h1, h2⟩
  induction e generalizing σ m next with
  | bvar i =>
    obtain ⟨v, hv, h1, h2⟩ := hσ i hcl
    simp only [instExprProofApartAux, apartTerm, VExpr.instL, hv]
    exact fireOneBound
      (rfl : leanAlphaTheory.theoremSignature 48 = some
        ⟨[.bound exprSortIdx, .regular levelsSortIdx ∅], [], mkInstExpr (.var 1) (.var 0) (.var 0)⟩)
      rfl (noBound_forall_reg rfl) (pubCtx_bound h1 (by simp [binderCount] at hk; omega))
      (.cons (.regular (hasType_levels ls)) .nil)
      (fun b e hm s deps _ _ => by
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨_, rfl⟩ := hm
        intro hoc
        exact not_occurs_of_allVarsIn_lt (allVarsIn_levels (v + 1) (v + 1) ls) (by omega)
          ((occurs_iff_pretermOccurs _ _).mpr hoc))
      rfl rfl .nil
  | sort a =>
    exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 49 = some
        ⟨[.regular levelsSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅],
          [mkInst (.var 0) (.var 1) (.var 2)],
          mkInstExpr (.var 0) (mkUniv (.var 1)) (mkUniv (.var 2))⟩)
      (noBound_forall_reg rfl)
      (.cons (.regular (hasType_levels ls)) (.cons (.regular (hasType_level a))
        (.cons (.regular (hasType_level (a.inst ls))) .nil)))
      rfl rfl (.cons (universeProof_checks ls a) .nil)
  | const c xs =>
    exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 50 = some
        ⟨[.regular levelsSortIdx ∅, .regular nameSortIdx ∅,
          .regular levelsSortIdx ∅, .regular levelsSortIdx ∅],
          [mkInstList (.var 0) (.var 2) (.var 3)],
          mkInstExpr (.var 0) (mkConst (.var 1) (.var 2)) (mkConst (.var 1) (.var 3))⟩)
      (noBound_forall_reg rfl)
      (.cons (.regular (hasType_levels ls)) (.cons (.regular (hasType_encodeName c))
        (.cons (.regular (hasType_levels xs)) (.cons (.regular (hasType_levels (xs.map (·.inst ls)))) .nil))))
      rfl rfl (.cons (listProof_checks ls xs) .nil)
  | app f a ihf iha =>
    simp only [VExpr.ClosedN] at hcl
    simp only [binderCount] at hk
    have hf1 := ihf hnext hcl.1 hσ (by omega) hσIn
    have ha1 := iha hnext hcl.2 hσ (by omega) hσIn
    have htf := hasType_apartTerm (k := k) hnext hcl.1 hσ (by omega)
    have htf' := hasType_apartTerm (k := k) hnext (hcl.1.instL (ls := ls)) hσ (by rw [binderCount_instL]; omega)
    have hta := hasType_apartTerm (k := k) hnext hcl.2 hσ (by omega)
    have hta' := hasType_apartTerm (k := k) hnext (hcl.2.instL (ls := ls)) hσ
      (by rw [binderCount_instL]; omega)
    simp only [instExprProofApartAux, apartTerm, VExpr.instL]
    exact fireReg
      (rfl : leanAlphaTheory.theoremSignature 51 = some
        ⟨[.regular levelsSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅,
          .regular exprSortIdx ∅, .regular exprSortIdx ∅],
          [mkInstExpr (.var 0) (.var 1) (.var 2), mkInstExpr (.var 0) (.var 3) (.var 4)],
          mkInstExpr (.var 0) (mkApp (.var 1) (.var 3)) (mkApp (.var 2) (.var 4))⟩)
      (noBound_forall_reg rfl)
      (.cons (.regular (hasType_levels ls)) (.cons (.regular htf)
        (.cons (.regular htf') (.cons (.regular hta) (.cons (.regular hta') .nil)))))
      rfl rfl (.cons hf1 (.cons ha1 .nil))
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [VExpr.ClosedN] at hcl
    simp only [binderCount] at hk
    have hxB : (pubCtx k)[next]? = some (.bound exprSortIdx) := pubCtx_bound (by omega) (by omega)
    have hσA : ∀ i < m, ∃ v, σ i = .var v ∧ 1 ≤ v ∧ v < next + 1 := fun i hi => by
      obtain ⟨v, hv, h1, h2⟩ := hσ i hi; exact ⟨v, hv, h1, by omega⟩
    have hσInA : ∀ i < m, AllVarsIn 1 (next + 1) (σ i) := fun i hi =>
      allVarsIn_mono le_rfl (by omega) (hσIn i hi)
    have hσ' : ∀ i < m + 1, ∃ v, bind (.var next) σ i = .var v ∧ 1 ≤ v ∧ v < next + 1 := by
      rintro (_ | i) hi
      · exact ⟨next, rfl, by omega, by omega⟩
      · obtain ⟨v, hv, h1, h2⟩ := hσ i (by omega); exact ⟨v, hv, h1, by omega⟩
    have hσIn' : ∀ i < m + 1, AllVarsIn 1 (next + 1) (bind (.var next) σ i) := fun i hi => by
      obtain ⟨v, hv, h1, h2⟩ := hσ' i hi; rw [hv]; exact ⟨h1, h2⟩
    have hA1 := ihA (next := next + 1) (by omega) hcl.1 hσA (by omega) hσInA
    have hb1 := ihb (next := next + 1) (by omega) hcl.2 hσ' (by omega) hσIn'
    have htA := hasType_apartTerm (k := k) (next := next + 1) (by omega) hcl.1 hσA (by omega)
    have htA' := hasType_apartTerm (k := k) (next := next + 1) (by omega) (hcl.1.instL (ls := ls)) hσA
      (by rw [binderCount_instL]; omega)
    have htb := hasType_apartTerm (k := k) (next := next + 1) (by omega) hcl.2 hσ' (by omega)
    have htb' := hasType_apartTerm (k := k) (next := next + 1) (by omega) (hcl.2.instL (ls := ls)) hσ'
      (by rw [binderCount_instL]; omega)
    have hnoA : ¬ Preterm.Occurs next (apartTerm σ (next + 1) A).1 := fun h =>
      apartTerm_not_occurs (Nat.lt_succ_self next) hcl.1
        (fun i hi => not_occurs_of_allVarsIn_ge (hσIn i hi) le_rfl)
        ((occurs_iff_pretermOccurs _ _).mpr h)
    have hnoA' : ¬ Preterm.Occurs next (apartTerm σ (next + 1) (A.instL ls)).1 := fun h =>
      apartTerm_not_occurs (Nat.lt_succ_self next) hcl.1.instL
        (fun i hi => not_occurs_of_allVarsIn_ge (hσIn i hi) le_rfl)
        ((occurs_iff_pretermOccurs _ _).mpr h)
    have hnoLs : ¬ Preterm.Occurs next (levels ls) := fun h =>
      not_occurs_of_allVarsIn_lt (allVarsIn_levels (next + 1) (next + 1) ls) (by omega)
        ((occurs_iff_pretermOccurs _ _).mpr h)
    have hdv : ∀ bd arg,
        (bd, arg) ∈ ([Binder.regular levelsSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅,
          .regular exprSortIdx {0}, .regular exprSortIdx {0}]).zip
          [levels ls, (apartTerm σ (next + 1) A).1, (apartTerm σ (next + 1) (A.instL ls)).1,
            (apartTerm (bind (.var next) σ) (next + 1) b).1,
            (apartTerm (bind (.var next) σ) (next + 1) (b.instL ls)).1] →
        ∀ s deps, bd = .regular s deps → 0 ∉ deps → ¬ Preterm.Occurs next arg := by
      intro bd arg hm s deps hbd h0
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnoLs
      · exact hnoA
      · exact hnoA'
      · cases hbd; exact absurd (by simp) h0
      · cases hbd; exact absurd (by simp) h0
    simp only [instExprProofApartAux, apartTerm, VExpr.instL]
    first
    | exact fireOneBound
        (rfl : leanAlphaTheory.theoremSignature 52 = some
          ⟨[.bound exprSortIdx, .regular levelsSortIdx ∅, .regular exprSortIdx ∅,
            .regular exprSortIdx ∅, .regular exprSortIdx {0}, .regular exprSortIdx {0}],
            [mkInstExpr (.var 1) (.var 2) (.var 3), mkInstExpr (.var 1) (.var 4) (.var 5)],
            mkInstExpr (.var 1) (mkLam (.var 0) (.var 2) (.var 4)) (mkLam (.var 0) (.var 3) (.var 5))⟩)
        rfl (noBound_forall_reg rfl) hxB
        (.cons (.regular (hasType_levels ls)) (.cons (.regular htA)
          (.cons (.regular htA') (.cons (.regular htb) (.cons (.regular htb') .nil)))))
        hdv rfl rfl (.cons hA1 (.cons hb1 .nil))
    | exact fireOneBound
        (rfl : leanAlphaTheory.theoremSignature 53 = some
          ⟨[.bound exprSortIdx, .regular levelsSortIdx ∅, .regular exprSortIdx ∅,
            .regular exprSortIdx ∅, .regular exprSortIdx {0}, .regular exprSortIdx {0}],
            [mkInstExpr (.var 1) (.var 2) (.var 3), mkInstExpr (.var 1) (.var 4) (.var 5)],
            mkInstExpr (.var 1) (mkPi (.var 0) (.var 2) (.var 4)) (mkPi (.var 0) (.var 3) (.var 5))⟩)
        rfl (noBound_forall_reg rfl) hxB
        (.cons (.regular (hasType_levels ls)) (.cons (.regular htA)
          (.cons (.regular htA') (.cons (.regular htb) (.cons (.regular htb') .nil)))))
        hdv rfl rfl (.cons hA1 (.cons hb1 .nil))

/-- **Total checked level-instantiation witness on `exprApart`**:
never fails `instLam`/`instPi` DV checks for ANY closed `VExpr` (including nested domain binders). -/
theorem instExprProofApart_checks {k : Nat} {hs : List Preterm} (ls : List VLevel) {e : VExpr}
    (hcl : e.ClosedN 0) (hk : binderCount e ≤ k) :
    LChecks (pubCtx k) hs (instExprProofApart ls e)
      (mkInstExpr (levels ls) (exprApart e) (exprApart (e.instL ls))) :=
  instExprProofApartAux_checks ls le_rfl hcl (fun _ h => absurd h (Nat.not_lt_zero _)) (by omega)

#print axioms exprApart_instReady
#print axioms declarationApart_worldHypReady
#print axioms equationApart_worldHypReady
#print axioms buildStatements_worldHypReady
#print axioms buildStatements_formation_worldHypReady
#print axioms universeProveTotal_checks
#print axioms levelListTotal_checks
#print axioms instExprProofApart_checks

end Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
