module

public import Mettapedia.Languages.MM0.RuleModuleSourceDefs
public import Mettapedia.Languages.MM0.RuleModuleSourceSlice01
public import Mettapedia.Languages.MM0.RuleModuleSourceSlice02
public import Mettapedia.Languages.MM0.RuleModuleSourceSlice03
public import Mettapedia.Languages.MM0.RuleModuleSourceSlice04
public import Mettapedia.Languages.MM0.RuleModuleSourceSlice05
public import Mettapedia.Languages.MM0.RuleModuleSourceSlice06
public import Mettapedia.Languages.MM0.RuleModuleSourceSlice07
public import Mettapedia.Languages.MM0.RuleModuleSourceSlice08
public import Mettapedia.Languages.MM0.RuleModuleSourceSlice09
public import Mettapedia.Languages.MM0.RuleModuleSourceSlice10
public import Mettapedia.Languages.MM0.RuleModuleSourceSlice11
public import Mettapedia.Languages.MM0.RuleModuleSourceSlice12
public import Mettapedia.Languages.MM0.RuleModuleSourceSemRefine
public import Mettapedia.Languages.MM0.RuleModuleSourceMmbRefine

@[expose] public section

/-!
# Full Source-Bound Soundness Capstone for `MM0Kernel.module`

Assembles all 12 slices covering **every single one of the 1,129 rewrite rules** (and **all 386
judgment heads**, with `| _, _, _ => False` catch-all and zero `True` fallbacks) of the literal
`Mettapedia/metta/gslt/module/MM0Kernel.module` file loaded via `#module_file`
(`MM0KernelSource.MM0Kernel.module`, zero hand-copied rules), and transfers soundness end-to-end
through `ModuleReading` onto **all 4 accepted MM0 soundness pillars**:

1. **Full 1,129/1,129 Coverage & T1 Transfer**:
   - `mm0_all_1129_covered : ∀ i : Fin mm0Rows.length, i ∈ all1129Idxs` (`decide +kernel`).
   - `mm0_all_rows_sound {Rel} : ∀ i : Fin mm0Rows.length, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)`.
   - `mm0_derives_sound`, `mm0_closure_sound` (T1 set-store closure), and
     `mm0_terminal_run_sound` (T1 disciplined terminal runs).
2. **Pillar 1 — Exact `RuleModuleBindings` Soundness**:
   - Direct `#module_file` `Derives` bridges onto `NatInc`, `NatPred`, `NatAdd`, `NatCmp`,
     `NatEq`, `NatLt`, `DsPush`, `DsOr`, `DsAnd`, `DsAndnot`, `DsEq`, `DsSingle`, `DsMask`,
     `DsBelow`, `NsEq`, and `DepsEq`.
3. **Pillar 2 — Typed Holes & Anti-Circularity (`RuleModuleHoleSoundness`)**:
   - Direct `#module_file` `Derives` bridges onto `nsHas`, `nsSingle`, `nsUnion`, and
     `thy.fill-hole` anti-circularity (`mm0_derives_thyFillHole_ok_acyclic`,
     `mm0_terminal_run_thyFillHole_ok_acyclic`), pairing directly with `fillHoleGuard_refuses_self`,
     `fillHoleGuard_refuses_transitive`, `mm0_discharge_all`, `mm0_discharge_acyclic_chain`, and
     `mm0_sorry_subgoal_cut`.
4. **Pillar 3 — Phase B Semantic Route (`RuleModuleSemanticSoundness`)**:
   - Direct `#module_file` `Derives` bridges for `thy.empty` and all 5 admissions
     `sem.admit-{sort,term,def,axiom,thm}`, composing multi-step `SourceSemRun` onto
     `semRun_from_empty_wellFormed` and `semRun_from_empty_theorem_derives` →
     `Kernel.Theory.WellFormed`, `Kernel.Admission.Authorized`, `Kernel.ProofWitness.Checks`,
     `Kernel.Derives`, and `Kernel.Preterm.IsStatement` (plus T1 terminal-run transfer).
5. **Pillar 4 — Phase A Strict MMB Route (`RuleModuleSoundness`)**:
   - Direct `#module_file` `Derives` bridges for `mmb.stmt-sort`, `mmb.term-precheck`,
     `mmb.stmt-term-prim`, `mmb.def-begin`, `mmb.step-proofs`, `mmb.def-finish`,
     `mmb.thm-precheck`, `mmb.thm-begin`, `mmb.thm-finish`, and `mmb.finish-file`, composing
     `SourceMmbVerify` onto `kmVerify` and `kmVerify_strict_theorem_derives` →
     `KernelDeclarations`, `Statements.theoremDecl`, and `Kernel.Derives` (strictly refusing
     `pc.sorry`, `pc.bad`, `pc.err`, `uc.bad`, `uc.err`, plus T1 terminal-run transfer).
6. **Positive & Negative Controls Directly on Literal `#module_file`**:
   - Positive Control 1: literal `#module_file` Phase B run (`thy.empty` → `sem.admit-sort` →
     `sem.admit-thm`) inhabiting `Kernel.Derives` via `sourceSemRun_from_empty_theorem_derives`.
   - Positive Control 2: literal `#module_file` Phase A strict MMB 2-statement file verification
     (`[sort, theoremDecl [.ref 0, .hyp, .ref 1]]`) inhabiting `KernelDeclarations` +
     `Kernel.Derives` via `sourceMmbVerify_strict_theorem_derives` (zero axioms).
   - Negative Control 1: strict-mode `pc.sorry` unprovable under `Derives mm0Rule Set.univ`.
   - Negative Control 2: circular `thy.fill-hole` self-fill unprovable under `Derives mm0Rule Set.univ`.
   - Negative Control 3: partial `nat.pred(nat.z)` unprovable under `Derives mm0Rule Set.univ`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSoundness

open Mettapedia.Logic.LP (Term Atom Subst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreSyntax
  (consequence Discipline DisciplinedStep TerminalWith Determinate)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore
  (AskTiming)
open Mettapedia.Languages.MM0.Kernel (SortInfo)
open Mettapedia.Languages.MM0.Formats.MMB
  (ExprType UnifyCmd ProofCmd TermEntry ThmEntry Tables Statement Mode State)
open Mettapedia.Languages.MM0.MeTTa.MMBStateScopeSoundness (dummySorts)
open Mettapedia.Languages.MM0.MeTTa.ExecutedSoundness (KernelDeclarations precedingTables)
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSemanticSoundness
  (SemExpr SemBinder SemCtx SemDefBody SemProofW SemAdmission SemThy
   semAdmit semRun semRun_from_empty_wellFormed semRun_from_empty_theorem_derives)
open Mettapedia.Languages.MM0.RuleModuleSoundness
  (KPCmd KStatement kmRun kmVerify kmVerify_strict_theorem_derives)
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
open Mettapedia.Languages.MM0.RuleModuleSourceDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSlice01
open Mettapedia.Languages.MM0.RuleModuleSourceSlice02
open Mettapedia.Languages.MM0.RuleModuleSourceSlice03
open Mettapedia.Languages.MM0.RuleModuleSourceSlice04
open Mettapedia.Languages.MM0.RuleModuleSourceSlice05
open Mettapedia.Languages.MM0.RuleModuleSourceSlice06
open Mettapedia.Languages.MM0.RuleModuleSourceSlice07
open Mettapedia.Languages.MM0.RuleModuleSourceSlice08
open Mettapedia.Languages.MM0.RuleModuleSourceSlice09
open Mettapedia.Languages.MM0.RuleModuleSourceSlice10
open Mettapedia.Languages.MM0.RuleModuleSourceSlice11
open Mettapedia.Languages.MM0.RuleModuleSourceSlice12
open Mettapedia.Languages.MM0.RuleModuleSourceSemRefine
open Mettapedia.Languages.MM0.RuleModuleSourceMmbRefine

abbrev MM0Term := FTerm (Fin mm0Rows.length)
abbrev MM0Atom := FAtom (Fin mm0Rows.length)
abbrev MM0Subst := FSubst (Fin mm0Rows.length)

/-! ## Section 1: Complete 1,129/1,129 Coverage, Full-Module Soundness, and T1 Transfer -/

/-- Concatenation of all 12 slice index lists (`0..1128`, all 1,129 rules). -/
def all1129Idxs : List (Fin mm0Rows.length) :=
  slice01Idxs ++ slice02Idxs ++ slice03Idxs ++ slice04Idxs ++
  slice05Idxs ++ slice06Idxs ++ slice07Idxs ++ slice08Idxs ++
  slice09Idxs ++ slice10Idxs ++ slice11Idxs ++ slice12Idxs

/-- Kernel-checked O(N) certificate that `all1129Idxs` enumerates `[0, 1, …, 1128]` verbatim. -/
theorem all1129Idxs_vals : all1129Idxs.map Fin.val = List.range 1129 := by
  decide +kernel

theorem all1129Idxs_length : all1129Idxs.length = 1129 := by
  have h := congrArg List.length all1129Idxs_vals
  simpa using h

/-- Kernel-checked certificate that `all1129Idxs` covers every `i : Fin mm0Rows.length`. -/
theorem mm0_all_1129_covered : ∀ i : Fin mm0Rows.length, i ∈ all1129Idxs := by
  intro i
  have hmem : i.val ∈ all1129Idxs.map Fin.val := by
    rw [all1129Idxs_vals, List.mem_range, ← mm0Rows_length]
    exact i.isLt
  rcases List.mem_map.mp hmem with ⟨j, hj, hji⟩
  exact (Fin.ext hji) ▸ hj

/-- **Full 1,129/1,129 Row Soundness**: every single rewrite rule of the literal `#module_file`-loaded
`MM0Kernel.module` satisfies `RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)` for any host
relation `Rel`. -/
theorem mm0_all_rows_sound {Rel : Set MM0Atom} :
    ∀ i : Fin mm0Rows.length, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  intro i
  have hmem := mm0_all_1129_covered i
  simp only [all1129Idxs, List.mem_append] at hmem
  rcases hmem with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12
  · exact slice01_rows_sound i h1
  · exact slice02_rows_sound i h2
  · exact slice03_rows_sound i h3
  · exact slice04_rows_sound i h4
  · exact slice05_rows_sound i h5
  · exact slice06_rows_sound i h6
  · exact slice07_rows_sound i h7
  · exact slice08_rows_sound i h8
  · exact slice09_rows_sound i h9
  · exact slice10_rows_sound i h10
  · exact slice11_rows_sound i h11
  · exact slice12_rows_sound i h12

/-- **Full-Module `Derives` Soundness**: every derivation in the literal `#module_file`-loaded
`MM0Kernel.module` satisfies `CallSound mm0EvalCon MM0HeadSound`. -/
theorem mm0_derives_sound {Rel : Set MM0Atom} {src tgt : MM0Term}
    (h : Derives mm0Rule Rel src tgt) :
    CallSound mm0EvalCon MM0HeadSound src tgt :=
  derives_sound_of_rows mm0_all_rows_sound h

/-- **Full-Module T1 Set-Store Closure Soundness**: every `valueRow C w` in the `ModuleReading`
set-store closure of the literal `MM0Kernel.module` satisfies `CallSound`. -/
theorem mm0_closure_sound {Rel : Finset MM0Atom} {C₀ C w : MM0Term}
    (ground : C₀.isGround) (relGround : ∀ a ∈ Rel, a.isGround)
    (hIn : valueRow C w ∈
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreClosure.closure
        (consequence (P := reading mm0Rule)) (seed C₀ Rel)) :
    CallSound mm0EvalCon MM0HeadSound C w :=
  closure_sound_of_rows mm0_allRangeRestricted mm0_all_rows_sound ground relGround hIn

/-- **Full-Module T1 Disciplined Terminal-Run Soundness**: every `valueRow C w` produced by any
disciplined terminal execution of `reading mm0Rule` satisfies `CallSound`. -/
theorem mm0_terminal_run_sound (discipline : Discipline) (timing : AskTiming)
    {Rel : Finset MM0Atom} {C₀ C w : MM0Term}
    (ground : C₀.isGround) (relGround : ∀ a ∈ Rel, a.isGround)
    {after : Finset MM0Term}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading mm0Rule)) (seed C₀ Rel) after)
    (terminal : TerminalWith discipline timing (reading mm0Rule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading mm0Rule) after)
    (hIn : valueRow C w ∈ after) :
    CallSound mm0EvalCon MM0HeadSound C w :=
  terminal_run_sound_of_rows discipline timing mm0_allRangeRestricted mm0_all_rows_sound
    ground relGround run terminal uniquePolicy hIn

/-! ## Section 2: Ground Term Encoders, `evalTerm` Inversion, and `isGround` Lemmas -/

private theorem mkApp_isGround_nil (h : String) : (mkApp (L := Fin mm0Rows.length) h []).isGround :=
  isGround_mkApp.mpr (by intro _ hm; cases hm)

private theorem mkApp_isGround_1 (h : String) {a : MM0Term} (ha : a.isGround) :
    (mkApp h [a]).isGround :=
  isGround_mkApp.mpr (by intro x hx; simp only [List.mem_singleton] at hx; exact hx ▸ ha)

private theorem mkApp_isGround_2 (h : String) {a b : MM0Term} (ha : a.isGround) (hb : b.isGround) :
    (mkApp h [a, b]).isGround :=
  isGround_mkApp.mpr (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption)

private theorem mkApp_isGround_3 (h : String) {a b c : MM0Term}
    (ha : a.isGround) (hb : b.isGround) (hc : c.isGround) : (mkApp h [a, b, c]).isGround :=
  isGround_mkApp.mpr (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)

private theorem mkApp_isGround_4 (h : String) {a b c d : MM0Term}
    (ha : a.isGround) (hb : b.isGround) (hc : c.isGround) (hd : d.isGround) :
    (mkApp h [a, b, c, d]).isGround :=
  isGround_mkApp.mpr (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)

private theorem mkApp_isGround_5 (h : String) {a b c d e : MM0Term}
    (ha : a.isGround) (hb : b.isGround) (hc : c.isGround) (hd : d.isGround) (he : e.isGround) :
    (mkApp h [a, b, c, d, e]).isGround :=
  isGround_mkApp.mpr (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)

private theorem mkApp_isGround_6 (h : String) {a b c d e f : MM0Term}
    (ha : a.isGround) (hb : b.isGround) (hc : c.isGround) (hd : d.isGround)
    (he : e.isGround) (hf : f.isGround) : (mkApp h [a, b, c, d, e, f]).isGround :=
  isGround_mkApp.mpr (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)

private theorem mkApp_isGround_7 (h : String) {a b c d e f g : MM0Term}
    (ha : a.isGround) (hb : b.isGround) (hc : c.isGround) (hd : d.isGround)
    (he : e.isGround) (hf : f.isGround) (hg : g.isGround) : (mkApp h [a, b, c, d, e, f, g]).isGround :=
  isGround_mkApp.mpr (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)

def encNat : MM0Nat → MM0Term
  | .z => mkApp "nat.z" []
  | .b0 n => mkApp "nat.b0" [encNat n]
  | .b1 n => mkApp "nat.b1" [encNat n]

theorem evalTerm_encNat (n : MM0Nat) : evalTerm mm0EvalCon (encNat n) = some (.nat n) := by
  induction n with
  | z => simp only [encNat, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | b0 n ih | b1 n ih =>
    simp only [encNat, evalTerm_mkApp, List.map, ih, sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encNat_isGround (n : MM0Nat) : (encNat n).isGround := by
  induction n with
  | z => exact mkApp_isGround_nil _
  | b0 _ ih | b1 _ ih => exact mkApp_isGround_1 _ ih

def encBool : MBool → MM0Term
  | .t => mkApp "bool.t" []
  | .f => mkApp "bool.f" []

theorem evalTerm_encBool (b : MBool) : evalTerm mm0EvalCon (encBool b) = some (.bool b) := by
  cases b <;> simp only [encBool, evalTerm_mkApp, List.map, sequenceOption_nil] <;> rfl

theorem encBool_isGround (b : MBool) : (encBool b).isGround := by
  cases b <;> exact mkApp_isGround_nil _

def encCmp : MCmp → MM0Term
  | .lt => mkApp "cmp.lt" []
  | .eq => mkApp "cmp.eq" []
  | .gt => mkApp "cmp.gt" []

theorem evalTerm_encCmp (c : MCmp) : evalTerm mm0EvalCon (encCmp c) = some (.cmp c) := by
  cases c <;> simp only [encCmp, evalTerm_mkApp, List.map, sequenceOption_nil] <;> rfl

theorem encCmp_isGround (c : MCmp) : (encCmp c).isGround := by
  cases c <;> exact mkApp_isGround_nil _

def encBit : DBit → MM0Term
  | .b0 => mkApp "b0" []
  | .b1 => mkApp "b1" []

theorem evalTerm_encBit (b : DBit) : evalTerm mm0EvalCon (encBit b) = some (.bit b) := by
  cases b <;> simp only [encBit, evalTerm_mkApp, List.map, sequenceOption_nil] <;> rfl

theorem encBit_isGround (b : DBit) : (encBit b).isGround := by
  cases b <;> exact mkApp_isGround_nil _

def encDepSet : DepSet → MM0Term
  | .z => mkApp "ds.z" []
  | .bit b d => mkApp "ds.bit" [encBit b, encDepSet d]

theorem evalTerm_encDepSet (d : DepSet) : evalTerm mm0EvalCon (encDepSet d) = some (.depSet d) := by
  induction d with
  | z => simp only [encDepSet, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | bit b d ih =>
    simp only [encDepSet, evalTerm_mkApp, List.map, evalTerm_encBit, ih,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encDepSet_isGround (d : DepSet) : (encDepSet d).isGround := by
  induction d with
  | z => exact mkApp_isGround_nil _
  | bit b _ ih => exact mkApp_isGround_2 _ (encBit_isGround b) ih

def encIdSet : IdSet → MM0Term
  | .nil => mkApp "ns.nil" []
  | .node b l r => mkApp "ns.node" [encBool b, encIdSet l, encIdSet r]

theorem evalTerm_encIdSet (s : IdSet) : evalTerm mm0EvalCon (encIdSet s) = some (.idSet s) := by
  induction s with
  | nil => simp only [encIdSet, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | node b l r ihl ihr =>
    simp only [encIdSet, evalTerm_mkApp, List.map, evalTerm_encBool, ihl, ihr,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encIdSet_isGround (s : IdSet) : (encIdSet s).isGround := by
  induction s with
  | nil => exact mkApp_isGround_nil _
  | node b _ _ ihl ihr => exact mkApp_isGround_3 _ (encBool_isGround b) ihl ihr

def encDeps : Deps → MM0Term
  | .mk a h => mkApp "deps" [encIdSet a, encIdSet h]

theorem evalTerm_encDeps (d : Deps) : evalTerm mm0EvalCon (encDeps d) = some (.deps d) := by
  cases d with
  | mk a h =>
    simp only [encDeps, evalTerm_mkApp, List.map, evalTerm_encIdSet,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encDeps_isGround (d : Deps) : (encDeps d).isGround := by
  cases d with
  | mk a h => exact mkApp_isGround_2 _ (encIdSet_isGround a) (encIdSet_isGround h)

def encKnownAuth : M0KnownAuth → MM0Term
  | .axiomK => mkApp "ka.axiom" []
  | .hole => mkApp "ka.hole" []
  | .thmK => mkApp "ka.thm" []

theorem evalTerm_encKnownAuth (a : M0KnownAuth) :
    evalTerm mm0EvalCon (encKnownAuth a) = some (.knownAuth a) := by
  cases a <;> simp only [encKnownAuth, evalTerm_mkApp, List.map, sequenceOption_nil] <;> rfl

theorem encKnownAuth_isGround (a : M0KnownAuth) : (encKnownAuth a).isGround := by
  cases a <;> exact mkApp_isGround_nil _

def encPolicy : M0Policy → MM0Term
  | .strict => mkApp "pol.strict" []
  | .holes => mkApp "pol.holes" []

theorem evalTerm_encPolicy (p : M0Policy) : evalTerm mm0EvalCon (encPolicy p) = some (.policy p) := by
  cases p <;> simp only [encPolicy, evalTerm_mkApp, List.map, sequenceOption_nil] <;> rfl

theorem encPolicy_isGround (p : M0Policy) : (encPolicy p).isGround := by
  cases p <;> exact mkApp_isGround_nil _

def encMode : M0Mode → MM0Term
  | .defK => mkApp "mode.def" []
  | .thmK => mkApp "mode.thm" []

theorem evalTerm_encMode (m : M0Mode) : evalTerm mm0EvalCon (encMode m) = some (.mode m) := by
  cases m <;> simp only [encMode, evalTerm_mkApp, List.map, sequenceOption_nil] <;> rfl

theorem encMode_isGround (m : M0Mode) : (encMode m).isGround := by
  cases m <;> exact mkApp_isGround_nil _

def encSortMods : M0SortMods → MM0Term
  | .sm p s pr fr => mkApp "sm" [encBool p, encBool s, encBool pr, encBool fr]

theorem evalTerm_encSortMods (m : M0SortMods) :
    evalTerm mm0EvalCon (encSortMods m) = some (.sortMods m) := by
  cases m with
  | sm p s pr fr =>
    simp only [encSortMods, evalTerm_mkApp, List.map, evalTerm_encBool,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encSortMods_isGround (m : M0SortMods) : (encSortMods m).isGround := by
  cases m with
  | sm p s pr fr =>
    exact mkApp_isGround_4 _ (encBool_isGround p) (encBool_isGround s)
      (encBool_isGround pr) (encBool_isGround fr)

def encMbTy : M0MbTy → MM0Term
  | .mt b s d => mkApp "mt" [encBool b, encNat s, encDepSet d]

theorem evalTerm_encMbTy (t : M0MbTy) : evalTerm mm0EvalCon (encMbTy t) = some (.mbTy t) := by
  cases t with
  | mt b s d =>
    simp only [encMbTy, evalTerm_mkApp, List.map, evalTerm_encBool, evalTerm_encNat,
      evalTerm_encDepSet, sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encMbTy_isGround (t : M0MbTy) : (encMbTy t).isGround := by
  cases t with
  | mt b s d => exact mkApp_isGround_3 _ (encBool_isGround b) (encNat_isGround s) (encDepSet_isGround d)

def encMbTyList : M0MbTyList → MM0Term
  | .nil => mkApp "mts.nil" []
  | .cons h r => mkApp "mts.cons" [encMbTy h, encMbTyList r]

theorem evalTerm_encMbTyList (l : M0MbTyList) :
    evalTerm mm0EvalCon (encMbTyList l) = some (.mbTyList l) := by
  induction l with
  | nil => simp only [encMbTyList, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | cons h r ih =>
    simp only [encMbTyList, evalTerm_mkApp, List.map, evalTerm_encMbTy, ih,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encMbTyList_isGround (l : M0MbTyList) : (encMbTyList l).isGround := by
  induction l with
  | nil => exact mkApp_isGround_nil _
  | cons h _ ih => exact mkApp_isGround_2 _ (encMbTy_isGround h) ih

def encUCmd : M0UCmd → MM0Term
  | .term t => mkApp "uc.term" [encNat t]
  | .termSave t => mkApp "uc.term-save" [encNat t]
  | .ref i => mkApp "uc.ref" [encNat i]
  | .dummy s => mkApp "uc.dummy" [encNat s]
  | .hyp => mkApp "uc.hyp" []
  | .bad => mkApp "uc.bad" []
  | .err => mkApp "uc.err" []

theorem evalTerm_encUCmd (c : M0UCmd) : evalTerm mm0EvalCon (encUCmd c) = some (.uCmd c) := by
  cases c <;>
    simp only [encUCmd, evalTerm_mkApp, List.map, evalTerm_encNat,
      sequenceOption_cons_some, sequenceOption_nil] <;> rfl

theorem encUCmd_isGround (c : M0UCmd) : (encUCmd c).isGround := by
  cases c with
  | term t | termSave t | ref t | dummy t => exact mkApp_isGround_1 _ (encNat_isGround t)
  | hyp | bad | err => exact mkApp_isGround_nil _

def encUCmdList : M0UCmdList → MM0Term
  | .nil => mkApp "ucs.nil" []
  | .cons c r => mkApp "ucs.cons" [encUCmd c, encUCmdList r]

theorem evalTerm_encUCmdList (l : M0UCmdList) :
    evalTerm mm0EvalCon (encUCmdList l) = some (.uCmdList l) := by
  induction l with
  | nil => simp only [encUCmdList, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | cons c r ih =>
    simp only [encUCmdList, evalTerm_mkApp, List.map, evalTerm_encUCmd, ih,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encUCmdList_isGround (l : M0UCmdList) : (encUCmdList l).isGround := by
  induction l with
  | nil => exact mkApp_isGround_nil _
  | cons c _ ih => exact mkApp_isGround_2 _ (encUCmd_isGround c) ih

def encPCmd : M0PCmd → MM0Term
  | .term t => mkApp "pc.term" [encNat t]
  | .termSave t => mkApp "pc.term-save" [encNat t]
  | .ref i => mkApp "pc.ref" [encNat i]
  | .dummy s => mkApp "pc.dummy" [encNat s]
  | .thmK t => mkApp "pc.thm" [encNat t]
  | .thmSave t => mkApp "pc.thm-save" [encNat t]
  | .hyp => mkApp "pc.hyp" []
  | .conv => mkApp "pc.conv" []
  | .refl => mkApp "pc.refl" []
  | .symm => mkApp "pc.symm" []
  | .cong => mkApp "pc.cong" []
  | .unfold => mkApp "pc.unfold" []
  | .convCut => mkApp "pc.conv-cut" []
  | .convSave => mkApp "pc.conv-save" []
  | .save => mkApp "pc.save" []
  | .sorryK => mkApp "pc.sorry" []
  | .bad => mkApp "pc.bad" []
  | .err => mkApp "pc.err" []

theorem evalTerm_encPCmd (c : M0PCmd) : evalTerm mm0EvalCon (encPCmd c) = some (.pCmd c) := by
  cases c <;>
    simp only [encPCmd, evalTerm_mkApp, List.map, evalTerm_encNat,
      sequenceOption_cons_some, sequenceOption_nil] <;> rfl

theorem encPCmd_isGround (c : M0PCmd) : (encPCmd c).isGround := by
  cases c with
  | term t | termSave t | ref t | dummy t | thmK t | thmSave t =>
    exact mkApp_isGround_1 _ (encNat_isGround t)
  | hyp | conv | refl | symm | cong | unfold | convCut | convSave | save | sorryK | bad | err =>
    exact mkApp_isGround_nil _

def encPCmdList : M0PCmdList → MM0Term
  | .nil => mkApp "pcs.nil" []
  | .cons c r => mkApp "pcs.cons" [encPCmd c, encPCmdList r]

theorem evalTerm_encPCmdList (l : M0PCmdList) :
    evalTerm mm0EvalCon (encPCmdList l) = some (.pCmdList l) := by
  induction l with
  | nil => simp only [encPCmdList, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | cons c r ih =>
    simp only [encPCmdList, evalTerm_mkApp, List.map, evalTerm_encPCmd, ih,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encPCmdList_isGround (l : M0PCmdList) : (encPCmdList l).isGround := by
  induction l with
  | nil => exact mkApp_isGround_nil _
  | cons c _ ih => exact mkApp_isGround_2 _ (encPCmd_isGround c) ih

def encNatList : M0NatList → MM0Term
  | .nil => mkApp "nl.nil" []
  | .cons n r => mkApp "nl.cons" [encNat n, encNatList r]

theorem evalTerm_encNatList (l : M0NatList) :
    evalTerm mm0EvalCon (encNatList l) = some (.natList l) := by
  induction l with
  | nil => simp only [encNatList, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | cons n r ih =>
    simp only [encNatList, evalTerm_mkApp, List.map, evalTerm_encNat, ih,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encNatList_isGround (l : M0NatList) : (encNatList l).isGround := by
  induction l with
  | nil => exact mkApp_isGround_nil _
  | cons n _ ih => exact mkApp_isGround_2 _ (encNat_isGround n) ih

mutual
def encExpr : M0Expr → MM0Term
  | .var i => mkApp "e.var" [encNat i]
  | .app t a => mkApp "e.app" [encNat t, encExprList a]

def encExprList : M0ExprList → MM0Term
  | .nil => mkApp "es.nil" []
  | .cons h r => mkApp "es.cons" [encExpr h, encExprList r]
end

mutual
theorem evalTerm_encExpr : ∀ e : M0Expr, evalTerm mm0EvalCon (encExpr e) = some (.expr e)
  | .var i => by
    simp only [encExpr, evalTerm_mkApp, List.map, evalTerm_encNat,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | .app t a => by
    simp only [encExpr, evalTerm_mkApp, List.map, evalTerm_encNat, evalTerm_encExprList a,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem evalTerm_encExprList : ∀ l : M0ExprList,
    evalTerm mm0EvalCon (encExprList l) = some (.exprList l)
  | .nil => by simp only [encExprList, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | .cons h r => by
    simp only [encExprList, evalTerm_mkApp, List.map, evalTerm_encExpr h, evalTerm_encExprList r,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
end

mutual
theorem encExpr_isGround : ∀ e : M0Expr, (encExpr e).isGround
  | .var i => mkApp_isGround_1 _ (encNat_isGround i)
  | .app t a => mkApp_isGround_2 _ (encNat_isGround t) (encExprList_isGround a)

theorem encExprList_isGround : ∀ l : M0ExprList, (encExprList l).isGround
  | .nil => mkApp_isGround_nil _
  | .cons h r => mkApp_isGround_2 _ (encExpr_isGround h) (encExprList_isGround r)
end

def encDefBody : M0DefBody → MM0Term
  | .none => mkApp "db.none" []
  | .some ds b => mkApp "db.some" [encNatList ds, encExpr b]

theorem evalTerm_encDefBody (d : M0DefBody) :
    evalTerm mm0EvalCon (encDefBody d) = some (.defBody d) := by
  cases d with
  | none => simp only [encDefBody, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | some ds b =>
    simp only [encDefBody, evalTerm_mkApp, List.map, evalTerm_encNatList, evalTerm_encExpr,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encDefBody_isGround (d : M0DefBody) : (encDefBody d).isGround := by
  cases d with
  | none => exact mkApp_isGround_nil _
  | some ds b => exact mkApp_isGround_2 _ (encNatList_isGround ds) (encExpr_isGround b)

def encSemBinder : M0SemBinder → MM0Term
  | .bound s => mkApp "sb.bound" [encNat s]
  | .reg s d => mkApp "sb.reg" [encNat s, encDepSet d]

theorem evalTerm_encSemBinder (b : M0SemBinder) :
    evalTerm mm0EvalCon (encSemBinder b) = some (.semBinder b) := by
  cases b with
  | bound s =>
    simp only [encSemBinder, evalTerm_mkApp, List.map, evalTerm_encNat,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | reg s d =>
    simp only [encSemBinder, evalTerm_mkApp, List.map, evalTerm_encNat, evalTerm_encDepSet,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encSemBinder_isGround (b : M0SemBinder) : (encSemBinder b).isGround := by
  cases b with
  | bound s => exact mkApp_isGround_1 _ (encNat_isGround s)
  | reg s d => exact mkApp_isGround_2 _ (encNat_isGround s) (encDepSet_isGround d)

def encSemBinderList : M0SemBinderList → MM0Term
  | .nil => mkApp "sbs.nil" []
  | .cons b r => mkApp "sbs.cons" [encSemBinder b, encSemBinderList r]

theorem evalTerm_encSemBinderList (l : M0SemBinderList) :
    evalTerm mm0EvalCon (encSemBinderList l) = some (.semBinderList l) := by
  induction l with
  | nil => simp only [encSemBinderList, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | cons b r ih =>
    simp only [encSemBinderList, evalTerm_mkApp, List.map, evalTerm_encSemBinder, ih,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encSemBinderList_isGround (l : M0SemBinderList) : (encSemBinderList l).isGround := by
  induction l with
  | nil => exact mkApp_isGround_nil _
  | cons b _ ih => exact mkApp_isGround_2 _ (encSemBinder_isGround b) ih

mutual
def encConv : M0Conv → MM0Term
  | .refl e => mkApp "cv.refl" [encExpr e]
  | .symm c => mkApp "cv.symm" [encConv c]
  | .trans a b => mkApp "cv.trans" [encConv a, encConv b]
  | .cong t cs => mkApp "cv.cong" [encNat t, encConvList cs]
  | .unfold t args imgs => mkApp "cv.unfold" [encNat t, encExprList args, encNatList imgs]

def encConvList : M0ConvList → MM0Term
  | .nil => mkApp "cvs.nil" []
  | .cons c r => mkApp "cvs.cons" [encConv c, encConvList r]
end

mutual
theorem evalTerm_encConv : ∀ c : M0Conv, evalTerm mm0EvalCon (encConv c) = some (.conv c)
  | .refl e => by
    simp only [encConv, evalTerm_mkApp, List.map, evalTerm_encExpr,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | .symm c => by
    simp only [encConv, evalTerm_mkApp, List.map, evalTerm_encConv c,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | .trans a b => by
    simp only [encConv, evalTerm_mkApp, List.map, evalTerm_encConv a, evalTerm_encConv b,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | .cong t cs => by
    simp only [encConv, evalTerm_mkApp, List.map, evalTerm_encNat, evalTerm_encConvList cs,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | .unfold t args imgs => by
    simp only [encConv, evalTerm_mkApp, List.map, evalTerm_encNat, evalTerm_encExprList,
      evalTerm_encNatList, sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem evalTerm_encConvList : ∀ l : M0ConvList,
    evalTerm mm0EvalCon (encConvList l) = some (.convList l)
  | .nil => by simp only [encConvList, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | .cons c r => by
    simp only [encConvList, evalTerm_mkApp, List.map, evalTerm_encConv c, evalTerm_encConvList r,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
end

mutual
theorem encConv_isGround : ∀ c : M0Conv, (encConv c).isGround
  | .refl e => mkApp_isGround_1 _ (encExpr_isGround e)
  | .symm c => mkApp_isGround_1 _ (encConv_isGround c)
  | .trans a b => mkApp_isGround_2 _ (encConv_isGround a) (encConv_isGround b)
  | .cong t cs => mkApp_isGround_2 _ (encNat_isGround t) (encConvList_isGround cs)
  | .unfold t args imgs =>
    mkApp_isGround_3 _ (encNat_isGround t) (encExprList_isGround args) (encNatList_isGround imgs)

theorem encConvList_isGround : ∀ l : M0ConvList, (encConvList l).isGround
  | .nil => mkApp_isGround_nil _
  | .cons c r => mkApp_isGround_2 _ (encConv_isGround c) (encConvList_isGround r)
end

mutual
def encProofW : M0ProofW → MM0Term
  | .hyp i => mkApp "pw.hyp" [encNat i]
  | .thmK t args kids => mkApp "pw.thm" [encNat t, encExprList args, encProofWList kids]
  | .conv c kid => mkApp "pw.conv" [encConv c, encProofW kid]

def encProofWList : M0ProofWList → MM0Term
  | .nil => mkApp "pws.nil" []
  | .cons p r => mkApp "pws.cons" [encProofW p, encProofWList r]
end

mutual
theorem evalTerm_encProofW : ∀ p : M0ProofW, evalTerm mm0EvalCon (encProofW p) = some (.proofW p)
  | .hyp i => by
    simp only [encProofW, evalTerm_mkApp, List.map, evalTerm_encNat,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | .thmK t args kids => by
    simp only [encProofW, evalTerm_mkApp, List.map, evalTerm_encNat, evalTerm_encExprList,
      evalTerm_encProofWList kids, sequenceOption_cons_some, sequenceOption_nil]; rfl
  | .conv c kid => by
    simp only [encProofW, evalTerm_mkApp, List.map, evalTerm_encConv, evalTerm_encProofW kid,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem evalTerm_encProofWList : ∀ l : M0ProofWList,
    evalTerm mm0EvalCon (encProofWList l) = some (.proofWList l)
  | .nil => by simp only [encProofWList, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | .cons p r => by
    simp only [encProofWList, evalTerm_mkApp, List.map, evalTerm_encProofW p,
      evalTerm_encProofWList r, sequenceOption_cons_some, sequenceOption_nil]; rfl
end

mutual
theorem encProofW_isGround : ∀ p : M0ProofW, (encProofW p).isGround
  | .hyp i => mkApp_isGround_1 _ (encNat_isGround i)
  | .thmK t args kids =>
    mkApp_isGround_3 _ (encNat_isGround t) (encExprList_isGround args) (encProofWList_isGround kids)
  | .conv c kid => mkApp_isGround_2 _ (encConv_isGround c) (encProofW_isGround kid)

theorem encProofWList_isGround : ∀ l : M0ProofWList, (encProofWList l).isGround
  | .nil => mkApp_isGround_nil _
  | .cons p r => mkApp_isGround_2 _ (encProofW_isGround p) (encProofWList_isGround r)
end

def encTermEntry : M0TermEntry → MM0Term
  | .absent => mkApp "te.absent" []
  | .entry na id_ rt at_ u loc =>
    mkApp "te.entry" [encNat na, encBool id_, encMbTy rt, encMbTyList at_, encUCmdList u, encBool loc]
  | .sem args rs rd db loc =>
    mkApp "te.sem" [encSemBinderList args, encNat rs, encDepSet rd, encDefBody db, encBool loc]

theorem evalTerm_encTermEntry (e : M0TermEntry) :
    evalTerm mm0EvalCon (encTermEntry e) = some (.termEntry e) := by
  cases e with
  | absent => simp only [encTermEntry, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | entry na id_ rt at_ u loc =>
    simp only [encTermEntry, evalTerm_mkApp, List.map, evalTerm_encNat, evalTerm_encBool,
      evalTerm_encMbTy, evalTerm_encMbTyList, evalTerm_encUCmdList,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | sem args rs rd db loc =>
    simp only [encTermEntry, evalTerm_mkApp, List.map, evalTerm_encSemBinderList, evalTerm_encNat,
      evalTerm_encDepSet, evalTerm_encDefBody, evalTerm_encBool,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encTermEntry_isGround (e : M0TermEntry) : (encTermEntry e).isGround := by
  cases e with
  | absent => exact mkApp_isGround_nil _
  | entry na id_ rt at_ u loc =>
    exact mkApp_isGround_6 _ (encNat_isGround na) (encBool_isGround id_) (encMbTy_isGround rt)
      (encMbTyList_isGround at_) (encUCmdList_isGround u) (encBool_isGround loc)
  | sem args rs rd db loc =>
    exact mkApp_isGround_5 _ (encSemBinderList_isGround args) (encNat_isGround rs)
      (encDepSet_isGround rd) (encDefBody_isGround db) (encBool_isGround loc)

def encThmEntry : M0ThmEntry → MM0Term
  | .absent => mkApp "ke.absent" []
  | .entry na at_ u auth d loc =>
    mkApp "ke.entry" [encNat na, encMbTyList at_, encUCmdList u, encKnownAuth auth, encDeps d, encBool loc]
  | .sem args hs c auth d loc =>
    mkApp "ke.sem" [encSemBinderList args, encExprList hs, encExpr c, encKnownAuth auth, encDeps d, encBool loc]

theorem evalTerm_encThmEntry (e : M0ThmEntry) :
    evalTerm mm0EvalCon (encThmEntry e) = some (.thmEntry e) := by
  cases e with
  | absent => simp only [encThmEntry, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | entry na at_ u auth d loc =>
    simp only [encThmEntry, evalTerm_mkApp, List.map, evalTerm_encNat, evalTerm_encMbTyList,
      evalTerm_encUCmdList, evalTerm_encKnownAuth, evalTerm_encDeps, evalTerm_encBool,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | sem args hs c auth d loc =>
    simp only [encThmEntry, evalTerm_mkApp, List.map, evalTerm_encSemBinderList, evalTerm_encExprList,
      evalTerm_encExpr, evalTerm_encKnownAuth, evalTerm_encDeps, evalTerm_encBool,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encThmEntry_isGround (e : M0ThmEntry) : (encThmEntry e).isGround := by
  cases e with
  | absent => exact mkApp_isGround_nil _
  | entry na at_ u auth d loc =>
    exact mkApp_isGround_6 _ (encNat_isGround na) (encMbTyList_isGround at_) (encUCmdList_isGround u)
      (encKnownAuth_isGround auth) (encDeps_isGround d) (encBool_isGround loc)
  | sem args hs c auth d loc =>
    exact mkApp_isGround_6 _ (encSemBinderList_isGround args) (encExprList_isGround hs)
      (encExpr_isGround c) (encKnownAuth_isGround auth) (encDeps_isGround d) (encBool_isGround loc)

def encHoleTrie : M0HoleTrie → MM0Term
  | .nil => mkApp "ht.nil" []
  | .node e l r => mkApp "ht.node" [encThmEntry e, encHoleTrie l, encHoleTrie r]

theorem evalTerm_encHoleTrie (ht : M0HoleTrie) :
    evalTerm mm0EvalCon (encHoleTrie ht) = some (.holeTrie ht) := by
  induction ht with
  | nil => simp only [encHoleTrie, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | node e l r ihl ihr =>
    simp only [encHoleTrie, evalTerm_mkApp, List.map, evalTerm_encThmEntry, ihl, ihr,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encHoleTrie_isGround (ht : M0HoleTrie) : (encHoleTrie ht).isGround := by
  induction ht with
  | nil => exact mkApp_isGround_nil _
  | node e _ _ ihl ihr => exact mkApp_isGround_3 _ (encThmEntry_isGround e) ihl ihr

mutual
def encMbExpr : M0MbExpr → MM0Term
  | .var al i b s d => mkApp "mb.var" [encNat al, encNat i, encBool b, encNat s, encDepSet d]
  | .app al t s d a => mkApp "mb.app" [encNat al, encNat t, encNat s, encDepSet d, encMbExprList a]

def encMbExprList : M0MbExprList → MM0Term
  | .nil => mkApp "mbe.nil" []
  | .cons e r => mkApp "mbe.cons" [encMbExpr e, encMbExprList r]
end

mutual
theorem evalTerm_encMbExpr : ∀ e : M0MbExpr, evalTerm mm0EvalCon (encMbExpr e) = some (.mbExpr e)
  | .var al i b s d => by
    simp only [encMbExpr, evalTerm_mkApp, List.map, evalTerm_encNat, evalTerm_encBool,
      evalTerm_encDepSet, sequenceOption_cons_some, sequenceOption_nil]; rfl
  | .app al t s d a => by
    simp only [encMbExpr, evalTerm_mkApp, List.map, evalTerm_encNat, evalTerm_encDepSet,
      evalTerm_encMbExprList a, sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem evalTerm_encMbExprList : ∀ l : M0MbExprList,
    evalTerm mm0EvalCon (encMbExprList l) = some (.mbExprList l)
  | .nil => by simp only [encMbExprList, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | .cons e r => by
    simp only [encMbExprList, evalTerm_mkApp, List.map, evalTerm_encMbExpr e,
      evalTerm_encMbExprList r, sequenceOption_cons_some, sequenceOption_nil]; rfl
end

mutual
theorem encMbExpr_isGround : ∀ e : M0MbExpr, (encMbExpr e).isGround
  | .var al i b s d =>
    mkApp_isGround_5 _ (encNat_isGround al) (encNat_isGround i) (encBool_isGround b)
      (encNat_isGround s) (encDepSet_isGround d)
  | .app al t s d a =>
    mkApp_isGround_5 _ (encNat_isGround al) (encNat_isGround t) (encNat_isGround s)
      (encDepSet_isGround d) (encMbExprList_isGround a)

theorem encMbExprList_isGround : ∀ l : M0MbExprList, (encMbExprList l).isGround
  | .nil => mkApp_isGround_nil _
  | .cons e r => mkApp_isGround_2 _ (encMbExpr_isGround e) (encMbExprList_isGround r)
end

def encMbSlot : M0MbSlot → MM0Term
  | .expr e => mkApp "sl.expr" [encMbExpr e]
  | .proof e d => mkApp "sl.proof" [encMbExpr e, encDeps d]
  | .conv l r => mkApp "sl.conv" [encMbExpr l, encMbExpr r]
  | .coconv l r => mkApp "sl.coconv" [encMbExpr l, encMbExpr r]

theorem evalTerm_encMbSlot (s : M0MbSlot) : evalTerm mm0EvalCon (encMbSlot s) = some (.mbSlot s) := by
  cases s with
  | expr e =>
    simp only [encMbSlot, evalTerm_mkApp, List.map, evalTerm_encMbExpr,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | proof e d =>
    simp only [encMbSlot, evalTerm_mkApp, List.map, evalTerm_encMbExpr, evalTerm_encDeps,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | conv l r | coconv l r =>
    simp only [encMbSlot, evalTerm_mkApp, List.map, evalTerm_encMbExpr,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encMbSlot_isGround (s : M0MbSlot) : (encMbSlot s).isGround := by
  cases s with
  | expr e => exact mkApp_isGround_1 _ (encMbExpr_isGround e)
  | proof e d => exact mkApp_isGround_2 _ (encMbExpr_isGround e) (encDeps_isGround d)
  | conv l r | coconv l r => exact mkApp_isGround_2 _ (encMbExpr_isGround l) (encMbExpr_isGround r)

def encSlotList : M0SlotList → MM0Term
  | .nil => mkApp "sls.nil" []
  | .cons s r => mkApp "sls.cons" [encMbSlot s, encSlotList r]

theorem evalTerm_encSlotList (l : M0SlotList) :
    evalTerm mm0EvalCon (encSlotList l) = some (.slotList l) := by
  induction l with
  | nil => simp only [encSlotList, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | cons s r ih =>
    simp only [encSlotList, evalTerm_mkApp, List.map, evalTerm_encMbSlot, ih,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encSlotList_isGround (l : M0SlotList) : (encSlotList l).isGround := by
  induction l with
  | nil => exact mkApp_isGround_nil _
  | cons s _ ih => exact mkApp_isGround_2 _ (encMbSlot_isGround s) ih

def encUHeapEntry : M0UHeapEntry → MM0Term
  | .arg e => mkApp "uh.arg" [encMbExpr e]
  | .saved e => mkApp "uh.saved" [encMbExpr e]

theorem evalTerm_encUHeapEntry (u : M0UHeapEntry) :
    evalTerm mm0EvalCon (encUHeapEntry u) = some (.uHeapEntry u) := by
  cases u <;>
    simp only [encUHeapEntry, evalTerm_mkApp, List.map, evalTerm_encMbExpr,
      sequenceOption_cons_some, sequenceOption_nil] <;> rfl

theorem encUHeapEntry_isGround (u : M0UHeapEntry) : (encUHeapEntry u).isGround := by
  cases u with | arg e | saved e => exact mkApp_isGround_1 _ (encMbExpr_isGround e)

def encCell : M0Cell → MM0Term
  | .none => mkApp "c.none" []
  | .slot s => mkApp "c.slot" [encMbSlot s]
  | .uheap u => mkApp "c.uheap" [encUHeapEntry u]
  | .sortK m => mkApp "c.sort" [encSortMods m]
  | .term e => mkApp "c.term" [encTermEntry e]
  | .thmK e => mkApp "c.thm" [encThmEntry e]

theorem evalTerm_encCell (c : M0Cell) : evalTerm mm0EvalCon (encCell c) = some (.cell c) := by
  cases c with
  | none => simp only [encCell, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | slot s =>
    simp only [encCell, evalTerm_mkApp, List.map, evalTerm_encMbSlot,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | uheap u =>
    simp only [encCell, evalTerm_mkApp, List.map, evalTerm_encUHeapEntry,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | sortK m =>
    simp only [encCell, evalTerm_mkApp, List.map, evalTerm_encSortMods,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | term e =>
    simp only [encCell, evalTerm_mkApp, List.map, evalTerm_encTermEntry,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | thmK e =>
    simp only [encCell, evalTerm_mkApp, List.map, evalTerm_encThmEntry,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encCell_isGround (c : M0Cell) : (encCell c).isGround := by
  cases c with
  | none => exact mkApp_isGround_nil _
  | slot s => exact mkApp_isGround_1 _ (encMbSlot_isGround s)
  | uheap u => exact mkApp_isGround_1 _ (encUHeapEntry_isGround u)
  | sortK m => exact mkApp_isGround_1 _ (encSortMods_isGround m)
  | term e => exact mkApp_isGround_1 _ (encTermEntry_isGround e)
  | thmK e => exact mkApp_isGround_1 _ (encThmEntry_isGround e)

def encTrie : M0Trie → MM0Term
  | .tleaf => mkApp "tleaf" []
  | .tnode c l r => mkApp "tnode" [encCell c, encTrie l, encTrie r]

theorem evalTerm_encTrie (tr : M0Trie) : evalTerm mm0EvalCon (encTrie tr) = some (.trie tr) := by
  induction tr with
  | tleaf => simp only [encTrie, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | tnode c l r ihl ihr =>
    simp only [encTrie, evalTerm_mkApp, List.map, evalTerm_encCell, ihl, ihr,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encTrie_isGround (tr : M0Trie) : (encTrie tr).isGround := by
  induction tr with
  | tleaf => exact mkApp_isGround_nil _
  | tnode c _ _ ihl ihr => exact mkApp_isGround_3 _ (encCell_isGround c) ihl ihr

def encTable : M0Table → MM0Term
  | .tbl n tr => mkApp "tbl" [encNat n, encTrie tr]

theorem evalTerm_encTable (t : M0Table) : evalTerm mm0EvalCon (encTable t) = some (.table t) := by
  cases t with
  | tbl n tr =>
    simp only [encTable, evalTerm_mkApp, List.map, evalTerm_encNat, evalTerm_encTrie,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encTable_isGround (t : M0Table) : (encTable t).isGround := by
  cases t with
  | tbl n tr => exact mkApp_isGround_2 _ (encNat_isGround n) (encTrie_isGround tr)

def encThy : M0Thy → MM0Term
  | .thy st tt kt ht => mkApp "thy" [encTable st, encTable tt, encTable kt, encHoleTrie ht]

theorem evalTerm_encThy (t : M0Thy) : evalTerm mm0EvalCon (encThy t) = some (.thy t) := by
  cases t with
  | thy st tt kt ht =>
    simp only [encThy, evalTerm_mkApp, List.map, evalTerm_encTable, evalTerm_encHoleTrie,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encThy_isGround (t : M0Thy) : (encThy t).isGround := by
  cases t with
  | thy st tt kt ht =>
    exact mkApp_isGround_4 _ (encTable_isGround st) (encTable_isGround tt)
      (encTable_isGround kt) (encHoleTrie_isGround ht)

def encHoleRec : M0HoleRec → MM0Term
  | .hrec h g hs => mkApp "hrec" [encNat h, encMbExpr g, encMbExprList hs]

theorem evalTerm_encHoleRec (hr : M0HoleRec) :
    evalTerm mm0EvalCon (encHoleRec hr) = some (.holeRec hr) := by
  cases hr with
  | hrec h g hs =>
    simp only [encHoleRec, evalTerm_mkApp, List.map, evalTerm_encNat, evalTerm_encMbExpr,
      evalTerm_encMbExprList, sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encHoleRec_isGround (hr : M0HoleRec) : (encHoleRec hr).isGround := by
  cases hr with
  | hrec h g hs =>
    exact mkApp_isGround_3 _ (encNat_isGround h) (encMbExpr_isGround g) (encMbExprList_isGround hs)

def encHoleRecList : M0HoleRecList → MM0Term
  | .nil => mkApp "hrs.nil" []
  | .cons h r => mkApp "hrs.cons" [encHoleRec h, encHoleRecList r]

theorem evalTerm_encHoleRecList (l : M0HoleRecList) :
    evalTerm mm0EvalCon (encHoleRecList l) = some (.holeRecList l) := by
  induction l with
  | nil => simp only [encHoleRecList, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | cons h r ih =>
    simp only [encHoleRecList, evalTerm_mkApp, List.map, evalTerm_encHoleRec, ih,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encHoleRecList_isGround (l : M0HoleRecList) : (encHoleRecList l).isGround := by
  induction l with
  | nil => exact mkApp_isGround_nil _
  | cons h _ ih => exact mkApp_isGround_2 _ (encHoleRec_isGround h) ih

def encMbHoles : M0MbHoles → MM0Term
  | .mbh nh hrs => mkApp "mbh" [encNat nh, encHoleRecList hrs]

theorem evalTerm_encMbHoles (hl : M0MbHoles) :
    evalTerm mm0EvalCon (encMbHoles hl) = some (.mbHoles hl) := by
  cases hl with
  | mbh nh hrs =>
    simp only [encMbHoles, evalTerm_mkApp, List.map, evalTerm_encNat, evalTerm_encHoleRecList,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encMbHoles_isGround (hl : M0MbHoles) : (encMbHoles hl).isGround := by
  cases hl with
  | mbh nh hrs => exact mkApp_isGround_2 _ (encNat_isGround nh) (encHoleRecList_isGround hrs)

def encMbEnv : M0MbEnv → MM0Term
  | .mbenv t m p => mkApp "mbenv" [encThy t, encMode m, encPolicy p]

theorem evalTerm_encMbEnv (e : M0MbEnv) : evalTerm mm0EvalCon (encMbEnv e) = some (.mbEnv e) := by
  cases e with
  | mbenv t m p =>
    simp only [encMbEnv, evalTerm_mkApp, List.map, evalTerm_encThy, evalTerm_encMode,
      evalTerm_encPolicy, sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encMbEnv_isGround (e : M0MbEnv) : (encMbEnv e).isGround := by
  cases e with
  | mbenv t m p =>
    exact mkApp_isGround_3 _ (encThy_isGround t) (encMode_isGround m) (encPolicy_isGround p)

def encMbCtx : M0MbCtx → MM0Term
  | .mbctx env nb hs hl => mkApp "mbctx" [encMbEnv env, encNat nb, encMbExprList hs, encMbHoles hl]

theorem evalTerm_encMbCtx (c : M0MbCtx) : evalTerm mm0EvalCon (encMbCtx c) = some (.mbCtx c) := by
  cases c with
  | mbctx env nb hs hl =>
    simp only [encMbCtx, evalTerm_mkApp, List.map, evalTerm_encMbEnv, evalTerm_encNat,
      evalTerm_encMbExprList, evalTerm_encMbHoles, sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encMbCtx_isGround (c : M0MbCtx) : (encMbCtx c).isGround := by
  cases c with
  | mbctx env nb hs hl =>
    exact mkApp_isGround_4 _ (encMbEnv_isGround env) (encNat_isGround nb)
      (encMbExprList_isGround hs) (encMbHoles_isGround hl)

def encMbState : M0MbState → MM0Term
  | .mbs ctx na stk hp uh =>
    mkApp "mbs" [encMbCtx ctx, encNat na, encSlotList stk, encTable hp, encTable uh]

theorem evalTerm_encMbState (s : M0MbState) :
    evalTerm mm0EvalCon (encMbState s) = some (.mbState s) := by
  cases s with
  | mbs ctx na stk hp uh =>
    simp only [encMbState, evalTerm_mkApp, List.map, evalTerm_encMbCtx, evalTerm_encNat,
      evalTerm_encSlotList, evalTerm_encTable, sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encMbState_isGround (s : M0MbState) : (encMbState s).isGround := by
  cases s with
  | mbs ctx na stk hp uh =>
    exact mkApp_isGround_5 _ (encMbCtx_isGround ctx) (encNat_isGround na)
      (encSlotList_isGround stk) (encTable_isGround hp) (encTable_isGround uh)

/-! ## Section 3: Pillar 1 — Direct `#module_file` Soundness into `RuleModuleBindings` -/

theorem mm0_derives_natInc {Rel : Set MM0Atom} {a r : MM0Nat}
    (h : Derives mm0Rule Rel (mkApp "nat.inc" [encNat a]) (encNat r)) : NatInc a r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encNat a]) = some [.nat a] := by
    simp only [List.map, evalTerm_encNat, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq a rfl
  rw [evalTerm_encNat] at hr; cases hr
  exact (natIncFn_eq_iff a _).mp rfl

theorem mm0_derives_natPred {Rel : Set MM0Atom} {a r : MM0Nat}
    (h : Derives mm0Rule Rel (mkApp "nat.pred" [encNat a]) (encNat r)) : NatPred a r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encNat a]) = some [.nat a] := by
    simp only [List.map, evalTerm_encNat, sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r', hr', hp⟩ := hcs _ hseq a rfl
  rw [evalTerm_encNat] at hr'; cases hr'
  exact (natPred?_eq_some_iff a r).mp hp

theorem mm0_derives_natAdd {Rel : Set MM0Atom} {a b r : MM0Nat}
    (h : Derives mm0Rule Rel (mkApp "nat.add" [encNat a, encNat b]) (encNat r)) : NatAdd a b r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encNat a, encNat b]) =
      some [.nat a, .nat b] := by
    simp only [List.map, evalTerm_encNat, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq a b rfl
  rw [evalTerm_encNat] at hr; cases hr
  exact (natAddFn_eq_iff a b _).mp rfl

theorem mm0_derives_natCmp {Rel : Set MM0Atom} {a b : MM0Nat} {r : MCmp}
    (h : Derives mm0Rule Rel (mkApp "nat.cmp" [encNat a, encNat b]) (encCmp r)) : NatCmp a b r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encNat a, encNat b]) =
      some [.nat a, .nat b] := by
    simp only [List.map, evalTerm_encNat, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq a b rfl
  rw [evalTerm_encCmp] at hr; cases hr
  exact (natCmpFn_eq_iff a b _).mp rfl

theorem mm0_derives_natEq {Rel : Set MM0Atom} {a b : MM0Nat} {r : MBool}
    (h : Derives mm0Rule Rel (mkApp "nat.eq" [encNat a, encNat b]) (encBool r)) : NatEq a b r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encNat a, encNat b]) =
      some [.nat a, .nat b] := by
    simp only [List.map, evalTerm_encNat, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq a b rfl
  rw [evalTerm_encBool] at hr; cases hr
  exact (natEqFn_eq_iff a b _).mp rfl

theorem mm0_derives_natLt {Rel : Set MM0Atom} {a b : MM0Nat} {r : MBool}
    (h : Derives mm0Rule Rel (mkApp "nat.lt" [encNat a, encNat b]) (encBool r)) : NatLt a b r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encNat a, encNat b]) =
      some [.nat a, .nat b] := by
    simp only [List.map, evalTerm_encNat, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq a b rfl
  rw [evalTerm_encBool] at hr; cases hr
  exact (natLtFn_eq_iff a b _).mp rfl

theorem mm0_derives_dsPush {Rel : Set MM0Atom} {b : DBit} {d r : DepSet}
    (h : Derives mm0Rule Rel (mkApp "ds.push" [encBit b, encDepSet d]) (encDepSet r)) :
    DsPush b d r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encBit b, encDepSet d]) =
      some [.bit b, .depSet d] := by
    simp only [List.map, evalTerm_encBit, evalTerm_encDepSet, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq b d rfl
  rw [evalTerm_encDepSet] at hr; cases hr
  exact (dsPushFn_eq_iff b d _).mp rfl

theorem mm0_derives_dsOr {Rel : Set MM0Atom} {a b r : DepSet}
    (h : Derives mm0Rule Rel (mkApp "ds.or" [encDepSet a, encDepSet b]) (encDepSet r)) :
    DsOr a b r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encDepSet a, encDepSet b]) =
      some [.depSet a, .depSet b] := by
    simp only [List.map, evalTerm_encDepSet, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq a b rfl
  rw [evalTerm_encDepSet] at hr; cases hr
  exact (dsOrFn_eq_iff a b _).mp rfl

theorem mm0_derives_dsAnd {Rel : Set MM0Atom} {a b r : DepSet}
    (h : Derives mm0Rule Rel (mkApp "ds.and" [encDepSet a, encDepSet b]) (encDepSet r)) :
    DsAnd a b r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encDepSet a, encDepSet b]) =
      some [.depSet a, .depSet b] := by
    simp only [List.map, evalTerm_encDepSet, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq a b rfl
  rw [evalTerm_encDepSet] at hr; cases hr
  exact (dsAndFn_eq_iff a b _).mp rfl

theorem mm0_derives_dsAndnot {Rel : Set MM0Atom} {a b r : DepSet}
    (h : Derives mm0Rule Rel (mkApp "ds.andnot" [encDepSet a, encDepSet b]) (encDepSet r)) :
    DsAndnot a b r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encDepSet a, encDepSet b]) =
      some [.depSet a, .depSet b] := by
    simp only [List.map, evalTerm_encDepSet, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq a b rfl
  rw [evalTerm_encDepSet] at hr; cases hr
  exact (dsAndnotFn_eq_iff a b _).mp rfl

theorem mm0_derives_dsEq {Rel : Set MM0Atom} {a b : DepSet} {r : MBool}
    (h : Derives mm0Rule Rel (mkApp "ds.eq" [encDepSet a, encDepSet b]) (encBool r)) :
    DsEq a b r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encDepSet a, encDepSet b]) =
      some [.depSet a, .depSet b] := by
    simp only [List.map, evalTerm_encDepSet, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq a b rfl
  rw [evalTerm_encBool] at hr; cases hr
  exact (dsEqFn_eq_iff a b _).mp rfl

theorem mm0_derives_dsSingle {Rel : Set MM0Atom} {k : MM0Nat} {r : DepSet}
    (h : Derives mm0Rule Rel (mkApp "ds.single" [encNat k]) (encDepSet r)) : DsSingle k r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encNat k]) = some [.nat k] := by
    simp only [List.map, evalTerm_encNat, sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r', hr', hs⟩ := hcs _ hseq k rfl
  rw [evalTerm_encDepSet] at hr'; cases hr'
  exact (dsSingle?_eq_some_iff k r).mp hs

theorem mm0_derives_dsMask {Rel : Set MM0Atom} {k : MM0Nat} {r : DepSet}
    (h : Derives mm0Rule Rel (mkApp "ds.mask" [encNat k]) (encDepSet r)) : DsMask k r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encNat k]) = some [.nat k] := by
    simp only [List.map, evalTerm_encNat, sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r', hr', hm⟩ := hcs _ hseq k rfl
  rw [evalTerm_encDepSet] at hr'; cases hr'
  exact (dsMask?_eq_some_iff k r).mp hm

theorem mm0_derives_dsBelow {Rel : Set MM0Atom} {d : DepSet} {k : MM0Nat} {r : MBool}
    (h : Derives mm0Rule Rel (mkApp "ds.below" [encDepSet d, encNat k]) (encBool r)) :
    DsBelow d k r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encDepSet d, encNat k]) =
      some [.depSet d, .nat k] := by
    simp only [List.map, evalTerm_encDepSet, evalTerm_encNat, sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r', hr', hb⟩ := hcs _ hseq d k rfl
  rw [evalTerm_encBool] at hr'; cases hr'
  exact (dsBelow?_eq_some_iff d k r).mp hb

theorem mm0_derives_nsEq {Rel : Set MM0Atom} {a b : IdSet} {r : MBool}
    (h : Derives mm0Rule Rel (mkApp "ns.eq" [encIdSet a, encIdSet b]) (encBool r)) :
    NsEq a b r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encIdSet a, encIdSet b]) =
      some [.idSet a, .idSet b] := by
    simp only [List.map, evalTerm_encIdSet, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq a b rfl
  rw [evalTerm_encBool] at hr; cases hr
  exact (nsEqFn_eq_iff a b _).mp rfl

theorem mm0_derives_depsEq {Rel : Set MM0Atom} {a b : Deps} {r : MBool}
    (h : Derives mm0Rule Rel (mkApp "deps.eq" [encDeps a, encDeps b]) (encBool r)) :
    DepsEq a b r := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encDeps a, encDeps b]) =
      some [.deps a, .deps b] := by
    simp only [List.map, evalTerm_encDeps, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq a b rfl
  rw [evalTerm_encBool] at hr; cases hr
  exact (depsEqFn_eq_iff a b _).mp rfl

/-! ## Section 4: Pillar 2 — Direct `#module_file` Typed Holes & Anti-Circularity -/

theorem mm0_derives_nsHas {Rel : Set MM0Atom} {s : IdSet} {n : MM0Nat} {r : MBool}
    (h : Derives mm0Rule Rel (mkApp "ns.has" [encIdSet s, encNat n]) (encBool r)) :
    r = MBool.ofBool (nsHas s n) := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encIdSet s, encNat n]) =
      some [.idSet s, .nat n] := by
    simp only [List.map, evalTerm_encIdSet, evalTerm_encNat, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq s n rfl
  rw [evalTerm_encBool] at hr; cases hr; rfl

theorem mm0_derives_nsSingle {Rel : Set MM0Atom} {n : MM0Nat} {r : IdSet}
    (h : Derives mm0Rule Rel (mkApp "ns.single" [encNat n]) (encIdSet r)) :
    r = nsSingle n := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encNat n]) = some [.nat n] := by
    simp only [List.map, evalTerm_encNat, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq n rfl
  rw [evalTerm_encIdSet] at hr; cases hr; rfl

theorem mm0_derives_nsUnion {Rel : Set MM0Atom} {a b r : IdSet}
    (h : Derives mm0Rule Rel (mkApp "ns.union" [encIdSet a, encIdSet b]) (encIdSet r)) :
    r = nsUnion a b := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encIdSet a, encIdSet b]) =
      some [.idSet a, .idSet b] := by
    simp only [List.map, evalTerm_encIdSet, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq a b rfl
  rw [evalTerm_encIdSet] at hr; cases hr; rfl

private theorem thyFillHole_ok_implies_guard {st tt kt : M0Table} {ht : M0HoleTrie}
    {h : Nat} {fillDeps : Deps} {t' : M0Thy}
    (hFill : ThyFillHole (.thy st tt kt ht) (.ofNat h) fillDeps (.ok t')) :
    ∃ rAxs rHs,
      DepsResolve ht fillDeps ⟨rAxs, rHs⟩ ∧
      fillHoleGuard h rHs = true := by
  cases hFill with
  | mk hE =>
    generalize hEntry : htGetFn ht (.ofNat h) = entry at hE
    generalize hResOut : M0ThyRes.ok t' = res at hE
    cases hE with
    | absent | ax | thm | semAx | semThm => cases hResOut
    | @hole _ _ _ _ _ _ _ _ _ _ rAxs rHs _ hRes =>
      refine ⟨rAxs, rHs, hRes, ?_⟩
      unfold fillHoleGuard
      cases hHas : nsHas rHs (.ofNat h) with
      | false => rfl
      | true =>
        simp [nsHasFn, hHas, MBool.ofBool, thyFillHoleCycFn] at hResOut
    | @semHole _ _ _ _ _ _ _ _ _ _ rAxs rHs _ hRes =>
      refine ⟨rAxs, rHs, hRes, ?_⟩
      unfold fillHoleGuard
      cases hHas : nsHas rHs (.ofNat h) with
      | false => rfl
      | true =>
        simp [nsHasFn, hHas, MBool.ofBool, thyFillHoleCycSemFn] at hResOut

/-- **Direct `#module_file` `thy.fill-hole` Anti-Circularity Soundness**:
whenever literal `MM0Kernel.module` derives `thy.fill-hole(thy(st, tt, kt, ht), h, fillDeps) ~> tres.ok(t')`,
the resolved hole-dependency set `rHs` strictly passes `RuleModuleHoleSoundness.fillHoleGuard h rHs = true`
(refusing both direct self-cycles via `fillHoleGuard_refuses_self` and transitive cycles via
`fillHoleGuard_refuses_transitive`). -/
theorem mm0_derives_thyFillHole_ok_acyclic {Rel : Set MM0Atom}
    {st tt kt : M0Table} {ht : M0HoleTrie} {h : Nat} {fillDeps : Deps} {t' : M0Thy}
    (hDer : Derives mm0Rule Rel
      (mkApp "thy.fill-hole" [encThy (.thy st tt kt ht), encNat (.ofNat h), encDeps fillDeps])
      (mkApp "tres.ok" [encThy t'])) :
    ∃ rAxs rHs,
      DepsResolve ht fillDeps ⟨rAxs, rHs⟩ ∧
      fillHoleGuard h rHs = true := by
  have hcs := mm0_derives_sound hDer
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy (.thy st tt kt ht), encNat (.ofNat h), encDeps fillDeps]) =
      some [.thy (.thy st tt kt ht), .nat (.ofNat h), .deps fillDeps] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encNat, evalTerm_encDeps,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hFill⟩ := hcs _ hseq (.thy st tt kt ht) (.ofNat h) fillDeps rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encThy, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.thyRes (.ok t')) = some (.thyRes r) at hr
  cases hr
  exact thyFillHole_ok_implies_guard hFill

/-- **T1 Disciplined Terminal-Run `thy.fill-hole` Anti-Circularity Soundness**:
any disciplined terminal execution of `reading mm0Rule` producing a `valueRow` for
`thy.fill-hole` accepting `tres.ok(t')` certifies `fillHoleGuard h rHs = true`. -/
theorem mm0_terminal_run_thyFillHole_ok_acyclic (discipline : Discipline) (timing : AskTiming)
    {Rel : Finset MM0Atom} {C₀ : MM0Term}
    {st tt kt : M0Table} {ht : M0HoleTrie} {h : Nat} {fillDeps : Deps} {t' : M0Thy}
    (ground : C₀.isGround) (relGround : ∀ a ∈ Rel, a.isGround)
    {after : Finset MM0Term}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading mm0Rule)) (seed C₀ Rel) after)
    (terminal : TerminalWith discipline timing (reading mm0Rule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading mm0Rule) after)
    (hIn : valueRow
      (mkApp "thy.fill-hole" [encThy (.thy st tt kt ht), encNat (.ofNat h), encDeps fillDeps])
      (mkApp "tres.ok" [encThy t']) ∈ after) :
    ∃ rAxs rHs,
      DepsResolve ht fillDeps ⟨rAxs, rHs⟩ ∧
      fillHoleGuard h rHs = true := by
  have hcs := mm0_terminal_run_sound discipline timing ground relGround run terminal uniquePolicy hIn
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy (.thy st tt kt ht), encNat (.ofNat h), encDeps fillDeps]) =
      some [.thy (.thy st tt kt ht), .nat (.ofNat h), .deps fillDeps] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encNat, evalTerm_encDeps,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hFill⟩ := hcs _ hseq (.thy st tt kt ht) (.ofNat h) fillDeps rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encThy, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.thyRes (.ok t')) = some (.thyRes r) at hr
  cases hr
  exact thyFillHole_ok_implies_guard hFill

/-! ## Section 5: Pillar 3 — Direct `#module_file` Phase B Semantic Soundness -/

theorem mm0_derives_thyEmpty {Rel : Set MM0Atom} {t : M0Thy}
    (h : Derives mm0Rule Rel (mkApp "thy.empty" []) (encThy t)) :
    t = thyEmptyFn := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) ([] : List MM0Term)) = some [] := rfl
  have hr := hcs _ hseq rfl
  rw [evalTerm_encThy] at hr; cases hr; rfl

theorem mm0_derives_semAdmitSort {Rel : Set MM0Atom} {t t' : M0Thy} {th : SemThy}
    (hrel : ThySemRel t th) (info : SortInfo)
    (h : Derives mm0Rule Rel
      (mkApp "sem.admit-sort" [encThy t, encSortMods (ofSortInfo info)])
      (mkApp "tres.ok" [encThy t'])) :
    ∃ th', semAdmit th (.sort info) = some th' ∧ ThySemRel t' th' := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy t, encSortMods (ofSortInfo info)]) =
      some [.thy t, .sortMods (ofSortInfo info)] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encSortMods, sequenceOption_cons_some,
      sequenceOption_nil]; rfl
  have hr := hcs _ hseq t (ofSortInfo info) rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encThy, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.thyRes (.ok t')) = some (.thyRes (semAdmitSortFn t (ofSortInfo info))) at hr
  cases hr
  exact semAdmitSortFn_refines hrel info rfl

theorem mm0_derives_semAdmitTerm {Rel : Set MM0Atom} {t t' : M0Thy} {th : SemThy}
    (hrel : ThySemRel t th) (args : SemCtx) (retSort retDeps : Nat) (isLocal : MBool)
    (h : Derives mm0Rule Rel
      (mkApp "sem.admit-term" [encThy t, encSemBinderList (ofSemCtx args),
        encNat (.ofNat retSort), encDepSet (DepSet.ofNat retDeps), encBool isLocal])
      (mkApp "tres.ok" [encThy t'])) :
    ∃ th', semAdmit th (.term args retSort retDeps) = some th' ∧ ThySemRel t' th' := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy t, encSemBinderList (ofSemCtx args), encNat (.ofNat retSort),
         encDepSet (DepSet.ofNat retDeps), encBool isLocal]) =
      some [.thy t, .semBinderList (ofSemCtx args), .nat (.ofNat retSort),
            .depSet (DepSet.ofNat retDeps), .bool isLocal] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encSemBinderList, evalTerm_encNat,
      evalTerm_encDepSet, evalTerm_encBool, sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hadm⟩ := hcs _ hseq t (ofSemCtx args) (.ofNat retSort) (DepSet.ofNat retDeps) isLocal rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encThy, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.thyRes (.ok t')) = some (.thyRes r) at hr
  cases hr
  exact semAdmitTerm?_refines hrel args retSort retDeps isLocal hadm

theorem mm0_derives_semAdmitDef {Rel : Set MM0Atom} {t t' : M0Thy} {th : SemThy}
    (hrel : ThySemRel t th) (args : SemCtx) (retSort retDeps : Nat)
    (dummies : List Nat) (body : SemExpr) (isLocal : MBool)
    (h : Derives mm0Rule Rel
      (mkApp "sem.admit-def" [encThy t, encSemBinderList (ofSemCtx args),
        encNat (.ofNat retSort), encDepSet (DepSet.ofNat retDeps),
        encNatList (ofNatList dummies), encExpr (ofSemExpr body), encBool isLocal])
      (mkApp "tres.ok" [encThy t'])) :
    ∃ th', semAdmit th (.defDecl args retSort retDeps dummies body) = some th' ∧
      ThySemRel t' th' := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy t, encSemBinderList (ofSemCtx args), encNat (.ofNat retSort),
         encDepSet (DepSet.ofNat retDeps), encNatList (ofNatList dummies),
         encExpr (ofSemExpr body), encBool isLocal]) =
      some [.thy t, .semBinderList (ofSemCtx args), .nat (.ofNat retSort),
            .depSet (DepSet.ofNat retDeps), .natList (ofNatList dummies),
            .expr (ofSemExpr body), .bool isLocal] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encSemBinderList, evalTerm_encNat,
      evalTerm_encDepSet, evalTerm_encNatList, evalTerm_encExpr, evalTerm_encBool,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hadm⟩ := hcs _ hseq t (ofSemCtx args) (.ofNat retSort) (DepSet.ofNat retDeps)
    (ofNatList dummies) (ofSemExpr body) isLocal rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encThy, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.thyRes (.ok t')) = some (.thyRes r) at hr
  cases hr
  exact semAdmitDef?_refines hrel args retSort retDeps dummies body isLocal hadm

theorem mm0_derives_semAdmitAxiom {Rel : Set MM0Atom} {t t' : M0Thy} {th : SemThy}
    (hrel : ThySemRel t th) (args : SemCtx) (hyps : List SemExpr) (concl : SemExpr)
    (isLocal : MBool)
    (h : Derives mm0Rule Rel
      (mkApp "sem.admit-axiom" [encThy t, encSemBinderList (ofSemCtx args),
        encExprList (ofSemExprList hyps), encExpr (ofSemExpr concl), encBool isLocal])
      (mkApp "tres.ok" [encThy t'])) :
    ∃ th', semAdmit th (.axiomDecl args hyps concl) = some th' ∧ ThySemRel t' th' := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy t, encSemBinderList (ofSemCtx args), encExprList (ofSemExprList hyps),
         encExpr (ofSemExpr concl), encBool isLocal]) =
      some [.thy t, .semBinderList (ofSemCtx args), .exprList (ofSemExprList hyps),
            .expr (ofSemExpr concl), .bool isLocal] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encSemBinderList, evalTerm_encExprList,
      evalTerm_encExpr, evalTerm_encBool, sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hadm⟩ := hcs _ hseq t (ofSemCtx args) (ofSemExprList hyps) (ofSemExpr concl) isLocal rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encThy, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.thyRes (.ok t')) = some (.thyRes r) at hr
  cases hr
  exact semAdmitAxiom?_refines hrel args hyps concl isLocal hadm

theorem mm0_derives_semAdmitThm {Rel : Set MM0Atom} {t t' : M0Thy} {th : SemThy}
    (hrel : ThySemRel t th) (args : SemCtx) (hyps : List SemExpr) (concl : SemExpr)
    (dummies : List Nat) (proof : SemProofW) (isLocal : MBool)
    (h : Derives mm0Rule Rel
      (mkApp "sem.admit-thm" [encThy t, encSemBinderList (ofSemCtx args),
        encExprList (ofSemExprList hyps), encExpr (ofSemExpr concl),
        encNatList (ofNatList dummies), encProofW (ofSemProofW proof), encBool isLocal])
      (mkApp "tres.ok" [encThy t'])) :
    ∃ th', semAdmit th (.theoremDecl args hyps concl dummies proof) = some th' ∧
      ThySemRel t' th' := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy t, encSemBinderList (ofSemCtx args), encExprList (ofSemExprList hyps),
         encExpr (ofSemExpr concl), encNatList (ofNatList dummies),
         encProofW (ofSemProofW proof), encBool isLocal]) =
      some [.thy t, .semBinderList (ofSemCtx args), .exprList (ofSemExprList hyps),
            .expr (ofSemExpr concl), .natList (ofNatList dummies),
            .proofW (ofSemProofW proof), .bool isLocal] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encSemBinderList, evalTerm_encExprList,
      evalTerm_encExpr, evalTerm_encNatList, evalTerm_encProofW, evalTerm_encBool,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hadm⟩ := hcs _ hseq t (ofSemCtx args) (ofSemExprList hyps) (ofSemExpr concl)
    (ofNatList dummies) (ofSemProofW proof) isLocal rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encThy, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.thyRes (.ok t')) = some (.thyRes r) at hr
  cases hr
  exact semAdmitThm_refines hrel args hyps concl dummies proof isLocal hadm

/-- T1 disciplined terminal-run soundness for `sem.admit-thm`. -/
theorem mm0_terminal_run_semAdmitThm (discipline : Discipline) (timing : AskTiming)
    {Rel : Finset MM0Atom} {C₀ : MM0Term} {t t' : M0Thy} {th : SemThy}
    (hrel : ThySemRel t th) (args : SemCtx) (hyps : List SemExpr) (concl : SemExpr)
    (dummies : List Nat) (proof : SemProofW) (isLocal : MBool)
    (ground : C₀.isGround) (relGround : ∀ a ∈ Rel, a.isGround)
    {after : Finset MM0Term}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading mm0Rule)) (seed C₀ Rel) after)
    (terminal : TerminalWith discipline timing (reading mm0Rule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading mm0Rule) after)
    (hIn : valueRow
      (mkApp "sem.admit-thm" [encThy t, encSemBinderList (ofSemCtx args),
        encExprList (ofSemExprList hyps), encExpr (ofSemExpr concl),
        encNatList (ofNatList dummies), encProofW (ofSemProofW proof), encBool isLocal])
      (mkApp "tres.ok" [encThy t']) ∈ after) :
    ∃ th', semAdmit th (.theoremDecl args hyps concl dummies proof) = some th' ∧
      ThySemRel t' th' := by
  have hcs := mm0_terminal_run_sound discipline timing ground relGround run terminal uniquePolicy hIn
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy t, encSemBinderList (ofSemCtx args), encExprList (ofSemExprList hyps),
         encExpr (ofSemExpr concl), encNatList (ofNatList dummies),
         encProofW (ofSemProofW proof), encBool isLocal]) =
      some [.thy t, .semBinderList (ofSemCtx args), .exprList (ofSemExprList hyps),
            .expr (ofSemExpr concl), .natList (ofNatList dummies),
            .proofW (ofSemProofW proof), .bool isLocal] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encSemBinderList, evalTerm_encExprList,
      evalTerm_encExpr, evalTerm_encNatList, evalTerm_encProofW, evalTerm_encBool,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hadm⟩ := hcs _ hseq t (ofSemCtx args) (ofSemExprList hyps) (ofSemExpr concl)
    (ofNatList dummies) (ofSemProofW proof) isLocal rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encThy, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.thyRes (.ok t')) = some (.thyRes r) at hr
  cases hr
  exact semAdmitThm_refines hrel args hyps concl dummies proof isLocal hadm

/-- Literal `#module_file` multi-step Phase B admission sequence: every single step is a genuine
`Derives mm0Rule Rel` derivation of `sem.admit-{sort,term,def,axiom,thm}`. -/
inductive SourceSemRun (Rel : Set MM0Atom) : M0Thy → List SemAdmission → M0Thy → Prop where
  | nil (t : M0Thy) : SourceSemRun Rel t [] t
  | sort {t t1 t2 : M0Thy} {info : SortInfo} {rest : List SemAdmission} :
      Derives mm0Rule Rel
        (mkApp "sem.admit-sort" [encThy t, encSortMods (ofSortInfo info)])
        (mkApp "tres.ok" [encThy t1]) →
      SourceSemRun Rel t1 rest t2 →
      SourceSemRun Rel t (.sort info :: rest) t2
  | term {t t1 t2 : M0Thy} {args : SemCtx} {retSort retDeps : Nat} {isLocal : MBool}
      {rest : List SemAdmission} :
      Derives mm0Rule Rel
        (mkApp "sem.admit-term" [encThy t, encSemBinderList (ofSemCtx args),
          encNat (.ofNat retSort), encDepSet (DepSet.ofNat retDeps), encBool isLocal])
        (mkApp "tres.ok" [encThy t1]) →
      SourceSemRun Rel t1 rest t2 →
      SourceSemRun Rel t (.term args retSort retDeps :: rest) t2
  | defDecl {t t1 t2 : M0Thy} {args : SemCtx} {retSort retDeps : Nat}
      {dummies : List Nat} {body : SemExpr} {isLocal : MBool} {rest : List SemAdmission} :
      Derives mm0Rule Rel
        (mkApp "sem.admit-def" [encThy t, encSemBinderList (ofSemCtx args),
          encNat (.ofNat retSort), encDepSet (DepSet.ofNat retDeps),
          encNatList (ofNatList dummies), encExpr (ofSemExpr body), encBool isLocal])
        (mkApp "tres.ok" [encThy t1]) →
      SourceSemRun Rel t1 rest t2 →
      SourceSemRun Rel t (.defDecl args retSort retDeps dummies body :: rest) t2
  | axiomDecl {t t1 t2 : M0Thy} {args : SemCtx} {hyps : List SemExpr} {concl : SemExpr}
      {isLocal : MBool} {rest : List SemAdmission} :
      Derives mm0Rule Rel
        (mkApp "sem.admit-axiom" [encThy t, encSemBinderList (ofSemCtx args),
          encExprList (ofSemExprList hyps), encExpr (ofSemExpr concl), encBool isLocal])
        (mkApp "tres.ok" [encThy t1]) →
      SourceSemRun Rel t1 rest t2 →
      SourceSemRun Rel t (.axiomDecl args hyps concl :: rest) t2
  | theoremDecl {t t1 t2 : M0Thy} {args : SemCtx} {hyps : List SemExpr} {concl : SemExpr}
      {dummies : List Nat} {proof : SemProofW} {isLocal : MBool} {rest : List SemAdmission} :
      Derives mm0Rule Rel
        (mkApp "sem.admit-thm" [encThy t, encSemBinderList (ofSemCtx args),
          encExprList (ofSemExprList hyps), encExpr (ofSemExpr concl),
          encNatList (ofNatList dummies), encProofW (ofSemProofW proof), encBool isLocal])
        (mkApp "tres.ok" [encThy t1]) →
      SourceSemRun Rel t1 rest t2 →
      SourceSemRun Rel t (.theoremDecl args hyps concl dummies proof :: rest) t2

theorem sourceSemRun_refines_semRun {Rel : Set MM0Atom} {t t' : M0Thy} {th : SemThy}
    {reqs : List SemAdmission}
    (hrel : ThySemRel t th) (hrun : SourceSemRun Rel t reqs t') :
    ∃ th', semRun th reqs = some th' ∧ ThySemRel t' th' := by
  induction hrun generalizing th with
  | nil _ => exact ⟨th, rfl, hrel⟩
  | sort h1 _ ih =>
    obtain ⟨th1, ha, hr1⟩ := mm0_derives_semAdmitSort hrel _ h1
    obtain ⟨th2, hrun2, hr2⟩ := ih hr1
    exact ⟨th2, by simp [semRun, ha, hrun2], hr2⟩
  | term h1 _ ih =>
    obtain ⟨th1, ha, hr1⟩ := mm0_derives_semAdmitTerm hrel _ _ _ _ h1
    obtain ⟨th2, hrun2, hr2⟩ := ih hr1
    exact ⟨th2, by simp [semRun, ha, hrun2], hr2⟩
  | defDecl h1 _ ih =>
    obtain ⟨th1, ha, hr1⟩ := mm0_derives_semAdmitDef hrel _ _ _ _ _ _ h1
    obtain ⟨th2, hrun2, hr2⟩ := ih hr1
    exact ⟨th2, by simp [semRun, ha, hrun2], hr2⟩
  | axiomDecl h1 _ ih =>
    obtain ⟨th1, ha, hr1⟩ := mm0_derives_semAdmitAxiom hrel _ _ _ _ h1
    obtain ⟨th2, hrun2, hr2⟩ := ih hr1
    exact ⟨th2, by simp [semRun, ha, hrun2], hr2⟩
  | theoremDecl h1 _ ih =>
    obtain ⟨th1, ha, hr1⟩ := mm0_derives_semAdmitThm hrel _ _ _ _ _ _ h1
    obtain ⟨th2, hrun2, hr2⟩ := ih hr1
    exact ⟨th2, by simp [semRun, ha, hrun2], hr2⟩

/-- **Closed End-to-End Phase B Whole-Theory Soundness Directly from `#module_file`**:
any theory built from literal `#module_file` `thy.empty` via `SourceSemRun` satisfies
`Kernel.Theory.WellFormed`. -/
theorem sourceSemRun_from_empty_wellFormed {Rel : Set MM0Atom} {t0 t : M0Thy}
    {reqs : List SemAdmission}
    (hEmpty : Derives mm0Rule Rel (mkApp "thy.empty" []) (encThy t0))
    (hRun : SourceSemRun Rel t0 reqs t) :
    ∃ th : SemThy,
      ThySemRel t th ∧
      (∃ adms : List Kernel.Admission, Kernel.Theory.Runs ({} : Kernel.Theory) adms th.toTheory) ∧
      Kernel.Theory.WellFormed th.toTheory := by
  have ht0 := mm0_derives_thyEmpty hEmpty
  subst ht0
  obtain ⟨th, hsem, hrel⟩ := sourceSemRun_refines_semRun thyEmptyFn_semRel hRun
  obtain ⟨hruns, hwf⟩ := semRun_from_empty_wellFormed hsem
  exact ⟨th, hrel, hruns, hwf⟩

private theorem semRun_append_singleton {th th1 th2 : SemThy}
    {reqs : List SemAdmission} {req : SemAdmission}
    (h1 : semRun th reqs = some th1) (h2 : semAdmit th1 req = some th2) :
    semRun th (reqs ++ [req]) = some th2 := by
  induction reqs generalizing th with
  | nil =>
    simp only [semRun, Option.some.injEq] at h1
    subst h1
    simp [semRun, h2]
  | cons r rs ih =>
    simp only [List.cons_append, semRun] at h1 ⊢
    cases ha : semAdmit th r with
    | none => simp [ha] at h1
    | some tm =>
      simp only [ha] at h1
      exact ih h1

/-- **Closed End-to-End Phase B Theorem Soundness Directly from `#module_file`**:
when literal `#module_file` `MM0Kernel.module` starts from `thy.empty`, executes a `SourceSemRun`
prefix to `t`, and admits a theorem via `sem.admit-thm`, the resulting MM0 kernel theory is
well-formed, the theorem is authorized, its proof witness checks, its conclusion is derived in
`Kernel.Derives`, and its statement satisfies `Kernel.Preterm.IsStatement`. -/
theorem sourceSemRun_from_empty_theorem_derives {Rel : Set MM0Atom}
    {t0 t t' : M0Thy} {prefixReqs : List SemAdmission}
    {args : SemCtx} {hyps : List SemExpr} {concl : SemExpr}
    {dummies : List Nat} {proof : SemProofW} {isLocal : MBool}
    (hEmpty : Derives mm0Rule Rel (mkApp "thy.empty" []) (encThy t0))
    (hPref : SourceSemRun Rel t0 prefixReqs t)
    (hThm : Derives mm0Rule Rel
      (mkApp "sem.admit-thm" [encThy t, encSemBinderList (ofSemCtx args),
        encExprList (ofSemExprList hyps), encExpr (ofSemExpr concl),
        encNatList (ofNatList dummies), encProofW (ofSemProofW proof), encBool isLocal])
      (mkApp "tres.ok" [encThy t'])) :
    ∃ th th' : SemThy,
      ThySemRel t th ∧ ThySemRel t' th' ∧
      let decl : Kernel.TheoremDecl := ⟨args.toContext, hyps.map SemExpr.toPreterm, concl.toPreterm⟩
      let pctx : Kernel.Context := Kernel.Admission.proofContext decl dummies
      Kernel.Theory.WellFormed th.toTheory ∧
      Kernel.Theory.WellFormed th'.toTheory ∧
      Kernel.Admission.Authorized th.toTheory
        (.theoremDecl th.thms.length decl dummies proof.toProofWitness) ∧
      Kernel.ProofWitness.Checks th.toTheory.termSignature th.toTheory.definitionSignature
        th.toTheory.theoremSignature pctx (hyps.map SemExpr.toPreterm)
        proof.toProofWitness concl.toPreterm ∧
      Kernel.Derives th.toTheory.termSignature th.toTheory.definitionSignature
        th.toTheory.theoremSignature pctx (hyps.map SemExpr.toPreterm) concl.toPreterm ∧
      Kernel.Preterm.IsStatement th.toTheory.sortSignature th.toTheory.termSignature
        args.toContext concl.toPreterm := by
  have ht0 := mm0_derives_thyEmpty hEmpty
  subst ht0
  obtain ⟨th, hpref, hrel⟩ := sourceSemRun_refines_semRun thyEmptyFn_semRel hPref
  obtain ⟨th', hadm, hrel'⟩ := mm0_derives_semAdmitThm hrel args hyps concl dummies proof isLocal hThm
  have hfull := semRun_append_singleton hpref hadm
  exact ⟨th, th', hrel, hrel', semRun_from_empty_theorem_derives hfull hpref⟩

/-! ## Section 6: Pillar 4 — Direct `#module_file` Phase A Strict MMB Soundness -/

theorem mm0_derives_mmbStmtSort {Rel : Set MM0Atom} {t t' : M0Thy}
    {numSorts sz data : Nat} {info : SortInfo}
    (h : Derives mm0Rule Rel
      (mkApp "mmb.stmt-sort" [encThy t, encNat (.ofNat numSorts), encNat (.ofNat sz),
        encNat (.ofNat data), encSortMods (ofSortInfo info)])
      (mkApp "tres.ok" [encThy t'])) :
    mmbStmtSortFn t (.ofNat numSorts) (.ofNat sz) (.ofNat data) (ofSortInfo info) = .ok t' := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy t, encNat (.ofNat numSorts), encNat (.ofNat sz),
         encNat (.ofNat data), encSortMods (ofSortInfo info)]) =
      some [.thy t, .nat (.ofNat numSorts), .nat (.ofNat sz),
            .nat (.ofNat data), .sortMods (ofSortInfo info)] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encNat, evalTerm_encSortMods,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq t (.ofNat numSorts) (.ofNat sz) (.ofNat data) (ofSortInfo info) rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encThy, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.thyRes (.ok t')) = some (.thyRes _) at hr
  exact (MM0Val.thyRes.inj (Option.some.inj hr)).symm

theorem mm0_derives_mmbTermPrecheck {Rel : Set MM0Atom} {t : M0Thy} {numTerms retSort : Nat}
    (h : Derives mm0Rule Rel
      (mkApp "mmb.term-precheck" [encThy t, encNat (.ofNat numTerms), encNat (.ofNat retSort)])
      (mkApp "bres.ok" [])) :
    mmbTermPrecheckFn t (.ofNat numTerms) (.ofNat retSort) = .ok := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy t, encNat (.ofNat numTerms), encNat (.ofNat retSort)]) =
      some [.thy t, .nat (.ofNat numTerms), .nat (.ofNat retSort)] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encNat, sequenceOption_cons_some,
      sequenceOption_nil]; rfl
  have hr := hcs _ hseq t (.ofNat numTerms) (.ofNat retSort) rfl
  simp only [evalTerm_mkApp, List.map, sequenceOption_nil] at hr
  change some (MM0Val.boolRes .ok) = some (.boolRes _) at hr
  exact (MM0Val.boolRes.inj (Option.some.inj hr)).symm

theorem mm0_derives_mmbStmtTermPrim {Rel : Set MM0Atom} {t t' : M0Thy}
    {bodyOff nextOff retSort : Nat} {isLocal : MBool} {argTys : M0MbTyList} {retTy : M0MbTy}
    (h : Derives mm0Rule Rel
      (mkApp "mmb.stmt-term-prim" [encThy t, encNat (.ofNat bodyOff), encNat (.ofNat nextOff),
        encBool isLocal, encNat (.ofNat retSort), encMbTyList argTys, encMbTy retTy])
      (mkApp "tres.ok" [encThy t'])) :
    mmbStmtTermPrim? t (.ofNat bodyOff) (.ofNat nextOff) isLocal (.ofNat retSort) argTys retTy =
      some (.ok t') := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy t, encNat (.ofNat bodyOff), encNat (.ofNat nextOff), encBool isLocal,
         encNat (.ofNat retSort), encMbTyList argTys, encMbTy retTy]) =
      some [.thy t, .nat (.ofNat bodyOff), .nat (.ofNat nextOff), .bool isLocal,
            .nat (.ofNat retSort), .mbTyList argTys, .mbTy retTy] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encNat, evalTerm_encBool,
      evalTerm_encMbTyList, evalTerm_encMbTy, sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hp⟩ := hcs _ hseq t (.ofNat bodyOff) (.ofNat nextOff) isLocal (.ofNat retSort)
    argTys retTy rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encThy, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.thyRes (.ok t')) = some (.thyRes r) at hr
  cases hr; exact hp

theorem mm0_derives_mmbDefBegin {Rel : Set MM0Atom} {t : M0Thy} {pol : M0Policy}
    {retSort : Nat} {argTys : M0MbTyList} {retTy : M0MbTy} {ms : M0MbState}
    (h : Derives mm0Rule Rel
      (mkApp "mmb.def-begin" [encThy t, encPolicy pol, encNat (.ofNat retSort),
        encMbTyList argTys, encMbTy retTy])
      (mkApp "sres.ok" [encMbState ms])) :
    mmbDefBegin? t pol (.ofNat retSort) argTys retTy = some (.ok ms) := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy t, encPolicy pol, encNat (.ofNat retSort), encMbTyList argTys, encMbTy retTy]) =
      some [.thy t, .policy pol, .nat (.ofNat retSort), .mbTyList argTys, .mbTy retTy] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encPolicy, evalTerm_encNat,
      evalTerm_encMbTyList, evalTerm_encMbTy, sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hb⟩ := hcs _ hseq t pol (.ofNat retSort) argTys retTy rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encMbState, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.stateRes (.ok ms)) = some (.stateRes r) at hr
  cases hr; exact hb

theorem mm0_derives_mmbDefFinish {Rel : Set MM0Atom} {ms : M0MbState}
    {endOff nextOff retSort : Nat} {isLocal : MBool}
    {argTys : M0MbTyList} {retTy : M0MbTy} {ucs : M0UCmdList} {t' : M0Thy}
    (h : Derives mm0Rule Rel
      (mkApp "mmb.def-finish" [encMbState ms, encNat (.ofNat endOff), encNat (.ofNat nextOff),
        encBool isLocal, encNat (.ofNat retSort), encMbTyList argTys, encMbTy retTy, encUCmdList ucs])
      (mkApp "tres.ok" [encThy t'])) :
    mmbDefFinishFn ms (.ofNat endOff) (.ofNat nextOff) isLocal (.ofNat retSort) argTys retTy ucs =
      .ok t' := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encMbState ms, encNat (.ofNat endOff), encNat (.ofNat nextOff), encBool isLocal,
         encNat (.ofNat retSort), encMbTyList argTys, encMbTy retTy, encUCmdList ucs]) =
      some [.mbState ms, .nat (.ofNat endOff), .nat (.ofNat nextOff), .bool isLocal,
            .nat (.ofNat retSort), .mbTyList argTys, .mbTy retTy, .uCmdList ucs] := by
    simp only [List.map, evalTerm_encMbState, evalTerm_encNat, evalTerm_encBool,
      evalTerm_encMbTyList, evalTerm_encMbTy, evalTerm_encUCmdList,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq ms (.ofNat endOff) (.ofNat nextOff) isLocal (.ofNat retSort) argTys retTy ucs rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encThy, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.thyRes (.ok t')) = some (.thyRes _) at hr
  exact (MM0Val.thyRes.inj (Option.some.inj hr)).symm

theorem mm0_derives_mmbThmPrecheck {Rel : Set MM0Atom} {t : M0Thy} {numThms : Nat}
    (h : Derives mm0Rule Rel
      (mkApp "mmb.thm-precheck" [encThy t, encNat (.ofNat numThms)])
      (mkApp "bres.ok" [])) :
    mmbThmPrecheckFn t (.ofNat numThms) = .ok := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon) [encThy t, encNat (.ofNat numThms)]) =
      some [.thy t, .nat (.ofNat numThms)] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encNat, sequenceOption_cons_some,
      sequenceOption_nil]; rfl
  have hr := hcs _ hseq t (.ofNat numThms) rfl
  simp only [evalTerm_mkApp, List.map, sequenceOption_nil] at hr
  change some (MM0Val.boolRes .ok) = some (.boolRes _) at hr
  exact (MM0Val.boolRes.inj (Option.some.inj hr)).symm

theorem mm0_derives_mmbThmBegin {Rel : Set MM0Atom} {t : M0Thy} {pol : M0Policy}
    {argTys : M0MbTyList} {nh : MM0Nat} {ms : M0MbState}
    (h : Derives mm0Rule Rel
      (mkApp "mmb.thm-begin" [encThy t, encPolicy pol, encMbTyList argTys, encNat nh])
      (mkApp "sres.ok" [encMbState ms])) :
    mmbThmBegin? t pol argTys nh = some (.ok ms) := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy t, encPolicy pol, encMbTyList argTys, encNat nh]) =
      some [.thy t, .policy pol, .mbTyList argTys, .nat nh] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encPolicy, evalTerm_encMbTyList,
      evalTerm_encNat, sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hb⟩ := hcs _ hseq t pol argTys nh rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encMbState, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.stateRes (.ok ms)) = some (.stateRes r) at hr
  cases hr; exact hb

theorem mm0_derives_mmbThmFinish {Rel : Set MM0Atom} {ms : M0MbState}
    {endOff nextOff : Nat} {isThm isAxiom isLocal : MBool}
    {argTys : M0MbTyList} {ucs : M0UCmdList} {t' : M0Thy} {hrs : M0HoleRecList}
    (h : Derives mm0Rule Rel
      (mkApp "mmb.thm-finish" [encMbState ms, encNat (.ofNat endOff), encNat (.ofNat nextOff),
        encBool isThm, encBool isAxiom, encBool isLocal, encMbTyList argTys, encUCmdList ucs])
      (mkApp "tres.ok-holes" [encThy t', encHoleRecList hrs])) :
    mmbThmFinishFn ms (.ofNat endOff) (.ofNat nextOff) isThm isAxiom isLocal argTys ucs =
      .okHoles t' hrs := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encMbState ms, encNat (.ofNat endOff), encNat (.ofNat nextOff), encBool isThm,
         encBool isAxiom, encBool isLocal, encMbTyList argTys, encUCmdList ucs]) =
      some [.mbState ms, .nat (.ofNat endOff), .nat (.ofNat nextOff), .bool isThm,
            .bool isAxiom, .bool isLocal, .mbTyList argTys, .uCmdList ucs] := by
    simp only [List.map, evalTerm_encMbState, evalTerm_encNat, evalTerm_encBool,
      evalTerm_encMbTyList, evalTerm_encUCmdList, sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hr := hcs _ hseq ms (.ofNat endOff) (.ofNat nextOff) isThm isAxiom isLocal argTys ucs rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encThy, evalTerm_encHoleRecList,
    sequenceOption_cons_some, sequenceOption_nil] at hr
  change some (MM0Val.thyRes (.okHoles t' hrs)) = some (.thyRes _) at hr
  exact (MM0Val.thyRes.inj (Option.some.inj hr)).symm

theorem mm0_derives_mmbFinishFile {Rel : Set MM0Atom} {t : M0Thy}
    {numSorts numTerms numThms : Nat}
    (h : Derives mm0Rule Rel
      (mkApp "mmb.finish-file" [encThy t, encNat (.ofNat numSorts),
        encNat (.ofNat numTerms), encNat (.ofNat numThms)])
      (mkApp "bres.ok" [])) :
    mmbFinishFileFn t (.ofNat numSorts) (.ofNat numTerms) (.ofNat numThms) = .ok := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [encThy t, encNat (.ofNat numSorts), encNat (.ofNat numTerms), encNat (.ofNat numThms)]) =
      some [.thy t, .nat (.ofNat numSorts), .nat (.ofNat numTerms), .nat (.ofNat numThms)] := by
    simp only [List.map, evalTerm_encThy, evalTerm_encNat, sequenceOption_cons_some,
      sequenceOption_nil]; rfl
  have hr := hcs _ hseq t (.ofNat numSorts) (.ofNat numTerms) (.ofNat numThms) rfl
  simp only [evalTerm_mkApp, List.map, sequenceOption_nil] at hr
  change some (MM0Val.boolRes .ok) = some (.boolRes _) at hr
  exact (MM0Val.boolRes.inj (Option.some.inj hr)).symm

theorem mm0_derives_mmbStepProofs {Rel : Set MM0Atom} {ms ms' : M0MbState} {cmds : M0PCmdList}
    (h : Derives mm0Rule Rel
      (mkApp "mmb.step-proofs" [mkApp "sres.ok" [encMbState ms], encPCmdList cmds])
      (mkApp "sres.ok" [encMbState ms'])) :
    mmbStepProofs? (.ok ms) cmds = some (.ok ms') := by
  have hcs := mm0_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [mkApp "sres.ok" [encMbState ms], encPCmdList cmds]) =
      some [.stateRes (.ok ms), .pCmdList cmds] := by
    simp only [List.map, evalTerm_mkApp, evalTerm_encMbState, evalTerm_encPCmdList,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hs⟩ := hcs _ hseq (.ok ms) cmds rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encMbState, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.stateRes (.ok ms')) = some (.stateRes r) at hr
  cases hr; exact hs

/-- T1 disciplined terminal-run soundness for strict-mode `mmb.step-proofs` directly onto `kmRun`. -/
theorem mm0_terminal_run_mmbStepProofs_strict (discipline : Discipline) (timing : AskTiming)
    {Rel : Finset MM0Atom} {C₀ : MM0Term} {tables : Tables} {mode : Mode}
    {ms ms' : M0MbState} {st : State} {cmds : List KPCmd}
    (hRel : MbStateRel mode tables ms st)
    (ground : C₀.isGround) (relGround : ∀ a ∈ Rel, a.isGround)
    {after : Finset MM0Term}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading mm0Rule)) (seed C₀ Rel) after)
    (terminal : TerminalWith discipline timing (reading mm0Rule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading mm0Rule) after)
    (hIn : valueRow
      (mkApp "mmb.step-proofs" [mkApp "sres.ok" [encMbState ms], encPCmdList (ofKPCmdList cmds)])
      (mkApp "sres.ok" [encMbState ms']) ∈ after) :
    ∃ st', kmRun tables mode .strict st cmds = some st' ∧
      MbStateRel mode tables ms' st' := by
  have hcs := mm0_terminal_run_sound discipline timing ground relGround run terminal uniquePolicy hIn
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mm0EvalCon)
        [mkApp "sres.ok" [encMbState ms], encPCmdList (ofKPCmdList cmds)]) =
      some [.stateRes (.ok ms), .pCmdList (ofKPCmdList cmds)] := by
    simp only [List.map, evalTerm_mkApp, evalTerm_encMbState, evalTerm_encPCmdList,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hs⟩ := hcs _ hseq (.ok ms) (ofKPCmdList cmds) rfl
  simp only [evalTerm_mkApp, List.map, evalTerm_encMbState, sequenceOption_cons_some,
    sequenceOption_nil] at hr
  change some (MM0Val.stateRes (.ok ms')) = some (.stateRes r) at hr
  cases hr
  exact mmbStepProofs?_strict_refine hRel hs

/-- Literal `#module_file` whole-file strict MMB verification run: every statement check and
finalization step is an actual `Derives mm0Rule Rel` derivation of `MM0Kernel.module` in strict
policy (`pol.strict`). -/
inductive SourceMmbVerify (Rel : Set MM0Atom) (source : Tables) :
    Nat → Nat → Nat → M0Thy → List KStatement → Prop where
  | finish {sorts terms thms : Nat} {t : M0Thy} :
      Derives mm0Rule Rel
        (mkApp "mmb.finish-file" [encThy t, encNat (.ofNat source.sorts.length),
          encNat (.ofNat source.terms.length), encNat (.ofNat source.thms.length)])
        (mkApp "bres.ok" []) →
      SourceMmbVerify Rel source sorts terms thms t []
  | sort {sorts terms thms sz data : Nat} {t t' : M0Thy} {info : SortInfo}
      {rest : List KStatement} :
      source.sorts[sorts]? = some info →
      Derives mm0Rule Rel
        (mkApp "mmb.stmt-sort" [encThy t, encNat (.ofNat source.sorts.length),
          encNat (.ofNat sz), encNat (.ofNat data), encSortMods (ofSortInfo info)])
        (mkApp "tres.ok" [encThy t']) →
      SourceMmbVerify Rel source (sorts + 1) terms thms t' rest →
      SourceMmbVerify Rel source sorts terms thms t (⟨.sort, []⟩ :: rest)
  | termPrim {sorts terms thms bodyOff nextOff : Nat} {t t' : M0Thy}
      {te : TermEntry} {argTys : M0MbTyList} {retTy : M0MbTy} {isLocal : MBool}
      {rest : List KStatement} :
      source.terms[terms]? = some te →
      te.value = none →
      MbTyListRel argTys te.args → MbTyRel retTy te.ret →
      Derives mm0Rule Rel
        (mkApp "mmb.term-precheck" [encThy t, encNat (.ofNat source.terms.length),
          encNat (.ofNat te.sort)])
        (mkApp "bres.ok" []) →
      Derives mm0Rule Rel
        (mkApp "mmb.stmt-term-prim" [encThy t, encNat (.ofNat bodyOff), encNat (.ofNat nextOff),
          encBool isLocal, encNat (.ofNat te.sort), encMbTyList argTys, encMbTy retTy])
        (mkApp "tres.ok" [encThy t']) →
      SourceMmbVerify Rel source sorts (terms + 1) thms t' rest →
      SourceMmbVerify Rel source sorts terms thms t (⟨.term, []⟩ :: rest)
  | defDecl {sorts terms thms endOff nextOff : Nat} {t t' : M0Thy}
      {te : TermEntry} {ucs : List UnifyCmd} {argTys : M0MbTyList} {retTy : M0MbTy}
      {isLocal : MBool} {cmds : List KPCmd} {ms0 ms1 : M0MbState}
      {rest : List KStatement} :
      source.terms[terms]? = some te →
      te.value = some ucs →
      MbTyListRel argTys te.args → MbTyRel retTy te.ret →
      Derives mm0Rule Rel
        (mkApp "mmb.term-precheck" [encThy t, encNat (.ofNat source.terms.length),
          encNat (.ofNat te.sort)])
        (mkApp "bres.ok" []) →
      Derives mm0Rule Rel
        (mkApp "mmb.def-begin" [encThy t, encPolicy .strict, encNat (.ofNat te.sort),
          encMbTyList argTys, encMbTy retTy])
        (mkApp "sres.ok" [encMbState ms0]) →
      Derives mm0Rule Rel
        (mkApp "mmb.step-proofs" [mkApp "sres.ok" [encMbState ms0], encPCmdList (ofKPCmdList cmds)])
        (mkApp "sres.ok" [encMbState ms1]) →
      Derives mm0Rule Rel
        (mkApp "mmb.def-finish" [encMbState ms1, encNat (.ofNat endOff), encNat (.ofNat nextOff),
          encBool isLocal, encNat (.ofNat te.sort), encMbTyList argTys, encMbTy retTy,
          encUCmdList (ofUnifyCmdList ucs)])
        (mkApp "tres.ok" [encThy t']) →
      SourceMmbVerify Rel source sorts (terms + 1) thms t' rest →
      SourceMmbVerify Rel source sorts terms thms t (⟨.term, cmds⟩ :: rest)
  | assertion {sorts terms thms endOff nextOff : Nat} {t t' : M0Thy}
      {ke : ThmEntry} {argTys : M0MbTyList} {isAxiom : Bool} {isLocal : MBool}
      {cmds : List KPCmd} {nh : MM0Nat} {ms0 ms1 : M0MbState} {hrs : M0HoleRecList}
      {rest : List KStatement} :
      source.thms[thms]? = some ke →
      MbTyListRel argTys ke.args →
      Derives mm0Rule Rel
        (mkApp "mmb.thm-precheck" [encThy t, encNat (.ofNat source.thms.length)])
        (mkApp "bres.ok" []) →
      Derives mm0Rule Rel
        (mkApp "mmb.thm-begin" [encThy t, encPolicy .strict, encMbTyList argTys, encNat nh])
        (mkApp "sres.ok" [encMbState ms0]) →
      Derives mm0Rule Rel
        (mkApp "mmb.step-proofs" [mkApp "sres.ok" [encMbState ms0], encPCmdList (ofKPCmdList cmds)])
        (mkApp "sres.ok" [encMbState ms1]) →
      Derives mm0Rule Rel
        (mkApp "mmb.thm-finish" [encMbState ms1, encNat (.ofNat endOff), encNat (.ofNat nextOff),
          encBool (.ofBool (!isAxiom)), encBool (.ofBool isAxiom), encBool isLocal,
          encMbTyList argTys, encUCmdList (ofUnifyCmdList ke.unify)])
        (mkApp "tres.ok-holes" [encThy t', encHoleRecList hrs]) →
      SourceMmbVerify Rel source sorts terms (thms + 1) t' rest →
      SourceMmbVerify Rel source sorts terms thms t
        (⟨if isAxiom then .axiomDecl else .theoremDecl, cmds⟩ :: rest)

theorem sourceMmbVerify_to_mmbSourceVerify {Rel : Set MM0Atom} {source : Tables}
    {sorts terms thms : Nat} {t : M0Thy} {stmts : List KStatement}
    (h : SourceMmbVerify Rel source sorts terms thms t stmts) :
    MmbSourceVerify source sorts terms thms t stmts := by
  induction h with
  | finish hf => exact .finish (mm0_derives_mmbFinishFile hf)
  | sort hg hs _ ih => exact .sort hg (mm0_derives_mmbStmtSort hs) ih
  | termPrim hg hnv hAT hRT hp hpr _ ih =>
    exact .termPrim hg hnv hAT hRT (mm0_derives_mmbTermPrecheck hp)
      (mm0_derives_mmbStmtTermPrim hpr) ih
  | defDecl hg hv hAT hRT hp hb hr hf _ ih =>
    exact .defDecl hg hv hAT hRT (mm0_derives_mmbTermPrecheck hp)
      (mm0_derives_mmbDefBegin hb) (mm0_derives_mmbStepProofs hr)
      (mm0_derives_mmbDefFinish hf) ih
  | assertion hg hAT hp hb hr hf _ ih =>
    exact .assertion hg hAT (mm0_derives_mmbThmPrecheck hp)
      (mm0_derives_mmbThmBegin hb) (mm0_derives_mmbStepProofs hr)
      (mm0_derives_mmbThmFinish hf) ih

/-- **Closed Whole-File Strict MMB Verification Transfer**: literal `#module_file` `thy.empty` +
`SourceMmbVerify` directly implies `RuleModuleSoundness.kmVerify source stmts = true`. -/
theorem sourceMmbVerify_refines_kmVerify {Rel : Set MM0Atom} {source : Tables}
    {t0 : M0Thy} {stmts : List KStatement}
    (hEmpty : Derives mm0Rule Rel (mkApp "thy.empty" []) (encThy t0))
    (hVer : SourceMmbVerify Rel source 0 0 0 t0 stmts) :
    kmVerify source stmts = true := by
  have ht0 := mm0_derives_thyEmpty hEmpty
  subst ht0
  exact mmbSourceVerify_refines_kmVerify (sourceMmbVerify_to_mmbSourceVerify hVer)

/-- **Closed End-to-End Whole-File Strict MMB Theorem Soundness Directly from `#module_file`**:
any theorem verified by a complete strict-mode literal `#module_file` run of `MM0Kernel.module`
from `thy.empty` yields `KernelDeclarations`, `Statements.theoremDecl`, and a genuine
`Kernel.Derives` proof in MM0 (zero `sorry`/`bad`/`err` opcodes). -/
theorem sourceMmbVerify_strict_theorem_derives {Rel : Set MM0Atom}
    (source : Tables) (preceding suffix : List KStatement)
    (statement : KStatement) (entry : ThmEntry) {t0 : M0Thy}
    (kind : statement.kind = .theoremDecl)
    (read : source.thms[preceding.countP fun row =>
        row.kind == .axiomDecl || row.kind == .theoremDecl]? = some entry)
    (hEmpty : Derives mm0Rule Rel (mkApp "thy.empty" []) (encThy t0))
    (accepted : SourceMmbVerify Rel source 0 0 0 t0 (preceding ++ statement :: suffix)) :
    ∃ (signature : Kernel.TermSignature) (definitions : Kernel.Definition.Signature)
      (theorems : Kernel.TheoremSignature) (declaration : Kernel.TheoremDecl)
      (mPreceding : List Statement) (proof : List ProofCmd),
      preceding = mPreceding.map KStatement.ofStatement ∧
      statement.proof = proof.map KPCmd.ofProofCmd ∧
      KernelDeclarations signature definitions theorems (precedingTables source mPreceding) ∧
      Formats.MMB.Statements.theoremDecl (precedingTables source mPreceding).terms entry = some declaration ∧
      Kernel.Derives signature definitions theorems
        (Formats.MMB.Statements.context entry.args ++ (dummySorts proof).map Kernel.Binder.bound)
        declaration.hypotheses declaration.conclusion :=
  kmVerify_strict_theorem_derives source preceding suffix statement entry kind read
    (sourceMmbVerify_refines_kmVerify hEmpty accepted)


/-! ## Section 7: Positive & Negative Controls Directly on Literal `#module_file` -/

private def mkSubst (f : ℕ → MM0Term) : MM0Subst := f

private theorem applyTerm_mkSubst_var (f : ℕ → MM0Term) (n : ℕ) :
    mkSubst f n = f n := rfl

private theorem mm0_rule0 {Rel : Set MM0Atom} (i : Fin mm0Rows.length) (θ : MM0Subst)
    {l r : MM0Term} (hEq : mm0Rule i = { lhs := l, premises := [], rhs := r }) :
    Derives mm0Rule Rel (θ.applyTerm l) (θ.applyTerm r) := by
  have h := Derives.rule (Rel := Rel) (M := mm0Rule) i θ
    (by rw [hEq]; intro _ _ hm; cases hm)
    (by rw [hEq]; intro _ hm; cases hm)
  simpa [hEq] using h

private theorem mm0_rule1 {Rel : Set MM0Atom} (i : Fin mm0Rows.length) (θ : MM0Subst)
    {l r a1 b1 : MM0Term}
    (hEq : mm0Rule i = { lhs := l, premises := [.call a1 b1], rhs := r })
    (h1 : Derives mm0Rule Rel (θ.applyTerm a1) (θ.applyTerm b1)) :
    Derives mm0Rule Rel (θ.applyTerm l) (θ.applyTerm r) := by
  have h := Derives.rule (Rel := Rel) (M := mm0Rule) i θ
    (by
      rw [hEq]; intro s t hm
      simp only [List.mem_singleton, Premise.call.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩; exact h1)
    (by rw [hEq]; intro _ hm; simp at hm)
  simpa [hEq] using h

private theorem mm0_rule2 {Rel : Set MM0Atom} (i : Fin mm0Rows.length) (θ : MM0Subst)
    {l r a1 b1 a2 b2 : MM0Term}
    (hEq : mm0Rule i = { lhs := l, premises := [.call a1 b1, .call a2 b2], rhs := r })
    (h1 : Derives mm0Rule Rel (θ.applyTerm a1) (θ.applyTerm b1))
    (h2 : Derives mm0Rule Rel (θ.applyTerm a2) (θ.applyTerm b2)) :
    Derives mm0Rule Rel (θ.applyTerm l) (θ.applyTerm r) := by
  have h := Derives.rule (Rel := Rel) (M := mm0Rule) i θ
    (by
      rw [hEq]; intro s t hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h2)
    (by rw [hEq]; intro _ hm; simp at hm)
  simpa [hEq] using h

private theorem mm0_rule3 {Rel : Set MM0Atom} (i : Fin mm0Rows.length) (θ : MM0Subst)
    {l r a1 b1 a2 b2 a3 b3 : MM0Term}
    (hEq : mm0Rule i = { lhs := l, premises := [.call a1 b1, .call a2 b2, .call a3 b3], rhs := r })
    (h1 : Derives mm0Rule Rel (θ.applyTerm a1) (θ.applyTerm b1))
    (h2 : Derives mm0Rule Rel (θ.applyTerm a2) (θ.applyTerm b2))
    (h3 : Derives mm0Rule Rel (θ.applyTerm a3) (θ.applyTerm b3)) :
    Derives mm0Rule Rel (θ.applyTerm l) (θ.applyTerm r) := by
  have h := Derives.rule (Rel := Rel) (M := mm0Rule) i θ
    (by
      rw [hEq]; intro s t hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h2
      · exact h3)
    (by rw [hEq]; intro _ hm; simp at hm)
  simpa [hEq] using h

private theorem mm0_rule4 {Rel : Set MM0Atom} (i : Fin mm0Rows.length) (θ : MM0Subst)
    {l r a1 b1 a2 b2 a3 b3 a4 b4 : MM0Term}
    (hEq : mm0Rule i = { lhs := l, premises := [.call a1 b1, .call a2 b2, .call a3 b3, .call a4 b4], rhs := r })
    (h1 : Derives mm0Rule Rel (θ.applyTerm a1) (θ.applyTerm b1))
    (h2 : Derives mm0Rule Rel (θ.applyTerm a2) (θ.applyTerm b2))
    (h3 : Derives mm0Rule Rel (θ.applyTerm a3) (θ.applyTerm b3))
    (h4 : Derives mm0Rule Rel (θ.applyTerm a4) (θ.applyTerm b4)) :
    Derives mm0Rule Rel (θ.applyTerm l) (θ.applyTerm r) := by
  have h := Derives.rule (Rel := Rel) (M := mm0Rule) i θ
    (by
      rw [hEq]; intro s t hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h2
      · exact h3
      · exact h4)
    (by rw [hEq]; intro _ hm; simp at hm)
  simpa [hEq] using h

private theorem mm0_rule5 {Rel : Set MM0Atom} (i : Fin mm0Rows.length) (θ : MM0Subst)
    {l r a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : MM0Term}
    (hEq : mm0Rule i =
      { lhs := l, premises := [.call a1 b1, .call a2 b2, .call a3 b3, .call a4 b4, .call a5 b5], rhs := r })
    (h1 : Derives mm0Rule Rel (θ.applyTerm a1) (θ.applyTerm b1))
    (h2 : Derives mm0Rule Rel (θ.applyTerm a2) (θ.applyTerm b2))
    (h3 : Derives mm0Rule Rel (θ.applyTerm a3) (θ.applyTerm b3))
    (h4 : Derives mm0Rule Rel (θ.applyTerm a4) (θ.applyTerm b4))
    (h5 : Derives mm0Rule Rel (θ.applyTerm a5) (θ.applyTerm b5)) :
    Derives mm0Rule Rel (θ.applyTerm l) (θ.applyTerm r) := by
  have h := Derives.rule (Rel := Rel) (M := mm0Rule) i θ
    (by
      rw [hEq]; intro s t hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5)
    (by rw [hEq]; intro _ hm; simp at hm)
  simpa [hEq] using h

private theorem mm0_rule7 {Rel : Set MM0Atom} (i : Fin mm0Rows.length) (θ : MM0Subst)
    {l r a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : MM0Term}
    (hEq : mm0Rule i =
      { lhs := l,
        premises := [.call a1 b1, .call a2 b2, .call a3 b3, .call a4 b4, .call a5 b5,
                     .call a6 b6, .call a7 b7],
        rhs := r })
    (h1 : Derives mm0Rule Rel (θ.applyTerm a1) (θ.applyTerm b1))
    (h2 : Derives mm0Rule Rel (θ.applyTerm a2) (θ.applyTerm b2))
    (h3 : Derives mm0Rule Rel (θ.applyTerm a3) (θ.applyTerm b3))
    (h4 : Derives mm0Rule Rel (θ.applyTerm a4) (θ.applyTerm b4))
    (h5 : Derives mm0Rule Rel (θ.applyTerm a5) (θ.applyTerm b5))
    (h6 : Derives mm0Rule Rel (θ.applyTerm a6) (θ.applyTerm b6))
    (h7 : Derives mm0Rule Rel (θ.applyTerm a7) (θ.applyTerm b7)) :
    Derives mm0Rule Rel (θ.applyTerm l) (θ.applyTerm r) := by
  have h := Derives.rule (Rel := Rel) (M := mm0Rule) i θ
    (by
      rw [hEq]; intro s t hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7)
    (by rw [hEq]; intro _ hm; simp at hm)
  simpa [hEq] using h

-- Single-pass O(N) kernel verification for all 106 `#module_file` rules exercised by
-- Positive Controls 1 & 2 (reduces `mm0Rows` exactly ONCE in the kernel).

private def ftermEqBool : MM0Term → MM0Term → Bool
  | .var v1, .var v2 => v1 == v2
  | .app (.con (h1, a1)) ts1, .app (.con (h2, a2)) ts2 =>
      if h : a1 = a2 then
        (h1 == h2) && (List.ofFn fun i : Fin a1 => ftermEqBool (ts1 i) (ts2 (h ▸ i))).all id
      else false
  | _, _ => false

private theorem ftermEqBool_sound (t1 t2 : MM0Term) (h : ftermEqBool t1 t2 = true) : t1 = t2 := by
  induction t1 generalizing t2 with
  | var v1 =>
    cases t2 with
    | var v2 => simp [ftermEqBool] at h; rw [h]
    | const _ | app _ _ => simp [ftermEqBool] at h
  | const _ => simp [ftermEqBool] at h
  | app f1 ts1 ih =>
    cases t2 with
    | var _ | const _ => simp [ftermEqBool] at h
    | app f2 ts2 =>
      cases f1 with
      | con p1 =>
        cases f2 with
        | con p2 =>
          rcases p1 with ⟨h1, a1⟩
          rcases p2 with ⟨h2, a2⟩
          simp only [ftermEqBool] at h
          split at h
          · rename_i ha; subst ha
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_ofFn,
              forall_exists_index, forall_apply_eq_imp_iff, id_eq] at h
            rcases h with ⟨rfl, hall⟩
            congr 1; funext i
            exact ih i (ts2 i) (hall i)
          · cases h
        | _ => simp [ftermEqBool] at h
      | _ => simp [ftermEqBool] at h

private def fpremEqBool : FPremise (Fin mm0Rows.length) → FPremise (Fin mm0Rows.length) → Bool
  | .call s1 t1, .call s2 t2 => ftermEqBool s1 s2 && ftermEqBool t1 t2
  | _, _ => false

private theorem fpremEqBool_sound {p1 p2 : FPremise (Fin mm0Rows.length)}
    (h : fpremEqBool p1 p2 = true) : p1 = p2 := by
  cases p1 <;> cases p2 <;> simp [fpremEqBool] at h
  rw [ftermEqBool_sound _ _ h.1, ftermEqBool_sound _ _ h.2]

private def fpremsEqBool :
    List (FPremise (Fin mm0Rows.length)) → List (FPremise (Fin mm0Rows.length)) → Bool
  | [], [] => true
  | p1 :: ps1, p2 :: ps2 => fpremEqBool p1 p2 && fpremsEqBool ps1 ps2
  | _, _ => false

private theorem fpremsEqBool_sound :
    ∀ {ps1 ps2 : List (FPremise (Fin mm0Rows.length))}, fpremsEqBool ps1 ps2 = true → ps1 = ps2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | p1 :: ps1, p2 :: ps2, h => by
      simp only [fpremsEqBool, Bool.and_eq_true] at h
      rw [fpremEqBool_sound h.1, fpremsEqBool_sound h.2]

private def fruleEqBool (r1 r2 : FModuleRule (Fin mm0Rows.length)) : Bool :=
  ftermEqBool r1.lhs r2.lhs && fpremsEqBool r1.premises r2.premises && ftermEqBool r1.rhs r2.rhs

private theorem fruleEqBool_sound {r1 r2 : FModuleRule (Fin mm0Rows.length)}
    (h : fruleEqBool r1 r2 = true) : r1 = r2 := by
  rcases r1 with ⟨l1, ps1, t1⟩
  rcases r2 with ⟨l2, ps2, t2⟩
  simp only [fruleEqBool, Bool.and_eq_true] at h
  rw [ftermEqBool_sound _ _ h.1.1, fpremsEqBool_sound h.1.2, ftermEqBool_sound _ _ h.2]

private def checkSortedRules (idx : Nat) :
    List Mettapedia.OSLF.MeTTaIL.Syntax.RewriteRule →
    List (Nat × FModuleRule (Fin mm0Rows.length)) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | r :: rs, (n, expected) :: rest =>
      if idx == n then
        (match rewriteRuleToModuleRule? (L := Fin mm0Rows.length) r with
         | none => false
         | some mr => fruleEqBool mr expected) &&
        checkSortedRules (idx + 1) rs rest
      else
        checkSortedRules (idx + 1) rs ((n, expected) :: rest)

private theorem checkSortedRules_sound {idx : Nat}
    {rs : List Mettapedia.OSLF.MeTTaIL.Syntax.RewriteRule}
    {entries : List (Nat × FModuleRule (Fin mm0Rows.length))}
    (h : checkSortedRules idx rs entries = true)
    {n : Nat} {expected : FModuleRule (Fin mm0Rows.length)}
    (hMem : (n, expected) ∈ entries) :
    idx ≤ n ∧ ∃ r, rs[n - idx]? = some r ∧
      rewriteRuleToModuleRule? (L := Fin mm0Rows.length) r = some expected := by
  induction rs generalizing idx entries with
  | nil =>
    cases entries with
    | nil => cases hMem
    | cons _ _ => cases h
  | cons r rs ih =>
    cases entries with
    | nil => cases hMem
    | cons e rest =>
      rcases e with ⟨n0, exp0⟩
      simp only [checkSortedRules] at h
      by_cases hEq : idx = n0
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hMem with hHead | hTail
        · rcases Prod.mk.inj hHead with ⟨rfl, rfl⟩
          cases hConv : rewriteRuleToModuleRule? (L := Fin mm0Rows.length) r with
          | none => rw [hConv] at h; cases h.1
          | some mr =>
            rw [hConv] at h
            refine ⟨Nat.le_refl _, r, by simp, ?_⟩
            rw [hConv, fruleEqBool_sound h.1]
        · obtain ⟨hle, r', hr', hconv⟩ := ih h.2 hTail
          refine ⟨by omega, r', ?_, hconv⟩
          have hsub : n - idx = (n - (idx + 1)) + 1 := by omega
          rw [hsub]; simpa using hr'
      · have hNe : (idx == n0) = false := beq_false_of_ne hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hle, r', hr', hconv⟩ := ih h hMem
        refine ⟨by omega, r', ?_, hconv⟩
        have hsub : n - idx = (n - (idx + 1)) + 1 := by omega
        rw [hsub]; simpa using hr'

private theorem checkSortedRules_mm0Rule_at
    {entries : List (Nat × FModuleRule (Fin mm0Rows.length))}
    (hAll : checkSortedRules 0 mm0Rows entries = true)
    (k : Nat) {n : Nat} {expected : FModuleRule (Fin mm0Rows.length)}
    (hAt : entries[k]? = some (n, expected))
    (hn : n < mm0Rows.length := by rw [mm0Rows_length]; omega) :
    mm0Rule (mm0Idx n hn) = expected := by
  obtain ⟨_, r, hGet, hConv⟩ := checkSortedRules_sound hAll (List.mem_of_getElem? hAt)
  simp only [Nat.sub_zero, List.getElem?_eq_getElem hn, Option.some.injEq] at hGet
  subst hGet
  simp only [mm0Rule, rowRule, mm0Idx, List.get_eq_getElem, hConv, Option.getD_some]

private def posRuleEntries : List (Nat × FModuleRule (Fin mm0Rows.length)) := [
  (10,   { lhs := mkApp "cmp.is-lt" [mkApp "cmp.lt" []], premises := [], rhs := mkApp "bool.t" [] }),
  (11,   { lhs := mkApp "cmp.is-lt" [mkApp "cmp.eq" []], premises := [], rhs := mkApp "bool.f" [] }),
  (14,   { lhs := mkApp "cmp.is-eq" [mkApp "cmp.eq" []], premises := [], rhs := mkApp "bool.t" [] }),
  (16,   { lhs := mkApp "nat.inc" [mkApp "nat.z" []], premises := [], rhs := mkApp "nat.b1" [mkApp "nat.z" []] }),
  (18,   { lhs := mkApp "nat.inc" [mkApp "nat.b1" [.var 0]], premises := [.call (mkApp "nat.inc" [.var 0]) (.var 1)], rhs := mkApp "nat.b0" [.var 1] }),
  (37,   { lhs := mkApp "nat.cmp" [.var 0, .var 1], premises := [.call (mkApp "nat.cmp.go" [.var 0, .var 1, mkApp "cmp.eq" []]) (.var 2)], rhs := .var 2 }),
  (38,   { lhs := mkApp "nat.cmp.go" [mkApp "nat.z" [], mkApp "nat.z" [], .var 0], premises := [], rhs := .var 0 }),
  (40,   { lhs := mkApp "nat.cmp.go" [mkApp "nat.z" [], mkApp "nat.b1" [.var 0], .var 1], premises := [], rhs := mkApp "cmp.lt" [] }),
  (44,   { lhs := mkApp "nat.cmp.go" [mkApp "nat.b1" [.var 0], mkApp "nat.b1" [.var 1], .var 2], premises := [.call (mkApp "nat.cmp.go" [.var 0, .var 1, .var 2]) (.var 3)], rhs := .var 3 }),
  (47,   { lhs := mkApp "nat.eq" [.var 0, .var 1], premises := [.call (mkApp "nat.cmp" [.var 0, .var 1]) (.var 2), .call (mkApp "cmp.is-eq" [.var 2]) (.var 3)], rhs := .var 3 }),
  (48,   { lhs := mkApp "nat.lt" [.var 0, .var 1], premises := [.call (mkApp "nat.cmp" [.var 0, .var 1]) (.var 2), .call (mkApp "cmp.is-lt" [.var 2]) (.var 3)], rhs := .var 3 }),
  (65,   { lhs := mkApp "ds.or" [mkApp "ds.z" [], mkApp "ds.bit" [.var 0, .var 1]], premises := [], rhs := mkApp "ds.bit" [.var 0, .var 1] }),
  (74,   { lhs := mkApp "ds.eq" [mkApp "ds.z" [], mkApp "ds.z" []], premises := [], rhs := mkApp "bool.t" [] }),
  (78,   { lhs := mkApp "ds.eq" [mkApp "ds.bit" [mkApp "b1" [], .var 0], mkApp "ds.bit" [mkApp "b1" [], .var 1]], premises := [.call (mkApp "ds.eq" [.var 0, .var 1]) (.var 2)], rhs := .var 2 }),
  (85,   { lhs := mkApp "ds.single" [mkApp "nat.z" []], premises := [], rhs := mkApp "ds.bit" [mkApp "b1" [], mkApp "ds.z" []] }),
  (116,  { lhs := mkApp "deps.resolve" [.var 0, mkApp "deps" [.var 1, mkApp "ns.nil" []]], premises := [], rhs := mkApp "deps" [.var 1, mkApp "ns.nil" []] }),
  (139,  { lhs := mkApp "thy.empty" [], premises := [.call (mkApp "tbl.empty" []) (.var 0), .call (mkApp "tbl.empty" []) (.var 1), .call (mkApp "tbl.empty" []) (.var 2)], rhs := mkApp "thy" [.var 0, .var 1, .var 2, mkApp "ht.nil" []] }),
  (150,  { lhs := mkApp "mmb.ctx-st" [mkApp "mbctx" [mkApp "mbenv" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5], .var 6, .var 7, .var 8]], premises := [], rhs := .var 0 }),
  (159,  { lhs := mkApp "mts.len" [.var 0], premises := [.call (mkApp "mts.len.go" [.var 0, mkApp "nat.z" []]) (.var 1)], rhs := .var 1 }),
  (160,  { lhs := mkApp "mts.len.go" [mkApp "mts.nil" [], .var 0], premises := [], rhs := .var 0 }),
  (161,  { lhs := mkApp "mts.len.go" [mkApp "mts.cons" [.var 0, .var 1], .var 2], premises := [.call (mkApp "nat.inc" [.var 2]) (.var 3), .call (mkApp "mts.len.go" [.var 1, .var 3]) (.var 4)], rhs := .var 4 }),
  (162,  { lhs := mkApp "mb.alloc" [mkApp "mb.var" [.var 0, .var 1, .var 2, .var 3, .var 4]], premises := [], rhs := .var 0 }),
  (166,  { lhs := mkApp "mb.sort" [mkApp "mb.var" [.var 0, .var 1, .var 2, .var 3, .var 4]], premises := [], rhs := .var 3 }),
  (170,  { lhs := mkApp "mb.same" [.var 0, .var 1], premises := [.call (mkApp "mb.alloc" [.var 0]) (.var 2), .call (mkApp "mb.alloc" [.var 1]) (.var 3), .call (mkApp "nat.eq" [.var 2, .var 3]) (.var 4)], rhs := .var 4 }),
  (181,  { lhs := mkApp "trie.get" [mkApp "tnode" [.var 0, .var 1, .var 2], mkApp "nat.z" []], premises := [], rhs := .var 0 }),
  (183,  { lhs := mkApp "trie.get" [mkApp "tnode" [.var 0, .var 1, .var 2], mkApp "nat.b1" [.var 3]], premises := [.call (mkApp "trie.get" [.var 2, .var 3]) (.var 4)], rhs := .var 4 }),
  (184,  { lhs := mkApp "trie.set" [mkApp "tleaf" [], mkApp "nat.z" [], .var 0], premises := [], rhs := mkApp "tnode" [.var 0, mkApp "tleaf" [], mkApp "tleaf" []] }),
  (189,  { lhs := mkApp "trie.set" [mkApp "tnode" [.var 0, .var 1, .var 2], mkApp "nat.b1" [.var 3], .var 4], premises := [.call (mkApp "trie.set" [.var 2, .var 3, .var 4]) (.var 5)], rhs := mkApp "tnode" [.var 0, .var 1, .var 5] }),
  (190,  { lhs := mkApp "tbl.empty" [], premises := [], rhs := mkApp "tbl" [mkApp "nat.z" [], mkApp "tleaf" []] }),
  (191,  { lhs := mkApp "tbl.get" [mkApp "tbl" [.var 0, .var 1], .var 2], premises := [.call (mkApp "trie.get" [.var 1, .var 2]) (.var 3)], rhs := .var 3 }),
  (192,  { lhs := mkApp "tbl.put" [mkApp "tbl" [.var 0, .var 1], .var 2], premises := [.call (mkApp "trie.set" [.var 1, .var 0, .var 2]) (.var 3), .call (mkApp "nat.inc" [.var 0]) (.var 4)], rhs := mkApp "tbl" [.var 4, .var 3] }),
  (193,  { lhs := mkApp "tbl.set" [mkApp "tbl" [.var 0, .var 1], .var 2, .var 3], premises := [.call (mkApp "trie.set" [.var 1, .var 2, .var 3]) (.var 4)], rhs := mkApp "tbl" [.var 0, .var 4] }),
  (194,  { lhs := mkApp "tbl.next" [mkApp "tbl" [.var 0, .var 1]], premises := [], rhs := .var 0 }),
  (201,  { lhs := mkApp "mmb.sort-provable" [mkApp "c.sort" [mkApp "sm" [.var 0, .var 1, .var 2, .var 3]]], premises := [], rhs := .var 2 }),
  (207,  { lhs := mkApp "mmb.stmt-sort" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6, .var 7], premises := [.call (mkApp "tbl.next" [.var 0]) (.var 8), .call (mkApp "nat.eq" [.var 6, .var 5]) (.var 9), .call (mkApp "nat.lt" [.var 8, .var 4]) (.var 10), .call (mkApp "mmb.stmt-sort.g" [.var 9, .var 10, mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 7]) (.var 11)], rhs := .var 11 }),
  (208,  { lhs := mkApp "mmb.stmt-sort.g" [mkApp "bool.t" [], mkApp "bool.t" [], mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4], premises := [.call (mkApp "tbl.put" [.var 0, mkApp "c.sort" [.var 4]]) (.var 5)], rhs := mkApp "tres.ok" [mkApp "thy" [.var 5, .var 1, .var 2, .var 3]] }),
  (221,  { lhs := mkApp "mmb.thm-precheck" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4], premises := [.call (mkApp "tbl.next" [.var 2]) (.var 5), .call (mkApp "nat.lt" [.var 5, .var 4]) (.var 6), .call (mkApp "mmb.thm-precheck.cap" [.var 6]) (.var 7)], rhs := .var 7 }),
  (222,  { lhs := mkApp "mmb.thm-precheck.cap" [mkApp "bool.t" []], premises := [], rhs := mkApp "bres.ok" [] }),
  (224,  { lhs := mkApp "mmb.load-args" [.var 0, mkApp "mts.nil" [], .var 1, .var 2, .var 3, .var 4, .var 5, .var 6], premises := [.call (mkApp "tbl.empty" []) (.var 7)], rhs := mkApp "sres.ok" [mkApp "mbs" [mkApp "mbctx" [.var 5, .var 3, mkApp "mbe.nil" [], mkApp "mbh" [.var 6, mkApp "hrs.nil" []]], .var 2, mkApp "sls.nil" [], .var 4, .var 7]] }),
  (225,  { lhs := mkApp "mmb.load-args" [.var 0, mkApp "mts.cons" [mkApp "mt" [mkApp "bool.t" [], .var 1, .var 2], .var 3], .var 4, .var 5, .var 6, .var 7, .var 8, .var 9], premises := [.call (mkApp "tbl.get" [.var 0, .var 1]) (.var 10), .call (mkApp "nat.lt" [.var 6, mkApp "nat.b1" [mkApp "nat.b1" [mkApp "nat.b1" [mkApp "nat.b0" [mkApp "nat.b1" [mkApp "nat.b1" [mkApp "nat.z" []]]]]]]]) (.var 11), .call (mkApp "ds.single" [.var 6]) (.var 12), .call (mkApp "ds.eq" [.var 2, .var 12]) (.var 13), .call (mkApp "mmb.load-arg.bound" [.var 10, .var 11, .var 13, .var 1, .var 2, .var 3, .var 0, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9]) (.var 14)], rhs := .var 14 }),
  (227,  { lhs := mkApp "mmb.load-arg.bound" [mkApp "c.sort" [mkApp "sm" [.var 0, mkApp "bool.f" [], .var 1, .var 2]], mkApp "bool.t" [], mkApp "bool.t" [], .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10, .var 11, .var 12], premises := [.call (mkApp "tbl.put" [.var 10, mkApp "c.slot" [mkApp "sl.expr" [mkApp "mb.var" [.var 8, .var 7, mkApp "bool.t" [], .var 3, .var 4]]]]) (.var 13), .call (mkApp "nat.inc" [.var 7]) (.var 14), .call (mkApp "nat.inc" [.var 8]) (.var 15), .call (mkApp "nat.inc" [.var 9]) (.var 16), .call (mkApp "mmb.load-args" [.var 6, .var 5, .var 14, .var 15, .var 16, .var 13, .var 11, .var 12]) (.var 17)], rhs := .var 17 }),
  (264,  { lhs := mkApp "mmb.thm-begin" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6], premises := [.call (mkApp "tbl.empty" []) (.var 7), .call (mkApp "mmb.load-args" [.var 0, .var 5, mkApp "nat.z" [], mkApp "nat.z" [], mkApp "nat.z" [], .var 7, mkApp "mbenv" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], mkApp "mode.thm" [], .var 4], .var 6]) (.var 8)], rhs := .var 8 }),
  (265,  { lhs := mkApp "mmb.thm-finish" [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7], premises := [.call (mkApp "nat.eq" [.var 1, .var 2]) (.var 8), .call (mkApp "mmb.thm-finish.off" [.var 8, .var 0, .var 3, .var 4, .var 5, .var 6, .var 7]) (.var 9)], rhs := .var 9 }),
  (269,  { lhs := mkApp "mmb.thm-finish.off" [mkApp "bool.t" [], mkApp "mbs" [.var 0, .var 1, mkApp "sls.cons" [mkApp "sl.proof" [.var 2, .var 3], mkApp "sls.nil" []], .var 4, .var 5], mkApp "bool.t" [], .var 6, .var 7, .var 8, .var 9], premises := [.call (mkApp "mmb.ctx-st" [.var 0]) (.var 10), .call (mkApp "mb.sort" [.var 2]) (.var 11), .call (mkApp "tbl.get" [.var 10, .var 11]) (.var 12), .call (mkApp "mmb.sort-provable" [.var 12]) (.var 13), .call (mkApp "mmb.thm-finish.val" [.var 13, .var 2, .var 3, mkApp "mbs" [.var 0, .var 1, mkApp "sls.nil" [], .var 4, .var 5], .var 6, .var 7, .var 8, .var 9]) (.var 14)], rhs := .var 14 }),
  (276,  { lhs := mkApp "mmb.thm-finish.val" [mkApp "bool.t" [], .var 0, .var 1, mkApp "mbs" [mkApp "mbctx" [mkApp "mbenv" [.var 2, .var 3, .var 4], .var 5, .var 6, mkApp "mbh" [.var 7, .var 8]], .var 9, .var 10, .var 11, .var 12], .var 13, .var 14, .var 15, .var 16], premises := [.call (mkApp "mts.len" [.var 15]) (.var 17), .call (mkApp "mmb.copy-heap-uheap" [.var 11, .var 12, mkApp "nat.z" [], .var 17]) (.var 18), .call (mkApp "mmb.run-unify" [.var 16, mkApp "mbe.cons" [.var 0, mkApp "mbe.nil" []], .var 18, .var 17, mkApp "uenv" [mkApp "umode.thm-end" [], .var 10, .var 6, .var 1]]) (.var 19), .call (mkApp "mmb.thm-finish.u" [.var 19, .var 2, .var 17, .var 15, .var 16, .var 13, .var 14, .var 1, .var 8]) (.var 20)], rhs := .var 20 }),
  (279,  { lhs := mkApp "mmb.thm-finish.u" [mkApp "ures.ok" [.var 0, .var 1], mkApp "thy" [.var 2, .var 3, .var 4, .var 5], .var 6, .var 7, .var 8, mkApp "bool.f" [], .var 9, .var 10, .var 11], premises := [.call (mkApp "tbl.put" [.var 4, mkApp "c.thm" [mkApp "ke.entry" [.var 6, .var 7, .var 8, mkApp "ka.thm" [], .var 10, .var 9]]]) (.var 12)], rhs := mkApp "tres.ok-holes" [mkApp "thy" [.var 2, .var 3, .var 12, .var 5], .var 11] }),
  (280,  { lhs := mkApp "mmb.finish-file" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6], premises := [.call (mkApp "tbl.next" [.var 0]) (.var 7), .call (mkApp "tbl.next" [.var 1]) (.var 8), .call (mkApp "tbl.next" [.var 2]) (.var 9), .call (mkApp "nat.eq" [.var 7, .var 4]) (.var 10), .call (mkApp "nat.eq" [.var 8, .var 5]) (.var 11), .call (mkApp "nat.eq" [.var 9, .var 6]) (.var 12), .call (mkApp "mmb.finish-file.g" [.var 10, .var 11, .var 12]) (.var 13)], rhs := .var 13 }),
  (281,  { lhs := mkApp "mmb.finish-file.g" [mkApp "bool.t" [], mkApp "bool.t" [], mkApp "bool.t" []], premises := [], rhs := mkApp "bres.ok" [] }),
  (302,  { lhs := mkApp "mmb.step-proofs" [mkApp "sres.ok" [mkApp "mbs" [.var 0, .var 1, .var 2, .var 3, .var 4]], .var 5], premises := [.call (mkApp "mmb.step-proofs.go" [.var 5, .var 2, .var 3, mkApp "penv" [.var 1, .var 4, .var 0]]) (.var 6)], rhs := .var 6 }),
  (303,  { lhs := mkApp "mmb.step-proofs.go" [mkApp "pcs.nil" [], .var 0, .var 1, mkApp "penv" [.var 2, .var 3, .var 4]], premises := [], rhs := mkApp "sres.ok" [mkApp "mbs" [.var 4, .var 2, .var 0, .var 1, .var 3]] }),
  (317,  { lhs := mkApp "mmb.go.cold" [mkApp "sres.ok" [mkApp "mbs" [.var 0, .var 1, .var 2, .var 3, .var 4]], .var 5], premises := [.call (mkApp "mmb.step-proofs.go" [.var 5, .var 2, .var 3, mkApp "penv" [.var 1, .var 4, .var 0]]) (.var 6)], rhs := .var 6 }),
  (318,  { lhs := mkApp "mmb.step-proofs.go" [mkApp "pcs.cons" [mkApp "pc.ref" [.var 0], .var 1], .var 2, .var 3, .var 4], premises := [.call (mkApp "tbl.get" [.var 3, .var 0]) (.var 5), .call (mkApp "mmb.go.ref" [.var 5, .var 1, .var 2, .var 3, .var 4]) (.var 6)], rhs := .var 6 }),
  (359,  { lhs := mkApp "mmb.step-proofs.go" [mkApp "pcs.cons" [mkApp "pc.hyp" [], .var 0], .var 1, .var 2, mkApp "penv" [.var 3, .var 4, .var 5]], premises := [.call (mkApp "mmb.do-hyp" [.var 1, .var 2, .var 3, .var 4, .var 5]) (.var 6), .call (mkApp "mmb.go.cold" [.var 6, .var 0]) (.var 7)], rhs := .var 7 }),
  (369,  { lhs := mkApp "mmb.go.ref" [mkApp "c.slot" [mkApp "sl.expr" [.var 0]], .var 1, .var 2, .var 3, .var 4], premises := [.call (mkApp "mmb.step-proofs.go" [.var 1, mkApp "sls.cons" [mkApp "sl.expr" [.var 0], .var 2], .var 3, .var 4]) (.var 5)], rhs := .var 5 }),
  (370,  { lhs := mkApp "mmb.go.ref" [mkApp "c.slot" [mkApp "sl.proof" [.var 0, .var 1]], .var 2, .var 3, .var 4, .var 5], premises := [.call (mkApp "mmb.step-proofs.go" [.var 2, mkApp "sls.cons" [mkApp "sl.proof" [.var 0, .var 1], .var 3], .var 4, .var 5]) (.var 6)], rhs := .var 6 }),
  (581,  { lhs := mkApp "mmb.do-hyp" [mkApp "sls.cons" [mkApp "sl.expr" [.var 0], .var 1], .var 2, .var 3, .var 4, mkApp "mbctx" [mkApp "mbenv" [mkApp "thy" [.var 5, .var 6, .var 7, .var 8], mkApp "mode.thm" [], .var 9], .var 10, .var 11, .var 12]], premises := [.call (mkApp "mb.sort" [.var 0]) (.var 13), .call (mkApp "tbl.get" [.var 5, .var 13]) (.var 14), .call (mkApp "mmb.sort-provable" [.var 14]) (.var 15), .call (mkApp "mmb.do-hyp.g" [.var 15, .var 0, mkApp "mbs" [mkApp "mbctx" [mkApp "mbenv" [mkApp "thy" [.var 5, .var 6, .var 7, .var 8], mkApp "mode.thm" [], .var 9], .var 10, .var 11, .var 12], .var 3, .var 1, .var 2, .var 4]]) (.var 16)], rhs := .var 16 }),
  (583,  { lhs := mkApp "mmb.do-hyp.g" [mkApp "bool.t" [], .var 0, mkApp "mbs" [mkApp "mbctx" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8]], premises := [.call (mkApp "tbl.put" [.var 7, mkApp "c.slot" [mkApp "sl.proof" [.var 0, mkApp "deps" [mkApp "ns.nil" [], mkApp "ns.nil" []]]]]) (.var 9)], rhs := mkApp "sres.ok" [mkApp "mbs" [mkApp "mbctx" [.var 1, .var 2, mkApp "mbe.cons" [.var 0, .var 3], .var 4], .var 5, .var 6, .var 9, .var 8]] }),
  (615,  { lhs := mkApp "mmb.copy-heap-uheap" [.var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "nat.lt" [.var 2, .var 3]) (.var 4), .call (mkApp "mmb.copy-heap-uheap.g" [.var 4, .var 0, .var 1, .var 2, .var 3]) (.var 5)], rhs := .var 5 }),
  (616,  { lhs := mkApp "mmb.copy-heap-uheap.g" [mkApp "bool.f" [], .var 0, .var 1, .var 2, .var 3], premises := [], rhs := .var 1 }),
  (617,  { lhs := mkApp "mmb.copy-heap-uheap.g" [mkApp "bool.t" [], .var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "tbl.get" [.var 0, .var 2]) (.var 4), .call (mkApp "mmb.copy-heap-uheap.c" [.var 4, .var 0, .var 1, .var 2, .var 3]) (.var 5)], rhs := .var 5 }),
  (618,  { lhs := mkApp "mmb.copy-heap-uheap.c" [mkApp "c.slot" [mkApp "sl.expr" [.var 0]], .var 1, .var 2, .var 3, .var 4], premises := [.call (mkApp "tbl.set" [.var 2, .var 3, mkApp "c.uheap" [mkApp "uh.arg" [.var 0]]]) (.var 5), .call (mkApp "nat.inc" [.var 3]) (.var 6), .call (mkApp "mmb.copy-heap-uheap" [.var 1, .var 5, .var 6, .var 4]) (.var 7)], rhs := .var 7 }),
  (629,  { lhs := mkApp "mmb.run-unify" [mkApp "ucs.nil" [], .var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "mmb.u-end" [.var 3, .var 0, .var 1]) (.var 4)], rhs := .var 4 }),
  (634,  { lhs := mkApp "mmb.u-end" [mkApp "uenv" [mkApp "umode.thm-end" [], .var 0, mkApp "mbe.nil" [], .var 1], mkApp "mbe.nil" [], .var 2], premises := [], rhs := mkApp "ures.ok" [.var 2, mkApp "uenv" [mkApp "umode.thm-end" [], .var 0, mkApp "mbe.nil" [], .var 1]] }),
  (640,  { lhs := mkApp "mmb.run-unify" [mkApp "ucs.cons" [mkApp "uc.ref" [.var 0], .var 1], mkApp "mbe.cons" [.var 2, .var 3], .var 4, .var 5, .var 6], premises := [.call (mkApp "nat.lt" [.var 0, .var 5]) (.var 7), .call (mkApp "tbl.get" [.var 4, .var 0]) (.var 8), .call (mkApp "mmb.u-ref.chk" [.var 7, .var 8, .var 2]) (.var 9), .call (mkApp "mmb.u-ref.next" [.var 9, .var 1, .var 3, .var 4, .var 5, .var 6]) (.var 10)], rhs := .var 10 }),
  (642,  { lhs := mkApp "mmb.u-ref.chk" [mkApp "bool.t" [], mkApp "c.uheap" [mkApp "uh.arg" [.var 0]], .var 1], premises := [.call (mkApp "mb.same" [.var 0, .var 1]) (.var 2), .call (mkApp "mmb.u-ref.eq" [.var 2]) (.var 3)], rhs := .var 3 }),
  (649,  { lhs := mkApp "mmb.u-ref.eq" [mkApp "bool.t" []], premises := [], rhs := mkApp "ur.ok" [] }),
  (653,  { lhs := mkApp "mmb.u-ref.next" [mkApp "ur.ok" [], .var 0, .var 1, .var 2, .var 3, .var 4], premises := [.call (mkApp "mmb.run-unify" [.var 0, .var 1, .var 2, .var 3, .var 4]) (.var 5)], rhs := .var 5 }),
  (695,  { lhs := mkApp "mmb.run-unify" [mkApp "ucs.cons" [mkApp "uc.hyp" [], .var 0], .var 1, .var 2, .var 3, .var 4], premises := [.call (mkApp "mmb.u-hyp" [.var 4, .var 0, .var 1, .var 2, .var 3]) (.var 5)], rhs := .var 5 }),
  (704,  { lhs := mkApp "mmb.u-hyp" [mkApp "uenv" [mkApp "umode.thm-end" [], .var 0, mkApp "mbe.cons" [.var 1, .var 2], .var 3], .var 4, mkApp "mbe.nil" [], .var 5, .var 6], premises := [.call (mkApp "mmb.run-unify" [.var 4, mkApp "mbe.cons" [.var 1, mkApp "mbe.nil" []], .var 5, .var 6, mkApp "uenv" [mkApp "umode.thm-end" [], .var 0, .var 2, .var 3]]) (.var 7)], rhs := .var 7 }),
  (705,  { lhs := mkApp "expr.eq" [mkApp "e.var" [.var 0], mkApp "e.var" [.var 1]], premises := [.call (mkApp "nat.eq" [.var 0, .var 1]) (.var 2)], rhs := .var 2 }),
  (714,  { lhs := mkApp "es.nth" [mkApp "es.cons" [.var 0, .var 1], mkApp "nat.z" []], premises := [], rhs := mkApp "oe.some" [.var 0] }),
  (724,  { lhs := mkApp "sbs.nth" [mkApp "sbs.cons" [.var 0, .var 1], mkApp "nat.z" []], premises := [], rhs := mkApp "ob.some" [.var 0] }),
  (727,  { lhs := mkApp "sbs.append" [mkApp "sbs.nil" [], .var 0], premises := [], rhs := .var 0 }),
  (728,  { lhs := mkApp "sbs.append" [mkApp "sbs.cons" [.var 0, .var 1], .var 2], premises := [.call (mkApp "sbs.append" [.var 1, .var 2]) (.var 3)], rhs := mkApp "sbs.cons" [.var 0, .var 3] }),
  (735,  { lhs := mkApp "sbs.of-dummies" [mkApp "nl.nil" []], premises := [], rhs := mkApp "sbs.nil" [] }),
  (761,  { lhs := mkApp "sem.tt-snap" [.var 0], premises := [.call (mkApp "tbl.next" [.var 0]) (.var 1), .call (mkApp "sem.tt-snap.go" [.var 0, mkApp "nat.z" [], .var 1, mkApp "stt.nil" []]) (.var 2)], rhs := .var 2 }),
  (762,  { lhs := mkApp "sem.tt-snap.go" [.var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "nat.lt" [.var 1, .var 2]) (.var 4), .call (mkApp "sem.tt-snap.g" [.var 4, .var 0, .var 1, .var 2, .var 3]) (.var 5)], rhs := .var 5 }),
  (763,  { lhs := mkApp "sem.tt-snap.g" [mkApp "bool.f" [], .var 0, .var 1, .var 2, .var 3], premises := [], rhs := .var 3 }),
  (771,  { lhs := mkApp "sem.check-binder" [.var 0, .var 1, mkApp "sb.bound" [.var 2]], premises := [.call (mkApp "tbl.get" [.var 0, .var 2]) (.var 3), .call (mkApp "sem.chk-bnd.c" [.var 3]) (.var 4)], rhs := .var 4 }),
  (772,  { lhs := mkApp "sem.chk-bnd.c" [mkApp "c.sort" [mkApp "sm" [.var 0, mkApp "bool.f" [], .var 1, .var 2]]], premises := [], rhs := mkApp "bres.ok" [] }),
  (792,  { lhs := mkApp "sem.check-ctx" [.var 0, .var 1], premises := [.call (mkApp "sem.check-ctx.go" [.var 0, mkApp "ds.z" [], mkApp "nat.z" [], .var 1]) (.var 2)], rhs := .var 2 }),
  (793,  { lhs := mkApp "sem.check-ctx.go" [.var 0, .var 1, .var 2, mkApp "sbs.nil" []], premises := [], rhs := mkApp "bres.ok" [] }),
  (794,  { lhs := mkApp "sem.check-ctx.go" [.var 0, .var 1, .var 2, mkApp "sbs.cons" [mkApp "sb.bound" [.var 3], .var 4]], premises := [.call (mkApp "sem.check-binder" [.var 0, .var 1, mkApp "sb.bound" [.var 3]]) (.var 5), .call (mkApp "sem.check-ctx.b" [.var 5, .var 0, .var 1, .var 2, .var 4]) (.var 6)], rhs := .var 6 }),
  (796,  { lhs := mkApp "sem.check-ctx.b" [mkApp "bres.ok" [], .var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "ds.single" [.var 2]) (.var 4), .call (mkApp "ds.or" [.var 1, .var 4]) (.var 5), .call (mkApp "nat.inc" [.var 2]) (.var 6), .call (mkApp "sem.check-ctx.go" [.var 0, .var 5, .var 6, .var 3]) (.var 7)], rhs := .var 7 }),
  (800,  { lhs := mkApp "sem.check-dummies" [.var 0, mkApp "nl.nil" []], premises := [], rhs := mkApp "bres.ok" [] }),
  (804,  { lhs := mkApp "sem.check-var" [.var 0, .var 1], premises := [.call (mkApp "sbs.nth" [.var 0, .var 1]) (.var 2), .call (mkApp "sem.check-var.ob" [.var 2, .var 1]) (.var 3)], rhs := .var 3 }),
  (806,  { lhs := mkApp "sem.check-var.ob" [mkApp "ob.some" [mkApp "sb.bound" [.var 0]], .var 1], premises := [.call (mkApp "ds.single" [.var 1]) (.var 2)], rhs := mkApp "st.ok" [.var 0, mkApp "bool.t" [], .var 2] }),
  (833,  { lhs := mkApp "sem.infer.m" [.var 0, .var 1, mkApp "e.var" [.var 2]], premises := [.call (mkApp "sem.check-var" [.var 1, .var 2]) (.var 3)], rhs := .var 3 }),
  (858,  { lhs := mkApp "sem.check-stmt.m" [.var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "sem.infer.m" [.var 1, .var 2, .var 3]) (.var 4), .call (mkApp "sem.check-stmt.m1" [.var 0, .var 4]) (.var 5)], rhs := .var 5 }),
  (860,  { lhs := mkApp "sem.check-stmt.m1" [.var 0, mkApp "st.ok" [.var 1, .var 2, .var 3]], premises := [.call (mkApp "tbl.get" [.var 0, .var 1]) (.var 4), .call (mkApp "mmb.sort-provable" [.var 4]) (.var 5), .call (mkApp "sem.check-stmt.m2" [.var 5]) (.var 6)], rhs := .var 6 }),
  (862,  { lhs := mkApp "sem.check-stmt.m2" [mkApp "bool.t" []], premises := [], rhs := mkApp "bres.ok" [] }),
  (863,  { lhs := mkApp "sem.check-stmts.m" [.var 0, .var 1, .var 2, mkApp "es.nil" []], premises := [], rhs := mkApp "bres.ok" [] }),
  (864,  { lhs := mkApp "sem.check-stmts.m" [.var 0, .var 1, .var 2, mkApp "es.cons" [.var 3, .var 4]], premises := [.call (mkApp "sem.check-stmt.m" [.var 0, .var 1, .var 2, .var 3]) (.var 5), .call (mkApp "sem.check-stmts.m1" [.var 5, .var 0, .var 1, .var 2, .var 4]) (.var 6)], rhs := .var 6 }),
  (866,  { lhs := mkApp "sem.check-stmts.m1" [mkApp "bres.ok" [], .var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "sem.check-stmts.m" [.var 0, .var 1, .var 2, .var 3]) (.var 4)], rhs := .var 4 }),
  (1027, { lhs := mkApp "sem.check-claim" [.var 0, mkApp "oe.none" [], .var 1], premises := [], rhs := mkApp "srr.ok" [.var 0, .var 1] }),
  (1031, { lhs := mkApp "sem.row-hyp" [.var 0, .var 1, .var 2], premises := [.call (mkApp "es.nth" [.var 0, .var 1]) (.var 3), .call (mkApp "sem.row-hyp.oe" [.var 3, .var 2]) (.var 4)], rhs := .var 4 }),
  (1033, { lhs := mkApp "sem.row-hyp.oe" [mkApp "oe.some" [.var 0], .var 1], premises := [.call (mkApp "sem.check-claim" [.var 0, .var 1, mkApp "deps" [mkApp "ns.nil" [], mkApp "ns.nil" []]]) (.var 2)], rhs := .var 2 }),
  (1061, { lhs := mkApp "sem.proof-check.m" [.var 0, .var 1, .var 2, .var 3, mkApp "pw.hyp" [.var 4]], premises := [.call (mkApp "sem.row-hyp" [.var 3, .var 4, mkApp "oe.none" []]) (.var 5)], rhs := .var 5 }),
  (1078, { lhs := mkApp "sem.admit-sort" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4], premises := [.call (mkApp "tbl.put" [.var 0, mkApp "c.sort" [.var 4]]) (.var 5)], rhs := mkApp "tres.ok" [mkApp "thy" [.var 5, .var 1, .var 2, .var 3]] }),
  (1111, { lhs := mkApp "sem.admit-thm" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6, .var 7, .var 8, .var 9], premises := [.call (mkApp "sem.check-ctx" [.var 0, .var 4]) (.var 10), .call (mkApp "sem.admit-thm.1" [.var 10, mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6, .var 7, .var 8, .var 9]) (.var 11)], rhs := .var 11 }),
  (1113, { lhs := mkApp "sem.admit-thm.1" [mkApp "bres.ok" [], mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6, .var 7, .var 8, .var 9], premises := [.call (mkApp "sem.tt-snap" [.var 1]) (.var 10), .call (mkApp "sem.check-stmts.m" [.var 0, .var 10, .var 4, .var 5]) (.var 11), .call (mkApp "sem.admit-thm.2" [.var 11, .var 10, mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6, .var 7, .var 8, .var 9]) (.var 12)], rhs := .var 12 }),
  (1115, { lhs := mkApp "sem.admit-thm.2" [mkApp "bres.ok" [], .var 0, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8, .var 9, .var 10], premises := [.call (mkApp "sem.check-stmt.m" [.var 1, .var 0, .var 5, .var 7]) (.var 11), .call (mkApp "sem.admit-thm.3" [.var 11, .var 0, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8, .var 9, .var 10]) (.var 12)], rhs := .var 12 }),
  (1117, { lhs := mkApp "sem.admit-thm.3" [mkApp "bres.ok" [], .var 0, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8, .var 9, .var 10], premises := [.call (mkApp "sem.check-dummies" [.var 1, .var 8]) (.var 11), .call (mkApp "sem.admit-thm.4" [.var 11, .var 0, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8, .var 9, .var 10]) (.var 12)], rhs := .var 12 }),
  (1119, { lhs := mkApp "sem.admit-thm.4" [mkApp "bres.ok" [], .var 0, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8, .var 9, .var 10], premises := [.call (mkApp "sbs.of-dummies" [.var 8]) (.var 11), .call (mkApp "sbs.append" [.var 5, .var 11]) (.var 12), .call (mkApp "sem.proof-check.m" [.var 0, .var 3, .var 12, .var 6, .var 9]) (.var 13), .call (mkApp "sem.admit-thm.5" [.var 13, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 10]) (.var 14)], rhs := .var 14 }),
  (1121, { lhs := mkApp "sem.admit-thm.5" [mkApp "srr.ok" [.var 0, .var 1], .var 2, .var 3, .var 4, .var 5, .var 6], premises := [.call (mkApp "expr.eq" [.var 0, .var 5]) (.var 7), .call (mkApp "sem.admit-thm.6" [.var 7, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6]) (.var 8)], rhs := .var 8 }),
  (1123, { lhs := mkApp "sem.admit-thm.6" [mkApp "bool.t" [], .var 0, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8], premises := [.call (mkApp "deps.resolve" [.var 4, .var 0]) (.var 9), .call (mkApp "tbl.put" [.var 3, mkApp "c.thm" [mkApp "ke.sem" [.var 5, .var 6, .var 7, mkApp "ka.thm" [], .var 9, .var 8]]]) (.var 10)], rhs := mkApp "tres.ok" [mkApp "thy" [.var 1, .var 2, .var 10, .var 4]] })
]

private theorem posRuleEntries_ok : checkSortedRules 0 mm0Rows posRuleEntries = true := by
  decide +kernel

private theorem mm0Rule_eq_10 : mm0Rule (mm0Idx 10) = { lhs := mkApp "cmp.is-lt" [mkApp "cmp.lt" []], premises := [], rhs := mkApp "bool.t" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 0 rfl
private theorem mm0Rule_eq_11 : mm0Rule (mm0Idx 11) = { lhs := mkApp "cmp.is-lt" [mkApp "cmp.eq" []], premises := [], rhs := mkApp "bool.f" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 1 rfl
private theorem mm0Rule_eq_14 : mm0Rule (mm0Idx 14) = { lhs := mkApp "cmp.is-eq" [mkApp "cmp.eq" []], premises := [], rhs := mkApp "bool.t" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 2 rfl
private theorem mm0Rule_eq_16 : mm0Rule (mm0Idx 16) = { lhs := mkApp "nat.inc" [mkApp "nat.z" []], premises := [], rhs := mkApp "nat.b1" [mkApp "nat.z" []] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 3 rfl
private theorem mm0Rule_eq_18 : mm0Rule (mm0Idx 18) = { lhs := mkApp "nat.inc" [mkApp "nat.b1" [.var 0]], premises := [.call (mkApp "nat.inc" [.var 0]) (.var 1)], rhs := mkApp "nat.b0" [.var 1] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 4 rfl
private theorem mm0Rule_eq_37 : mm0Rule (mm0Idx 37) = { lhs := mkApp "nat.cmp" [.var 0, .var 1], premises := [.call (mkApp "nat.cmp.go" [.var 0, .var 1, mkApp "cmp.eq" []]) (.var 2)], rhs := .var 2 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 5 rfl
private theorem mm0Rule_eq_38 : mm0Rule (mm0Idx 38) = { lhs := mkApp "nat.cmp.go" [mkApp "nat.z" [], mkApp "nat.z" [], .var 0], premises := [], rhs := .var 0 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 6 rfl
private theorem mm0Rule_eq_40 : mm0Rule (mm0Idx 40) = { lhs := mkApp "nat.cmp.go" [mkApp "nat.z" [], mkApp "nat.b1" [.var 0], .var 1], premises := [], rhs := mkApp "cmp.lt" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 7 rfl
private theorem mm0Rule_eq_44 : mm0Rule (mm0Idx 44) = { lhs := mkApp "nat.cmp.go" [mkApp "nat.b1" [.var 0], mkApp "nat.b1" [.var 1], .var 2], premises := [.call (mkApp "nat.cmp.go" [.var 0, .var 1, .var 2]) (.var 3)], rhs := .var 3 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 8 rfl
private theorem mm0Rule_eq_47 : mm0Rule (mm0Idx 47) = { lhs := mkApp "nat.eq" [.var 0, .var 1], premises := [.call (mkApp "nat.cmp" [.var 0, .var 1]) (.var 2), .call (mkApp "cmp.is-eq" [.var 2]) (.var 3)], rhs := .var 3 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 9 rfl
private theorem mm0Rule_eq_48 : mm0Rule (mm0Idx 48) = { lhs := mkApp "nat.lt" [.var 0, .var 1], premises := [.call (mkApp "nat.cmp" [.var 0, .var 1]) (.var 2), .call (mkApp "cmp.is-lt" [.var 2]) (.var 3)], rhs := .var 3 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 10 rfl
private theorem mm0Rule_eq_65 : mm0Rule (mm0Idx 65) = { lhs := mkApp "ds.or" [mkApp "ds.z" [], mkApp "ds.bit" [.var 0, .var 1]], premises := [], rhs := mkApp "ds.bit" [.var 0, .var 1] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 11 rfl
private theorem mm0Rule_eq_74 : mm0Rule (mm0Idx 74) = { lhs := mkApp "ds.eq" [mkApp "ds.z" [], mkApp "ds.z" []], premises := [], rhs := mkApp "bool.t" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 12 rfl
private theorem mm0Rule_eq_78 : mm0Rule (mm0Idx 78) = { lhs := mkApp "ds.eq" [mkApp "ds.bit" [mkApp "b1" [], .var 0], mkApp "ds.bit" [mkApp "b1" [], .var 1]], premises := [.call (mkApp "ds.eq" [.var 0, .var 1]) (.var 2)], rhs := .var 2 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 13 rfl
private theorem mm0Rule_eq_85 : mm0Rule (mm0Idx 85) = { lhs := mkApp "ds.single" [mkApp "nat.z" []], premises := [], rhs := mkApp "ds.bit" [mkApp "b1" [], mkApp "ds.z" []] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 14 rfl
private theorem mm0Rule_eq_116 : mm0Rule (mm0Idx 116) = { lhs := mkApp "deps.resolve" [.var 0, mkApp "deps" [.var 1, mkApp "ns.nil" []]], premises := [], rhs := mkApp "deps" [.var 1, mkApp "ns.nil" []] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 15 rfl
private theorem mm0Rule_eq_139 : mm0Rule (mm0Idx 139) = { lhs := mkApp "thy.empty" [], premises := [.call (mkApp "tbl.empty" []) (.var 0), .call (mkApp "tbl.empty" []) (.var 1), .call (mkApp "tbl.empty" []) (.var 2)], rhs := mkApp "thy" [.var 0, .var 1, .var 2, mkApp "ht.nil" []] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 16 rfl
private theorem mm0Rule_eq_150 : mm0Rule (mm0Idx 150) = { lhs := mkApp "mmb.ctx-st" [mkApp "mbctx" [mkApp "mbenv" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5], .var 6, .var 7, .var 8]], premises := [], rhs := .var 0 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 17 rfl
private theorem mm0Rule_eq_159 : mm0Rule (mm0Idx 159) = { lhs := mkApp "mts.len" [.var 0], premises := [.call (mkApp "mts.len.go" [.var 0, mkApp "nat.z" []]) (.var 1)], rhs := .var 1 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 18 rfl
private theorem mm0Rule_eq_160 : mm0Rule (mm0Idx 160) = { lhs := mkApp "mts.len.go" [mkApp "mts.nil" [], .var 0], premises := [], rhs := .var 0 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 19 rfl
private theorem mm0Rule_eq_161 : mm0Rule (mm0Idx 161) = { lhs := mkApp "mts.len.go" [mkApp "mts.cons" [.var 0, .var 1], .var 2], premises := [.call (mkApp "nat.inc" [.var 2]) (.var 3), .call (mkApp "mts.len.go" [.var 1, .var 3]) (.var 4)], rhs := .var 4 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 20 rfl
private theorem mm0Rule_eq_162 : mm0Rule (mm0Idx 162) = { lhs := mkApp "mb.alloc" [mkApp "mb.var" [.var 0, .var 1, .var 2, .var 3, .var 4]], premises := [], rhs := .var 0 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 21 rfl
private theorem mm0Rule_eq_166 : mm0Rule (mm0Idx 166) = { lhs := mkApp "mb.sort" [mkApp "mb.var" [.var 0, .var 1, .var 2, .var 3, .var 4]], premises := [], rhs := .var 3 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 22 rfl
private theorem mm0Rule_eq_170 : mm0Rule (mm0Idx 170) = { lhs := mkApp "mb.same" [.var 0, .var 1], premises := [.call (mkApp "mb.alloc" [.var 0]) (.var 2), .call (mkApp "mb.alloc" [.var 1]) (.var 3), .call (mkApp "nat.eq" [.var 2, .var 3]) (.var 4)], rhs := .var 4 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 23 rfl
private theorem mm0Rule_eq_181 : mm0Rule (mm0Idx 181) = { lhs := mkApp "trie.get" [mkApp "tnode" [.var 0, .var 1, .var 2], mkApp "nat.z" []], premises := [], rhs := .var 0 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 24 rfl
private theorem mm0Rule_eq_183 : mm0Rule (mm0Idx 183) = { lhs := mkApp "trie.get" [mkApp "tnode" [.var 0, .var 1, .var 2], mkApp "nat.b1" [.var 3]], premises := [.call (mkApp "trie.get" [.var 2, .var 3]) (.var 4)], rhs := .var 4 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 25 rfl
private theorem mm0Rule_eq_184 : mm0Rule (mm0Idx 184) = { lhs := mkApp "trie.set" [mkApp "tleaf" [], mkApp "nat.z" [], .var 0], premises := [], rhs := mkApp "tnode" [.var 0, mkApp "tleaf" [], mkApp "tleaf" []] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 26 rfl
private theorem mm0Rule_eq_189 : mm0Rule (mm0Idx 189) = { lhs := mkApp "trie.set" [mkApp "tnode" [.var 0, .var 1, .var 2], mkApp "nat.b1" [.var 3], .var 4], premises := [.call (mkApp "trie.set" [.var 2, .var 3, .var 4]) (.var 5)], rhs := mkApp "tnode" [.var 0, .var 1, .var 5] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 27 rfl
private theorem mm0Rule_eq_190 : mm0Rule (mm0Idx 190) = { lhs := mkApp "tbl.empty" [], premises := [], rhs := mkApp "tbl" [mkApp "nat.z" [], mkApp "tleaf" []] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 28 rfl
private theorem mm0Rule_eq_191 : mm0Rule (mm0Idx 191) = { lhs := mkApp "tbl.get" [mkApp "tbl" [.var 0, .var 1], .var 2], premises := [.call (mkApp "trie.get" [.var 1, .var 2]) (.var 3)], rhs := .var 3 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 29 rfl
private theorem mm0Rule_eq_192 : mm0Rule (mm0Idx 192) = { lhs := mkApp "tbl.put" [mkApp "tbl" [.var 0, .var 1], .var 2], premises := [.call (mkApp "trie.set" [.var 1, .var 0, .var 2]) (.var 3), .call (mkApp "nat.inc" [.var 0]) (.var 4)], rhs := mkApp "tbl" [.var 4, .var 3] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 30 rfl
private theorem mm0Rule_eq_193 : mm0Rule (mm0Idx 193) = { lhs := mkApp "tbl.set" [mkApp "tbl" [.var 0, .var 1], .var 2, .var 3], premises := [.call (mkApp "trie.set" [.var 1, .var 2, .var 3]) (.var 4)], rhs := mkApp "tbl" [.var 0, .var 4] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 31 rfl
private theorem mm0Rule_eq_194 : mm0Rule (mm0Idx 194) = { lhs := mkApp "tbl.next" [mkApp "tbl" [.var 0, .var 1]], premises := [], rhs := .var 0 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 32 rfl
private theorem mm0Rule_eq_201 : mm0Rule (mm0Idx 201) = { lhs := mkApp "mmb.sort-provable" [mkApp "c.sort" [mkApp "sm" [.var 0, .var 1, .var 2, .var 3]]], premises := [], rhs := .var 2 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 33 rfl
private theorem mm0Rule_eq_207 : mm0Rule (mm0Idx 207) = { lhs := mkApp "mmb.stmt-sort" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6, .var 7], premises := [.call (mkApp "tbl.next" [.var 0]) (.var 8), .call (mkApp "nat.eq" [.var 6, .var 5]) (.var 9), .call (mkApp "nat.lt" [.var 8, .var 4]) (.var 10), .call (mkApp "mmb.stmt-sort.g" [.var 9, .var 10, mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 7]) (.var 11)], rhs := .var 11 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 34 rfl
private theorem mm0Rule_eq_208 : mm0Rule (mm0Idx 208) = { lhs := mkApp "mmb.stmt-sort.g" [mkApp "bool.t" [], mkApp "bool.t" [], mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4], premises := [.call (mkApp "tbl.put" [.var 0, mkApp "c.sort" [.var 4]]) (.var 5)], rhs := mkApp "tres.ok" [mkApp "thy" [.var 5, .var 1, .var 2, .var 3]] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 35 rfl
private theorem mm0Rule_eq_221 : mm0Rule (mm0Idx 221) = { lhs := mkApp "mmb.thm-precheck" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4], premises := [.call (mkApp "tbl.next" [.var 2]) (.var 5), .call (mkApp "nat.lt" [.var 5, .var 4]) (.var 6), .call (mkApp "mmb.thm-precheck.cap" [.var 6]) (.var 7)], rhs := .var 7 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 36 rfl
private theorem mm0Rule_eq_222 : mm0Rule (mm0Idx 222) = { lhs := mkApp "mmb.thm-precheck.cap" [mkApp "bool.t" []], premises := [], rhs := mkApp "bres.ok" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 37 rfl
private theorem mm0Rule_eq_224 : mm0Rule (mm0Idx 224) = { lhs := mkApp "mmb.load-args" [.var 0, mkApp "mts.nil" [], .var 1, .var 2, .var 3, .var 4, .var 5, .var 6], premises := [.call (mkApp "tbl.empty" []) (.var 7)], rhs := mkApp "sres.ok" [mkApp "mbs" [mkApp "mbctx" [.var 5, .var 3, mkApp "mbe.nil" [], mkApp "mbh" [.var 6, mkApp "hrs.nil" []]], .var 2, mkApp "sls.nil" [], .var 4, .var 7]] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 38 rfl
private theorem mm0Rule_eq_225 : mm0Rule (mm0Idx 225) = { lhs := mkApp "mmb.load-args" [.var 0, mkApp "mts.cons" [mkApp "mt" [mkApp "bool.t" [], .var 1, .var 2], .var 3], .var 4, .var 5, .var 6, .var 7, .var 8, .var 9], premises := [.call (mkApp "tbl.get" [.var 0, .var 1]) (.var 10), .call (mkApp "nat.lt" [.var 6, mkApp "nat.b1" [mkApp "nat.b1" [mkApp "nat.b1" [mkApp "nat.b0" [mkApp "nat.b1" [mkApp "nat.b1" [mkApp "nat.z" []]]]]]]]) (.var 11), .call (mkApp "ds.single" [.var 6]) (.var 12), .call (mkApp "ds.eq" [.var 2, .var 12]) (.var 13), .call (mkApp "mmb.load-arg.bound" [.var 10, .var 11, .var 13, .var 1, .var 2, .var 3, .var 0, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9]) (.var 14)], rhs := .var 14 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 39 rfl
private theorem mm0Rule_eq_227 : mm0Rule (mm0Idx 227) = { lhs := mkApp "mmb.load-arg.bound" [mkApp "c.sort" [mkApp "sm" [.var 0, mkApp "bool.f" [], .var 1, .var 2]], mkApp "bool.t" [], mkApp "bool.t" [], .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10, .var 11, .var 12], premises := [.call (mkApp "tbl.put" [.var 10, mkApp "c.slot" [mkApp "sl.expr" [mkApp "mb.var" [.var 8, .var 7, mkApp "bool.t" [], .var 3, .var 4]]]]) (.var 13), .call (mkApp "nat.inc" [.var 7]) (.var 14), .call (mkApp "nat.inc" [.var 8]) (.var 15), .call (mkApp "nat.inc" [.var 9]) (.var 16), .call (mkApp "mmb.load-args" [.var 6, .var 5, .var 14, .var 15, .var 16, .var 13, .var 11, .var 12]) (.var 17)], rhs := .var 17 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 40 rfl
private theorem mm0Rule_eq_264 : mm0Rule (mm0Idx 264) = { lhs := mkApp "mmb.thm-begin" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6], premises := [.call (mkApp "tbl.empty" []) (.var 7), .call (mkApp "mmb.load-args" [.var 0, .var 5, mkApp "nat.z" [], mkApp "nat.z" [], mkApp "nat.z" [], .var 7, mkApp "mbenv" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], mkApp "mode.thm" [], .var 4], .var 6]) (.var 8)], rhs := .var 8 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 41 rfl
private theorem mm0Rule_eq_265 : mm0Rule (mm0Idx 265) = { lhs := mkApp "mmb.thm-finish" [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7], premises := [.call (mkApp "nat.eq" [.var 1, .var 2]) (.var 8), .call (mkApp "mmb.thm-finish.off" [.var 8, .var 0, .var 3, .var 4, .var 5, .var 6, .var 7]) (.var 9)], rhs := .var 9 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 42 rfl
private theorem mm0Rule_eq_269 : mm0Rule (mm0Idx 269) = { lhs := mkApp "mmb.thm-finish.off" [mkApp "bool.t" [], mkApp "mbs" [.var 0, .var 1, mkApp "sls.cons" [mkApp "sl.proof" [.var 2, .var 3], mkApp "sls.nil" []], .var 4, .var 5], mkApp "bool.t" [], .var 6, .var 7, .var 8, .var 9], premises := [.call (mkApp "mmb.ctx-st" [.var 0]) (.var 10), .call (mkApp "mb.sort" [.var 2]) (.var 11), .call (mkApp "tbl.get" [.var 10, .var 11]) (.var 12), .call (mkApp "mmb.sort-provable" [.var 12]) (.var 13), .call (mkApp "mmb.thm-finish.val" [.var 13, .var 2, .var 3, mkApp "mbs" [.var 0, .var 1, mkApp "sls.nil" [], .var 4, .var 5], .var 6, .var 7, .var 8, .var 9]) (.var 14)], rhs := .var 14 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 43 rfl
private theorem mm0Rule_eq_276 : mm0Rule (mm0Idx 276) = { lhs := mkApp "mmb.thm-finish.val" [mkApp "bool.t" [], .var 0, .var 1, mkApp "mbs" [mkApp "mbctx" [mkApp "mbenv" [.var 2, .var 3, .var 4], .var 5, .var 6, mkApp "mbh" [.var 7, .var 8]], .var 9, .var 10, .var 11, .var 12], .var 13, .var 14, .var 15, .var 16], premises := [.call (mkApp "mts.len" [.var 15]) (.var 17), .call (mkApp "mmb.copy-heap-uheap" [.var 11, .var 12, mkApp "nat.z" [], .var 17]) (.var 18), .call (mkApp "mmb.run-unify" [.var 16, mkApp "mbe.cons" [.var 0, mkApp "mbe.nil" []], .var 18, .var 17, mkApp "uenv" [mkApp "umode.thm-end" [], .var 10, .var 6, .var 1]]) (.var 19), .call (mkApp "mmb.thm-finish.u" [.var 19, .var 2, .var 17, .var 15, .var 16, .var 13, .var 14, .var 1, .var 8]) (.var 20)], rhs := .var 20 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 44 rfl
private theorem mm0Rule_eq_279 : mm0Rule (mm0Idx 279) = { lhs := mkApp "mmb.thm-finish.u" [mkApp "ures.ok" [.var 0, .var 1], mkApp "thy" [.var 2, .var 3, .var 4, .var 5], .var 6, .var 7, .var 8, mkApp "bool.f" [], .var 9, .var 10, .var 11], premises := [.call (mkApp "tbl.put" [.var 4, mkApp "c.thm" [mkApp "ke.entry" [.var 6, .var 7, .var 8, mkApp "ka.thm" [], .var 10, .var 9]]]) (.var 12)], rhs := mkApp "tres.ok-holes" [mkApp "thy" [.var 2, .var 3, .var 12, .var 5], .var 11] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 45 rfl
private theorem mm0Rule_eq_280 : mm0Rule (mm0Idx 280) = { lhs := mkApp "mmb.finish-file" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6], premises := [.call (mkApp "tbl.next" [.var 0]) (.var 7), .call (mkApp "tbl.next" [.var 1]) (.var 8), .call (mkApp "tbl.next" [.var 2]) (.var 9), .call (mkApp "nat.eq" [.var 7, .var 4]) (.var 10), .call (mkApp "nat.eq" [.var 8, .var 5]) (.var 11), .call (mkApp "nat.eq" [.var 9, .var 6]) (.var 12), .call (mkApp "mmb.finish-file.g" [.var 10, .var 11, .var 12]) (.var 13)], rhs := .var 13 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 46 rfl
private theorem mm0Rule_eq_281 : mm0Rule (mm0Idx 281) = { lhs := mkApp "mmb.finish-file.g" [mkApp "bool.t" [], mkApp "bool.t" [], mkApp "bool.t" []], premises := [], rhs := mkApp "bres.ok" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 47 rfl
private theorem mm0Rule_eq_302 : mm0Rule (mm0Idx 302) = { lhs := mkApp "mmb.step-proofs" [mkApp "sres.ok" [mkApp "mbs" [.var 0, .var 1, .var 2, .var 3, .var 4]], .var 5], premises := [.call (mkApp "mmb.step-proofs.go" [.var 5, .var 2, .var 3, mkApp "penv" [.var 1, .var 4, .var 0]]) (.var 6)], rhs := .var 6 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 48 rfl
private theorem mm0Rule_eq_303 : mm0Rule (mm0Idx 303) = { lhs := mkApp "mmb.step-proofs.go" [mkApp "pcs.nil" [], .var 0, .var 1, mkApp "penv" [.var 2, .var 3, .var 4]], premises := [], rhs := mkApp "sres.ok" [mkApp "mbs" [.var 4, .var 2, .var 0, .var 1, .var 3]] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 49 rfl
private theorem mm0Rule_eq_317 : mm0Rule (mm0Idx 317) = { lhs := mkApp "mmb.go.cold" [mkApp "sres.ok" [mkApp "mbs" [.var 0, .var 1, .var 2, .var 3, .var 4]], .var 5], premises := [.call (mkApp "mmb.step-proofs.go" [.var 5, .var 2, .var 3, mkApp "penv" [.var 1, .var 4, .var 0]]) (.var 6)], rhs := .var 6 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 50 rfl
private theorem mm0Rule_eq_318 : mm0Rule (mm0Idx 318) = { lhs := mkApp "mmb.step-proofs.go" [mkApp "pcs.cons" [mkApp "pc.ref" [.var 0], .var 1], .var 2, .var 3, .var 4], premises := [.call (mkApp "tbl.get" [.var 3, .var 0]) (.var 5), .call (mkApp "mmb.go.ref" [.var 5, .var 1, .var 2, .var 3, .var 4]) (.var 6)], rhs := .var 6 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 51 rfl
private theorem mm0Rule_eq_359 : mm0Rule (mm0Idx 359) = { lhs := mkApp "mmb.step-proofs.go" [mkApp "pcs.cons" [mkApp "pc.hyp" [], .var 0], .var 1, .var 2, mkApp "penv" [.var 3, .var 4, .var 5]], premises := [.call (mkApp "mmb.do-hyp" [.var 1, .var 2, .var 3, .var 4, .var 5]) (.var 6), .call (mkApp "mmb.go.cold" [.var 6, .var 0]) (.var 7)], rhs := .var 7 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 52 rfl
private theorem mm0Rule_eq_369 : mm0Rule (mm0Idx 369) = { lhs := mkApp "mmb.go.ref" [mkApp "c.slot" [mkApp "sl.expr" [.var 0]], .var 1, .var 2, .var 3, .var 4], premises := [.call (mkApp "mmb.step-proofs.go" [.var 1, mkApp "sls.cons" [mkApp "sl.expr" [.var 0], .var 2], .var 3, .var 4]) (.var 5)], rhs := .var 5 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 53 rfl
private theorem mm0Rule_eq_370 : mm0Rule (mm0Idx 370) = { lhs := mkApp "mmb.go.ref" [mkApp "c.slot" [mkApp "sl.proof" [.var 0, .var 1]], .var 2, .var 3, .var 4, .var 5], premises := [.call (mkApp "mmb.step-proofs.go" [.var 2, mkApp "sls.cons" [mkApp "sl.proof" [.var 0, .var 1], .var 3], .var 4, .var 5]) (.var 6)], rhs := .var 6 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 54 rfl
private theorem mm0Rule_eq_581 : mm0Rule (mm0Idx 581) = { lhs := mkApp "mmb.do-hyp" [mkApp "sls.cons" [mkApp "sl.expr" [.var 0], .var 1], .var 2, .var 3, .var 4, mkApp "mbctx" [mkApp "mbenv" [mkApp "thy" [.var 5, .var 6, .var 7, .var 8], mkApp "mode.thm" [], .var 9], .var 10, .var 11, .var 12]], premises := [.call (mkApp "mb.sort" [.var 0]) (.var 13), .call (mkApp "tbl.get" [.var 5, .var 13]) (.var 14), .call (mkApp "mmb.sort-provable" [.var 14]) (.var 15), .call (mkApp "mmb.do-hyp.g" [.var 15, .var 0, mkApp "mbs" [mkApp "mbctx" [mkApp "mbenv" [mkApp "thy" [.var 5, .var 6, .var 7, .var 8], mkApp "mode.thm" [], .var 9], .var 10, .var 11, .var 12], .var 3, .var 1, .var 2, .var 4]]) (.var 16)], rhs := .var 16 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 55 rfl
private theorem mm0Rule_eq_583 : mm0Rule (mm0Idx 583) = { lhs := mkApp "mmb.do-hyp.g" [mkApp "bool.t" [], .var 0, mkApp "mbs" [mkApp "mbctx" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8]], premises := [.call (mkApp "tbl.put" [.var 7, mkApp "c.slot" [mkApp "sl.proof" [.var 0, mkApp "deps" [mkApp "ns.nil" [], mkApp "ns.nil" []]]]]) (.var 9)], rhs := mkApp "sres.ok" [mkApp "mbs" [mkApp "mbctx" [.var 1, .var 2, mkApp "mbe.cons" [.var 0, .var 3], .var 4], .var 5, .var 6, .var 9, .var 8]] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 56 rfl
private theorem mm0Rule_eq_615 : mm0Rule (mm0Idx 615) = { lhs := mkApp "mmb.copy-heap-uheap" [.var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "nat.lt" [.var 2, .var 3]) (.var 4), .call (mkApp "mmb.copy-heap-uheap.g" [.var 4, .var 0, .var 1, .var 2, .var 3]) (.var 5)], rhs := .var 5 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 57 rfl
private theorem mm0Rule_eq_616 : mm0Rule (mm0Idx 616) = { lhs := mkApp "mmb.copy-heap-uheap.g" [mkApp "bool.f" [], .var 0, .var 1, .var 2, .var 3], premises := [], rhs := .var 1 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 58 rfl
private theorem mm0Rule_eq_617 : mm0Rule (mm0Idx 617) = { lhs := mkApp "mmb.copy-heap-uheap.g" [mkApp "bool.t" [], .var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "tbl.get" [.var 0, .var 2]) (.var 4), .call (mkApp "mmb.copy-heap-uheap.c" [.var 4, .var 0, .var 1, .var 2, .var 3]) (.var 5)], rhs := .var 5 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 59 rfl
private theorem mm0Rule_eq_618 : mm0Rule (mm0Idx 618) = { lhs := mkApp "mmb.copy-heap-uheap.c" [mkApp "c.slot" [mkApp "sl.expr" [.var 0]], .var 1, .var 2, .var 3, .var 4], premises := [.call (mkApp "tbl.set" [.var 2, .var 3, mkApp "c.uheap" [mkApp "uh.arg" [.var 0]]]) (.var 5), .call (mkApp "nat.inc" [.var 3]) (.var 6), .call (mkApp "mmb.copy-heap-uheap" [.var 1, .var 5, .var 6, .var 4]) (.var 7)], rhs := .var 7 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 60 rfl
private theorem mm0Rule_eq_629 : mm0Rule (mm0Idx 629) = { lhs := mkApp "mmb.run-unify" [mkApp "ucs.nil" [], .var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "mmb.u-end" [.var 3, .var 0, .var 1]) (.var 4)], rhs := .var 4 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 61 rfl
private theorem mm0Rule_eq_634 : mm0Rule (mm0Idx 634) = { lhs := mkApp "mmb.u-end" [mkApp "uenv" [mkApp "umode.thm-end" [], .var 0, mkApp "mbe.nil" [], .var 1], mkApp "mbe.nil" [], .var 2], premises := [], rhs := mkApp "ures.ok" [.var 2, mkApp "uenv" [mkApp "umode.thm-end" [], .var 0, mkApp "mbe.nil" [], .var 1]] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 62 rfl
private theorem mm0Rule_eq_640 : mm0Rule (mm0Idx 640) = { lhs := mkApp "mmb.run-unify" [mkApp "ucs.cons" [mkApp "uc.ref" [.var 0], .var 1], mkApp "mbe.cons" [.var 2, .var 3], .var 4, .var 5, .var 6], premises := [.call (mkApp "nat.lt" [.var 0, .var 5]) (.var 7), .call (mkApp "tbl.get" [.var 4, .var 0]) (.var 8), .call (mkApp "mmb.u-ref.chk" [.var 7, .var 8, .var 2]) (.var 9), .call (mkApp "mmb.u-ref.next" [.var 9, .var 1, .var 3, .var 4, .var 5, .var 6]) (.var 10)], rhs := .var 10 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 63 rfl
private theorem mm0Rule_eq_642 : mm0Rule (mm0Idx 642) = { lhs := mkApp "mmb.u-ref.chk" [mkApp "bool.t" [], mkApp "c.uheap" [mkApp "uh.arg" [.var 0]], .var 1], premises := [.call (mkApp "mb.same" [.var 0, .var 1]) (.var 2), .call (mkApp "mmb.u-ref.eq" [.var 2]) (.var 3)], rhs := .var 3 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 64 rfl
private theorem mm0Rule_eq_649 : mm0Rule (mm0Idx 649) = { lhs := mkApp "mmb.u-ref.eq" [mkApp "bool.t" []], premises := [], rhs := mkApp "ur.ok" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 65 rfl
private theorem mm0Rule_eq_653 : mm0Rule (mm0Idx 653) = { lhs := mkApp "mmb.u-ref.next" [mkApp "ur.ok" [], .var 0, .var 1, .var 2, .var 3, .var 4], premises := [.call (mkApp "mmb.run-unify" [.var 0, .var 1, .var 2, .var 3, .var 4]) (.var 5)], rhs := .var 5 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 66 rfl
private theorem mm0Rule_eq_695 : mm0Rule (mm0Idx 695) = { lhs := mkApp "mmb.run-unify" [mkApp "ucs.cons" [mkApp "uc.hyp" [], .var 0], .var 1, .var 2, .var 3, .var 4], premises := [.call (mkApp "mmb.u-hyp" [.var 4, .var 0, .var 1, .var 2, .var 3]) (.var 5)], rhs := .var 5 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 67 rfl
private theorem mm0Rule_eq_704 : mm0Rule (mm0Idx 704) = { lhs := mkApp "mmb.u-hyp" [mkApp "uenv" [mkApp "umode.thm-end" [], .var 0, mkApp "mbe.cons" [.var 1, .var 2], .var 3], .var 4, mkApp "mbe.nil" [], .var 5, .var 6], premises := [.call (mkApp "mmb.run-unify" [.var 4, mkApp "mbe.cons" [.var 1, mkApp "mbe.nil" []], .var 5, .var 6, mkApp "uenv" [mkApp "umode.thm-end" [], .var 0, .var 2, .var 3]]) (.var 7)], rhs := .var 7 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 68 rfl
private theorem mm0Rule_eq_705 : mm0Rule (mm0Idx 705) = { lhs := mkApp "expr.eq" [mkApp "e.var" [.var 0], mkApp "e.var" [.var 1]], premises := [.call (mkApp "nat.eq" [.var 0, .var 1]) (.var 2)], rhs := .var 2 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 69 rfl
private theorem mm0Rule_eq_714 : mm0Rule (mm0Idx 714) = { lhs := mkApp "es.nth" [mkApp "es.cons" [.var 0, .var 1], mkApp "nat.z" []], premises := [], rhs := mkApp "oe.some" [.var 0] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 70 rfl
private theorem mm0Rule_eq_724 : mm0Rule (mm0Idx 724) = { lhs := mkApp "sbs.nth" [mkApp "sbs.cons" [.var 0, .var 1], mkApp "nat.z" []], premises := [], rhs := mkApp "ob.some" [.var 0] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 71 rfl
private theorem mm0Rule_eq_727 : mm0Rule (mm0Idx 727) = { lhs := mkApp "sbs.append" [mkApp "sbs.nil" [], .var 0], premises := [], rhs := .var 0 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 72 rfl
private theorem mm0Rule_eq_728 : mm0Rule (mm0Idx 728) = { lhs := mkApp "sbs.append" [mkApp "sbs.cons" [.var 0, .var 1], .var 2], premises := [.call (mkApp "sbs.append" [.var 1, .var 2]) (.var 3)], rhs := mkApp "sbs.cons" [.var 0, .var 3] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 73 rfl
private theorem mm0Rule_eq_735 : mm0Rule (mm0Idx 735) = { lhs := mkApp "sbs.of-dummies" [mkApp "nl.nil" []], premises := [], rhs := mkApp "sbs.nil" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 74 rfl
private theorem mm0Rule_eq_761 : mm0Rule (mm0Idx 761) = { lhs := mkApp "sem.tt-snap" [.var 0], premises := [.call (mkApp "tbl.next" [.var 0]) (.var 1), .call (mkApp "sem.tt-snap.go" [.var 0, mkApp "nat.z" [], .var 1, mkApp "stt.nil" []]) (.var 2)], rhs := .var 2 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 75 rfl
private theorem mm0Rule_eq_762 : mm0Rule (mm0Idx 762) = { lhs := mkApp "sem.tt-snap.go" [.var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "nat.lt" [.var 1, .var 2]) (.var 4), .call (mkApp "sem.tt-snap.g" [.var 4, .var 0, .var 1, .var 2, .var 3]) (.var 5)], rhs := .var 5 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 76 rfl
private theorem mm0Rule_eq_763 : mm0Rule (mm0Idx 763) = { lhs := mkApp "sem.tt-snap.g" [mkApp "bool.f" [], .var 0, .var 1, .var 2, .var 3], premises := [], rhs := .var 3 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 77 rfl
private theorem mm0Rule_eq_771 : mm0Rule (mm0Idx 771) = { lhs := mkApp "sem.check-binder" [.var 0, .var 1, mkApp "sb.bound" [.var 2]], premises := [.call (mkApp "tbl.get" [.var 0, .var 2]) (.var 3), .call (mkApp "sem.chk-bnd.c" [.var 3]) (.var 4)], rhs := .var 4 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 78 rfl
private theorem mm0Rule_eq_772 : mm0Rule (mm0Idx 772) = { lhs := mkApp "sem.chk-bnd.c" [mkApp "c.sort" [mkApp "sm" [.var 0, mkApp "bool.f" [], .var 1, .var 2]]], premises := [], rhs := mkApp "bres.ok" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 79 rfl
private theorem mm0Rule_eq_792 : mm0Rule (mm0Idx 792) = { lhs := mkApp "sem.check-ctx" [.var 0, .var 1], premises := [.call (mkApp "sem.check-ctx.go" [.var 0, mkApp "ds.z" [], mkApp "nat.z" [], .var 1]) (.var 2)], rhs := .var 2 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 80 rfl
private theorem mm0Rule_eq_793 : mm0Rule (mm0Idx 793) = { lhs := mkApp "sem.check-ctx.go" [.var 0, .var 1, .var 2, mkApp "sbs.nil" []], premises := [], rhs := mkApp "bres.ok" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 81 rfl
private theorem mm0Rule_eq_794 : mm0Rule (mm0Idx 794) = { lhs := mkApp "sem.check-ctx.go" [.var 0, .var 1, .var 2, mkApp "sbs.cons" [mkApp "sb.bound" [.var 3], .var 4]], premises := [.call (mkApp "sem.check-binder" [.var 0, .var 1, mkApp "sb.bound" [.var 3]]) (.var 5), .call (mkApp "sem.check-ctx.b" [.var 5, .var 0, .var 1, .var 2, .var 4]) (.var 6)], rhs := .var 6 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 82 rfl
private theorem mm0Rule_eq_796 : mm0Rule (mm0Idx 796) = { lhs := mkApp "sem.check-ctx.b" [mkApp "bres.ok" [], .var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "ds.single" [.var 2]) (.var 4), .call (mkApp "ds.or" [.var 1, .var 4]) (.var 5), .call (mkApp "nat.inc" [.var 2]) (.var 6), .call (mkApp "sem.check-ctx.go" [.var 0, .var 5, .var 6, .var 3]) (.var 7)], rhs := .var 7 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 83 rfl
private theorem mm0Rule_eq_800 : mm0Rule (mm0Idx 800) = { lhs := mkApp "sem.check-dummies" [.var 0, mkApp "nl.nil" []], premises := [], rhs := mkApp "bres.ok" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 84 rfl
private theorem mm0Rule_eq_804 : mm0Rule (mm0Idx 804) = { lhs := mkApp "sem.check-var" [.var 0, .var 1], premises := [.call (mkApp "sbs.nth" [.var 0, .var 1]) (.var 2), .call (mkApp "sem.check-var.ob" [.var 2, .var 1]) (.var 3)], rhs := .var 3 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 85 rfl
private theorem mm0Rule_eq_806 : mm0Rule (mm0Idx 806) = { lhs := mkApp "sem.check-var.ob" [mkApp "ob.some" [mkApp "sb.bound" [.var 0]], .var 1], premises := [.call (mkApp "ds.single" [.var 1]) (.var 2)], rhs := mkApp "st.ok" [.var 0, mkApp "bool.t" [], .var 2] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 86 rfl
private theorem mm0Rule_eq_833 : mm0Rule (mm0Idx 833) = { lhs := mkApp "sem.infer.m" [.var 0, .var 1, mkApp "e.var" [.var 2]], premises := [.call (mkApp "sem.check-var" [.var 1, .var 2]) (.var 3)], rhs := .var 3 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 87 rfl
private theorem mm0Rule_eq_858 : mm0Rule (mm0Idx 858) = { lhs := mkApp "sem.check-stmt.m" [.var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "sem.infer.m" [.var 1, .var 2, .var 3]) (.var 4), .call (mkApp "sem.check-stmt.m1" [.var 0, .var 4]) (.var 5)], rhs := .var 5 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 88 rfl
private theorem mm0Rule_eq_860 : mm0Rule (mm0Idx 860) = { lhs := mkApp "sem.check-stmt.m1" [.var 0, mkApp "st.ok" [.var 1, .var 2, .var 3]], premises := [.call (mkApp "tbl.get" [.var 0, .var 1]) (.var 4), .call (mkApp "mmb.sort-provable" [.var 4]) (.var 5), .call (mkApp "sem.check-stmt.m2" [.var 5]) (.var 6)], rhs := .var 6 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 89 rfl
private theorem mm0Rule_eq_862 : mm0Rule (mm0Idx 862) = { lhs := mkApp "sem.check-stmt.m2" [mkApp "bool.t" []], premises := [], rhs := mkApp "bres.ok" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 90 rfl
private theorem mm0Rule_eq_863 : mm0Rule (mm0Idx 863) = { lhs := mkApp "sem.check-stmts.m" [.var 0, .var 1, .var 2, mkApp "es.nil" []], premises := [], rhs := mkApp "bres.ok" [] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 91 rfl
private theorem mm0Rule_eq_864 : mm0Rule (mm0Idx 864) = { lhs := mkApp "sem.check-stmts.m" [.var 0, .var 1, .var 2, mkApp "es.cons" [.var 3, .var 4]], premises := [.call (mkApp "sem.check-stmt.m" [.var 0, .var 1, .var 2, .var 3]) (.var 5), .call (mkApp "sem.check-stmts.m1" [.var 5, .var 0, .var 1, .var 2, .var 4]) (.var 6)], rhs := .var 6 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 92 rfl
private theorem mm0Rule_eq_866 : mm0Rule (mm0Idx 866) = { lhs := mkApp "sem.check-stmts.m1" [mkApp "bres.ok" [], .var 0, .var 1, .var 2, .var 3], premises := [.call (mkApp "sem.check-stmts.m" [.var 0, .var 1, .var 2, .var 3]) (.var 4)], rhs := .var 4 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 93 rfl
private theorem mm0Rule_eq_1027 : mm0Rule (mm0Idx 1027) = { lhs := mkApp "sem.check-claim" [.var 0, mkApp "oe.none" [], .var 1], premises := [], rhs := mkApp "srr.ok" [.var 0, .var 1] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 94 rfl
private theorem mm0Rule_eq_1031 : mm0Rule (mm0Idx 1031) = { lhs := mkApp "sem.row-hyp" [.var 0, .var 1, .var 2], premises := [.call (mkApp "es.nth" [.var 0, .var 1]) (.var 3), .call (mkApp "sem.row-hyp.oe" [.var 3, .var 2]) (.var 4)], rhs := .var 4 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 95 rfl
private theorem mm0Rule_eq_1033 : mm0Rule (mm0Idx 1033) = { lhs := mkApp "sem.row-hyp.oe" [mkApp "oe.some" [.var 0], .var 1], premises := [.call (mkApp "sem.check-claim" [.var 0, .var 1, mkApp "deps" [mkApp "ns.nil" [], mkApp "ns.nil" []]]) (.var 2)], rhs := .var 2 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 96 rfl
private theorem mm0Rule_eq_1061 : mm0Rule (mm0Idx 1061) = { lhs := mkApp "sem.proof-check.m" [.var 0, .var 1, .var 2, .var 3, mkApp "pw.hyp" [.var 4]], premises := [.call (mkApp "sem.row-hyp" [.var 3, .var 4, mkApp "oe.none" []]) (.var 5)], rhs := .var 5 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 97 rfl
private theorem mm0Rule_eq_1078 : mm0Rule (mm0Idx 1078) = { lhs := mkApp "sem.admit-sort" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4], premises := [.call (mkApp "tbl.put" [.var 0, mkApp "c.sort" [.var 4]]) (.var 5)], rhs := mkApp "tres.ok" [mkApp "thy" [.var 5, .var 1, .var 2, .var 3]] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 98 rfl
private theorem mm0Rule_eq_1111 : mm0Rule (mm0Idx 1111) = { lhs := mkApp "sem.admit-thm" [mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6, .var 7, .var 8, .var 9], premises := [.call (mkApp "sem.check-ctx" [.var 0, .var 4]) (.var 10), .call (mkApp "sem.admit-thm.1" [.var 10, mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6, .var 7, .var 8, .var 9]) (.var 11)], rhs := .var 11 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 99 rfl
private theorem mm0Rule_eq_1113 : mm0Rule (mm0Idx 1113) = { lhs := mkApp "sem.admit-thm.1" [mkApp "bres.ok" [], mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6, .var 7, .var 8, .var 9], premises := [.call (mkApp "sem.tt-snap" [.var 1]) (.var 10), .call (mkApp "sem.check-stmts.m" [.var 0, .var 10, .var 4, .var 5]) (.var 11), .call (mkApp "sem.admit-thm.2" [.var 11, .var 10, mkApp "thy" [.var 0, .var 1, .var 2, .var 3], .var 4, .var 5, .var 6, .var 7, .var 8, .var 9]) (.var 12)], rhs := .var 12 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 100 rfl
private theorem mm0Rule_eq_1115 : mm0Rule (mm0Idx 1115) = { lhs := mkApp "sem.admit-thm.2" [mkApp "bres.ok" [], .var 0, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8, .var 9, .var 10], premises := [.call (mkApp "sem.check-stmt.m" [.var 1, .var 0, .var 5, .var 7]) (.var 11), .call (mkApp "sem.admit-thm.3" [.var 11, .var 0, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8, .var 9, .var 10]) (.var 12)], rhs := .var 12 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 101 rfl
private theorem mm0Rule_eq_1117 : mm0Rule (mm0Idx 1117) = { lhs := mkApp "sem.admit-thm.3" [mkApp "bres.ok" [], .var 0, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8, .var 9, .var 10], premises := [.call (mkApp "sem.check-dummies" [.var 1, .var 8]) (.var 11), .call (mkApp "sem.admit-thm.4" [.var 11, .var 0, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8, .var 9, .var 10]) (.var 12)], rhs := .var 12 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 102 rfl
private theorem mm0Rule_eq_1119 : mm0Rule (mm0Idx 1119) = { lhs := mkApp "sem.admit-thm.4" [mkApp "bres.ok" [], .var 0, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8, .var 9, .var 10], premises := [.call (mkApp "sbs.of-dummies" [.var 8]) (.var 11), .call (mkApp "sbs.append" [.var 5, .var 11]) (.var 12), .call (mkApp "sem.proof-check.m" [.var 0, .var 3, .var 12, .var 6, .var 9]) (.var 13), .call (mkApp "sem.admit-thm.5" [.var 13, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 10]) (.var 14)], rhs := .var 14 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 103 rfl
private theorem mm0Rule_eq_1121 : mm0Rule (mm0Idx 1121) = { lhs := mkApp "sem.admit-thm.5" [mkApp "srr.ok" [.var 0, .var 1], .var 2, .var 3, .var 4, .var 5, .var 6], premises := [.call (mkApp "expr.eq" [.var 0, .var 5]) (.var 7), .call (mkApp "sem.admit-thm.6" [.var 7, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6]) (.var 8)], rhs := .var 8 } := checkSortedRules_mm0Rule_at posRuleEntries_ok 104 rfl
private theorem mm0Rule_eq_1123 : mm0Rule (mm0Idx 1123) = { lhs := mkApp "sem.admit-thm.6" [mkApp "bool.t" [], .var 0, mkApp "thy" [.var 1, .var 2, .var 3, .var 4], .var 5, .var 6, .var 7, .var 8], premises := [.call (mkApp "deps.resolve" [.var 4, .var 0]) (.var 9), .call (mkApp "tbl.put" [.var 3, mkApp "c.thm" [mkApp "ke.sem" [.var 5, .var 6, .var 7, mkApp "ka.thm" [], .var 9, .var 8]]]) (.var 10)], rhs := mkApp "tres.ok" [mkApp "thy" [.var 1, .var 2, .var 10, .var 4]] } := checkSortedRules_mm0Rule_at posRuleEntries_ok 105 rfl

-- Reusable ground `#module_file` subderivations shared by Positive Controls 1 & 2.

private theorem mm0_pos_tblEmpty {Rel : Set MM0Atom} :
    Derives mm0Rule Rel (mkApp "tbl.empty" []) (encTable tblEmptyFn) := by
  simpa [encTable, tblEmptyFn, encNat, encTrie, applyTerm_mkApp] using
    mm0_rule0 (Rel := Rel) (mm0Idx 190) (mkSubst fun _ => encNat .z) mm0Rule_eq_190

private theorem mm0_pos_thyEmpty {Rel : Set MM0Atom} :
    Derives mm0Rule Rel (mkApp "thy.empty" []) (encThy thyEmptyFn) := by
  let t0 := encTable tblEmptyFn
  let θ := mkSubst fun _ => t0
  simpa [θ, t0, encThy, thyEmptyFn, encHoleTrie, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule3 (Rel := Rel) (mm0Idx 139) θ mm0Rule_eq_139
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_tblEmpty)
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_tblEmpty)
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_tblEmpty)

private theorem mm0_pos_natIncZ {Rel : Set MM0Atom} :
    Derives mm0Rule Rel (mkApp "nat.inc" [encNat .z]) (encNat (.b1 .z)) := by
  simpa [encNat, applyTerm_mkApp] using
    mm0_rule0 (Rel := Rel) (mm0Idx 16) (mkSubst fun _ => encNat .z) mm0Rule_eq_16

private theorem mm0_pos_natInc1 {Rel : Set MM0Atom} :
    Derives mm0Rule Rel (mkApp "nat.inc" [encNat (.b1 .z)]) (encNat (.b0 (.b1 .z))) := by
  let θ := mkSubst fun | 0 => encNat .z | _ => encNat (.b1 .z)
  simpa [θ, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule1 (Rel := Rel) (mm0Idx 18) θ mm0Rule_eq_18
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natIncZ)

private theorem mm0_pos_natCmpZZ {Rel : Set MM0Atom} :
    Derives mm0Rule Rel (mkApp "nat.cmp" [encNat .z, encNat .z]) (mkApp "cmp.eq" []) := by
  have hGo : Derives mm0Rule Rel
      (mkApp "nat.cmp.go" [encNat .z, encNat .z, mkApp "cmp.eq" []]) (mkApp "cmp.eq" []) := by
    simpa [encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 38) (mkSubst fun _ => mkApp "cmp.eq" []) mm0Rule_eq_38
  let θ := mkSubst fun | 0 => encNat .z | 1 => encNat .z | _ => mkApp "cmp.eq" []
  simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule1 (Rel := Rel) (mm0Idx 37) θ mm0Rule_eq_37
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hGo)

private theorem mm0_pos_natCmp11 {Rel : Set MM0Atom} :
    Derives mm0Rule Rel (mkApp "nat.cmp" [encNat (.b1 .z), encNat (.b1 .z)]) (mkApp "cmp.eq" []) := by
  have hGoZ : Derives mm0Rule Rel
      (mkApp "nat.cmp.go" [encNat .z, encNat .z, mkApp "cmp.eq" []]) (mkApp "cmp.eq" []) := by
    simpa [encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 38) (mkSubst fun _ => mkApp "cmp.eq" []) mm0Rule_eq_38
  let θ1 := mkSubst fun | 0 => encNat .z | 1 => encNat .z | _ => mkApp "cmp.eq" []
  have hGo1 : Derives mm0Rule Rel
      (mkApp "nat.cmp.go" [encNat (.b1 .z), encNat (.b1 .z), mkApp "cmp.eq" []]) (mkApp "cmp.eq" []) := by
    simpa [θ1, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 44) θ1 mm0Rule_eq_44
        (by simpa [θ1, applyTerm_mkApp, applyTerm_mkSubst_var] using hGoZ)
  let θ := mkSubst fun | 0 => encNat (.b1 .z) | 1 => encNat (.b1 .z) | _ => mkApp "cmp.eq" []
  simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule1 (Rel := Rel) (mm0Idx 37) θ mm0Rule_eq_37
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hGo1)

private theorem mm0_pos_natCmpZ1 {Rel : Set MM0Atom} (b : MM0Term) :
    Derives mm0Rule Rel (mkApp "nat.cmp" [encNat .z, mkApp "nat.b1" [b]]) (mkApp "cmp.lt" []) := by
  let θ0 := mkSubst fun | 0 => b | _ => mkApp "cmp.eq" []
  have hGo : Derives mm0Rule Rel
      (mkApp "nat.cmp.go" [encNat .z, mkApp "nat.b1" [b], mkApp "cmp.eq" []]) (mkApp "cmp.lt" []) := by
    simpa [θ0, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 40) θ0 mm0Rule_eq_40
  let θ := mkSubst fun | 0 => encNat .z | 1 => mkApp "nat.b1" [b] | _ => mkApp "cmp.lt" []
  simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule1 (Rel := Rel) (mm0Idx 37) θ mm0Rule_eq_37
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hGo)

private theorem mm0_pos_natEqZZ {Rel : Set MM0Atom} :
    Derives mm0Rule Rel (mkApp "nat.eq" [encNat .z, encNat .z]) (mkApp "bool.t" []) := by
  have hIsEq : Derives mm0Rule Rel (mkApp "cmp.is-eq" [mkApp "cmp.eq" []]) (mkApp "bool.t" []) := by
    simpa [applyTerm_mkApp] using
      mm0_rule0 (Rel := Rel) (mm0Idx 14) (mkSubst fun _ => encNat .z) mm0Rule_eq_14
  let θ := mkSubst fun | 0 => encNat .z | 1 => encNat .z | 2 => mkApp "cmp.eq" [] | _ => mkApp "bool.t" []
  simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule2 (Rel := Rel) (mm0Idx 47) θ mm0Rule_eq_47
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natCmpZZ)
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hIsEq)

private theorem mm0_pos_natEq11 {Rel : Set MM0Atom} :
    Derives mm0Rule Rel (mkApp "nat.eq" [encNat (.b1 .z), encNat (.b1 .z)]) (mkApp "bool.t" []) := by
  have hIsEq : Derives mm0Rule Rel (mkApp "cmp.is-eq" [mkApp "cmp.eq" []]) (mkApp "bool.t" []) := by
    simpa [applyTerm_mkApp] using
      mm0_rule0 (Rel := Rel) (mm0Idx 14) (mkSubst fun _ => encNat .z) mm0Rule_eq_14
  let θ := mkSubst fun
    | 0 => encNat (.b1 .z) | 1 => encNat (.b1 .z) | 2 => mkApp "cmp.eq" [] | _ => mkApp "bool.t" []
  simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule2 (Rel := Rel) (mm0Idx 47) θ mm0Rule_eq_47
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natCmp11)
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hIsEq)

private theorem mm0_pos_natLtZZ {Rel : Set MM0Atom} :
    Derives mm0Rule Rel (mkApp "nat.lt" [encNat .z, encNat .z]) (mkApp "bool.f" []) := by
  have hIsLt : Derives mm0Rule Rel (mkApp "cmp.is-lt" [mkApp "cmp.eq" []]) (mkApp "bool.f" []) := by
    simpa [applyTerm_mkApp] using
      mm0_rule0 (Rel := Rel) (mm0Idx 11) (mkSubst fun _ => encNat .z) mm0Rule_eq_11
  let θ := mkSubst fun | 0 => encNat .z | 1 => encNat .z | 2 => mkApp "cmp.eq" [] | _ => mkApp "bool.f" []
  simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule2 (Rel := Rel) (mm0Idx 48) θ mm0Rule_eq_48
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natCmpZZ)
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hIsLt)

private theorem mm0_pos_natLt11 {Rel : Set MM0Atom} :
    Derives mm0Rule Rel (mkApp "nat.lt" [encNat (.b1 .z), encNat (.b1 .z)]) (mkApp "bool.f" []) := by
  have hIsLt : Derives mm0Rule Rel (mkApp "cmp.is-lt" [mkApp "cmp.eq" []]) (mkApp "bool.f" []) := by
    simpa [applyTerm_mkApp] using
      mm0_rule0 (Rel := Rel) (mm0Idx 11) (mkSubst fun _ => encNat .z) mm0Rule_eq_11
  let θ := mkSubst fun
    | 0 => encNat (.b1 .z) | 1 => encNat (.b1 .z) | 2 => mkApp "cmp.eq" [] | _ => mkApp "bool.f" []
  simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule2 (Rel := Rel) (mm0Idx 48) θ mm0Rule_eq_48
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natCmp11)
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hIsLt)

private theorem mm0_pos_natLtZ1 {Rel : Set MM0Atom} (b : MM0Term) :
    Derives mm0Rule Rel (mkApp "nat.lt" [encNat .z, mkApp "nat.b1" [b]]) (mkApp "bool.t" []) := by
  have hIsLt : Derives mm0Rule Rel (mkApp "cmp.is-lt" [mkApp "cmp.lt" []]) (mkApp "bool.t" []) := by
    simpa [applyTerm_mkApp] using
      mm0_rule0 (Rel := Rel) (mm0Idx 10) (mkSubst fun _ => encNat .z) mm0Rule_eq_10
  let θ := mkSubst fun | 0 => encNat .z | 1 => mkApp "nat.b1" [b] | 2 => mkApp "cmp.lt" [] | _ => mkApp "bool.t" []
  simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule2 (Rel := Rel) (mm0Idx 48) θ mm0Rule_eq_48
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natCmpZ1 b)
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hIsLt)

private theorem mm0_pos_tblNext {Rel : Set MM0Atom} (n tr : MM0Term) :
    Derives mm0Rule Rel (mkApp "tbl.next" [mkApp "tbl" [n, tr]]) n := by
  let θ := mkSubst fun | 0 => n | _ => tr
  simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule0 (Rel := Rel) (mm0Idx 194) θ mm0Rule_eq_194

private theorem mm0_pos_tblGetZ {Rel : Set MM0Atom} (n c l r : MM0Term) :
    Derives mm0Rule Rel (mkApp "tbl.get" [mkApp "tbl" [n, mkApp "tnode" [c, l, r]], encNat .z]) c := by
  let θ0 := mkSubst fun | 0 => c | 1 => l | _ => r
  have hTr : Derives mm0Rule Rel (mkApp "trie.get" [mkApp "tnode" [c, l, r], encNat .z]) c := by
    simpa [θ0, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 181) θ0 mm0Rule_eq_181
  let θ := mkSubst fun | 0 => n | 1 => mkApp "tnode" [c, l, r] | 2 => encNat .z | _ => c
  simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule1 (Rel := Rel) (mm0Idx 191) θ mm0Rule_eq_191
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hTr)

private theorem mm0_pos_tblPutEmpty {Rel : Set MM0Atom} (c : MM0Term) :
    Derives mm0Rule Rel (mkApp "tbl.put" [encTable tblEmptyFn, c])
      (mkApp "tbl" [encNat (.b1 .z), mkApp "tnode" [c, mkApp "tleaf" [], mkApp "tleaf" []]]) := by
  have hSet : Derives mm0Rule Rel (mkApp "trie.set" [mkApp "tleaf" [], encNat .z, c])
      (mkApp "tnode" [c, mkApp "tleaf" [], mkApp "tleaf" []]) := by
    simpa [encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 184) (mkSubst fun _ => c) mm0Rule_eq_184
  let θ := mkSubst fun
    | 0 => encNat .z | 1 => mkApp "tleaf" [] | 2 => c
    | 3 => mkApp "tnode" [c, mkApp "tleaf" [], mkApp "tleaf" []] | _ => encNat (.b1 .z)
  simpa [θ, encTable, tblEmptyFn, encTrie, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule2 (Rel := Rel) (mm0Idx 192) θ mm0Rule_eq_192
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hSet)
      (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natIncZ)

private theorem mm0_pos_dsSingleZ {Rel : Set MM0Atom} :
    Derives mm0Rule Rel (mkApp "ds.single" [encNat .z]) (encDepSet (.bit .b1 .z)) := by
  simpa [encNat, encDepSet, encBit, applyTerm_mkApp] using
    mm0_rule0 (Rel := Rel) (mm0Idx 85) (mkSubst fun _ => encNat .z) mm0Rule_eq_85

private theorem mm0_pos_sortProv {Rel : Set MM0Atom} (p s pr f : MM0Term) :
    Derives mm0Rule Rel (mkApp "mmb.sort-provable" [mkApp "c.sort" [mkApp "sm" [p, s, pr, f]]]) pr := by
  let θ := mkSubst fun | 0 => p | 1 => s | 2 => pr | _ => f
  simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
    mm0_rule0 (Rel := Rel) (mm0Idx 201) θ mm0Rule_eq_201

/-- Concrete provable sort `sortP = ⟨false, false, true, false⟩` shared by Positive Controls 1 & 2. -/
def posSortP : SortInfo := ⟨false, false, true, false⟩

/-- **Positive Control 1 (Phase B `#module_file` → `Kernel.Derives`, Zero Axioms)**:
executes the literal `#module_file`-loaded `MM0Kernel.module` rules end-to-end on
`thy.empty` → `sem.admit-sort(sortP)` → `sem.admit-thm([.bound 0], [.var 0], .var 0, [], .hyp 0, .f)`
and transfers the resulting literal derivation through `sourceSemRun_from_empty_theorem_derives`
to inhabit `Kernel.Theory.WellFormed`, `Kernel.Admission.Authorized`, `Kernel.ProofWitness.Checks`,
`Kernel.Derives`, and `Kernel.Preterm.IsStatement` (for any host `Rel`). -/
theorem mm0_source_pos_phaseB_id_derives {Rel : Set MM0Atom} :
    let args : SemCtx := [.bound 0]
    let hyps : List SemExpr := [.var 0]
    let concl : SemExpr := .var 0
    let dummies : List Nat := []
    let proof : SemProofW := .hyp 0
    let decl : Kernel.TheoremDecl := ⟨args.toContext, hyps.map SemExpr.toPreterm, concl.toPreterm⟩
    let pctx : Kernel.Context := Kernel.Admission.proofContext decl dummies
    ∃ t1 t2 : M0Thy,
      Derives mm0Rule Rel (mkApp "thy.empty" []) (encThy thyEmptyFn) ∧
      Derives mm0Rule Rel
        (mkApp "sem.admit-sort" [encThy thyEmptyFn, encSortMods (ofSortInfo posSortP)])
        (mkApp "tres.ok" [encThy t1]) ∧
      Derives mm0Rule Rel
        (mkApp "sem.admit-thm" [encThy t1, encSemBinderList (ofSemCtx args),
          encExprList (ofSemExprList hyps), encExpr (ofSemExpr concl),
          encNatList (ofNatList dummies), encProofW (ofSemProofW proof), encBool .f])
        (mkApp "tres.ok" [encThy t2]) ∧
      ∃ th th' : SemThy,
        ThySemRel t1 th ∧ ThySemRel t2 th' ∧
        Kernel.Theory.WellFormed th.toTheory ∧
        Kernel.Theory.WellFormed th'.toTheory ∧
        Kernel.Admission.Authorized th.toTheory
          (.theoremDecl th.thms.length decl dummies proof.toProofWitness) ∧
        Kernel.ProofWitness.Checks th.toTheory.termSignature th.toTheory.definitionSignature
          th.toTheory.theoremSignature pctx (hyps.map SemExpr.toPreterm)
          proof.toProofWitness concl.toPreterm ∧
        Kernel.Derives th.toTheory.termSignature th.toTheory.definitionSignature
          th.toTheory.theoremSignature pctx (hyps.map SemExpr.toPreterm) concl.toPreterm ∧
        Kernel.Preterm.IsStatement th.toTheory.sortSignature th.toTheory.termSignature
          args.toContext concl.toPreterm := by
  dsimp only
  let args : SemCtx := [.bound 0]
  let hyps : List SemExpr := [.var 0]
  let concl : SemExpr := .var 0
  let dummies : List Nat := []
  let proof : SemProofW := .hyp 0
  let smP := ofSortInfo posSortP
  let st1 : M0Table := .tbl (.b1 .z) (.tnode (.sortK smP) .tleaf .tleaf)
  let t1 : M0Thy := .thy st1 tblEmptyFn tblEmptyFn .nil
  let ke0 : M0ThmEntry :=
    .sem (ofSemCtx args) (ofSemExprList hyps) (ofSemExpr concl) .thmK ⟨.nil, .nil⟩ .f
  let kt1 : M0Table := .tbl (.b1 .z) (.tnode (.thmK ke0) .tleaf .tleaf)
  let t2 : M0Thy := .thy st1 tblEmptyFn kt1 .nil
  have hOf0 : MM0Nat.ofNat 0 = .z := MM0Nat.ofNat_zero
  -- Step 1: `thy.empty() ~> thyEmptyFn`
  have hEmpty : Derives mm0Rule Rel (mkApp "thy.empty" []) (encThy thyEmptyFn) := mm0_pos_thyEmpty
  -- Step 2: `sem.admit-sort(thyEmptyFn, sortP) ~> tres.ok(t1)`
  have hAdmitSort : Derives mm0Rule Rel
      (mkApp "sem.admit-sort" [encThy thyEmptyFn, encSortMods smP])
      (mkApp "tres.ok" [encThy t1]) := by
    let θ := mkSubst fun
      | 0 => encTable tblEmptyFn | 1 => encTable tblEmptyFn | 2 => encTable tblEmptyFn
      | 3 => encHoleTrie .nil | 4 => encSortMods smP | _ => encTable st1
    simpa [θ, encThy, thyEmptyFn, t1, st1, encTable, encTrie, encCell,
      applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 1078) θ mm0Rule_eq_1078
        (by simpa [θ, st1, encTable, encTrie, encCell, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_tblPutEmpty (Rel := Rel) (mkApp "c.sort" [encSortMods smP]))
  -- Step 3: `sem.admit-thm(t1, [.bound 0], [.var 0], .var 0, [], .hyp 0, .f) ~> tres.ok(t2)`
  let sbsE := encSemBinderList (ofSemCtx args)
  let hypsE := encExprList (ofSemExprList hyps)
  let conclE := encExpr (ofSemExpr concl)
  let dumE := encNatList (ofNatList dummies)
  let pwE := encProofW (ofSemProofW proof)
  have hSbsE : sbsE = mkApp "sbs.cons" [mkApp "sb.bound" [encNat .z], mkApp "sbs.nil" []] := by
    simp [sbsE, args, ofSemCtx, ofSemBinder, encSemBinderList, encSemBinder, hOf0]
  have hHypsE : hypsE = mkApp "es.cons" [mkApp "e.var" [encNat .z], mkApp "es.nil" []] := by
    simp [hypsE, hyps, ofSemExprList, ofSemExpr, encExprList, encExpr, hOf0]
  have hConclE : conclE = mkApp "e.var" [encNat .z] := by
    simp [conclE, concl, ofSemExpr, encExpr, hOf0]
  have hDumE : dumE = mkApp "nl.nil" [] := rfl
  have hPwE : pwE = mkApp "pw.hyp" [encNat .z] := by
    simp [pwE, proof, ofSemProofW, encProofW, hOf0]
  -- 3a: `sem.check-ctx(st1, sbsE) ~> bres.ok()`
  have hChkBndC : Derives mm0Rule Rel
      (mkApp "sem.chk-bnd.c" [mkApp "c.sort" [encSortMods smP]]) (mkApp "bres.ok" []) := by
    let θ := mkSubst fun | 0 => mkApp "bool.f" [] | 1 => mkApp "bool.t" [] | _ => mkApp "bool.f" []
    simpa [θ, smP, ofSortInfo, posSortP, MBool.ofBool, encSortMods, encBool,
      applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 772) θ mm0Rule_eq_772
  have hChkBinder : Derives mm0Rule Rel
      (mkApp "sem.check-binder" [encTable st1, encDepSet .z, mkApp "sb.bound" [encNat .z]])
      (mkApp "bres.ok" []) := by
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => encDepSet .z | 2 => encNat .z
      | 3 => mkApp "c.sort" [encSortMods smP] | _ => mkApp "bres.ok" []
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 771) θ mm0Rule_eq_771
        (by simpa [θ, st1, encTable, encTrie, encCell, applyTerm_mkApp, applyTerm_mkSubst_var] using
          (mm0_pos_tblGetZ (Rel := Rel) (encNat (.b1 .z)) (mkApp "c.sort" [encSortMods smP])
            (mkApp "tleaf" []) (mkApp "tleaf" [])))
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkBndC)
  have hDsOr : Derives mm0Rule Rel
      (mkApp "ds.or" [encDepSet .z, encDepSet (.bit .b1 .z)]) (encDepSet (.bit .b1 .z)) := by
    let θ := mkSubst fun | 0 => mkApp "b1" [] | _ => encDepSet .z
    simpa [θ, encDepSet, encBit, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 65) θ mm0Rule_eq_65
  have hCtxNil : Derives mm0Rule Rel
      (mkApp "sem.check-ctx.go" [encTable st1, encDepSet (.bit .b1 .z), encNat (.b1 .z), mkApp "sbs.nil" []])
      (mkApp "bres.ok" []) := by
    let θ := mkSubst fun | 0 => encTable st1 | 1 => encDepSet (.bit .b1 .z) | _ => encNat (.b1 .z)
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 793) θ mm0Rule_eq_793
  have hCtxB : Derives mm0Rule Rel
      (mkApp "sem.check-ctx.b" [mkApp "bres.ok" [], encTable st1, encDepSet .z, encNat .z, mkApp "sbs.nil" []])
      (mkApp "bres.ok" []) := by
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => encDepSet .z | 2 => encNat .z | 3 => mkApp "sbs.nil" []
      | 4 => encDepSet (.bit .b1 .z) | 5 => encDepSet (.bit .b1 .z) | 6 => encNat (.b1 .z)
      | _ => mkApp "bres.ok" []
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule4 (Rel := Rel) (mm0Idx 796) θ mm0Rule_eq_796
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_dsSingleZ)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hDsOr)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natIncZ)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hCtxNil)
  have hCtxGo : Derives mm0Rule Rel
      (mkApp "sem.check-ctx.go" [encTable st1, encDepSet .z, encNat .z, sbsE])
      (mkApp "bres.ok" []) := by
    rw [hSbsE]
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => encDepSet .z | 2 => encNat .z | 3 => encNat .z
      | 4 => mkApp "sbs.nil" [] | 5 => mkApp "bres.ok" [] | _ => mkApp "bres.ok" []
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 794) θ mm0Rule_eq_794
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkBinder)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hCtxB)
  have hChkCtx : Derives mm0Rule Rel
      (mkApp "sem.check-ctx" [encTable st1, sbsE]) (mkApp "bres.ok" []) := by
    let θ := mkSubst fun | 0 => encTable st1 | 1 => sbsE | _ => mkApp "bres.ok" []
    simpa [θ, encDepSet, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 792) θ mm0Rule_eq_792
        (by simpa [θ, encDepSet, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using hCtxGo)
  -- 3b: `sem.tt-snap(tblEmptyFn) ~> stt.nil()`
  have hSnapG : Derives mm0Rule Rel
      (mkApp "sem.tt-snap.g" [mkApp "bool.f" [], encTable tblEmptyFn, encNat .z, encNat .z, mkApp "stt.nil" []])
      (mkApp "stt.nil" []) := by
    let θ := mkSubst fun
      | 0 => encTable tblEmptyFn | 1 => encNat .z | 2 => encNat .z | _ => mkApp "stt.nil" []
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 763) θ mm0Rule_eq_763
  have hSnapGo : Derives mm0Rule Rel
      (mkApp "sem.tt-snap.go" [encTable tblEmptyFn, encNat .z, encNat .z, mkApp "stt.nil" []])
      (mkApp "stt.nil" []) := by
    let θ := mkSubst fun
      | 0 => encTable tblEmptyFn | 1 => encNat .z | 2 => encNat .z | 3 => mkApp "stt.nil" []
      | 4 => mkApp "bool.f" [] | _ => mkApp "stt.nil" []
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 762) θ mm0Rule_eq_762
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natLtZZ)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hSnapG)
  have hTtSnap : Derives mm0Rule Rel
      (mkApp "sem.tt-snap" [encTable tblEmptyFn]) (mkApp "stt.nil" []) := by
    let θ := mkSubst fun | 0 => encTable tblEmptyFn | 1 => encNat .z | _ => mkApp "stt.nil" []
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 761) θ mm0Rule_eq_761
        (by simpa [θ, encTable, tblEmptyFn, encTrie, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_tblNext (Rel := Rel) (encNat .z) (mkApp "tleaf" []))
        (by simpa [θ, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using hSnapGo)
  -- 3c: `sem.check-stmt.m(st1, stt.nil, sbsE, e.var(z)) ~> bres.ok()`
  have hSbsNth : Derives mm0Rule Rel
      (mkApp "sbs.nth" [sbsE, encNat .z]) (mkApp "ob.some" [mkApp "sb.bound" [encNat .z]]) := by
    rw [hSbsE]
    let θ := mkSubst fun | 0 => mkApp "sb.bound" [encNat .z] | _ => mkApp "sbs.nil" []
    simpa [θ, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 724) θ mm0Rule_eq_724
  have hChkVarOb : Derives mm0Rule Rel
      (mkApp "sem.check-var.ob" [mkApp "ob.some" [mkApp "sb.bound" [encNat .z]], encNat .z])
      (mkApp "st.ok" [encNat .z, mkApp "bool.t" [], encDepSet (.bit .b1 .z)]) := by
    let θ := mkSubst fun | 0 => encNat .z | 1 => encNat .z | _ => encDepSet (.bit .b1 .z)
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 806) θ mm0Rule_eq_806
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_dsSingleZ)
  have hChkVar : Derives mm0Rule Rel
      (mkApp "sem.check-var" [sbsE, encNat .z])
      (mkApp "st.ok" [encNat .z, mkApp "bool.t" [], encDepSet (.bit .b1 .z)]) := by
    let θ := mkSubst fun
      | 0 => sbsE | 1 => encNat .z
      | 2 => mkApp "ob.some" [mkApp "sb.bound" [encNat .z]]
      | _ => mkApp "st.ok" [encNat .z, mkApp "bool.t" [], encDepSet (.bit .b1 .z)]
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 804) θ mm0Rule_eq_804
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hSbsNth)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkVarOb)
  have hInfVar : Derives mm0Rule Rel
      (mkApp "sem.infer.m" [mkApp "stt.nil" [], sbsE, conclE])
      (mkApp "st.ok" [encNat .z, mkApp "bool.t" [], encDepSet (.bit .b1 .z)]) := by
    rw [hConclE]
    let θ := mkSubst fun
      | 0 => mkApp "stt.nil" [] | 1 => sbsE | 2 => encNat .z
      | _ => mkApp "st.ok" [encNat .z, mkApp "bool.t" [], encDepSet (.bit .b1 .z)]
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 833) θ mm0Rule_eq_833
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkVar)
  have hChkStmtM2 : Derives mm0Rule Rel
      (mkApp "sem.check-stmt.m2" [mkApp "bool.t" []]) (mkApp "bres.ok" []) := by
    simpa [applyTerm_mkApp] using
      mm0_rule0 (Rel := Rel) (mm0Idx 862) (mkSubst fun _ => encNat .z) mm0Rule_eq_862
  have hChkStmtM1 : Derives mm0Rule Rel
      (mkApp "sem.check-stmt.m1" [encTable st1,
        mkApp "st.ok" [encNat .z, mkApp "bool.t" [], encDepSet (.bit .b1 .z)]])
      (mkApp "bres.ok" []) := by
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => encNat .z | 2 => mkApp "bool.t" [] | 3 => encDepSet (.bit .b1 .z)
      | 4 => mkApp "c.sort" [encSortMods smP] | 5 => mkApp "bool.t" [] | _ => mkApp "bres.ok" []
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule3 (Rel := Rel) (mm0Idx 860) θ mm0Rule_eq_860
        (by simpa [θ, st1, encTable, encTrie, encCell, applyTerm_mkApp, applyTerm_mkSubst_var] using
          (mm0_pos_tblGetZ (Rel := Rel) (encNat (.b1 .z)) (mkApp "c.sort" [encSortMods smP])
            (mkApp "tleaf" []) (mkApp "tleaf" [])))
        (by simpa [θ, smP, ofSortInfo, posSortP, MBool.ofBool, encSortMods, encBool,
              applyTerm_mkApp, applyTerm_mkSubst_var] using
          (mm0_pos_sortProv (Rel := Rel) (mkApp "bool.f" []) (mkApp "bool.f" [])
            (mkApp "bool.t" []) (mkApp "bool.f" [])))
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkStmtM2)
  have hChkStmt : Derives mm0Rule Rel
      (mkApp "sem.check-stmt.m" [encTable st1, mkApp "stt.nil" [], sbsE, conclE])
      (mkApp "bres.ok" []) := by
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => mkApp "stt.nil" [] | 2 => sbsE | 3 => conclE
      | 4 => mkApp "st.ok" [encNat .z, mkApp "bool.t" [], encDepSet (.bit .b1 .z)]
      | _ => mkApp "bres.ok" []
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 858) θ mm0Rule_eq_858
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hInfVar)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkStmtM1)
  have hChkStmtsNil : Derives mm0Rule Rel
      (mkApp "sem.check-stmts.m" [encTable st1, mkApp "stt.nil" [], sbsE, mkApp "es.nil" []])
      (mkApp "bres.ok" []) := by
    let θ := mkSubst fun | 0 => encTable st1 | 1 => mkApp "stt.nil" [] | _ => sbsE
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 863) θ mm0Rule_eq_863
  have hChkStmts1 : Derives mm0Rule Rel
      (mkApp "sem.check-stmts.m1" [mkApp "bres.ok" [], encTable st1, mkApp "stt.nil" [], sbsE, mkApp "es.nil" []])
      (mkApp "bres.ok" []) := by
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => mkApp "stt.nil" [] | 2 => sbsE | 3 => mkApp "es.nil" []
      | _ => mkApp "bres.ok" []
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 866) θ mm0Rule_eq_866
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkStmtsNil)
  have hChkStmts : Derives mm0Rule Rel
      (mkApp "sem.check-stmts.m" [encTable st1, mkApp "stt.nil" [], sbsE, hypsE])
      (mkApp "bres.ok" []) := by
    rw [hHypsE]
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => mkApp "stt.nil" [] | 2 => sbsE | 3 => conclE
      | 4 => mkApp "es.nil" [] | 5 => mkApp "bres.ok" [] | _ => mkApp "bres.ok" []
    simpa [θ, hConclE, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 864) θ mm0Rule_eq_864
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkStmt)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkStmts1)
  -- 3d: `sem.check-dummies`, `sbs.of-dummies`, `sbs.append`, `sem.proof-check.m`, `expr.eq`, `deps.resolve`
  have hChkDum : Derives mm0Rule Rel
      (mkApp "sem.check-dummies" [encTable st1, dumE]) (mkApp "bres.ok" []) := by
    rw [hDumE]
    simpa [applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 800) (mkSubst fun _ => encTable st1) mm0Rule_eq_800
  have hOfDum : Derives mm0Rule Rel
      (mkApp "sbs.of-dummies" [dumE]) (mkApp "sbs.nil" []) := by
    rw [hDumE]
    simpa [applyTerm_mkApp] using
      mm0_rule0 (Rel := Rel) (mm0Idx 735) (mkSubst fun _ => encNat .z) mm0Rule_eq_735
  have hAppNil : Derives mm0Rule Rel
      (mkApp "sbs.append" [mkApp "sbs.nil" [], mkApp "sbs.nil" []]) (mkApp "sbs.nil" []) := by
    simpa [applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 727) (mkSubst fun _ => mkApp "sbs.nil" []) mm0Rule_eq_727
  have hAppSbs : Derives mm0Rule Rel
      (mkApp "sbs.append" [sbsE, mkApp "sbs.nil" []]) sbsE := by
    rw [hSbsE]
    let θ := mkSubst fun
      | 0 => mkApp "sb.bound" [encNat .z] | 1 => mkApp "sbs.nil" []
      | 2 => mkApp "sbs.nil" [] | _ => mkApp "sbs.nil" []
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 728) θ mm0Rule_eq_728
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hAppNil)
  let depsNil : MM0Term := mkApp "deps" [mkApp "ns.nil" [], mkApp "ns.nil" []]
  have hEsNth : Derives mm0Rule Rel
      (mkApp "es.nth" [hypsE, encNat .z]) (mkApp "oe.some" [conclE]) := by
    rw [hHypsE, hConclE]
    let θ := mkSubst fun | 0 => mkApp "e.var" [encNat .z] | _ => mkApp "es.nil" []
    simpa [θ, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 714) θ mm0Rule_eq_714
  have hChkClaim : Derives mm0Rule Rel
      (mkApp "sem.check-claim" [conclE, mkApp "oe.none" [], depsNil])
      (mkApp "srr.ok" [conclE, depsNil]) := by
    let θ := mkSubst fun | 0 => conclE | _ => depsNil
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 1027) θ mm0Rule_eq_1027
  have hRowHypOe : Derives mm0Rule Rel
      (mkApp "sem.row-hyp.oe" [mkApp "oe.some" [conclE], mkApp "oe.none" []])
      (mkApp "srr.ok" [conclE, depsNil]) := by
    let θ := mkSubst fun | 0 => conclE | 1 => mkApp "oe.none" [] | _ => mkApp "srr.ok" [conclE, depsNil]
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 1033) θ mm0Rule_eq_1033
        (by simpa [θ, depsNil, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkClaim)
  have hRowHyp : Derives mm0Rule Rel
      (mkApp "sem.row-hyp" [hypsE, encNat .z, mkApp "oe.none" []])
      (mkApp "srr.ok" [conclE, depsNil]) := by
    let θ := mkSubst fun
      | 0 => hypsE | 1 => encNat .z | 2 => mkApp "oe.none" []
      | 3 => mkApp "oe.some" [conclE] | _ => mkApp "srr.ok" [conclE, depsNil]
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 1031) θ mm0Rule_eq_1031
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hEsNth)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hRowHypOe)
  have hPfChk : Derives mm0Rule Rel
      (mkApp "sem.proof-check.m" [mkApp "stt.nil" [], encTable tblEmptyFn, sbsE, hypsE, pwE])
      (mkApp "srr.ok" [conclE, depsNil]) := by
    rw [hPwE]
    let θ := mkSubst fun
      | 0 => mkApp "stt.nil" [] | 1 => encTable tblEmptyFn | 2 => sbsE | 3 => hypsE | 4 => encNat .z
      | _ => mkApp "srr.ok" [conclE, depsNil]
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 1061) θ mm0Rule_eq_1061
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hRowHyp)
  have hExprEq : Derives mm0Rule Rel
      (mkApp "expr.eq" [conclE, conclE]) (mkApp "bool.t" []) := by
    rw [hConclE]
    let θ := mkSubst fun | 0 => encNat .z | 1 => encNat .z | _ => mkApp "bool.t" []
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 705) θ mm0Rule_eq_705
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natEqZZ)
  have hDepsRes : Derives mm0Rule Rel
      (mkApp "deps.resolve" [encHoleTrie .nil, depsNil]) depsNil := by
    let θ := mkSubst fun | 0 => encHoleTrie .nil | _ => mkApp "ns.nil" []
    simpa [θ, depsNil, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 116) θ mm0Rule_eq_116
  -- 3e: Assemble `sem.admit-thm.6` .. `sem.admit-thm`
  have hAdm6 : Derives mm0Rule Rel
      (mkApp "sem.admit-thm.6" [mkApp "bool.t" [], depsNil, encThy t1, sbsE, hypsE, conclE, encBool .f])
      (mkApp "tres.ok" [encThy t2]) := by
    let θ := mkSubst fun
      | 0 => depsNil | 1 => encTable st1 | 2 => encTable tblEmptyFn | 3 => encTable tblEmptyFn
      | 4 => encHoleTrie .nil | 5 => sbsE | 6 => hypsE | 7 => conclE | 8 => encBool .f
      | 9 => depsNil | _ => encTable kt1
    simpa [θ, t1, t2, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 1123) θ mm0Rule_eq_1123
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hDepsRes)
        (by simpa [θ, kt1, ke0, encTable, encTrie, encCell, encThmEntry, encKnownAuth, encDeps,
              encIdSet, depsNil, sbsE, hypsE, conclE, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_tblPutEmpty (Rel := Rel) (encCell (.thmK ke0)))
  have hAdm5 : Derives mm0Rule Rel
      (mkApp "sem.admit-thm.5" [mkApp "srr.ok" [conclE, depsNil], encThy t1, sbsE, hypsE, conclE, encBool .f])
      (mkApp "tres.ok" [encThy t2]) := by
    let θ := mkSubst fun
      | 0 => conclE | 1 => depsNil | 2 => encThy t1 | 3 => sbsE | 4 => hypsE | 5 => conclE
      | 6 => encBool .f | 7 => mkApp "bool.t" [] | _ => mkApp "tres.ok" [encThy t2]
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 1121) θ mm0Rule_eq_1121
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hExprEq)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hAdm6)
  have hAdm4 : Derives mm0Rule Rel
      (mkApp "sem.admit-thm.4" [mkApp "bres.ok" [], mkApp "stt.nil" [], encThy t1,
        sbsE, hypsE, conclE, dumE, pwE, encBool .f])
      (mkApp "tres.ok" [encThy t2]) := by
    let θ := mkSubst fun
      | 0 => mkApp "stt.nil" [] | 1 => encTable st1 | 2 => encTable tblEmptyFn | 3 => encTable tblEmptyFn
      | 4 => encHoleTrie .nil | 5 => sbsE | 6 => hypsE | 7 => conclE | 8 => dumE | 9 => pwE
      | 10 => encBool .f | 11 => mkApp "sbs.nil" [] | 12 => sbsE
      | 13 => mkApp "srr.ok" [conclE, depsNil] | _ => mkApp "tres.ok" [encThy t2]
    simpa [θ, t1, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule4 (Rel := Rel) (mm0Idx 1119) θ mm0Rule_eq_1119
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hOfDum)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hAppSbs)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hPfChk)
        (by simpa [θ, t1, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using hAdm5)
  have hAdm3 : Derives mm0Rule Rel
      (mkApp "sem.admit-thm.3" [mkApp "bres.ok" [], mkApp "stt.nil" [], encThy t1,
        sbsE, hypsE, conclE, dumE, pwE, encBool .f])
      (mkApp "tres.ok" [encThy t2]) := by
    let θ := mkSubst fun
      | 0 => mkApp "stt.nil" [] | 1 => encTable st1 | 2 => encTable tblEmptyFn | 3 => encTable tblEmptyFn
      | 4 => encHoleTrie .nil | 5 => sbsE | 6 => hypsE | 7 => conclE | 8 => dumE | 9 => pwE
      | 10 => encBool .f | 11 => mkApp "bres.ok" [] | _ => mkApp "tres.ok" [encThy t2]
    simpa [θ, t1, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 1117) θ mm0Rule_eq_1117
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkDum)
        (by simpa [θ, t1, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using hAdm4)
  have hAdm2 : Derives mm0Rule Rel
      (mkApp "sem.admit-thm.2" [mkApp "bres.ok" [], mkApp "stt.nil" [], encThy t1,
        sbsE, hypsE, conclE, dumE, pwE, encBool .f])
      (mkApp "tres.ok" [encThy t2]) := by
    let θ := mkSubst fun
      | 0 => mkApp "stt.nil" [] | 1 => encTable st1 | 2 => encTable tblEmptyFn | 3 => encTable tblEmptyFn
      | 4 => encHoleTrie .nil | 5 => sbsE | 6 => hypsE | 7 => conclE | 8 => dumE | 9 => pwE
      | 10 => encBool .f | 11 => mkApp "bres.ok" [] | _ => mkApp "tres.ok" [encThy t2]
    simpa [θ, t1, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 1115) θ mm0Rule_eq_1115
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkStmt)
        (by simpa [θ, t1, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using hAdm3)
  have hAdm1 : Derives mm0Rule Rel
      (mkApp "sem.admit-thm.1" [mkApp "bres.ok" [], encThy t1,
        sbsE, hypsE, conclE, dumE, pwE, encBool .f])
      (mkApp "tres.ok" [encThy t2]) := by
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => encTable tblEmptyFn | 2 => encTable tblEmptyFn | 3 => encHoleTrie .nil
      | 4 => sbsE | 5 => hypsE | 6 => conclE | 7 => dumE | 8 => pwE | 9 => encBool .f
      | 10 => mkApp "stt.nil" [] | 11 => mkApp "bres.ok" [] | _ => mkApp "tres.ok" [encThy t2]
    simpa [θ, t1, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule3 (Rel := Rel) (mm0Idx 1113) θ mm0Rule_eq_1113
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hTtSnap)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkStmts)
        (by simpa [θ, t1, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using hAdm2)
  have hAdmitThm : Derives mm0Rule Rel
      (mkApp "sem.admit-thm" [encThy t1, sbsE, hypsE, conclE, dumE, pwE, encBool .f])
      (mkApp "tres.ok" [encThy t2]) := by
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => encTable tblEmptyFn | 2 => encTable tblEmptyFn | 3 => encHoleTrie .nil
      | 4 => sbsE | 5 => hypsE | 6 => conclE | 7 => dumE | 8 => pwE | 9 => encBool .f
      | 10 => mkApp "bres.ok" [] | _ => mkApp "tres.ok" [encThy t2]
    simpa [θ, t1, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 1111) θ mm0Rule_eq_1111
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hChkCtx)
        (by simpa [θ, t1, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using hAdm1)
  have hPref : SourceSemRun Rel thyEmptyFn [.sort posSortP] t1 :=
    .sort hAdmitSort (.nil t1)
  exact ⟨t1, t2, hEmpty, hAdmitSort, hAdmitThm,
    sourceSemRun_from_empty_theorem_derives hEmpty hPref hAdmitThm⟩

/-- **Positive Control 2 (Phase A Strict MMB `#module_file` → `KernelDeclarations` + `Kernel.Derives`, Zero Axioms)**:
executes the literal `#module_file`-loaded `MM0Kernel.module` rules on a complete 2-statement
strict-mode MMB file (`[sort, theoremDecl [.ref 0, .hyp, .ref 1]]` proving `x ⊢ x` over provable
sort `posSortP`, with zero axioms and zero `sorry`), constructs `SourceMmbVerify`, and transfers
it through `sourceMmbVerify_strict_theorem_derives` to inhabit `KernelDeclarations`,
`Formats.MMB.Statements.theoremDecl`, and `Kernel.Derives` (for any host `Rel`). -/
theorem mm0_source_pos_phaseA_strict_id_derives {Rel : Set MM0Atom} :
    let entry : ThmEntry := ⟨[⟨0, true, {0}⟩], [.ref 0, .hyp, .ref 0]⟩
    let source : Tables := ⟨[posSortP], [], [entry]⟩
    let preceding : List KStatement := [⟨.sort, []⟩]
    let statement : KStatement := ⟨.theoremDecl, [.ref 0, .hyp, .ref 1]⟩
    SourceMmbVerify Rel source 0 0 0 thyEmptyFn (preceding ++ statement :: []) ∧
    ∃ (signature : Kernel.TermSignature) (definitions : Kernel.Definition.Signature)
      (theorems : Kernel.TheoremSignature) (declaration : Kernel.TheoremDecl)
      (mPreceding : List Statement) (proof : List ProofCmd),
      preceding = mPreceding.map KStatement.ofStatement ∧
      statement.proof = proof.map KPCmd.ofProofCmd ∧
      KernelDeclarations signature definitions theorems (precedingTables source mPreceding) ∧
      Formats.MMB.Statements.theoremDecl (precedingTables source mPreceding).terms entry = some declaration ∧
      Kernel.Derives signature definitions theorems
        (Formats.MMB.Statements.context entry.args ++ (dummySorts proof).map Kernel.Binder.bound)
        declaration.hypotheses declaration.conclusion := by
  dsimp only
  let entry : ThmEntry := ⟨[⟨0, true, {0}⟩], [.ref 0, .hyp, .ref 0]⟩
  let source : Tables := ⟨[posSortP], [], [entry]⟩
  let preceding : List KStatement := [⟨.sort, []⟩]
  let statement : KStatement := ⟨.theoremDecl, [.ref 0, .hyp, .ref 1]⟩
  have hOf0 : MM0Nat.ofNat 0 = .z := MM0Nat.ofNat_zero
  have hOf1 : MM0Nat.ofNat 1 = .b1 .z := by
    rw [MM0Nat.ofNat_odd (n := 1) (by omega), MM0Nat.ofNat_zero]
  have hDep1 : DepSet.ofNat 1 = .bit .b1 .z := by
    rw [DepSet.ofNat_pos (n := 1) (by omega)]; simp [DepSet.ofNat_zero]
  let smP := ofSortInfo posSortP
  let st1 : M0Table := .tbl (.b1 .z) (.tnode (.sortK smP) .tleaf .tleaf)
  let t1 : M0Thy := .thy st1 tblEmptyFn tblEmptyFn .nil
  let mt0 : M0MbTy := .mt .t .z (.bit .b1 .z)
  let argTys : M0MbTyList := .cons mt0 .nil
  let e0 : M0MbExpr := .var .z .z .t .z (.bit .b1 .z)
  let hp1 : M0Table := .tbl (.b1 .z) (.tnode (.slot (.expr e0)) .tleaf .tleaf)
  let ctx0 : M0MbCtx := .mbctx (.mbenv t1 .thmK .strict) (.b1 .z) .nil (.mbh .z .nil)
  let ms0 : M0MbState := .mbs ctx0 (.b1 .z) .nil hp1 tblEmptyFn
  let hp2 : M0Table :=
    .tbl (.b0 (.b1 .z)) (.tnode (.slot (.expr e0)) .tleaf
      (.tnode (.slot (.proof e0 ⟨.nil, .nil⟩)) .tleaf .tleaf))
  let ctx1 : M0MbCtx := .mbctx (.mbenv t1 .thmK .strict) (.b1 .z) (.cons e0 .nil) (.mbh .z .nil)
  let ms1 : M0MbState := .mbs ctx1 (.b1 .z) (.cons (.proof e0 ⟨.nil, .nil⟩) .nil) hp2 tblEmptyFn
  let ucs0 : M0UCmdList := .cons (.ref .z) (.cons .hyp (.cons (.ref .z) .nil))
  let ke0 : M0ThmEntry := .entry (.b1 .z) argTys ucs0 .thmK ⟨.nil, .nil⟩ .f
  let kt1 : M0Table := .tbl (.b1 .z) (.tnode (.thmK ke0) .tleaf .tleaf)
  let t2 : M0Thy := .thy st1 tblEmptyFn kt1 .nil
  have hUcsEq : ofUnifyCmdList entry.unify = ucs0 := by
    simp [entry, ofUnifyCmdList, ofKUCmdList, ofKUCmd, RuleModuleSoundness.KUCmd.ofUnifyCmd, hOf0, ucs0]
  have hArgRel : MbTyListRel argTys entry.args := by
    refine .cons ⟨1, ?_, ?_⟩ .nil
    · simp [mt0, MBool.ofBool, hOf0, hDep1]
    · decide
  -- Step 1: `mmb.stmt-sort(thyEmptyFn, 1, 0, 0, smP) ~> tres.ok(t1)`
  have hStmtSortG : Derives mm0Rule Rel
      (mkApp "mmb.stmt-sort.g" [mkApp "bool.t" [], mkApp "bool.t" [], encThy thyEmptyFn, encSortMods smP])
      (mkApp "tres.ok" [encThy t1]) := by
    let θ := mkSubst fun
      | 0 => encTable tblEmptyFn | 1 => encTable tblEmptyFn | 2 => encTable tblEmptyFn
      | 3 => encHoleTrie .nil | 4 => encSortMods smP | _ => encTable st1
    simpa [θ, encThy, thyEmptyFn, t1, st1, encTable, encTrie, encCell,
      applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 208) θ mm0Rule_eq_208
        (by simpa [θ, st1, encTable, encTrie, encCell, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_tblPutEmpty (Rel := Rel) (mkApp "c.sort" [encSortMods smP]))
  have hStmtSort : Derives mm0Rule Rel
      (mkApp "mmb.stmt-sort" [encThy thyEmptyFn, encNat (.ofNat source.sorts.length),
        encNat (.ofNat 0), encNat (.ofNat 0), encSortMods smP])
      (mkApp "tres.ok" [encThy t1]) := by
    change Derives mm0Rule Rel
      (mkApp "mmb.stmt-sort" [encThy thyEmptyFn, encNat (.ofNat 1),
        encNat (.ofNat 0), encNat (.ofNat 0), encSortMods smP])
      (mkApp "tres.ok" [encThy t1])
    rw [hOf0, hOf1]
    let θ := mkSubst fun
      | 0 => encTable tblEmptyFn | 1 => encTable tblEmptyFn | 2 => encTable tblEmptyFn
      | 3 => encHoleTrie .nil | 4 => encNat (.b1 .z) | 5 => encNat .z | 6 => encNat .z
      | 7 => encSortMods smP | 8 => encNat .z | 9 => mkApp "bool.t" [] | 10 => mkApp "bool.t" []
      | _ => mkApp "tres.ok" [encThy t1]
    simpa [θ, encThy, thyEmptyFn, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule4 (Rel := Rel) (mm0Idx 207) θ mm0Rule_eq_207
        (by simpa [θ, encTable, tblEmptyFn, encTrie, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_tblNext (Rel := Rel) (encNat .z) (mkApp "tleaf" []))
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natEqZZ)
        (by simpa [θ, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_natLtZ1 (Rel := Rel) (encNat .z))
        (by simpa [θ, encThy, thyEmptyFn, applyTerm_mkApp, applyTerm_mkSubst_var] using hStmtSortG)
  -- Step 2: `mmb.thm-precheck(t1, 1) ~> bres.ok()`
  have hThmPreCap : Derives mm0Rule Rel
      (mkApp "mmb.thm-precheck.cap" [mkApp "bool.t" []]) (mkApp "bres.ok" []) := by
    simpa [applyTerm_mkApp] using
      mm0_rule0 (Rel := Rel) (mm0Idx 222) (mkSubst fun _ => encNat .z) mm0Rule_eq_222
  have hThmPre : Derives mm0Rule Rel
      (mkApp "mmb.thm-precheck" [encThy t1, encNat (.ofNat source.thms.length)])
      (mkApp "bres.ok" []) := by
    change Derives mm0Rule Rel
      (mkApp "mmb.thm-precheck" [encThy t1, encNat (.ofNat 1)]) (mkApp "bres.ok" [])
    rw [hOf1]
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => encTable tblEmptyFn | 2 => encTable tblEmptyFn | 3 => encHoleTrie .nil
      | 4 => encNat (.b1 .z) | 5 => encNat .z | 6 => mkApp "bool.t" [] | _ => mkApp "bres.ok" []
    simpa [θ, t1, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule3 (Rel := Rel) (mm0Idx 221) θ mm0Rule_eq_221
        (by simpa [θ, encTable, tblEmptyFn, encTrie, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_tblNext (Rel := Rel) (encNat .z) (mkApp "tleaf" []))
        (by simpa [θ, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_natLtZ1 (Rel := Rel) (encNat .z))
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hThmPreCap)
  -- Step 3: `mmb.thm-begin(t1, pol.strict, argTys, nat.z) ~> sres.ok(ms0)`
  have hDsEq11 : Derives mm0Rule Rel
      (mkApp "ds.eq" [encDepSet (.bit .b1 .z), encDepSet (.bit .b1 .z)]) (mkApp "bool.t" []) := by
    have hZ : Derives mm0Rule Rel (mkApp "ds.eq" [encDepSet .z, encDepSet .z]) (mkApp "bool.t" []) := by
      simpa [encDepSet, applyTerm_mkApp] using
        mm0_rule0 (Rel := Rel) (mm0Idx 74) (mkSubst fun _ => encNat .z) mm0Rule_eq_74
    let θ := mkSubst fun | 0 => encDepSet .z | 1 => encDepSet .z | _ => mkApp "bool.t" []
    simpa [θ, encDepSet, encBit, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 78) θ mm0Rule_eq_78
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hZ)
  let env0 : MM0Term := encMbEnv (.mbenv t1 .thmK .strict)
  have hLoadNil : Derives mm0Rule Rel
      (mkApp "mmb.load-args" [encTable st1, mkApp "mts.nil" [],
        encNat (.b1 .z), encNat (.b1 .z), encNat (.b1 .z), encTable hp1, env0, encNat .z])
      (mkApp "sres.ok" [encMbState ms0]) := by
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => encNat (.b1 .z) | 2 => encNat (.b1 .z) | 3 => encNat (.b1 .z)
      | 4 => encTable hp1 | 5 => env0 | 6 => encNat .z | _ => encTable tblEmptyFn
    simpa [θ, ms0, ctx0, env0, encMbState, encMbCtx, encMbExprList, encMbHoles, encHoleRecList,
      encSlotList, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 224) θ mm0Rule_eq_224
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_tblEmpty)
  have hLoadBnd : Derives mm0Rule Rel
      (mkApp "mmb.load-arg.bound" [mkApp "c.sort" [encSortMods smP], mkApp "bool.t" [], mkApp "bool.t" [],
        encNat .z, encDepSet (.bit .b1 .z), mkApp "mts.nil" [], encTable st1,
        encNat .z, encNat .z, encNat .z, encTable tblEmptyFn, env0, encNat .z])
      (mkApp "sres.ok" [encMbState ms0]) := by
    let θ := mkSubst fun
      | 0 => mkApp "bool.f" [] | 1 => mkApp "bool.t" [] | 2 => mkApp "bool.f" []
      | 3 => encNat .z | 4 => encDepSet (.bit .b1 .z) | 5 => mkApp "mts.nil" []
      | 6 => encTable st1 | 7 => encNat .z | 8 => encNat .z | 9 => encNat .z
      | 10 => encTable tblEmptyFn | 11 => env0 | 12 => encNat .z
      | 13 => encTable hp1 | 14 => encNat (.b1 .z) | 15 => encNat (.b1 .z) | 16 => encNat (.b1 .z)
      | _ => mkApp "sres.ok" [encMbState ms0]
    simpa [θ, smP, ofSortInfo, posSortP, MBool.ofBool, encSortMods, encBool,
      applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule5 (Rel := Rel) (mm0Idx 227) θ mm0Rule_eq_227
        (by simpa [θ, hp1, e0, encTable, encTrie, encCell, encMbSlot, encMbExpr, encBool,
              applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_tblPutEmpty (Rel := Rel) (encCell (.slot (.expr e0))))
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natIncZ)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natIncZ)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natIncZ)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hLoadNil)
  have hLoadArgs : Derives mm0Rule Rel
      (mkApp "mmb.load-args" [encTable st1, encMbTyList argTys,
        encNat .z, encNat .z, encNat .z, encTable tblEmptyFn, env0, encNat .z])
      (mkApp "sres.ok" [encMbState ms0]) := by
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => encNat .z | 2 => encDepSet (.bit .b1 .z) | 3 => mkApp "mts.nil" []
      | 4 => encNat .z | 5 => encNat .z | 6 => encNat .z | 7 => encTable tblEmptyFn
      | 8 => env0 | 9 => encNat .z | 10 => mkApp "c.sort" [encSortMods smP]
      | 11 => mkApp "bool.t" [] | 12 => encDepSet (.bit .b1 .z) | 13 => mkApp "bool.t" []
      | _ => mkApp "sres.ok" [encMbState ms0]
    simpa [θ, argTys, mt0, encMbTyList, encMbTy, encBool, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule5 (Rel := Rel) (mm0Idx 225) θ mm0Rule_eq_225
        (by simpa [θ, st1, encTable, encTrie, encCell, applyTerm_mkApp, applyTerm_mkSubst_var] using
          (mm0_pos_tblGetZ (Rel := Rel) (encNat (.b1 .z)) (mkApp "c.sort" [encSortMods smP])
            (mkApp "tleaf" []) (mkApp "tleaf" [])))
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
          (mm0_pos_natLtZ1 (Rel := Rel)
            (mkApp "nat.b1" [mkApp "nat.b1" [mkApp "nat.b0" [mkApp "nat.b1" [mkApp "nat.b1" [mkApp "nat.z" []]]]]])))
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_dsSingleZ)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hDsEq11)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hLoadBnd)
  have hThmBegin : Derives mm0Rule Rel
      (mkApp "mmb.thm-begin" [encThy t1, encPolicy .strict, encMbTyList argTys, encNat .z])
      (mkApp "sres.ok" [encMbState ms0]) := by
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => encTable tblEmptyFn | 2 => encTable tblEmptyFn | 3 => encHoleTrie .nil
      | 4 => encPolicy .strict | 5 => encMbTyList argTys | 6 => encNat .z
      | 7 => encTable tblEmptyFn | _ => mkApp "sres.ok" [encMbState ms0]
    simpa [θ, t1, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 264) θ mm0Rule_eq_264
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_tblEmpty)
        (by simpa [θ, t1, env0, encThy, encMbEnv, encMode, encNat,
              applyTerm_mkApp, applyTerm_mkSubst_var] using hLoadArgs)
  -- Step 4: `mmb.step-proofs(sres.ok(ms0), [.ref 0, .hyp, .ref 1]) ~> sres.ok(ms1)`
  let penv0 : MM0Term := mkApp "penv" [encNat (.b1 .z), encTable tblEmptyFn, encMbCtx ctx0]
  let penv1 : MM0Term := mkApp "penv" [encNat (.b1 .z), encTable tblEmptyFn, encMbCtx ctx1]
  have hSpNil : Derives mm0Rule Rel
      (mkApp "mmb.step-proofs.go" [mkApp "pcs.nil" [],
        encSlotList (.cons (.proof e0 ⟨.nil, .nil⟩) .nil), encTable hp2, penv1])
      (mkApp "sres.ok" [encMbState ms1]) := by
    let θ := mkSubst fun
      | 0 => encSlotList (.cons (.proof e0 ⟨.nil, .nil⟩) .nil) | 1 => encTable hp2
      | 2 => encNat (.b1 .z) | 3 => encTable tblEmptyFn | _ => encMbCtx ctx1
    simpa [θ, ms1, penv1, encMbState, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 303) θ mm0Rule_eq_303
  have hGoRef1 : Derives mm0Rule Rel
      (mkApp "mmb.go.ref" [encCell (.slot (.proof e0 ⟨.nil, .nil⟩)), mkApp "pcs.nil" [],
        mkApp "sls.nil" [], encTable hp2, penv1])
      (mkApp "sres.ok" [encMbState ms1]) := by
    let θ := mkSubst fun
      | 0 => encMbExpr e0 | 1 => encDeps ⟨.nil, .nil⟩ | 2 => mkApp "pcs.nil" []
      | 3 => mkApp "sls.nil" [] | 4 => encTable hp2 | 5 => penv1
      | _ => mkApp "sres.ok" [encMbState ms1]
    simpa [θ, encCell, encMbSlot, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 370) θ mm0Rule_eq_370
        (by simpa [θ, encSlotList, encMbSlot, applyTerm_mkApp, applyTerm_mkSubst_var] using hSpNil)
  have hHp2Get1 : Derives mm0Rule Rel
      (mkApp "tbl.get" [encTable hp2, encNat (.b1 .z)])
      (encCell (.slot (.proof e0 ⟨.nil, .nil⟩))) := by
    let c0 := encCell (.slot (.expr e0))
    let c1 := encCell (.slot (.proof e0 ⟨.nil, .nil⟩))
    let tr1 : MM0Term := mkApp "tnode" [c1, mkApp "tleaf" [], mkApp "tleaf" []]
    let θZ := mkSubst fun | 0 => c1 | 1 => mkApp "tleaf" [] | _ => mkApp "tleaf" []
    have hTrZ : Derives mm0Rule Rel (mkApp "trie.get" [tr1, encNat .z]) c1 := by
      simpa [θZ, tr1, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule0 (Rel := Rel) (mm0Idx 181) θZ mm0Rule_eq_181
    let θ1 := mkSubst fun | 0 => c0 | 1 => mkApp "tleaf" [] | 2 => tr1 | 3 => encNat .z | _ => c1
    have hTr1 : Derives mm0Rule Rel
        (mkApp "trie.get" [mkApp "tnode" [c0, mkApp "tleaf" [], tr1], encNat (.b1 .z)]) c1 := by
      simpa [θ1, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule1 (Rel := Rel) (mm0Idx 183) θ1 mm0Rule_eq_183
          (by simpa [θ1, applyTerm_mkApp, applyTerm_mkSubst_var] using hTrZ)
    let θ := mkSubst fun
      | 0 => encNat (.b0 (.b1 .z)) | 1 => mkApp "tnode" [c0, mkApp "tleaf" [], tr1]
      | 2 => encNat (.b1 .z) | _ => c1
    simpa [θ, hp2, c0, c1, tr1, encTable, encTrie, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 191) θ mm0Rule_eq_191
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hTr1)
  have hSpRef1 : Derives mm0Rule Rel
      (mkApp "mmb.step-proofs.go" [mkApp "pcs.cons" [mkApp "pc.ref" [encNat (.b1 .z)], mkApp "pcs.nil" []],
        mkApp "sls.nil" [], encTable hp2, penv1])
      (mkApp "sres.ok" [encMbState ms1]) := by
    let θ := mkSubst fun
      | 0 => encNat (.b1 .z) | 1 => mkApp "pcs.nil" [] | 2 => mkApp "sls.nil" []
      | 3 => encTable hp2 | 4 => penv1 | 5 => encCell (.slot (.proof e0 ⟨.nil, .nil⟩))
      | _ => mkApp "sres.ok" [encMbState ms1]
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 318) θ mm0Rule_eq_318
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hHp2Get1)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hGoRef1)
  let msMid : M0MbState := .mbs ctx1 (.b1 .z) .nil hp2 tblEmptyFn
  have hGoCold : Derives mm0Rule Rel
      (mkApp "mmb.go.cold" [mkApp "sres.ok" [encMbState msMid],
        mkApp "pcs.cons" [mkApp "pc.ref" [encNat (.b1 .z)], mkApp "pcs.nil" []]])
      (mkApp "sres.ok" [encMbState ms1]) := by
    let θ := mkSubst fun
      | 0 => encMbCtx ctx1 | 1 => encNat (.b1 .z) | 2 => mkApp "sls.nil" []
      | 3 => encTable hp2 | 4 => encTable tblEmptyFn
      | 5 => mkApp "pcs.cons" [mkApp "pc.ref" [encNat (.b1 .z)], mkApp "pcs.nil" []]
      | _ => mkApp "sres.ok" [encMbState ms1]
    simpa [θ, msMid, encMbState, encSlotList, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 317) θ mm0Rule_eq_317
        (by simpa [θ, penv1, applyTerm_mkApp, applyTerm_mkSubst_var] using hSpRef1)
  have hHp1Put : Derives mm0Rule Rel
      (mkApp "tbl.put" [encTable hp1, encCell (.slot (.proof e0 ⟨.nil, .nil⟩))])
      (encTable hp2) := by
    let c0 := encCell (.slot (.expr e0))
    let c1 := encCell (.slot (.proof e0 ⟨.nil, .nil⟩))
    let tr1 : MM0Term := mkApp "tnode" [c1, mkApp "tleaf" [], mkApp "tleaf" []]
    have hSetLeaf : Derives mm0Rule Rel
        (mkApp "trie.set" [mkApp "tleaf" [], encNat .z, c1]) tr1 := by
      simpa [tr1, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule0 (Rel := Rel) (mm0Idx 184) (mkSubst fun _ => c1) mm0Rule_eq_184
    let θ1 := mkSubst fun
      | 0 => c0 | 1 => mkApp "tleaf" [] | 2 => mkApp "tleaf" []
      | 3 => encNat .z | 4 => c1 | _ => tr1
    have hSet1 : Derives mm0Rule Rel
        (mkApp "trie.set" [mkApp "tnode" [c0, mkApp "tleaf" [], mkApp "tleaf" []], encNat (.b1 .z), c1])
        (mkApp "tnode" [c0, mkApp "tleaf" [], tr1]) := by
      simpa [θ1, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule1 (Rel := Rel) (mm0Idx 189) θ1 mm0Rule_eq_189
          (by simpa [θ1, applyTerm_mkApp, applyTerm_mkSubst_var] using hSetLeaf)
    let θ := mkSubst fun
      | 0 => encNat (.b1 .z) | 1 => mkApp "tnode" [c0, mkApp "tleaf" [], mkApp "tleaf" []]
      | 2 => c1 | 3 => mkApp "tnode" [c0, mkApp "tleaf" [], tr1] | _ => encNat (.b0 (.b1 .z))
    simpa [θ, hp1, hp2, c0, c1, tr1, encTable, encTrie, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 192) θ mm0Rule_eq_192
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hSet1)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natInc1)
  have hDoHypG : Derives mm0Rule Rel
      (mkApp "mmb.do-hyp.g" [mkApp "bool.t" [], encMbExpr e0, encMbState ms0])
      (mkApp "sres.ok" [encMbState msMid]) := by
    let θ := mkSubst fun
      | 0 => encMbExpr e0 | 1 => env0 | 2 => encNat (.b1 .z) | 3 => mkApp "mbe.nil" []
      | 4 => encMbHoles (.mbh .z .nil) | 5 => encNat (.b1 .z) | 6 => mkApp "sls.nil" []
      | 7 => encTable hp1 | 8 => encTable tblEmptyFn | _ => encTable hp2
    simpa [θ, ms0, msMid, ctx0, ctx1, env0, encMbState, encMbCtx, encMbExprList, encSlotList,
      applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 583) θ mm0Rule_eq_583
        (by simpa [θ, encCell, encMbSlot, encDeps, encIdSet,
              applyTerm_mkApp, applyTerm_mkSubst_var] using hHp1Put)
  have hMbSortE0 : Derives mm0Rule Rel (mkApp "mb.sort" [encMbExpr e0]) (encNat .z) := by
    let θ := mkSubst fun
      | 0 => encNat .z | 1 => encNat .z | 2 => mkApp "bool.t" [] | 3 => encNat .z
      | _ => encDepSet (.bit .b1 .z)
    simpa [θ, e0, encMbExpr, encBool, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 166) θ mm0Rule_eq_166
  have hDoHyp : Derives mm0Rule Rel
      (mkApp "mmb.do-hyp" [mkApp "sls.cons" [mkApp "sl.expr" [encMbExpr e0], mkApp "sls.nil" []],
        encTable hp1, encNat (.b1 .z), encTable tblEmptyFn, encMbCtx ctx0])
      (mkApp "sres.ok" [encMbState msMid]) := by
    let θ := mkSubst fun
      | 0 => encMbExpr e0 | 1 => mkApp "sls.nil" [] | 2 => encTable hp1 | 3 => encNat (.b1 .z)
      | 4 => encTable tblEmptyFn | 5 => encTable st1 | 6 => encTable tblEmptyFn
      | 7 => encTable tblEmptyFn | 8 => encHoleTrie .nil | 9 => encPolicy .strict
      | 10 => encNat (.b1 .z) | 11 => mkApp "mbe.nil" [] | 12 => encMbHoles (.mbh .z .nil)
      | 13 => encNat .z | 14 => mkApp "c.sort" [encSortMods smP] | 15 => mkApp "bool.t" []
      | _ => mkApp "sres.ok" [encMbState msMid]
    simpa [θ, ctx0, t1, encMbCtx, encMbEnv, encThy, encMode, encMbExprList,
      applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule4 (Rel := Rel) (mm0Idx 581) θ mm0Rule_eq_581
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hMbSortE0)
        (by simpa [θ, st1, encTable, encTrie, encCell, applyTerm_mkApp, applyTerm_mkSubst_var] using
          (mm0_pos_tblGetZ (Rel := Rel) (encNat (.b1 .z)) (mkApp "c.sort" [encSortMods smP])
            (mkApp "tleaf" []) (mkApp "tleaf" [])))
        (by simpa [θ, smP, ofSortInfo, posSortP, MBool.ofBool, encSortMods, encBool,
              applyTerm_mkApp, applyTerm_mkSubst_var] using
          (mm0_pos_sortProv (Rel := Rel) (mkApp "bool.f" []) (mkApp "bool.f" [])
            (mkApp "bool.t" []) (mkApp "bool.f" [])))
        (by simpa [θ, ms0, ctx0, t1, encMbState, encMbCtx, encMbEnv, encThy, encMode,
              encMbExprList, encSlotList, applyTerm_mkApp, applyTerm_mkSubst_var] using hDoHypG)
  have hSpHyp : Derives mm0Rule Rel
      (mkApp "mmb.step-proofs.go"
        [mkApp "pcs.cons" [mkApp "pc.hyp" [], mkApp "pcs.cons" [mkApp "pc.ref" [encNat (.b1 .z)], mkApp "pcs.nil" []]],
         mkApp "sls.cons" [mkApp "sl.expr" [encMbExpr e0], mkApp "sls.nil" []], encTable hp1, penv0])
      (mkApp "sres.ok" [encMbState ms1]) := by
    let θ := mkSubst fun
      | 0 => mkApp "pcs.cons" [mkApp "pc.ref" [encNat (.b1 .z)], mkApp "pcs.nil" []]
      | 1 => mkApp "sls.cons" [mkApp "sl.expr" [encMbExpr e0], mkApp "sls.nil" []]
      | 2 => encTable hp1 | 3 => encNat (.b1 .z) | 4 => encTable tblEmptyFn
      | 5 => encMbCtx ctx0 | 6 => mkApp "sres.ok" [encMbState msMid]
      | _ => mkApp "sres.ok" [encMbState ms1]
    simpa [θ, penv0, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 359) θ mm0Rule_eq_359
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hDoHyp)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hGoCold)
  have hGoRef0 : Derives mm0Rule Rel
      (mkApp "mmb.go.ref" [encCell (.slot (.expr e0)),
        mkApp "pcs.cons" [mkApp "pc.hyp" [], mkApp "pcs.cons" [mkApp "pc.ref" [encNat (.b1 .z)], mkApp "pcs.nil" []]],
        mkApp "sls.nil" [], encTable hp1, penv0])
      (mkApp "sres.ok" [encMbState ms1]) := by
    let θ := mkSubst fun
      | 0 => encMbExpr e0
      | 1 => mkApp "pcs.cons" [mkApp "pc.hyp" [], mkApp "pcs.cons" [mkApp "pc.ref" [encNat (.b1 .z)], mkApp "pcs.nil" []]]
      | 2 => mkApp "sls.nil" [] | 3 => encTable hp1 | 4 => penv0
      | _ => mkApp "sres.ok" [encMbState ms1]
    simpa [θ, encCell, encMbSlot, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 369) θ mm0Rule_eq_369
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hSpHyp)
  have hSpAll : Derives mm0Rule Rel
      (mkApp "mmb.step-proofs.go" [encPCmdList (ofKPCmdList statement.proof),
        mkApp "sls.nil" [], encTable hp1, penv0])
      (mkApp "sres.ok" [encMbState ms1]) := by
    have hCmds : encPCmdList (ofKPCmdList statement.proof) =
        mkApp "pcs.cons" [mkApp "pc.ref" [encNat .z],
          mkApp "pcs.cons" [mkApp "pc.hyp" [],
            mkApp "pcs.cons" [mkApp "pc.ref" [encNat (.b1 .z)], mkApp "pcs.nil" []]]] := by
      simp [statement, ofKPCmdList, ofKPCmd, encPCmdList, encPCmd, hOf0, hOf1]
    rw [hCmds]
    let θ := mkSubst fun
      | 0 => encNat .z
      | 1 => mkApp "pcs.cons" [mkApp "pc.hyp" [], mkApp "pcs.cons" [mkApp "pc.ref" [encNat (.b1 .z)], mkApp "pcs.nil" []]]
      | 2 => mkApp "sls.nil" [] | 3 => encTable hp1 | 4 => penv0
      | 5 => encCell (.slot (.expr e0)) | _ => mkApp "sres.ok" [encMbState ms1]
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 318) θ mm0Rule_eq_318
        (by simpa [θ, hp1, encTable, encTrie, applyTerm_mkApp, applyTerm_mkSubst_var] using
          (mm0_pos_tblGetZ (Rel := Rel) (encNat (.b1 .z)) (encCell (.slot (.expr e0)))
            (mkApp "tleaf" []) (mkApp "tleaf" [])))
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hGoRef0)
  have hStepProofs : Derives mm0Rule Rel
      (mkApp "mmb.step-proofs" [mkApp "sres.ok" [encMbState ms0],
        encPCmdList (ofKPCmdList statement.proof)])
      (mkApp "sres.ok" [encMbState ms1]) := by
    let θ := mkSubst fun
      | 0 => encMbCtx ctx0 | 1 => encNat (.b1 .z) | 2 => mkApp "sls.nil" []
      | 3 => encTable hp1 | 4 => encTable tblEmptyFn | 5 => encPCmdList (ofKPCmdList statement.proof)
      | _ => mkApp "sres.ok" [encMbState ms1]
    simpa [θ, ms0, encMbState, encSlotList, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 302) θ mm0Rule_eq_302
        (by simpa [θ, penv0, applyTerm_mkApp, applyTerm_mkSubst_var] using hSpAll)
  -- Step 5: `mmb.thm-finish(ms1, 0, 0, t, f, f, argTys, ucs0) ~> tres.ok-holes(t2, hrs.nil)`
  have hMtsLen : Derives mm0Rule Rel
      (mkApp "mts.len" [encMbTyList argTys]) (encNat (.b1 .z)) := by
    have hNil : Derives mm0Rule Rel
        (mkApp "mts.len.go" [mkApp "mts.nil" [], encNat (.b1 .z)]) (encNat (.b1 .z)) := by
      simpa [applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule0 (Rel := Rel) (mm0Idx 160) (mkSubst fun _ => encNat (.b1 .z)) mm0Rule_eq_160
    let θ1 := mkSubst fun
      | 0 => encMbTy mt0 | 1 => mkApp "mts.nil" [] | 2 => encNat .z
      | 3 => encNat (.b1 .z) | _ => encNat (.b1 .z)
    have hCons : Derives mm0Rule Rel
        (mkApp "mts.len.go" [encMbTyList argTys, encNat .z]) (encNat (.b1 .z)) := by
      simpa [θ1, argTys, encMbTyList, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule2 (Rel := Rel) (mm0Idx 161) θ1 mm0Rule_eq_161
          (by simpa [θ1, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natIncZ)
          (by simpa [θ1, applyTerm_mkApp, applyTerm_mkSubst_var] using hNil)
    let θ := mkSubst fun | 0 => encMbTyList argTys | _ => encNat (.b1 .z)
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 159) θ mm0Rule_eq_159
        (by simpa [θ, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using hCons)
  let uh1 : M0Table := .tbl .z (.tnode (.uheap (.arg e0)) .tleaf .tleaf)
  have hCopyHu : Derives mm0Rule Rel
      (mkApp "mmb.copy-heap-uheap" [encTable hp2, encTable tblEmptyFn, encNat .z, encNat (.b1 .z)])
      (encTable uh1) := by
    have hSetUh : Derives mm0Rule Rel
        (mkApp "tbl.set" [encTable tblEmptyFn, encNat .z, encCell (.uheap (.arg e0))])
        (encTable uh1) := by
      have hTr : Derives mm0Rule Rel
          (mkApp "trie.set" [mkApp "tleaf" [], encNat .z, encCell (.uheap (.arg e0))])
          (mkApp "tnode" [encCell (.uheap (.arg e0)), mkApp "tleaf" [], mkApp "tleaf" []]) := by
        simpa [encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_rule0 (Rel := Rel) (mm0Idx 184) (mkSubst fun _ => encCell (.uheap (.arg e0))) mm0Rule_eq_184
      let θ := mkSubst fun
        | 0 => encNat .z | 1 => mkApp "tleaf" [] | 2 => encNat .z | 3 => encCell (.uheap (.arg e0))
        | _ => mkApp "tnode" [encCell (.uheap (.arg e0)), mkApp "tleaf" [], mkApp "tleaf" []]
      simpa [θ, uh1, tblEmptyFn, encTable, encTrie, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule1 (Rel := Rel) (mm0Idx 193) θ mm0Rule_eq_193
          (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hTr)
    have hDoneG : Derives mm0Rule Rel
        (mkApp "mmb.copy-heap-uheap.g" [mkApp "bool.f" [], encTable hp2, encTable uh1,
          encNat (.b1 .z), encNat (.b1 .z)]) (encTable uh1) := by
      let θ := mkSubst fun
        | 0 => encTable hp2 | 1 => encTable uh1 | 2 => encNat (.b1 .z) | _ => encNat (.b1 .z)
      simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule0 (Rel := Rel) (mm0Idx 616) θ mm0Rule_eq_616
    have hDone : Derives mm0Rule Rel
        (mkApp "mmb.copy-heap-uheap" [encTable hp2, encTable uh1, encNat (.b1 .z), encNat (.b1 .z)])
        (encTable uh1) := by
      let θ := mkSubst fun
        | 0 => encTable hp2 | 1 => encTable uh1 | 2 => encNat (.b1 .z) | 3 => encNat (.b1 .z)
        | 4 => mkApp "bool.f" [] | _ => encTable uh1
      simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule2 (Rel := Rel) (mm0Idx 615) θ mm0Rule_eq_615
          (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natLt11)
          (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hDoneG)
    have hStepC : Derives mm0Rule Rel
        (mkApp "mmb.copy-heap-uheap.c" [encCell (.slot (.expr e0)), encTable hp2, encTable tblEmptyFn,
          encNat .z, encNat (.b1 .z)]) (encTable uh1) := by
      let θ := mkSubst fun
        | 0 => encMbExpr e0 | 1 => encTable hp2 | 2 => encTable tblEmptyFn | 3 => encNat .z
        | 4 => encNat (.b1 .z) | 5 => encTable uh1 | 6 => encNat (.b1 .z) | _ => encTable uh1
      simpa [θ, encCell, encMbSlot, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule3 (Rel := Rel) (mm0Idx 618) θ mm0Rule_eq_618
          (by simpa [θ, encCell, encUHeapEntry, applyTerm_mkApp, applyTerm_mkSubst_var] using hSetUh)
          (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natIncZ)
          (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hDone)
    have hStepG : Derives mm0Rule Rel
        (mkApp "mmb.copy-heap-uheap.g" [mkApp "bool.t" [], encTable hp2, encTable tblEmptyFn,
          encNat .z, encNat (.b1 .z)]) (encTable uh1) := by
      let θ := mkSubst fun
        | 0 => encTable hp2 | 1 => encTable tblEmptyFn | 2 => encNat .z | 3 => encNat (.b1 .z)
        | 4 => encCell (.slot (.expr e0)) | _ => encTable uh1
      simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule2 (Rel := Rel) (mm0Idx 617) θ mm0Rule_eq_617
          (by simpa [θ, hp2, encTable, encTrie, applyTerm_mkApp, applyTerm_mkSubst_var] using
            (mm0_pos_tblGetZ (Rel := Rel) (encNat (.b0 (.b1 .z))) (encCell (.slot (.expr e0)))
              (mkApp "tleaf" []) (encTrie (.tnode (.slot (.proof e0 ⟨.nil, .nil⟩)) .tleaf .tleaf))))
          (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hStepC)
    let θ := mkSubst fun
      | 0 => encTable hp2 | 1 => encTable tblEmptyFn | 2 => encNat .z | 3 => encNat (.b1 .z)
      | 4 => mkApp "bool.t" [] | _ => encTable uh1
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 615) θ mm0Rule_eq_615
        (by simpa [θ, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_natLtZ1 (Rel := Rel) (encNat .z))
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hStepG)
  -- `mmb.run-unify([uc.ref 0, uc.hyp, uc.ref 0], [e0], uh1, 1, uenv(thm-end, [], [e0], ∅))`
  let dNil : MM0Term := encDeps ⟨.nil, .nil⟩
  let uenvEnd : MM0Term := mkApp "uenv" [mkApp "umode.thm-end" [], mkApp "sls.nil" [], mkApp "mbe.nil" [], dNil]
  let uenvStart : MM0Term :=
    mkApp "uenv" [mkApp "umode.thm-end" [], mkApp "sls.nil" [], mkApp "mbe.cons" [encMbExpr e0, mkApp "mbe.nil" []], dNil]
  let uresEnd : MM0Term := mkApp "ures.ok" [encTable uh1, uenvEnd]
  have hMbSameE0 : Derives mm0Rule Rel
      (mkApp "mb.same" [encMbExpr e0, encMbExpr e0]) (mkApp "bool.t" []) := by
    have hAlloc : Derives mm0Rule Rel (mkApp "mb.alloc" [encMbExpr e0]) (encNat .z) := by
      let θ := mkSubst fun
        | 0 => encNat .z | 1 => encNat .z | 2 => mkApp "bool.t" [] | 3 => encNat .z
        | _ => encDepSet (.bit .b1 .z)
      simpa [θ, e0, encMbExpr, encBool, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule0 (Rel := Rel) (mm0Idx 162) θ mm0Rule_eq_162
    let θ := mkSubst fun
      | 0 => encMbExpr e0 | 1 => encMbExpr e0 | 2 => encNat .z | 3 => encNat .z | _ => mkApp "bool.t" []
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule3 (Rel := Rel) (mm0Idx 170) θ mm0Rule_eq_170
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hAlloc)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hAlloc)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natEqZZ)
  have hURefChk : Derives mm0Rule Rel
      (mkApp "mmb.u-ref.chk" [mkApp "bool.t" [], encCell (.uheap (.arg e0)), encMbExpr e0])
      (mkApp "ur.ok" []) := by
    have hEqT : Derives mm0Rule Rel (mkApp "mmb.u-ref.eq" [mkApp "bool.t" []]) (mkApp "ur.ok" []) := by
      simpa [applyTerm_mkApp] using
        mm0_rule0 (Rel := Rel) (mm0Idx 649) (mkSubst fun _ => encNat .z) mm0Rule_eq_649
    let θ := mkSubst fun
      | 0 => encMbExpr e0 | 1 => encMbExpr e0 | 2 => mkApp "bool.t" [] | _ => mkApp "ur.ok" []
    simpa [θ, encCell, encUHeapEntry, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 642) θ mm0Rule_eq_642
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hMbSameE0)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hEqT)
  have hUnifyNil : Derives mm0Rule Rel
      (mkApp "mmb.run-unify" [mkApp "ucs.nil" [], mkApp "mbe.nil" [], encTable uh1, encNat (.b1 .z), uenvEnd])
      uresEnd := by
    have hEnd : Derives mm0Rule Rel
        (mkApp "mmb.u-end" [uenvEnd, mkApp "mbe.nil" [], encTable uh1]) uresEnd := by
      let θ := mkSubst fun | 0 => mkApp "sls.nil" [] | 1 => dNil | _ => encTable uh1
      simpa [θ, uenvEnd, uresEnd, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule0 (Rel := Rel) (mm0Idx 634) θ mm0Rule_eq_634
    let θ := mkSubst fun
      | 0 => mkApp "mbe.nil" [] | 1 => encTable uh1 | 2 => encNat (.b1 .z) | 3 => uenvEnd | _ => uresEnd
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 629) θ mm0Rule_eq_629
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hEnd)
  have hUnifyRefStep (cRest ue : MM0Term)
      (hNext : Derives mm0Rule Rel
        (mkApp "mmb.run-unify" [cRest, mkApp "mbe.nil" [], encTable uh1, encNat (.b1 .z), ue]) uresEnd) :
      Derives mm0Rule Rel
        (mkApp "mmb.run-unify" [mkApp "ucs.cons" [mkApp "uc.ref" [encNat .z], cRest],
          mkApp "mbe.cons" [encMbExpr e0, mkApp "mbe.nil" []], encTable uh1, encNat (.b1 .z), ue])
        uresEnd := by
    let θN := mkSubst fun
      | 0 => cRest | 1 => mkApp "mbe.nil" [] | 2 => encTable uh1 | 3 => encNat (.b1 .z)
      | 4 => ue | _ => uresEnd
    have hRN : Derives mm0Rule Rel
        (mkApp "mmb.u-ref.next" [mkApp "ur.ok" [], cRest, mkApp "mbe.nil" [],
          encTable uh1, encNat (.b1 .z), ue]) uresEnd := by
      simpa [θN, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule1 (Rel := Rel) (mm0Idx 653) θN mm0Rule_eq_653
          (by simpa [θN, applyTerm_mkApp, applyTerm_mkSubst_var] using hNext)
    let θ := mkSubst fun
      | 0 => encNat .z | 1 => cRest | 2 => encMbExpr e0 | 3 => mkApp "mbe.nil" []
      | 4 => encTable uh1 | 5 => encNat (.b1 .z) | 6 => ue
      | 7 => mkApp "bool.t" [] | 8 => encCell (.uheap (.arg e0)) | 9 => mkApp "ur.ok" []
      | _ => uresEnd
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule4 (Rel := Rel) (mm0Idx 640) θ mm0Rule_eq_640
        (by simpa [θ, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_natLtZ1 (Rel := Rel) (encNat .z))
        (by simpa [θ, uh1, encTable, encTrie, applyTerm_mkApp, applyTerm_mkSubst_var] using
          (mm0_pos_tblGetZ (Rel := Rel) (encNat .z) (encCell (.uheap (.arg e0)))
            (mkApp "tleaf" []) (mkApp "tleaf" [])))
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hURefChk)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hRN)
  have hUnifyRef2 := hUnifyRefStep (mkApp "ucs.nil" []) uenvEnd hUnifyNil
  have hUnifyHyp : Derives mm0Rule Rel
      (mkApp "mmb.run-unify" [mkApp "ucs.cons" [mkApp "uc.hyp" [],
          mkApp "ucs.cons" [mkApp "uc.ref" [encNat .z], mkApp "ucs.nil" []]],
        mkApp "mbe.nil" [], encTable uh1, encNat (.b1 .z), uenvStart])
      uresEnd := by
    let θH := mkSubst fun
      | 0 => mkApp "sls.nil" [] | 1 => encMbExpr e0 | 2 => mkApp "mbe.nil" [] | 3 => dNil
      | 4 => mkApp "ucs.cons" [mkApp "uc.ref" [encNat .z], mkApp "ucs.nil" []]
      | 5 => encTable uh1 | 6 => encNat (.b1 .z) | _ => uresEnd
    have hUH : Derives mm0Rule Rel
        (mkApp "mmb.u-hyp" [uenvStart,
          mkApp "ucs.cons" [mkApp "uc.ref" [encNat .z], mkApp "ucs.nil" []],
          mkApp "mbe.nil" [], encTable uh1, encNat (.b1 .z)]) uresEnd := by
      simpa [θH, uenvStart, applyTerm_mkApp, applyTerm_mkSubst_var] using
        mm0_rule1 (Rel := Rel) (mm0Idx 704) θH mm0Rule_eq_704
          (by simpa [θH, uenvEnd, applyTerm_mkApp, applyTerm_mkSubst_var] using hUnifyRef2)
    let θ := mkSubst fun
      | 0 => mkApp "ucs.cons" [mkApp "uc.ref" [encNat .z], mkApp "ucs.nil" []]
      | 1 => mkApp "mbe.nil" [] | 2 => encTable uh1 | 3 => encNat (.b1 .z)
      | 4 => uenvStart | _ => uresEnd
    simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 695) θ mm0Rule_eq_695
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hUH)
  have hRunUnify : Derives mm0Rule Rel
      (mkApp "mmb.run-unify" [encUCmdList ucs0, mkApp "mbe.cons" [encMbExpr e0, mkApp "mbe.nil" []],
        encTable uh1, encNat (.b1 .z), uenvStart]) uresEnd := by
    simpa [ucs0, encUCmdList, encUCmd] using
      hUnifyRefStep (mkApp "ucs.cons" [mkApp "uc.hyp" [],
        mkApp "ucs.cons" [mkApp "uc.ref" [encNat .z], mkApp "ucs.nil" []]]) uenvStart hUnifyHyp
  have hThmFinU : Derives mm0Rule Rel
      (mkApp "mmb.thm-finish.u" [uresEnd, encThy t1, encNat (.b1 .z), encMbTyList argTys,
        encUCmdList ucs0, mkApp "bool.f" [], mkApp "bool.f" [], dNil, mkApp "hrs.nil" []])
      (mkApp "tres.ok-holes" [encThy t2, mkApp "hrs.nil" []]) := by
    let θ := mkSubst fun
      | 0 => encTable uh1 | 1 => uenvEnd | 2 => encTable st1 | 3 => encTable tblEmptyFn
      | 4 => encTable tblEmptyFn | 5 => encHoleTrie .nil | 6 => encNat (.b1 .z)
      | 7 => encMbTyList argTys | 8 => encUCmdList ucs0 | 9 => mkApp "bool.f" []
      | 10 => dNil | 11 => mkApp "hrs.nil" [] | _ => encTable kt1
    simpa [θ, uresEnd, t1, t2, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule1 (Rel := Rel) (mm0Idx 279) θ mm0Rule_eq_279
        (by simpa [θ, kt1, ke0, dNil, encTable, encTrie, encCell, encThmEntry, encKnownAuth,
              encBool, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_tblPutEmpty (Rel := Rel) (encCell (.thmK ke0)))
  have hThmFinVal : Derives mm0Rule Rel
      (mkApp "mmb.thm-finish.val" [mkApp "bool.t" [], encMbExpr e0, dNil,
        encMbState (.mbs ctx1 (.b1 .z) .nil hp2 tblEmptyFn),
        mkApp "bool.f" [], mkApp "bool.f" [], encMbTyList argTys, encUCmdList ucs0])
      (mkApp "tres.ok-holes" [encThy t2, mkApp "hrs.nil" []]) := by
    let θ := mkSubst fun
      | 0 => encMbExpr e0 | 1 => dNil | 2 => encThy t1 | 3 => mkApp "mode.thm" []
      | 4 => encPolicy .strict | 5 => encNat (.b1 .z) | 6 => mkApp "mbe.cons" [encMbExpr e0, mkApp "mbe.nil" []]
      | 7 => encNat .z | 8 => mkApp "hrs.nil" [] | 9 => encNat (.b1 .z)
      | 10 => mkApp "sls.nil" [] | 11 => encTable hp2 | 12 => encTable tblEmptyFn
      | 13 => mkApp "bool.f" [] | 14 => mkApp "bool.f" [] | 15 => encMbTyList argTys
      | 16 => encUCmdList ucs0 | 17 => encNat (.b1 .z) | 18 => encTable uh1
      | 19 => uresEnd | _ => mkApp "tres.ok-holes" [encThy t2, mkApp "hrs.nil" []]
    simpa [θ, ctx1, encMbState, encMbCtx, encMbEnv, encMode, encMbExprList, encMbHoles,
      encHoleRecList, encSlotList, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule4 (Rel := Rel) (mm0Idx 276) θ mm0Rule_eq_276
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hMtsLen)
        (by simpa [θ, encNat, applyTerm_mkApp, applyTerm_mkSubst_var] using hCopyHu)
        (by simpa [θ, uenvStart, applyTerm_mkApp, applyTerm_mkSubst_var] using hRunUnify)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hThmFinU)
  have hCtxSt : Derives mm0Rule Rel (mkApp "mmb.ctx-st" [encMbCtx ctx1]) (encTable st1) := by
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => encTable tblEmptyFn | 2 => encTable tblEmptyFn
      | 3 => encHoleTrie .nil | 4 => mkApp "mode.thm" [] | 5 => encPolicy .strict
      | 6 => encNat (.b1 .z) | 7 => encMbExprList (.cons e0 .nil) | _ => encMbHoles (.mbh .z .nil)
    simpa [θ, ctx1, t1, encMbCtx, encMbEnv, encThy, encMode, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule0 (Rel := Rel) (mm0Idx 150) θ mm0Rule_eq_150
  have hThmFinOff : Derives mm0Rule Rel
      (mkApp "mmb.thm-finish.off" [mkApp "bool.t" [], encMbState ms1, mkApp "bool.t" [],
        mkApp "bool.f" [], mkApp "bool.f" [], encMbTyList argTys, encUCmdList ucs0])
      (mkApp "tres.ok-holes" [encThy t2, mkApp "hrs.nil" []]) := by
    let θ := mkSubst fun
      | 0 => encMbCtx ctx1 | 1 => encNat (.b1 .z) | 2 => encMbExpr e0 | 3 => dNil
      | 4 => encTable hp2 | 5 => encTable tblEmptyFn | 6 => mkApp "bool.f" [] | 7 => mkApp "bool.f" []
      | 8 => encMbTyList argTys | 9 => encUCmdList ucs0 | 10 => encTable st1 | 11 => encNat .z
      | 12 => mkApp "c.sort" [encSortMods smP] | 13 => mkApp "bool.t" []
      | _ => mkApp "tres.ok-holes" [encThy t2, mkApp "hrs.nil" []]
    simpa [θ, ms1, dNil, encMbState, encSlotList, encMbSlot,
      applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule5 (Rel := Rel) (mm0Idx 269) θ mm0Rule_eq_269
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hCtxSt)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hMbSortE0)
        (by simpa [θ, st1, encTable, encTrie, encCell, applyTerm_mkApp, applyTerm_mkSubst_var] using
          (mm0_pos_tblGetZ (Rel := Rel) (encNat (.b1 .z)) (mkApp "c.sort" [encSortMods smP])
            (mkApp "tleaf" []) (mkApp "tleaf" [])))
        (by simpa [θ, smP, ofSortInfo, posSortP, MBool.ofBool, encSortMods, encBool,
              applyTerm_mkApp, applyTerm_mkSubst_var] using
          (mm0_pos_sortProv (Rel := Rel) (mkApp "bool.f" []) (mkApp "bool.f" [])
            (mkApp "bool.t" []) (mkApp "bool.f" [])))
        (by simpa [θ, encMbState, encSlotList, applyTerm_mkApp, applyTerm_mkSubst_var] using hThmFinVal)
  have hThmFinish : Derives mm0Rule Rel
      (mkApp "mmb.thm-finish" [encMbState ms1, encNat (.ofNat 0), encNat (.ofNat 0),
        encBool (.ofBool (!false)), encBool (.ofBool false), encBool .f,
        encMbTyList argTys, encUCmdList (ofUnifyCmdList entry.unify)])
      (mkApp "tres.ok-holes" [encThy t2, encHoleRecList .nil]) := by
    rw [hOf0, hUcsEq]
    let θ := mkSubst fun
      | 0 => encMbState ms1 | 1 => encNat .z | 2 => encNat .z | 3 => mkApp "bool.t" []
      | 4 => mkApp "bool.f" [] | 5 => mkApp "bool.f" [] | 6 => encMbTyList argTys
      | 7 => encUCmdList ucs0 | 8 => mkApp "bool.t" []
      | _ => mkApp "tres.ok-holes" [encThy t2, mkApp "hrs.nil" []]
    simpa [θ, MBool.ofBool, encBool, encHoleRecList, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule2 (Rel := Rel) (mm0Idx 265) θ mm0Rule_eq_265
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natEqZZ)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hThmFinOff)
  -- Step 6: `mmb.finish-file(t2, 1, 0, 1) ~> bres.ok()`
  have hFinG : Derives mm0Rule Rel
      (mkApp "mmb.finish-file.g" [mkApp "bool.t" [], mkApp "bool.t" [], mkApp "bool.t" []])
      (mkApp "bres.ok" []) := by
    simpa [applyTerm_mkApp] using
      mm0_rule0 (Rel := Rel) (mm0Idx 281) (mkSubst fun _ => encNat .z) mm0Rule_eq_281
  have hFinishFile : Derives mm0Rule Rel
      (mkApp "mmb.finish-file" [encThy t2, encNat (.ofNat source.sorts.length),
        encNat (.ofNat source.terms.length), encNat (.ofNat source.thms.length)])
      (mkApp "bres.ok" []) := by
    change Derives mm0Rule Rel
      (mkApp "mmb.finish-file" [encThy t2, encNat (.ofNat 1), encNat (.ofNat 0), encNat (.ofNat 1)])
      (mkApp "bres.ok" [])
    rw [hOf0, hOf1]
    let θ := mkSubst fun
      | 0 => encTable st1 | 1 => encTable tblEmptyFn | 2 => encTable kt1 | 3 => encHoleTrie .nil
      | 4 => encNat (.b1 .z) | 5 => encNat .z | 6 => encNat (.b1 .z)
      | 7 => encNat (.b1 .z) | 8 => encNat .z | 9 => encNat (.b1 .z)
      | 10 => mkApp "bool.t" [] | 11 => mkApp "bool.t" [] | 12 => mkApp "bool.t" []
      | _ => mkApp "bres.ok" []
    simpa [θ, t2, encThy, applyTerm_mkApp, applyTerm_mkSubst_var] using
      mm0_rule7 (Rel := Rel) (mm0Idx 280) θ mm0Rule_eq_280
        (by simpa [θ, st1, encTable, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_tblNext (Rel := Rel) (encNat (.b1 .z)) (encTrie (.tnode (.sortK smP) .tleaf .tleaf)))
        (by simpa [θ, tblEmptyFn, encTable, encTrie, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_tblNext (Rel := Rel) (encNat .z) (mkApp "tleaf" []))
        (by simpa [θ, kt1, encTable, applyTerm_mkApp, applyTerm_mkSubst_var] using
          mm0_pos_tblNext (Rel := Rel) (encNat (.b1 .z)) (encTrie (.tnode (.thmK ke0) .tleaf .tleaf)))
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natEq11)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natEqZZ)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using mm0_pos_natEq11)
        (by simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hFinG)
  -- Assemble `SourceMmbVerify` and transfer through `sourceMmbVerify_strict_theorem_derives`!
  have hVer : SourceMmbVerify Rel source 0 0 0 thyEmptyFn (preceding ++ statement :: []) :=
    .sort (info := posSortP) rfl hStmtSort
      (.assertion (isAxiom := false) (ke := entry) (nh := .z) rfl hArgRel
        hThmPre hThmBegin hStepProofs hThmFinish
        (.finish hFinishFile))
  exact ⟨hVer, sourceMmbVerify_strict_theorem_derives source preceding [] statement entry
    rfl rfl mm0_pos_thyEmpty hVer⟩

/-- **Negative Control 1 (Strict-Mode `pc.sorry` Unprovable Directly from `#module_file`)**:
even when `Rel := Set.univ`, `MM0Kernel.module`'s `mmb.step-proofs` in strict policy (`pol.strict`)
can NEVER accept a proof command stream starting with `pc.sorry`. -/
theorem mm0_source_neg_strict_sorry_refused
    (t : M0Thy) (mode : M0Mode) (nb na : MM0Nat) (hyps : M0MbExprList)
    (hl : M0MbHoles) (stk : M0SlotList) (hp uh : M0Table)
    (rest : M0PCmdList) (ms' : M0MbState) :
    ¬ Derives mm0Rule Set.univ
      (mkApp "mmb.step-proofs"
        [mkApp "sres.ok" [encMbState (.mbs (.mbctx (.mbenv t mode .strict) nb hyps hl) na stk hp uh)],
         encPCmdList (.cons .sorryK rest)])
      (mkApp "sres.ok" [encMbState ms']) := by
  intro h
  have hs := mm0_derives_mmbStepProofs h
  simp [mmbStepProofs?, mmbStepProofsGo?, mmbDoSorryFn, mmbGoColdStep] at hs

/-- **Negative Control 2 (Circular `thy.fill-hole` Self-Fill Unprovable Directly from `#module_file`)**:
even when `Rel := Set.univ`, `MM0Kernel.module`'s `thy.fill-hole` CANNOT derive `tres.ok(t')` when
filling open hole `0` with a proof whose dependencies include hole `0` itself (refuted directly via
`RuleModuleHoleSoundness.fillHoleGuard_refuses_self`). -/
theorem mm0_source_neg_cyclic_fillHole_refused
    (st tt kt : M0Table) (t' : M0Thy) :
    let ht : M0HoleTrie := .node (.sem .nil .nil (.var .z) .hole ⟨.nil, nsSingle .z⟩ .f) .nil .nil
    let fillDeps : Deps := ⟨.nil, nsSingle .z⟩
    ¬ Derives mm0Rule Set.univ
      (mkApp "thy.fill-hole" [encThy (.thy st tt kt ht), encNat .z, encDeps fillDeps])
      (mkApp "tres.ok" [encThy t']) := by
  intro ht fillDeps h
  rw [← MM0Nat.ofNat_zero] at h
  obtain ⟨rAxs, rHs, hRes, hGuard⟩ := mm0_derives_thyFillHole_ok_acyclic h
  dsimp only [fillDeps, nsSingle] at hRes
  cases hRes with
  | some hNs =>
    dsimp only [ht] at hNs
    cases hNs with
    | node hHere hL hR =>
      cases hHere
      cases hL
      cases hR
      have hSelf := fillHoleGuard_refuses_self 0
      change fillHoleGuard 0 (nsUnion .nil (nsUnion (nsUnion (nsSingle .z) .nil) .nil)) = true at hGuard
      have hEq : nsUnion .nil (nsUnion (nsUnion (nsSingle .z) .nil) .nil) = nsSingle (.ofNat 0) := by
        rw [MM0Nat.ofNat_zero]; decide
      rw [hEq, hSelf] at hGuard
      cases hGuard

/-- **Negative Control 3 (Partial `nat.pred(nat.z)` Non-Derivability Directly from `#module_file`)**:
even when `Rel := Set.univ`, `MM0Kernel.module`'s `nat.pred` cannot derive any result on `nat.z`. -/
theorem mm0_source_neg_natPred_zero_refused (r : MM0Nat) :
    ¬ Derives mm0Rule Set.univ (mkApp "nat.pred" [encNat .z]) (encNat r) := by
  intro h
  have hp := mm0_derives_natPred h
  cases hp

/-! ## Section 8: Axiom Audit (Every Exported Theorem Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms all1129Idxs_length
#print axioms mm0_all_1129_covered
#print axioms mm0_all_rows_sound
#print axioms mm0_derives_sound
#print axioms mm0_closure_sound
#print axioms mm0_terminal_run_sound
#print axioms mm0_derives_natInc
#print axioms mm0_derives_natPred
#print axioms mm0_derives_natAdd
#print axioms mm0_derives_natCmp
#print axioms mm0_derives_natEq
#print axioms mm0_derives_natLt
#print axioms mm0_derives_dsPush
#print axioms mm0_derives_dsOr
#print axioms mm0_derives_dsAnd
#print axioms mm0_derives_dsAndnot
#print axioms mm0_derives_dsEq
#print axioms mm0_derives_dsSingle
#print axioms mm0_derives_dsMask
#print axioms mm0_derives_dsBelow
#print axioms mm0_derives_nsEq
#print axioms mm0_derives_depsEq
#print axioms mm0_derives_nsHas
#print axioms mm0_derives_nsSingle
#print axioms mm0_derives_nsUnion
#print axioms mm0_derives_thyFillHole_ok_acyclic
#print axioms mm0_terminal_run_thyFillHole_ok_acyclic
#print axioms mm0_derives_thyEmpty
#print axioms mm0_derives_semAdmitSort
#print axioms mm0_derives_semAdmitTerm
#print axioms mm0_derives_semAdmitDef
#print axioms mm0_derives_semAdmitAxiom
#print axioms mm0_derives_semAdmitThm
#print axioms mm0_terminal_run_semAdmitThm
#print axioms sourceSemRun_refines_semRun
#print axioms sourceSemRun_from_empty_wellFormed
#print axioms sourceSemRun_from_empty_theorem_derives
#print axioms mm0_derives_mmbStmtSort
#print axioms mm0_derives_mmbTermPrecheck
#print axioms mm0_derives_mmbStmtTermPrim
#print axioms mm0_derives_mmbDefBegin
#print axioms mm0_derives_mmbDefFinish
#print axioms mm0_derives_mmbThmPrecheck
#print axioms mm0_derives_mmbThmBegin
#print axioms mm0_derives_mmbThmFinish
#print axioms mm0_derives_mmbFinishFile
#print axioms mm0_derives_mmbStepProofs
#print axioms mm0_terminal_run_mmbStepProofs_strict
#print axioms sourceMmbVerify_to_mmbSourceVerify
#print axioms sourceMmbVerify_refines_kmVerify
#print axioms sourceMmbVerify_strict_theorem_derives
#print axioms mm0_source_pos_phaseB_id_derives
#print axioms mm0_source_pos_phaseA_strict_id_derives
#print axioms mm0_source_neg_strict_sorry_refused
#print axioms mm0_source_neg_cyclic_fillHole_refused
#print axioms mm0_source_neg_natPred_zero_refused

end Mettapedia.Languages.MM0.RuleModuleSourceSoundness
