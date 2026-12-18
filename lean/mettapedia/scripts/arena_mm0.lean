import Mettapedia.Tools.Formats.Lean.ArenaNDJSON
import Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
import Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
import Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
import Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables
import Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables
import Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables
import Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
import Mettapedia.Languages.MM0.LeanLogic.ProjStatement
import Mettapedia.Languages.MM0.LeanLogic.ProjDerive
import Mettapedia.Languages.MM0.LeanLogic.ProjReconstruct
import Mettapedia.Languages.MM0.LeanLogic.ProjDAGEmitter
import Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding
import Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness
import Mettapedia.Languages.MM0.LeanLogic.AlphaCompiler
import Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap
import Mettapedia.Languages.MM0.LeanLogic.ScopeRebase
import Mettapedia.Languages.MM0.LeanLogic.DAGEmitter
import Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
import Mettapedia.Languages.MM0.LeanLogic.ReconBudget
import Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct
import Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
import Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit
import Mettapedia.Languages.MM0.Kernel.ProofTheoryRestriction
import Mettapedia.Languages.MM0.Formats.MMB.ProofEncoding
import Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding
import Mettapedia.Languages.MM0.Formats.MMB.FastVerify
import Mettapedia.Languages.MM0.Formats.MMB.Decode
import Mettapedia.Languages.MM0.Formats.MMB.Statements
import Mettapedia.Languages.MM0.SpecParserSoundness.Composition

/-!
Automated Lean-to-MM0 proof producer, admission-license checker, formalized
specification verifier, and single-process per-stage benchmark driver for
Arena NDJSON exports (`thm` + safe non-mutual `def` + safe `axiom`).

For verification commands the outcomes are
  0 — ACCEPT: the requested checks succeeded
      Producer-only commands use 0 for successful emission.
  1 — REJECT: justified source invalidity (malformed export, invalid declaration, or
      external artifact failing independent license/spec verification)
  2 — DECLINE: unsupported feature, label collision, or exhausted reconstruction search
  3 — PRODUCER-ERROR: our compiler, witness, renderer, or base-theory inventory failed on a
      reconstructed derivation (always fails the gate; NEVER emitted as REJECT)
-/

set_option autoImplicit false

open Lean4Lean
open Mettapedia.Languages.Lean
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Languages.MM0
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit
open Mettapedia.Languages.MM0.LeanLogic.ProjDerive
open Mettapedia.Languages.MM0.LeanLogic.ProjSharedFacts
open Mettapedia.Languages.MM0.LeanLogic.ProjReconstruct
open Mettapedia.Languages.MM0.LeanLogic.ProjDAGEmitter
open Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
open Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness
open Mettapedia.Languages.MM0.LeanLogic.AlphaCompiler
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
open Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap
open Mettapedia.Languages.MM0.LeanLogic.ScopeRebase
open Mettapedia.Languages.MM0.LeanLogic.DAGEmitter
open Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
open Mettapedia.Languages.MM0.LeanLogic.ReconBudget
open Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
open Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit

structure CompiledLet where
  claim : LetClaim
  proof : Kernel.ProofWitness
  numDummies : Nat
  steps : Nat
  usedRules : List String

structure CompiledFormation where
  claim : FormationClaim
  proof : Kernel.ProofWitness
  numDummies : Nat
  steps : Nat
  usedRules : List String

structure CompiledDecl where
  stmt : PublicDeclStatement
  conclusion : Kernel.Preterm
  axiomLevel? : Option (Lean.Name × VLevel)
  lets : List CompiledLet
  formation? : Option CompiledFormation
  proof : Kernel.ProofWitness
  numDummies : Nat
  steps : Nat
  usedRules : List String

def readCheckedMMB (path : System.FilePath) : IO (Except String (Tables × List Decode.DecodedStatement)) := do
  let bytes ← IO.FS.readBinFile path
  let some (tables, statements) := Decode.file bytes
    | return .error "invalid MMB input"
  unless FastVerify.verifyFast tables (Decode.proofStatements statements) do
    return .error "MMB command verification failed"
  return .ok (tables, statements)

def readExtendedTheory (tables : Tables) : Except String (Kernel.TermSignature × List Kernel.TheoremDecl) := do
  let some terms := tables.terms.mapM (Statements.termDecl tables.terms)
    | throw "malformed term table"
  let some rules := tables.thms.mapM (Statements.theoremDecl tables.terms)
    | throw "malformed rule table"
  unless terms.all (fun (_, b) => b.isNone) do
    throw "unexpected definition in base theory"
  let sig : Kernel.TermSignature := fun i => terms[i]?.map Prod.fst
  let isStrLitBase := tables.terms.length == strLitSymbolNames.size
  let isNatOpsBase := tables.terms.length == natOpsSymbolNames.size
  let safeRules :=
    if isNatOpsBase then
      rules.zipIdx.all fun (d, i) =>
        if i == wfstAxIdx || i == wsndAxIdx then
          decide (some d = leanNatOpsTheory.theoremSignature i)
        else
          World.ruleHead d.conclusion
    else if isStrLitBase then
      rules.zipIdx.all fun (d, i) =>
        if i == wfstAxIdx || i == wsndAxIdx then
          decide (some d = leanStrLitTheory.theoremSignature i)
        else
          World.ruleHead d.conclusion
    else
      World.checkTable rules
  unless safeRules do
    throw "world-producing assertion in rule table"
  return (sig, rules)

private inductive BaseKind where
  | alpha
  | proj
  | natlit
  | strlit
  | natops
  deriving DecidableEq

private def detectBaseKind (tables : Tables) : BaseKind :=
  if tables.terms.length == natOpsSymbolNames.size then .natops
  else if tables.terms.length == strLitSymbolNames.size then .strlit
  else if tables.terms.length == natLitSymbolNames.size then .natlit
  else if tables.terms.length == projSymbolNames.size then .proj
  else .alpha

/-- Verify that the loaded base MMB matches `NatOpsSpecTables.leanNatOpsTheory` on every
term constructor (114) and every axiom declaration (242). -/
def checkNatOpsBaseInventory (tables : Tables) (sig : Kernel.TermSignature)
    (rules : List Kernel.TheoremDecl) : Except String Unit := do
  unless tables.terms.length == natOpsSymbolNames.size && tables.thms.length == natOpsRuleNames.size do
    throw s!"mismatched core+alpha+proj+natlit+conj+strlit+natops inventory (terms={tables.terms.length}/{natOpsSymbolNames.size}, rules={tables.thms.length}/{natOpsRuleNames.size})"
  for i in [:natOpsSymbolNames.size] do
    unless decide (sig i = leanNatOpsTheory.termSignature i) do
      throw s!"base term #{i} differs from certified NatOpsSpecTables.leanNatOpsTheory"
  for i in [:natOpsRuleNames.size] do
    unless decide (rules[i]? = leanNatOpsTheory.theoremSignature i) do
      throw s!"base axiom #{i} differs from certified NatOpsSpecTables.leanNatOpsTheory"

/-- Verify that the loaded base MMB matches `StrLitSpecTables.leanStrLitTheory` on every
term constructor (93) and every axiom declaration (188). -/
def checkStrLitBaseInventory (tables : Tables) (sig : Kernel.TermSignature)
    (rules : List Kernel.TheoremDecl) : Except String Unit := do
  unless tables.terms.length == strLitSymbolNames.size && tables.thms.length == strLitRuleNames.size do
    throw s!"mismatched core+alpha+proj+natlit+conj+strlit inventory (terms={tables.terms.length}/{strLitSymbolNames.size}, rules={tables.thms.length}/{strLitRuleNames.size})"
  for i in [:strLitSymbolNames.size] do
    unless decide (sig i = leanStrLitTheory.termSignature i) do
      throw s!"base term #{i} differs from certified StrLitSpecTables.leanStrLitTheory"
  for i in [:strLitRuleNames.size] do
    unless decide (rules[i]? = leanStrLitTheory.theoremSignature i) do
      throw s!"base axiom #{i} differs from certified StrLitSpecTables.leanStrLitTheory"

/-- Verify that the loaded base MMB matches `NatLitSpecTables.leanNatLitTheory` on every
term constructor (84) and every axiom declaration (172). -/
def checkNatLitBaseInventory (tables : Tables) (sig : Kernel.TermSignature)
    (rules : List Kernel.TheoremDecl) : Except String Unit := do
  unless tables.terms.length == natLitSymbolNames.size && tables.thms.length == natLitRuleNames.size do
    throw s!"mismatched core+alpha+proj+natlit inventory (terms={tables.terms.length}/{natLitSymbolNames.size}, rules={tables.thms.length}/{natLitRuleNames.size})"
  for i in [:natLitSymbolNames.size] do
    unless decide (sig i = leanNatLitTheory.termSignature i) do
      throw s!"base term #{i} differs from certified NatLitSpecTables.leanNatLitTheory"
  for i in [:natLitRuleNames.size] do
    unless decide (rules[i]? = leanNatLitTheory.theoremSignature i) do
      throw s!"base axiom #{i} differs from certified NatLitSpecTables.leanNatLitTheory"

/-- Verify that the loaded base MMB matches `ProjSpecTables.leanProjTheory` on every
term constructor (59) and every axiom declaration (109). -/
def checkProjBaseInventory (tables : Tables) (sig : Kernel.TermSignature)
    (rules : List Kernel.TheoremDecl) : Except String Unit := do
  unless tables.terms.length == projSymbolNames.size && tables.thms.length == projRuleNames.size do
    throw s!"mismatched core+alpha+proj inventory (terms={tables.terms.length}/{projSymbolNames.size}, rules={tables.thms.length}/{projRuleNames.size})"
  for i in [:projSymbolNames.size] do
    unless decide (sig i = leanProjTheory.termSignature i) do
      throw s!"base term #{i} differs from certified ProjSpecTables.leanProjTheory"
  for i in [:projRuleNames.size] do
    unless decide (rules[i]? = leanProjTheory.theoremSignature i) do
      throw s!"base axiom #{i} differs from certified ProjSpecTables.leanProjTheory"

/-- Verify that the loaded base MMB matches `SpecTables.leanAlphaTheory` on every
term constructor (45) and every axiom declaration (82), so `compileViaTMap_checks`
applies directly to the runtime base table. -/
def checkBaseInventory (tables : Tables) (sig : Kernel.TermSignature)
    (rules : List Kernel.TheoremDecl) : Except String Unit := do
  unless tables.terms.length == allSymbolNames.size && tables.thms.length == allRuleNames.size do
    throw s!"mismatched core+alpha inventory (terms={tables.terms.length}/{allSymbolNames.size}, rules={tables.thms.length}/{allRuleNames.size})"
  for i in [:allSymbolNames.size] do
    unless decide (sig i = leanAlphaTheory.termSignature i) do
      throw s!"base term #{i} differs from certified SpecTables.leanAlphaTheory"
  for i in [:allRuleNames.size] do
    unless decide (rules[i]? = leanAlphaTheory.theoremSignature i) do
      throw s!"base axiom #{i} differs from certified SpecTables.leanAlphaTheory"

/-- Reconstruct derivations for all declarations in order, maintaining well-formed well-ordered history. -/
structure HistoryState where
  hist : List AdmittedEntry
  wf : ∀ e ∈ hist, AdmittedEntryWF e
  wellOrdered : RevDeclWellOrdered hist.reverse

def emptyHistory : HistoryState := ⟨[], (fun _ h => nomatch h), trivial⟩

def extendHistoryEntry (h : HistoryState) (entry : AdmittedEntry)
    (hwf : AdmittedEntryWF entry)
    (hnd : entry.names.Nodup)
    (hfr : ∀ c ∈ entry.names, c ∉ h.hist.reverse.flatMap AdmittedEntry.names)
    (hrefs : ∀ c' ∈ entry.depRefs,
      c' ∈ entry.names ∨ c' ∈ h.hist.reverse.flatMap AdmittedEntry.names) : HistoryState :=
  ⟨h.hist ++ [entry],
    fun e he => by
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with h1 | rfl
      · exact h.wf e h1
      · exact hwf,
    by
      rw [List.reverse_append]
      exact ⟨hnd, hfr, hrefs, h.wellOrdered⟩⟩

def buildDeclStatementsWithBlocksProof (vOf : BlockMap) (decls : List ArenaDecl) :
    Except StatementError
      { stmts : List PublicDeclStatement // buildDeclStatementsWithBlocks vOf decls = .ok stmts } :=
  match buildDeclStatementsWithBlocks vOf decls with
  | .error e => .error e
  | .ok stmts => .ok ⟨stmts, rfl⟩

private theorem foldl_entry_max_ge (xs : List AdmittedEntry) (init : Nat) :
    init ≤ xs.foldl (fun acc e => max acc e.binderBound) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons hd tl ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_entry_max_mem {xs : List AdmittedEntry} {init : Nat} {e : AdmittedEntry}
    (hmem : e ∈ xs) :
    e.binderBound ≤ xs.foldl (fun acc x => max acc x.binderBound) init := by
  induction xs generalizing init with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_entry_max_ge _ _)
    · exact ih htl

structure ReconstructedLet (histBefore : HistoryState) (U : Nat) where
  claim : LetClaim
  deriv : LeanHypothetical.Derives (envOfDeclHistory histBefore.hist) U
    (leanSeq claim.obligation.ctx
      (LeanHypothetical.eqJ claim.obligation.val claim.obligation.val claim.obligation.type))
  allCited : AllCitedInFacts claim.facts deriv
  factsReadyH : ∀ f ∈ claim.facts, WorldHypReady (pubCtx claim.factsBound) f
  boundOk : scopeJudgmentBound claim.factsBound claim.obligation.ctx
    claim.obligation.val claim.obligation.val claim.obligation.type ≤ claim.bound

def buildReconstructedLets (h : HistoryState) (U : Nat) (lbl : String) :
    (idx : Nat) → {obs : List LetObligation} →
    (letDs : LetDerivList (envOfDeclHistory h.hist) U obs) →
    letDs.AllCited h.hist →
    List (ReconstructedLet h U)
  | _, [], .nil, _ => []
  | idx, ob :: obs, .cons hd tl, ⟨hAllHd, hAllTl⟩ =>
    let lc := mkLetClaim h.hist U lbl idx ob
    have hreadyH : ∀ f ∈ lc.facts, WorldHypReady (pubCtx lc.factsBound) f := by
      intro f hf
      obtain ⟨e, hmem, hfMem⟩ := List.mem_flatMap.mp hf
      exact admittedEntry_facts_worldHypReady (h.wf e (citedLetAdmitted_mem hmem))
        (foldl_entry_max_mem hmem) f hfMem
    ReconstructedLet.mk lc hd.value hAllHd hreadyH (Nat.le_refl _) ::
      buildReconstructedLets h U lbl (idx + 1) tl hAllTl

structure ReconstructedFormation (histBefore : HistoryState) (d : ArenaDecl) where
  claim : FormationClaim
  deriv : LeanHypothetical.Derives (envOfDeclHistory histBefore.hist) d.levelParams.length
    (leanSeq [] (LeanHypothetical.eqJ d.type d.type (.sort .zero)))
  allCited : AllCitedInFacts claim.facts deriv
  factsReady : ∀ f ∈ claim.facts, WorldHypReady (pubCtx claim.bound) f
  boundType : binderCount d.type ≤ claim.bound

inductive ReconstructedMain (env : VEnv) (facts : List Kernel.Preterm) (bound : Nat) : ArenaDecl → Type where
  | value (d : ArenaDecl) (v : VExpr) (hv : d.value? = some v)
      (deriv : LeanHypothetical.Derives env d.levelParams.length
        (leanSeq [] (LeanHypothetical.eqJ v v d.type)))
      (allCited : AllCitedInFacts facts deriv)
      (boundVal : binderCount v ≤ bound)
      (boundType : binderCount d.type ≤ bound) : ReconstructedMain env facts bound d
  | axm (a : ArenaAxiom) (sortLevel : VLevel) (sortWF : sortLevel.WF a.levelParams.length)
      (deriv : LeanHypothetical.Derives env a.levelParams.length
        (leanSeq [] (LeanHypothetical.eqJ a.type a.type (.sort sortLevel))))
      (allCited : AllCitedInFacts facts deriv)
      (boundType : binderCount a.type ≤ bound) : ReconstructedMain env facts bound (.axm a)

structure ReconstructedEntry where
  stmt : PublicDeclStatement
  histBefore : HistoryState
  lets : List (ReconstructedLet histBefore stmt.decl.levelParams.length)
  formation? : Option (ReconstructedFormation histBefore stmt.decl)
  main : ReconstructedMain (envOfDeclHistory histBefore.hist) stmt.facts stmt.bound stmt.decl
  factsReady : ∀ f ∈ stmt.facts, WorldHypReady (pubCtx stmt.bound) f
  steps : Nat := 0

def ReconstructedMain.conclusion {env : VEnv} {facts : List Kernel.Preterm} {bound : Nat} :
    {d : ArenaDecl} → ReconstructedMain env facts bound d → Kernel.Preterm
  | _, .value d v _ _ _ _ _ => declValueConclusion d v
  | _, .axm a u _ _ _ _ => axiomFormation a u

def ReconstructedMain.axiomLevel? {env : VEnv} {facts : List Kernel.Preterm} {bound : Nat} :
    {d : ArenaDecl} → ReconstructedMain env facts bound d → Option (Lean.Name × VLevel)
  | _, .value _ _ _ _ _ _ _ => none
  | _, .axm a u _ _ _ _ => some (a.name, u)

def ReconstructedEntry.conclusion (entry : ReconstructedEntry) : Kernel.Preterm :=
  entry.main.conclusion

def ReconstructedEntry.axiomLevel? (entry : ReconstructedEntry) : Option (Lean.Name × VLevel) :=
  entry.main.axiomLevel?

private def isNonInduct : ArenaDecl → Bool
  | .induct _ => false
  | .quot _ => false
  | _ => true

/-- Hand each reconstructed declaration (`thm` formation+value, `def` value, or `axiom` formation)
to the consumer before reconstructing its successor, advancing the history through verified
inductive blocks (which emit zero MM0 theorems). Only the history and its well-formedness
proof persist. -/
def foldReconstructed {m : Type → Type} [Monad m] {σ : Type}
    (vOf : BlockMap) (decls : List ArenaDecl) (stmts : List PublicDeclStatement)
    (hbuild : buildDeclStatementsWithBlocks vOf decls = .ok stmts)
    (fuel : Nat) (stepBudget : Nat := defaultStepBudget)
    (initial : σ) (visit : σ → ReconstructedEntry → m σ) : m (Except BoundedDecline σ) :=
  let hintsMap := buildCoreHintsMap decls
  let rec go (h : HistoryState) (seen : List String) :
      (ds : List ArenaDecl) → (ss : List PublicDeclStatement) →
      buildDeclStatementsWithBlocksAux vOf h.hist seen ds = .ok ss →
      σ → m (Except BoundedDecline σ)
    | [], [], _, acc => pure (.ok acc)
    | [], _ :: _, hb, _ => by simp [buildDeclStatementsWithBlocksAux] at hb
    | d :: ds, [], hb, _ => by
        unfold buildDeclStatementsWithBlocksAux at hb
        cases hmk : mkPublicDeclStatementWithBlocks vOf h.hist d with
        | error _ => simp [hmk] at hb
        | ok stmt =>
          simp only [hmk] at hb
          cases hent : AdmittedEntry.ofDeclWithBlocks vOf d with
          | none => simp [hent] at hb
          | some entry =>
            simp only [hent] at hb
            split at hb
            · cases hb
            · split at hb
              · cases hb
              · split at hb
                · cases hb
                · cases hrest : buildDeclStatementsWithBlocksAux vOf (h.hist ++ [entry])
                      (stmt.allLabels ++ seen) ds <;> simp [hrest] at hb
    | d :: ds, s :: ss, hb, acc => by
        have hstep :
            ∃ entry : AdmittedEntry,
              AdmittedEntry.ofDeclWithBlocks vOf d = some entry ∧
              entry.names.Nodup ∧
              (∀ c ∈ entry.names, c ∉ h.hist.flatMap AdmittedEntry.names) ∧
              s.decl = d ∧
              (isNonInduct d = true →
                s.cited = citedDeclAdmitted h.hist d ∧
                s.facts = (citedDeclAdmitted h.hist d).flatMap AdmittedEntry.facts) ∧
              declBinderBase d ≤ s.bound ∧
              (∀ e ∈ s.cited, e.binderBound ≤ s.bound) ∧
              (∀ fc, s.formation? = some fc →
                fc.cited = citedDeclTypeAdmitted h.hist d ∧
                fc.facts = (citedDeclTypeAdmitted h.hist d).flatMap AdmittedEntry.facts ∧
                binderCount d.type ≤ fc.bound ∧
                (∀ e ∈ fc.cited, e.binderBound ≤ fc.bound)) ∧
              buildDeclStatementsWithBlocksAux vOf (h.hist ++ [entry])
                (s.allLabels ++ seen) ds = .ok ss := by
          unfold buildDeclStatementsWithBlocksAux at hb
          cases hmk : mkPublicDeclStatementWithBlocks vOf h.hist d with
          | error _ => simp [hmk] at hb
          | ok stmt =>
            simp only [hmk] at hb
            cases hent : AdmittedEntry.ofDeclWithBlocks vOf d with
            | none => simp [hent] at hb
            | some entry =>
              simp only [hent] at hb
              have hmkProps :
                  stmt.decl = d ∧
                  (isNonInduct d = true →
                    stmt.cited = citedDeclAdmitted h.hist d ∧
                    stmt.facts = (citedDeclAdmitted h.hist d).flatMap AdmittedEntry.facts) ∧
                  declBinderBase d ≤ stmt.bound ∧
                  (∀ e ∈ stmt.cited, e.binderBound ≤ stmt.bound) ∧
                  (∀ fc, stmt.formation? = some fc →
                    fc.cited = citedDeclTypeAdmitted h.hist d ∧
                    fc.facts = (citedDeclTypeAdmitted h.hist d).flatMap AdmittedEntry.facts ∧
                    binderCount d.type ≤ fc.bound ∧
                    (∀ e ∈ fc.cited, e.binderBound ≤ fc.bound)) := by
                unfold mkPublicDeclStatementWithBlocks at hmk
                cases d with
                | induct b =>
                  cases hv : vOf b.primaryName with
                  | none => simp [hv] at hmk
                  | some v =>
                    simp only [hv] at hmk
                    split at hmk
                    · cases hmk
                      exact ⟨rfl, (fun h => by cases h), Nat.le_refl _, (fun _ hm => by cases hm), (fun _ hfc => by cases hfc)⟩
                    · cases hmk
                | quot q =>
                  dsimp only at hmk
                  split at hmk
                  · cases hmk
                    exact ⟨rfl, (fun h => by cases h), Nat.le_refl _, (fun _ hm => by cases hm), (fun _ hfc => by cases hfc)⟩
                  · cases hmk
                | thm t =>
                  cases hl : mm0Label (ArenaDecl.thm t).name with
                  | error _ => simp [hl] at hmk
                  | ok lbl =>
                    simp only [hl, Except.ok.injEq] at hmk
                    subst stmt
                    refine ⟨rfl, (fun _ => ⟨rfl, rfl⟩), foldl_entry_max_ge _ _, fun _ he => foldl_entry_max_mem he, ?_⟩
                    intro fc hfc
                    simp only [Option.some.injEq] at hfc
                    subst fc
                    exact ⟨rfl, rfl, foldl_entry_max_ge _ _, fun _ he => foldl_entry_max_mem he⟩
                | defn dfn =>
                  cases hl : mm0Label (ArenaDecl.defn dfn).name with
                  | error _ => simp [hl] at hmk
                  | ok lbl =>
                    simp only [hl, Except.ok.injEq] at hmk
                    subst stmt
                    exact ⟨rfl, (fun _ => ⟨rfl, rfl⟩), foldl_entry_max_ge _ _, fun _ he => foldl_entry_max_mem he,
                      fun _ hfc => by cases hfc⟩
                | axm a =>
                  cases hl : mm0Label (ArenaDecl.axm a).name with
                  | error _ => simp [hl] at hmk
                  | ok lbl =>
                    simp only [hl, Except.ok.injEq] at hmk
                    subst stmt
                    exact ⟨rfl, (fun _ => ⟨rfl, rfl⟩), foldl_entry_max_ge _ _, fun _ he => foldl_entry_max_mem he,
                      fun _ hfc => by cases hfc⟩
              split at hb
              · cases hb
              · rename_i hdup
                split at hb
                · cases hb
                · rename_i hfresh
                  split at hb
                  · cases hb
                  · cases hrest : buildDeclStatementsWithBlocksAux vOf (h.hist ++ [entry])
                        (stmt.allLabels ++ seen) ds with
                    | error _ => simp [hrest] at hb
                    | ok rest =>
                      simp only [hrest, Except.ok.injEq, List.cons.injEq] at hb
                      obtain ⟨rfl, rfl⟩ := hb
                      have hndE : entry.names.Nodup :=
                        (hasDuplicateNames_false_iff_nodup entry.names).mp (Bool.eq_false_iff.mpr hdup)
                      have hfrE : ∀ c ∈ entry.names, c ∉ h.hist.flatMap AdmittedEntry.names := by
                        intro c hc hm
                        exact hfresh (List.any_eq_true.mpr ⟨c, hc, List.contains_iff_mem.mpr hm⟩)
                      exact ⟨entry, rfl, hndE, hfrE, hmkProps.1, hmkProps.2.1, hmkProps.2.2.1,
                        hmkProps.2.2.2.1, hmkProps.2.2.2.2, hrest⟩
        exact
          if hNotInd : isNonInduct d = true then
            let hletsOk := s.letClaims.all (fun lc => checkDeclWorldFacts h.hist lc.facts)
            let hformOk := match s.formation? with
              | some fc => checkDeclWorldFacts h.hist fc.facts
              | none => true
            if !(hletsOk && hformOk && checkDeclWorldFacts h.hist s.facts) then
              pure (.error (.err (.illTyped s!"unlicensed world hypothesis in '{s.label}'")))
            else
              match reconstructDeclBoundedWithSteps h.hist h.wf h.wellOrdered s.decl fuel stepBudget defaultMaxExprNodes hintsMap with
              | (.error err, _) => pure (.error err)
              | (.ok res, reconSteps) =>
                if hrefsOk : checkDeclDepRefsInHist h.hist s.decl = true then
                  have hdeq : s.decl = d := hstep.choose_spec.2.2.2.1
                  have hEntryOfDecl : AdmittedEntry.ofDeclWithBlocks vOf d = some (AdmittedEntry.ofDecl d) := by
                    cases d with
                    | induct _ => simp [isNonInduct] at hNotInd
                    | quot _ => simp [isNonInduct] at hNotInd
                    | thm _ | defn _ | axm _ => rfl
                  have hEntryEq : AdmittedEntry.ofDecl s.decl = hstep.choose :=
                    Option.some.inj ((by rw [hdeq]; exact hEntryOfDecl : AdmittedEntry.ofDeclWithBlocks vOf d = some (AdmittedEntry.ofDecl s.decl)).symm.trans hstep.choose_spec.1)
                  have hndE : (AdmittedEntry.ofDecl s.decl).names.Nodup :=
                    hEntryEq ▸ hstep.choose_spec.2.1
                  have hfrE : ∀ c ∈ (AdmittedEntry.ofDecl s.decl).names,
                      c ∉ h.hist.reverse.flatMap AdmittedEntry.names := by
                    intro c hc hm
                    obtain ⟨e, heRev, hce⟩ := List.mem_flatMap.mp hm
                    exact (hEntryEq ▸ hstep.choose_spec.2.2.1) c hc
                      (List.mem_flatMap.mpr ⟨e, List.mem_reverse.mp heRev, hce⟩)
                  have hCitedEq := (hstep.choose_spec.2.2.2.2.1 hNotInd).1
                  have hFactsEq := (hstep.choose_spec.2.2.2.2.1 hNotInd).2
                  have hBoundEq := hstep.choose_spec.2.2.2.2.2.1
                  have hCitedBound := hstep.choose_spec.2.2.2.2.2.2.1
                  have hFormSpec := hstep.choose_spec.2.2.2.2.2.2.2.1
                  have hRestEq := hstep.choose_spec.2.2.2.2.2.2.2.2
                  have hready : ∀ f ∈ s.facts, WorldHypReady (pubCtx s.bound) f := by
                    intro f hf
                    rw [hFactsEq] at hf
                    obtain ⟨e, hmem, hfMem⟩ := List.mem_flatMap.mp hf
                    have hmemC : e ∈ s.cited := by rw [hCitedEq]; exact hmem
                    exact admittedEntry_facts_worldHypReady (h.wf e (citedDeclAdmitted_mem hmem))
                      (hCitedBound e hmemC) f hfMem
                  let mkMainAndForm : ∀ (d₀ : ArenaDecl) (_ : d₀ = d)
                      (res₀ : CitedDeclDerivations h.hist d₀),
                      List (ReconstructedLet h d₀.levelParams.length) ×
                      Option (ReconstructedMain (envOfDeclHistory h.hist) s.facts s.bound d₀ ×
                        Option (ReconstructedFormation h d₀))
                    | .induct _, _, .induct _ => ([], none)
                    | .quot _, _, .quot _ => ([], none)
                    | .thm t, hd₀, .thm _ letDs dForm dVal =>
                      have hbd : max (binderCount t.value) (binderCount t.type) ≤ s.bound := by
                        have h' := hBoundEq; rw [← hd₀] at h'; exact h'
                      have hfacts₀ : s.facts =
                          (citedDeclAdmitted h.hist (.thm t)).flatMap AdmittedEntry.facts := by
                        rw [hd₀]; exact hFactsEq
                      have hallVal : AllCitedInFacts s.facts dVal.deriv := hfacts₀.symm ▸ dVal.cited
                      let lets := buildReconstructedLets h t.levelParams.length s.label 0
                        letDs.toLetDerivList letDs.allCited
                      let main := ReconstructedMain.value (.thm t) t.value rfl dVal.deriv hallVal
                        (Nat.le_trans (Nat.le_max_left _ _) hbd) (Nat.le_trans (Nat.le_max_right _ _) hbd)
                      let form? : Option (ReconstructedFormation h (.thm t)) :=
                        match hform : s.formation? with
                        | none => none
                        | some fc =>
                          have hfcProps := hFormSpec fc hform
                          have hffacts : fc.facts =
                              (citedDeclTypeAdmitted h.hist (.thm t)).flatMap AdmittedEntry.facts := by
                            rw [hd₀]; exact hfcProps.2.1
                          have hfready : ∀ f ∈ fc.facts, WorldHypReady (pubCtx fc.bound) f := by
                            intro f hf
                            rw [hfcProps.2.1] at hf
                            obtain ⟨e, hmem, hfMem⟩ := List.mem_flatMap.mp hf
                            have hmemC : e ∈ fc.cited := by rw [hfcProps.1]; exact hmem
                            exact admittedEntry_facts_worldHypReady (h.wf e (citedDeclTypeAdmitted_mem hmem))
                              (hfcProps.2.2.2 e hmemC) f hfMem
                          have hfbt : binderCount (ArenaDecl.thm t).type ≤ fc.bound := by
                            rw [hd₀]; exact hfcProps.2.2.1
                          have hfall : AllCitedInFacts fc.facts dForm.deriv := hffacts.symm ▸ dForm.cited
                          some ⟨fc, dForm.deriv, hfall, hfready, hfbt⟩
                      (lets, some (main, form?))
                    | .defn dfn, hd₀, .defn _ letDs _ _ dVal =>
                      have hbd : max (binderCount dfn.value) (binderCount dfn.type) ≤ s.bound := by
                        have h' := hBoundEq; rw [← hd₀] at h'; exact h'
                      have hfacts₀ : s.facts =
                          (citedDeclAdmitted h.hist (.defn dfn)).flatMap AdmittedEntry.facts := by
                        rw [hd₀]; exact hFactsEq
                      have hallVal : AllCitedInFacts s.facts dVal.deriv := hfacts₀.symm ▸ dVal.cited
                      let lets := buildReconstructedLets h dfn.levelParams.length s.label 0
                        letDs.toLetDerivList letDs.allCited
                      (lets,
                       some (.value (.defn dfn) dfn.value rfl dVal.deriv hallVal
                          (Nat.le_trans (Nat.le_max_left _ _) hbd) (Nat.le_trans (Nat.le_max_right _ _) hbd),
                        none))
                    | .axm a, hd₀, .axm _ letDs u huWF dForm =>
                      have hbt : binderCount a.type ≤ s.bound := by
                        have h' := hBoundEq; rw [← hd₀] at h'; exact h'
                      have hfacts₀ : s.facts =
                          (citedDeclAdmitted h.hist (.axm a)).flatMap AdmittedEntry.facts := by
                        rw [hd₀]; exact hFactsEq
                      have hallForm : AllCitedInFacts s.facts dForm.deriv := hfacts₀.symm ▸ dForm.cited
                      let lets := buildReconstructedLets h a.levelParams.length s.label 0
                        letDs.toLetDerivList letDs.allCited
                      (lets, some (.axm a u huWF dForm.deriv hallForm hbt, none))
                  let (letEntries, mainPair?) := mkMainAndForm s.decl hdeq res
                  let hnext : HistoryState :=
                    extendHistoryEntry h (AdmittedEntry.ofDecl s.decl)
                      (admittedEntryWF_ofDecl s.decl) hndE hfrE (checkDeclDepRefsInHist_sound hrefsOk)
                  let nextSeen : List String := s.allLabels ++ seen
                  have hrest : buildDeclStatementsWithBlocksAux vOf hnext.hist nextSeen ds = .ok ss := by
                    show buildDeclStatementsWithBlocksAux vOf (h.hist ++ [AdmittedEntry.ofDecl s.decl]) nextSeen ds = .ok ss
                    rw [hEntryEq]
                    exact hRestEq
                  match mainPair? with
                  | none => go hnext nextSeen ds ss hrest acc
                  | some (mainEntry, formEntry?) =>
                    visit acc ⟨s, h, letEntries, formEntry?, mainEntry, hready, reconSteps⟩ >>=
                      go hnext nextSeen ds ss hrest
                else
                  pure (.error (.err (.illTyped s!"declaration '{s.decl.name}' references undeclared constant")))
          else
            match hent : AdmittedEntry.ofDeclWithBlocks vOf d with
            | none => pure (.error (.err (.illTyped s!"unadmitted inductive block '{d.name}'")))
            | some entry =>
              if hclB : checkAdmittedEntryClosed entry = true then
                if hrefsB : entry.depRefs.all (fun c' =>
                    entry.names.contains c' || (h.hist.flatMap AdmittedEntry.names).contains c') = true then
                  have hEntryEq : entry = hstep.choose :=
                    Option.some.inj (hent.symm.trans hstep.choose_spec.1)
                  have hndE : entry.names.Nodup := hEntryEq ▸ hstep.choose_spec.2.1
                  have hfrE : ∀ c ∈ entry.names, c ∉ h.hist.reverse.flatMap AdmittedEntry.names := by
                    intro c hc hm
                    obtain ⟨e, heRev, hce⟩ := List.mem_flatMap.mp hm
                    exact (hEntryEq ▸ hstep.choose_spec.2.2.1) c hc
                      (List.mem_flatMap.mpr ⟨e, List.mem_reverse.mp heRev, hce⟩)
                  have hrefsE : ∀ c' ∈ entry.depRefs,
                      c' ∈ entry.names ∨ c' ∈ h.hist.reverse.flatMap AdmittedEntry.names := by
                    intro c' hc'
                    have hb' := (List.all_eq_true.mp hrefsB) c' hc'
                    rcases Bool.or_eq_true_iff.mp hb' with h1 | h2
                    · exact .inl (List.contains_iff_mem.mp h1)
                    · obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp h2)
                      exact .inr (List.mem_flatMap.mpr ⟨e, List.mem_reverse.mpr he, hce⟩)
                  let hnext : HistoryState :=
                    extendHistoryEntry h entry (checkAdmittedEntryClosed_sound hclB) hndE hfrE hrefsE
                  have hrest : buildDeclStatementsWithBlocksAux vOf hnext.hist (s.allLabels ++ seen) ds = .ok ss := by
                    show buildDeclStatementsWithBlocksAux vOf (h.hist ++ [entry]) (s.allLabels ++ seen) ds = .ok ss
                    rw [hEntryEq]
                    exact hstep.choose_spec.2.2.2.2.2.2.2.2
                  go hnext (s.allLabels ++ seen) ds ss hrest acc
                else
                  pure (.error (.err (.illTyped s!"inductive block '{d.name}' references undeclared constant")))
              else
                pure (.error (.err (.illTyped s!"inductive block '{d.name}' has non-closed constant or equation")))
  go emptyHistory [] decls stmts hbuild initial

def reconstructAllFromDecls (vOf : BlockMap) (decls : List ArenaDecl) (stmts : List PublicDeclStatement)
    (hbuild : buildDeclStatementsWithBlocks vOf decls = .ok stmts)
    (fuel : Nat) (stepBudget : Nat := defaultStepBudget) :
    Except BoundedDecline (List ReconstructedEntry) :=
  (foldReconstructed (m := Id) vOf decls stmts hbuild fuel stepBudget [] fun acc e => e :: acc).map List.reverse

/-- DAG-native `letE` typing-obligation compiler (`DAGEmitter.compileViaDAGInScope`),
compiling directly into a topologically sorted, dummy-compacted `WitnessDAG`. -/
def compileLetDAG {h : HistoryState} {U : Nat} (l : ReconstructedLet h U) : CompiledDAG :=
  compileViaDAGInScope l.factsReadyH
    l.claim.obligation.ctxClosed l.claim.obligation.valClosed
    l.claim.obligation.valClosed l.claim.obligation.typeClosed
    l.boundOk l.deriv l.allCited

/-- DAG-native formation compiler (`d.type : Prop`) via `DAGEmitter.compileViaDAG`. -/
def compileFormationDAG {h : HistoryState} {d : ArenaDecl} (f : ReconstructedFormation h d) :
    CompiledDAG :=
  compileViaDAG f.factsReady
    d.typeClosed d.typeClosed (by simp [VExpr.ClosedN])
    f.boundType f.boundType (Nat.zero_le _)
    f.deriv f.allCited

/-- DAG-native primary declaration compiler (`v : T` or `T : Sort ℓ`) via `DAGEmitter.compileViaDAG`. -/
def compileMainDAG {env : VEnv} {facts : List Kernel.Preterm} {bound : Nat}
    (hready : ∀ f ∈ facts, WorldHypReady (pubCtx bound) f) :
    {d : ArenaDecl} → ReconstructedMain env facts bound d → CompiledDAG
  | _, .value d v hv deriv allCited hbv hbt =>
    let hcl := d.valueClosed_of_some v hv
    compileViaDAG hready hcl hcl d.typeClosed hbv hbv hbt deriv allCited
  | _, .axm a u _ deriv allCited hbt =>
    compileViaDAG hready a.typeClosed a.typeClosed
      (show (VExpr.sort u).ClosedN 0 from trivial) hbt hbt (Nat.zero_le _) deriv allCited

def compileEntryDAG (entry : ReconstructedEntry) : CompiledDAG :=
  compileMainDAG entry.factsReady entry.main

/-- The scoped `letE` typing-obligation witness and extra dummy variable count (unfolded for text MM1). -/
def compileLet {h : HistoryState} {U : Nat} (l : ReconstructedLet h U) :
    Kernel.ProofWitness × Nat :=
  let c := compileLetDAG l
  (c.dag.unfold c.root, c.numDummies)

/-- The formation witness (`d.type : Prop`) and extra dummy variable count (unfolded for text MM1). -/
def compileFormation {h : HistoryState} {d : ArenaDecl} (f : ReconstructedFormation h d) :
    Kernel.ProofWitness × Nat :=
  let c := compileFormationDAG f
  (c.dag.unfold c.root, c.numDummies)

/-- The primary declaration witness (`v : T` for `thm`/`def`, `T : Sort ℓ` for `axiom`) and
extra dummy variable count (unfolded for text MM1). -/
def compileMain {env : VEnv} {facts : List Kernel.Preterm} {bound : Nat}
    (hready : ∀ f ∈ facts, WorldHypReady (pubCtx bound) f)
    {d : ArenaDecl} (m : ReconstructedMain env facts bound d) : Kernel.ProofWitness × Nat :=
  let c := compileMainDAG hready m
  (c.dag.unfold c.root, c.numDummies)

def compileEntry (entry : ReconstructedEntry) : Kernel.ProofWitness × Nat :=
  compileMain entry.factsReady entry.main

private def checkCompiledWitness (sig : Kernel.TermSignature) (env : Kernel.TheoremSignature)
    (label : String) (bound : Nat) (facts : List Kernel.Preterm) (conclusion : Kernel.Preterm)
    (pf : Kernel.ProofWitness) (numDummies : Nat) : Except String (List String) := do
  let proofCtx := pubCtx (bound + numDummies)
  unless Kernel.ProofWitness.check sig (fun _ => none) env proofCtx facts pf conclusion do
    throw s!"ProofWitness.check failed on '{label}' (total compiler invariant violated)"
  let used := pf.theoremReferences.eraseDups
  let mut names : Array String := #[]
  for i in used do
    let some nm := allRuleNames[i]? | throw s!"unexpected primitive index {i}"
    names := names.push nm
  let reduced := Kernel.ProofWitness.restrictedTheorems (fun i => used.contains i) env
  unless Kernel.ProofWitness.check sig (fun _ => none) reduced proofCtx facts pf conclusion do
    throw s!"'{label}' depends on an unreported rule"
  return names.toList

/-- Compile every reconstructed `LeanHypothetical.Derives` (`thm` formation+value or `def` value)
via the proved-total `LeanToMM0TMap.compileViaTMapDummies` and cross-check every witness
against `(sig, env)`. Any failure here is strictly a `PRODUCER-ERROR` (exit 3), never `REJECT`. -/
def compileAll (sig : Kernel.TermSignature) (env : Kernel.TheoremSignature)
    (entries : List ReconstructedEntry) : Except String (List CompiledDecl) := do
  let mut out : Array CompiledDecl := #[]
  for entry in entries do
    let s := entry.stmt
    let mut letsCompiled : Array CompiledLet := #[]
    for l in entry.lets do
      let (letPf, letDummies) := compileLet l
      let letRules ← checkCompiledWitness sig env l.claim.label l.claim.bound
        l.claim.facts l.claim.conclusion letPf letDummies
      letsCompiled := letsCompiled.push {
        claim := l.claim
        proof := letPf
        numDummies := letDummies
        steps := proofStepCount letPf
        usedRules := letRules
      }
    let formCompiled? ← match entry.formation? with
      | some f =>
        let (formPf, formDummies) := compileFormation f
        let formRules ← checkCompiledWitness sig env f.claim.label f.claim.bound
          f.claim.facts f.claim.conclusion formPf formDummies
        pure (some {
          claim := f.claim
          proof := formPf
          numDummies := formDummies
          steps := proofStepCount formPf
          usedRules := formRules
        })
      | none => pure none
    let (pf, numDummies) := compileEntry entry
    let concl := entry.conclusion
    let valRules ← checkCompiledWitness sig env s.label s.bound
      s.facts concl pf numDummies
    out := out.push {
      stmt := s
      conclusion := concl
      axiomLevel? := entry.axiomLevel?
      lets := letsCompiled.toList
      formation? := formCompiled?
      proof := pf
      numDummies := numDummies
      steps := proofStepCount pf
      usedRules := valRules
    }
  return out.toList

def renderMM1Document (importFile : String) (compiled : List CompiledDecl) :
    Except String String := do
  let mut result := s!"import \"{importFile}\";\n"
  for c in compiled do
    for lc in c.lets do
      let letTxt ← renderAlphaTheoremText lc.claim.label lc.claim.bound
        lc.numDummies lc.claim.facts lc.claim.conclusion lc.proof
      result := result ++ "\n" ++ letTxt
    if let some fc := c.formation? then
      let formTxt ← renderAlphaTheoremText fc.claim.label fc.claim.bound
        fc.numDummies fc.claim.facts fc.claim.conclusion fc.proof
      result := result ++ "\n" ++ formTxt
    let valTxt ← renderAlphaTheoremText c.stmt.label c.stmt.bound
      c.numDummies c.stmt.facts c.conclusion c.proof
    result := result ++ "\n" ++ valTxt
  return result

/-- Filter `statements` into public theorem declarations, allowing local theorems (`0x0E`)
while enforcing the fixed-library citation policy (`ProofEncoding.withinAllowed`):
local and public theorems may cite base axioms and earlier local theorems only, never
earlier public theorems, and no local sort/term/def/axiom or post-library axiom is permitted. -/
private def extractPublicTheoremDecls (rules : List Kernel.TheoremDecl)
    (statements : List Decode.DecodedStatement) : Except String (Array Kernel.TheoremDecl) := do
  let rulesArr := rules.toArray
  let mut thmDecls : Array Kernel.TheoremDecl := #[]
  let mut allowed : Array Bool := #[]
  let mut seenPost : Bool := false
  let mut r := 0
  for st in statements do
    if st.isLocal then
      match st.statement.kind with
      | .theoremDecl =>
        seenPost := true
        unless st.statement.proof.all (ProofEncoding.withinAllowed allowed) do
          throw "local theorem cites disallowed earlier theorem"
        allowed := allowed.push true
        r := r + 1
      | _ => throw "unexpected local declaration"
    else
      match st.statement.kind with
      | .axiomDecl =>
        if seenPost then throw "unexpected post-library axiom declaration"
        allowed := allowed.push true
        r := r + 1
      | .theoremDecl =>
        seenPost := true
        unless st.statement.proof.all (ProofEncoding.withinAllowed allowed) do
          throw "public theorem cites disallowed earlier public theorem"
        let some td := rulesArr[r]? | throw "missing theorem decl"
        thmDecls := thmDecls.push td
        allowed := allowed.push false
        r := r + 1
      | _ =>
        if seenPost then throw "unexpected post-library declaration"
  return thmDecls

/-- Re-read world hypotheses from the binary and check conclusions and admission licenses
(`has` and `equation`) against strictly preceding declarations in the input.
- `.thm`: expects 2 public theorems (`declFormation` then `declValueConclusion`).
- `.defn`: expects 1 public theorem (`declValueConclusion`).
- `.axm a`: expects 1 public theorem matching `matchAxiomFormation? a td.conclusion`
  (exact `a.type` + `univ ℓ` with `ℓ.WF k`, never inferring `ℓ`) and returns the matched
  `(a.name, ℓ)` table. -/
def checkLicensesWithLevels (vOf : BlockMap) (rules : List Kernel.TheoremDecl)
    (statements : List Decode.DecodedStatement)
    (decls : List ArenaDecl) : Except String (List (Lean.Name × VLevel)) := do
  let thmDecls ← extractPublicTheoremDecls rules statements
  let expectedCount := decls.foldl (fun acc d =>
    acc + d.letObligations.length +
      match d with
      | .thm _ => 2
      | .defn _ => 1
      | .axm _ => 1
      | .induct _ => 0
      | .quot _ => 0) 0
  unless thmDecls.size == expectedCount do
    throw s!"theorem count mismatch (binary={thmDecls.size}, expected={expectedCount} for {decls.length} declarations)"
  let mut hist : List AdmittedEntry := []
  let mut axLevels : Array (Lean.Name × VLevel) := #[]
  let mut idx := 0
  for d in decls, i in [:decls.length] do
    for ob in d.letObligations, j in [:d.letObligations.length] do
      let some tdLet := thmDecls[idx]? | throw s!"missing let obligation #{j} for declaration #{i} ('{d.name}')"
      idx := idx + 1
      let letH := letFactsBound (citedLetAdmitted hist ob)
      unless tdLet.conclusion == letClaimConclusion d.levelParams.length letH ob do
        throw s!"let obligation #{j} conclusion of declaration #{i} ('{d.name}') disagrees with exported scoped let statement"
      unless checkDeclWorldFacts hist tdLet.hypotheses do
        throw s!"let obligation #{j} of declaration #{i} ('{d.name}') has unlicensed world hypothesis (failed checkDeclWorldFacts / reflect_constant_apart / reflect_equation_apart license check)"
    match d with
    | .induct b =>
      let some v := vOf b.primaryName
        | throw s!"unadmitted inductive block '{b.primaryName}' at declaration #{i}"
      unless exportMatchesVInduct b v do
        throw s!"exported inductive block '{b.primaryName}' disagrees with recomputed Block.blockInfos"
      hist := hist ++ [AdmittedEntry.ofVInduct v]
    | .quot q =>
      unless exportMatchesQuot q do
        throw s!"exported quotient declaration at #{i} disagrees with canonical Spec.quotInfos"
      hist := hist ++ [AdmittedEntry.ofQuot]
    | .thm t =>
      let some tdForm := thmDecls[idx]? | throw s!"missing formation theorem for declaration #{i} ('{d.name}')"
      idx := idx + 1
      let some tdVal := thmDecls[idx]? | throw s!"missing value theorem for declaration #{i} ('{d.name}')"
      idx := idx + 1
      unless tdForm.conclusion == declFormation d do
        throw s!"formation conclusion of declaration #{i} ('{d.name}') disagrees with exported Prop-formation statement"
      unless checkDeclWorldFacts hist tdForm.hypotheses do
        throw s!"formation of declaration #{i} ('{d.name}') has unlicensed world hypothesis (failed checkDeclWorldFacts / reflect_constant_apart / reflect_equation_apart license check)"
      unless tdVal.conclusion == declValueConclusion (.thm t) t.value do
        throw s!"conclusion of declaration #{i} ('{d.name}') disagrees with exported statement"
      unless checkDeclWorldFacts hist tdVal.hypotheses do
        throw s!"declaration #{i} ('{d.name}') has unlicensed world hypothesis (failed checkDeclWorldFacts / reflect_constant_apart / reflect_equation_apart license check)"
      hist := hist ++ [AdmittedEntry.ofDecl (.thm t)]
    | .defn dfn =>
      let some tdVal := thmDecls[idx]? | throw s!"missing value theorem for declaration #{i} ('{d.name}')"
      idx := idx + 1
      unless tdVal.conclusion == declValueConclusion (.defn dfn) dfn.value do
        throw s!"conclusion of declaration #{i} ('{d.name}') disagrees with exported statement"
      unless checkDeclWorldFacts hist tdVal.hypotheses do
        throw s!"declaration #{i} ('{d.name}') has unlicensed world hypothesis (failed checkDeclWorldFacts / reflect_constant_apart / reflect_equation_apart license check)"
      hist := hist ++ [AdmittedEntry.ofDecl (.defn dfn)]
    | .axm a =>
      let some tdForm := thmDecls[idx]? | throw s!"missing axiom formation theorem for declaration #{i} ('{a.name}')"
      idx := idx + 1
      let some ℓ := matchAxiomFormation? a tdForm.conclusion
        | throw s!"axiom formation conclusion of declaration #{i} ('{a.name}') does not match 'T ≡ T : Sort ℓ' with well-scoped level"
      unless checkDeclWorldFacts hist tdForm.hypotheses do
        throw s!"axiom declaration #{i} ('{a.name}') has unlicensed world hypothesis (failed checkDeclWorldFacts / reflect_constant_apart / reflect_equation_apart license check)"
      axLevels := axLevels.push (a.name, ℓ)
      hist := hist ++ [AdmittedEntry.ofDecl (.axm a)]
  return axLevels.toList

def checkLicenses (vOf : BlockMap) (rules : List Kernel.TheoremDecl) (statements : List Decode.DecodedStatement)
    (decls : List ArenaDecl) : Except String Unit := do
  let _ ← checkLicensesWithLevels vOf rules statements decls
  return ()

/-- Independent license and statement checker for `proj.mm0`, `natlit.mm0`, `strlit.mm0`, and `natops.mm0`
declarations (`has`, `equation`, `structInfo`, `structEtaInfo`, plus `natInduct` in compact modes
and `wconj`-bundled leaves in `strlit.mm0`/`natops.mm0`, licensed exclusively via
`ProjStatement.checkProjDeclWorldFactsWith`), covering ordinary, mutual, and nested inductives. -/
def checkProjLicensesWithLevels (mode : LitMode) (dOf : SpecBlockMap) (rules : List Kernel.TheoremDecl)
    (statements : List Decode.DecodedStatement)
    (decls : List (ArenaProjDeclM mode)) : Except String (List (Lean.Name × VLevel)) := do
  let thmDecls ← extractPublicTheoremDecls rules statements
  let expectedCount := decls.foldl (fun acc d =>
    acc + d.letObligations.length +
      match d with
      | .thm _ => 2
      | .defn _ => 1
      | .axm _ => 1
      | .induct _ => 0
      | .quot _ => 0) 0
  unless thmDecls.size == expectedCount do
    throw s!"theorem count mismatch (binary={thmDecls.size}, expected={expectedCount} for {decls.length} declarations)"
  let mut hist : List ProjAdmittedEntry := []
  let mut axLevels : Array (Lean.Name × VLevel) := #[]
  let mut idx := 0
  for d in decls, i in [:decls.length] do
    for ob in d.letObligations, j in [:d.letObligations.length] do
      let some tdLet := thmDecls[idx]? | throw s!"missing let obligation #{j} for declaration #{i} ('{d.name}')"
      idx := idx + 1
      let letH := projLetFactsBound (citedProjLetAdmittedWith hist ob)
      let some expLet := projLetClaimConclusionWith d.levelParams.length letH ob
        | throw s!"unsupported let obligation #{j} in declaration #{i} ('{d.name}')"
      unless tdLet.conclusion == expLet do
        throw s!"let obligation #{j} conclusion of declaration #{i} ('{d.name}') disagrees with exported scoped let statement"
      unless checkProjDeclWorldFactsWith mode hist tdLet.hypotheses do
        throw s!"let obligation #{j} of declaration #{i} ('{d.name}') has unlicensed world hypothesis (failed checkProjDeclWorldFactsWith)"
    match d with
    | .induct b =>
      let some decl := dOf b.primaryName
        | throw s!"unadmitted inductive block '{b.primaryName}' at declaration #{i}"
      unless exportMatchesSpecInduct b decl do
        throw (specExportMismatchReason b decl)
      let some entry := projAdmittedEntryOfDeclWithSpec (mode := mode) dOf (.induct b)
        | throw s!"failed to admit inductive entry '{b.primaryName}'"
      hist := hist ++ [entry]
    | .quot q =>
      unless exportMatchesQuot q do
        throw s!"exported quotient declaration at #{i} disagrees with canonical Spec.quotInfos"
      let some entry := projAdmittedEntryOfDeclWithSpec (mode := mode) dOf (.quot q)
        | throw "failed to admit quotient entry"
      hist := hist ++ [entry]
    | .thm t =>
      let some tdForm := thmDecls[idx]? | throw s!"missing formation theorem for declaration #{i} ('{d.name}')"
      idx := idx + 1
      let some tdVal := thmDecls[idx]? | throw s!"missing value theorem for declaration #{i} ('{d.name}')"
      idx := idx + 1
      let some expForm := projJudgmentApartWith mode t.levelParams.length t.type t.type (.sort .zero)
        | throw s!"unsupported theorem type in '{t.name}'"
      let some expVal := projJudgmentApartWith mode t.levelParams.length t.value t.value t.type
        | throw s!"unsupported theorem value in '{t.name}'"
      unless tdForm.conclusion == expForm do
        throw s!"formation conclusion of declaration #{i} ('{d.name}') disagrees with exported Prop-formation statement"
      unless checkProjDeclWorldFactsWith mode hist tdForm.hypotheses do
        throw s!"formation of declaration #{i} ('{d.name}') has unlicensed world hypothesis (failed checkProjDeclWorldFactsWith)"
      unless tdVal.conclusion == expVal do
        throw s!"conclusion of declaration #{i} ('{d.name}') disagrees with exported statement"
      unless checkProjDeclWorldFactsWith mode hist tdVal.hypotheses do
        throw s!"declaration #{i} ('{d.name}') has unlicensed world hypothesis (failed checkProjDeclWorldFactsWith)"
      let some entry := projAdmittedEntryOfDeclWithSpec dOf (.thm t)
        | throw s!"failed to admit theorem entry '{t.name}'"
      hist := hist ++ [entry]
    | .defn dfn =>
      let some tdVal := thmDecls[idx]? | throw s!"missing value theorem for declaration #{i} ('{d.name}')"
      idx := idx + 1
      let some expVal := projJudgmentApartWith mode dfn.levelParams.length dfn.value dfn.value dfn.type
        | throw s!"unsupported definition value in '{dfn.name}'"
      unless tdVal.conclusion == expVal do
        throw s!"conclusion of declaration #{i} ('{d.name}') disagrees with exported statement"
      unless checkProjDeclWorldFactsWith mode hist tdVal.hypotheses do
        throw s!"declaration #{i} ('{d.name}') has unlicensed world hypothesis (failed checkProjDeclWorldFactsWith)"
      let some entry := projAdmittedEntryOfDeclWithSpec dOf (.defn dfn)
        | throw s!"failed to admit definition entry '{dfn.name}'"
      hist := hist ++ [entry]
    | .axm a =>
      let some tdForm := thmDecls[idx]? | throw s!"missing axiom formation theorem for declaration #{i} ('{a.name}')"
      idx := idx + 1
      let some ℓ := matchProjAxiomFormationWith? a tdForm.conclusion
        | throw s!"axiom formation conclusion of declaration #{i} ('{a.name}') does not match 'T ≡ T : Sort ℓ' with well-scoped level"
      unless checkProjDeclWorldFactsWith mode hist tdForm.hypotheses do
        throw s!"axiom declaration #{i} ('{a.name}') has unlicensed world hypothesis (failed checkProjDeclWorldFactsWith)"
      axLevels := axLevels.push (a.name, ℓ)
      let some entry := projAdmittedEntryOfDeclWithSpec dOf (.axm a)
        | throw s!"failed to admit axiom entry '{a.name}'"
      hist := hist ++ [entry]
  return axLevels.toList

private inductive ReplayDecoded where
  | core (exp : DecodedExport)
  | proj (mode : LitMode) (exp : DecodedProjExportM mode)

/-- A producer may commit to `proj.mm0`, `natlit.mm0`, `strlit.mm0`, or `natops.mm0` before reading any declarations.
Select the reader before checking licenses and never retry a failed proof in another theory. -/
private def replaySource (bytes : ByteArray) (baseKind : BaseKind)
    (useProj : Bool := false) (useNatLit : Bool := false) (useStrLit : Bool := false)
    (useNatOps : Bool := false) (maxStrLen : Nat := maxStrLitLen) : DecodeOutcome ReplayDecoded :=
  if useNatOps then
    if baseKind == .natops then
      (decodeProjBytesWith (.compact maxNatLitInputDigits maxStrLen) bytes).map
        (.proj (.compact maxNatLitInputDigits maxStrLen))
    else .rejected "expected the natops library"
  else if useStrLit then
    if baseKind == .strlit then
      (decodeProjBytesWith (.compact maxNatLitInputDigits maxStrLen) bytes).map
        (.proj (.compact maxNatLitInputDigits maxStrLen))
    else .rejected "expected the strlit library"
  else if useNatLit then
    if baseKind == .natlit then
      (decodeProjBytesWith (.compactNat maxNatLitInputDigits) bytes).map
        (.proj (.compactNat maxNatLitInputDigits))
    else .rejected "expected the natlit library"
  else if baseKind == .natops then
    (decodeProjBytesWith (.compact maxNatLitInputDigits maxStrLen) bytes).map
      (.proj (.compact maxNatLitInputDigits maxStrLen))
  else if baseKind == .strlit then
    (decodeProjBytesWith (.compact maxNatLitInputDigits maxStrLen) bytes).map
      (.proj (.compact maxNatLitInputDigits maxStrLen))
  else if baseKind == .natlit then
    (decodeProjBytesWith (.compactNat maxNatLitInputDigits) bytes).map
      (.proj (.compactNat maxNatLitInputDigits))
  else if useProj then
    if baseKind == .proj then
      (decodeProjBytes bytes).map (.proj (.unary natLitUnaryBound))
    else .rejected "expected the projection library"
  else
    match decodeBytes bytes with
    | .ok exp => .ok (.core exp)
    | .rejected reason => .rejected reason
    | .declined reason =>
      if baseKind == .proj then
        (decodeProjBytes bytes).map (.proj (.unary natLitUnaryBound))
      else .declined reason

/-- Verify that every public theorem's binder-apart world hypotheses in `binary`
are licensed against the strictly preceding admitted declarations in `inputPath`. -/
def checkBinaryLicenses (binaryPath inputPath : System.FilePath)
    (useProj : Bool := false) (useNatLit : Bool := false) (useStrLit : Bool := false)
    (useNatOps : Bool := false) (maxStrLen : Nat := maxStrLitLen) : IO UInt32 := do
  let (tables, statements) ← match ← readCheckedMMB binaryPath with
    | .ok v => pure v
    | .error e => IO.eprintln s!"REJECT: {e}"; return 1
  let (sig, rules) ← match readExtendedTheory tables with
    | .ok v => pure v
    | .error e => IO.eprintln s!"REJECT: {e}"; return 1
  let baseKind := detectBaseKind tables
  match baseKind with
  | .natops =>
    unless rules.length ≥ natOpsRuleNames.size do
      IO.eprintln "REJECT: binary has fewer rules than core+alpha+proj+natlit+conj+strlit+natops base"
      return 1
    for i in [:natOpsSymbolNames.size] do
      unless decide (sig i = leanNatOpsTheory.termSignature i) do
        IO.eprintln s!"REJECT: binary base term #{i} does not match NatOpsSpecTables.leanNatOpsTheory"
        return 1
    for i in [:natOpsRuleNames.size] do
      unless decide (rules[i]? = leanNatOpsTheory.theoremSignature i) do
        IO.eprintln s!"REJECT: binary base axiom #{i} does not match NatOpsSpecTables.leanNatOpsTheory"
        return 1
  | .strlit =>
    unless rules.length ≥ strLitRuleNames.size do
      IO.eprintln "REJECT: binary has fewer rules than core+alpha+proj+natlit+conj+strlit base"
      return 1
    for i in [:strLitSymbolNames.size] do
      unless decide (sig i = leanStrLitTheory.termSignature i) do
        IO.eprintln s!"REJECT: binary base term #{i} does not match StrLitSpecTables.leanStrLitTheory"
        return 1
    for i in [:strLitRuleNames.size] do
      unless decide (rules[i]? = leanStrLitTheory.theoremSignature i) do
        IO.eprintln s!"REJECT: binary base axiom #{i} does not match StrLitSpecTables.leanStrLitTheory"
        return 1
  | .natlit =>
    unless rules.length ≥ natLitRuleNames.size do
      IO.eprintln "REJECT: binary has fewer rules than core+alpha+proj+natlit base"
      return 1
    for i in [:natLitSymbolNames.size] do
      unless decide (sig i = leanNatLitTheory.termSignature i) do
        IO.eprintln s!"REJECT: binary base term #{i} does not match NatLitSpecTables.leanNatLitTheory"
        return 1
    for i in [:natLitRuleNames.size] do
      unless decide (rules[i]? = leanNatLitTheory.theoremSignature i) do
        IO.eprintln s!"REJECT: binary base axiom #{i} does not match NatLitSpecTables.leanNatLitTheory"
        return 1
  | .proj =>
    unless rules.length ≥ projRuleNames.size do
      IO.eprintln "REJECT: binary has fewer rules than core+alpha+proj base"
      return 1
    for i in [:projSymbolNames.size] do
      unless decide (sig i = leanProjTheory.termSignature i) do
        IO.eprintln s!"REJECT: binary base term #{i} does not match ProjSpecTables.leanProjTheory"
        return 1
    for i in [:projRuleNames.size] do
      unless decide (rules[i]? = leanProjTheory.theoremSignature i) do
        IO.eprintln s!"REJECT: binary base axiom #{i} does not match ProjSpecTables.leanProjTheory"
        return 1
  | .alpha =>
    let baseCount := allRuleNames.size
    unless rules.length ≥ baseCount do
      IO.eprintln "REJECT: binary has fewer rules than core+alpha base"
      return 1
    unless (rules.drop Rule.names.size).take AlphaRule.names.size == alphaRuleDecls do
      IO.eprintln "REJECT: binary alpha axioms do not match AlphaSoundness.alphaRuleDecls"
      return 1
  let bytes ← IO.FS.readBinFile inputPath
  match replaySource bytes baseKind useProj useNatLit useStrLit useNatOps maxStrLen with
  | .ok (.core exp) =>
    let blocks ← match admitInductBlocks5a exp.decls with
      | .ok bs => pure bs
      | .error (.declined r) => IO.eprintln s!"DECLINE: {r}"; return 2
      | .error (.rejected r) => IO.eprintln s!"REJECT: {r}"; return 1
    let vOf := blockMapOfList blocks
    if let .error e := checkLicenses vOf rules statements exp.decls then
      IO.eprintln s!"REJECT: {e}"; return 1
    IO.println s!"ACCEPT: LICENSE OK: all {exp.decls.length} declarations verified against admitted history via checkDeclWorldFacts (reflect_constant_apart / reflect_equation_apart)"
    return 0
  | .rejected r => IO.eprintln s!"REJECT: {r}"; return 1
  | .declined r => IO.eprintln s!"DECLINE: {r}"; return 2
  | .ok (.proj mode pexp) =>
    let blocks ← match admitProjInductBlocksSpec pexp.decls with
      | .ok bs => pure bs
      | .error (.declined r2) => IO.eprintln s!"DECLINE: {r2}"; return 2
      | .error (.rejected r2) => IO.eprintln s!"REJECT: {r2}"; return 1
    let dOf := specBlockMapOfList blocks
    if let .error e := checkProjLicensesWithLevels mode dOf rules statements pexp.decls then
      IO.eprintln s!"REJECT: {e}"; return 1
    let kindTag :=
      if mode.supportsWConj then "has / equation / structInfo / structEtaInfo / natInduct / wconj"
      else if mode.allowsCompactNat then "has / equation / structInfo / structEtaInfo / natInduct"
      else "has / equation / structInfo / structEtaInfo"
    IO.println s!"ACCEPT: LICENSE OK: all {pexp.decls.length} declarations verified against admitted history via checkProjDeclWorldFactsWith ({kindTag})"
    return 0

private def checkStatementsBoundLimit (stmts : List PublicDeclStatement) : Except String Unit := do
  for s in stmts do
    match s.claim with
    | .inductBlock _ _ | .quotBlock _ => pure ()
    | _ =>
      for lc in s.letClaims do
        if lc.bound > ProofEncoding.maxBoundVars then
          throw s!"{lc.label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {lc.bound} needed"
      if let some fc := s.formation? then
        if fc.bound > ProofEncoding.maxBoundVars then
          throw s!"{fc.label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {fc.bound} needed"
      if s.bound > ProofEncoding.maxBoundVars then
        throw s!"{s.label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {s.bound} needed"

private def checkCompiledBoundLimit (compiled : List CompiledDecl) : Except String Unit := do
  for c in compiled do
    for lc in c.lets do
      let total := lc.claim.bound + lc.numDummies
      if total > ProofEncoding.maxBoundVars then
        throw s!"{lc.claim.label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {total} needed"
    if let some fc := c.formation? then
      let total := fc.claim.bound + fc.numDummies
      if total > ProofEncoding.maxBoundVars then
        throw s!"{fc.claim.label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {total} needed"
    let total := c.stmt.bound + c.numDummies
    if total > ProofEncoding.maxBoundVars then
      throw s!"{c.stmt.label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {total} needed"

private def formatBudgetDecline (fuel stepBudget : Nat) (msg : String) : String :=
  if (msg.splitOn "step limit reached").length > 1 then
    s!"{msg} (limit={stepBudget} steps; raise with --budget <N>)"
  else if (msg.splitOn "search depth exhausted").length > 1 || (msg.splitOn "fuel exhausted").length > 1 then
    s!"{msg} (limit={fuel}; raise with --fuel <N>)"
  else
    msg

def runProve (basePath inputPath outputPath : System.FilePath) (fuel : Nat)
    (stepBudget : Nat := defaultStepBudget) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile inputPath
  let exp ← match decodeBytes bytes with
    | .ok e => pure e
    | .declined r => IO.eprintln s!"DECLINE: {r}"; return 2
    | .rejected r => IO.eprintln s!"REJECT: {r}"; return 1
  let blocks ← match admitInductBlocks5a exp.decls with
    | .ok bs => pure bs
    | .error (.declined r) => IO.eprintln s!"DECLINE: {r}"; return 2
    | .error (.rejected r) => IO.eprintln s!"REJECT: {r}"; return 1
  let vOf := blockMapOfList blocks
  let ⟨stmts, hstmts⟩ ← match buildDeclStatementsWithBlocksProof vOf exp.decls with
    | .ok s => pure s
    | .error (.declined e) => IO.eprintln s!"DECLINE: {e}"; return 2
    | .error (.rejected e) => IO.eprintln s!"REJECT: {e}"; return 1
  if let .error reason := checkStatementsBoundLimit stmts then
    IO.eprintln s!"DECLINE: {reason}"; return 2
  let (tables, _) ← match ← readCheckedMMB basePath with
    | .ok v => pure v
    | .error e => IO.eprintln s!"PRODUCER-ERROR: base MMB invalid: {e}"; return 3
  let (sig, rules) ← match readExtendedTheory tables with
    | .ok v => pure v
    | .error e => IO.eprintln s!"PRODUCER-ERROR: base theory invalid: {e}"; return 3
  match checkBaseInventory tables sig rules with
  | .ok () => pure ()
  | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
  let env : Kernel.TheoremSignature := fun i => rules[i]?
  let entries ← match reconstructAllFromDecls vOf exp.decls stmts hstmts fuel stepBudget with
    | .ok es => pure es
    | .error d => IO.eprintln s!"DECLINE: {formatBudgetDecline fuel stepBudget d.toString}"; return 2
  let compiled ← match compileAll sig env entries with
    | .ok cs => pure cs
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
  if let .error reason := checkCompiledBoundLimit compiled then
    IO.eprintln s!"DECLINE: {reason}"; return 2
  let mm1Text ← match renderMM1Document "alpha.mm0" compiled with
    | .ok t => pure t
    | .error e => IO.eprintln s!"PRODUCER-ERROR: MM1 renderer failed: {e}"; return 3
  IO.FS.writeFile outputPath mm1Text
  let mut totalThms := 0
  for c in compiled do
    for lc in c.lets do
      IO.println s!"{lc.claim.label}  checked: hypotheses={lc.claim.facts.length} dummies={lc.numDummies} steps={lc.steps} rules={String.intercalate "," lc.usedRules}"
      totalThms := totalThms + 1
    if let some fc := c.formation? then
      IO.println s!"{fc.claim.label}  checked: hypotheses={fc.claim.facts.length} dummies={fc.numDummies} steps={fc.steps} rules={String.intercalate "," fc.usedRules}"
      totalThms := totalThms + 1
    IO.println s!"{c.stmt.label}  checked: hypotheses={c.stmt.facts.length} dummies={c.numDummies} steps={c.steps} rules={String.intercalate "," c.usedRules}"
    totalThms := totalThms + 1
  IO.println s!"ACCEPT: compiled and checked {totalThms} theorem(s) for {compiled.length} declaration(s)"
  return 0

private def lookupAxiomLevel (axLevels : List (Lean.Name × VLevel)) (nm : Lean.Name) :
    Option VLevel :=
  (axLevels.find? fun p => p.1 == nm).map Prod.snd

/-- Full single-command verifier with four possible outcomes.
ACCEPT (0), REJECT (1), DECLINE (2), PRODUCER-ERROR (3). -/
def runVerifyEndToEnd (basePath corePath alphaPath inputPath workDir : System.FilePath)
    (fuel : Nat) (stepBudget : Nat := defaultStepBudget) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile inputPath
  let exp ← match decodeBytes bytes with
    | .ok e => pure e
    | .declined r => IO.eprintln s!"DECLINE: {r}"; return 2
    | .rejected r => IO.eprintln s!"REJECT: {r}"; return 1
  let blocks ← match admitInductBlocks5a exp.decls with
    | .ok bs => pure bs
    | .error (.declined r) => IO.eprintln s!"DECLINE: {r}"; return 2
    | .error (.rejected r) => IO.eprintln s!"REJECT: {r}"; return 1
  let vOf := blockMapOfList blocks
  let ⟨stmts, hstmts⟩ ← match buildDeclStatementsWithBlocksProof vOf exp.decls with
    | .ok s => pure s
    | .error (.declined e) => IO.eprintln s!"DECLINE: {e}"; return 2
    | .error (.rejected e) => IO.eprintln s!"REJECT: {e}"; return 1
  if let .error reason := checkStatementsBoundLimit stmts then
    IO.eprintln s!"DECLINE: {reason}"; return 2
  let (tables, _) ← match ← readCheckedMMB basePath with
    | .ok v => pure v
    | .error e => IO.eprintln s!"PRODUCER-ERROR: base MMB invalid: {e}"; return 3
  let (sig, rules) ← match readExtendedTheory tables with
    | .ok v => pure v
    | .error e => IO.eprintln s!"PRODUCER-ERROR: base theory invalid: {e}"; return 3
  match checkBaseInventory tables sig rules with
  | .ok () => pure ()
  | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
  let env : Kernel.TheoremSignature := fun i => rules[i]?
  let entries ← match reconstructAllFromDecls vOf exp.decls stmts hstmts fuel stepBudget with
    | .ok es => pure es
    | .error d => IO.eprintln s!"DECLINE: {formatBudgetDecline fuel stepBudget d.toString}"; return 2
  let compiled ← match compileAll sig env entries with
    | .ok cs => pure cs
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
  if let .error reason := checkCompiledBoundLimit compiled then
    IO.eprintln s!"DECLINE: {reason}"; return 2
  let axLevels := compiled.filterMap (·.axiomLevel?)
  let specRel ← match renderDeclSpecFileWithLevels "import \"alpha.mm0\";" stmts (lookupAxiomLevel axLevels) with
    | .ok s => pure s
    | .error e => IO.eprintln s!"PRODUCER-ERROR: statement renderer failed: {e}"; return 3
  let mm1Text ← match renderMM1Document "alpha.mm0" compiled with
    | .ok t => pure t
    | .error e => IO.eprintln s!"PRODUCER-ERROR: MM1 renderer failed: {e}"; return 3
  IO.FS.createDirAll workDir
  let coreText ← IO.FS.readFile corePath
  let alphaText ← IO.FS.readFile alphaPath
  IO.FS.createDirAll workDir
  IO.FS.writeFile (workDir / "core.mm0") coreText
  IO.FS.writeFile (workDir / "alpha.mm0") alphaText
  let mm1Path := workDir / "out.mm1"
  let mmbPath := workDir / "out.mmb"
  let specPath := workDir / "out_joined.mm0"
  IO.FS.writeFile mm1Path mm1Text
  let alphaJoined := alphaText.replace "import \"core.mm0\";" coreText
  let fullSpec := specRel.replace "import \"alpha.mm0\";" alphaJoined
  IO.FS.writeFile specPath fullSpec
  let strictWarnings := exp.decls.all (fun d => d.isTheorem && d.letObligations.isEmpty)
  let rsArgs := if strictWarnings
    then #["compile", "-W", mm1Path.toString, mmbPath.toString]
    else #["compile", mm1Path.toString, mmbPath.toString]
  let rsOut ← IO.Process.output { cmd := "mm0-rs", args := rsArgs }
  if rsOut.exitCode != 0 then
    IO.eprintln s!"PRODUCER-ERROR: mm0-rs failed on produced MM1: {rsOut.stdout}{rsOut.stderr}"
    return 3
  let child ← IO.Process.spawn {
    cmd := "mm0-c"
    args := #[mmbPath.toString]
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let child ← do
    let (stdin, child) ← child.takeStdin
    stdin.putStr fullSpec
    stdin.flush
    pure child
  let cExit ← child.wait
  if cExit != 0 then
    let errText ← child.stderr.readToEnd
    IO.eprintln s!"PRODUCER-ERROR: stock mm0-c rejected produced MMB: {errText}"
    return 3
  let licExit ← checkBinaryLicenses mmbPath inputPath
  if licExit != 0 then
    IO.eprintln "PRODUCER-ERROR: produced MMB failed admission-license check"
    return 3
  IO.println s!"ACCEPT: stock mm0-c and licenses verified {compiled.length} declaration(s)"
  return 0

def runSpec (binaryPath specPath inputPath : System.FilePath) (fuel : Nat) : IO UInt32 := do
  let (tables, statements) ← match ← readCheckedMMB binaryPath with
    | .ok v => pure v
    | .error e => IO.eprintln s!"REJECT: {e}"; return 1
  let (sig, rules) ← match readExtendedTheory tables with
    | .ok v => pure v
    | .error e => IO.eprintln s!"REJECT: {e}"; return 1
  let baseCount := allRuleNames.size
  unless rules.length ≥ baseCount do
    IO.eprintln "REJECT: binary missing base axioms"
    return 1
  let env : Kernel.TheoremSignature := fun i => (rules.take baseCount)[i]?
  let bytes ← IO.FS.readBinFile inputPath
  let exp ← match decodeBytes bytes with
    | .ok e => pure e
    | .declined r => IO.eprintln s!"DECLINE: {r}"; return 2
    | .rejected r => IO.eprintln s!"REJECT: {r}"; return 1
  let blocks ← match admitInductBlocks5a exp.decls with
    | .ok bs => pure bs
    | .error (.declined r) => IO.eprintln s!"DECLINE: {r}"; return 2
    | .error (.rejected r) => IO.eprintln s!"REJECT: {r}"; return 1
  let vOf := blockMapOfList blocks
  let ⟨stmts, hstmts⟩ ← match buildDeclStatementsWithBlocksProof vOf exp.decls with
    | .ok s => pure s
    | .error (.declined e) => IO.eprintln s!"DECLINE: {e}"; return 2
    | .error (.rejected e) => IO.eprintln s!"REJECT: {e}"; return 1
  if let .error reason := checkStatementsBoundLimit stmts then
    IO.eprintln s!"DECLINE: {reason}"; return 2
  let entries ← match reconstructAllFromDecls vOf exp.decls stmts hstmts fuel with
    | .ok es => pure es
    | .error d => IO.eprintln s!"DECLINE: {d.toString}"; return 2
  let compiled ← match compileAll sig env entries with
    | .ok cs => pure cs
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
  if let .error reason := checkCompiledBoundLimit compiled then
    IO.eprintln s!"DECLINE: {reason}"; return 2
  let expectedPairs : Array (String × Kernel.TheoremDecl × Nat × Kernel.ProofWitness) :=
    compiled.toArray.flatMap fun c =>
      let letItems := c.lets.toArray.map fun lc =>
        (lc.claim.label,
         ⟨pubCtx lc.claim.bound, lc.claim.facts, lc.claim.conclusion⟩,
         lc.numDummies, lc.proof)
      let valItem := (c.stmt.label,
        ⟨pubCtx c.stmt.bound, c.stmt.facts, c.conclusion⟩,
        c.numDummies, c.proof)
      let mainItems := match c.formation? with
        | some fc =>
          #[(fc.claim.label,
             ⟨pubCtx fc.claim.bound, fc.claim.facts, fc.claim.conclusion⟩,
             fc.numDummies, fc.proof), valItem]
        | none => #[valItem]
      letItems ++ mainItems
  let mut commands : Array SpecParserSoundness.UnifyProofCmd := #[]
  let mut sIdx := 0
  let mut tIdx := 0
  let mut rIdx := 0
  let mut nIdx := 0
  for st in statements do
    if st.isLocal then
      IO.eprintln "REJECT: unexpected local declaration"
      return 1
    match st.statement.kind with
    | .sort =>
      let some sort := tables.sorts[sIdx]? | do IO.eprintln "REJECT: unknown sort"; return 1
      commands := commands.push (.sort sIdx sort)
      sIdx := sIdx + 1
    | .term =>
      let some term := tables.terms[tIdx]? | do IO.eprintln "REJECT: unknown term"; return 1
      commands := commands.push (.term tIdx term)
      tIdx := tIdx + 1
    | .axiomDecl =>
      unless rIdx < baseCount do IO.eprintln "REJECT: extra axiom"; return 1
      let some ax := tables.thms[rIdx]? | do IO.eprintln "REJECT: unknown axiom"; return 1
      commands := commands.push (.axiomDecl rIdx ax)
      rIdx := rIdx + 1
    | .theoremDecl =>
      unless rIdx = baseCount + nIdx do IO.eprintln "REJECT: wrong primitive inventory"; return 1
      let some th := tables.thms[rIdx]? | do IO.eprintln "REJECT: unknown theorem"; return 1
      let some decl := rules[rIdx]? | do IO.eprintln "REJECT: missing public theorem"; return 1
      let some (lbl, expectedDecl, numDummies, pf) := expectedPairs[nIdx]? | do IO.eprintln "REJECT: unexpected public theorem"; return 1
      unless decl = expectedDecl do
        IO.eprintln s!"REJECT: public declaration differs from {lbl}"
        return 1
      let dummies := List.replicate numDummies 9
      commands := commands.push (.theoremDecl rIdx th dummies pf)
      rIdx := rIdx + 1
      nIdx := nIdx + 1
  unless nIdx = expectedPairs.size do
    IO.eprintln "REJECT: missing public declarations"
    return 1
  let specBytes := (← IO.FS.readBinFile specPath).data.toList
  unless (SpecParserSoundness.specVerifyBytesUnify? specBytes tables.terms commands.toList).isSome do
    IO.eprintln "REJECT: MM0 specification or proof mismatch"
    return 1
  IO.println s!"ACCEPT: FORMALIZED SPEC OK: MM0 specification, proof witnesses (with dummies) and binary agree on {nIdx} public theorems"
  return 0

/-- Deliberate witness-failure self-test proving outcome separation:
running `compileAll` against a corrupted empty theorem signature MUST fail with
`PRODUCER-ERROR:` and exit code `3`, never `REJECT`. -/
def runProducerErrorSelfTest (inputPath : System.FilePath) (fuel : Nat) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile inputPath
  let exp ← match decodeBytes bytes with
    | .ok e => pure e
    | .declined r => IO.eprintln s!"DECLINE: {r}"; return 2
    | .rejected r => IO.eprintln s!"REJECT: {r}"; return 1
  let blocks ← match admitInductBlocks5a exp.decls with
    | .ok bs => pure bs
    | .error (.declined r) => IO.eprintln s!"DECLINE: {r}"; return 2
    | .error (.rejected r) => IO.eprintln s!"REJECT: {r}"; return 1
  let vOf := blockMapOfList blocks
  let ⟨stmts, hstmts⟩ ← match buildDeclStatementsWithBlocksProof vOf exp.decls with
    | .ok s => pure s
    | .error (.declined e) => IO.eprintln s!"DECLINE: {e}"; return 2
    | .error (.rejected e) => IO.eprintln s!"REJECT: {e}"; return 1
  let entries ← match reconstructAllFromDecls vOf exp.decls stmts hstmts fuel with
    | .ok es => pure es
    | .error d => IO.eprintln s!"DECLINE: {d.toString}"; return 2
  let brokenEnv : Kernel.TheoremSignature := fun _ => none
  match compileAll leanAlphaTheory.termSignature brokenEnv entries with
  | .ok _ =>
    IO.eprintln "PRODUCER-ERROR: broken signature unexpectedly passed witness check"
    return 3
  | .error e =>
    IO.eprintln s!"PRODUCER-ERROR: {e}"
    return 3

private def sortNat (xs : Array Nat) : Array Nat :=
  xs.qsort (· < ·)

private def formatMs (ns : Nat) : String :=
  let us := ns / 1000
  let whole := us / 1000
  let frac := us % 1000
  let pad := if frac < 10 then s!"00{frac}" else if frac < 100 then s!"0{frac}" else s!"{frac}"
  s!"{whole}.{pad}"

private def reportTiming (name : String) (samples : Array Nat) : IO Unit := do
  let sorted := sortNat samples
  let n := sorted.size
  let med := sorted[n / 2]!
  let p90Idx := if n == 0 then 0 else Nat.min (n - 1) ((9 * n) / 10)
  let p90 := sorted[p90Idx]!
  let mn := sorted[0]!
  let mx := sorted[n - 1]!
  IO.println s!"TIMING\t{name}\tmedian_ms={formatMs med}\tp90_ms={formatMs p90}\tmin_ms={formatMs mn}\tmax_ms={formatMs mx}\tn={n}"

/-- Run all 6 stages in ONE persistent process (1 warmup + `iters` measured iterations). -/
def runBench (basePath inputPath corePath alphaPath workDir : System.FilePath) (iters : Nat) : IO UInt32 := do
  let rawBytes ← IO.FS.readBinFile inputPath
  let coreText ← IO.FS.readFile corePath
  let alphaText ← IO.FS.readFile alphaPath
  let alphaJoined := alphaText.replace "import \"core.mm0\";" coreText
  let (tables, _) ← match ← readCheckedMMB basePath with
    | .ok v => pure v
    | .error e => IO.eprintln s!"PRODUCER-ERROR: base MMB invalid: {e}"; return 3
  let (sig, rules) ← match readExtendedTheory tables with
    | .ok v => pure v
    | .error e => IO.eprintln s!"PRODUCER-ERROR: base theory invalid: {e}"; return 3
  match checkBaseInventory tables sig rules with
  | .ok () => pure ()
  | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
  let env : Kernel.TheoremSignature := fun i => rules[i]?

  IO.FS.createDirAll workDir
  IO.FS.writeFile (workDir / "core.mm0") coreText
  IO.FS.writeFile (workDir / "alpha.mm0") alphaText
  let mm1Path := workDir / "bench.mm1"
  let mmbPath := workDir / "bench.mmb"
  let specPath := workDir / "bench_joined.mm0"

  let mut tDecode : Array Nat := #[]
  let mut tStmt : Array Nat := #[]
  let mut tRecon : Array Nat := #[]
  let mut tEmit : Array Nat := #[]
  let mut tMm0Rs : Array Nat := #[]
  let mut tMm0C : Array Nat := #[]

  let mut mm1Bytes : Nat := 0
  let mut mmbBytes : Nat := 0
  let mut totalSteps : Nat := 0
  let mut perDeclSteps : List (String × Nat × Nat) := []

  for iter in [:iters + 1] do
    -- Stage 1: NDJSON decode
    let s0 ← IO.monoNanosNow
    let exp ← match decodeBytes rawBytes with
      | .ok e => pure e
      | .declined r => IO.eprintln s!"DECLINE: {r}"; return 2
      | .rejected r => IO.eprintln s!"REJECT: {r}"; return 1
    let s1 ← IO.monoNanosNow

    -- Stage 2: Inductive admission + independent statement structure build
    let blocks ← match admitInductBlocks5a exp.decls with
      | .ok bs => pure bs
      | .error (.declined r) => IO.eprintln s!"DECLINE: {r}"; return 2
      | .error (.rejected r) => IO.eprintln s!"REJECT: {r}"; return 1
    let vOf := blockMapOfList blocks
    let ⟨stmts, hstmts⟩ ← match buildDeclStatementsWithBlocksProof vOf exp.decls with
      | .ok s => pure s
      | .error (.declined e) => IO.eprintln s!"DECLINE: {e}"; return 2
      | .error (.rejected e) => IO.eprintln s!"REJECT: {e}"; return 1
    if let .error reason := checkStatementsBoundLimit stmts then
      IO.eprintln s!"DECLINE: {reason}"; return 2
    let s2 ← IO.monoNanosNow

    -- Stage 3: Derivation reconstruction (+ admission license check)
    let entries ← match reconstructAllFromDecls vOf exp.decls stmts hstmts 512 with
      | .ok es => pure es
      | .error d => IO.eprintln s!"DECLINE: {d.toString}"; return 2
    let s3 ← IO.monoNanosNow

    -- Stage 4: Total alpha compilation + ProofWitness.check + MM1/spec text emission
    let compiled ← match compileAll sig env entries with
      | .ok cs => pure cs
      | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    if let .error reason := checkCompiledBoundLimit compiled then
      IO.eprintln s!"DECLINE: {reason}"; return 2
    let axLevels := compiled.filterMap (·.axiomLevel?)
    let specRel ← match renderDeclSpecFileWithLevels "import \"alpha.mm0\";" stmts (lookupAxiomLevel axLevels) with
      | .ok s => pure s
      | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    let mm1Text ← match renderMM1Document "alpha.mm0" compiled with
      | .ok t => pure t
      | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    let s4 ← IO.monoNanosNow

    -- Write inputs for mm0-rs and stock mm0-c
    IO.FS.writeFile mm1Path mm1Text
    let fullSpec := specRel.replace "import \"alpha.mm0\";" alphaJoined
    IO.FS.writeFile specPath fullSpec

    -- Stage 5: mm0-rs compile (-W for theorem-only exports)
    let s5 ← IO.monoNanosNow
    let strictWarnings := exp.decls.all ArenaDecl.isTheorem
    let rsArgs := if strictWarnings
      then #["compile", "-W", mm1Path.toString, mmbPath.toString]
      else #["compile", mm1Path.toString, mmbPath.toString]
    let rsOut ← IO.Process.output { cmd := "mm0-rs", args := rsArgs }
    let s6 ← IO.monoNanosNow
    if rsOut.exitCode != 0 then
      IO.eprintln s!"PRODUCER-ERROR: mm0-rs failed: {rsOut.stdout}{rsOut.stderr}"
      return 3

    -- Stage 6: stock mm0-c verification against independent spec
    let s7 ← IO.monoNanosNow
    let child ← IO.Process.spawn {
      cmd := "mm0-c"
      args := #[mmbPath.toString]
      stdin := .piped
      stdout := .piped
      stderr := .piped
    }
    let child ← do
      let (stdin, child) ← child.takeStdin
      stdin.putStr fullSpec
      stdin.flush
      pure child
    let exitCode ← child.wait
    let s8 ← IO.monoNanosNow
    if exitCode != 0 then
      let errText ← child.stderr.readToEnd
      IO.eprintln s!"PRODUCER-ERROR: stock mm0-c failed: {errText}"
      return 3

    if iter == 0 then
      mm1Bytes := mm1Text.utf8ByteSize
      mmbBytes := (← IO.FS.readBinFile mmbPath).size
      totalSteps := compiled.foldl (fun acc c =>
        let letSteps := c.lets.foldl (fun a lc => a + lc.steps) 0
        acc + letSteps + (c.formation?.map (·.steps) |>.getD 0) + c.steps) 0
      perDeclSteps := compiled.flatMap fun c =>
        let letRows := c.lets.map fun lc => (lc.claim.label, lc.steps, lc.numDummies)
        let valRow := (c.stmt.label, c.steps, c.numDummies)
        let mainRows := match c.formation? with
          | some fc => [(fc.claim.label, fc.steps, fc.numDummies), valRow]
          | none => [valRow]
        letRows ++ mainRows
    else
      tDecode := tDecode.push (s1 - s0)
      tStmt := tStmt.push (s2 - s1)
      tRecon := tRecon.push (s3 - s2)
      tEmit := tEmit.push (s4 - s3)
      tMm0Rs := tMm0Rs.push (s6 - s5)
      tMm0C := tMm0C.push (s8 - s7)

  IO.println s!"BYTES\tmm1={mm1Bytes}\tmmb={mmbBytes}\tndjson={rawBytes.size}\ttotal_witness_steps={totalSteps}"
  for (lbl, stp, dum) in perDeclSteps do
    IO.println s!"DECL\t{lbl}\twitness_steps={stp}\tdummies={dum}"
  reportTiming "1_ndjson_decode" tDecode
  reportTiming "2_statement_gen" tStmt
  reportTiming "3_reconstruction" tRecon
  reportTiming "4_mm1_emission" tEmit
  reportTiming "5_mm0_rs_compile" tMm0Rs
  reportTiming "6_stock_mm0_c" tMm0C
  IO.println "ACCEPT: benchmark completed"
  return 0

private def letStatementOf (lc : LetClaim) : Kernel.TheoremDecl :=
  ⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩

private def formationStatementOf (fc : FormationClaim) : Kernel.TheoremDecl :=
  ⟨pubCtx fc.bound, fc.facts, fc.conclusion⟩

private def entryStatementOf (entry : ReconstructedEntry) : Kernel.TheoremDecl :=
  ⟨pubCtx entry.stmt.bound, entry.stmt.facts, entry.conclusion⟩

private structure Production where
  writer : ProofEncoding.Builder
  mapped : Nat := 0
  lowered : Nat := 0
  packed : Nat := 0
  totalCmds : Nat := 0

private inductive WriteError where
  | declined (reason : String)
  | producerError (reason : String)

/-- Default per-declaration reconstruction step budget for the CLI binary (leaves
`ReconBudget.defaultStepBudget` untouched while bounding runaway stuck-projection reductions
like `proj-stuck-struct` well under 60s). -/
private def defaultArenaStepBudget : Nat := 200000

/-- Cumulative MMB proof-command budget across all local and public theorems in a single file
(raised to 25M for B3 with headroom above full 324-declaration Prelude `Nat.div`/`Nat.gcd`/
`Nat.bitwise` proof streams, while still bounding runaway multi-hundred-declaration files).
Passing `--max-emit-cmds 0` disables this cap. -/
private def defaultMaxFileEmitCmds : Nat := 30000000

private def exceededEmitLimit (maxEmitCmds totalCmds : Nat) : Bool :=
  maxEmitCmds > 0 && totalCmds > maxEmitCmds

private def emitLimitMsg (maxEmitCmds : Nat) (where_ : String) : String :=
  s!"derivation size budget exhausted: file emission limit ({maxEmitCmds} commands; raise with --max-emit-cmds <N>, 0=unlimited) exceeded {where_}"

/-- Stock `mm0-c` (`0d414c0`, `verifier_types.c`) compiles with a fixed `HEAP_SIZE = 65536`
(`ENSURE("heap overflow", g_heap_size < HEAP_SIZE)`). Theorems whose emitted MMB heap
reaches this limit must surface as `DECLINE`, never `PRODUCER-ERROR`. -/
private def stockMm0cHeapLimit : Nat := 65536

private def classifyEncodeError (label e : String) : WriteError :=
  if ProofEncoding.isFormatLimitError e then .declined s!"{label}: {e}"
  else .producerError s!"{label}: {e}"

private def checkMm0cHeapLimit (label : String) (r : ProofEncoding.Encoded) : Except WriteError Unit :=
  if r.heapSize ≥ stockMm0cHeapLimit then
    .error (.declined s!"{label}: stock mm0-c heap limit {stockMm0cHeapLimit} exceeded: {r.heapSize} needed (bound={r.boundCount} <= {ProofEncoding.maxBoundVars})")
  else .ok ()

/-- Generate `letE`-obligation, formation (`d.type : Prop`, for `thm` only), and primary
(`v : T` or `T : Sort ℓ`) proof packets for a single declaration. No derivation, witness, or heap
from this declaration is used to compile its successor. -/
private def writeEntry (env : Kernel.TheoremSignature) (maxEmitCmds : Nat) (report : Bool)
    (acc : Production) (entry : ReconstructedEntry) : ExceptT WriteError IO Production := do
  let s := entry.stmt
  if report then
    IO.println s!"RECON\t{s.label}\tsteps={entry.steps}"
    (← IO.getStdout).flush
  let mut writer0 := acc.writer
  let mut totalCmds := acc.totalCmds
  let mut lMappedDelta := 0
  let mut lLoweredDelta := 0
  let mut lPackedDelta := 0
  for l in entry.lets do
    let lBefore ← IO.monoNanosNow
    let letC := compileLetDAG l
    let lMapped ← IO.monoNanosNow
    let letTotalBound := l.claim.bound + letC.numDummies
    if letTotalBound > ProofEncoding.maxBoundVars then
      throw (.declined s!"{l.claim.label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {letTotalBound} needed")
    let letDummySorts := Array.replicate letC.numDummies exprSortIdx
    let letResult ← match DAGProofEncoding.encodeDAGPruned env (letStatementOf l.claim) letDummySorts letC.dag letC.root with
      | .ok v => pure v
      | .error e => throw (classifyEncodeError l.claim.label e)
    if let .error err := checkMm0cHeapLimit l.claim.label letResult then throw err
    totalCmds := totalCmds + letResult.proof.length
    if exceededEmitLimit maxEmitCmds totalCmds then
      throw (.declined (emitLimitMsg maxEmitCmds s!"at '{l.claim.label}'"))
    let lLowered ← IO.monoNanosNow
    writer0 ← match writer0.push letResult with
      | .ok v => pure v
      | .error e => throw (.producerError s!"{l.claim.label}: {e}")
    if report then
      IO.println s!"BINARY\t{l.claim.label}\tcommands={letResult.proof.length}\tapplications={letResult.applications}\tshared={letResult.shared}\theap={letResult.heapSize}\tbound={letResult.boundCount}"
      (← IO.getStdout).flush
    let lPacked ← IO.monoNanosNow
    lMappedDelta := lMappedDelta + (lMapped - lBefore)
    lLoweredDelta := lLoweredDelta + (lLowered - lMapped)
    lPackedDelta := lPackedDelta + (lPacked - lLowered)
  let (writer1, fMappedDelta, fLoweredDelta, fPackedDelta, totalCmds1) ← match entry.formation? with
    | some f =>
      let fBefore ← IO.monoNanosNow
      let formC := compileFormationDAG f
      let fMapped ← IO.monoNanosNow
      let formTotalBound := f.claim.bound + formC.numDummies
      if formTotalBound > ProofEncoding.maxBoundVars then
        throw (.declined s!"{f.claim.label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {formTotalBound} needed")
      let formDummySorts := Array.replicate formC.numDummies exprSortIdx
      let formResult ← match DAGProofEncoding.encodeDAGPruned env (formationStatementOf f.claim) formDummySorts formC.dag formC.root with
        | .ok v => pure v
        | .error e => throw (classifyEncodeError f.claim.label e)
      if let .error err := checkMm0cHeapLimit f.claim.label formResult then throw err
      let tc1 := totalCmds + formResult.proof.length
      if exceededEmitLimit maxEmitCmds tc1 then
        throw (.declined (emitLimitMsg maxEmitCmds s!"at '{f.claim.label}'"))
      let fLowered ← IO.monoNanosNow
      let w1 ← match writer0.push formResult with
        | .ok v => pure v
        | .error e => throw (.producerError s!"{f.claim.label}: {e}")
      if report then
        IO.println s!"BINARY\t{f.claim.label}\tcommands={formResult.proof.length}\tapplications={formResult.applications}\tshared={formResult.shared}\theap={formResult.heapSize}\tbound={formResult.boundCount}"
        (← IO.getStdout).flush
      let fPacked ← IO.monoNanosNow
      pure (w1, fMapped - fBefore, fLowered - fMapped, fPacked - fLowered, tc1)
    | none => pure (writer0, 0, 0, 0, totalCmds)
  let vBefore ← IO.monoNanosNow
  let mainC := compileEntryDAG entry
  let vMapped ← IO.monoNanosNow
  let mainTotalBound := s.bound + mainC.numDummies
  if mainTotalBound > ProofEncoding.maxBoundVars then
    throw (.declined s!"{s.label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {mainTotalBound} needed")
  let dummySorts := Array.replicate mainC.numDummies exprSortIdx
  let result ← match DAGProofEncoding.encodeDAGPruned env (entryStatementOf entry) dummySorts mainC.dag mainC.root with
    | .ok v => pure v
    | .error e => throw (classifyEncodeError s.label e)
  if let .error err := checkMm0cHeapLimit s.label result then throw err
  let totalCmds2 := totalCmds1 + result.proof.length
  if exceededEmitLimit maxEmitCmds totalCmds2 then
    throw (.declined (emitLimitMsg maxEmitCmds s!"at '{s.label}'"))
  let vLowered ← IO.monoNanosNow
  let writer2 ← match writer1.push result with
    | .ok v => pure v
    | .error e => throw (.producerError s!"{s.label}: {e}")
  if report then
    IO.println s!"BINARY\t{s.label}\tcommands={result.proof.length}\tapplications={result.applications}\tshared={result.shared}\theap={result.heapSize}\tbound={result.boundCount}"
    (← IO.getStdout).flush
  let vPacked ← IO.monoNanosNow
  return ⟨writer2,
    acc.mapped + lMappedDelta + fMappedDelta + (vMapped - vBefore),
    acc.lowered + lLoweredDelta + fLoweredDelta + (vLowered - vMapped),
    acc.packed + lPackedDelta + fPackedDelta + (vPacked - vLowered),
    totalCmds2⟩

inductive BinaryMode
  | emit
  | bench (iters : Nat)
  | verify

private def joinedStatementsWithLevelsOnBase (isProjBase : Bool)
    (stmts : List PublicDeclStatement) (axLevels : Lean.Name → Option VLevel) :
    Except String String := do
  let bytes := if isProjBase then leanProjBytes else leanAlphaBytes
  let some library := String.fromUTF8? (Encode.bytes bytes)
    | throw "ill-formed MM0 library text"
  renderDeclSpecFileWithLevels library stmts axLevels

private def joinedProjStatementsWithLevels (mode : LitMode)
    (stmts : List (PublicProjDeclStatementM mode))
    (axLevels : Lean.Name → Option VLevel) (isNatOps : Bool := false) : Except String String := do
  let libBytes :=
    if isNatOps then leanNatOpsBytes
    else if mode.allowsCompactStr then leanStrLitBytes
    else if mode.allowsCompactNat then leanNatLitBytes
    else leanProjBytes
  let some library := String.fromUTF8? (Encode.bytes libBytes)
    | throw "ill-formed MM0 library text"
  renderProjDeclSpecFileWith mode library stmts axLevels

private def countPublicProjDeclTheorems {mode : LitMode}
    (stmts : List (PublicProjDeclStatementM mode)) : Nat :=
  stmts.foldl (fun acc s => acc + s.allLabels.length) 0

private def publicProjDeclTheoremDecls? {mode : LitMode}
    (stmts : List (PublicProjDeclStatementM mode))
    (axLevels : Lean.Name → Option VLevel) : Option (List Kernel.TheoremDecl) := do
  let mut out : Array Kernel.TheoremDecl := #[]
  for s in stmts do
    match s.claim with
    | .inductBlock _ _ | .quotBlock _ => pure ()
    | .value concl =>
      for lc in s.letClaims do
        out := out.push ⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩
      if let some fc := s.formation? then
        out := out.push ⟨pubCtx fc.bound, fc.facts, fc.conclusion⟩
      out := out.push ⟨pubCtx s.bound, s.facts, concl⟩
    | .axiomSort a =>
      for lc in s.letClaims do
        out := out.push ⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩
      let ℓ ← axLevels a.name
      let concl ← projAxiomFormationWith? a ℓ
      out := out.push ⟨pubCtx s.bound, s.facts, concl⟩
  return out.toList

private def checkProjStatementsBoundLimit {mode : LitMode}
    (stmts : List (PublicProjDeclStatementM mode)) : Except String Unit := do
  for s in stmts do
    match s.claim with
    | .inductBlock _ _ | .quotBlock _ => pure ()
    | _ =>
      for lc in s.letClaims do
        if lc.bound > ProofEncoding.maxBoundVars then
          throw s!"{lc.label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {lc.bound} needed"
      if let some fc := s.formation? then
        if fc.bound > ProofEncoding.maxBoundVars then
          throw s!"{fc.label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {fc.bound} needed"
      if s.bound > ProofEncoding.maxBoundVars then
        throw s!"{s.label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {s.bound} needed"

private def replayClaimsOnBase (isProjBase : Bool) (vOf : BlockMap) (emitted : ByteArray)
    (expected : List PublicDeclStatement) : Except String (List (Lean.Name × VLevel)) := do
  let some (tables, statements) := Decode.file emitted
    | throw "invalid MMB input"
  let (_, decoded) ← readExtendedTheory tables
  let axLevels ← checkLicensesWithLevels vOf decoded statements (expected.map (·.decl))
  let some expectedDecls := publicDeclTheoremDecls? expected (lookupAxiomLevel axLevels)
    | throw "missing or ill-scoped axiom sort level in binary"
  let theory := if isProjBase then leanProjTheory else leanAlphaTheory
  let baseRules := if isProjBase then projRuleNames.size else allRuleNames.size
  unless FastVerify.verifyExportFast theory baseRules tables statements expectedDecls do
    throw "failed fixed-library MMB replay"
  return axLevels

private def replayProjClaims (mode : LitMode) (dOf : SpecBlockMap) (emitted : ByteArray)
    (expected : List (PublicProjDeclStatementM mode)) (isNatOps : Bool := false) :
    Except String (List (Lean.Name × VLevel)) := do
  let some (tables, statements) := Decode.file emitted
    | throw "invalid MMB input"
  let (_, decoded) ← readExtendedTheory tables
  let axLevels ← checkProjLicensesWithLevels mode dOf decoded statements (expected.map (·.decl))
  let some expectedDecls := publicProjDeclTheoremDecls? expected (lookupAxiomLevel axLevels)
    | throw "missing or ill-scoped axiom sort level in binary"
  let theory :=
    if isNatOps then leanNatOpsTheory
    else if mode.allowsCompactStr then leanStrLitTheory
    else if mode.allowsCompactNat then leanNatLitTheory
    else leanProjTheory
  let baseRules :=
    if isNatOps then natOpsRuleNames.size
    else if mode.allowsCompactStr then strLitRuleNames.size
    else if mode.allowsCompactNat then natLitRuleNames.size
    else projRuleNames.size
  let tag :=
    if isNatOps then "natops.mm0"
    else if mode.allowsCompactStr then "strlit.mm0"
    else if mode.allowsCompactNat then "natlit.mm0"
    else "proj.mm0"
  unless FastVerify.verifyExportFast theory baseRules
      tables statements expectedDecls do
    let libSrc := statements.takeWhile (fun s => !s.isLocal && s.statement.kind != .theoremDecl)
    let postSrc := statements.drop libSrc.length
    let lib := Decode.proofStatements libSrc
    let prog := Decode.proofStatements statements
    let okLib := ProofEncoding.matchesLibrary theory {tables with thms := tables.thms.take baseRules}
    let okPost := ProofEncoding.matchesPostLibrary (Array.replicate baseRules true) tables.terms (tables.thms.drop baseRules) postSrc expectedDecls
    let okFast := FastVerify.verifyFast tables prog
    throw s!"failed fixed-library {tag} MMB replay (sorts={lib.countP (fun s => s.kind == .sort)}/{tables.sorts.length} terms={lib.countP (fun s => s.kind == .term)}/{tables.terms.length} libRules={lib.countP (fun s => s.kind == .axiomDecl || s.kind == .theoremDecl)}/{baseRules} okLib={okLib} okPost={okPost} okFast={okFast})"
  return axLevels

private def stockCheck (binary : System.FilePath) (spec : String) : IO (Except String Unit) := do
  let child ← IO.Process.spawn {
    stdin := .piped
    stdout := .piped
    stderr := .piped
    cmd := "mm0-c"
    args := #[binary.toString]
  }
  let (stdin, child) ← child.takeStdin
  let writeTask ← IO.asTask (prio := .dedicated) do
    try
      stdin.putStr spec
      stdin.flush
    catch _ => pure ()
  let stdoutTask ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
  let stderr ← child.stderr.readToEnd
  let exitCode ← child.wait
  let _ ← IO.wait writeTask
  let stdout ← IO.ofExcept stdoutTask.get
  if exitCode == 0 then return .ok ()
  return .error s!"stock mm0-c failed: {stdout}{stderr}"

/-- Replay supplied evidence for all public claims (`thm`: formation + value; `def`: value;
`axiom`: type formation matching exact `T` + `sort _`; verified `induct` blocks emit 0 MM0 theorems)
without reconstructing a derivation. Supports `alpha.mm0`, `proj.mm0`, `natlit.mm0`, `strlit.mm0`, and `natops.mm0` binaries. -/
def replayPublicClaims (binary input : System.FilePath)
    (useProj : Bool := false) (useNatLit : Bool := false) (useStrLit : Bool := false)
    (useNatOps : Bool := false) (maxStrLen : Nat := maxStrLitLen) : IO UInt32 := do
  try
    let mmbBytes ← IO.FS.readBinFile binary
    let some (binTables, _) := Decode.file mmbBytes
      | do IO.eprintln "REJECT: invalid MMB input"; return 1
    let baseKind := detectBaseKind binTables
    let bytes ← IO.FS.readBinFile input
    match replaySource bytes baseKind useProj useNatLit useStrLit useNatOps maxStrLen with
    | .ok (.core exp) =>
      let blocks ← match admitInductBlocks5a exp.decls with
        | .ok bs => pure bs
        | .error (.declined r) => IO.eprintln s!"DECLINE: {r}"; return 2
        | .error (.rejected r) => IO.eprintln s!"REJECT: {r}"; return 1
      let vOf := blockMapOfList blocks
      let stmts ← match buildDeclStatementsWithBlocks vOf exp.decls with
        | .ok s => pure s
        | .error (.declined e) => IO.eprintln s!"DECLINE: {e}"; return 2
        | .error (.rejected e) => IO.eprintln s!"REJECT: {e}"; return 1
      if let .error reason := checkStatementsBoundLimit stmts then
        IO.eprintln s!"DECLINE: {reason}"; return 2
      let isProjBin := baseKind == .proj
      let axLevels ← match replayClaimsOnBase isProjBin vOf mmbBytes stmts with
        | .ok lvls => pure lvls
        | .error e => IO.eprintln s!"REJECT: {e}"; return 1
      let spec ← match joinedStatementsWithLevelsOnBase isProjBin stmts (lookupAxiomLevel axLevels) with
        | .ok s => pure s
        | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
      if let .error e ← stockCheck binary spec then
        IO.eprintln s!"REJECT: {e}"; return 1
      let noun := if stmts.length == 1 then "declaration" else "declarations"
      let nThms := countPublicDeclTheorems stmts
      IO.println s!"VERIFIED: {nThms} public MM0 claims ({stmts.length} {noun}) with licenses"
      return 0
    | .rejected r => IO.eprintln s!"REJECT: {r}"; return 1
    | .declined r => IO.eprintln s!"DECLINE: {r}"; return 2
    | .ok (.proj mode pexp) =>
      let blocks ← match admitProjInductBlocksSpec pexp.decls with
        | .ok bs => pure bs
        | .error (.declined r2) => IO.eprintln s!"DECLINE: {r2}"; return 2
        | .error (.rejected r2) => IO.eprintln s!"REJECT: {r2}"; return 1
      let dOf := specBlockMapOfList blocks
      let stmts ← match buildProjDeclStatementsWithSpec mode dOf pexp.decls with
        | .ok s => pure s
        | .error (.declined e) => IO.eprintln s!"DECLINE: {e}"; return 2
        | .error (.rejected e) => IO.eprintln s!"REJECT: {e}"; return 1
      if let .error reason := checkProjStatementsBoundLimit stmts then
        IO.eprintln s!"DECLINE: {reason}"; return 2
      let isNatOps := baseKind == .natops
      let axLevels ← match replayProjClaims mode dOf mmbBytes stmts isNatOps with
        | .ok lvls => pure lvls
        | .error e => IO.eprintln s!"REJECT: {e}"; return 1
      let spec ← match joinedProjStatementsWithLevels mode stmts (lookupAxiomLevel axLevels) isNatOps with
        | .ok s => pure s
        | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
      if let .error e ← stockCheck binary spec then
        IO.eprintln s!"REJECT: {e}"; return 1
      let noun := if stmts.length == 1 then "declaration" else "declarations"
      let nThms := countPublicProjDeclTheorems stmts
      IO.println s!"VERIFIED: {nThms} public MM0 claims ({stmts.length} {noun}) with licenses"
      return 0
  catch e =>
    IO.eprintln s!"PRODUCER-ERROR: {e}"
    return 3

/-- One reconstructed `proj.mm0` public theorem obligation waiting for shared-facts analysis
and MMB emission. -/
private inductive ProjEmitTask where
  | closed (label : String) (U base : Nat) (facts : List Kernel.Preterm) (concl : Kernel.Preterm)
      (l r A : Spec.Expr) (d : ProjDeriv)
  | scoped (label : String) (U H base : Nat) (facts : List Kernel.Preterm) (concl : Kernel.Preterm)
      (Γ : List Spec.Expr) (l r A : Spec.Expr) (d : ProjDeriv)

private def ProjEmitTask.label : ProjEmitTask → String
  | .closed lbl _ _ _ _ _ _ _ _ => lbl
  | .scoped lbl _ _ _ _ _ _ _ _ _ _ => lbl

private def mergeCiteCounts (dst src : Std.HashMap Nat Nat) : Std.HashMap Nat Nat :=
  src.fold (fun m k v => m.insert k (m.getD k 0 + v)) dst

mutual
private def derivListUsesNatCertM (depth : Nat) :
    List ProjDeriv → StateM (Std.HashMap RemapMemoKey Bool) Bool
  | [] => pure false
  | d :: rest => do
      if ← derivUsesNatCertM depth d then pure true
      else derivListUsesNatCertM depth rest
termination_by xs => sizeOf xs

private def derivOptListUsesNatCertM (depth : Nat) :
    List (Option ProjDeriv) → StateM (Std.HashMap RemapMemoKey Bool) Bool
  | [] => pure false
  | od :: rest => do
      if let some d2 := od then
        if ← derivUsesNatCertM depth d2 then return true
      derivOptListUsesNatCertM depth rest
termination_by xs => sizeOf xs

private def derivUsesNatCertM (depth : Nat) (d : ProjDeriv) :
    StateM (Std.HashMap RemapMemoKey Bool) Bool := do
  let rkey := mkRemapMemoKey depth d
  let m0 ← get
  if let some hit := m0[rkey]? then return hit
  let res ← match d with
    | .natAddEq _ _ _ | .natPred0 _ | .natPredSucc _ _
    | .natSubEq _ _ _ | .natMulEq _ _ _ | .natPowEq _ _ _ | .natShlEq _ _ _
    | .natBeqEq _ _ _ _ _ _ | .natBleEq _ _ _ _ _ _
    | .natDivEq _ _ _ | .natModEq _ _ _ | .natGcdEq _ _ _ | .natLog2Eq _ _
    | .natLandEq _ _ _ | .natLorEq _ _ _ | .natXorEq _ _ _ | .natShrEq _ _ _
    | .strLitRefl _ | .strLitExpand _ => pure true
    | .bvar _ _ | .sortDF _ _ | .constDF _ _ _ _ _ | .equation _ _ _ _ _
    | .natLitRefl _ | .natLitZero | .natLitSucc _ => pure false
    | .strLitExpandDirect _ _ _ d1 => derivUsesNatCertM depth d1
    | .symm _ _ _ d1 | .eta _ _ _ d1 => derivUsesNatCertM depth d1
    | .trans _ _ _ _ d1 d2 | .appDF _ _ _ _ _ _ d1 d2
    | .defeqDF _ _ _ _ _ d1 d2 | .structEta _ _ _ _ d1 d2 => do
        if ← derivUsesNatCertM depth d1 then pure true else derivUsesNatCertM depth d2
    | .projBeta _ _ _ _ _ _ _ dParams dFields d1 d2 => do
        if ← derivUsesNatCertM depth d1 then pure true
        else if ← derivUsesNatCertM depth d2 then pure true
        else if ← derivListUsesNatCertM depth dParams then pure true
        else derivListUsesNatCertM depth dFields
    | .lamDF _ _ _ _ _ _ d1 d2 | .forallEDF _ _ _ _ _ _ d1 d2 => do
        if ← derivUsesNatCertM depth d1 then pure true else derivUsesNatCertM (depth + 1) d2
    | .beta _ _ _ _ db da => do
        if ← derivUsesNatCertM depth da then pure true else derivUsesNatCertM (depth + 1) db
    | .proofIrrel _ _ _ d1 d2 d3 => do
        if ← derivUsesNatCertM depth d1 then pure true
        else if ← derivUsesNatCertM depth d2 then pure true
        else derivUsesNatCertM depth d3
    | .projEq _ _ _ _ _ _ _ _ _ _ d1 d2 d3 _ => do
        if ← derivUsesNatCertM depth d1 then pure true
        else if ← derivUsesNatCertM depth d2 then pure true
        else derivUsesNatCertM depth d3
    | .projEqProp _ _ _ _ _ _ _ _ _ _ d1 d2 props d3 => do
        if ← derivUsesNatCertM depth d1 then pure true
        else if ← derivUsesNatCertM depth d2 then pure true
        else if ← derivUsesNatCertM depth d3 then pure true
        else derivOptListUsesNatCertM depth props
  modify fun m => m.insert rkey res
  return res
termination_by sizeOf d
end

private def derivUsesNatCert (d : ProjDeriv) : Bool :=
  ((derivUsesNatCertM 0 d).run ∅).1

/-- Direct MMB proof producer for `proj.mm0` (`.unary`) and `natlit.mm0` (`.compact`) exports.
Reconstructs all declarations (threading `NatOpCertStore` for self-certifying literal arithmetic),
emits any self-certified `isNat*` certificates once as local MM0 theorems (`0x0E`), extracts repeated
minimal-context canonical facts across the file as local MM0 theorems (`0x0E`), and then emits each
public theorem citing those local theorems. -/
private def produceProjMMB (natMode : LitMode) (tables : Tables)
    (source : List Decode.DecodedStatement)
    (baseRules : Array Kernel.TheoremDecl) (bytes : ByteArray) (dest : System.FilePath)
    (fuel : Nat) (stepBudget : Nat) (maxEmitCmds : Nat) (mode : BinaryMode)
    (useSharedFacts : Bool := true) (allowExtNatOps : Bool := false) : IO UInt32 := do
  let pexp ← match decodeProjBytesWith natMode bytes with
    | .ok e => pure e
    | .declined r => IO.eprintln s!"DECLINE: {r}"; return 2
    | .rejected r => IO.eprintln s!"REJECT: {r}"; return 1
  let blocks ← match admitProjInductBlocksSpec pexp.decls (max 256 fuel) with
    | .ok bs => pure bs
    | .error (.declined r) => IO.eprintln s!"DECLINE: {r}"; return 2
    | .error (.rejected r) => IO.eprintln s!"REJECT: {r}"; return 1
  let dOf := specBlockMapOfList blocks
  let stmts ← match buildProjDeclStatementsWithSpec natMode dOf pexp.decls with
    | .ok s => pure s
    | .error (.declined e) => IO.eprintln s!"DECLINE: {e}"; return 2
    | .error (.rejected e) => IO.eprintln s!"REJECT: {e}"; return 1
  if let .error reason := checkProjStatementsBoundLimit stmts then
    IO.eprintln s!"DECLINE: {reason}"; return 2
  let mut builder ← match ProofEncoding.Builder.start tables source with
    | .ok v => pure v
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
  let emitCompileError (label e : String) : IO UInt32 := do
    (← IO.getStdout).flush
    if e.startsWith "MMB proof DAG limit" || ProofEncoding.isFormatLimitError e then
      IO.eprintln s!"DECLINE: {label}: {e}"
      (← IO.getStderr).flush
      return 2
    else
      IO.eprintln s!"PRODUCER-ERROR: {label}: {e}"
      (← IO.getStderr).flush
      return 3
  -- Phase 1: Reconstruct all declarations in file order, collecting `ProjEmitTask`s and `NatOpCert`s.
  let mut hist : List ProjAdmittedEntry := []
  let mut hintsMap : Std.HashMap Lean.Name DefHints := {}
  let mut certStore : NatOpCertStore := {}
  let mut tasks : Array ProjEmitTask := #[]
  for s in stmts do
    match s.claim with
    | .inductBlock _ _ | .quotBlock _ =>
      let some entry := projAdmittedEntryOfDeclWithSpec dOf s.decl
        | do IO.eprintln s!"PRODUCER-ERROR: unadmitted block '{s.decl.name}'"; return 3
      hist := hist ++ [entry]
    | .value concl =>
      for lc in s.letClaims do
        unless checkProjDeclWorldFactsWith natMode hist lc.facts do
          IO.eprintln s!"DECLINE: unlicensed world hypothesis in let obligation '{lc.label}'"; return 2
      if let some fc := s.formation? then
        unless checkProjDeclWorldFactsWith natMode hist fc.facts do
          IO.eprintln s!"DECLINE: unlicensed formation world hypothesis in '{fc.label}'"; return 2
      unless checkProjDeclWorldFactsWith natMode hist s.facts do
        IO.eprintln s!"DECLINE: unlicensed world hypothesis in '{s.label}'"; return 2
      let (reconRes, reconSteps, certStore') :=
        reconstructProjDeclWithCerts hist s.decl fuel stepBudget hintsMap certStore allowExtNatOps
      certStore := certStore'
      IO.println s!"RECON\t{s.label}\tsteps={reconSteps}"
      (← IO.getStdout).flush
      let recon ← match reconRes with
        | .ok r => pure r
        | .error err =>
          IO.eprintln s!"DECLINE: {formatBudgetDecline fuel stepBudget (err.toString id)}"
          (← IO.getStderr).flush; return 2
      match s.decl, recon with
      | .thm t, .thm dLets dForm dVal =>
        unless s.letClaims.length == dLets.length do
          IO.eprintln s!"PRODUCER-ERROR: let-obligation count mismatch in '{s.label}'"; return 3
        for lc in s.letClaims, dLet in dLets do
          tasks := tasks.push (.scoped lc.label t.levelParams.length lc.factsBound lc.bound lc.facts
            lc.conclusion lc.obligation.ctx lc.obligation.val lc.obligation.val lc.obligation.type dLet)
        if let some fc := s.formation? then
          tasks := tasks.push (.closed fc.label t.levelParams.length fc.bound fc.facts fc.conclusion
            t.type t.type (.sort .zero) dForm)
        tasks := tasks.push (.closed s.label t.levelParams.length s.bound s.facts concl
          t.value t.value t.type dVal)
      | .defn dfn, .defn dLets dVal =>
        unless s.letClaims.length == dLets.length do
          IO.eprintln s!"PRODUCER-ERROR: let-obligation count mismatch in '{s.label}'"; return 3
        for lc in s.letClaims, dLet in dLets do
          tasks := tasks.push (.scoped lc.label dfn.levelParams.length lc.factsBound lc.bound lc.facts
            lc.conclusion lc.obligation.ctx lc.obligation.val lc.obligation.val lc.obligation.type dLet)
        tasks := tasks.push (.closed s.label dfn.levelParams.length s.bound s.facts concl
          dfn.value dfn.value dfn.type dVal)
      | _, _ =>
        IO.eprintln s!"PRODUCER-ERROR: unexpected reconstruction result for '{s.label}'"; return 3
      let some entry := projAdmittedEntryOfDeclWithSpec dOf s.decl
        | do IO.eprintln s!"PRODUCER-ERROR: failed to admit '{s.label}'"; return 3
      hist := hist ++ [entry]
      if let .defn dfn := s.decl then
        if !dfn.isOpaque then
          hintsMap := hintsMap.insert dfn.name dfn.hints
    | .axiomSort a =>
      for lc in s.letClaims do
        unless checkProjDeclWorldFactsWith natMode hist lc.facts do
          IO.eprintln s!"DECLINE: unlicensed world hypothesis in let obligation '{lc.label}'"; return 2
      unless checkProjDeclWorldFactsWith natMode hist s.facts do
        IO.eprintln s!"DECLINE: unlicensed world hypothesis in axiom '{s.label}'"; return 2
      let (reconRes, reconSteps, certStore') :=
        reconstructProjDeclWithCerts hist (.axm a) fuel stepBudget hintsMap certStore allowExtNatOps
      certStore := certStore'
      IO.println s!"RECON\t{s.label}\tsteps={reconSteps}"
      (← IO.getStdout).flush
      let recon ← match reconRes with
        | .ok r => pure r
        | .error err =>
          IO.eprintln s!"DECLINE: {formatBudgetDecline fuel stepBudget (err.toString id)}"
          (← IO.getStderr).flush; return 2
      match recon with
      | .axm dLets u dForm =>
        unless s.letClaims.length == dLets.length do
          IO.eprintln s!"PRODUCER-ERROR: let-obligation count mismatch in axiom '{s.label}'"; return 3
        for lc in s.letClaims, dLet in dLets do
          tasks := tasks.push (.scoped lc.label a.levelParams.length lc.factsBound lc.bound lc.facts
            lc.conclusion lc.obligation.ctx lc.obligation.val lc.obligation.val lc.obligation.type dLet)
        let some concl := projAxiomFormationWith? a u
          | do IO.eprintln s!"PRODUCER-ERROR: failed to encode axiom '{s.label}' conclusion"; return 3
        tasks := tasks.push (.closed s.label a.levelParams.length s.bound s.facts concl
          a.type a.type (.sort u) dForm)
      | _ =>
        IO.eprintln s!"PRODUCER-ERROR: unexpected reconstruction result for axiom '{s.label}'"; return 3
      let some entry := projAdmittedEntryOfDeclWithSpec dOf (.axm a)
        | do IO.eprintln s!"PRODUCER-ERROR: failed to admit axiom '{s.label}'"; return 3
      hist := hist ++ [entry]
  -- Phase 2: Analyze repeated canonical facts across both `tasks` and `NatOpCert` derivations.
  -- Emit non-`natCert` shared lemmas first (Pass A), then `NatOpCert` local theorems citing them
  -- (Pass B), then any `natCert`-using shared lemmas (Pass C), all as `0x0E` local MM0 theorems.
  let mut rulesArr : Array Kernel.TheoremDecl := baseRules
  let mut natCertTable : Std.HashMap NatOpCertKey EmittedNatCert := ∅
  let mut emittedStrCert? : Option EmittedStrCert := none
  let mut lemmaTable : Std.HashMap CanonFactKey EmittedLemma := ∅
  let mut totalCiteCounts : Std.HashMap Nat Nat := ∅
  let mut emittedLemmas : Nat := 0
  let mut skippedLemmas : Nat := 0
  let mut localCmds : Nat := 0
  let mut localApps : Nat := 0
  let mut planCanonical : Nat := 0
  let mut planAgreed : Nat := 0
  let mut planExtraDeriv : Nat := 0
  let mut preCertLemmas : Array LocalLemmaSpec := #[]
  let mut postCertLemmas : Array LocalLemmaSpec := #[]
  let prof := (← IO.getEnv "ARENA_PROFILE").isSome
  let tPhase1End ← IO.monoMsNow
  if prof then
    IO.eprintln s!"[PROF] Phase1 done certs={certStore.certs.size} tasks={tasks.size}"
  if useSharedFacts && (!tasks.isEmpty || !certStore.certs.isEmpty || certStore.strCert?.isSome) then
    let natCertFactsMap := certStore.certs.foldl (fun m c =>
      let depWfs := (c.depKey?.toList ++ c.depKeys).flatMap fun dk => m[dk]?.getD []
      m.insert c.key (dedupPreterms (depWfs ++ c.worldFacts))) ∅
    let strCertFactsList := match certStore.strCert? with | some c => c.worldFacts | none => []
    let mut analyzer : FactAnalyzer := {
      natMode := natMode
      natCertFacts := natCertFactsMap
      strCertFacts := strCertFactsList
    }
    for cert in certStore.certs do
      for (Γc, dc) in natOpCertDerivScopes cert do
        analyzer := analyzeRoot analyzer 0 Γc dc
    if let some strCert := certStore.strCert? then
      for (Γc, dc) in strLitCertDerivScopes strCert do
        analyzer := analyzeRoot analyzer 0 Γc dc
    for task in tasks do
      match task with
      | .closed _ U _ _ _ _ _ _ d =>
        analyzer := analyzeRoot analyzer U [] d
      | .scoped _ U _ _ _ _ Γ _ _ _ d =>
        analyzer := analyzeRoot analyzer U Γ d
    let tAn ← IO.monoMsNow
    if prof then IO.eprintln s!"[PROF] analyzeRoot={tAn - tPhase1End}ms"
    let plan := selectSharedFacts analyzer
    let tSel ← IO.monoMsNow
    if prof then IO.eprintln s!"[PROF] selectSharedFacts={tSel - tAn}ms lemmas={plan.lemmas.size} totalHoisted={plan.totalHoisted} outlined={plan.outlinedCount}"
    planCanonical := plan.totalCanonicalFacts
    planAgreed := plan.contextAgreed
    planExtraDeriv := plan.extraDerivVars
    for spec in plan.lemmas do
      if derivUsesNatCert spec.deriv then
        postCertLemmas := postCertLemmas.push spec
      else
        preCertLemmas := preCertLemmas.push spec
    let tSplit ← IO.monoMsNow
    if prof then IO.eprintln s!"[PROF] split={tSplit - tSel}ms pre={preCertLemmas.size} post={postCertLemmas.size}"
  -- Pass A: Emit shared facts that do not cite any `isNat*` certificate.
  let tPassA0 ← IO.monoMsNow
  let mut idxA : Nat := 0
  for spec in preCertLemmas do
    let tL0 ← IO.monoMsNow
    let envCur : Kernel.TheoremSignature := fun i => rulesArr[i]?
    match compileLocalLemmaDAG spec lemmaTable natMode natCertTable with
    | .error e =>
      let tL1 ← IO.monoMsNow
      if prof && tL1 - tL0 > 500 then
        IO.eprintln s!"[PROF] PassA[{idxA}] ERR {tL1 - tL0}ms base={spec.boundArgCount} k={spec.key.ctx.length} wb={spec.worldBound}: {e}"
      skippedLemmas := skippedLemmas + 1
    | .ok (c, cCounts) =>
      let tL1 ← IO.monoMsNow
      if prof && tL1 - tL0 > 500 then
        IO.eprintln s!"[PROF] PassA[{idxA}] OK {tL1 - tL0}ms nodes={c.dag.nodes.size} bound={spec.boundArgCount + c.numDummies}"
      let totalBound := spec.boundArgCount + c.numDummies
      if totalBound > ProofEncoding.maxBoundVars then
        skippedLemmas := skippedLemmas + 1
      else
        let dummySorts := Array.replicate c.numDummies exprSortIdx
        let tE0 ← IO.monoMsNow
        match DAGProofEncoding.encodeDAGPruned envCur spec.decl dummySorts c.dag c.root with
        | .error encErr =>
          if prof then IO.eprintln s!"[PROF] PassA[{idxA}] SKIP_ENC: {encErr}"
          skippedLemmas := skippedLemmas + 1
        | .ok result =>
          let tE1 ← IO.monoMsNow
          if result.heapSize ≥ stockMm0cHeapLimit then
            if prof then IO.eprintln s!"[PROF] PassA[{idxA}] SKIP_HEAP heap={result.heapSize} cmds={result.proof.length} enc={tE1 - tE0}ms"
            skippedLemmas := skippedLemmas + 1
          else
            let result' :=
              match ProofEncoding.declarationShared spec.decl with
              | .ok shEntry =>
                if Statements.theoremDecl tables.terms shEntry == some spec.decl then
                  { result with entry := shEntry }
                else result
              | .error _ => result
            match builder.pushLocal result' with
            | .error pushErr =>
              if prof then IO.eprintln s!"[PROF] PassA[{idxA}] SKIP_PUSH heap={result.heapSize} enc={tE1 - tE0}ms: {pushErr}"
              skippedLemmas := skippedLemmas + 1
            | .ok b' =>
              if prof && (tL1 - tL0 > 500 || tE1 - tE0 > 500) then
                IO.eprintln s!"[PROF] PassA[{idxA}] PUSHED heap={result.heapSize} cmds={result.proof.length} enc={tE1 - tE0}ms"
              let ruleIdx := rulesArr.size
              builder := b'
              rulesArr := rulesArr.push spec.decl
              lemmaTable := lemmaTable.insert spec.key {
                ruleIdx := ruleIdx
                U := spec.key.U
                worldFacts := spec.worldFacts
                worldBound := spec.worldBound
                k := spec.key.ctx.length
                hasBinders := spec.hasBinders
                canonArgTys := spec.canonArgTys
                gIdx := spec.gIdx
                yStart := spec.yStart
                m := spec.m
                tL := spec.tL
                tR := spec.tR
                tT := spec.tT
              }
              totalCiteCounts := mergeCiteCounts totalCiteCounts cCounts
              emittedLemmas := emittedLemmas + 1
              localCmds := localCmds + result.proof.length
              localApps := localApps + result.applications
              if exceededEmitLimit maxEmitCmds localCmds then
                IO.eprintln s!"DECLINE: {emitLimitMsg maxEmitCmds "in local lemmas"}"
                return 2
    idxA := idxA + 1
  if prof then
    let tPassA1 ← IO.monoMsNow
    IO.eprintln s!"[PROF] PassA done={tPassA1 - tPassA0}ms emitted={emittedLemmas} skipped={skippedLemmas}"
  preCertLemmas := #[]
  -- Pass B: Emit self-certified `isNat*` local MM0 theorems (0x0E) in strict dependency order,
  -- citing Pass-A shared facts.
  for cert in certStore.certs do
    let certLbl := s!"nat_cert[{cert.key.opName}]"
    let envCur : Kernel.TheoremSignature := fun i => rulesArr[i]?
    let tC0 ← IO.monoMsNow
    if prof then IO.eprintln s!"[PROF] start {certLbl} wfs={cert.worldFacts.length} deps={cert.depKeys.length}"
    match compileNatOpCertDAG cert natCertTable lemmaTable natMode with
    | .error e => return ← emitCompileError certLbl e
    | .ok (decl, H_c, c, cCounts) =>
      let tC1 ← IO.monoMsNow
      if prof then IO.eprintln s!"[PROF] {certLbl} compile={tC1 - tC0}ms nodes={c.dag.nodes.size} H_c={H_c} dummies={c.numDummies}"
      let totalBound := H_c + c.numDummies
      if totalBound > ProofEncoding.maxBoundVars then
        IO.eprintln s!"DECLINE: {certLbl}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {totalBound} needed"
        return 2
      let dummySorts := Array.replicate c.numDummies exprSortIdx
      let result ← match DAGProofEncoding.encodeDAGPruned envCur decl dummySorts c.dag c.root with
        | .ok v => pure v
        | .error e =>
          if ProofEncoding.isFormatLimitError e then
            IO.eprintln s!"DECLINE: {certLbl}: {e}"; return 2
          else
            IO.eprintln s!"PRODUCER-ERROR: {certLbl}: {e}"; return 3
      let tC2 ← IO.monoMsNow
      if prof then IO.eprintln s!"[PROF] {certLbl} encode={tC2 - tC1}ms cmds={result.proof.length} heap={result.heapSize}"
      if let .error (.declined e) := checkMm0cHeapLimit certLbl result then
        IO.eprintln s!"DECLINE: {e}"; return 2
      let result' :=
        match ProofEncoding.declarationShared decl with
        | .ok shEntry =>
          if Statements.theoremDecl tables.terms shEntry == some decl then
            { result with entry := shEntry }
          else result
        | .error _ => result
      builder ← match builder.pushLocal result' with
        | .ok b' => pure b'
        | .error e => IO.eprintln s!"PRODUCER-ERROR: {certLbl}: {e}"; return 3
      let ruleIdx := rulesArr.size
      rulesArr := rulesArr.push decl
      natCertTable := natCertTable.insert cert.key {
        key := cert.key
        ruleIdx := ruleIdx
        worldBound := H_c
        depKeys := cert.depKey?.toList ++ cert.depKeys
        worldFacts := cert.worldFacts
      }
      totalCiteCounts := mergeCiteCounts totalCiteCounts cCounts
      localCmds := localCmds + result.proof.length
      localApps := localApps + result.applications
      IO.println s!"NAT_CERT\t{cert.key.opName}\tcommands={result.proof.length}\tapplications={result.applications}\theap={result.heapSize}\tbound={result.boundCount}"
      (← IO.getStdout).flush
      if exceededEmitLimit maxEmitCmds localCmds then
        IO.eprintln s!"DECLINE: {emitLimitMsg maxEmitCmds s!"in {certLbl}"}"
        return 2
  -- Pass B2: Emit self-certified `isStrLit` local MM0 theorem (0x0E), if certified.
  if let some strCert := certStore.strCert? then
    let certLbl := "str_cert[isStrLit]"
    let envCur : Kernel.TheoremSignature := fun i => rulesArr[i]?
    match compileStrLitCertDAG strCert natCertTable lemmaTable natMode with
    | .error e => return ← emitCompileError certLbl e
    | .ok (decl, H_c, c, cCounts) =>
      let totalBound := H_c + c.numDummies
      if totalBound > ProofEncoding.maxBoundVars then
        IO.eprintln s!"DECLINE: {certLbl}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {totalBound} needed"
        return 2
      let dummySorts := Array.replicate c.numDummies exprSortIdx
      let result ← match DAGProofEncoding.encodeDAGPruned envCur decl dummySorts c.dag c.root with
        | .ok v => pure v
        | .error e =>
          if ProofEncoding.isFormatLimitError e then
            IO.eprintln s!"DECLINE: {certLbl}: {e}"; return 2
          else
            IO.eprintln s!"PRODUCER-ERROR: {certLbl}: {e}"; return 3
      if let .error (.declined e) := checkMm0cHeapLimit certLbl result then
        IO.eprintln s!"DECLINE: {e}"; return 2
      let result' :=
        match ProofEncoding.declarationShared decl with
        | .ok shEntry =>
          if Statements.theoremDecl tables.terms shEntry == some decl then
            { result with entry := shEntry }
          else result
        | .error _ => result
      builder ← match builder.pushLocal result' with
        | .ok b' => pure b'
        | .error e => IO.eprintln s!"PRODUCER-ERROR: {certLbl}: {e}"; return 3
      let ruleIdx := rulesArr.size
      rulesArr := rulesArr.push decl
      emittedStrCert? := some {
        ruleIdx := ruleIdx
        worldBound := H_c
        worldFacts := strCert.worldFacts
      }
      totalCiteCounts := mergeCiteCounts totalCiteCounts cCounts
      localCmds := localCmds + result.proof.length
      localApps := localApps + result.applications
      IO.println s!"STR_CERT\tisStrLit\tcommands={result.proof.length}\tapplications={result.applications}\theap={result.heapSize}\tbound={result.boundCount}"
      (← IO.getStdout).flush
      if exceededEmitLimit maxEmitCmds localCmds then
        IO.eprintln s!"DECLINE: {emitLimitMsg maxEmitCmds s!"in {certLbl}"}"
        return 2
  certStore := {}
  -- Pass C: Emit shared facts that cite `isNat*` or `isStrLit` certificates.
  for spec in postCertLemmas do
    let envCur : Kernel.TheoremSignature := fun i => rulesArr[i]?
    match compileLocalLemmaDAG spec lemmaTable natMode natCertTable emittedStrCert? with
    | .error _ =>
      skippedLemmas := skippedLemmas + 1
    | .ok (c, cCounts) =>
      let totalBound := spec.boundArgCount + c.numDummies
      if totalBound > ProofEncoding.maxBoundVars then
        skippedLemmas := skippedLemmas + 1
      else
        let dummySorts := Array.replicate c.numDummies exprSortIdx
        match DAGProofEncoding.encodeDAGPruned envCur spec.decl dummySorts c.dag c.root with
        | .error _ =>
          skippedLemmas := skippedLemmas + 1
        | .ok result =>
          if result.heapSize ≥ stockMm0cHeapLimit then
            skippedLemmas := skippedLemmas + 1
          else
            let result' :=
              match ProofEncoding.declarationShared spec.decl with
              | .ok shEntry =>
                if Statements.theoremDecl tables.terms shEntry == some spec.decl then
                  { result with entry := shEntry }
                else result
              | .error _ => result
            match builder.pushLocal result' with
            | .error _ =>
              skippedLemmas := skippedLemmas + 1
            | .ok b' =>
              let ruleIdx := rulesArr.size
              builder := b'
              rulesArr := rulesArr.push spec.decl
              lemmaTable := lemmaTable.insert spec.key {
                ruleIdx := ruleIdx
                U := spec.key.U
                worldFacts := spec.worldFacts
                worldBound := spec.worldBound
                k := spec.key.ctx.length
                hasBinders := spec.hasBinders
                canonArgTys := spec.canonArgTys
                gIdx := spec.gIdx
                yStart := spec.yStart
                m := spec.m
                tL := spec.tL
                tR := spec.tR
                tT := spec.tT
              }
              totalCiteCounts := mergeCiteCounts totalCiteCounts cCounts
              emittedLemmas := emittedLemmas + 1
              localCmds := localCmds + result.proof.length
              localApps := localApps + result.applications
              if exceededEmitLimit maxEmitCmds localCmds then
                IO.eprintln s!"DECLINE: {emitLimitMsg maxEmitCmds "in local lemmas"}"
                return 2
  if useSharedFacts && planCanonical > 0 then
    IO.println s!"SHARED_PLAN\tcanonical={planCanonical}\tlemmas={emittedLemmas}\tskipped={skippedLemmas}\tlocal_cmds={localCmds}\tlocal_apps={localApps}\tagreed={planAgreed}\textra_deriv_vars={planExtraDeriv}"
    (← IO.getStdout).flush
  -- Phase 3: Emit all public theorems in exact order, citing earlier local theorems.
  let mut totalEmitCmds : Nat := localCmds
  let pushCompiled (b : ProofEncoding.Builder) (envCur : Kernel.TheoremSignature) (label : String)
      (bound : Nat) (facts : List Kernel.Preterm) (concl : Kernel.Preterm)
      (c : CompiledProjDAG) : ExceptT WriteError IO (ProofEncoding.Builder × Kernel.TheoremDecl × Nat) := do
    let totalBound := bound + c.numDummies
    if totalBound > ProofEncoding.maxBoundVars then
      throw (.declined s!"{label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {totalBound} needed")
    let dummySorts := Array.replicate c.numDummies exprSortIdx
    let decl : Kernel.TheoremDecl := ⟨pubCtx bound, facts, concl⟩
    let result ← match DAGProofEncoding.encodeDAGPruned envCur decl dummySorts c.dag c.root with
      | .ok v => pure v
      | .error e => throw (classifyEncodeError label e)
    if let .error err := checkMm0cHeapLimit label result then throw err
    let rec deepEqStackNeed (fuel : Nat) (t : Kernel.Preterm) : Nat :=
      match fuel, t with
      | 0, _ => 10000
      | fuel' + 1, .app f a =>
          match ProofEncoding.splitUnifySpineAux (.app f a) [] with
          | none => 10000
          | some (_, args) =>
              let overhead := if args.length ≤ 1 then 0 else 2 * (args.length - 1)
              args.foldl (fun acc x => max acc (overhead + deepEqStackNeed fuel' x)) overhead
      | _, _ => 0
    let safeSharedUnify :=
      deepEqStackNeed 600 decl.conclusion ≤ 400 &&
      decl.hypotheses.all (fun h => deepEqStackNeed 600 h ≤ 400)
    let result' :=
      if useSharedFacts && safeSharedUnify then
        match ProofEncoding.declarationShared decl with
        | .ok shEntry =>
          if Statements.theoremDecl tables.terms shEntry == some decl then
            { result with entry := shEntry }
          else result
        | .error _ => result
      else result
    let b' ← match b.push result' with
      | .ok v => pure v
      | .error e => throw (.producerError s!"{label}: {e}")
    IO.println s!"BINARY\t{label}\tcommands={result.proof.length}\tapplications={result.applications}\tshared={result.shared}\theap={result.heapSize}\tbound={result.boundCount}"
    (← IO.getStdout).flush
    return (b', decl, result.proof.length)
  for task in tasks do
    let envCur : Kernel.TheoremSignature := fun i => rulesArr[i]?
    match task with
    | .closed label U bound facts concl l r A d =>
      match compileProjDerivDAGWithLemmas U bound facts l r A d lemmaTable natMode natCertTable emittedStrCert? with
      | .error e => return ← emitCompileError label e
      | .ok (c, cCounts) =>
        match ← (pushCompiled builder envCur label bound facts concl c).run with
        | .ok (b', decl, nCmds) =>
          builder := b'
          rulesArr := rulesArr.push decl
          totalCiteCounts := mergeCiteCounts totalCiteCounts cCounts
          totalEmitCmds := totalEmitCmds + nCmds
          if exceededEmitLimit maxEmitCmds totalEmitCmds then
            IO.eprintln s!"DECLINE: {emitLimitMsg maxEmitCmds s!"at '{label}'"}"
            return 2
        | .error (.declined e) => IO.eprintln s!"DECLINE: {e}"; return 2
        | .error (.producerError e) => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .scoped label U H bound facts concl Γ l r A d =>
      match compileProjDerivDAGInScopeWithLemmas U H bound facts Γ l r A d lemmaTable natMode natCertTable emittedStrCert? with
      | .error e => return ← emitCompileError label e
      | .ok (c, cCounts) =>
        match ← (pushCompiled builder envCur label bound facts concl c).run with
        | .ok (b', decl, nCmds) =>
          builder := b'
          rulesArr := rulesArr.push decl
          totalCiteCounts := mergeCiteCounts totalCiteCounts cCounts
          totalEmitCmds := totalEmitCmds + nCmds
          if exceededEmitLimit maxEmitCmds totalEmitCmds then
            IO.eprintln s!"DECLINE: {emitLimitMsg maxEmitCmds s!"at '{label}'"}"
            return 2
        | .error (.declined e) => IO.eprintln s!"DECLINE: {e}"; return 2
        | .error (.producerError e) => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
  if useSharedFacts && planCanonical > 0 then
    let totalCites := totalCiteCounts.fold (fun acc _ v => acc + v) 0
    let citedLemmas := totalCiteCounts.size
    let maxCites := totalCiteCounts.fold (fun acc _ v => max acc v) 0
    IO.println s!"SHARED_FACTS\tcanonical={planCanonical}\tlemmas={emittedLemmas}\tskipped={skippedLemmas}\tlocal_cmds={localCmds}\tlocal_apps={localApps}\ttotal_cites={totalCites}\tcited_lemmas={citedLemmas}\tmax_cites={maxCites}\tagreed={planAgreed}\textra_deriv_vars={planExtraDeriv}"
    (← IO.getStdout).flush
  let emitted ← match builder.finish with
    | .ok data => pure data
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
  let axLevels ← match replayProjClaims natMode dOf emitted stmts allowExtNatOps with
    | .ok lvls => pure lvls
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
  if let .verify := mode then
    let spec ← match joinedProjStatementsWithLevels natMode stmts (lookupAxiomLevel axLevels) allowExtNatOps with
      | .ok s => pure s
      | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    let binary := dest / "out.mmb"
    let statement := dest / "out_joined.mm0"
    if (← binary.pathExists) || (← statement.pathExists) then
      IO.eprintln "PRODUCER-ERROR: verification output already exists"; return 3
    IO.FS.createDirAll dest
    IO.FS.writeFile statement spec
    IO.FS.writeBinFile binary emitted
    if let .error e ← stockCheck binary spec then
      IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    let noun := if stmts.length == 1 then "declaration" else "declarations"
    IO.println s!"ACCEPT: stock mm0-c and licenses verified {stmts.length} {noun} ({emitted.size} MMB bytes)"
  else
    IO.FS.writeBinFile dest emitted
    IO.println s!"EMITTED: {emitted.size} MMB bytes, pending independent specification check"
  return 0

/-- The direct writer consumes exactly the same constructive witness as
the MM1 route. A candidate becomes a verified output only after checking
the decoded public statements, their licenses, and the stock verifier.
Supports `alpha.mm0` (45/82), `proj.mm0` (59/109), `natlit.mm0` (84/172),
`strlit.mm0` (93/188), and `natops.mm0` (114/242) base binaries. -/
def produceMMB (basePath inputPath dest : System.FilePath)
    (fuel : Nat) (stepBudget : Nat) (maxEmitCmds : Nat) (mode : BinaryMode)
    (forceProj : Bool := false) (forceNatLit : Bool := false) (forceStrLit : Bool := false)
    (forceNatOps : Bool := false) (maxStrLen : Nat := maxStrLitLen)
    (useSharedFacts : Bool := true) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile inputPath
  let (tables, source) ← match ← readCheckedMMB basePath with
    | .ok v => pure v
    | .error e => IO.eprintln s!"PRODUCER-ERROR: base MMB invalid: {e}"; return 3
  let (sig,rules) ← match readExtendedTheory tables with
    | .ok v => pure v
    | .error e => IO.eprintln s!"PRODUCER-ERROR: base theory invalid: {e}"; return 3
  let baseKind := detectBaseKind tables
  match baseKind with
  | .natops =>
    match checkNatOpsBaseInventory tables sig rules with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok () => pure ()
  | .strlit =>
    match checkStrLitBaseInventory tables sig rules with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok () => pure ()
  | .natlit =>
    match checkNatLitBaseInventory tables sig rules with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok () => pure ()
  | .proj =>
    match checkProjBaseInventory tables sig rules with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok () => pure ()
  | .alpha =>
    match checkBaseInventory tables sig rules with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok () => pure ()
  unless source.all (fun s => !s.isLocal && s.statement.kind != .theoremDecl) do
    IO.eprintln "PRODUCER-ERROR: expected a public axiom base"; return 3
  let rules := rules.toArray
  let env : Kernel.TheoremSignature := fun i => rules[i]?
  if forceNatOps then
    if baseKind != .natops then
      IO.eprintln "PRODUCER-ERROR: --natops requires the natops base binary (natops.mm0)"; return 3
    return ← produceProjMMB (.compact maxNatLitInputDigits maxStrLen) tables source rules bytes dest fuel stepBudget maxEmitCmds mode useSharedFacts true
  if forceStrLit then
    if baseKind != .strlit then
      IO.eprintln "PRODUCER-ERROR: --strlit requires the strlit base binary (strlit.mm0)"; return 3
    return ← produceProjMMB (.compact maxNatLitInputDigits maxStrLen) tables source rules bytes dest fuel stepBudget maxEmitCmds mode useSharedFacts false
  if forceNatLit then
    if baseKind != .natlit then
      IO.eprintln "PRODUCER-ERROR: --natlit requires the natlit base binary (natlit.mm0)"; return 3
    return ← produceProjMMB (.compactNat maxNatLitInputDigits) tables source rules bytes dest fuel stepBudget maxEmitCmds mode useSharedFacts false
  if baseKind == .natops then
    return ← produceProjMMB (.compact maxNatLitInputDigits maxStrLen) tables source rules bytes dest fuel stepBudget maxEmitCmds mode useSharedFacts true
  if baseKind == .strlit then
    return ← produceProjMMB (.compact maxNatLitInputDigits maxStrLen) tables source rules bytes dest fuel stepBudget maxEmitCmds mode useSharedFacts false
  if baseKind == .natlit then
    return ← produceProjMMB (.compactNat maxNatLitInputDigits) tables source rules bytes dest fuel stepBudget maxEmitCmds mode useSharedFacts false
  let isProjBase := baseKind == .proj
  if forceProj then
    if !isProjBase then
      IO.eprintln "PRODUCER-ERROR: --proj requires the projection base binary (proj.mm0)"; return 3
    return ← produceProjMMB (.unary natLitUnaryBound) tables source rules bytes dest fuel stepBudget maxEmitCmds mode useSharedFacts
  if isProjBase then
    match decodeBytes bytes with
    | .declined _ => return ← produceProjMMB (.unary natLitUnaryBound) tables source rules bytes dest fuel stepBudget maxEmitCmds mode useSharedFacts
    | _ => pure ()
  let mut parse := #[]
  let mut recon := #[]
  let mut translate := #[]
  let mut lower := #[]
  let mut pack := #[]
  let mut total := #[]
  let mut emitted := ByteArray.empty
  let mut expected := []
  let mut savedVOf : BlockMap := fun _ => none
  let iters := match mode with | .bench n => n | _ => 0
  for i in [:iters+1] do
    let start ← IO.monoNanosNow
    let exp ← match decodeBytes bytes with
      | .ok e => pure e
      | .declined r => IO.eprintln s!"DECLINE: {r}"; return 2
      | .rejected r => IO.eprintln s!"REJECT: {r}"; return 1
    let blocks ← match admitInductBlocks5a exp.decls with
      | .ok bs => pure bs
      | .error (.declined r) => IO.eprintln s!"DECLINE: {r}"; return 2
      | .error (.rejected r) => IO.eprintln s!"REJECT: {r}"; return 1
    let vOf := blockMapOfList blocks
    let ⟨stmts,hstmts⟩ ← match buildDeclStatementsWithBlocksProof vOf exp.decls with
      | .ok s => pure s
      | .error (.declined e) => IO.eprintln s!"DECLINE: {e}"; return 2
      | .error (.rejected e) => IO.eprintln s!"REJECT: {e}"; return 1
    if let .error reason := checkStatementsBoundLimit stmts then
      IO.eprintln s!"DECLINE: {reason}"; return 2
    if i == 0 then
      expected := stmts
      savedVOf := vOf
    let parsed ← IO.monoNanosNow
    let builder ← match ProofEncoding.Builder.start tables source with
      | .ok v => pure v
      | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    let ready ← IO.monoNanosNow
    let acc ← match ← (foldReconstructed vOf exp.decls stmts hstmts fuel stepBudget
        {writer := builder} (writeEntry env maxEmitCmds (i == 0))).run with
      | .ok (.ok a) => pure a
      | .ok (.error d) =>
        (← IO.getStdout).flush
        IO.eprintln s!"DECLINE: {formatBudgetDecline fuel stepBudget d.toString}"
        (← IO.getStderr).flush; return 2
      | .error (.declined e) => (← IO.getStdout).flush; IO.eprintln s!"DECLINE: {e}"; (← IO.getStderr).flush; return 2
      | .error (.producerError e) => (← IO.getStdout).flush; IO.eprintln s!"PRODUCER-ERROR: {e}"; (← IO.getStderr).flush; return 3
    let encoded ← IO.monoNanosNow
    let buf ← match acc.writer.finish with
      | .ok data => pure data
      | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    let done ← IO.monoNanosNow
    if i == 0 then
      emitted := buf
    else
      unless buf == emitted do
        IO.eprintln "PRODUCER-ERROR: nondeterministic binary"; return 3
      parse := parse.push (parsed - start)
      recon := recon.push (encoded - ready - acc.mapped - acc.lowered - acc.packed)
      translate := translate.push acc.mapped
      lower := lower.push acc.lowered
      pack := pack.push ((ready - parsed) + acc.packed + (done - encoded))
      total := total.push (done - start)
  if iters > 0 then
    reportTiming "decode_and_statements" parse
    reportTiming "reconstruct" recon
    reportTiming "transport_and_extract" translate
    reportTiming "proof_commands" lower
    reportTiming "mmb_layout" pack
    reportTiming "produce_in_memory" total
  let axLevels ← match replayClaimsOnBase isProjBase savedVOf emitted expected with
    | .ok lvls => pure lvls
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
  if let .verify := mode then
    let spec ← match joinedStatementsWithLevelsOnBase isProjBase expected (lookupAxiomLevel axLevels) with
      | .ok s => pure s
      | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    let binary := dest / "out.mmb"
    let statement := dest / "out_joined.mm0"
    if (← binary.pathExists) || (← statement.pathExists) then
      IO.eprintln "PRODUCER-ERROR: verification output already exists"; return 3
    IO.FS.createDirAll dest
    IO.FS.writeFile statement spec
    IO.FS.writeBinFile binary emitted
    if let .error e ← stockCheck binary spec then
      IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    let noun := if expected.length == 1 then "declaration" else "declarations"
    IO.println s!"ACCEPT: stock mm0-c and licenses verified {expected.length} {noun} ({emitted.size} MMB bytes)"
  else
    IO.FS.writeBinFile dest emitted
    IO.println s!"EMITTED: {emitted.size} MMB bytes, pending independent specification check"
  return 0

private def binaryCommand (base input output : String) (fuel stepBudget maxEmitCmds : Nat)
    (mode : BinaryMode) (forceProj : Bool := false) (forceNatLit : Bool := false)
    (forceStrLit : Bool := false) (forceNatOps : Bool := false) (maxStrLen : Nat := maxStrLitLen)
    (useSharedFacts : Bool := true) :
    IO UInt32 := do
  try produceMMB base input output fuel stepBudget maxEmitCmds mode forceProj forceNatLit forceStrLit forceNatOps maxStrLen useSharedFacts
  catch e =>
    IO.eprintln s!"PRODUCER-ERROR: {e}"
    return 3

/-- Parse optional `--fuel N`, `--budget M`, `--max-emit-cmds C`, `--max-str-len L`,
and `--no-shared-facts` flags preceding positional arguments. -/
private def parseFuelBudgetOpts : List String → Nat → Nat → Nat → Nat → Bool →
    Except String (Nat × Nat × Nat × Nat × Bool × List String)
  | "--fuel" :: fuelStr :: rest, _, budget, maxEmit, maxStr, shared =>
    match fuelStr.toNat? with
    | some f => parseFuelBudgetOpts rest f budget maxEmit maxStr shared
    | none => .error s!"invalid fuel '{fuelStr}'"
  | "--budget" :: budgetStr :: rest, fuel, _, maxEmit, maxStr, shared =>
    match budgetStr.toNat? with
    | some b => parseFuelBudgetOpts rest fuel b maxEmit maxStr shared
    | none => .error s!"invalid budget '{budgetStr}'"
  | "--max-emit-cmds" :: emitStr :: rest, fuel, budget, _, maxStr, shared =>
    match emitStr.toNat? with
    | some c => parseFuelBudgetOpts rest fuel budget c maxStr shared
    | none => .error s!"invalid max-emit-cmds '{emitStr}'"
  | "--max-str-len" :: lenStr :: rest, fuel, budget, maxEmit, _, shared =>
    match lenStr.toNat? with
    | some n => parseFuelBudgetOpts rest fuel budget maxEmit n shared
    | none => .error s!"invalid max-str-len '{lenStr}'"
  | "--no-shared-facts" :: rest, fuel, budget, maxEmit, maxStr, _ =>
    parseFuelBudgetOpts rest fuel budget maxEmit maxStr false
  | rest, fuel, budget, maxEmit, maxStr, shared => .ok (fuel, budget, maxEmit, maxStr, shared, rest)

private def parseFuelBudget (args : List String) (fuel budget : Nat) :
    Except String (Nat × Nat × List String) :=
  (parseFuelBudgetOpts args fuel budget defaultMaxFileEmitCmds maxStrLitLen true).map
    fun (f, b, _, _, _, r) => (f, b, r)

private def parseMaxStrLenOpt : List String → Nat → Except String (Nat × List String)
  | "--max-str-len" :: lenStr :: rest, _ =>
    match lenStr.toNat? with
    | some n => parseMaxStrLenOpt rest n
    | none => .error s!"invalid max-str-len '{lenStr}'"
  | rest, maxStr => .ok (maxStr, rest)

/-- Independent inductive & quotient admission check (ordinary, mutual, and nested via
`admitProjInductBlocksSpec`) without requiring an MMB receipt or theorem reconstruction. -/
private def admitInductsOnly (mode : LitMode) (inputPath : System.FilePath) (fuel : Nat) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile inputPath
  match decodeProjBytesWith mode bytes with
  | .declined r => IO.eprintln s!"DECLINE: {r}"; return 2
  | .rejected r => IO.eprintln s!"REJECT: {r}"; return 1
  | .ok pexp =>
      let blocks ← match admitProjInductBlocksSpec pexp.decls fuel with
        | .ok bs => pure bs
        | .error (.declined r) => IO.eprintln s!"DECLINE: {r}"; return 2
        | .error (.rejected r) => IO.eprintln s!"REJECT: {r}"; return 1
      let nNested := blocks.countP (fun (_, d) => d.norig < d.ntypes)
      let nMutual := blocks.countP (fun (_, d) => d.norig > 1)
      let nQuots := pexp.decls.countP (fun d => match d with | .quot _ => true | _ => false)
      IO.println s!"INDUCTIVES ADMITTED (other declarations not checked in this mode): {blocks.length} inductive blocks ({nNested} nested, {nMutual} mutual) and {nQuots} quot blocks across {pexp.decls.length} declarations"
      return 0

private def parseAdmitOpts : List String → Nat → Nat → Except String (Nat × Nat × List String)
  | "--fuel" :: fStr :: rest, _, maxStr =>
    match fStr.toNat? with
    | some n => parseAdmitOpts rest n maxStr
    | none => .error s!"invalid fuel '{fStr}'"
  | "--max-str-len" :: lenStr :: rest, fuel, _ =>
    match lenStr.toNat? with
    | some n => parseAdmitOpts rest fuel n
    | none => .error s!"invalid max-str-len '{lenStr}'"
  | rest, fuel, maxStr => .ok (fuel, maxStr, rest)

private def printUsage : IO Unit := do
  IO.eprintln "PRODUCER-ERROR: invalid arguments"
  IO.eprintln "usage: arena_mm0.lean --prove [--fuel N] [--budget M] BASE.mmb INPUT.ndjson OUTPUT.mm1"
  IO.eprintln "   or: arena_mm0.lean [--proj | --natlit | --strlit | --natops] --prove-mmb [--fuel N] [--budget M] [--max-emit-cmds C] [--max-str-len L] [--no-shared-facts] BASE.mmb INPUT.ndjson OUTPUT.mmb"
  IO.eprintln "   or: arena_mm0.lean [--proj | --natlit | --strlit | --natops] --replay-claims [--max-str-len L] BINARY.mmb INPUT.ndjson"
  IO.eprintln "   or: arena_mm0.lean [--proj | --natlit | --strlit | --natops] --verify-mmb [--fuel N] [--budget M] [--max-emit-cmds C] [--max-str-len L] [--no-shared-facts] BASE.mmb INPUT.ndjson WORKDIR"
  IO.eprintln "   or: arena_mm0.lean [--proj | --natlit | --strlit | --natops] --admit-inducts [--fuel N] [--max-str-len L] INPUT.ndjson"
  IO.eprintln "   or: arena_mm0.lean --bench-mmb BASE.mmb INPUT.ndjson OUTPUT.mmb ITERS"
  IO.eprintln "   or: arena_mm0.lean --verify [--fuel N] [--budget M] BASE.mmb CORE.mm0 ALPHA.mm0 INPUT.ndjson WORKDIR"
  IO.eprintln "   or: arena_mm0.lean --spec BINARY.mmb SPEC.mm0 INPUT.ndjson"
  IO.eprintln "   or: arena_mm0.lean [--proj | --natlit | --strlit | --natops] --check-license [--max-str-len L] BINARY.mmb INPUT.ndjson"
  IO.eprintln "   or: arena_mm0.lean --test-producer-error INPUT.ndjson"
  IO.eprintln "   or: arena_mm0.lean --test-crash-guard"
  IO.eprintln "   or: arena_mm0.lean --bench BASE.mmb INPUT.ndjson CORE.mm0 ALPHA.mm0 WORKDIR ITERS"

private def runWorker (args : List String) : IO UInt32 := do
  match args with
  | ["--internal-simulate-crash"] =>
    IO.eprintln "INTERNAL PANIC: out of memory (simulated crash-guard test)"
    return 1
  | "--natops" :: "--admit-inducts" :: rest | "--strlit" :: "--admit-inducts" :: rest =>
    match parseAdmitOpts rest 256 maxStrLitLen with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, maxStr, [input]) => admitInductsOnly (.compact maxNatLitInputDigits maxStr) input fuel
    | .ok _ => printUsage; return 3
  | "--natlit" :: "--admit-inducts" :: rest =>
    match parseAdmitOpts rest 256 maxStrLitLen with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, _, [input]) => admitInductsOnly (.compactNat maxNatLitInputDigits) input fuel
    | .ok _ => printUsage; return 3
  | "--proj" :: "--admit-inducts" :: rest =>
    match parseAdmitOpts rest 256 maxStrLitLen with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, _, [input]) => admitInductsOnly (.unary natLitUnaryBound) input fuel
    | .ok _ => printUsage; return 3
  | "--admit-inducts" :: rest =>
    match parseAdmitOpts rest 256 maxStrLitLen with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, maxStr, [input]) => admitInductsOnly (.compact maxNatLitInputDigits maxStr) input fuel
    | .ok _ => printUsage; return 3
  | "--natops" :: "--replay-claims" :: rest =>
    match parseMaxStrLenOpt rest maxStrLitLen with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (maxStr, [binary, input]) => replayPublicClaims binary input false false false true maxStr
    | .ok _ => printUsage; return 3
  | "--strlit" :: "--replay-claims" :: rest =>
    match parseMaxStrLenOpt rest maxStrLitLen with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (maxStr, [binary, input]) => replayPublicClaims binary input false false true false maxStr
    | .ok _ => printUsage; return 3
  | ["--natlit", "--replay-claims", binary, input] => replayPublicClaims binary input false true false false
  | ["--proj", "--replay-claims", binary, input] => replayPublicClaims binary input true false false false
  | "--replay-claims" :: rest =>
    match parseMaxStrLenOpt rest maxStrLitLen with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (maxStr, [binary, input]) => replayPublicClaims binary input false false false false maxStr
    | .ok _ => printUsage; return 3
  | "--natops" :: "--prove-mmb" :: rest =>
    match parseFuelBudgetOpts rest 512 defaultArenaStepBudget defaultMaxFileEmitCmds maxStrLitLen true with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, budget, maxEmit, maxStr, shared, [base, input, output]) =>
      binaryCommand base input output fuel budget maxEmit .emit false false false true maxStr shared
    | .ok _ => printUsage; return 3
  | "--strlit" :: "--prove-mmb" :: rest =>
    match parseFuelBudgetOpts rest 512 defaultArenaStepBudget defaultMaxFileEmitCmds maxStrLitLen true with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, budget, maxEmit, maxStr, shared, [base, input, output]) =>
      binaryCommand base input output fuel budget maxEmit .emit false false true false maxStr shared
    | .ok _ => printUsage; return 3
  | "--natlit" :: "--prove-mmb" :: rest =>
    match parseFuelBudgetOpts rest 512 defaultArenaStepBudget defaultMaxFileEmitCmds maxStrLitLen true with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, budget, maxEmit, maxStr, shared, [base, input, output]) =>
      binaryCommand base input output fuel budget maxEmit .emit false true false false maxStr shared
    | .ok _ => printUsage; return 3
  | "--proj" :: "--prove-mmb" :: rest =>
    match parseFuelBudgetOpts rest 512 defaultArenaStepBudget defaultMaxFileEmitCmds maxStrLitLen true with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, budget, maxEmit, maxStr, shared, [base, input, output]) =>
      binaryCommand base input output fuel budget maxEmit .emit true false false false maxStr shared
    | .ok _ => printUsage; return 3
  | "--prove-mmb" :: rest =>
    match parseFuelBudgetOpts rest 512 defaultArenaStepBudget defaultMaxFileEmitCmds maxStrLitLen true with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, budget, maxEmit, maxStr, shared, [base, input, output]) =>
      binaryCommand base input output fuel budget maxEmit .emit false false false false maxStr shared
    | .ok _ => printUsage; return 3
  | "--natops" :: "--verify-mmb" :: rest =>
    match parseFuelBudgetOpts rest 512 defaultArenaStepBudget defaultMaxFileEmitCmds maxStrLitLen true with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, budget, maxEmit, maxStr, shared, [base, input, output]) =>
      binaryCommand base input output fuel budget maxEmit .verify false false false true maxStr shared
    | .ok _ => printUsage; return 3
  | "--strlit" :: "--verify-mmb" :: rest =>
    match parseFuelBudgetOpts rest 512 defaultArenaStepBudget defaultMaxFileEmitCmds maxStrLitLen true with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, budget, maxEmit, maxStr, shared, [base, input, output]) =>
      binaryCommand base input output fuel budget maxEmit .verify false false true false maxStr shared
    | .ok _ => printUsage; return 3
  | "--natlit" :: "--verify-mmb" :: rest =>
    match parseFuelBudgetOpts rest 512 defaultArenaStepBudget defaultMaxFileEmitCmds maxStrLitLen true with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, budget, maxEmit, maxStr, shared, [base, input, output]) =>
      binaryCommand base input output fuel budget maxEmit .verify false true false false maxStr shared
    | .ok _ => printUsage; return 3
  | "--proj" :: "--verify-mmb" :: rest =>
    match parseFuelBudgetOpts rest 512 defaultArenaStepBudget defaultMaxFileEmitCmds maxStrLitLen true with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, budget, maxEmit, maxStr, shared, [base, input, output]) =>
      binaryCommand base input output fuel budget maxEmit .verify true false false false maxStr shared
    | .ok _ => printUsage; return 3
  | "--verify-mmb" :: rest =>
    match parseFuelBudgetOpts rest 512 defaultArenaStepBudget defaultMaxFileEmitCmds maxStrLitLen true with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, budget, maxEmit, maxStr, shared, [base, input, output]) =>
      binaryCommand base input output fuel budget maxEmit .verify false false false false maxStr shared
    | .ok _ => printUsage; return 3
  | ["--bench-mmb", base, input, output, iterations] =>
    match iterations.toNat? with
    | some (n+1) => binaryCommand base input output 512 defaultArenaStepBudget defaultMaxFileEmitCmds (.bench (n+1))
    | _ => IO.eprintln "PRODUCER-ERROR: expected a positive iteration count"; return 3
  | "--prove" :: rest =>
    match parseFuelBudget rest 512 defaultArenaStepBudget with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, budget, [base, input, output]) => runProve base input output fuel budget
    | .ok _ => printUsage; return 3
  | "--verify" :: rest =>
    match parseFuelBudget rest 512 defaultArenaStepBudget with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (fuel, budget, [base, core, alpha, input, workDir]) =>
      runVerifyEndToEnd base core alpha input workDir fuel budget
    | .ok _ => printUsage; return 3
  | ["--spec", binary, spec, input] => runSpec binary spec input 512
  | "--natops" :: "--check-license" :: rest =>
    match parseMaxStrLenOpt rest maxStrLitLen with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (maxStr, [binary, input]) => checkBinaryLicenses binary input false false false true maxStr
    | .ok _ => printUsage; return 3
  | "--strlit" :: "--check-license" :: rest =>
    match parseMaxStrLenOpt rest maxStrLitLen with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (maxStr, [binary, input]) => checkBinaryLicenses binary input false false true false maxStr
    | .ok _ => printUsage; return 3
  | ["--natlit", "--check-license", binary, input] => checkBinaryLicenses binary input false true false false
  | ["--proj", "--check-license", binary, input] => checkBinaryLicenses binary input true false false false
  | "--check-license" :: rest =>
    match parseMaxStrLenOpt rest maxStrLitLen with
    | .error e => IO.eprintln s!"PRODUCER-ERROR: {e}"; return 3
    | .ok (maxStr, [binary, input]) => checkBinaryLicenses binary input false false false false maxStr
    | .ok _ => printUsage; return 3
  | ["--test-producer-error", input] => runProducerErrorSelfTest input 512
  | ["--bench", base, input, core, alpha, workDir, itersStr] =>
    match itersStr.toNat? with
    | some iters => runBench base input core alpha workDir iters
    | none => IO.eprintln s!"PRODUCER-ERROR: invalid iters '{itersStr}'"; return 3
  | _ =>
    printUsage
    return 3

private def hasVerdictLine (out : String) (pfx : String) : Bool :=
  (out.splitOn "\n").any fun ln => ln.startsWith pfx

private def hasInternalPanic (out : String) : Bool :=
  (out.splitOn "INTERNAL PANIC").length > 1

private def verdictMatchesExit (isAdmitInducts : Bool) (rc : UInt32) (combined : String) : Bool :=
  if hasInternalPanic combined then false
  else match rc with
    | 0 =>
      if isAdmitInducts then
        hasVerdictLine combined "INDUCTIVES ADMITTED (other declarations not checked in this mode):" &&
          !hasVerdictLine combined "ACCEPT:"
      else
        hasVerdictLine combined "ACCEPT:" ||
        hasVerdictLine combined "EMITTED:" ||
        hasVerdictLine combined "VERIFIED:"
    | 1 => hasVerdictLine combined "REJECT:"
    | 2 => hasVerdictLine combined "DECLINE:"
    | 3 => hasVerdictLine combined "PRODUCER-ERROR:"
    | _ => false

/-- Check whether the supervisor process `parentPid` is still alive (and not a zombie) on Linux
`/proc`. Returns `true` if `/proc` is unavailable on the host OS. -/
private def parentStillAlive (parentPid : UInt32) : IO Bool := do
  if !(← System.FilePath.pathExists "/proc") then
    return true
  let statPath : System.FilePath := s!"/proc/{parentPid}/stat"
  try
    let s ← IO.FS.readFile statPath
    match (s.splitOn ") ").getLast? with
    | some rest => return !(rest.startsWith "Z" || rest.startsWith "X" || rest.startsWith "x")
    | none => return false
  catch _ =>
    return false

private def emitStderr (msg : String) : IO Unit := do
  (← IO.getStdout).flush
  IO.eprintln msg
  (← IO.getStderr).flush

/-- Run the worker in a child process and verify that its exit code matches an explicit verdict
line (converting any unverified exit, OOM panic, or signal death into `PRODUCER-ERROR (3)` so a
crash can never be mistaken for `REJECT (1)`). Passes the supervisor PID so the worker exits
promptly if the supervisor itself is killed. Flushes `stdout` completely before writing `stderr`
so merged `stdout+stderr` redirection never splices diagnostic lines into the final verdict line. -/
private def runSupervised (workerArgs : List String) : IO UInt32 := do
  let app ← IO.appPath
  let myPid ← IO.Process.getPID
  let out ← IO.Process.output {
    cmd := app.toString
    args := ("--internal-worker-parent" :: toString myPid :: workerArgs).toArray
  }
  if !out.stdout.isEmpty then
    IO.print out.stdout
    if !out.stdout.endsWith "\n" then
      IO.print "\n"
  (← IO.getStdout).flush
  if !out.stderr.isEmpty then
    IO.eprint out.stderr
    if !out.stderr.endsWith "\n" then
      IO.eprint "\n"
  (← IO.getStderr).flush
  let combined := out.stdout ++ "\n" ++ out.stderr
  if verdictMatchesExit (workerArgs.contains "--admit-inducts") out.exitCode combined then
    return out.exitCode
  else
    if hasInternalPanic combined then
      emitStderr s!"PRODUCER-ERROR: worker crashed (INTERNAL PANIC, exit code {out.exitCode})"
    else
      emitStderr s!"PRODUCER-ERROR: worker exited with code {out.exitCode} without matching verdict line"
    return 3

private def runWorkerWatched (parentPid : UInt32) (args : List String) : IO UInt32 := do
  let done ← IO.mkRef false
  let watcher : Task (Except IO.Error Unit) ← IO.asTask (prio := .dedicated) do
    while !(← done.get) do
      IO.sleep 10
      if !(← done.get) then
        if !(← parentStillAlive parentPid) then
          (IO.Process.exit 1 : IO Unit)
  try
    let rc ← runWorker args
    done.set true
    let _ ← IO.wait watcher
    return rc
  catch e =>
    done.set true
    let _ ← IO.wait watcher
    throw e

def main (args : List String) : IO UInt32 := do
  match args with
  | "--internal-worker" :: rest => runWorker rest
  | "--internal-worker-parent" :: pidStr :: rest =>
    match pidStr.toNat? with
    | some n => runWorkerWatched n.toUInt32 rest
    | none => runWorker rest
  | ["--test-crash-guard"] =>
    let app ← IO.appPath
    if app.fileName == some "lean" then
      IO.eprintln "PRODUCER-ERROR: --test-crash-guard requires the compiled arenaMM0 executable"
      return 3
    else
      runSupervised ["--internal-simulate-crash"]
  | _ =>
    let app ← IO.appPath
    if app.fileName == some "lean" then
      runWorker args
    else
      runSupervised args
