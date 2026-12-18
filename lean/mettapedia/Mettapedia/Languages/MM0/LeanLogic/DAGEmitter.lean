module

public import Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding
public import Mettapedia.Languages.MM0.LeanLogic.ScopeRebase

/-!
# DAG-Native Lean→MM0 Proof Compiler and Verified Dummy Compactor (`DAGEmitter`)

Compiles `LeanHypothetical.Derives` derivations directly into topologically sorted
`DAGProofEncoding.WitnessDAG` structures without materializing intermediate `DerivFrom`,
`AlphaDeriv`, `ElimDeriv`, or unshared `ProofWitness` trees, and compacts internal dummy
variables directly on the DAG (`compactDAG`).

## Main definitions and theorems
* `DAGChecks`: kernel-verified validity invariant on `(WitnessDAG, Array Preterm)` with
  `DAGChecks.topSorted` and `DAGChecks.unfold_checks`.
* `compactDAG`: top-down memoized dummy-variable compactor on `WitnessDAG` preserving
  `DAGChecks` and shrinking the context to `pubCtx (base + numDummies)`.
* `compileViaDAG` / `compileViaDAG_checks` / `compileViaDAG_check_eq_true` /
  `compileViaDAG_derives`: closed-context (`Γ = []`) DAG compiler for `judgmentApart U l r A`.
* `compileViaDAGInScope` / `compileViaDAGInScope_checks` / `compileViaDAGInScope_check_eq_true` /
  `compileViaDAGInScope_derives`: open-scope (`letE`) DAG compiler for
  `judgmentApartInScope U H Γ l r A`, without any `ScopeRebase` post-pass.
* `compileViaDAG_encodeDAG_read`, `compileViaDAG_encodeDAG_heap`,
  `compileViaDAG_encodeDAG_reference_allocated`: end-to-end MMB statement and heap guarantees
  through `DAGProofEncoding.encodeDAG`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.DAGEmitter

open Lean4Lean Kernel
open Mettapedia.Tools.Formats.Lean
open Mettapedia.TypeTheory.TelescopeJudgment (Sequent weakenHyps)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
  (Assign Instance readCall readFacts slots names contexts weakening actJ)
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
  (LVal model leanDecls leanRows LJ eqJ lookupJ levelJ EnvOp
   formalE formal1 formalL readExpr readLevel act_eqJ act_lookupJ act_levelJ
   varRow symmRow transRow sortEqRow appRow lamRow piRow convRow betaRow etaRow proofIrrelRow)
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.GSLTCompleteness (hasType_applyArgs_of_fits)
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding
open Mettapedia.Languages.MM0.LeanLogic hiding bind Assignment
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
open Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
open Mettapedia.Languages.MM0.LeanLogic.GSLTExtract
open Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap
open Mettapedia.Languages.MM0.LeanLogic.ScopeRebase
open Mettapedia.Languages.MM0.LeanLogic.DummyCompaction

/-! ## Section 1: `Preterm` hashing, `DAGChecks`, and `DAGState` -/

def hashPretermFuel : Nat → UInt64 → Preterm → UInt64
  | 0, acc, _ => mixHash acc 7
  | _, acc, .var i => mixHash acc (mixHash 1 (hash i))
  | _, acc, .term t => mixHash acc (mixHash 2 (hash t))
  | depth + 1, acc, .app fn arg =>
      let hArg := hashPretermFuel (depth / 2) 13 arg
      hashPretermFuel depth (mixHash acc (mixHash 3 hArg)) fn

def hashPreterm (e : Preterm) : UInt64 := hashPretermFuel 12 17 e

local instance : Hashable Preterm := ⟨hashPreterm⟩

/-- Single DAG node validity against `leanAlphaTheory`, given earlier nodes `c < i`. -/
def NodeChecks (ctx : Context) (hyps : List Preterm) (concls : Array Preterm)
    (i : Nat) (node : DAGNode) (concl : Preterm) : Prop :=
  match node with
  | .hyp idx => hyps[idx]? = some concl
  | .theoremApp rule args children =>
    (∀ c ∈ children, c < i) ∧
    ∃ (decl : TheoremDecl) (inst : TheoremInstance),
      leanAlphaTheory.theoremSignature rule = some decl ∧
      TheoremDecl.Instantiates leanAlphaTheory.termSignature ctx decl args inst ∧
      inst.conclusion = concl ∧
      List.Forall₂ (fun c h => ∃ hc : c < concls.size, concls[c] = h) children inst.hypotheses

/-- Topological kernel-check validity for a full `WitnessDAG` and parallel `concls` array. -/
structure DAGChecks (ctx : Context) (hyps : List Preterm)
    (dag : WitnessDAG) (concls : Array Preterm) : Prop where
  size_eq : dag.nodes.size = concls.size
  nodes_ok : ∀ i (hi : i < dag.nodes.size),
    NodeChecks ctx hyps concls i dag.nodes[i] (concls[i]'(size_eq ▸ hi))

theorem DAGChecks.topSorted {ctx : Context} {hyps : List Preterm}
    {dag : WitnessDAG} {concls : Array Preterm}
    (h : DAGChecks ctx hyps dag concls) : dag.TopSorted := by
  intro i hi
  have hok := h.nodes_ok i hi
  cases hnd : dag.nodes[i] with
  | hyp _ => trivial
  | theoremApp rule args children =>
      rw [hnd] at hok
      exact hok.1

theorem DAGChecks.unfold_checks {ctx : Context} {hyps : List Preterm}
    {dag : WitnessDAG} {concls : Array Preterm}
    (h : DAGChecks ctx hyps dag concls) :
    ∀ (id : Nat) (hid : id < dag.nodes.size),
      LChecks ctx hyps (dag.unfold id) (concls[id]'(h.size_eq ▸ hid)) := by
  intro id
  induction id using Nat.strong_induction_on with
  | ind id ih =>
    intro hid
    have hok := h.nodes_ok id hid
    cases hnd : dag.nodes[id] with
    | hyp idx =>
        rw [hnd] at hok
        rw [WitnessDAG.unfold_hyp hid hnd]
        exact .hyp hok
    | theoremApp rule args children =>
        rw [hnd] at hok
        obtain ⟨hlt, decl, inst, hsig, hinst, hconcl, hfa⟩ := hok
        rw [WitnessDAG.unfold_app hid hnd hlt]
        have hlist : ∀ (cs : List Nat) (hs' : List Preterm),
            (∀ c ∈ cs, c < id) →
            List.Forall₂ (fun c h' => ∃ hc : c < concls.size, concls[c] = h') cs hs' →
            LChecksList ctx hyps (cs.map dag.unfold) hs' := by
          intro cs hs' hclt hfa'
          induction hfa' with
          | nil => exact .nil
          | @cons c h' cs' hs'' hrel _ ihf =>
              obtain ⟨hcSz, hcEq⟩ := hrel
              have hcid : c < id := hclt c List.mem_cons_self
              have hcNod : c < dag.nodes.size := h.size_eq ▸ hcSz
              exact .cons (hcEq ▸ ih c hcid hcNod)
                (ihf (fun x hx => hclt x (List.mem_cons_of_mem _ hx)))
        rw [← hconcl]
        exact .theoremApp hsig hinst (hlist children inst.hypotheses hlt hfa)

theorem DAGChecks.weakenContext {ctx extra : Context} {hyps : List Preterm}
    {dag : WitnessDAG} {concls : Array Preterm}
    (h : DAGChecks ctx hyps dag concls) :
    DAGChecks (ctx ++ extra) hyps dag concls := by
  refine ⟨h.size_eq, fun i hi => ?_⟩
  have hok := h.nodes_ok i hi
  cases hnd : dag.nodes[i] with
  | hyp idx => rw [hnd] at hok; exact hok
  | theoremApp rule args children =>
      rw [hnd] at hok
      obtain ⟨hlt, decl, inst, hsig, hinst, hconcl, hfa⟩ := hok
      exact ⟨hlt, decl, inst, hsig, hinst.weakenContext extra, hconcl, hfa⟩

theorem dagChecks_pubCtx_mono {cap₁ cap₂ : Nat} {hyps : List Preterm}
    {dag : WitnessDAG} {concls : Array Preterm}
    (hle : cap₁ ≤ cap₂) (h : DAGChecks (pubCtx cap₁) hyps dag concls) :
    DAGChecks (pubCtx cap₂) hyps dag concls := by
  have hEq : pubCtx cap₁ ++ List.replicate (cap₂ - cap₁) (.bound exprSortIdx) = pubCtx cap₂ := by
    rw [pubCtx_append_dummies]; congr 1; omega
  rw [← hEq]
  exact h.weakenContext

theorem dagChecks_extCtxS_mono {ctx : Context} {s k₁ k₂ : Nat} {hyps : List Preterm}
    {dag : WitnessDAG} {concls : Array Preterm}
    (hle : k₁ ≤ k₂) (h : DAGChecks (extCtxS ctx s k₁) hyps dag concls) :
    DAGChecks (extCtxS ctx s k₂) hyps dag concls := by
  have hEq : extCtxS ctx s k₁ ++ List.replicate (k₂ - k₁) (.bound s) = extCtxS ctx s k₂ := by
    simp only [extCtxS, List.append_assoc, ← List.replicate_add]
    congr 2; omega
  rw [← hEq]
  exact h.weakenContext

private theorem nodeChecks_push_old {ctx : Context} {hyps : List Preterm}
    {concls : Array Preterm} {i : Nat} {node : DAGNode} {concl cnew : Preterm}
    (h : NodeChecks ctx hyps concls i node concl) :
    NodeChecks ctx hyps (concls.push cnew) i node concl := by
  cases node with
  | hyp _ => exact h
  | theoremApp rule args children =>
      obtain ⟨hlt, decl, inst, hsig, hinst, hconcl, hfa⟩ := h
      exact ⟨hlt, decl, inst, hsig, hinst, hconcl,
        hfa.imp fun _ _ ⟨hc, hcEq⟩ =>
          ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt hc,
           by rw [Array.getElem_push_lt hc]; exact hcEq⟩⟩

/-- Mutable-style state for building a verified `WitnessDAG` with untrusted O(1) conclusion
deduplication guarded by decidable equality on `concls`. -/
structure DAGState (hs : List Preterm) where
  cap : Nat
  dag : WitnessDAG
  concls : Array Preterm
  valid : DAGChecks (pubCtx cap) hs dag concls
  conclCache : Std.HashMap Preterm Nat

def DAGState.empty (hs : List Preterm) (cap : Nat) : DAGState hs where
  cap := cap
  dag := ⟨#[]⟩
  concls := #[]
  valid := ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  conclCache := ∅

/-- Monotone extension of `DAGState`: earlier node IDs and conclusions remain intact. -/
structure DAGExt {hs : List Preterm} (s₁ s₂ : DAGState hs) : Prop where
  cap_le : s₁.cap ≤ s₂.cap
  size_le : s₁.concls.size ≤ s₂.concls.size
  concl_eq : ∀ i (hi : i < s₁.concls.size),
    s₂.concls[i]'(Nat.lt_of_lt_of_le hi size_le) = s₁.concls[i]

theorem DAGExt.refl {hs : List Preterm} (s : DAGState hs) : DAGExt s s :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩

theorem DAGExt.trans {hs : List Preterm} {s₁ s₂ s₃ : DAGState hs}
    (h1 : DAGExt s₁ s₂) (h2 : DAGExt s₂ s₃) : DAGExt s₁ s₃ :=
  ⟨Nat.le_trans h1.cap_le h2.cap_le, Nat.le_trans h1.size_le h2.size_le, fun i hi =>
    (h2.concl_eq i (Nat.lt_of_lt_of_le hi h1.size_le)).trans (h1.concl_eq i hi)⟩

/-- Result of emitting a verified DAG node concluding `target`, extending `st₀`. -/
structure DAGRes (hs : List Preterm) (st₀ : DAGState hs) (target : Preterm) where
  st : DAGState hs
  root : Nat
  root_lt : root < st.dag.nodes.size
  concl_eq : st.concls[root]'(st.valid.size_eq ▸ root_lt) = target
  ext : DAGExt st₀ st

/-- Proof that node index `id` in `st` concludes `target` (pure `Prop`, erased at runtime). -/
abbrev NodeAt {hs : List Preterm} (st : DAGState hs) (id : Nat) (target : Preterm) : Prop :=
  ∃ hlt : id < st.dag.nodes.size, st.concls[id]'(st.valid.size_eq ▸ hlt) = target

theorem NodeAt.preserve {hs : List Preterm} {st₀ st₁ : DAGState hs} {id : Nat} {target : Preterm}
    (h : NodeAt st₀ id target) (hext : DAGExt st₀ st₁) : NodeAt st₁ id target := by
  obtain ⟨hlt, hc⟩ := h
  have h1 : id < st₀.concls.size := st₀.valid.size_eq ▸ hlt
  have h2 : id < st₁.concls.size := Nat.lt_of_lt_of_le h1 hext.size_le
  exact ⟨st₁.valid.size_eq.symm ▸ h2, (hext.concl_eq id h1).trans hc⟩

theorem DAGRes.preserve {hs : List Preterm} {st₀ st₁ : DAGState hs} {target : Preterm}
    (r : DAGRes hs st₀ target) (hext : DAGExt r.st st₁) :
    ∃ hlt : r.root < st₁.dag.nodes.size,
      st₁.concls[r.root]'(st₁.valid.size_eq ▸ hlt) = target :=
  NodeAt.preserve ⟨r.root_lt, r.concl_eq⟩ hext

@[inline] def DAGRes.bind1 {hs : List Preterm} {st : DAGState hs} {t0 t1 : Preterm}
    (r0 : DAGRes hs st t0)
    (k : (st0 : DAGState hs) → (id0 : Nat) → NodeAt st0 id0 t0 → DAGRes hs st0 t1) :
    DAGRes hs st t1 :=
  let ⟨st0, id0, hlt0, hc0, hext0⟩ := r0
  let ⟨st1, id1, hlt1, hc1, hext1⟩ := k st0 id0 ⟨hlt0, hc0⟩
  DAGRes.mk st1 id1 hlt1 hc1 (hext0.trans hext1)

@[inline] def DAGRes.bind2 {hs : List Preterm} {st : DAGState hs} {t0 t1 t2 : Preterm}
    (r0 : DAGRes hs st t0)
    (k1 : (st0 : DAGState hs) → DAGRes hs st0 t1)
    (k2 : (st1 : DAGState hs) → (id0 : Nat) → NodeAt st1 id0 t0 →
      (id1 : Nat) → NodeAt st1 id1 t1 → DAGRes hs st1 t2) :
    DAGRes hs st t2 :=
  let ⟨st0, id0, hlt0, hc0, hext0⟩ := r0
  let ⟨st1, id1, hlt1, hc1, hext1⟩ := k1 st0
  let ⟨st2, id2, hlt2, hc2, hext2⟩ := k2 st1 id0 (NodeAt.preserve ⟨hlt0, hc0⟩ hext1) id1 ⟨hlt1, hc1⟩
  DAGRes.mk st2 id2 hlt2 hc2 (hext0.trans (hext1.trans hext2))

@[inline] def DAGRes.bind3 {hs : List Preterm} {st : DAGState hs} {t0 t1 t2 t3 : Preterm}
    (r0 : DAGRes hs st t0)
    (k1 : (st0 : DAGState hs) → DAGRes hs st0 t1)
    (k2 : (st1 : DAGState hs) → DAGRes hs st1 t2)
    (k3 : (st2 : DAGState hs) → (id0 : Nat) → NodeAt st2 id0 t0 →
      (id1 : Nat) → NodeAt st2 id1 t1 → (id2 : Nat) → NodeAt st2 id2 t2 → DAGRes hs st2 t3) :
    DAGRes hs st t3 :=
  let ⟨st0, id0, hlt0, hc0, hext0⟩ := r0
  let ⟨st1, id1, hlt1, hc1, hext1⟩ := k1 st0
  let ⟨st2, id2, hlt2, hc2, hext2⟩ := k2 st1
  let ⟨st3, id3, hlt3, hc3, hext3⟩ := k3 st2
    id0 (NodeAt.preserve ⟨hlt0, hc0⟩ (hext1.trans hext2))
    id1 (NodeAt.preserve ⟨hlt1, hc1⟩ hext2)
    id2 ⟨hlt2, hc2⟩
  DAGRes.mk st3 id3 hlt3 hc3 (hext0.trans (hext1.trans (hext2.trans hext3)))

def DAGState.ensureCap {hs : List Preterm} :
    (st : DAGState hs) → (need : Nat) →
    Σ st' : DAGState hs, PLift (need ≤ st'.cap ∧ DAGExt st st')
  | ⟨oldCap, dag, concls, valid, conclCache⟩, need =>
      if h : need ≤ oldCap then
        let st : DAGState hs := { cap := oldCap, dag := dag, concls := concls, valid := valid, conclCache := conclCache }
        Sigma.mk st ⟨h, DAGExt.refl st⟩
      else
        let st' : DAGState hs :=
          { cap := need
            dag := dag
            concls := concls
            valid := dagChecks_pubCtx_mono (by omega) valid
            conclCache := conclCache }
        Sigma.mk st' ⟨Nat.le_refl _, ⟨(show oldCap ≤ need by omega), Nat.le_refl _, fun _ _ => rfl⟩⟩

/-- Borrowed O(1) cache lookup returning only the node index `id` (never returning `st`),
so Lean borrows `st` without bumping its reference count. -/
def DAGState.lookupId {hs : List Preterm} (st : DAGState hs) (target : Preterm) :
    Option (Σ id : Nat, PLift (NodeAt st id target)) :=
  match st.conclCache[target]? with
  | some id =>
      if hlt : id < st.dag.nodes.size then
        if heq : st.concls[id]'(st.valid.size_eq ▸ hlt) = target then
          some ⟨id, ⟨hlt, heq⟩⟩
        else none
      else none
  | none => none

/-- Linear in-place node insertion helper: destructures `st` so `nodes`, `concls`, and `conclCache`
remain uniquely owned (RC = 1) and mutate in place in O(1). -/
def DAGState.pushNewNode {hs : List Preterm} :
    (st : DAGState hs) → (node : DAGNode) → (concl : Preterm) →
    NodeChecks (pubCtx st.cap) hs st.concls st.dag.nodes.size node concl →
    DAGRes hs st concl
  | ⟨cap, ⟨nodes⟩, concls, valid, conclCache⟩, node, concl, hok =>
      let id := nodes.size
      let nodes' := nodes.push node
      let concls' := concls.push concl
      let conclCache' := conclCache.insert concl id
      have hsz : nodes'.size = concls'.size := by
        simp [nodes', concls', valid.size_eq]
      have hvalid' : DAGChecks (pubCtx cap) hs ⟨nodes'⟩ concls' := by
        refine ⟨hsz, fun i hi => ?_⟩
        by_cases hlt : i < nodes.size
        · have hltC : i < concls.size := valid.size_eq ▸ hlt
          simp only [nodes', concls', Array.getElem_push_lt hlt, Array.getElem_push_lt hltC]
          exact nodeChecks_push_old (valid.nodes_ok i hlt)
        · have heq : i = nodes.size := by
            simp only [nodes', Array.size_push] at hi; omega
          subst heq
          have hszEq : nodes.size = concls.size := valid.size_eq
          simp only [nodes', concls', Array.getElem_push_eq]
          have hcEq : (concls.push concl)[nodes.size]'(by simp [hszEq]) = concl := by
            simp [hszEq]
          rw [hcEq]
          exact nodeChecks_push_old hok
      let st' : DAGState hs :=
        { cap := cap
          dag := ⟨nodes'⟩
          concls := concls'
          valid := hvalid'
          conclCache := conclCache' }
      have hidLt : id < st'.dag.nodes.size := by simp [st', nodes', id]
      have hidConcl : st'.concls[id]'(st'.valid.size_eq ▸ hidLt) = concl := by
        simp [st', concls', id, valid.size_eq]
      have hext : DAGExt ⟨cap, ⟨nodes⟩, concls, valid, conclCache⟩ st' :=
        ⟨Nat.le_refl _, (by simp [st', concls']), fun i hi => by
          simp [st', concls', Array.getElem_push_lt hi]⟩
      DAGRes.mk st' id hidLt hidConcl hext

def DAGState.pushCheckedNode {hs : List Preterm} (st : DAGState hs)
    (node : DAGNode) (concl : Preterm)
    (hok : NodeChecks (pubCtx st.cap) hs st.concls st.dag.nodes.size node concl) :
    DAGRes hs st concl :=
  match st.lookupId concl with
  | some ⟨id, ⟨h⟩⟩ => ⟨st, id, h.1, h.2, DAGExt.refl st⟩
  | none => st.pushNewNode node concl hok

def DAGState.pushHyp {hs : List Preterm} (st : DAGState hs) (idx : Nat) (concl : Preterm)
    (hlk : hs[idx]? = some concl) : DAGRes hs st concl :=
  st.pushCheckedNode (.hyp idx) concl hlk

private theorem lchecksList_hyps_eq {ctx : Context} {premConcls instHyps : List Preterm} :
    ∀ {idxs : List Nat},
      LChecksList ctx premConcls (idxs.map ProofWitness.hyp) instHyps →
      List.Forall₂ (fun idx h => premConcls[idx]? = some h) idxs instHyps
  | [], h => by cases h; exact .nil
  | _ :: _, h => by
      cases h with
      | cons hhd htl => exact .cons (lchecks_hyp_inv hhd) (lchecksList_hyps_eq htl)

private theorem forall2_range_eq {α : Type} {xs ys : List α} :
    List.Forall₂ (fun idx y => xs[idx]? = some y) (List.range' 0 xs.length) ys →
    ys = xs := by
  intro hfa
  have hgen : ∀ (m : Nat) (zs : List α),
      List.Forall₂ (fun idx y => xs[idx]? = some y) (List.range' m (xs.length - m)) zs →
      m ≤ xs.length → zs = xs.drop m := by
    intro m zs hfa' hm
    induction zs generalizing m with
    | nil =>
        have hlen := List.Forall₂.length_eq hfa'
        simp only [List.length_range', List.length_nil] at hlen
        have : m = xs.length := by omega
        subst this; simp
    | cons z zs ih =>
        have hlt : m < xs.length := by
          have hlen := List.Forall₂.length_eq hfa'
          simp only [List.length_range', List.length_cons] at hlen; omega
        have hrg : List.range' m (xs.length - m) = m :: List.range' (m + 1) (xs.length - (m + 1)) := by
          have : xs.length - m = (xs.length - (m + 1)) + 1 := by omega
          rw [this, List.range'_succ]
        rw [hrg] at hfa'
        cases hfa' with
        | cons hhd htl =>
            have hdrop : xs.drop m = xs[m] :: xs.drop (m + 1) := List.drop_eq_getElem_cons hlt
            rw [hdrop]
            have hz : xs[m] = z := by
              rw [List.getElem?_eq_getElem hlt] at hhd
              exact Option.some.inj hhd
            rw [hz, ih (m + 1) htl (by omega)]
  have := hgen 0 ys (by simpa using hfa) (Nat.zero_le _)
  simpa using this

/-- Push any checked theorem application rule onto `st`, deriving `NodeChecks` directly from
a one-step `LChecks` proof against `premConcls` (e.g. any `GSLTExtract.check_*` theorem). -/
def DAGState.pushRule {hs : List Preterm} (st : DAGState hs)
    (rule : Nat) (args : List Preterm) (children : List Nat)
    (premConcls : List Preterm) (concl : Preterm)
    (hstep : LChecks (pubCtx st.cap) premConcls
      (.theoremApp rule args ((List.range premConcls.length).map ProofWitness.hyp)) concl)
    (hch : List.Forall₂
      (fun c h => ∃ hc : c < st.dag.nodes.size, st.concls[c]'(st.valid.size_eq ▸ hc) = h)
      children premConcls) :
    DAGRes hs st concl :=
  st.pushCheckedNode (.theoremApp rule args children) concl (by
    obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hstep
    have hrg : List.range premConcls.length = List.range' 0 premConcls.length := by
      rw [List.range_eq_range']
    rw [hrg] at hpl
    have hinstHyps : inst.hypotheses = premConcls :=
      forall2_range_eq (lchecksList_hyps_eq hpl)
    have hltAll : ∀ c ∈ children, c < st.dag.nodes.size := by
      intro c hc
      have hgo : ∀ {cs : List Nat} {ps : List Preterm},
          List.Forall₂ (fun c h => ∃ hc : c < st.dag.nodes.size,
            st.concls[c]'(st.valid.size_eq ▸ hc) = h) cs ps →
          ∀ x ∈ cs, x < st.dag.nodes.size := by
        intro cs ps hfa x hx
        induction hfa with
        | nil => cases hx
        | cons h1 _ ih =>
            rcases List.mem_cons.mp hx with rfl | htl
            · exact h1.1
            · exact ih htl
      exact hgo hch c hc
    refine ⟨hltAll, decl, inst, hsig, hinst, hconclEq, ?_⟩
    rw [hinstHyps]
    exact hch.imp fun _ _ ⟨hc, heq⟩ => ⟨st.valid.size_eq ▸ hc, heq⟩)

mutual
/-- Intern any small kernel-checked `ProofWitness` tree into `st` with `conclCache` sharing. -/
def pushWitnessDAG {hs : List Preterm} :
    (st : DAGState hs) → (pf : ProofWitness) → (concl : Preterm) →
    LChecks (pubCtx st.cap) hs pf concl → DAGRes hs st concl
  | st, .hyp idx, concl, hchk =>
      st.pushHyp idx concl (lchecks_hyp_inv hchk)
  | st, .conversion _ child, concl, hchk =>
      pushWitnessDAG st child concl (lchecks_conv_inv hchk)
  | st, .theoremApp rule args prems, concl, hchk =>
      match st.lookupId concl with
      | some ⟨id, ⟨h⟩⟩ => ⟨st, id, h.1, h.2, DAGExt.refl st⟩
      | none =>
          have hdecls := lchecks_app_inv hchk
          match hsig : leanAlphaTheory.theoremSignature rule with
          | none => False.elim (by obtain ⟨_, _, h1, _⟩ := hdecls; rw [hsig] at h1; cases h1)
          | some decl =>
              match hsub : Substitution.substituteList (Substitution.ofList args) decl.hypotheses with
              | none => False.elim (by
                  obtain ⟨decl', inst, h1, hinst, _, _⟩ := hdecls
                  rw [hsig] at h1; cases h1
                  have hs1 := (Substitution.substituteList_eq_some_iff _ _ _).mpr hinst.hypotheses
                  rw [hsub] at hs1; cases hs1)
              | some pconcls =>
                  have hpl0 : LChecksList (pubCtx st.cap) hs prems pconcls := by
                    obtain ⟨decl', inst, h1, hinst, hpl, _⟩ := hdecls
                    rw [hsig] at h1; cases h1
                    have hs1 := (Substitution.substituteList_eq_some_iff _ _ _).mpr hinst.hypotheses
                    rw [hsub] at hs1; cases hs1; exact hpl
                  let ⟨st1, cids, ⟨hext1, hfa1⟩⟩ := pushWitnessListDAG st prems pconcls hpl0
                  have hltAll : ∀ c ∈ cids, c < st1.dag.nodes.size := by
                    have hgo : ∀ {cs' : List Nat} {ps' : List Preterm},
                        List.Forall₂ (fun c h => ∃ hc : c < st1.dag.nodes.size,
                          st1.concls[c]'(st1.valid.size_eq ▸ hc) = h) cs' ps' →
                        ∀ x ∈ cs', x < st1.dag.nodes.size := by
                      intro cs' ps' hfa' x hx
                      induction hfa' with
                      | nil => cases hx
                      | cons h1 _ ih =>
                          rcases List.mem_cons.mp hx with rfl | htl
                          · exact h1.1
                          · exact ih htl
                    exact hgo hfa1
                  let ⟨st2, root2, hlt2, hc2, hext2⟩ := st1.pushCheckedNode (.theoremApp rule args cids) concl (by
                    obtain ⟨decl', inst, h1, hinst, _, hceq⟩ := hdecls
                    rw [hsig] at h1; cases h1
                    have hs1 := (Substitution.substituteList_eq_some_iff _ _ _).mpr hinst.hypotheses
                    rw [hsub] at hs1; cases hs1
                    have hcapLe : st.cap ≤ st1.cap := hext1.cap_le
                    have hEqCtx : pubCtx st.cap ++ List.replicate (st1.cap - st.cap) (.bound exprSortIdx) = pubCtx st1.cap := by
                      rw [pubCtx_append_dummies]; congr 1; omega
                    exact ⟨hltAll, decl, inst, hsig,
                      hEqCtx ▸ hinst.weakenContext _, hceq,
                      hfa1.imp fun _ _ ⟨hc, heq⟩ => ⟨st1.valid.size_eq ▸ hc, heq⟩⟩)
                  DAGRes.mk st2 root2 hlt2 hc2 (hext1.trans hext2)

def pushWitnessListDAG {hs : List Preterm} :
    (cur : DAGState hs) → (ps : List ProofWitness) → (pconcls : List Preterm) →
    LChecksList (pubCtx cur.cap) hs ps pconcls →
    Σ (cur' : DAGState hs) (cids : List Nat),
      PLift (DAGExt cur cur' ∧
        List.Forall₂ (fun c h => ∃ hc : c < cur'.dag.nodes.size,
          cur'.concls[c]'(cur'.valid.size_eq ▸ hc) = h) cids pconcls)
  | cur, [], [], _ => Sigma.mk cur (Sigma.mk [] ⟨DAGExt.refl cur, .nil⟩)
  | cur, p :: ps, c :: cs, hpl =>
      have hhd : LChecks (pubCtx cur.cap) hs p c := by
        cases hpl with | cons h1 _ => exact h1
      have htl : LChecksList (pubCtx cur.cap) hs ps cs := by
        cases hpl with | cons _ h2 => exact h2
      let ⟨cur1, id1, hlt1, hc1, hext1⟩ := pushWitnessDAG cur p c hhd
      have htl' : LChecksList (pubCtx cur1.cap) hs ps cs := by
        have hcapLe : cur.cap ≤ cur1.cap := hext1.cap_le
        have hEq : pubCtx cur.cap ++ List.replicate (cur1.cap - cur.cap) (.bound exprSortIdx) = pubCtx cur1.cap := by
          rw [pubCtx_append_dummies]; congr 1; omega
        rw [← hEq]
        have h0 : LChecksList (extCtx (pubCtx cur.cap) 0) hs ps cs := by
          simpa [extCtx_zero] using htl
        simpa [extCtx] using extCtx_lchecksList_mono (Nat.zero_le (cur1.cap - cur.cap)) h0
      let ⟨cur2, cids, ⟨hext2, hfa2⟩⟩ := pushWitnessListDAG cur1 ps cs htl'
      Sigma.mk cur2 (Sigma.mk (id1 :: cids) ⟨hext1.trans hext2, .cons (NodeAt.preserve ⟨hlt1, hc1⟩ hext2) hfa2⟩)
  | _, [], _ :: _, hpl => nomatch hpl
  | _, _ :: _, [], hpl => nomatch hpl
end

def findHypIdxGo (fact : Preterm) :
    (xs : List Preterm) → fact ∈ xs → Σ idx : Nat, PLift (xs[idx]? = some fact)
  | [], h => absurd h (by simp)
  | x :: xs, h =>
      if heq : x = fact then Sigma.mk 0 ⟨by simp [heq]⟩
      else
        have hm : fact ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm heq)
        let ⟨j, ⟨hj⟩⟩ := findHypIdxGo fact xs hm
        Sigma.mk (j + 1) ⟨by simpa using hj⟩

/-- Find index of `fact ∈ hs` using an untrusted precomputed `HashMap`, falling back to
linear scan so lookup is O(1) in the common case and 100% total. -/
def findHypIdx (hypMap : Std.HashMap Preterm Nat) (hs : List Preterm) (fact : Preterm)
    (hmem : fact ∈ hs) : Σ idx : Nat, PLift (hs[idx]? = some fact) :=
  match hypMap[fact]? with
  | some idx =>
      if h : hs[idx]? = some fact then ⟨idx, ⟨h⟩⟩
      else findHypIdxGo fact hs hmem
  | none => findHypIdxGo fact hs hmem

def buildHypMap (hs : List Preterm) : Std.HashMap Preterm Nat :=
  let rec go (i : Nat) (m : Std.HashMap Preterm Nat) : List Preterm → Std.HashMap Preterm Nat
    | [] => m
    | h :: rest => go (i + 1) (m.insert h i) rest
  go 0 ∅ hs

/-! ## Section 2: `scopeSubst`, `CanonEq` invariance, `smartEqAlphaDAG`, and `emitSubstDAG` -/

/-- Total substitution mapping `bvar k` (`k < xs.length`) to `.var xs[k]` and out-of-range
indices to the ground expression `univ base`. -/
def scopeSubst (xs : List Nat) (k : Nat) : Term :=
  match xs[k]? with
  | some v => .var v
  | none => mkUniv (.term baseTermIdx)

theorem scopeSubst_cons (x : Nat) (xs : List Nat) :
    scopeSubst (x :: xs) = LeanLogic.bind (.var x) (scopeSubst xs) := by
  funext k; cases k <;> rfl

theorem scopeSubst_allVarsIn {xs : List Nat} {hi : Nat}
    (hxs : ∀ v ∈ xs, 1 ≤ v ∧ v < hi) (k : Nat) :
    AllVarsIn 1 hi (scopeSubst xs k) := by
  unfold scopeSubst
  cases hx : xs[k]? with
  | none => exact ⟨trivial, trivial⟩
  | some v => exact hxs v (List.mem_of_getElem? hx)

theorem scopeSubst_hasType {xs : List Nat} {cap : Nat}
    (hxs : ∀ v ∈ xs, 1 ≤ v ∧ v < cap + 1) (k : Nat) :
    LHasType (pubCtx cap) (scopeSubst xs k) exprSortIdx := by
  unfold scopeSubst
  cases hx : xs[k]? with
  | none => exact hasType_mkUniv (hasType_level .zero)
  | some v =>
      have hv := hxs v (List.mem_of_getElem? hx)
      exact .var (pubCtx_bound hv.1 (by omega))

theorem apartTerm_allVarsIn_total {σ : Nat → Term} {next : Nat}
    (hpos : 1 ≤ next) (hσ : ∀ i, AllVarsIn 1 next (σ i)) (e : VExpr) :
    AllVarsIn 1 (next + binderCount e) (apartTerm σ next e).1 := by
  induction e generalizing σ next with
  | bvar i => simpa [apartTerm, binderCount] using hσ i
  | sort l =>
      exact allVarsIn_op (lo := 1) (hi := next + 0) (by
        intro t ht; simp at ht; subst ht; exact allVarsIn_level 1 (next + 0) l)
  | const c ls =>
      exact allVarsIn_op (lo := 1) (hi := next + 0) (by
        intro t ht; simp at ht
        rcases ht with rfl | rfl
        · exact allVarsIn_encodeName 1 (next + 0) c
        · exact allVarsIn_levels 1 (next + 0) ls)
  | app f a ihf iha =>
      simp only [apartTerm, op, List.foldl_cons, List.foldl_nil, binderCount, AllVarsIn]
      refine ⟨⟨trivial, allVarsIn_mono (Nat.le_refl 1) (by omega) (ihf hpos hσ)⟩,
        allVarsIn_mono (Nat.le_refl 1) (by omega) (iha hpos hσ)⟩
  | lam A b ihA ihb | forallE A b ihA ihb =>
      simp only [apartTerm, op, List.foldl_cons, List.foldl_nil, binderCount, AllVarsIn]
      have hσ' : ∀ i, AllVarsIn 1 (next + 1) (LeanLogic.bind (.var next) σ i) := by
        intro i; cases i with
        | zero => exact ⟨hpos, Nat.lt_succ_self next⟩
        | succ j => exact allVarsIn_mono (Nat.le_refl 1) (Nat.le_succ next) (hσ j)
      have hσA : ∀ i, AllVarsIn 1 (next + 1) (σ i) :=
        fun i => allVarsIn_mono (Nat.le_refl 1) (Nat.le_succ next) (hσ i)
      refine ⟨⟨⟨trivial, ⟨hpos, by omega⟩⟩,
        allVarsIn_mono (Nat.le_refl 1) (by omega) (ihA (by omega) hσA)⟩,
        allVarsIn_mono (Nat.le_refl 1) (by omega) (ihb (by omega) hσ')⟩

theorem apartTerm_not_occurs_total {σ : Nat → Term} {next w : Nat}
    (hw : w < next) (hσ : ∀ i, ¬ Preterm.Occurs w (σ i)) (e : VExpr) :
    ¬ Preterm.Occurs w (apartTerm σ next e).1 := by
  induction e generalizing σ next with
  | bvar i => exact hσ i
  | sort l =>
      intro hoc
      have := allVarsIn_bounds (allVarsIn_op (lo := 0) (hi := 0) (by
        intro t ht; simp at ht; subst ht; exact allVarsIn_level 0 0 l)) hoc
      omega
  | const c ls =>
      intro hoc
      have := allVarsIn_bounds (allVarsIn_op (lo := 0) (hi := 0) (by
        intro t ht; simp at ht
        rcases ht with rfl | rfl
        · exact allVarsIn_encodeName 0 0 c
        · exact allVarsIn_levels 0 0 ls)) hoc
      omega
  | app f a ihf iha =>
      intro hoc
      simp only [apartTerm, op, List.foldl_cons, List.foldl_nil] at hoc
      cases hoc with
      | function h1 =>
          cases h1 with
          | function h2 => cases h2
          | argument hf => exact ihf hw hσ hf
      | argument ha => exact iha hw hσ ha
  | lam A b ihA ihb | forallE A b ihA ihb =>
      intro hoc
      simp only [apartTerm, op, List.foldl_cons, List.foldl_nil] at hoc
      have hσ' : ∀ i, ¬ Preterm.Occurs w (LeanLogic.bind (.var next) σ i) := by
        intro i; cases i with
        | zero => intro ho; cases ho; omega
        | succ j => exact hσ j
      cases hoc with
      | function h1 =>
          cases h1 with
          | function h2 =>
              cases h2 with
              | function h3 => cases h3
              | argument hx => cases hx; omega
          | argument hA => exact ihA (by omega) hσ hA
      | argument hb => exact ihb (by omega) hσ' hb

theorem apartTerm_hasType_total {σ : Nat → Term} {next cap : Nat} {e : VExpr}
    (hpos : 1 ≤ next) (hbound : next + binderCount e ≤ cap + 1)
    (hσ : ∀ i, LHasType (pubCtx cap) (σ i) exprSortIdx) :
    LHasType (pubCtx cap) (apartTerm σ next e).1 exprSortIdx := by
  induction e generalizing σ next with
  | bvar i => exact hσ i
  | sort l => exact hasType_mkUniv (hasType_level l)
  | const c ls => exact hasType_mkConst (hasType_encodeName c) (hasType_levels ls)
  | app f a ihf iha =>
      simp only [binderCount] at hbound
      exact hasType_mkApp (ihf hpos (by omega) hσ) (iha hpos (by omega) hσ)
  | lam A b ihA ihb =>
      simp only [binderCount] at hbound
      have hx : (pubCtx cap)[next]? = some (.bound exprSortIdx) := pubCtx_bound hpos (by omega)
      have hσ' : ∀ i, LHasType (pubCtx cap) (LeanLogic.bind (.var next) σ i) exprSortIdx := by
        intro i; cases i with
        | zero => exact .var hx
        | succ j => exact hσ j
      exact hasType_mkLam hx (ihA (by omega) (by omega) hσ) (ihb (by omega) (by omega) hσ')
  | forallE A b ihA ihb =>
      simp only [binderCount] at hbound
      have hx : (pubCtx cap)[next]? = some (.bound exprSortIdx) := pubCtx_bound hpos (by omega)
      have hσ' : ∀ i, LHasType (pubCtx cap) (LeanLogic.bind (.var next) σ i) exprSortIdx := by
        intro i; cases i with
        | zero => exact .var hx
        | succ j => exact hσ j
      exact hasType_mkPi hx (ihA (by omega) (by omega) hσ) (ihb (by omega) (by omega) hσ')

/-- Every variable occurring in `e` lies strictly outside `[lo, hi)`. -/
def NoVarsIn (lo hi : Nat) (e : Preterm) : Prop :=
  ∀ v, Preterm.Occurs v e → v < lo ∨ hi ≤ v

theorem noVarsIn_mono {lo₁ lo₂ hi₁ hi₂ : Nat} {e : Preterm}
    (hlo : lo₁ ≤ lo₂) (hhi : hi₂ ≤ hi₁) (h : NoVarsIn lo₁ hi₁ e) : NoVarsIn lo₂ hi₂ e :=
  fun v hv => (h v hv).elim (fun h1 => .inl (Nat.lt_of_lt_of_le h1 hlo)) (fun h2 => .inr (Nat.le_trans hhi h2))

theorem not_occurs_of_noVarsIn {lo hi v : Nat} {e : Preterm}
    (h : NoVarsIn lo hi e) (h1 : lo ≤ v) (h2 : v < hi) : ¬ Preterm.Occurs v e := by
  intro ho; rcases h v ho with hlt | hge <;> omega

theorem apartTerm_noVarsIn {σ : Nat → Term} {lo hi next : Nat}
    (hnext : hi ≤ next) (hσ : ∀ i, NoVarsIn lo hi (σ i)) (e : VExpr) :
    NoVarsIn lo hi (apartTerm σ next e).1 := by
  intro v hv
  by_contra h
  have h1 : lo ≤ v ∧ v < hi := by omega
  exact apartTerm_not_occurs_total (by omega)
    (fun i ho => by rcases hσ i v ho with hlt | hge <;> omega) e hv

theorem apartTerm_of_binderCount_zero {σ : Nat → Term} {next₁ next₂ : Nat} {e : VExpr}
    (h0 : binderCount e = 0) :
    (apartTerm σ next₁ e).1 = (apartTerm σ next₂ e).1 := by
  induction e with
  | bvar _ | sort _ | const _ _ => rfl
  | app f a ihf iha =>
      simp only [binderCount] at h0
      simp only [apartTerm, op, List.foldl_cons, List.foldl_nil]
      rw [ihf (by omega), iha (by omega)]
  | lam _ _ _ _ | forallE _ _ _ _ =>
      simp only [binderCount] at h0; omega

theorem apartTerm_allVarsIn_tight {σ : Nat → Term} {hi next : Nat} {e : VExpr}
    (hhi : 1 ≤ hi) (hpos : 1 ≤ next) (hσ : ∀ i, AllVarsIn 1 hi (σ i)) (hhiNext : hi ≤ next) :
    AllVarsIn 1 (if binderCount e = 0 then hi else next + binderCount e) (apartTerm σ next e).1 := by
  by_cases h0 : binderCount e = 0
  · simp only [h0, ↓reduceIte]
    rw [apartTerm_of_binderCount_zero (next₂ := hi) h0]
    have h := apartTerm_allVarsIn_total hhi hσ e
    simpa [h0] using h
  · simp only [h0, ↓reduceIte]
    exact apartTerm_allVarsIn_total hpos (fun i => allVarsIn_mono (Nat.le_refl 1) hhiNext (hσ i)) e

theorem apartTerm_hasType_tight {σ : Nat → Term} {next cap : Nat} {e : VExpr}
    (hpos : 1 ≤ next)
    (hbound : binderCount e = 0 ∨ next + binderCount e ≤ cap + 1)
    (hσ : ∀ i, LHasType (pubCtx cap) (σ i) exprSortIdx) :
    LHasType (pubCtx cap) (apartTerm σ next e).1 exprSortIdx := by
  rcases hbound with h0 | hle
  · rw [apartTerm_of_binderCount_zero (next₂ := 1) h0]
    exact apartTerm_hasType_total (Nat.le_refl 1) (by omega) hσ
  · exact apartTerm_hasType_total hpos hle hσ

theorem apartTerm_occurs_mono_shift {σ₁ σ₂ : Nat → Term} {z next₁ next₂ : Nat}
    (hz1 : z < next₁) (hz2 : z < next₂)
    (hσ : ∀ i, Preterm.Occurs z (σ₁ i) → Preterm.Occurs z (σ₂ i)) (e : VExpr) :
    Preterm.Occurs z (apartTerm σ₁ next₁ e).1 → Preterm.Occurs z (apartTerm σ₂ next₂ e).1 := by
  induction e generalizing σ₁ σ₂ next₁ next₂ with
  | bvar i => exact hσ i
  | sort l =>
      intro ho
      have := allVarsIn_bounds (allVarsIn_op (lo := 0) (hi := 0) (by
        intro t ht; simp at ht; subst ht; exact allVarsIn_level 0 0 l)) ho
      omega
  | const c ls =>
      intro ho
      have := allVarsIn_bounds (allVarsIn_op (lo := 0) (hi := 0) (by
        intro t ht; simp at ht
        rcases ht with rfl | rfl
        · exact allVarsIn_encodeName 0 0 c
        · exact allVarsIn_levels 0 0 ls)) ho
      omega
  | app f a ihf iha =>
      intro ho
      simp only [apartTerm, op, List.foldl_cons, List.foldl_nil] at ho ⊢
      cases ho with
      | function h1 =>
          cases h1 with
          | function h2 => cases h2
          | argument hf => exact .function (.argument (ihf hz1 hz2 hσ hf))
      | argument ha => exact .argument (iha hz1 hz2 hσ ha)
  | lam A b ihA ihb | forallE A b ihA ihb =>
      intro ho
      simp only [apartTerm, op, List.foldl_cons, List.foldl_nil] at ho ⊢
      have hσ' : ∀ i, Preterm.Occurs z (LeanLogic.bind (.var next₁) σ₁ i) →
          Preterm.Occurs z (LeanLogic.bind (.var next₂) σ₂ i) := by
        rintro (_ | j) h1
        · cases h1; omega
        · exact hσ j h1
      cases ho with
      | function h1 =>
          cases h1 with
          | function h2 =>
              cases h2 with
              | function h3 => cases h3
              | argument hx => cases hx; omega
          | argument hA => exact .function (.argument (ihA (by omega) (by omega) hσ hA))
      | argument hb => exact .argument (ihb (by omega) (by omega) hσ' hb)

theorem apartTerm_congr_closed {σ₁ σ₂ : Nat → Term} {next m : Nat} {e : VExpr}
    (hcl : e.ClosedN m) (hσ : ∀ i < m, σ₁ i = σ₂ i) :
    (apartTerm σ₁ next e).1 = (apartTerm σ₂ next e).1 := by
  induction e generalizing σ₁ σ₂ next m with
  | bvar i => exact hσ i hcl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha =>
      simp only [VExpr.ClosedN] at hcl
      simp only [apartTerm, op, List.foldl_cons, List.foldl_nil]
      rw [ihf hcl.1 hσ, iha hcl.2 hσ]
  | lam A b ihA ihb | forallE A b ihA ihb =>
      simp only [VExpr.ClosedN] at hcl
      simp only [apartTerm, op, List.foldl_cons, List.foldl_nil]
      have hσ' : ∀ i < m + 1, LeanLogic.bind (.var next) σ₁ i = LeanLogic.bind (.var next) σ₂ i := by
        intro i hi; cases i with
        | zero => rfl
        | succ j => exact hσ j (by omega)
      rw [ihA hcl.1 hσ, ihb hcl.2 hσ']

theorem apartTerm_liftN_total (n k : Nat) (σ : Nat → Term) (next : Nat) (e : VExpr) :
    (apartTerm σ next (e.liftN n k)).1 =
      (apartTerm (fun i => if i < k then σ i else σ (i + n)) next e).1 := by
  induction e generalizing k σ next with
  | bvar i =>
      simp only [VExpr.liftN, liftVar, apartTerm]
      split
      · rfl
      · simp [Nat.add_comm]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha =>
      simp only [VExpr.liftN, apartTerm, op, List.foldl_cons, List.foldl_nil]
      rw [ihf, iha]
  | lam A b ihA ihb | forallE A b ihA ihb =>
      simp only [VExpr.liftN, apartTerm, op, List.foldl_cons, List.foldl_nil]
      rw [ihA, ihb]
      congr 1
      have hfn :
          (fun i => if i < k + 1 then LeanLogic.bind (.var next) σ i else LeanLogic.bind (.var next) σ (i + n)) =
          LeanLogic.bind (.var next) (fun i => if i < k then σ i else σ (i + n)) := by
        funext i
        cases i with
        | zero => simp [LeanLogic.bind]
        | succ j => simp only [LeanLogic.bind, Nat.succ_lt_succ_iff, Nat.succ_add]
      rw [hfn]

private theorem canonAt_ground_eq (d₁ d₂ : Nat) (env₁ env₂ : List (Nat × Nat)) {e : Preterm}
    (h0 : AllVarsIn 0 0 e) : canonAt d₁ env₁ e = canonAt d₂ env₂ e := by
  induction d₁, env₁, e using canonAt.induct generalizing d₂ env₂ with
  | case1 _ _ i => exact absurd h0.2 (Nat.not_lt_zero _)
  | case2 _ _ _ => rfl
  | case3 _ _ _ x _ _ _ _ _ => exact absurd h0.1.1.2.2 (Nat.not_lt_zero _)
  | case4 _ _ _ x _ _ _ _ _ => exact absurd h0.1.1.2.2 (Nat.not_lt_zero _)
  | case5 d₁ env₁ f a hnot ihf iha =>
      have hstep : ∀ d' env', canonAt d' env' (.app f a) = .app (canonAt d' env' f) (canonAt d' env' a) := by
        intro d' env'
        cases f with
        | var _ | term _ => rfl
        | app f1 f2 =>
            cases f1 with
            | var _ | term _ => rfl
            | app f11 f12 =>
                cases f11 with
                | var _ | app _ _ => rfl
                | term tid =>
                    cases f12 with
                    | term _ | app _ _ => rfl
                    | var x => exact absurd rfl (hnot tid x f2)
      rw [hstep d₁ env₁, hstep d₂ env₂, ihf d₂ env₂ h0.1, iha d₂ env₂ h0.2]

private theorem canonAt_env_congr (d : Nat) {env₁ env₂ : List (Nat × Nat)} {e : Preterm}
    (heq : ∀ v, Preterm.Occurs v e → substEnv env₁ v = substEnv env₂ v) :
    canonAt d env₁ e = canonAt d env₂ e := by
  induction d, env₁, e using canonAt.induct generalizing env₂ with
  | case1 d env₁ i =>
      simp only [canonAt_var, Preterm.var.injEq]
      exact heq i .var
  | case2 _ _ _ => rfl
  | case3 d env₁ tid y A b hlp ihA ihb =>
      simp only [canonAt, hlp, ↓reduceIte, Preterm.applyArgs]
      congr 1
      · congr 1
        exact ihA (fun v hv => heq v (.function (.argument hv)))
      · exact ihb (env₂ := (y, d) :: env₂) (fun v hv => by
          by_cases hvy : v = y
          · subst hvy; simp [substEnv]
          · simp only [substEnv, beq_iff_eq, hvy, ↓reduceIte]
            exact heq v (.argument hv))
  | case4 d env₁ tid x A a hnot ihA iha =>
      simp only [canonAt, hnot, ↓reduceIte]
      have hx : substEnv env₁ x = substEnv env₂ x :=
        heq x (.function (.function (.argument .var)))
      rw [hx,
        ihA (fun v hv => heq v (.function (.argument hv))),
        iha (fun v hv => heq v (.argument hv))]
  | case5 d env₁ f a hnot ihf iha =>
      have hstep : ∀ env', canonAt d env' (.app f a) = .app (canonAt d env' f) (canonAt d env' a) := by
        intro env'
        cases f with
        | var _ | term _ => rfl
        | app f1 f2 =>
            cases f1 with
            | var _ | term _ => rfl
            | app f11 f12 =>
                cases f11 with
                | var _ | app _ _ => rfl
                | term tid =>
                    cases f12 with
                    | term _ | app _ _ => rfl
                    | var x => exact absurd rfl (hnot tid x f2)
      rw [hstep env₁, hstep env₂,
        ihf (fun v hv => heq v (.function hv)),
        iha (fun v hv => heq v (.argument hv))]

theorem canonAt_env_cons_of_not_occurs (d : Nat) (env : List (Nat × Nat)) (x w : Nat) {e : Preterm}
    (hno : ¬ Preterm.Occurs x e) :
    canonAt d ((x, w) :: env) e = canonAt d env e :=
  canonAt_env_congr d fun v hv => by
    have hne : v ≠ x := fun h => hno (h ▸ hv)
    simp [substEnv, hne]

theorem apartTerm_app_eq (σ : Nat → Term) (next : Nat) (f a : VExpr) :
    (apartTerm σ next (.app f a)).1 = mkApp (apartTerm σ next f).1 (apartTerm σ next a).1 := rfl

theorem apartTerm_lam_eq (σ : Nat → Term) (next : Nat) (A b : VExpr) :
    (apartTerm σ next (.lam A b)).1 =
      mkLam (.var next) (apartTerm σ (next + 1) A).1 (apartTerm (LeanLogic.bind (.var next) σ) (next + 1) b).1 := rfl

theorem apartTerm_pi_eq (σ : Nat → Term) (next : Nat) (A b : VExpr) :
    (apartTerm σ next (.forallE A b)).1 =
      mkPi (.var next) (apartTerm σ (next + 1) A).1 (apartTerm (LeanLogic.bind (.var next) σ) (next + 1) b).1 := rfl

theorem allVarsIn_mkUniv (lo hi : Nat) (l : VLevel) :
    AllVarsIn lo hi (mkUniv (level l)) :=
  ⟨trivial, allVarsIn_level lo hi l⟩

theorem allVarsIn_mkConst (lo hi : Nat) (c : Lean.Name) (ls : List VLevel) :
    AllVarsIn lo hi (mkConst (encodeName c) (levels ls)) :=
  ⟨⟨trivial, allVarsIn_encodeName lo hi c⟩, allVarsIn_levels lo hi ls⟩

/-- General `canonAt` agreement between two `apartTerm` encodings whose variable environments
agree pointwise under `canonAt`. -/
theorem canonAt_apartTerm_eq {d : Nat} {env₁ env₂ : List (Nat × Nat)}
    {σ₁ σ₂ : Nat → Term} {next₁ next₂ : Nat} (e : VExpr)
    (hσ : ∀ d' i, d ≤ d' → canonAt d' env₁ (σ₁ i) = canonAt d' env₂ (σ₂ i))
    (hfr₁ : ∀ i v, Preterm.Occurs v (σ₁ i) → v < next₁)
    (hfr₂ : ∀ i v, Preterm.Occurs v (σ₂ i) → v < next₂) :
    canonAt d env₁ (apartTerm σ₁ next₁ e).1 = canonAt d env₂ (apartTerm σ₂ next₂ e).1 := by
  induction e generalizing d env₁ env₂ σ₁ σ₂ next₁ next₂ with
  | bvar i => exact hσ d i (Nat.le_refl d)
  | sort l => exact canonAt_ground_eq d d env₁ env₂ (allVarsIn_mkUniv 0 0 l)
  | const c ls => exact canonAt_ground_eq d d env₁ env₂ (allVarsIn_mkConst 0 0 c ls)
  | app f a ihf iha =>
      rw [apartTerm_app_eq, apartTerm_app_eq, canonAt_mkApp, canonAt_mkApp,
        ihf hσ hfr₁ hfr₂, iha hσ hfr₁ hfr₂]
  | lam A b ihA ihb =>
      rw [apartTerm_lam_eq, apartTerm_lam_eq, canonAt_mkLam, canonAt_mkLam]
      have hA := ihA (d := d + 1) (fun d' i hd => hσ d' i (by omega))
        (fun i v hv => Nat.lt_succ_of_lt (hfr₁ i v hv))
        (fun i v hv => Nat.lt_succ_of_lt (hfr₂ i v hv))
      have hb := ihb (d := d + 1) (σ₁ := LeanLogic.bind (.var next₁) σ₁) (σ₂ := LeanLogic.bind (.var next₂) σ₂)
        (next₁ := next₁ + 1) (next₂ := next₂ + 1)
        (env₁ := (next₁, d) :: env₁) (env₂ := (next₂, d) :: env₂)
        (fun d' i hd => by
          cases i with
          | zero => simp [LeanLogic.bind, canonAt_var, substEnv]
          | succ j =>
              rw [LeanLogic.bind, LeanLogic.bind,
                canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr₁ j next₁ ho)),
                canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr₂ j next₂ ho))]
              exact hσ d' j (by omega))
        (fun i v hv => by cases i with
          | zero => cases hv; exact Nat.lt_succ_self _
          | succ j => exact Nat.lt_succ_of_lt (hfr₁ j v hv))
        (fun i v hv => by cases i with
          | zero => cases hv; exact Nat.lt_succ_self _
          | succ j => exact Nat.lt_succ_of_lt (hfr₂ j v hv))
      rw [hA, hb]
  | forallE A b ihA ihb =>
      rw [apartTerm_pi_eq, apartTerm_pi_eq, canonAt_mkPi, canonAt_mkPi]
      have hA := ihA (d := d + 1) (fun d' i hd => hσ d' i (by omega))
        (fun i v hv => Nat.lt_succ_of_lt (hfr₁ i v hv))
        (fun i v hv => Nat.lt_succ_of_lt (hfr₂ i v hv))
      have hb := ihb (d := d + 1) (σ₁ := LeanLogic.bind (.var next₁) σ₁) (σ₂ := LeanLogic.bind (.var next₂) σ₂)
        (next₁ := next₁ + 1) (next₂ := next₂ + 1)
        (env₁ := (next₁, d) :: env₁) (env₂ := (next₂, d) :: env₂)
        (fun d' i hd => by
          cases i with
          | zero => simp [LeanLogic.bind, canonAt_var, substEnv]
          | succ j =>
              rw [LeanLogic.bind, LeanLogic.bind,
                canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr₁ j next₁ ho)),
                canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr₂ j next₂ ho))]
              exact hσ d' j (by omega))
        (fun i v hv => by cases i with
          | zero => cases hv; exact Nat.lt_succ_self _
          | succ j => exact Nat.lt_succ_of_lt (hfr₁ j v hv))
        (fun i v hv => by cases i with
          | zero => cases hv; exact Nat.lt_succ_self _
          | succ j => exact Nat.lt_succ_of_lt (hfr₂ j v hv))
      rw [hA, hb]

theorem canonAt_apartTerm_shift {xs : List Nat} {next₁ next₂ : Nat}
    (h1 : ∀ v ∈ xs, 1 ≤ v ∧ v < next₁) (h2 : ∀ v ∈ xs, 1 ≤ v ∧ v < next₂) (e : VExpr) (d : Nat) :
    canonAt d [] (apartTerm (scopeSubst xs) next₁ e).1 =
    canonAt d [] (apartTerm (scopeSubst xs) next₂ e).1 :=
  canonAt_apartTerm_eq e (fun _ _ _ => rfl)
    (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn h1 i) hv).2)
    (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn h2 i) hv).2)

/-- Shifted `next₁`, `next₂` on the same `scopeSubst xs` always produce `CanonEq` terms. -/
theorem canonEq_apartTerm_shift {xs : List Nat} {next₁ next₂ : Nat}
    (h1 : ∀ v ∈ xs, 1 ≤ v ∧ v < next₁) (h2 : ∀ v ∈ xs, 1 ≤ v ∧ v < next₂) (e : VExpr) :
    CanonEq (apartTerm (scopeSubst xs) next₁ e).1 (apartTerm (scopeSubst xs) next₂ e).1 :=
  fun d _ _ => canonAt_apartTerm_shift h1 h2 e d

/-- Closed `VExpr` encoded via `exprApart` is `CanonEq` to any `apartTerm (scopeSubst xs) next`. -/
theorem canonEq_exprApart_of_closed {xs : List Nat} {next : Nat} {e : VExpr}
    (hcl : e.ClosedN 0) :
    CanonEq (exprApart e) (apartTerm (scopeSubst xs) next e).1 := by
  have hEq : exprApart e = (apartTerm (scopeSubst []) 1 e).1 :=
    apartTerm_congr_closed hcl (fun _ h => absurd h (Nat.not_lt_zero _))
  have hEq2 : (apartTerm (scopeSubst []) next e).1 = (apartTerm (scopeSubst xs) next e).1 :=
    apartTerm_congr_closed hcl (fun _ h => absurd h (Nat.not_lt_zero _))
  rw [hEq, ← hEq2]
  intro d _ _
  exact canonAt_apartTerm_eq e (fun _ _ _ => rfl)
    (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn (hi := 1) (fun _ h => by simp at h) i) hv).2)
    (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn (hi := next) (fun _ h => by simp at h) i) hv).2)

/-- Direct capture-free structural substitution of `a'` for `.var z` in `e`. -/
def substPreterm (z : Nat) (a' : Preterm) : Preterm → Preterm
  | .var i => if i = z then a' else .var i
  | .term t => .term t
  | .app f x => .app (substPreterm z a' f) (substPreterm z a' x)

theorem substPreterm_of_not_occurs {z : Nat} {a' e : Preterm} (h : ¬ Preterm.Occurs z e) :
    substPreterm z a' e = e := by
  induction e with
  | var i =>
      have hne : i ≠ z := fun heq => h (heq ▸ .var)
      simp [substPreterm, hne]
  | term _ => rfl
  | app f x ihf ihx =>
      simp only [substPreterm,
        ihf (fun ho => h (.function ho)),
        ihx (fun ho => h (.argument ho))]

theorem substPreterm_mkApp (z : Nat) (a' f x : Preterm) :
    substPreterm z a' (mkApp f x) = mkApp (substPreterm z a' f) (substPreterm z a' x) := rfl

theorem substPreterm_mkLam {z y : Nat} (hne : y ≠ z) (a' A b : Preterm) :
    substPreterm z a' (mkLam (.var y) A b) =
      mkLam (.var y) (substPreterm z a' A) (substPreterm z a' b) := by
  simp [mkLam, Preterm.applyArgs, substPreterm, hne]

theorem substPreterm_mkPi {z y : Nat} (hne : y ≠ z) (a' A b : Preterm) :
    substPreterm z a' (mkPi (.var y) A b) =
      mkPi (.var y) (substPreterm z a' A) (substPreterm z a' b) := by
  simp [mkPi, Preterm.applyArgs, substPreterm, hne]

theorem substPreterm_not_occurs_self {z : Nat} {a' e : Preterm} (ha : ¬ Preterm.Occurs z a') :
    ¬ Preterm.Occurs z (substPreterm z a' e) := by
  induction e with
  | var i =>
      unfold substPreterm
      split
      · exact ha
      · rename_i hne; intro ho; cases ho; exact hne rfl
  | term _ => intro ho; cases ho
  | app f x ihf ihx =>
      intro ho; cases ho with
      | function hf => exact ihf hf
      | argument hx => exact ihx hx

theorem substPreterm_not_occurs_other {z y : Nat} {a' e : Preterm}
    (ha : ¬ Preterm.Occurs y a') (he : ¬ Preterm.Occurs y e) :
    ¬ Preterm.Occurs y (substPreterm z a' e) := by
  induction e with
  | var i =>
      unfold substPreterm
      split
      · exact ha
      · exact he
  | term _ => intro ho; cases ho
  | app f x ihf ihx =>
      intro ho; cases ho with
      | function hf => exact ihf (fun h => he (.function h)) hf
      | argument hx => exact ihx (fun h => he (.argument h)) hx

theorem substPreterm_allVarsIn {z lo hi : Nat} {a' e : Preterm}
    (ha : AllVarsIn lo hi a') (he : AllVarsIn lo hi e) :
    AllVarsIn lo hi (substPreterm z a' e) := by
  induction e with
  | var i =>
      unfold substPreterm
      split
      · exact ha
      · exact he
  | term _ => trivial
  | app f x ihf ihx => exact ⟨ihf he.1, ihx he.2⟩

theorem substPreterm_apartTerm_hasType {z nextB cap : Nat} {a' : Preterm}
    {σ : Nat → Term} {B : VExpr}
    (hpos : 1 ≤ nextB) (hbound : nextB + binderCount B ≤ cap + 1)
    (hz : z < nextB)
    (hσ : ∀ i, LHasType (pubCtx cap) (substPreterm z a' (σ i)) exprSortIdx) :
    LHasType (pubCtx cap) (substPreterm z a' (apartTerm σ nextB B).1) exprSortIdx := by
  induction B generalizing σ nextB with
  | bvar i => exact hσ i
  | sort l =>
      have h0 : AllVarsIn 0 0 (apartTerm σ nextB (.sort l)).1 :=
        allVarsIn_op (lo := 0) (hi := 0) (fun t ht => by simp at ht; subst ht; exact allVarsIn_level 0 0 l)
      rw [substPreterm_of_not_occurs (fun ho => absurd (allVarsIn_bounds h0 ho).2 (Nat.not_lt_zero _))]
      exact hasType_mkUniv (hasType_level l)
  | const c ls =>
      have h0 : AllVarsIn 0 0 (apartTerm σ nextB (.const c ls)).1 :=
        allVarsIn_op (lo := 0) (hi := 0) (fun t ht => by
          simp at ht; rcases ht with rfl | rfl
          · exact allVarsIn_encodeName 0 0 c
          · exact allVarsIn_levels 0 0 ls)
      rw [substPreterm_of_not_occurs (fun ho => absurd (allVarsIn_bounds h0 ho).2 (Nat.not_lt_zero _))]
      exact hasType_mkConst (hasType_encodeName c) (hasType_levels ls)
  | app f u ihf ihu =>
      simp only [binderCount] at hbound
      rw [apartTerm_app_eq, substPreterm_mkApp]
      exact hasType_mkApp (ihf hpos (by omega) hz hσ) (ihu hpos (by omega) hz hσ)
  | lam A b ihA ihb =>
      simp only [binderCount] at hbound
      have hne : nextB ≠ z := by omega
      have hy : (pubCtx cap)[nextB]? = some (.bound exprSortIdx) := pubCtx_bound hpos (by omega)
      have hσ' : ∀ i, LHasType (pubCtx cap) (substPreterm z a' (LeanLogic.bind (.var nextB) σ i)) exprSortIdx := by
        intro i; cases i with
        | zero => simp [LeanLogic.bind, substPreterm, hne]; exact .var hy
        | succ j => exact hσ j
      rw [apartTerm_lam_eq, substPreterm_mkLam hne]
      exact hasType_mkLam hy (ihA (by omega) (by omega) (by omega) hσ)
        (ihb (by omega) (by omega) (by omega) hσ')
  | forallE A b ihA ihb =>
      simp only [binderCount] at hbound
      have hne : nextB ≠ z := by omega
      have hy : (pubCtx cap)[nextB]? = some (.bound exprSortIdx) := pubCtx_bound hpos (by omega)
      have hσ' : ∀ i, LHasType (pubCtx cap) (substPreterm z a' (LeanLogic.bind (.var nextB) σ i)) exprSortIdx := by
        intro i; cases i with
        | zero => simp [LeanLogic.bind, substPreterm, hne]; exact .var hy
        | succ j => exact hσ j
      rw [apartTerm_pi_eq, substPreterm_mkPi hne]
      exact hasType_mkPi hy (ihA (by omega) (by omega) (by omega) hσ)
        (ihb (by omega) (by omega) (by omega) hσ')

theorem canonAt_substPreterm_inst {xs : List Nat} {z nextA nextB nextR : Nat}
    {a B : VExpr}
    (hnextA : 1 ≤ nextA)
    (hxsZ : ∀ v ∈ xs, 1 ≤ v ∧ v < z)
    (hxsA : ∀ v ∈ xs, 1 ≤ v ∧ v < nextA)
    (hzB : z < nextB)
    (haB : nextA + binderCount a ≤ nextB)
    (hxsR : ∀ v ∈ xs, 1 ≤ v ∧ v < nextR) (d : Nat) :
    let a' := (apartTerm (scopeSubst xs) nextA a).1
    let B' := (apartTerm (LeanLogic.bind (.var z) (scopeSubst xs)) nextB B).1
    canonAt d [] (substPreterm z a' B') = canonAt d [] (apartTerm (scopeSubst xs) nextR (B.inst a)).1 := by
  dsimp only
  set a' := (apartTerm (scopeSubst xs) nextA a).1
  have haAll : AllVarsIn 1 (nextA + binderCount a) a' :=
    apartTerm_allVarsIn_total hnextA (scopeSubst_allVarsIn hxsA) a
  have haLtB : ∀ v, Preterm.Occurs v a' → v < nextB :=
    fun v hv => Nat.lt_of_lt_of_le (allVarsIn_bounds haAll hv).2 haB
  have hgen : ∀ (B : VExpr) (k d next₁ next₂ : Nat)
      (env₁ env₂ : List (Nat × Nat)) (σ₁ σ₂ : Nat → Term),
      z < next₁ →
      (∀ v, Preterm.Occurs v a' → v < next₁) →
      (∀ i v, Preterm.Occurs v (σ₁ i) → v < next₁) →
      (∀ i v, Preterm.Occurs v (σ₂ i) → v < next₂) →
      (∀ i, i < k → ¬ Preterm.Occurs z (σ₁ i) ∧
        ∀ d', d ≤ d' → canonAt d' env₁ (σ₁ i) = canonAt d' env₂ (σ₂ i)) →
      σ₁ k = .var z →
      (∀ i, i ≥ k → ¬ Preterm.Occurs z (σ₁ (i + 1)) ∧
        ∀ d', d ≤ d' → canonAt d' env₁ (σ₁ (i + 1)) = canonAt d' env₂ (σ₂ i)) →
      (∀ d', d ≤ d' → canonAt d' env₁ a' =
        canonAt d' env₂ (apartTerm (fun i => σ₂ (i + k)) next₂ a).1) →
      canonAt d env₁ (substPreterm z a' (apartTerm σ₁ next₁ B).1) =
        canonAt d env₂ (apartTerm σ₂ next₂ (B.inst a k)).1 := by
    intro B
    induction B with
    | bvar i =>
        intro k d next₁ next₂ env₁ env₂ σ₁ σ₂ _ _ _ _ hlt hk hgt haEq
        simp only [VExpr.inst, VExpr.instVar, apartTerm]
        by_cases h1 : i < k
        · simp only [h1, ↓reduceIte, apartTerm]
          rw [substPreterm_of_not_occurs (hlt i h1).1]
          exact (hlt i h1).2 d (Nat.le_refl d)
        · simp only [h1, ↓reduceIte]
          by_cases h2 : i = k
          · subst h2
            simp only [↓reduceIte, hk, substPreterm]
            rw [apartTerm_liftN_total]
            have hfn : (fun j => if j < 0 then σ₂ j else σ₂ (j + i)) = fun j => σ₂ (j + i) := by
              funext j; simp
            rw [hfn]
            exact haEq d (Nat.le_refl d)
          · simp only [h2, ↓reduceIte, apartTerm]
            have hpred : i = (i - 1) + 1 := by omega
            have hge : i - 1 ≥ k := by omega
            rw [hpred, substPreterm_of_not_occurs (hgt (i - 1) hge).1]
            exact (hgt (i - 1) hge).2 d (Nat.le_refl d)
    | sort l =>
        intro _ d next₁ next₂ env₁ env₂ σ₁ σ₂ _ _ _ _ _ _ _ _
        have h0 : AllVarsIn 0 0 (apartTerm σ₁ next₁ (.sort l)).1 :=
          allVarsIn_op (lo := 0) (hi := 0) (fun t ht => by simp at ht; subst ht; exact allVarsIn_level 0 0 l)
        rw [substPreterm_of_not_occurs (fun ho => absurd (allVarsIn_bounds h0 ho).2 (Nat.not_lt_zero _))]
        exact canonAt_ground_eq d d env₁ env₂ h0
    | const c ls =>
        intro _ d next₁ next₂ env₁ env₂ σ₁ σ₂ _ _ _ _ _ _ _ _
        have h0 : AllVarsIn 0 0 (apartTerm σ₁ next₁ (.const c ls)).1 :=
          allVarsIn_op (lo := 0) (hi := 0) (fun t ht => by
            simp at ht; rcases ht with rfl | rfl
            · exact allVarsIn_encodeName 0 0 c
            · exact allVarsIn_levels 0 0 ls)
        rw [substPreterm_of_not_occurs (fun ho => absurd (allVarsIn_bounds h0 ho).2 (Nat.not_lt_zero _))]
        exact canonAt_ground_eq d d env₁ env₂ h0
    | app f u ihf ihu =>
        intro k d next₁ next₂ env₁ env₂ σ₁ σ₂ hz1 ha1 hfr1 hfr2 hlt hk hgt haEq
        simp only [VExpr.inst]
        rw [apartTerm_app_eq, apartTerm_app_eq, substPreterm_mkApp, canonAt_mkApp, canonAt_mkApp,
          ihf k d next₁ next₂ env₁ env₂ σ₁ σ₂ hz1 ha1 hfr1 hfr2 hlt hk hgt haEq,
          ihu k d next₁ next₂ env₁ env₂ σ₁ σ₂ hz1 ha1 hfr1 hfr2 hlt hk hgt haEq]
    | lam A b ihA ihb =>
        intro k d next₁ next₂ env₁ env₂ σ₁ σ₂ hz1 ha1 hfr1 hfr2 hlt hk hgt haEq
        have hne : next₁ ≠ z := by omega
        simp only [VExpr.inst]
        rw [apartTerm_lam_eq, apartTerm_lam_eq, substPreterm_mkLam hne, canonAt_mkLam, canonAt_mkLam]
        congr 1
        · exact ihA k (d + 1) (next₁ + 1) (next₂ + 1) env₁ env₂ σ₁ σ₂
            (by omega) (fun v hv => Nat.lt_succ_of_lt (ha1 v hv))
            (fun i v hv => Nat.lt_succ_of_lt (hfr1 i v hv))
            (fun i v hv => Nat.lt_succ_of_lt (hfr2 i v hv))
            (fun i hi => ⟨(hlt i hi).1, fun d' hd => (hlt i hi).2 d' (by omega)⟩)
            hk
            (fun i hi => ⟨(hgt i hi).1, fun d' hd => (hgt i hi).2 d' (by omega)⟩)
            (fun d' hd => by
              rw [haEq d' (by omega)]
              exact canonAt_apartTerm_eq a (fun _ _ _ => rfl)
                (fun i v hv => hfr2 (i + k) v hv)
                (fun i v hv => Nat.lt_succ_of_lt (hfr2 (i + k) v hv)))
        · refine ihb (k + 1) (d + 1) (next₁ + 1) (next₂ + 1)
            ((next₁, d) :: env₁) ((next₂, d) :: env₂)
            (LeanLogic.bind (.var next₁) σ₁) (LeanLogic.bind (.var next₂) σ₂)
            (by omega) (fun v hv => Nat.lt_succ_of_lt (ha1 v hv))
            (fun i v hv => by cases i with
              | zero => cases hv; exact Nat.lt_succ_self _
              | succ j => exact Nat.lt_succ_of_lt (hfr1 j v hv))
            (fun i v hv => by cases i with
              | zero => cases hv; exact Nat.lt_succ_self _
              | succ j => exact Nat.lt_succ_of_lt (hfr2 j v hv))
            (fun i hi => ?_) (by simp [LeanLogic.bind, hk])
            (fun i hi => ?_) (fun d' hd => ?_)
          · cases i with
            | zero =>
                refine ⟨fun ho => by cases ho; omega, fun d' _ => ?_⟩
                simp [LeanLogic.bind, canonAt_var, substEnv]
            | succ j =>
                refine ⟨(hlt j (by omega)).1, fun d' hd => ?_⟩
                rw [LeanLogic.bind, LeanLogic.bind,
                  canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr1 j next₁ ho)),
                  canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr2 j next₂ ho))]
                exact (hlt j (by omega)).2 d' (by omega)
          · cases i with
            | zero => omega
            | succ j =>
                have hj : j ≥ k := by omega
                refine ⟨(hgt j hj).1, fun d' hd => ?_⟩
                simp only [LeanLogic.bind]
                rw [canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr1 (j + 1) next₁ ho)),
                  canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr2 j next₂ ho))]
                exact (hgt j hj).2 d' (by omega)
          · rw [canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (ha1 next₁ ho)),
              haEq d' (by omega)]
            exact canonAt_apartTerm_eq a (fun d'' i _ => by
              rw [show i + (k + 1) = (i + k) + 1 by omega]
              simp only [LeanLogic.bind]
              rw [canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr2 (i + k) next₂ ho))])
              (fun i v hv => hfr2 (i + k) v hv)
              (fun i v hv => Nat.lt_succ_of_lt (hfr2 (i + k) v hv))
    | forallE A b ihA ihb =>
        intro k d next₁ next₂ env₁ env₂ σ₁ σ₂ hz1 ha1 hfr1 hfr2 hlt hk hgt haEq
        have hne : next₁ ≠ z := by omega
        simp only [VExpr.inst]
        rw [apartTerm_pi_eq, apartTerm_pi_eq, substPreterm_mkPi hne, canonAt_mkPi, canonAt_mkPi]
        congr 1
        · exact ihA k (d + 1) (next₁ + 1) (next₂ + 1) env₁ env₂ σ₁ σ₂
            (by omega) (fun v hv => Nat.lt_succ_of_lt (ha1 v hv))
            (fun i v hv => Nat.lt_succ_of_lt (hfr1 i v hv))
            (fun i v hv => Nat.lt_succ_of_lt (hfr2 i v hv))
            (fun i hi => ⟨(hlt i hi).1, fun d' hd => (hlt i hi).2 d' (by omega)⟩)
            hk
            (fun i hi => ⟨(hgt i hi).1, fun d' hd => (hgt i hi).2 d' (by omega)⟩)
            (fun d' hd => by
              rw [haEq d' (by omega)]
              exact canonAt_apartTerm_eq a (fun _ _ _ => rfl)
                (fun i v hv => hfr2 (i + k) v hv)
                (fun i v hv => Nat.lt_succ_of_lt (hfr2 (i + k) v hv)))
        · refine ihb (k + 1) (d + 1) (next₁ + 1) (next₂ + 1)
            ((next₁, d) :: env₁) ((next₂, d) :: env₂)
            (LeanLogic.bind (.var next₁) σ₁) (LeanLogic.bind (.var next₂) σ₂)
            (by omega) (fun v hv => Nat.lt_succ_of_lt (ha1 v hv))
            (fun i v hv => by cases i with
              | zero => cases hv; exact Nat.lt_succ_self _
              | succ j => exact Nat.lt_succ_of_lt (hfr1 j v hv))
            (fun i v hv => by cases i with
              | zero => cases hv; exact Nat.lt_succ_self _
              | succ j => exact Nat.lt_succ_of_lt (hfr2 j v hv))
            (fun i hi => ?_) (by simp [LeanLogic.bind, hk])
            (fun i hi => ?_) (fun d' hd => ?_)
          · cases i with
            | zero =>
                refine ⟨fun ho => by cases ho; omega, fun d' _ => ?_⟩
                simp [LeanLogic.bind, canonAt_var, substEnv]
            | succ j =>
                refine ⟨(hlt j (by omega)).1, fun d' hd => ?_⟩
                rw [LeanLogic.bind, LeanLogic.bind,
                  canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr1 j next₁ ho)),
                  canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr2 j next₂ ho))]
                exact (hlt j (by omega)).2 d' (by omega)
          · cases i with
            | zero => omega
            | succ j =>
                have hj : j ≥ k := by omega
                refine ⟨(hgt j hj).1, fun d' hd => ?_⟩
                simp only [LeanLogic.bind]
                rw [canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr1 (j + 1) next₁ ho)),
                  canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr2 j next₂ ho))]
                exact (hgt j hj).2 d' (by omega)
          · rw [canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (ha1 next₁ ho)),
              haEq d' (by omega)]
            exact canonAt_apartTerm_eq a (fun d'' i _ => by
              rw [show i + (k + 1) = (i + k) + 1 by omega]
              simp only [LeanLogic.bind]
              rw [canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr2 (i + k) next₂ ho))])
              (fun i v hv => hfr2 (i + k) v hv)
              (fun i v hv => Nat.lt_succ_of_lt (hfr2 (i + k) v hv))
  exact hgen B 0 d nextB nextR [] [] (LeanLogic.bind (.var z) (scopeSubst xs)) (scopeSubst xs)
    (by omega) haLtB
    (fun i v hv => by cases i with
      | zero => cases hv; omega
      | succ j => exact Nat.lt_trans (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2 (by omega))
    (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn hxsR i) hv).2)
    (fun _ h => absurd h (Nat.not_lt_zero _)) rfl
    (fun i _ => ⟨fun ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) ho).2,
      fun _ _ => rfl⟩)
    (fun d' _ => canonAt_apartTerm_eq a (fun _ _ _ => rfl)
      (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn hxsA i) hv).2)
      (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn hxsR i) hv).2))

/-- Key semantic bridge: capture-free `substPreterm z a'` on `apartTerm (bind (.var z) σ) nextB B`
is `CanonEq` to `apartTerm σ nextR (B.inst a)` for ALL `B, a : VExpr` (no `ClosedN` needed!). -/
theorem canonEq_substPreterm_inst {xs : List Nat} {z nextA nextB nextR : Nat}
    {a B : VExpr}
    (hnextA : 1 ≤ nextA)
    (hxsZ : ∀ v ∈ xs, 1 ≤ v ∧ v < z)
    (hxsA : ∀ v ∈ xs, 1 ≤ v ∧ v < nextA)
    (hzB : z < nextB)
    (haB : nextA + binderCount a ≤ nextB)
    (hxsR : ∀ v ∈ xs, 1 ≤ v ∧ v < nextR) :
    let a' := (apartTerm (scopeSubst xs) nextA a).1
    let B' := (apartTerm (LeanLogic.bind (.var z) (scopeSubst xs)) nextB B).1
    CanonEq (substPreterm z a' B') (apartTerm (scopeSubst xs) nextR (B.inst a)).1 :=
  fun d _ _ => canonAt_substPreterm_inst hnextA hxsZ hxsA hzB haB hxsR d

theorem hasType_pubCtx_mono {cap₁ cap₂ s : Nat} {e : Preterm}
    (hle : cap₁ ≤ cap₂) (h : LHasType (pubCtx cap₁) e s) :
    LHasType (pubCtx cap₂) e s := by
  have hEq : pubCtx cap₁ ++ List.replicate (cap₂ - cap₁) (.bound exprSortIdx) = pubCtx cap₂ := by
    rw [pubCtx_append_dummies]; congr 1; omega
  rw [← hEq]
  exact h.weakenContext _

theorem pubCtx_getElem?_transfer {cap m index : Nat} {b : Binder}
    (h : (pubCtx cap)[index]? = some b) (hm : index ≤ m) :
    (pubCtx m)[index]? = some b := by
  cases index with
  | zero => simpa [pubCtx_zero] using h
  | succ i =>
      have hlt : i + 1 < (pubCtx cap).length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
        cases h
      rw [pubCtx_length] at hlt
      have h1 : (pubCtx cap)[i + 1]? = some (.bound exprSortIdx) :=
        pubCtx_bound (by omega) (by omega)
      rw [h1] at h
      cases h
      exact pubCtx_bound (by omega) hm

def pretermMaxVar : Preterm → Nat
  | .var i => i
  | .term _ => 0
  | .app f a => max (pretermMaxVar f) (pretermMaxVar a)

theorem hasType_pubCtx_shrink {cap m s : Nat} {e : Preterm} {rem : Context}
    (h : Preterm.HasType leanAlphaTheory.termSignature (pubCtx cap) e rem s)
    (hm : pretermMaxVar e ≤ m) :
    Preterm.HasType leanAlphaTheory.termSignature (pubCtx m) e rem s := by
  induction h with
  | var hget =>
      exact .var (pubCtx_getElem?_transfer hget hm)
  | term hsig =>
      exact .term hsig
  | bound hf hget ihf =>
      simp only [pretermMaxVar] at hm
      exact .bound (ihf (Nat.le_trans (Nat.le_max_left _ _) hm))
        (pubCtx_getElem?_transfer hget (Nat.le_trans (Nat.le_max_right _ _) hm))
  | regular hf ha ihf iha =>
      simp only [pretermMaxVar] at hm
      exact .regular (ihf (Nat.le_trans (Nat.le_max_left _ _) hm))
        (iha (Nat.le_trans (Nat.le_max_right _ _) hm))

theorem varsBelow_mono {n m : Nat} {e : Preterm} (h : n ≤ m) (hv : Preterm.VarsBelow n e) :
    Preterm.VarsBelow m e := by
  induction e with
  | var i => exact Nat.lt_of_lt_of_le hv h
  | term _ => trivial
  | app f a ihf iha => exact ⟨ihf hv.1, iha hv.2⟩

theorem varsBelow_of_occurs {n : Nat} {e : Preterm}
    (h : ∀ v, Preterm.Occurs v e → v < n) : Preterm.VarsBelow n e := by
  induction e with
  | var i => exact h i .var
  | term _ => trivial
  | app f a ihf iha => exact ⟨ihf (fun v hv => h v (.function hv)), iha (fun v hv => h v (.argument hv))⟩

theorem pretermMaxVar_varsBelow (e : Preterm) : Preterm.VarsBelow (pretermMaxVar e + 1) e := by
  induction e with
  | var i => simp [pretermMaxVar, Preterm.VarsBelow]
  | term _ => trivial
  | app f a ihf iha =>
      simp only [pretermMaxVar, Preterm.VarsBelow]
      exact ⟨varsBelow_mono (by omega) ihf, varsBelow_mono (by omega) iha⟩

theorem pubCtx_bound_bounds {cap x : Nat}
    (hx : (pubCtx cap)[x]? = some (.bound exprSortIdx)) : 1 ≤ x ∧ x ≤ cap := by
  cases x with
  | zero => rw [pubCtx_zero] at hx; cases hx
  | succ i =>
      have hlt : i + 1 < (pubCtx cap).length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hx
        cases hx
      rw [pubCtx_length] at hlt
      omega

theorem replaceVar_self (x : Nat) (e : Preterm) : replaceVar x (.var x) e = e := by
  induction e with
  | var i =>
      simp only [replaceVar]
      by_cases h : i = x
      · subst h; simp
      · simp [h]
  | term _ => rfl
  | app f a ihf iha => simp only [replaceVar, ihf, iha]

theorem replaceVar_size (x z : Nat) (e : Preterm) :
    pretermSize (replaceVar x (.var z) e) = pretermSize e := by
  induction e with
  | var i =>
      simp only [replaceVar]
      split <;> rfl
  | term _ => rfl
  | app f a ihf iha => simp only [replaceVar, pretermSize, ihf, iha]

theorem replaceVar_not_occurs_other {x y z : Nat} {e : Preterm}
    (hyz : y ≠ z) (hny : ¬ Preterm.Occurs y e) :
    ¬ Preterm.Occurs y (replaceVar x (.var z) e) := by
  intro ho
  rcases occurs_replaceVar_iff.mp ho with ⟨_, hz⟩ | ⟨_, he⟩
  · cases hz; exact hyz rfl
  · exact hny he

theorem replaceVar_hasType_pubCtx {cap x z s : Nat} {e : Preterm} {rem : Context}
    (hx : 1 ≤ x) (hz : (pubCtx cap)[z]? = some (.bound exprSortIdx))
    (h : Preterm.HasType leanAlphaTheory.termSignature (pubCtx cap) e rem s) :
    Preterm.HasType leanAlphaTheory.termSignature (pubCtx cap) (replaceVar x (.var z) e) rem s := by
  induction h with
  | @var i b hget =>
      simp only [replaceVar]
      by_cases hix : i = x
      · subst i
        simp only [beq_self_eq_true, ↓reduceIte]
        have hlt : x < (pubCtx cap).length := (List.getElem?_eq_some_iff.mp hget).1
        rw [pubCtx_length] at hlt
        have hb : (pubCtx cap)[x]? = some (.bound exprSortIdx) := pubCtx_bound hx (by omega)
        rw [hb] at hget
        cases hget
        exact Preterm.HasType.var hz
      · simp only [beq_iff_eq, hix, ↓reduceIte]
        exact Preterm.HasType.var hget
  | term hsig => exact .term hsig
  | @bound f i s' rem' ret hf hget ihf =>
      simp only [replaceVar]
      by_cases hix : i = x
      · subst i
        simp only [beq_self_eq_true, ↓reduceIte]
        have hlt : x < (pubCtx cap).length := (List.getElem?_eq_some_iff.mp hget).1
        rw [pubCtx_length] at hlt
        have hb : (pubCtx cap)[x]? = some (.bound exprSortIdx) := pubCtx_bound hx (by omega)
        rw [hb] at hget
        cases hget
        exact .bound ihf hz
      · simp only [beq_iff_eq, hix, ↓reduceIte]
        exact .bound ihf hget
  | regular hf ha ihf iha => exact .regular ihf iha

/-- Result of single-pass direct DAG variable substitution `x ↦ .var z` on `b`.
`.fresh` emits zero DAG nodes when `x` does not occur in `b`. -/
inductive SubstVarTry (hs : List Preterm) (st : DAGState hs) (x z : Nat) (b : Preterm) where
  | fresh (st' : DAGState hs) (hno : ¬ Preterm.Occurs x b) (ext : DAGExt st st')
  | ok (st' : DAGState hs) (res : Preterm) (root : Nat)
      (res_eq : res = replaceVar x (.var z) b)
      (hnoX : ¬ Preterm.Occurs x res)
      (hty : LHasType (pubCtx st'.cap) res exprSortIdx)
      (root_lt : root < st'.dag.nodes.size)
      (concl_eq : st'.concls[root]'(st'.valid.size_eq ▸ root_lt) = mkSubst (.var x) (.var z) b res)
      (ext : DAGExt st st')
  | fail (st' : DAGState hs) (ext : DAGExt st st')

/-- Emit a 1-node `substFresh` proof for `x ↦ .var z` on `b` (linear in `st`). -/
def emitSubstVarFreshDAG {hs : List Preterm} {x z : Nat} {b : Preterm}
    (st : DAGState hs) (hxPos : 1 ≤ x) (hxLe : x ≤ st.cap) (hzPos : 1 ≤ z) (hzLe : z ≤ st.cap)
    (hne : x ≠ z) (hb : LHasType (pubCtx st.cap) b exprSortIdx) (hno : ¬ Preterm.Occurs x b) :
    DAGRes hs st (mkSubst (.var x) (.var z) b b) :=
  st.pushRule substFreshAxIdx [.var x, .var z, b] [] [] (mkSubst (.var x) (.var z) b b)
    (check_substFresh (pubCtx_ground st.cap) (pubCtx_bound hxPos hxLe)
      (.var (pubCtx_bound hzPos hzLe)) hb (not_occurs_var_of_ne hne) hno) .nil

/-- Single-pass linear-ownership DAG emitter for `mkSubst (.var x) (.var z) b (replaceVar x (.var z) b)`
when `z` is fresh in `b`. Emits zero nodes for `x`-free subtrees (collapsing maximal `x`-free
subtrees into a single `substFresh` node at the parent) and returns `.fail` only if an inner binder
along a path to `x` shadows `x` or self-occurs in its domain type. -/
def tryEmitSubstVarDAG {hs : List Preterm} (x z : Nat)
    (hxPos : 1 ≤ x) (hzPos : 1 ≤ z) (hne : x ≠ z) :
    (st : DAGState hs) → x ≤ st.cap → z ≤ st.cap →
    (n : Nat) → (b : Preterm) → pretermSize b ≤ n →
    LHasType (pubCtx st.cap) b exprSortIdx → ¬ Preterm.Occurs z b →
    SubstVarTry hs st x z b
  | _, _, _, 0, b, hsz, _, _ => False.elim (by cases b <;> simp [pretermSize] at hsz)
  | st, hxLe, hzLe, n + 1, b, hsz, hb, hnzb =>
      match exprShapeOf b hb with
      | .var i =>
          if hix : i = x then
            have hres := st.pushRule substVarAxIdx [.var x, .var z] [] []
              (mkSubst (.var x) (.var z) (.var x) (.var z))
              (check_substVar (pubCtx_ground st.cap) (pubCtx_bound hxPos hxLe)
                (.var (pubCtx_bound hzPos hzLe)) (not_occurs_var_of_ne hne)) .nil
            let ⟨st', id, hlt, hc, hext⟩ := hres
            .ok st' (.var z) id
              (by subst hix; simp [replaceVar])
              (not_occurs_var_of_ne hne)
              (.var (pubCtx_bound hzPos (Nat.le_trans hzLe hext.cap_le)))
              hlt (by subst hix; exact hc) hext
          else
            .fresh st (fun ho => by cases ho; exact hix rfl) (DAGExt.refl st)
      | .univ l =>
          have hl := hasType_mkUniv_inv hb
          have hno : ¬ Preterm.Occurs x (mkUniv l) := fun h => by
            cases h with
            | function hf => cases hf
            | argument hl' => exact atomic_not_occurs_bound (pubCtx_wf st.cap) (by decide) hl (pubCtx_bound hxPos hxLe) hl'
          .fresh st hno (DAGExt.refl st)
      | .const c ls =>
          have ⟨hc, hls⟩ := hasType_mkConst_inv hb
          have hno : ¬ Preterm.Occurs x (mkConst c ls) := fun h => by
            cases h with
            | function hf => cases hf with
              | function h0 => cases h0
              | argument hc' => exact atomic_not_occurs_bound (pubCtx_wf st.cap) (by decide) hc (pubCtx_bound hxPos hxLe) hc'
            | argument hls' => exact atomic_not_occurs_bound (pubCtx_wf st.cap) (by decide) hls (pubCtx_bound hxPos hxLe) hls'
          .fresh st hno (DAGExt.refl st)
      | .app f u =>
          have ⟨hf, hu⟩ := hasType_mkApp_inv hb
          have hnzf : ¬ Preterm.Occurs z f := fun ho => hnzb (.function (.argument ho))
          have hnzu : ¬ Preterm.Occurs z u := fun ho => hnzb (.argument ho)
          have hszF : pretermSize f ≤ n := by simp [mkApp, Preterm.applyArgs, pretermSize] at hsz; omega
          have hszU : pretermSize u ≤ n := by simp [mkApp, Preterm.applyArgs, pretermSize] at hsz; omega
          match tryEmitSubstVarDAG x z hxPos hzPos hne st hxLe hzLe n f hszF hf hnzf with
          | .fail st1 hext1 => .fail st1 hext1
          | .fresh stF hnf hextF =>
              match tryEmitSubstVarDAG x z hxPos hzPos hne stF (Nat.le_trans hxLe hextF.cap_le) (Nat.le_trans hzLe hextF.cap_le)
                  n u hszU (hasType_pubCtx_mono hextF.cap_le hu) hnzu with
              | .fail st1 hext1 => .fail st1 (hextF.trans hext1)
              | .fresh stU hnu hextU =>
                  .fresh stU (fun ho => by
                    cases ho with
                    | function h1 => cases h1 with
                      | function h2 => cases h2
                      | argument h2 => exact hnf h2
                    | argument h1 => exact hnu h1) (hextF.trans hextU)
              | .ok st1 u' idU huEq hnoU huTy hltU hcU hext1 =>
                  have hext01 : DAGExt st st1 := hextF.trans hext1
                  have hx1 : x ≤ st1.cap := Nat.le_trans hxLe hext01.cap_le
                  have hz1 : z ≤ st1.cap := Nat.le_trans hzLe hext01.cap_le
                  have hf1 : LHasType (pubCtx st1.cap) f exprSortIdx := hasType_pubCtx_mono hext01.cap_le hf
                  let ⟨st2, idF, hltF, hcF, hext2⟩ := emitSubstVarFreshDAG st1 hxPos hx1 hzPos hz1 hne hf1 hnf
                  have hle2 : st1.cap ≤ st2.cap := hext2.cap_le
                  have hx2 : x ≤ st2.cap := Nat.le_trans hx1 hle2
                  have hz2 : z ≤ st2.cap := Nat.le_trans hz1 hle2
                  have huP := NodeAt.preserve ⟨hltU, hcU⟩ hext2
                  let ⟨st3, idA, hltA, hcA, hext3⟩ := st2.pushRule substAppAxIdx
                    [.var x, .var z, f, u, f, u'] [idF, idU]
                    [mkSubst (.var x) (.var z) f f, mkSubst (.var x) (.var z) u u']
                    (mkSubst (.var x) (.var z) (mkApp f u) (mkApp f u'))
                    (check_substApp (pubCtx_ground st2.cap) (pubCtx_bound hxPos hx2)
                      (.var (pubCtx_bound hzPos hz2))
                      (hasType_pubCtx_mono hle2 hf1) (hasType_pubCtx_mono (Nat.le_trans hext01.cap_le hle2) hu)
                      (hasType_pubCtx_mono hle2 hf1) (hasType_pubCtx_mono hle2 huTy)
                      (not_occurs_var_of_ne hne) hnf hnoU (.hyp rfl) (.hyp rfl))
                    (.cons ⟨hltF, hcF⟩ (.cons huP .nil))
                  .ok st3 (mkApp f u') idA
                    (by simp only [mkApp, Preterm.applyArgs, replaceVar]; rw [replaceVar_not_occurs hnf, huEq])
                    (fun ho => by
                      cases ho with
                      | function h1 => cases h1 with
                        | function h2 => cases h2
                        | argument h2 => exact hnf h2
                      | argument h1 => exact hnoU h1)
                    (hasType_mkApp (hasType_pubCtx_mono (Nat.le_trans hle2 hext3.cap_le) hf1)
                      (hasType_pubCtx_mono (Nat.le_trans hle2 hext3.cap_le) huTy))
                    hltA hcA (hext01.trans (hext2.trans hext3))
          | .ok st1 f' idF hfEq hnoF hfTy hltF hcF hext1 =>
              have hx1 : x ≤ st1.cap := Nat.le_trans hxLe hext1.cap_le
              have hz1 : z ≤ st1.cap := Nat.le_trans hzLe hext1.cap_le
              have hu1 : LHasType (pubCtx st1.cap) u exprSortIdx := hasType_pubCtx_mono hext1.cap_le hu
              match tryEmitSubstVarDAG x z hxPos hzPos hne st1 hx1 hz1 n u hszU hu1 hnzu with
              | .fail st2 hext2 => .fail st2 (hext1.trans hext2)
              | .fresh st1' hnu hext1' =>
                  have hx1' : x ≤ st1'.cap := Nat.le_trans hx1 hext1'.cap_le
                  have hz1' : z ≤ st1'.cap := Nat.le_trans hz1 hext1'.cap_le
                  have hu1' : LHasType (pubCtx st1'.cap) u exprSortIdx := hasType_pubCtx_mono hext1'.cap_le hu1
                  let ⟨st2, idU, hltU, hcU, hext2⟩ := emitSubstVarFreshDAG st1' hxPos hx1' hzPos hz1' hne hu1' hnu
                  have hle12 : st1.cap ≤ st2.cap := Nat.le_trans hext1'.cap_le hext2.cap_le
                  have hx2 : x ≤ st2.cap := Nat.le_trans hx1 hle12
                  have hz2 : z ≤ st2.cap := Nat.le_trans hz1 hle12
                  have hfP := NodeAt.preserve ⟨hltF, hcF⟩ (hext1'.trans hext2)
                  let ⟨st3, idA, hltA, hcA, hext3⟩ := st2.pushRule substAppAxIdx
                    [.var x, .var z, f, u, f', u] [idF, idU]
                    [mkSubst (.var x) (.var z) f f', mkSubst (.var x) (.var z) u u]
                    (mkSubst (.var x) (.var z) (mkApp f u) (mkApp f' u))
                    (check_substApp (pubCtx_ground st2.cap) (pubCtx_bound hxPos hx2)
                      (.var (pubCtx_bound hzPos hz2))
                      (hasType_pubCtx_mono (Nat.le_trans hext1.cap_le hle12) hf) (hasType_pubCtx_mono hle12 hu1)
                      (hasType_pubCtx_mono hle12 hfTy) (hasType_pubCtx_mono hle12 hu1)
                      (not_occurs_var_of_ne hne) hnoF hnu (.hyp rfl) (.hyp rfl))
                    (.cons hfP (.cons ⟨hltU, hcU⟩ .nil))
                  .ok st3 (mkApp f' u) idA
                    (by simp only [mkApp, Preterm.applyArgs, replaceVar]; rw [hfEq, replaceVar_not_occurs hnu])
                    (fun ho => by
                      cases ho with
                      | function h1 => cases h1 with
                        | function h2 => cases h2
                        | argument h2 => exact hnoF h2
                      | argument h1 => exact hnu h1)
                    (hasType_mkApp (hasType_pubCtx_mono (Nat.le_trans hle12 hext3.cap_le) hfTy)
                      (hasType_pubCtx_mono (Nat.le_trans hle12 hext3.cap_le) hu1))
                    hltA hcA (hext1.trans (hext1'.trans (hext2.trans hext3)))
              | .ok st2 u' idU huEq hnoU huTy hltU hcU hext2 =>
                  have hle2 : st1.cap ≤ st2.cap := hext2.cap_le
                  have hx2 : x ≤ st2.cap := Nat.le_trans hx1 hle2
                  have hz2 : z ≤ st2.cap := Nat.le_trans hz1 hle2
                  have hfP := NodeAt.preserve ⟨hltF, hcF⟩ hext2
                  let ⟨st3, idA, hltA, hcA, hext3⟩ := st2.pushRule substAppAxIdx
                    [.var x, .var z, f, u, f', u'] [idF, idU]
                    [mkSubst (.var x) (.var z) f f', mkSubst (.var x) (.var z) u u']
                    (mkSubst (.var x) (.var z) (mkApp f u) (mkApp f' u'))
                    (check_substApp (pubCtx_ground st2.cap) (pubCtx_bound hxPos hx2)
                      (.var (pubCtx_bound hzPos hz2))
                      (hasType_pubCtx_mono (Nat.le_trans hext1.cap_le hle2) hf) (hasType_pubCtx_mono hle2 hu1)
                      (hasType_pubCtx_mono hle2 hfTy) huTy
                      (not_occurs_var_of_ne hne) hnoF hnoU (.hyp rfl) (.hyp rfl))
                    (.cons hfP (.cons ⟨hltU, hcU⟩ .nil))
                  .ok st3 (mkApp f' u') idA
                    (by simp only [mkApp, Preterm.applyArgs, replaceVar]; rw [hfEq, huEq])
                    (fun ho => by
                      cases ho with
                      | function h1 => cases h1 with
                        | function h2 => cases h2
                        | argument h2 => exact hnoF h2
                      | argument h1 => exact hnoU h1)
                    (hasType_mkApp (hasType_pubCtx_mono (Nat.le_trans hle2 hext3.cap_le) hfTy)
                      (hasType_pubCtx_mono hext3.cap_le huTy))
                    hltA hcA (hext1.trans (hext2.trans hext3))
      | .lam y A s =>
          if hyx : y = x then
            .fail st (DAGExt.refl st)
          else
            have ⟨hy, hA, hs⟩ := hasType_mkLam_inv hb
            have ⟨hyPos, hyLe⟩ := pubCtx_bound_bounds hy
            have hnyz : y ≠ z := fun heq => hnzb (heq ▸ .function (.function (.argument .var)))
            have hnzA : ¬ Preterm.Occurs z A := fun ho => hnzb (.function (.argument ho))
            have hnzs : ¬ Preterm.Occurs z s := fun ho => hnzb (.argument ho)
            have hszA : pretermSize A ≤ n := by simp [mkLam, Preterm.applyArgs, pretermSize] at hsz; omega
            have hszs : pretermSize s ≤ n := by simp [mkLam, Preterm.applyArgs, pretermSize] at hsz; omega
            match tryEmitSubstVarDAG x z hxPos hzPos hne st hxLe hzLe n A hszA hA hnzA with
            | .fail st1 hext1 => .fail st1 hext1
            | .fresh stA hnA hextA =>
                match tryEmitSubstVarDAG x z hxPos hzPos hne stA (Nat.le_trans hxLe hextA.cap_le) (Nat.le_trans hzLe hextA.cap_le)
                    n s hszs (hasType_pubCtx_mono hextA.cap_le hs) hnzs with
                | .fail st1 hext1 => .fail st1 (hextA.trans hext1)
                | .fresh stS hns hextS =>
                    .fresh stS (fun ho => by
                      cases ho with
                      | function h1 => cases h1 with
                        | function h2 => cases h2 with
                          | function h3 => cases h3
                          | argument h3 => cases h3; exact hyx rfl
                        | argument h2 => exact hnA h2
                      | argument h1 => exact hns h1) (hextA.trans hextS)
                | .ok st1 s' idS hsEq hnos hsTy hltS hcS hext1 =>
                    have hext01 : DAGExt st st1 := hextA.trans hext1
                    if hnyA : occursBool y A = false then
                      have hnyA' : ¬ Preterm.Occurs y A := (occursBool_false_iff y A).mp hnyA
                      have hx1 : x ≤ st1.cap := Nat.le_trans hxLe hext01.cap_le
                      have hz1 : z ≤ st1.cap := Nat.le_trans hzLe hext01.cap_le
                      have hA1 : LHasType (pubCtx st1.cap) A exprSortIdx := hasType_pubCtx_mono hext01.cap_le hA
                      let ⟨st2, idA, hltA, hcA, hext2⟩ := emitSubstVarFreshDAG st1 hxPos hx1 hzPos hz1 hne hA1 hnA
                      have hle2 : st1.cap ≤ st2.cap := hext2.cap_le
                      have hx2 : x ≤ st2.cap := Nat.le_trans hx1 hle2
                      have hz2 : z ≤ st2.cap := Nat.le_trans hz1 hle2
                      have hy2 : y ≤ st2.cap := Nat.le_trans hyLe (Nat.le_trans hext01.cap_le hle2)
                      have hsP := NodeAt.preserve ⟨hltS, hcS⟩ hext2
                      let ⟨st3, idL, hltL, hcL, hext3⟩ := st2.pushRule substLamAxIdx
                        [.var x, .var y, .var z, A, A, s, s'] [idA, idS]
                        [mkSubst (.var x) (.var z) A A, mkSubst (.var x) (.var z) s s']
                        (mkSubst (.var x) (.var z) (mkLam (.var y) A s) (mkLam (.var y) A s'))
                        (check_substLam (pubCtx_ground st2.cap) (pubCtx_bound hxPos hx2) (pubCtx_bound hyPos hy2)
                          (Ne.symm hyx) (.var (pubCtx_bound hzPos hz2))
                          (hasType_pubCtx_mono hle2 hA1) (hasType_pubCtx_mono hle2 hA1)
                          (hasType_pubCtx_mono (Nat.le_trans hext01.cap_le hle2) hs) (hasType_pubCtx_mono hle2 hsTy)
                          (not_occurs_var_of_ne hne) hnA hnos (not_occurs_var_of_ne hnyz) hnyA' hnyA'
                          (.hyp rfl) (.hyp rfl))
                        (.cons ⟨hltA, hcA⟩ (.cons hsP .nil))
                      .ok st3 (mkLam (.var y) A s') idL
                        (by simp only [mkLam, Preterm.applyArgs, replaceVar, beq_iff_eq, hyx, ↓reduceIte]
                            rw [replaceVar_not_occurs hnA, hsEq])
                        (fun ho => by
                          cases ho with
                          | function h1 => cases h1 with
                            | function h2 => cases h2 with
                              | function h3 => cases h3
                              | argument h3 => cases h3; exact hyx rfl
                            | argument h2 => exact hnA h2
                          | argument h1 => exact hnos h1)
                        (hasType_mkLam (pubCtx_bound hyPos (Nat.le_trans hy2 hext3.cap_le))
                          (hasType_pubCtx_mono (Nat.le_trans hle2 hext3.cap_le) hA1)
                          (hasType_pubCtx_mono (Nat.le_trans hle2 hext3.cap_le) hsTy))
                        hltL hcL (hext01.trans (hext2.trans hext3))
                    else .fail st1 hext01
            | .ok st1 A' idA hAEq hnoA hATy hltA hcA hext1 =>
                if hnyA : occursBool y A = false then
                  have hnyA' : ¬ Preterm.Occurs y A := (occursBool_false_iff y A).mp hnyA
                  have hnyA'' : ¬ Preterm.Occurs y A' := hAEq ▸ replaceVar_not_occurs_other hnyz hnyA'
                  have hx1 : x ≤ st1.cap := Nat.le_trans hxLe hext1.cap_le
                  have hz1 : z ≤ st1.cap := Nat.le_trans hzLe hext1.cap_le
                  have hs1 : LHasType (pubCtx st1.cap) s exprSortIdx := hasType_pubCtx_mono hext1.cap_le hs
                  match tryEmitSubstVarDAG x z hxPos hzPos hne st1 hx1 hz1 n s hszs hs1 hnzs with
                  | .fail st2 hext2 => .fail st2 (hext1.trans hext2)
                  | .fresh st1' hns hext1' =>
                      have hx1' : x ≤ st1'.cap := Nat.le_trans hx1 hext1'.cap_le
                      have hz1' : z ≤ st1'.cap := Nat.le_trans hz1 hext1'.cap_le
                      have hs1' : LHasType (pubCtx st1'.cap) s exprSortIdx := hasType_pubCtx_mono hext1'.cap_le hs1
                      let ⟨st2, idS, hltS, hcS, hext2⟩ := emitSubstVarFreshDAG st1' hxPos hx1' hzPos hz1' hne hs1' hns
                      have hle12 : st1.cap ≤ st2.cap := Nat.le_trans hext1'.cap_le hext2.cap_le
                      have hx2 : x ≤ st2.cap := Nat.le_trans hx1 hle12
                      have hz2 : z ≤ st2.cap := Nat.le_trans hz1 hle12
                      have hy2 : y ≤ st2.cap := Nat.le_trans hyLe (Nat.le_trans hext1.cap_le hle12)
                      have hAP := NodeAt.preserve ⟨hltA, hcA⟩ (hext1'.trans hext2)
                      let ⟨st3, idL, hltL, hcL, hext3⟩ := st2.pushRule substLamAxIdx
                        [.var x, .var y, .var z, A, A', s, s] [idA, idS]
                        [mkSubst (.var x) (.var z) A A', mkSubst (.var x) (.var z) s s]
                        (mkSubst (.var x) (.var z) (mkLam (.var y) A s) (mkLam (.var y) A' s))
                        (check_substLam (pubCtx_ground st2.cap) (pubCtx_bound hxPos hx2) (pubCtx_bound hyPos hy2)
                          (Ne.symm hyx) (.var (pubCtx_bound hzPos hz2))
                          (hasType_pubCtx_mono (Nat.le_trans hext1.cap_le hle12) hA) (hasType_pubCtx_mono hle12 hATy)
                          (hasType_pubCtx_mono hle12 hs1) (hasType_pubCtx_mono hle12 hs1)
                          (not_occurs_var_of_ne hne) hnoA hns (not_occurs_var_of_ne hnyz) hnyA' hnyA''
                          (.hyp rfl) (.hyp rfl))
                        (.cons hAP (.cons ⟨hltS, hcS⟩ .nil))
                      .ok st3 (mkLam (.var y) A' s) idL
                        (by simp only [mkLam, Preterm.applyArgs, replaceVar, beq_iff_eq, hyx, ↓reduceIte]
                            rw [hAEq, replaceVar_not_occurs hns])
                        (fun ho => by
                          cases ho with
                          | function h1 => cases h1 with
                            | function h2 => cases h2 with
                              | function h3 => cases h3
                              | argument h3 => cases h3; exact hyx rfl
                            | argument h2 => exact hnoA h2
                          | argument h1 => exact hns h1)
                        (hasType_mkLam (pubCtx_bound hyPos (Nat.le_trans hy2 hext3.cap_le))
                          (hasType_pubCtx_mono (Nat.le_trans hle12 hext3.cap_le) hATy)
                          (hasType_pubCtx_mono (Nat.le_trans hle12 hext3.cap_le) hs1))
                        hltL hcL (hext1.trans (hext1'.trans (hext2.trans hext3)))
                  | .ok st2 s' idS hsEq hnos hsTy hltS hcS hext2 =>
                      have hle2 : st1.cap ≤ st2.cap := hext2.cap_le
                      have hx2 : x ≤ st2.cap := Nat.le_trans hx1 hle2
                      have hz2 : z ≤ st2.cap := Nat.le_trans hz1 hle2
                      have hy2 : y ≤ st2.cap := Nat.le_trans hyLe (Nat.le_trans hext1.cap_le hle2)
                      have hAP := NodeAt.preserve ⟨hltA, hcA⟩ hext2
                      let ⟨st3, idL, hltL, hcL, hext3⟩ := st2.pushRule substLamAxIdx
                        [.var x, .var y, .var z, A, A', s, s'] [idA, idS]
                        [mkSubst (.var x) (.var z) A A', mkSubst (.var x) (.var z) s s']
                        (mkSubst (.var x) (.var z) (mkLam (.var y) A s) (mkLam (.var y) A' s'))
                        (check_substLam (pubCtx_ground st2.cap) (pubCtx_bound hxPos hx2) (pubCtx_bound hyPos hy2)
                          (Ne.symm hyx) (.var (pubCtx_bound hzPos hz2))
                          (hasType_pubCtx_mono (Nat.le_trans hext1.cap_le hle2) hA) (hasType_pubCtx_mono hle2 hATy)
                          (hasType_pubCtx_mono hle2 hs1) hsTy
                          (not_occurs_var_of_ne hne) hnoA hnos (not_occurs_var_of_ne hnyz) hnyA' hnyA''
                          (.hyp rfl) (.hyp rfl))
                        (.cons hAP (.cons ⟨hltS, hcS⟩ .nil))
                      .ok st3 (mkLam (.var y) A' s') idL
                        (by simp only [mkLam, Preterm.applyArgs, replaceVar, beq_iff_eq, hyx, ↓reduceIte]
                            rw [hAEq, hsEq])
                        (fun ho => by
                          cases ho with
                          | function h1 => cases h1 with
                            | function h2 => cases h2 with
                              | function h3 => cases h3
                              | argument h3 => cases h3; exact hyx rfl
                            | argument h2 => exact hnoA h2
                          | argument h1 => exact hnos h1)
                        (hasType_mkLam (pubCtx_bound hyPos (Nat.le_trans hy2 hext3.cap_le))
                          (hasType_pubCtx_mono (Nat.le_trans hle2 hext3.cap_le) hATy)
                          (hasType_pubCtx_mono hext3.cap_le hsTy))
                        hltL hcL (hext1.trans (hext2.trans hext3))
                else .fail st1 hext1
      | .pi y A s =>
          if hyx : y = x then
            .fail st (DAGExt.refl st)
          else
            have ⟨hy, hA, hs⟩ := hasType_mkPi_inv hb
            have ⟨hyPos, hyLe⟩ := pubCtx_bound_bounds hy
            have hnyz : y ≠ z := fun heq => hnzb (heq ▸ .function (.function (.argument .var)))
            have hnzA : ¬ Preterm.Occurs z A := fun ho => hnzb (.function (.argument ho))
            have hnzs : ¬ Preterm.Occurs z s := fun ho => hnzb (.argument ho)
            have hszA : pretermSize A ≤ n := by simp [mkPi, Preterm.applyArgs, pretermSize] at hsz; omega
            have hszs : pretermSize s ≤ n := by simp [mkPi, Preterm.applyArgs, pretermSize] at hsz; omega
            match tryEmitSubstVarDAG x z hxPos hzPos hne st hxLe hzLe n A hszA hA hnzA with
            | .fail st1 hext1 => .fail st1 hext1
            | .fresh stA hnA hextA =>
                match tryEmitSubstVarDAG x z hxPos hzPos hne stA (Nat.le_trans hxLe hextA.cap_le) (Nat.le_trans hzLe hextA.cap_le)
                    n s hszs (hasType_pubCtx_mono hextA.cap_le hs) hnzs with
                | .fail st1 hext1 => .fail st1 (hextA.trans hext1)
                | .fresh stS hns hextS =>
                    .fresh stS (fun ho => by
                      cases ho with
                      | function h1 => cases h1 with
                        | function h2 => cases h2 with
                          | function h3 => cases h3
                          | argument h3 => cases h3; exact hyx rfl
                        | argument h2 => exact hnA h2
                      | argument h1 => exact hns h1) (hextA.trans hextS)
                | .ok st1 s' idS hsEq hnos hsTy hltS hcS hext1 =>
                    have hext01 : DAGExt st st1 := hextA.trans hext1
                    if hnyA : occursBool y A = false then
                      have hnyA' : ¬ Preterm.Occurs y A := (occursBool_false_iff y A).mp hnyA
                      have hx1 : x ≤ st1.cap := Nat.le_trans hxLe hext01.cap_le
                      have hz1 : z ≤ st1.cap := Nat.le_trans hzLe hext01.cap_le
                      have hA1 : LHasType (pubCtx st1.cap) A exprSortIdx := hasType_pubCtx_mono hext01.cap_le hA
                      let ⟨st2, idA, hltA, hcA, hext2⟩ := emitSubstVarFreshDAG st1 hxPos hx1 hzPos hz1 hne hA1 hnA
                      have hle2 : st1.cap ≤ st2.cap := hext2.cap_le
                      have hx2 : x ≤ st2.cap := Nat.le_trans hx1 hle2
                      have hz2 : z ≤ st2.cap := Nat.le_trans hz1 hle2
                      have hy2 : y ≤ st2.cap := Nat.le_trans hyLe (Nat.le_trans hext01.cap_le hle2)
                      have hsP := NodeAt.preserve ⟨hltS, hcS⟩ hext2
                      let ⟨st3, idL, hltL, hcL, hext3⟩ := st2.pushRule substPiAxIdx
                        [.var x, .var y, .var z, A, A, s, s'] [idA, idS]
                        [mkSubst (.var x) (.var z) A A, mkSubst (.var x) (.var z) s s']
                        (mkSubst (.var x) (.var z) (mkPi (.var y) A s) (mkPi (.var y) A s'))
                        (check_substPi (pubCtx_ground st2.cap) (pubCtx_bound hxPos hx2) (pubCtx_bound hyPos hy2)
                          (Ne.symm hyx) (.var (pubCtx_bound hzPos hz2))
                          (hasType_pubCtx_mono hle2 hA1) (hasType_pubCtx_mono hle2 hA1)
                          (hasType_pubCtx_mono (Nat.le_trans hext01.cap_le hle2) hs) (hasType_pubCtx_mono hle2 hsTy)
                          (not_occurs_var_of_ne hne) hnA hnos (not_occurs_var_of_ne hnyz) hnyA' hnyA'
                          (.hyp rfl) (.hyp rfl))
                        (.cons ⟨hltA, hcA⟩ (.cons hsP .nil))
                      .ok st3 (mkPi (.var y) A s') idL
                        (by simp only [mkPi, Preterm.applyArgs, replaceVar, beq_iff_eq, hyx, ↓reduceIte]
                            rw [replaceVar_not_occurs hnA, hsEq])
                        (fun ho => by
                          cases ho with
                          | function h1 => cases h1 with
                            | function h2 => cases h2 with
                              | function h3 => cases h3
                              | argument h3 => cases h3; exact hyx rfl
                            | argument h2 => exact hnA h2
                          | argument h1 => exact hnos h1)
                        (hasType_mkPi (pubCtx_bound hyPos (Nat.le_trans hy2 hext3.cap_le))
                          (hasType_pubCtx_mono (Nat.le_trans hle2 hext3.cap_le) hA1)
                          (hasType_pubCtx_mono (Nat.le_trans hle2 hext3.cap_le) hsTy))
                        hltL hcL (hext01.trans (hext2.trans hext3))
                    else .fail st1 hext01
            | .ok st1 A' idA hAEq hnoA hATy hltA hcA hext1 =>
                if hnyA : occursBool y A = false then
                  have hnyA' : ¬ Preterm.Occurs y A := (occursBool_false_iff y A).mp hnyA
                  have hnyA'' : ¬ Preterm.Occurs y A' := hAEq ▸ replaceVar_not_occurs_other hnyz hnyA'
                  have hx1 : x ≤ st1.cap := Nat.le_trans hxLe hext1.cap_le
                  have hz1 : z ≤ st1.cap := Nat.le_trans hzLe hext1.cap_le
                  have hs1 : LHasType (pubCtx st1.cap) s exprSortIdx := hasType_pubCtx_mono hext1.cap_le hs
                  match tryEmitSubstVarDAG x z hxPos hzPos hne st1 hx1 hz1 n s hszs hs1 hnzs with
                  | .fail st2 hext2 => .fail st2 (hext1.trans hext2)
                  | .fresh st1' hns hext1' =>
                      have hx1' : x ≤ st1'.cap := Nat.le_trans hx1 hext1'.cap_le
                      have hz1' : z ≤ st1'.cap := Nat.le_trans hz1 hext1'.cap_le
                      have hs1' : LHasType (pubCtx st1'.cap) s exprSortIdx := hasType_pubCtx_mono hext1'.cap_le hs1
                      let ⟨st2, idS, hltS, hcS, hext2⟩ := emitSubstVarFreshDAG st1' hxPos hx1' hzPos hz1' hne hs1' hns
                      have hle12 : st1.cap ≤ st2.cap := Nat.le_trans hext1'.cap_le hext2.cap_le
                      have hx2 : x ≤ st2.cap := Nat.le_trans hx1 hle12
                      have hz2 : z ≤ st2.cap := Nat.le_trans hz1 hle12
                      have hy2 : y ≤ st2.cap := Nat.le_trans hyLe (Nat.le_trans hext1.cap_le hle12)
                      have hAP := NodeAt.preserve ⟨hltA, hcA⟩ (hext1'.trans hext2)
                      let ⟨st3, idL, hltL, hcL, hext3⟩ := st2.pushRule substPiAxIdx
                        [.var x, .var y, .var z, A, A', s, s] [idA, idS]
                        [mkSubst (.var x) (.var z) A A', mkSubst (.var x) (.var z) s s]
                        (mkSubst (.var x) (.var z) (mkPi (.var y) A s) (mkPi (.var y) A' s))
                        (check_substPi (pubCtx_ground st2.cap) (pubCtx_bound hxPos hx2) (pubCtx_bound hyPos hy2)
                          (Ne.symm hyx) (.var (pubCtx_bound hzPos hz2))
                          (hasType_pubCtx_mono (Nat.le_trans hext1.cap_le hle12) hA) (hasType_pubCtx_mono hle12 hATy)
                          (hasType_pubCtx_mono hle12 hs1) (hasType_pubCtx_mono hle12 hs1)
                          (not_occurs_var_of_ne hne) hnoA hns (not_occurs_var_of_ne hnyz) hnyA' hnyA''
                          (.hyp rfl) (.hyp rfl))
                        (.cons hAP (.cons ⟨hltS, hcS⟩ .nil))
                      .ok st3 (mkPi (.var y) A' s) idL
                        (by simp only [mkPi, Preterm.applyArgs, replaceVar, beq_iff_eq, hyx, ↓reduceIte]
                            rw [hAEq, replaceVar_not_occurs hns])
                        (fun ho => by
                          cases ho with
                          | function h1 => cases h1 with
                            | function h2 => cases h2 with
                              | function h3 => cases h3
                              | argument h3 => cases h3; exact hyx rfl
                            | argument h2 => exact hnoA h2
                          | argument h1 => exact hns h1)
                        (hasType_mkPi (pubCtx_bound hyPos (Nat.le_trans hy2 hext3.cap_le))
                          (hasType_pubCtx_mono (Nat.le_trans hle12 hext3.cap_le) hATy)
                          (hasType_pubCtx_mono (Nat.le_trans hle12 hext3.cap_le) hs1))
                        hltL hcL (hext1.trans (hext1'.trans (hext2.trans hext3)))
                  | .ok st2 s' idS hsEq hnos hsTy hltS hcS hext2 =>
                      have hle2 : st1.cap ≤ st2.cap := hext2.cap_le
                      have hx2 : x ≤ st2.cap := Nat.le_trans hx1 hle2
                      have hz2 : z ≤ st2.cap := Nat.le_trans hz1 hle2
                      have hy2 : y ≤ st2.cap := Nat.le_trans hyLe (Nat.le_trans hext1.cap_le hle2)
                      have hAP := NodeAt.preserve ⟨hltA, hcA⟩ hext2
                      let ⟨st3, idL, hltL, hcL, hext3⟩ := st2.pushRule substPiAxIdx
                        [.var x, .var y, .var z, A, A', s, s'] [idA, idS]
                        [mkSubst (.var x) (.var z) A A', mkSubst (.var x) (.var z) s s']
                        (mkSubst (.var x) (.var z) (mkPi (.var y) A s) (mkPi (.var y) A' s'))
                        (check_substPi (pubCtx_ground st2.cap) (pubCtx_bound hxPos hx2) (pubCtx_bound hyPos hy2)
                          (Ne.symm hyx) (.var (pubCtx_bound hzPos hz2))
                          (hasType_pubCtx_mono (Nat.le_trans hext1.cap_le hle2) hA) (hasType_pubCtx_mono hle2 hATy)
                          (hasType_pubCtx_mono hle2 hs1) hsTy
                          (not_occurs_var_of_ne hne) hnoA hnos (not_occurs_var_of_ne hnyz) hnyA' hnyA''
                          (.hyp rfl) (.hyp rfl))
                        (.cons hAP (.cons ⟨hltS, hcS⟩ .nil))
                      .ok st3 (mkPi (.var y) A' s') idL
                        (by simp only [mkPi, Preterm.applyArgs, replaceVar, beq_iff_eq, hyx, ↓reduceIte]
                            rw [hAEq, hsEq])
                        (fun ho => by
                          cases ho with
                          | function h1 => cases h1 with
                            | function h2 => cases h2 with
                              | function h3 => cases h3
                              | argument h3 => cases h3; exact hyx rfl
                            | argument h2 => exact hnoA h2
                          | argument h1 => exact hnos h1)
                        (hasType_mkPi (pubCtx_bound hyPos (Nat.le_trans hy2 hext3.cap_le))
                          (hasType_pubCtx_mono (Nat.le_trans hle2 hext3.cap_le) hATy)
                          (hasType_pubCtx_mono hext3.cap_le hsTy))
                        hltL hcL (hext1.trans (hext2.trans hext3))
                else .fail st1 hext1

/-- Unified `CanonEq` inversion for binder bodies (`lam`/`pi`), covering same-var, direct one-sided
renaming, and fresh-var renaming simultaneously, with no rebasing needed. -/
theorem canonEq_body_rename {x₁ x₂ z : Nat} {A₁ A₂ b₁ b₂ : Preterm}
    (hbody : ∀ d, Preterm.VarsBelow d b₁ → Preterm.VarsBelow d b₂ →
      Preterm.VarsBelow d A₁ → Preterm.VarsBelow d A₂ → x₁ < d → x₂ < d →
      canonAt (d + 1) [(x₁, d)] b₁ = canonAt (d + 1) [(x₂, d)] b₂)
    (hnz1 : ¬ Preterm.Occurs z b₁ ∨ z = x₁)
    (hnz2 : ¬ Preterm.Occurs z b₂ ∨ z = x₂) :
    CanonEq (replaceVar x₁ (.var z) b₁) (replaceVar x₂ (.var z) b₂) := by
  let b₁' := replaceVar x₁ (.var z) b₁
  let b₂' := replaceVar x₂ (.var z) b₂
  let d := max (max x₁ (max x₂ z)) (max (max (pretermMaxVar A₁) (pretermMaxVar A₂))
    (max (pretermMaxVar b₁) (pretermMaxVar b₂))) + 1
  have hvb1 : Preterm.VarsBelow d b₁ := varsBelow_mono (by omega) (pretermMaxVar_varsBelow b₁)
  have hvb2 : Preterm.VarsBelow d b₂ := varsBelow_mono (by omega) (pretermMaxVar_varsBelow b₂)
  have hvbA1 : Preterm.VarsBelow d A₁ := varsBelow_mono (by omega) (pretermMaxVar_varsBelow A₁)
  have hvbA2 : Preterm.VarsBelow d A₂ := varsBelow_mono (by omega) (pretermMaxVar_varsBelow A₂)
  have hvb1' : Preterm.VarsBelow d b₁' := by
    refine varsBelow_of_occurs fun v hv => ?_
    rcases occurs_replaceVar_iff.mp hv with ⟨_, hz⟩ | ⟨_, h1⟩
    · cases hz; omega
    · exact hvb1.occurs_lt h1
  have hvb2' : Preterm.VarsBelow d b₂' := by
    refine varsBelow_of_occurs fun v hv => ?_
    rcases occurs_replaceVar_iff.mp hv with ⟨_, hz⟩ | ⟨_, h2⟩
    · cases hz; omega
    · exact hvb2.occurs_lt h2
  have hstep1 : canonAt (d + 1) [(z, d)] b₁' = canonAt (d + 1) [(x₁, d)] b₁ := by
    rcases hnz1 with hno | rfl
    · exact canonAt_replaceVar_var hno (fun i hi => by
        by_cases hix : i = x₁
        · subst hix; simp [substEnv]
        · simp [substEnv, hix, hi])
    · dsimp only [b₁']; rw [replaceVar_self]
  have hstep2 : canonAt (d + 1) [(z, d)] b₂' = canonAt (d + 1) [(x₂, d)] b₂ := by
    rcases hnz2 with hno | rfl
    · exact canonAt_replaceVar_var hno (fun i hi => by
        by_cases hix : i = x₂
        · subst hix; simp [substEnv]
        · simp [substEnv, hix, hi])
    · dsimp only [b₂']; rw [replaceVar_self]
  have heq : canonAt (d + 1) [(z, d)] b₁' = canonAt (d + 1) [(z, d)] b₂' :=
    hstep1.trans ((hbody d hvb1 hvb2 hvbA1 hvbA2 (by omega) (by omega)).trans hstep2.symm)
  have hrew1 : replaceVar z (.var d) (canonAt (d + 1) [] b₁') = canonAt (d + 1) [(z, d)] b₁' :=
    replaceVar_canonAt (by omega) (fun _ h => by simp at h)
  have hrew2 : replaceVar z (.var d) (canonAt (d + 1) [] b₂') = canonAt (d + 1) [(z, d)] b₂' :=
    replaceVar_canonAt (by omega) (fun _ h => by simp at h)
  rw [← hrew1, ← hrew2] at heq
  have hnd1 : ¬ Preterm.Occurs d (canonAt (d + 1) [] b₁') :=
    not_occurs_canonAt_nil (Nat.lt_succ_self d) (not_occurs_of_varsBelow (Nat.le_refl d) hvb1')
  have hnd2 : ¬ Preterm.Occurs d (canonAt (d + 1) [] b₂') :=
    not_occurs_canonAt_nil (Nat.lt_succ_self d) (not_occurs_of_varsBelow (Nat.le_refl d) hvb2')
  have hcan : canonAt (d + 1) [] b₁' = canonAt (d + 1) [] b₂' := by
    have h := congrArg (replaceVar d (.var z)) heq
    rwa [replaceVar_inv_var hnd1, replaceVar_inv_var hnd2] at h
  exact canonEq_of_at_one (varsBelow_mono (Nat.le_succ d) hvb1') (varsBelow_mono (Nat.le_succ d) hvb2') hcan

/-- Canonical-equality head classifier helper: computes `canonAt d [] e` for any typed `expr`. -/
theorem canonAt_nil_of_atomic_univ {cap d : Nat} {l : Preterm}
    (ht : LHasType (pubCtx cap) (mkUniv l) exprSortIdx) :
    canonAt d [] (mkUniv l) = mkUniv l := by
  rw [canonAt_mkUniv, canonAt_of_atomic (pubCtx_wf cap) (fun _ h => by simp at h) (by decide) (hasType_mkUniv_inv ht)]

theorem canonAt_nil_of_atomic_const {cap d : Nat} {c ls : Preterm}
    (ht : LHasType (pubCtx cap) (mkConst c ls) exprSortIdx) :
    canonAt d [] (mkConst c ls) = mkConst c ls := by
  have ⟨hc, hls⟩ := hasType_mkConst_inv ht
  rw [canonAt_mkConst,
    canonAt_of_atomic (pubCtx_wf cap) (fun _ h => by simp at h) (by decide) hc,
    canonAt_of_atomic (pubCtx_wf cap) (fun _ h => by simp at h) (by decide) hls]

/-- Fallback `emitAlphaDAG` via `GSLTExtract.synthAlphaOfCanonEq` (only reached on shadowed binders). -/
def emitAlphaFallbackDAG {hs : List Preterm} (st : DAGState hs) {e₁ e₂ : Preterm}
    (ht₁ : LHasType (pubCtx st.cap) e₁ exprSortIdx)
    (ht₂ : LHasType (pubCtx st.cap) e₂ exprSortIdx)
    (hc : CanonEq e₁ e₂) : DAGRes hs st (mkAlpha e₁ e₂) :=
  let m := max (pretermMaxVar e₁) (pretermMaxVar e₂)
  have ht₁' : LHasType (pubCtx m) e₁ exprSortIdx := hasType_pubCtx_shrink ht₁ (Nat.le_max_left _ _)
  have ht₂' : LHasType (pubCtx m) e₂ exprSortIdx := hasType_pubCtx_shrink ht₂ (Nat.le_max_right _ _)
  let w := synthAlphaOfCanonEq (hyps := hs) (pubCtx_wf m) (pubCtx_ground m) ht₁' ht₂' hc
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap (m + w.1)
  have hchk1 : LChecks (pubCtx st1.cap) hs w.2.1 (mkAlpha e₁ e₂) := by
    have h0 : LChecks (pubCtx (m + w.1)) hs w.2.1 (mkAlpha e₁ e₂) := by
      simpa [extCtx, pubCtx_append_dummies] using w.2.2.down
    have hEq : pubCtx (m + w.1) ++ List.replicate (st1.cap - (m + w.1)) (.bound exprSortIdx) =
        pubCtx st1.cap := by
      rw [pubCtx_append_dummies]; congr 1; omega
    rw [← hEq]; exact h0.weakenContext _
  let ⟨st2, root2, hlt2, hc2, hext2⟩ := pushWitnessDAG st1 w.2.1 (mkAlpha e₁ e₂) hchk1
  DAGRes.mk st2 root2 hlt2 hc2 (hext1.trans hext2)

/-- Helper emitting `alphaTrans` in `DAGState`, short-circuiting when either side is reflexive. -/
def emitAlphaTransDAG {hs : List Preterm} {a b c : Preterm}
    (st : DAGState hs) (id1 id2 : Nat)
    (h1 : NodeAt st id1 (mkAlpha a b)) (h2 : NodeAt st id2 (mkAlpha b c))
    (ha : LHasType (pubCtx st.cap) a exprSortIdx)
    (hb : LHasType (pubCtx st.cap) b exprSortIdx)
    (hc : LHasType (pubCtx st.cap) c exprSortIdx) :
    DAGRes hs st (mkAlpha a c) :=
  if hab : a = b then
    ⟨st, id2, h2.1, hab ▸ h2.2, DAGExt.refl st⟩
  else if hbc : b = c then
    ⟨st, id1, h1.1, hbc ▸ h1.2, DAGExt.refl st⟩
  else
    st.pushRule alphaTransAxIdx [a, b, c] [id1, id2] [mkAlpha a b, mkAlpha b c] (mkAlpha a c)
      (check_alphaTrans ha hb hc (.hyp rfl) (.hyp rfl))
      (.cons h1 (.cons h2 .nil))

/-- Emit `alpha (mkLam/mkPi (.var x) A b) (mkLam/mkPi (.var y) A b')` directly from `idSub`. -/
def emitAlphaBinderRenameDAG {hs : List Preterm} (isPi : Bool) {x y : Nat} {A b b' : Preterm}
    (st : DAGState hs) (idSub : Nat) (hSub : NodeAt st idSub (mkSubst (.var x) (.var y) b b'))
    (hx : (pubCtx st.cap)[x]? = some (.bound exprSortIdx))
    (hy : (pubCtx st.cap)[y]? = some (.bound exprSortIdx))
    (hne : x ≠ y)
    (hA : LHasType (pubCtx st.cap) A exprSortIdx)
    (hb : LHasType (pubCtx st.cap) b exprSortIdx)
    (hb' : LHasType (pubCtx st.cap) b' exprSortIdx)
    (hnyb : ¬ Preterm.Occurs y b) (hnxb' : ¬ Preterm.Occurs x b') :
    DAGRes hs st (mkAlpha (if isPi then mkPi (.var x) A b else mkLam (.var x) A b)
                          (if isPi then mkPi (.var y) A b' else mkLam (.var y) A b')) :=
  match isPi with
  | false =>
      st.pushRule alphaLamRenameAxIdx [.var x, .var y, A, b, b'] [idSub]
        [mkSubst (.var x) (.var y) b b'] (mkAlpha (mkLam (.var x) A b) (mkLam (.var y) A b'))
        (check_alphaLamRename (pubCtx_ground st.cap) hx hy hne hA hb hb' hnyb hnxb' (.hyp rfl))
        (.cons hSub .nil)
  | true =>
      st.pushRule alphaPiRenameAxIdx [.var x, .var y, A, b, b'] [idSub]
        [mkSubst (.var x) (.var y) b b'] (mkAlpha (mkPi (.var x) A b) (mkPi (.var y) A b'))
        (check_alphaPiRename (pubCtx_ground st.cap) hx hy hne hA hb hb' hnyb hnxb' (.hyp rfl))
        (.cons hSub .nil)

/-- Emit `alpha (mkLam/mkPi (.var x) A₁ b₁) (mkLam/mkPi (.var x) A₂ b₂)` directly from `(idA, idB)`. -/
def emitAlphaBinderCongDAG {hs : List Preterm} (isPi : Bool) {x : Nat} {A₁ A₂ b₁ b₂ : Preterm}
    (st : DAGState hs) (idA idB : Nat)
    (hA : NodeAt st idA (mkAlpha A₁ A₂)) (hB : NodeAt st idB (mkAlpha b₁ b₂))
    (hx : (pubCtx st.cap)[x]? = some (.bound exprSortIdx))
    (hA₁ : LHasType (pubCtx st.cap) A₁ exprSortIdx) (hA₂ : LHasType (pubCtx st.cap) A₂ exprSortIdx)
    (hb₁ : LHasType (pubCtx st.cap) b₁ exprSortIdx) (hb₂ : LHasType (pubCtx st.cap) b₂ exprSortIdx) :
    DAGRes hs st (mkAlpha (if isPi then mkPi (.var x) A₁ b₁ else mkLam (.var x) A₁ b₁)
                          (if isPi then mkPi (.var x) A₂ b₂ else mkLam (.var x) A₂ b₂)) :=
  match isPi with
  | false =>
      st.pushRule alphaLamCongAxIdx [.var x, A₁, A₂, b₁, b₂] [idA, idB]
        [mkAlpha A₁ A₂, mkAlpha b₁ b₂] (mkAlpha (mkLam (.var x) A₁ b₁) (mkLam (.var x) A₂ b₂))
        (check_alphaLamCong (pubCtx_ground st.cap) hx hA₁ hA₂ hb₁ hb₂ (.hyp rfl) (.hyp rfl))
        (.cons hA (.cons hB .nil))
  | true =>
      st.pushRule alphaPiCongAxIdx [.var x, A₁, A₂, b₁, b₂] [idA, idB]
        [mkAlpha A₁ A₂, mkAlpha b₁ b₂] (mkAlpha (mkPi (.var x) A₁ b₁) (mkPi (.var x) A₂ b₂))
        (check_alphaPiCong (pubCtx_ground st.cap) hx hA₁ hA₂ hb₁ hb₂ (.hyp rfl) (.hyp rfl))
        (.cons hA (.cons hB .nil))

/-- Direct DAG-native structural α-equivalence emitter (`emitAlphaPairDAG`), never materializing
unshared `ProofWitness` trees, short-circuiting to 1-node `alphaRefl` on identical subterms,
reusing `st.conclCache`, and avoiding fresh dummy allocation whenever one binder variable is fresh
in the opposite body. -/
def emitAlphaPairDAG {hs : List Preterm} :
    (n : Nat) → (st : DAGState hs) → {e₁ e₂ : Preterm} →
    pretermSize e₁ ≤ n →
    LHasType (pubCtx st.cap) e₁ exprSortIdx →
    LHasType (pubCtx st.cap) e₂ exprSortIdx →
    CanonEq e₁ e₂ → DAGRes hs st (mkAlpha e₁ e₂)
  | 0, _, e₁, _, hsz, _, _, _ => False.elim (by cases e₁ <;> simp [pretermSize] at hsz)
  | n + 1, st, e₁, e₂, hsz, ht₁, ht₂, hc =>
      if hEq : e₁ = e₂ then
        have hres := st.pushRule alphaReflAxIdx [e₁] [] [] (mkAlpha e₁ e₁) (check_alphaRefl ht₁) .nil
        hEq ▸ hres
      else
        match st.lookupId (mkAlpha e₁ e₂) with
        | some ⟨id, ⟨h⟩⟩ => ⟨st, id, h.1, h.2, DAGExt.refl st⟩
        | none =>
            have hcan0 : canonAt (max (pretermMaxVar e₁) (pretermMaxVar e₂) + 1) [] e₁ =
                canonAt (max (pretermMaxVar e₁) (pretermMaxVar e₂) + 1) [] e₂ :=
              hc (max (pretermMaxVar e₁) (pretermMaxVar e₂) + 1)
                (varsBelow_mono (by omega) (pretermMaxVar_varsBelow e₁))
                (varsBelow_mono (by omega) (pretermMaxVar_varsBelow e₂))
            match exprShapeOf e₁ ht₁, exprShapeOf e₂ ht₂ with
            | .var i₁, .var i₂ =>
                False.elim (hEq (by simpa [canonAt_var, substEnv] using hcan0))
            | .univ l₁, .univ l₂ =>
                False.elim (hEq (by
                  rw [canonAt_nil_of_atomic_univ ht₁, canonAt_nil_of_atomic_univ ht₂] at hcan0
                  exact hcan0))
            | .const c₁ ls₁, .const c₂ ls₂ =>
                False.elim (hEq (by
                  rw [canonAt_nil_of_atomic_const ht₁, canonAt_nil_of_atomic_const ht₂] at hcan0
                  exact hcan0))
            | .app f₁ a₁, .app f₂ a₂ =>
                have ⟨hf₁, ha₁⟩ := hasType_mkApp_inv ht₁
                have ⟨hf₂, ha₂⟩ := hasType_mkApp_inv ht₂
                have hfa : canonAt (max (pretermMaxVar (mkApp f₁ a₁)) (pretermMaxVar (mkApp f₂ a₂)) + 1) [] f₁ =
                    canonAt (max (pretermMaxVar (mkApp f₁ a₁)) (pretermMaxVar (mkApp f₂ a₂)) + 1) [] f₂ ∧
                    canonAt (max (pretermMaxVar (mkApp f₁ a₁)) (pretermMaxVar (mkApp f₂ a₂)) + 1) [] a₁ =
                    canonAt (max (pretermMaxVar (mkApp f₁ a₁)) (pretermMaxVar (mkApp f₂ a₂)) + 1) [] a₂ := by
                  rw [canonAt_mkApp, canonAt_mkApp] at hcan0
                  simp only [mkApp, Preterm.applyArgs, Preterm.app.injEq] at hcan0
                  exact ⟨hcan0.1.2, hcan0.2⟩
                have hcf : CanonEq f₁ f₂ :=
                  canonEq_of_at_one
                    (varsBelow_mono (by simp only [mkApp, Preterm.applyArgs, pretermMaxVar]; omega) (pretermMaxVar_varsBelow f₁))
                    (varsBelow_mono (by simp only [mkApp, Preterm.applyArgs, pretermMaxVar]; omega) (pretermMaxVar_varsBelow f₂))
                    hfa.1
                have hca : CanonEq a₁ a₂ :=
                  canonEq_of_at_one
                    (varsBelow_mono (by simp only [mkApp, Preterm.applyArgs, pretermMaxVar]; omega) (pretermMaxVar_varsBelow a₁))
                    (varsBelow_mono (by simp only [mkApp, Preterm.applyArgs, pretermMaxVar]; omega) (pretermMaxVar_varsBelow a₂))
                    hfa.2
                have hszF : pretermSize f₁ ≤ n := by simp [mkApp, Preterm.applyArgs, pretermSize] at hsz; omega
                have hszA : pretermSize a₁ ≤ n := by simp [mkApp, Preterm.applyArgs, pretermSize] at hsz; omega
                let ⟨st1, idF, hltF, hcF, hext1⟩ := emitAlphaPairDAG n st hszF hf₁ hf₂ hcf
                let ⟨st2, idA, hltA, hcA, hext2⟩ := emitAlphaPairDAG n st1 hszA
                  (hasType_pubCtx_mono hext1.cap_le ha₁) (hasType_pubCtx_mono hext1.cap_le ha₂) hca
                have hle : st.cap ≤ st2.cap := Nat.le_trans hext1.cap_le hext2.cap_le
                have hfP := NodeAt.preserve ⟨hltF, hcF⟩ hext2
                let ⟨st3, idR, hltR, hcR, hext3⟩ := st2.pushRule alphaAppAxIdx [f₁, f₂, a₁, a₂] [idF, idA]
                  [mkAlpha f₁ f₂, mkAlpha a₁ a₂] (mkAlpha (mkApp f₁ a₁) (mkApp f₂ a₂))
                  (check_alphaApp (hasType_pubCtx_mono hle hf₁) (hasType_pubCtx_mono hle hf₂)
                    (hasType_pubCtx_mono hle ha₁) (hasType_pubCtx_mono hle ha₂) (.hyp rfl) (.hyp rfl))
                  (.cons hfP (.cons ⟨hltA, hcA⟩ .nil))
                DAGRes.mk st3 idR hltR hcR (hext1.trans (hext2.trans hext3))
            | .lam x₁ A₁ b₁, .lam x₂ A₂ b₂ =>
                have ⟨hx₁, hA₁, hb₁⟩ := hasType_mkLam_inv ht₁
                have ⟨hx₂, hA₂, hb₂⟩ := hasType_mkLam_inv ht₂
                have ⟨hx1Pos, hx1Le⟩ := pubCtx_bound_bounds hx₁
                have ⟨hx2Pos, hx2Le⟩ := pubCtx_bound_bounds hx₂
                have hAB : canonAt (max (pretermMaxVar (mkLam (.var x₁) A₁ b₁)) (pretermMaxVar (mkLam (.var x₂) A₂ b₂)) + 1 + 1) [] A₁ =
                    canonAt (max (pretermMaxVar (mkLam (.var x₁) A₁ b₁)) (pretermMaxVar (mkLam (.var x₂) A₂ b₂)) + 1 + 1) [] A₂ := by
                  rw [canonAt_mkLam, canonAt_mkLam] at hcan0
                  simp only [mkLam, Preterm.applyArgs, Preterm.app.injEq] at hcan0
                  exact hcan0.1.2
                have hcA : CanonEq A₁ A₂ :=
                  canonEq_of_at_one
                    (varsBelow_mono (by simp [mkLam, Preterm.applyArgs, pretermMaxVar]; omega) (pretermMaxVar_varsBelow A₁))
                    (varsBelow_mono (by simp [mkLam, Preterm.applyArgs, pretermMaxVar]; omega) (pretermMaxVar_varsBelow A₂))
                    hAB
                have hbody : ∀ d, Preterm.VarsBelow d b₁ → Preterm.VarsBelow d b₂ →
                    Preterm.VarsBelow d A₁ → Preterm.VarsBelow d A₂ → x₁ < d → x₂ < d →
                    canonAt (d + 1) [(x₁, d)] b₁ = canonAt (d + 1) [(x₂, d)] b₂ := by
                  intro d hvb1 hvb2 hvbA1 hvbA2 hxd1 hxd2
                  have hcan' := hc d
                    (by simp only [mkLam, Preterm.applyArgs, Preterm.VarsBelow]; exact ⟨⟨⟨trivial, hxd1⟩, hvbA1⟩, hvb1⟩)
                    (by simp only [mkLam, Preterm.applyArgs, Preterm.VarsBelow]; exact ⟨⟨⟨trivial, hxd2⟩, hvbA2⟩, hvb2⟩)
                  rw [canonAt_mkLam, canonAt_mkLam] at hcan'
                  simp only [mkLam, Preterm.applyArgs, Preterm.app.injEq] at hcan'
                  exact hcan'.2
                have hszA : pretermSize A₁ ≤ n := by simp [mkLam, Preterm.applyArgs, pretermSize] at hsz; omega
                have hszB : pretermSize b₁ ≤ n := by simp [mkLam, Preterm.applyArgs, pretermSize] at hsz; omega
                if hxEq : x₁ = x₂ then
                  have hcB : CanonEq b₁ b₂ := by
                    have h := canonEq_body_rename (z := x₁) hbody (.inr rfl) (.inr hxEq)
                    rwa [replaceVar_self, hxEq, replaceVar_self] at h
                  let ⟨st1, idA, hltA, hcA0, hext1⟩ := emitAlphaPairDAG n st hszA hA₁ hA₂ hcA
                  let ⟨st2, idB, hltB, hcB0, hext2⟩ := emitAlphaPairDAG n st1 hszB
                    (hasType_pubCtx_mono hext1.cap_le hb₁) (hasType_pubCtx_mono hext1.cap_le hb₂) hcB
                  have hle : st.cap ≤ st2.cap := Nat.le_trans hext1.cap_le hext2.cap_le
                  have hAP := NodeAt.preserve ⟨hltA, hcA0⟩ hext2
                  let ⟨st3, idR, hltR, hcR, hext3⟩ := emitAlphaBinderCongDAG false st2 idA idB hAP ⟨hltB, hcB0⟩
                    (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle))
                    (hasType_pubCtx_mono hle hA₁) (hasType_pubCtx_mono hle hA₂)
                    (hasType_pubCtx_mono hle hb₁) (hasType_pubCtx_mono hle hb₂)
                  DAGRes.mk st3 idR hltR (by subst hxEq; exact hcR) (hext1.trans (hext2.trans hext3))
                else if hnx2b1 : occursBool x₂ b₁ = false then
                  have hno2 : ¬ Preterm.Occurs x₂ b₁ := (occursBool_false_iff x₂ b₁).mp hnx2b1
                  match tryEmitSubstVarDAG x₁ x₂ hx1Pos hx2Pos hxEq st hx1Le hx2Le (pretermSize b₁) b₁ (Nat.le_refl _) hb₁ hno2 with
                  | .fail st1 hext1 =>
                      let ⟨st2, idF, hltF, hcF, hext2⟩ := emitAlphaFallbackDAG st1
                        (hasType_pubCtx_mono hext1.cap_le ht₁) (hasType_pubCtx_mono hext1.cap_le ht₂) hc
                      DAGRes.mk st2 idF hltF hcF (hext1.trans hext2)
                  | .fresh st0 hno1 hext0 =>
                      let ⟨st1, idSub, hltSub, hcSub, hext1'⟩ := emitSubstVarFreshDAG st0 hx1Pos (Nat.le_trans hx1Le hext0.cap_le)
                        hx2Pos (Nat.le_trans hx2Le hext0.cap_le) hxEq (hasType_pubCtx_mono hext0.cap_le hb₁) hno1
                      have hext1 : DAGExt st st1 := hext0.trans hext1'
                      have hle1 : st.cap ≤ st1.cap := hext1.cap_le
                      let ⟨st2, idRen, hltRen, hcRen, hext2⟩ := emitAlphaBinderRenameDAG false st1 idSub ⟨hltSub, hcSub⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle1)) (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle1))
                        hxEq (hasType_pubCtx_mono hle1 hA₁) (hasType_pubCtx_mono hle1 hb₁) (hasType_pubCtx_mono hle1 hb₁)
                        hno2 hno1
                      if hEqAB : A₁ = A₂ ∧ b₁ = b₂ then
                        DAGRes.mk st2 idRen hltRen (by simpa [hEqAB.1, hEqAB.2] using hcRen) (hext1.trans hext2)
                      else
                      have hle2 : st.cap ≤ st2.cap := Nat.le_trans hle1 hext2.cap_le
                      have hcB : CanonEq b₁ b₂ := by
                        have h := canonEq_body_rename (z := x₂) hbody (.inl hno2) (.inr rfl)
                        rwa [replaceVar_not_occurs hno1, replaceVar_self] at h
                      let ⟨st3, idA, hltA, hcA0, hext3⟩ := emitAlphaPairDAG n st2 hszA
                        (hasType_pubCtx_mono hle2 hA₁) (hasType_pubCtx_mono hle2 hA₂) hcA
                      have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
                      let ⟨st4, idB, hltB, hcB0, hext4⟩ := emitAlphaPairDAG n st3 hszB
                        (hasType_pubCtx_mono hle3 hb₁) (hasType_pubCtx_mono hle3 hb₂) hcB
                      have hle4 : st.cap ≤ st4.cap := Nat.le_trans hle3 hext4.cap_le
                      let ⟨st5, idCong, hltCong, hcCong, hext5⟩ := emitAlphaBinderCongDAG false st4 idA idB
                        (NodeAt.preserve ⟨hltA, hcA0⟩ hext4) ⟨hltB, hcB0⟩
                        (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle4))
                        (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂)
                        (hasType_pubCtx_mono hle4 hb₁) (hasType_pubCtx_mono hle4 hb₂)
                      have hle5 : st.cap ≤ st5.cap := Nat.le_trans hle4 hext5.cap_le
                      have hRenP := NodeAt.preserve ⟨hltRen, hcRen⟩ (hext3.trans (hext4.trans hext5))
                      let ⟨st6, idT, hltT, hcT, hext6⟩ := emitAlphaTransDAG st5 idRen idCong hRenP ⟨hltCong, hcCong⟩
                        (hasType_pubCtx_mono hle5 ht₁)
                        (hasType_mkLam (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle5))
                          (hasType_pubCtx_mono hle5 hA₁) (hasType_pubCtx_mono hle5 hb₁))
                        (hasType_pubCtx_mono hle5 ht₂)
                      DAGRes.mk st6 idT hltT hcT
                        (hext1.trans (hext2.trans (hext3.trans (hext4.trans (hext5.trans hext6)))))
                  | .ok st1 b₁' idSub hb1'Eq hno1' hb1'Ty hltSub hcSub hext1 =>
                      have hle1 : st.cap ≤ st1.cap := hext1.cap_le
                      let ⟨st2, idRen, hltRen, hcRen, hext2⟩ := emitAlphaBinderRenameDAG false st1 idSub ⟨hltSub, hcSub⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle1)) (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle1))
                        hxEq (hasType_pubCtx_mono hle1 hA₁) (hasType_pubCtx_mono hle1 hb₁) hb1'Ty
                        hno2 hno1'
                      if hEqAB : A₁ = A₂ ∧ b₁' = b₂ then
                        DAGRes.mk st2 idRen hltRen (by simpa [hEqAB.1, hEqAB.2] using hcRen) (hext1.trans hext2)
                      else
                      have hle2 : st.cap ≤ st2.cap := Nat.le_trans hle1 hext2.cap_le
                      have hcB : CanonEq b₁' b₂ := by
                        have h := canonEq_body_rename (z := x₂) hbody (.inl hno2) (.inr rfl)
                        rwa [← hb1'Eq, replaceVar_self] at h
                      have hszB' : pretermSize b₁' ≤ n := by rw [hb1'Eq, replaceVar_size]; exact hszB
                      let ⟨st3, idA, hltA, hcA0, hext3⟩ := emitAlphaPairDAG n st2 hszA
                        (hasType_pubCtx_mono hle2 hA₁) (hasType_pubCtx_mono hle2 hA₂) hcA
                      have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
                      let ⟨st4, idB, hltB, hcB0, hext4⟩ := emitAlphaPairDAG n st3 hszB'
                        (hasType_pubCtx_mono (Nat.le_trans hext2.cap_le hext3.cap_le) hb1'Ty)
                        (hasType_pubCtx_mono hle3 hb₂) hcB
                      have hle4 : st.cap ≤ st4.cap := Nat.le_trans hle3 hext4.cap_le
                      have hb1'Ty4 : LHasType (pubCtx st4.cap) b₁' exprSortIdx :=
                        hasType_pubCtx_mono (Nat.le_trans hext2.cap_le (Nat.le_trans hext3.cap_le hext4.cap_le)) hb1'Ty
                      let ⟨st5, idCong, hltCong, hcCong, hext5⟩ := emitAlphaBinderCongDAG false st4 idA idB
                        (NodeAt.preserve ⟨hltA, hcA0⟩ hext4) ⟨hltB, hcB0⟩
                        (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle4))
                        (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂)
                        hb1'Ty4 (hasType_pubCtx_mono hle4 hb₂)
                      have hle5 : st.cap ≤ st5.cap := Nat.le_trans hle4 hext5.cap_le
                      have hRenP := NodeAt.preserve ⟨hltRen, hcRen⟩ (hext3.trans (hext4.trans hext5))
                      let ⟨st6, idT, hltT, hcT, hext6⟩ := emitAlphaTransDAG st5 idRen idCong hRenP ⟨hltCong, hcCong⟩
                        (hasType_pubCtx_mono hle5 ht₁)
                        (hasType_mkLam (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle5))
                          (hasType_pubCtx_mono hle5 hA₁) (hasType_pubCtx_mono hext5.cap_le hb1'Ty4))
                        (hasType_pubCtx_mono hle5 ht₂)
                      DAGRes.mk st6 idT hltT hcT
                        (hext1.trans (hext2.trans (hext3.trans (hext4.trans (hext5.trans hext6)))))
                else if hnx1b2 : occursBool x₁ b₂ = false then
                  have hno1 : ¬ Preterm.Occurs x₁ b₂ := (occursBool_false_iff x₁ b₂).mp hnx1b2
                  let b₂' := replaceVar x₂ (.var x₁) b₂
                  have hb2'Ty : LHasType (pubCtx st.cap) b₂' exprSortIdx :=
                    replaceVar_hasType_pubCtx hx2Pos hx₁ hb₂
                  have hno2b2' : ¬ Preterm.Occurs x₂ b₂' := not_occurs_replaceVar_self (not_occurs_var_of_ne (Ne.symm hxEq))
                  have hinv : replaceVar x₁ (.var x₂) b₂' = b₂ := replaceVar_inv_var hno1
                  match tryEmitSubstVarDAG x₁ x₂ hx1Pos hx2Pos hxEq st hx1Le hx2Le (pretermSize b₂') b₂' (Nat.le_refl _) hb2'Ty hno2b2' with
                  | .fail st1 hext1 =>
                      let ⟨st2, idF, hltF, hcF, hext2⟩ := emitAlphaFallbackDAG st1
                        (hasType_pubCtx_mono hext1.cap_le ht₁) (hasType_pubCtx_mono hext1.cap_le ht₂) hc
                      DAGRes.mk st2 idF hltF hcF (hext1.trans hext2)
                  | .fresh st0 hno1' hext0 =>
                      have hb2Eq : b₂' = b₂ := by rw [← hinv, replaceVar_not_occurs hno1']
                      let ⟨st1, idSub, hltSub, hcSub, hext1'⟩ := emitSubstVarFreshDAG st0 hx1Pos (Nat.le_trans hx1Le hext0.cap_le)
                        hx2Pos (Nat.le_trans hx2Le hext0.cap_le) hxEq (hasType_pubCtx_mono hext0.cap_le hb2'Ty) hno1'
                      have hext1 : DAGExt st st1 := hext0.trans hext1'
                      have hle1 : st.cap ≤ st1.cap := hext1.cap_le
                      let ⟨st2, idRen, hltRen, hcRen, hext2⟩ := emitAlphaBinderRenameDAG false st1 idSub ⟨hltSub, hcSub⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle1)) (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle1))
                        hxEq (hasType_pubCtx_mono hle1 hA₂) (hasType_pubCtx_mono hle1 hb2'Ty) (hasType_pubCtx_mono hle1 hb2'Ty)
                        hno2b2' hno1'
                      if hEqAB : A₁ = A₂ ∧ b₁ = b₂' then
                        DAGRes.mk st2 idRen hltRen (by simpa [hEqAB.1, hEqAB.2, hb2Eq] using hcRen) (hext1.trans hext2)
                      else
                      have hle2 : st.cap ≤ st2.cap := Nat.le_trans hle1 hext2.cap_le
                      have hcB : CanonEq b₁ b₂' := by
                        have h := canonEq_body_rename (z := x₁) hbody (.inr rfl) (.inl hno1)
                        rwa [replaceVar_self] at h
                      let ⟨st3, idA, hltA, hcA0, hext3⟩ := emitAlphaPairDAG n st2 hszA
                        (hasType_pubCtx_mono hle2 hA₁) (hasType_pubCtx_mono hle2 hA₂) hcA
                      have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
                      let ⟨st4, idB, hltB, hcB0, hext4⟩ := emitAlphaPairDAG n st3 hszB
                        (hasType_pubCtx_mono hle3 hb₁) (hasType_pubCtx_mono hle3 hb2'Ty) hcB
                      have hle4 : st.cap ≤ st4.cap := Nat.le_trans hle3 hext4.cap_le
                      let ⟨st5, idCong, hltCong, hcCong, hext5⟩ := emitAlphaBinderCongDAG false st4 idA idB
                        (NodeAt.preserve ⟨hltA, hcA0⟩ hext4) ⟨hltB, hcB0⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle4))
                        (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂)
                        (hasType_pubCtx_mono hle4 hb₁) (hasType_pubCtx_mono hle4 hb2'Ty)
                      have hle5 : st.cap ≤ st5.cap := Nat.le_trans hle4 hext5.cap_le
                      have hRenP : NodeAt st5 idRen (mkAlpha (mkLam (.var x₁) A₂ b₂') (mkLam (.var x₂) A₂ b₂)) := by
                        have hp := NodeAt.preserve ⟨hltRen, hcRen⟩ (hext3.trans (hext4.trans hext5))
                        exact ⟨hp.1, by simpa [hb2Eq] using hp.2⟩
                      let ⟨st6, idT, hltT, hcT, hext6⟩ := emitAlphaTransDAG st5 idCong idRen ⟨hltCong, hcCong⟩ hRenP
                        (hasType_pubCtx_mono hle5 ht₁)
                        (hasType_mkLam (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle5))
                          (hasType_pubCtx_mono hle5 hA₂) (hasType_pubCtx_mono hle5 hb2'Ty))
                        (hasType_pubCtx_mono hle5 ht₂)
                      DAGRes.mk st6 idT hltT hcT
                        (hext1.trans (hext2.trans (hext3.trans (hext4.trans (hext5.trans hext6)))))
                  | .ok st1 b₂'' idSub hb2''Eq hno1'' hb2''Ty hltSub hcSub hext1 =>
                      have hb2Eq : b₂'' = b₂ := hb2''Eq.trans hinv
                      have hle1 : st.cap ≤ st1.cap := hext1.cap_le
                      have hSub2 : NodeAt st1 idSub (mkSubst (.var x₁) (.var x₂) b₂' b₂) :=
                        ⟨hltSub, by rw [hcSub, hb2Eq]⟩
                      let ⟨st2, idRen, hltRen, hcRen, hext2⟩ := emitAlphaBinderRenameDAG false st1 idSub hSub2
                        (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle1)) (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle1))
                        hxEq (hasType_pubCtx_mono hle1 hA₂) (hasType_pubCtx_mono hle1 hb2'Ty) (hasType_pubCtx_mono hle1 hb₂)
                        hno2b2' hno1
                      if hEqAB : A₁ = A₂ ∧ b₁ = b₂' then
                        DAGRes.mk st2 idRen hltRen (by simpa [hEqAB.1, hEqAB.2] using hcRen) (hext1.trans hext2)
                      else
                      have hle2 : st.cap ≤ st2.cap := Nat.le_trans hle1 hext2.cap_le
                      have hcB : CanonEq b₁ b₂' := by
                        have h := canonEq_body_rename (z := x₁) hbody (.inr rfl) (.inl hno1)
                        rwa [replaceVar_self] at h
                      let ⟨st3, idA, hltA, hcA0, hext3⟩ := emitAlphaPairDAG n st2 hszA
                        (hasType_pubCtx_mono hle2 hA₁) (hasType_pubCtx_mono hle2 hA₂) hcA
                      have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
                      let ⟨st4, idB, hltB, hcB0, hext4⟩ := emitAlphaPairDAG n st3 hszB
                        (hasType_pubCtx_mono hle3 hb₁) (hasType_pubCtx_mono hle3 hb2'Ty) hcB
                      have hle4 : st.cap ≤ st4.cap := Nat.le_trans hle3 hext4.cap_le
                      let ⟨st5, idCong, hltCong, hcCong, hext5⟩ := emitAlphaBinderCongDAG false st4 idA idB
                        (NodeAt.preserve ⟨hltA, hcA0⟩ hext4) ⟨hltB, hcB0⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle4))
                        (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂)
                        (hasType_pubCtx_mono hle4 hb₁) (hasType_pubCtx_mono hle4 hb2'Ty)
                      have hle5 : st.cap ≤ st5.cap := Nat.le_trans hle4 hext5.cap_le
                      have hRenP := NodeAt.preserve ⟨hltRen, hcRen⟩ (hext3.trans (hext4.trans hext5))
                      let ⟨st6, idT, hltT, hcT, hext6⟩ := emitAlphaTransDAG st5 idCong idRen ⟨hltCong, hcCong⟩ hRenP
                        (hasType_pubCtx_mono hle5 ht₁)
                        (hasType_mkLam (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle5))
                          (hasType_pubCtx_mono hle5 hA₂) (hasType_pubCtx_mono hle5 hb2'Ty))
                        (hasType_pubCtx_mono hle5 ht₂)
                      DAGRes.mk st6 idT hltT hcT
                        (hext1.trans (hext2.trans (hext3.trans (hext4.trans (hext5.trans hext6)))))
                else
                  let z := max (max x₁ x₂) (max (pretermMaxVar b₁) (pretermMaxVar b₂)) + 1
                  have hzPos : 1 ≤ z := by omega
                  have hne1z : x₁ ≠ z := by omega
                  have hnez2 : z ≠ x₂ := by omega
                  have hnzb1 : ¬ Preterm.Occurs z b₁ :=
                    not_occurs_of_varsBelow (by omega) (pretermMaxVar_varsBelow b₁)
                  have hnzb2 : ¬ Preterm.Occurs z b₂ :=
                    not_occurs_of_varsBelow (by omega) (pretermMaxVar_varsBelow b₂)
                  let ⟨st0, ⟨hzCap0, hext0⟩⟩ := st.ensureCap z
                  have hx10 : x₁ ≤ st0.cap := Nat.le_trans hx1Le hext0.cap_le
                  have hx20 : x₂ ≤ st0.cap := Nat.le_trans hx2Le hext0.cap_le
                  have hb10 : LHasType (pubCtx st0.cap) b₁ exprSortIdx := hasType_pubCtx_mono hext0.cap_le hb₁
                  let b₁' := replaceVar x₁ (.var z) b₁
                  let b₂' := replaceVar x₂ (.var z) b₂
                  have hb2'Ty0 : LHasType (pubCtx st0.cap) b₂' exprSortIdx :=
                    replaceVar_hasType_pubCtx hx2Pos (pubCtx_bound hzPos hzCap0) (hasType_pubCtx_mono hext0.cap_le hb₂)
                  have hno2b2' : ¬ Preterm.Occurs x₂ b₂' := not_occurs_replaceVar_self (not_occurs_var_of_ne (Ne.symm hnez2))
                  have hinv2 : replaceVar z (.var x₂) b₂' = b₂ := replaceVar_inv_var hnzb2
                  match tryEmitSubstVarDAG x₁ z hx1Pos hzPos hne1z st0 hx10 hzCap0 (pretermSize b₁) b₁ (Nat.le_refl _) hb10 hnzb1 with
                  | .fail st1 hext1 =>
                      let ⟨st2, idF, hltF, hcF, hext2⟩ := emitAlphaFallbackDAG st1
                        (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hext1.cap_le) ht₁)
                        (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hext1.cap_le) ht₂) hc
                      DAGRes.mk st2 idF hltF hcF (hext0.trans (hext1.trans hext2))
                  | .fresh st0' hno1 hext0' =>
                      have hb1Eq : b₁' = b₁ := replaceVar_not_occurs hno1
                      let ⟨st1, idSub1, hltSub1, hcSub1, hext1'⟩ := emitSubstVarFreshDAG st0' hx1Pos (Nat.le_trans hx10 hext0'.cap_le)
                        hzPos (Nat.le_trans hzCap0 hext0'.cap_le) hne1z (hasType_pubCtx_mono hext0'.cap_le hb10) hno1
                      have hext1 : DAGExt st0 st1 := hext0'.trans hext1'
                      have hle01 : st0.cap ≤ st1.cap := hext1.cap_le
                      let ⟨st2, idRen1, hltRen1, hcRen1, hext2⟩ := emitAlphaBinderRenameDAG false st1 idSub1 ⟨hltSub1, hcSub1⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx10 hle01)) (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle01))
                        hne1z (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle01) hA₁)
                        (hasType_pubCtx_mono hle01 hb10) (hasType_pubCtx_mono hle01 hb10) hnzb1 hno1
                      have hle02 : st0.cap ≤ st2.cap := Nat.le_trans hle01 hext2.cap_le
                      have hz2 : z ≤ st2.cap := Nat.le_trans hzCap0 hle02
                      have hx22 : x₂ ≤ st2.cap := Nat.le_trans hx20 hle02
                      match tryEmitSubstVarDAG z x₂ hzPos hx2Pos hnez2 st2 hz2 hx22 (pretermSize b₂') b₂' (Nat.le_refl _)
                          (hasType_pubCtx_mono hle02 hb2'Ty0) hno2b2' with
                      | .fail st3 hext3 =>
                          let ⟨st4, idF, hltF, hcF, hext4⟩ := emitAlphaFallbackDAG st3
                            (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le (Nat.le_trans hle02 hext3.cap_le)) ht₁)
                            (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le (Nat.le_trans hle02 hext3.cap_le)) ht₂) hc
                          DAGRes.mk st4 idF hltF hcF (hext0.trans (hext1.trans (hext2.trans (hext3.trans hext4))))
                      | .fresh st2' hnoz' hext2' =>
                          have hb2Eq : b₂' = b₂ := by rw [← hinv2, replaceVar_not_occurs hnoz']
                          let ⟨st3, idSub2, hltSub2, hcSub2, hext3'⟩ := emitSubstVarFreshDAG st2' hzPos (Nat.le_trans hz2 hext2'.cap_le)
                            hx2Pos (Nat.le_trans hx22 hext2'.cap_le) hnez2
                            (hasType_pubCtx_mono (Nat.le_trans hle02 hext2'.cap_le) hb2'Ty0) hnoz'
                          have hext3 : DAGExt st2 st3 := hext2'.trans hext3'
                          have hle03 : st0.cap ≤ st3.cap := Nat.le_trans hle02 hext3.cap_le
                          let ⟨st4, idRen2, hltRen2, hcRen2, hext4⟩ := emitAlphaBinderRenameDAG false st3 idSub2 ⟨hltSub2, hcSub2⟩
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle03)) (pubCtx_bound hx2Pos (Nat.le_trans hx20 hle03))
                            hnez2 (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle03) hA₂)
                            (hasType_pubCtx_mono hle03 hb2'Ty0) (hasType_pubCtx_mono hle03 hb2'Ty0) hno2b2' hnoz'
                          have hle4 : st.cap ≤ st4.cap := Nat.le_trans hext0.cap_le (Nat.le_trans hle03 hext4.cap_le)
                          have hcB : CanonEq b₁ b₂' := by
                            have h := canonEq_body_rename (z := z) hbody (.inl hnzb1) (.inl hnzb2)
                            rwa [show replaceVar x₁ (.var z) b₁ = b₁ from hb1Eq] at h
                          let ⟨st5, idA, hltA, hcA0, hext5⟩ := emitAlphaPairDAG n st4 hszA
                            (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂) hcA
                          have hle5 : st.cap ≤ st5.cap := Nat.le_trans hle4 hext5.cap_le
                          let ⟨st6, idB, hltB, hcB0, hext6⟩ := emitAlphaPairDAG n st5 hszB
                            (hasType_pubCtx_mono hle5 hb₁)
                            (hasType_pubCtx_mono (Nat.le_trans hle03 (Nat.le_trans hext4.cap_le hext5.cap_le)) hb2'Ty0) hcB
                          have hle6 : st.cap ≤ st6.cap := Nat.le_trans hle5 hext6.cap_le
                          have hle06 : st0.cap ≤ st6.cap := Nat.le_trans hle03 (Nat.le_trans hext4.cap_le (Nat.le_trans hext5.cap_le hext6.cap_le))
                          let ⟨st7, idCong, hltCong, hcCong, hext7⟩ := emitAlphaBinderCongDAG false st6 idA idB
                            (NodeAt.preserve ⟨hltA, hcA0⟩ hext6) ⟨hltB, hcB0⟩
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle06))
                            (hasType_pubCtx_mono hle6 hA₁) (hasType_pubCtx_mono hle6 hA₂)
                            (hasType_pubCtx_mono hle6 hb₁) (hasType_pubCtx_mono hle06 hb2'Ty0)
                          have hle7 : st.cap ≤ st7.cap := Nat.le_trans hle6 hext7.cap_le
                          have hle07 : st0.cap ≤ st7.cap := Nat.le_trans hle06 hext7.cap_le
                          have hRen1P := NodeAt.preserve ⟨hltRen1, hcRen1⟩ (hext3.trans (hext4.trans (hext5.trans (hext6.trans hext7))))
                          let ⟨st8, idT1, hltT1, hcT1, hext8⟩ := emitAlphaTransDAG st7 idRen1 idCong hRen1P ⟨hltCong, hcCong⟩
                            (hasType_pubCtx_mono hle7 ht₁)
                            (hasType_mkLam (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₁) (hasType_pubCtx_mono hle7 hb₁))
                            (hasType_mkLam (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₂) (hasType_pubCtx_mono hle07 hb2'Ty0))
                          have hle8 : st.cap ≤ st8.cap := Nat.le_trans hle7 hext8.cap_le
                          have hle08 : st0.cap ≤ st8.cap := Nat.le_trans hle07 hext8.cap_le
                          have hRen2P : NodeAt st8 idRen2 (mkAlpha (mkLam (.var z) A₂ b₂') (mkLam (.var x₂) A₂ b₂)) := by
                            have hp := NodeAt.preserve ⟨hltRen2, hcRen2⟩ (hext5.trans (hext6.trans (hext7.trans hext8)))
                            exact ⟨hp.1, by simpa [hb2Eq] using hp.2⟩
                          let ⟨st9, idT2, hltT2, hcT2, hext9⟩ := emitAlphaTransDAG st8 idT1 idRen2 ⟨hltT1, hcT1⟩ hRen2P
                            (hasType_pubCtx_mono hle8 ht₁)
                            (hasType_mkLam (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle08))
                              (hasType_pubCtx_mono hle8 hA₂) (hasType_pubCtx_mono hle08 hb2'Ty0))
                            (hasType_pubCtx_mono hle8 ht₂)
                          DAGRes.mk st9 idT2 hltT2 hcT2
                            (hext0.trans (hext1.trans (hext2.trans (hext3.trans (hext4.trans
                              (hext5.trans (hext6.trans (hext7.trans (hext8.trans hext9)))))))))
                      | .ok st3 b₂'' idSub2 hb2''Eq _ _ hltSub2 hcSub2 hext3 =>
                          have hb2Eq : b₂'' = b₂ := hb2''Eq.trans hinv2
                          have hle03 : st0.cap ≤ st3.cap := Nat.le_trans hle02 hext3.cap_le
                          have hSub2 : NodeAt st3 idSub2 (mkSubst (.var z) (.var x₂) b₂' b₂) :=
                            ⟨hltSub2, by rw [hcSub2, hb2Eq]⟩
                          let ⟨st4, idRen2, hltRen2, hcRen2, hext4⟩ := emitAlphaBinderRenameDAG false st3 idSub2 hSub2
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle03)) (pubCtx_bound hx2Pos (Nat.le_trans hx20 hle03))
                            hnez2 (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle03) hA₂)
                            (hasType_pubCtx_mono hle03 hb2'Ty0) (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle03) hb₂)
                            hno2b2' hnzb2
                          have hle4 : st.cap ≤ st4.cap := Nat.le_trans hext0.cap_le (Nat.le_trans hle03 hext4.cap_le)
                          have hcB : CanonEq b₁ b₂' := by
                            have h := canonEq_body_rename (z := z) hbody (.inl hnzb1) (.inl hnzb2)
                            rwa [show replaceVar x₁ (.var z) b₁ = b₁ from hb1Eq] at h
                          let ⟨st5, idA, hltA, hcA0, hext5⟩ := emitAlphaPairDAG n st4 hszA
                            (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂) hcA
                          have hle5 : st.cap ≤ st5.cap := Nat.le_trans hle4 hext5.cap_le
                          let ⟨st6, idB, hltB, hcB0, hext6⟩ := emitAlphaPairDAG n st5 hszB
                            (hasType_pubCtx_mono hle5 hb₁)
                            (hasType_pubCtx_mono (Nat.le_trans hle03 (Nat.le_trans hext4.cap_le hext5.cap_le)) hb2'Ty0) hcB
                          have hle6 : st.cap ≤ st6.cap := Nat.le_trans hle5 hext6.cap_le
                          have hle06 : st0.cap ≤ st6.cap := Nat.le_trans hle03 (Nat.le_trans hext4.cap_le (Nat.le_trans hext5.cap_le hext6.cap_le))
                          let ⟨st7, idCong, hltCong, hcCong, hext7⟩ := emitAlphaBinderCongDAG false st6 idA idB
                            (NodeAt.preserve ⟨hltA, hcA0⟩ hext6) ⟨hltB, hcB0⟩
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle06))
                            (hasType_pubCtx_mono hle6 hA₁) (hasType_pubCtx_mono hle6 hA₂)
                            (hasType_pubCtx_mono hle6 hb₁) (hasType_pubCtx_mono hle06 hb2'Ty0)
                          have hle7 : st.cap ≤ st7.cap := Nat.le_trans hle6 hext7.cap_le
                          have hle07 : st0.cap ≤ st7.cap := Nat.le_trans hle06 hext7.cap_le
                          have hRen1P := NodeAt.preserve ⟨hltRen1, hcRen1⟩ (hext3.trans (hext4.trans (hext5.trans (hext6.trans hext7))))
                          let ⟨st8, idT1, hltT1, hcT1, hext8⟩ := emitAlphaTransDAG st7 idRen1 idCong hRen1P ⟨hltCong, hcCong⟩
                            (hasType_pubCtx_mono hle7 ht₁)
                            (hasType_mkLam (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₁) (hasType_pubCtx_mono hle7 hb₁))
                            (hasType_mkLam (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₂) (hasType_pubCtx_mono hle07 hb2'Ty0))
                          have hle8 : st.cap ≤ st8.cap := Nat.le_trans hle7 hext8.cap_le
                          have hle08 : st0.cap ≤ st8.cap := Nat.le_trans hle07 hext8.cap_le
                          have hRen2P := NodeAt.preserve ⟨hltRen2, hcRen2⟩ (hext5.trans (hext6.trans (hext7.trans hext8)))
                          let ⟨st9, idT2, hltT2, hcT2, hext9⟩ := emitAlphaTransDAG st8 idT1 idRen2 ⟨hltT1, hcT1⟩ hRen2P
                            (hasType_pubCtx_mono hle8 ht₁)
                            (hasType_mkLam (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle08))
                              (hasType_pubCtx_mono hle8 hA₂) (hasType_pubCtx_mono hle08 hb2'Ty0))
                            (hasType_pubCtx_mono hle8 ht₂)
                          DAGRes.mk st9 idT2 hltT2 hcT2
                            (hext0.trans (hext1.trans (hext2.trans (hext3.trans (hext4.trans
                              (hext5.trans (hext6.trans (hext7.trans (hext8.trans hext9)))))))))
                  | .ok st1 b₁r idSub1 hb1rEq hno1r hb1rTy hltSub1 hcSub1 hext1 =>
                      have hle01 : st0.cap ≤ st1.cap := hext1.cap_le
                      let ⟨st2, idRen1, hltRen1, hcRen1, hext2⟩ := emitAlphaBinderRenameDAG false st1 idSub1 ⟨hltSub1, hcSub1⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx10 hle01)) (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle01))
                        hne1z (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle01) hA₁)
                        (hasType_pubCtx_mono hle01 hb10) hb1rTy hnzb1 hno1r
                      have hle02 : st0.cap ≤ st2.cap := Nat.le_trans hle01 hext2.cap_le
                      have hz2 : z ≤ st2.cap := Nat.le_trans hzCap0 hle02
                      have hx22 : x₂ ≤ st2.cap := Nat.le_trans hx20 hle02
                      match tryEmitSubstVarDAG z x₂ hzPos hx2Pos hnez2 st2 hz2 hx22 (pretermSize b₂') b₂' (Nat.le_refl _)
                          (hasType_pubCtx_mono hle02 hb2'Ty0) hno2b2' with
                      | .fail st3 hext3 =>
                          let ⟨st4, idF, hltF, hcF, hext4⟩ := emitAlphaFallbackDAG st3
                            (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le (Nat.le_trans hle02 hext3.cap_le)) ht₁)
                            (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le (Nat.le_trans hle02 hext3.cap_le)) ht₂) hc
                          DAGRes.mk st4 idF hltF hcF (hext0.trans (hext1.trans (hext2.trans (hext3.trans hext4))))
                      | .fresh st2' hnoz' hext2' =>
                          have hb2Eq : b₂' = b₂ := by rw [← hinv2, replaceVar_not_occurs hnoz']
                          let ⟨st3, idSub2, hltSub2, hcSub2, hext3'⟩ := emitSubstVarFreshDAG st2' hzPos (Nat.le_trans hz2 hext2'.cap_le)
                            hx2Pos (Nat.le_trans hx22 hext2'.cap_le) hnez2
                            (hasType_pubCtx_mono (Nat.le_trans hle02 hext2'.cap_le) hb2'Ty0) hnoz'
                          have hext3 : DAGExt st2 st3 := hext2'.trans hext3'
                          have hle03 : st0.cap ≤ st3.cap := Nat.le_trans hle02 hext3.cap_le
                          let ⟨st4, idRen2, hltRen2, hcRen2, hext4⟩ := emitAlphaBinderRenameDAG false st3 idSub2 ⟨hltSub2, hcSub2⟩
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle03)) (pubCtx_bound hx2Pos (Nat.le_trans hx20 hle03))
                            hnez2 (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle03) hA₂)
                            (hasType_pubCtx_mono hle03 hb2'Ty0) (hasType_pubCtx_mono hle03 hb2'Ty0) hno2b2' hnoz'
                          have hle4 : st.cap ≤ st4.cap := Nat.le_trans hext0.cap_le (Nat.le_trans hle03 hext4.cap_le)
                          have hcB : CanonEq b₁r b₂' := by
                            have h := canonEq_body_rename (z := z) hbody (.inl hnzb1) (.inl hnzb2)
                            rwa [← hb1rEq] at h
                          have hszBr : pretermSize b₁r ≤ n := by rw [hb1rEq, replaceVar_size]; exact hszB
                          let ⟨st5, idA, hltA, hcA0, hext5⟩ := emitAlphaPairDAG n st4 hszA
                            (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂) hcA
                          have hle15 : st1.cap ≤ st5.cap := Nat.le_trans hext2.cap_le (Nat.le_trans hext3.cap_le (Nat.le_trans hext4.cap_le hext5.cap_le))
                          let ⟨st6, idB, hltB, hcB0, hext6⟩ := emitAlphaPairDAG n st5 hszBr
                            (hasType_pubCtx_mono hle15 hb1rTy)
                            (hasType_pubCtx_mono (Nat.le_trans hle03 (Nat.le_trans hext4.cap_le hext5.cap_le)) hb2'Ty0) hcB
                          have hle6 : st.cap ≤ st6.cap := Nat.le_trans hle4 (Nat.le_trans hext5.cap_le hext6.cap_le)
                          have hle06 : st0.cap ≤ st6.cap := Nat.le_trans hle03 (Nat.le_trans hext4.cap_le (Nat.le_trans hext5.cap_le hext6.cap_le))
                          have hle16 : st1.cap ≤ st6.cap := Nat.le_trans hle15 hext6.cap_le
                          let ⟨st7, idCong, hltCong, hcCong, hext7⟩ := emitAlphaBinderCongDAG false st6 idA idB
                            (NodeAt.preserve ⟨hltA, hcA0⟩ hext6) ⟨hltB, hcB0⟩
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle06))
                            (hasType_pubCtx_mono hle6 hA₁) (hasType_pubCtx_mono hle6 hA₂)
                            (hasType_pubCtx_mono hle16 hb1rTy) (hasType_pubCtx_mono hle06 hb2'Ty0)
                          have hle7 : st.cap ≤ st7.cap := Nat.le_trans hle6 hext7.cap_le
                          have hle07 : st0.cap ≤ st7.cap := Nat.le_trans hle06 hext7.cap_le
                          have hle17 : st1.cap ≤ st7.cap := Nat.le_trans hle16 hext7.cap_le
                          have hRen1P := NodeAt.preserve ⟨hltRen1, hcRen1⟩ (hext3.trans (hext4.trans (hext5.trans (hext6.trans hext7))))
                          let ⟨st8, idT1, hltT1, hcT1, hext8⟩ := emitAlphaTransDAG st7 idRen1 idCong hRen1P ⟨hltCong, hcCong⟩
                            (hasType_pubCtx_mono hle7 ht₁)
                            (hasType_mkLam (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₁) (hasType_pubCtx_mono hle17 hb1rTy))
                            (hasType_mkLam (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₂) (hasType_pubCtx_mono hle07 hb2'Ty0))
                          have hle8 : st.cap ≤ st8.cap := Nat.le_trans hle7 hext8.cap_le
                          have hle08 : st0.cap ≤ st8.cap := Nat.le_trans hle07 hext8.cap_le
                          have hRen2P : NodeAt st8 idRen2 (mkAlpha (mkLam (.var z) A₂ b₂') (mkLam (.var x₂) A₂ b₂)) := by
                            have hp := NodeAt.preserve ⟨hltRen2, hcRen2⟩ (hext5.trans (hext6.trans (hext7.trans hext8)))
                            exact ⟨hp.1, by simpa [hb2Eq] using hp.2⟩
                          let ⟨st9, idT2, hltT2, hcT2, hext9⟩ := emitAlphaTransDAG st8 idT1 idRen2 ⟨hltT1, hcT1⟩ hRen2P
                            (hasType_pubCtx_mono hle8 ht₁)
                            (hasType_mkLam (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle08))
                              (hasType_pubCtx_mono hle8 hA₂) (hasType_pubCtx_mono hle08 hb2'Ty0))
                            (hasType_pubCtx_mono hle8 ht₂)
                          DAGRes.mk st9 idT2 hltT2 hcT2
                            (hext0.trans (hext1.trans (hext2.trans (hext3.trans (hext4.trans
                              (hext5.trans (hext6.trans (hext7.trans (hext8.trans hext9)))))))))
                      | .ok st3 b₂'' idSub2 hb2''Eq _ _ hltSub2 hcSub2 hext3 =>
                          have hb2Eq : b₂'' = b₂ := hb2''Eq.trans hinv2
                          have hle03 : st0.cap ≤ st3.cap := Nat.le_trans hle02 hext3.cap_le
                          have hSub2 : NodeAt st3 idSub2 (mkSubst (.var z) (.var x₂) b₂' b₂) :=
                            ⟨hltSub2, by rw [hcSub2, hb2Eq]⟩
                          let ⟨st4, idRen2, hltRen2, hcRen2, hext4⟩ := emitAlphaBinderRenameDAG false st3 idSub2 hSub2
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle03)) (pubCtx_bound hx2Pos (Nat.le_trans hx20 hle03))
                            hnez2 (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle03) hA₂)
                            (hasType_pubCtx_mono hle03 hb2'Ty0) (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle03) hb₂)
                            hno2b2' hnzb2
                          have hle4 : st.cap ≤ st4.cap := Nat.le_trans hext0.cap_le (Nat.le_trans hle03 hext4.cap_le)
                          have hcB : CanonEq b₁r b₂' := by
                            have h := canonEq_body_rename (z := z) hbody (.inl hnzb1) (.inl hnzb2)
                            rwa [← hb1rEq] at h
                          have hszBr : pretermSize b₁r ≤ n := by rw [hb1rEq, replaceVar_size]; exact hszB
                          let ⟨st5, idA, hltA, hcA0, hext5⟩ := emitAlphaPairDAG n st4 hszA
                            (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂) hcA
                          have hle15 : st1.cap ≤ st5.cap := Nat.le_trans hext2.cap_le (Nat.le_trans hext3.cap_le (Nat.le_trans hext4.cap_le hext5.cap_le))
                          let ⟨st6, idB, hltB, hcB0, hext6⟩ := emitAlphaPairDAG n st5 hszBr
                            (hasType_pubCtx_mono hle15 hb1rTy)
                            (hasType_pubCtx_mono (Nat.le_trans hle03 (Nat.le_trans hext4.cap_le hext5.cap_le)) hb2'Ty0) hcB
                          have hle6 : st.cap ≤ st6.cap := Nat.le_trans hle4 (Nat.le_trans hext5.cap_le hext6.cap_le)
                          have hle06 : st0.cap ≤ st6.cap := Nat.le_trans hle03 (Nat.le_trans hext4.cap_le (Nat.le_trans hext5.cap_le hext6.cap_le))
                          have hle16 : st1.cap ≤ st6.cap := Nat.le_trans hle15 hext6.cap_le
                          let ⟨st7, idCong, hltCong, hcCong, hext7⟩ := emitAlphaBinderCongDAG false st6 idA idB
                            (NodeAt.preserve ⟨hltA, hcA0⟩ hext6) ⟨hltB, hcB0⟩
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle06))
                            (hasType_pubCtx_mono hle6 hA₁) (hasType_pubCtx_mono hle6 hA₂)
                            (hasType_pubCtx_mono hle16 hb1rTy) (hasType_pubCtx_mono hle06 hb2'Ty0)
                          have hle7 : st.cap ≤ st7.cap := Nat.le_trans hle6 hext7.cap_le
                          have hle07 : st0.cap ≤ st7.cap := Nat.le_trans hle06 hext7.cap_le
                          have hle17 : st1.cap ≤ st7.cap := Nat.le_trans hle16 hext7.cap_le
                          have hRen1P := NodeAt.preserve ⟨hltRen1, hcRen1⟩ (hext3.trans (hext4.trans (hext5.trans (hext6.trans hext7))))
                          let ⟨st8, idT1, hltT1, hcT1, hext8⟩ := emitAlphaTransDAG st7 idRen1 idCong hRen1P ⟨hltCong, hcCong⟩
                            (hasType_pubCtx_mono hle7 ht₁)
                            (hasType_mkLam (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₁) (hasType_pubCtx_mono hle17 hb1rTy))
                            (hasType_mkLam (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₂) (hasType_pubCtx_mono hle07 hb2'Ty0))
                          have hle8 : st.cap ≤ st8.cap := Nat.le_trans hle7 hext8.cap_le
                          have hle08 : st0.cap ≤ st8.cap := Nat.le_trans hle07 hext8.cap_le
                          have hRen2P := NodeAt.preserve ⟨hltRen2, hcRen2⟩ (hext5.trans (hext6.trans (hext7.trans hext8)))
                          let ⟨st9, idT2, hltT2, hcT2, hext9⟩ := emitAlphaTransDAG st8 idT1 idRen2 ⟨hltT1, hcT1⟩ hRen2P
                            (hasType_pubCtx_mono hle8 ht₁)
                            (hasType_mkLam (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle08))
                              (hasType_pubCtx_mono hle8 hA₂) (hasType_pubCtx_mono hle08 hb2'Ty0))
                            (hasType_pubCtx_mono hle8 ht₂)
                          DAGRes.mk st9 idT2 hltT2 hcT2
                            (hext0.trans (hext1.trans (hext2.trans (hext3.trans (hext4.trans
                              (hext5.trans (hext6.trans (hext7.trans (hext8.trans hext9)))))))))
            | .pi x₁ A₁ b₁, .pi x₂ A₂ b₂ =>
                have ⟨hx₁, hA₁, hb₁⟩ := hasType_mkPi_inv ht₁
                have ⟨hx₂, hA₂, hb₂⟩ := hasType_mkPi_inv ht₂
                have ⟨hx1Pos, hx1Le⟩ := pubCtx_bound_bounds hx₁
                have ⟨hx2Pos, hx2Le⟩ := pubCtx_bound_bounds hx₂
                have hAB : canonAt (max (pretermMaxVar (mkPi (.var x₁) A₁ b₁)) (pretermMaxVar (mkPi (.var x₂) A₂ b₂)) + 1 + 1) [] A₁ =
                    canonAt (max (pretermMaxVar (mkPi (.var x₁) A₁ b₁)) (pretermMaxVar (mkPi (.var x₂) A₂ b₂)) + 1 + 1) [] A₂ := by
                  rw [canonAt_mkPi, canonAt_mkPi] at hcan0
                  simp only [mkPi, Preterm.applyArgs, Preterm.app.injEq] at hcan0
                  exact hcan0.1.2
                have hcA : CanonEq A₁ A₂ :=
                  canonEq_of_at_one
                    (varsBelow_mono (by simp [mkPi, Preterm.applyArgs, pretermMaxVar]; omega) (pretermMaxVar_varsBelow A₁))
                    (varsBelow_mono (by simp [mkPi, Preterm.applyArgs, pretermMaxVar]; omega) (pretermMaxVar_varsBelow A₂))
                    hAB
                have hbody : ∀ d, Preterm.VarsBelow d b₁ → Preterm.VarsBelow d b₂ →
                    Preterm.VarsBelow d A₁ → Preterm.VarsBelow d A₂ → x₁ < d → x₂ < d →
                    canonAt (d + 1) [(x₁, d)] b₁ = canonAt (d + 1) [(x₂, d)] b₂ := by
                  intro d hvb1 hvb2 hvbA1 hvbA2 hxd1 hxd2
                  have hcan' := hc d
                    (by simp only [mkPi, Preterm.applyArgs, Preterm.VarsBelow]; exact ⟨⟨⟨trivial, hxd1⟩, hvbA1⟩, hvb1⟩)
                    (by simp only [mkPi, Preterm.applyArgs, Preterm.VarsBelow]; exact ⟨⟨⟨trivial, hxd2⟩, hvbA2⟩, hvb2⟩)
                  rw [canonAt_mkPi, canonAt_mkPi] at hcan'
                  simp only [mkPi, Preterm.applyArgs, Preterm.app.injEq] at hcan'
                  exact hcan'.2
                have hszA : pretermSize A₁ ≤ n := by simp [mkPi, Preterm.applyArgs, pretermSize] at hsz; omega
                have hszB : pretermSize b₁ ≤ n := by simp [mkPi, Preterm.applyArgs, pretermSize] at hsz; omega
                if hxEq : x₁ = x₂ then
                  have hcB : CanonEq b₁ b₂ := by
                    have h := canonEq_body_rename (z := x₁) hbody (.inr rfl) (.inr hxEq)
                    rwa [replaceVar_self, hxEq, replaceVar_self] at h
                  let ⟨st1, idA, hltA, hcA0, hext1⟩ := emitAlphaPairDAG n st hszA hA₁ hA₂ hcA
                  let ⟨st2, idB, hltB, hcB0, hext2⟩ := emitAlphaPairDAG n st1 hszB
                    (hasType_pubCtx_mono hext1.cap_le hb₁) (hasType_pubCtx_mono hext1.cap_le hb₂) hcB
                  have hle : st.cap ≤ st2.cap := Nat.le_trans hext1.cap_le hext2.cap_le
                  have hAP := NodeAt.preserve ⟨hltA, hcA0⟩ hext2
                  let ⟨st3, idR, hltR, hcR, hext3⟩ := emitAlphaBinderCongDAG true st2 idA idB hAP ⟨hltB, hcB0⟩
                    (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle))
                    (hasType_pubCtx_mono hle hA₁) (hasType_pubCtx_mono hle hA₂)
                    (hasType_pubCtx_mono hle hb₁) (hasType_pubCtx_mono hle hb₂)
                  DAGRes.mk st3 idR hltR (by subst hxEq; exact hcR) (hext1.trans (hext2.trans hext3))
                else if hnx2b1 : occursBool x₂ b₁ = false then
                  have hno2 : ¬ Preterm.Occurs x₂ b₁ := (occursBool_false_iff x₂ b₁).mp hnx2b1
                  match tryEmitSubstVarDAG x₁ x₂ hx1Pos hx2Pos hxEq st hx1Le hx2Le (pretermSize b₁) b₁ (Nat.le_refl _) hb₁ hno2 with
                  | .fail st1 hext1 =>
                      let ⟨st2, idF, hltF, hcF, hext2⟩ := emitAlphaFallbackDAG st1
                        (hasType_pubCtx_mono hext1.cap_le ht₁) (hasType_pubCtx_mono hext1.cap_le ht₂) hc
                      DAGRes.mk st2 idF hltF hcF (hext1.trans hext2)
                  | .fresh st0 hno1 hext0 =>
                      let ⟨st1, idSub, hltSub, hcSub, hext1'⟩ := emitSubstVarFreshDAG st0 hx1Pos (Nat.le_trans hx1Le hext0.cap_le)
                        hx2Pos (Nat.le_trans hx2Le hext0.cap_le) hxEq (hasType_pubCtx_mono hext0.cap_le hb₁) hno1
                      have hext1 : DAGExt st st1 := hext0.trans hext1'
                      have hle1 : st.cap ≤ st1.cap := hext1.cap_le
                      let ⟨st2, idRen, hltRen, hcRen, hext2⟩ := emitAlphaBinderRenameDAG true st1 idSub ⟨hltSub, hcSub⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle1)) (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle1))
                        hxEq (hasType_pubCtx_mono hle1 hA₁) (hasType_pubCtx_mono hle1 hb₁) (hasType_pubCtx_mono hle1 hb₁)
                        hno2 hno1
                      if hEqAB : A₁ = A₂ ∧ b₁ = b₂ then
                        DAGRes.mk st2 idRen hltRen (by simpa [hEqAB.1, hEqAB.2] using hcRen) (hext1.trans hext2)
                      else
                      have hle2 : st.cap ≤ st2.cap := Nat.le_trans hle1 hext2.cap_le
                      have hcB : CanonEq b₁ b₂ := by
                        have h := canonEq_body_rename (z := x₂) hbody (.inl hno2) (.inr rfl)
                        rwa [replaceVar_not_occurs hno1, replaceVar_self] at h
                      let ⟨st3, idA, hltA, hcA0, hext3⟩ := emitAlphaPairDAG n st2 hszA
                        (hasType_pubCtx_mono hle2 hA₁) (hasType_pubCtx_mono hle2 hA₂) hcA
                      have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
                      let ⟨st4, idB, hltB, hcB0, hext4⟩ := emitAlphaPairDAG n st3 hszB
                        (hasType_pubCtx_mono hle3 hb₁) (hasType_pubCtx_mono hle3 hb₂) hcB
                      have hle4 : st.cap ≤ st4.cap := Nat.le_trans hle3 hext4.cap_le
                      let ⟨st5, idCong, hltCong, hcCong, hext5⟩ := emitAlphaBinderCongDAG true st4 idA idB
                        (NodeAt.preserve ⟨hltA, hcA0⟩ hext4) ⟨hltB, hcB0⟩
                        (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle4))
                        (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂)
                        (hasType_pubCtx_mono hle4 hb₁) (hasType_pubCtx_mono hle4 hb₂)
                      have hle5 : st.cap ≤ st5.cap := Nat.le_trans hle4 hext5.cap_le
                      have hRenP := NodeAt.preserve ⟨hltRen, hcRen⟩ (hext3.trans (hext4.trans hext5))
                      let ⟨st6, idT, hltT, hcT, hext6⟩ := emitAlphaTransDAG st5 idRen idCong hRenP ⟨hltCong, hcCong⟩
                        (hasType_pubCtx_mono hle5 ht₁)
                        (hasType_mkPi (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle5))
                          (hasType_pubCtx_mono hle5 hA₁) (hasType_pubCtx_mono hle5 hb₁))
                        (hasType_pubCtx_mono hle5 ht₂)
                      DAGRes.mk st6 idT hltT hcT
                        (hext1.trans (hext2.trans (hext3.trans (hext4.trans (hext5.trans hext6)))))
                  | .ok st1 b₁' idSub hb1'Eq hno1' hb1'Ty hltSub hcSub hext1 =>
                      have hle1 : st.cap ≤ st1.cap := hext1.cap_le
                      let ⟨st2, idRen, hltRen, hcRen, hext2⟩ := emitAlphaBinderRenameDAG true st1 idSub ⟨hltSub, hcSub⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle1)) (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle1))
                        hxEq (hasType_pubCtx_mono hle1 hA₁) (hasType_pubCtx_mono hle1 hb₁) hb1'Ty
                        hno2 hno1'
                      if hEqAB : A₁ = A₂ ∧ b₁' = b₂ then
                        DAGRes.mk st2 idRen hltRen (by simpa [hEqAB.1, hEqAB.2] using hcRen) (hext1.trans hext2)
                      else
                      have hle2 : st.cap ≤ st2.cap := Nat.le_trans hle1 hext2.cap_le
                      have hcB : CanonEq b₁' b₂ := by
                        have h := canonEq_body_rename (z := x₂) hbody (.inl hno2) (.inr rfl)
                        rwa [← hb1'Eq, replaceVar_self] at h
                      have hszB' : pretermSize b₁' ≤ n := by rw [hb1'Eq, replaceVar_size]; exact hszB
                      let ⟨st3, idA, hltA, hcA0, hext3⟩ := emitAlphaPairDAG n st2 hszA
                        (hasType_pubCtx_mono hle2 hA₁) (hasType_pubCtx_mono hle2 hA₂) hcA
                      have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
                      let ⟨st4, idB, hltB, hcB0, hext4⟩ := emitAlphaPairDAG n st3 hszB'
                        (hasType_pubCtx_mono (Nat.le_trans hext2.cap_le hext3.cap_le) hb1'Ty)
                        (hasType_pubCtx_mono hle3 hb₂) hcB
                      have hle4 : st.cap ≤ st4.cap := Nat.le_trans hle3 hext4.cap_le
                      have hb1'Ty4 : LHasType (pubCtx st4.cap) b₁' exprSortIdx :=
                        hasType_pubCtx_mono (Nat.le_trans hext2.cap_le (Nat.le_trans hext3.cap_le hext4.cap_le)) hb1'Ty
                      let ⟨st5, idCong, hltCong, hcCong, hext5⟩ := emitAlphaBinderCongDAG true st4 idA idB
                        (NodeAt.preserve ⟨hltA, hcA0⟩ hext4) ⟨hltB, hcB0⟩
                        (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle4))
                        (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂)
                        hb1'Ty4 (hasType_pubCtx_mono hle4 hb₂)
                      have hle5 : st.cap ≤ st5.cap := Nat.le_trans hle4 hext5.cap_le
                      have hRenP := NodeAt.preserve ⟨hltRen, hcRen⟩ (hext3.trans (hext4.trans hext5))
                      let ⟨st6, idT, hltT, hcT, hext6⟩ := emitAlphaTransDAG st5 idRen idCong hRenP ⟨hltCong, hcCong⟩
                        (hasType_pubCtx_mono hle5 ht₁)
                        (hasType_mkPi (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle5))
                          (hasType_pubCtx_mono hle5 hA₁) (hasType_pubCtx_mono hext5.cap_le hb1'Ty4))
                        (hasType_pubCtx_mono hle5 ht₂)
                      DAGRes.mk st6 idT hltT hcT
                        (hext1.trans (hext2.trans (hext3.trans (hext4.trans (hext5.trans hext6)))))
                else if hnx1b2 : occursBool x₁ b₂ = false then
                  have hno1 : ¬ Preterm.Occurs x₁ b₂ := (occursBool_false_iff x₁ b₂).mp hnx1b2
                  let b₂' := replaceVar x₂ (.var x₁) b₂
                  have hb2'Ty : LHasType (pubCtx st.cap) b₂' exprSortIdx :=
                    replaceVar_hasType_pubCtx hx2Pos hx₁ hb₂
                  have hno2b2' : ¬ Preterm.Occurs x₂ b₂' := not_occurs_replaceVar_self (not_occurs_var_of_ne (Ne.symm hxEq))
                  have hinv : replaceVar x₁ (.var x₂) b₂' = b₂ := replaceVar_inv_var hno1
                  match tryEmitSubstVarDAG x₁ x₂ hx1Pos hx2Pos hxEq st hx1Le hx2Le (pretermSize b₂') b₂' (Nat.le_refl _) hb2'Ty hno2b2' with
                  | .fail st1 hext1 =>
                      let ⟨st2, idF, hltF, hcF, hext2⟩ := emitAlphaFallbackDAG st1
                        (hasType_pubCtx_mono hext1.cap_le ht₁) (hasType_pubCtx_mono hext1.cap_le ht₂) hc
                      DAGRes.mk st2 idF hltF hcF (hext1.trans hext2)
                  | .fresh st0 hno1' hext0 =>
                      have hb2Eq : b₂' = b₂ := by rw [← hinv, replaceVar_not_occurs hno1']
                      let ⟨st1, idSub, hltSub, hcSub, hext1'⟩ := emitSubstVarFreshDAG st0 hx1Pos (Nat.le_trans hx1Le hext0.cap_le)
                        hx2Pos (Nat.le_trans hx2Le hext0.cap_le) hxEq (hasType_pubCtx_mono hext0.cap_le hb2'Ty) hno1'
                      have hext1 : DAGExt st st1 := hext0.trans hext1'
                      have hle1 : st.cap ≤ st1.cap := hext1.cap_le
                      let ⟨st2, idRen, hltRen, hcRen, hext2⟩ := emitAlphaBinderRenameDAG true st1 idSub ⟨hltSub, hcSub⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle1)) (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle1))
                        hxEq (hasType_pubCtx_mono hle1 hA₂) (hasType_pubCtx_mono hle1 hb2'Ty) (hasType_pubCtx_mono hle1 hb2'Ty)
                        hno2b2' hno1'
                      if hEqAB : A₁ = A₂ ∧ b₁ = b₂' then
                        DAGRes.mk st2 idRen hltRen (by simpa [hEqAB.1, hEqAB.2, hb2Eq] using hcRen) (hext1.trans hext2)
                      else
                      have hle2 : st.cap ≤ st2.cap := Nat.le_trans hle1 hext2.cap_le
                      have hcB : CanonEq b₁ b₂' := by
                        have h := canonEq_body_rename (z := x₁) hbody (.inr rfl) (.inl hno1)
                        rwa [replaceVar_self] at h
                      let ⟨st3, idA, hltA, hcA0, hext3⟩ := emitAlphaPairDAG n st2 hszA
                        (hasType_pubCtx_mono hle2 hA₁) (hasType_pubCtx_mono hle2 hA₂) hcA
                      have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
                      let ⟨st4, idB, hltB, hcB0, hext4⟩ := emitAlphaPairDAG n st3 hszB
                        (hasType_pubCtx_mono hle3 hb₁) (hasType_pubCtx_mono hle3 hb2'Ty) hcB
                      have hle4 : st.cap ≤ st4.cap := Nat.le_trans hle3 hext4.cap_le
                      let ⟨st5, idCong, hltCong, hcCong, hext5⟩ := emitAlphaBinderCongDAG true st4 idA idB
                        (NodeAt.preserve ⟨hltA, hcA0⟩ hext4) ⟨hltB, hcB0⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle4))
                        (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂)
                        (hasType_pubCtx_mono hle4 hb₁) (hasType_pubCtx_mono hle4 hb2'Ty)
                      have hle5 : st.cap ≤ st5.cap := Nat.le_trans hle4 hext5.cap_le
                      have hRenP : NodeAt st5 idRen (mkAlpha (mkPi (.var x₁) A₂ b₂') (mkPi (.var x₂) A₂ b₂)) := by
                        have hp := NodeAt.preserve ⟨hltRen, hcRen⟩ (hext3.trans (hext4.trans hext5))
                        exact ⟨hp.1, by simpa [hb2Eq] using hp.2⟩
                      let ⟨st6, idT, hltT, hcT, hext6⟩ := emitAlphaTransDAG st5 idCong idRen ⟨hltCong, hcCong⟩ hRenP
                        (hasType_pubCtx_mono hle5 ht₁)
                        (hasType_mkPi (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle5))
                          (hasType_pubCtx_mono hle5 hA₂) (hasType_pubCtx_mono hle5 hb2'Ty))
                        (hasType_pubCtx_mono hle5 ht₂)
                      DAGRes.mk st6 idT hltT hcT
                        (hext1.trans (hext2.trans (hext3.trans (hext4.trans (hext5.trans hext6)))))
                  | .ok st1 b₂'' idSub hb2''Eq _ _ hltSub hcSub hext1 =>
                      have hb2Eq : b₂'' = b₂ := hb2''Eq.trans hinv
                      have hle1 : st.cap ≤ st1.cap := hext1.cap_le
                      have hSub2 : NodeAt st1 idSub (mkSubst (.var x₁) (.var x₂) b₂' b₂) :=
                        ⟨hltSub, by rw [hcSub, hb2Eq]⟩
                      let ⟨st2, idRen, hltRen, hcRen, hext2⟩ := emitAlphaBinderRenameDAG true st1 idSub hSub2
                        (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle1)) (pubCtx_bound hx2Pos (Nat.le_trans hx2Le hle1))
                        hxEq (hasType_pubCtx_mono hle1 hA₂) (hasType_pubCtx_mono hle1 hb2'Ty) (hasType_pubCtx_mono hle1 hb₂)
                        hno2b2' hno1
                      if hEqAB : A₁ = A₂ ∧ b₁ = b₂' then
                        DAGRes.mk st2 idRen hltRen (by simpa [hEqAB.1, hEqAB.2] using hcRen) (hext1.trans hext2)
                      else
                      have hle2 : st.cap ≤ st2.cap := Nat.le_trans hle1 hext2.cap_le
                      have hcB : CanonEq b₁ b₂' := by
                        have h := canonEq_body_rename (z := x₁) hbody (.inr rfl) (.inl hno1)
                        rwa [replaceVar_self] at h
                      let ⟨st3, idA, hltA, hcA0, hext3⟩ := emitAlphaPairDAG n st2 hszA
                        (hasType_pubCtx_mono hle2 hA₁) (hasType_pubCtx_mono hle2 hA₂) hcA
                      have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
                      let ⟨st4, idB, hltB, hcB0, hext4⟩ := emitAlphaPairDAG n st3 hszB
                        (hasType_pubCtx_mono hle3 hb₁) (hasType_pubCtx_mono hle3 hb2'Ty) hcB
                      have hle4 : st.cap ≤ st4.cap := Nat.le_trans hle3 hext4.cap_le
                      let ⟨st5, idCong, hltCong, hcCong, hext5⟩ := emitAlphaBinderCongDAG true st4 idA idB
                        (NodeAt.preserve ⟨hltA, hcA0⟩ hext4) ⟨hltB, hcB0⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle4))
                        (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂)
                        (hasType_pubCtx_mono hle4 hb₁) (hasType_pubCtx_mono hle4 hb2'Ty)
                      have hle5 : st.cap ≤ st5.cap := Nat.le_trans hle4 hext5.cap_le
                      have hRenP := NodeAt.preserve ⟨hltRen, hcRen⟩ (hext3.trans (hext4.trans hext5))
                      let ⟨st6, idT, hltT, hcT, hext6⟩ := emitAlphaTransDAG st5 idCong idRen ⟨hltCong, hcCong⟩ hRenP
                        (hasType_pubCtx_mono hle5 ht₁)
                        (hasType_mkPi (pubCtx_bound hx1Pos (Nat.le_trans hx1Le hle5))
                          (hasType_pubCtx_mono hle5 hA₂) (hasType_pubCtx_mono hle5 hb2'Ty))
                        (hasType_pubCtx_mono hle5 ht₂)
                      DAGRes.mk st6 idT hltT hcT
                        (hext1.trans (hext2.trans (hext3.trans (hext4.trans (hext5.trans hext6)))))
                else
                  let z := max (max x₁ x₂) (max (pretermMaxVar b₁) (pretermMaxVar b₂)) + 1
                  have hzPos : 1 ≤ z := by omega
                  have hne1z : x₁ ≠ z := by omega
                  have hnez2 : z ≠ x₂ := by omega
                  have hnzb1 : ¬ Preterm.Occurs z b₁ :=
                    not_occurs_of_varsBelow (by omega) (pretermMaxVar_varsBelow b₁)
                  have hnzb2 : ¬ Preterm.Occurs z b₂ :=
                    not_occurs_of_varsBelow (by omega) (pretermMaxVar_varsBelow b₂)
                  let ⟨st0, ⟨hzCap0, hext0⟩⟩ := st.ensureCap z
                  have hx10 : x₁ ≤ st0.cap := Nat.le_trans hx1Le hext0.cap_le
                  have hx20 : x₂ ≤ st0.cap := Nat.le_trans hx2Le hext0.cap_le
                  have hb10 : LHasType (pubCtx st0.cap) b₁ exprSortIdx := hasType_pubCtx_mono hext0.cap_le hb₁
                  let b₁' := replaceVar x₁ (.var z) b₁
                  let b₂' := replaceVar x₂ (.var z) b₂
                  have hb2'Ty0 : LHasType (pubCtx st0.cap) b₂' exprSortIdx :=
                    replaceVar_hasType_pubCtx hx2Pos (pubCtx_bound hzPos hzCap0) (hasType_pubCtx_mono hext0.cap_le hb₂)
                  have hno2b2' : ¬ Preterm.Occurs x₂ b₂' := not_occurs_replaceVar_self (not_occurs_var_of_ne (Ne.symm hnez2))
                  have hinv2 : replaceVar z (.var x₂) b₂' = b₂ := replaceVar_inv_var hnzb2
                  match tryEmitSubstVarDAG x₁ z hx1Pos hzPos hne1z st0 hx10 hzCap0 (pretermSize b₁) b₁ (Nat.le_refl _) hb10 hnzb1 with
                  | .fail st1 hext1 =>
                      let ⟨st2, idF, hltF, hcF, hext2⟩ := emitAlphaFallbackDAG st1
                        (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hext1.cap_le) ht₁)
                        (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hext1.cap_le) ht₂) hc
                      DAGRes.mk st2 idF hltF hcF (hext0.trans (hext1.trans hext2))
                  | .fresh st0' hno1 hext0' =>
                      have hb1Eq : b₁' = b₁ := replaceVar_not_occurs hno1
                      let ⟨st1, idSub1, hltSub1, hcSub1, hext1'⟩ := emitSubstVarFreshDAG st0' hx1Pos (Nat.le_trans hx10 hext0'.cap_le)
                        hzPos (Nat.le_trans hzCap0 hext0'.cap_le) hne1z (hasType_pubCtx_mono hext0'.cap_le hb10) hno1
                      have hext1 : DAGExt st0 st1 := hext0'.trans hext1'
                      have hle01 : st0.cap ≤ st1.cap := hext1.cap_le
                      let ⟨st2, idRen1, hltRen1, hcRen1, hext2⟩ := emitAlphaBinderRenameDAG true st1 idSub1 ⟨hltSub1, hcSub1⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx10 hle01)) (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle01))
                        hne1z (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle01) hA₁)
                        (hasType_pubCtx_mono hle01 hb10) (hasType_pubCtx_mono hle01 hb10) hnzb1 hno1
                      have hle02 : st0.cap ≤ st2.cap := Nat.le_trans hle01 hext2.cap_le
                      have hz2 : z ≤ st2.cap := Nat.le_trans hzCap0 hle02
                      have hx22 : x₂ ≤ st2.cap := Nat.le_trans hx20 hle02
                      match tryEmitSubstVarDAG z x₂ hzPos hx2Pos hnez2 st2 hz2 hx22 (pretermSize b₂') b₂' (Nat.le_refl _)
                          (hasType_pubCtx_mono hle02 hb2'Ty0) hno2b2' with
                      | .fail st3 hext3 =>
                          let ⟨st4, idF, hltF, hcF, hext4⟩ := emitAlphaFallbackDAG st3
                            (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le (Nat.le_trans hle02 hext3.cap_le)) ht₁)
                            (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le (Nat.le_trans hle02 hext3.cap_le)) ht₂) hc
                          DAGRes.mk st4 idF hltF hcF (hext0.trans (hext1.trans (hext2.trans (hext3.trans hext4))))
                      | .fresh st2' hnoz' hext2' =>
                          have hb2Eq : b₂' = b₂ := by rw [← hinv2, replaceVar_not_occurs hnoz']
                          let ⟨st3, idSub2, hltSub2, hcSub2, hext3'⟩ := emitSubstVarFreshDAG st2' hzPos (Nat.le_trans hz2 hext2'.cap_le)
                            hx2Pos (Nat.le_trans hx22 hext2'.cap_le) hnez2
                            (hasType_pubCtx_mono (Nat.le_trans hle02 hext2'.cap_le) hb2'Ty0) hnoz'
                          have hext3 : DAGExt st2 st3 := hext2'.trans hext3'
                          have hle03 : st0.cap ≤ st3.cap := Nat.le_trans hle02 hext3.cap_le
                          let ⟨st4, idRen2, hltRen2, hcRen2, hext4⟩ := emitAlphaBinderRenameDAG true st3 idSub2 ⟨hltSub2, hcSub2⟩
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle03)) (pubCtx_bound hx2Pos (Nat.le_trans hx20 hle03))
                            hnez2 (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle03) hA₂)
                            (hasType_pubCtx_mono hle03 hb2'Ty0) (hasType_pubCtx_mono hle03 hb2'Ty0) hno2b2' hnoz'
                          have hle4 : st.cap ≤ st4.cap := Nat.le_trans hext0.cap_le (Nat.le_trans hle03 hext4.cap_le)
                          have hcB : CanonEq b₁ b₂' := by
                            have h := canonEq_body_rename (z := z) hbody (.inl hnzb1) (.inl hnzb2)
                            rwa [show replaceVar x₁ (.var z) b₁ = b₁ from hb1Eq] at h
                          let ⟨st5, idA, hltA, hcA0, hext5⟩ := emitAlphaPairDAG n st4 hszA
                            (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂) hcA
                          have hle5 : st.cap ≤ st5.cap := Nat.le_trans hle4 hext5.cap_le
                          let ⟨st6, idB, hltB, hcB0, hext6⟩ := emitAlphaPairDAG n st5 hszB
                            (hasType_pubCtx_mono hle5 hb₁)
                            (hasType_pubCtx_mono (Nat.le_trans hle03 (Nat.le_trans hext4.cap_le hext5.cap_le)) hb2'Ty0) hcB
                          have hle6 : st.cap ≤ st6.cap := Nat.le_trans hle5 hext6.cap_le
                          have hle06 : st0.cap ≤ st6.cap := Nat.le_trans hle03 (Nat.le_trans hext4.cap_le (Nat.le_trans hext5.cap_le hext6.cap_le))
                          let ⟨st7, idCong, hltCong, hcCong, hext7⟩ := emitAlphaBinderCongDAG true st6 idA idB
                            (NodeAt.preserve ⟨hltA, hcA0⟩ hext6) ⟨hltB, hcB0⟩
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle06))
                            (hasType_pubCtx_mono hle6 hA₁) (hasType_pubCtx_mono hle6 hA₂)
                            (hasType_pubCtx_mono hle6 hb₁) (hasType_pubCtx_mono hle06 hb2'Ty0)
                          have hle7 : st.cap ≤ st7.cap := Nat.le_trans hle6 hext7.cap_le
                          have hle07 : st0.cap ≤ st7.cap := Nat.le_trans hle06 hext7.cap_le
                          have hRen1P := NodeAt.preserve ⟨hltRen1, hcRen1⟩ (hext3.trans (hext4.trans (hext5.trans (hext6.trans hext7))))
                          let ⟨st8, idT1, hltT1, hcT1, hext8⟩ := emitAlphaTransDAG st7 idRen1 idCong hRen1P ⟨hltCong, hcCong⟩
                            (hasType_pubCtx_mono hle7 ht₁)
                            (hasType_mkPi (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₁) (hasType_pubCtx_mono hle7 hb₁))
                            (hasType_mkPi (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₂) (hasType_pubCtx_mono hle07 hb2'Ty0))
                          have hle8 : st.cap ≤ st8.cap := Nat.le_trans hle7 hext8.cap_le
                          have hle08 : st0.cap ≤ st8.cap := Nat.le_trans hle07 hext8.cap_le
                          have hRen2P : NodeAt st8 idRen2 (mkAlpha (mkPi (.var z) A₂ b₂') (mkPi (.var x₂) A₂ b₂)) := by
                            have hp := NodeAt.preserve ⟨hltRen2, hcRen2⟩ (hext5.trans (hext6.trans (hext7.trans hext8)))
                            exact ⟨hp.1, by simpa [hb2Eq] using hp.2⟩
                          let ⟨st9, idT2, hltT2, hcT2, hext9⟩ := emitAlphaTransDAG st8 idT1 idRen2 ⟨hltT1, hcT1⟩ hRen2P
                            (hasType_pubCtx_mono hle8 ht₁)
                            (hasType_mkPi (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle08))
                              (hasType_pubCtx_mono hle8 hA₂) (hasType_pubCtx_mono hle08 hb2'Ty0))
                            (hasType_pubCtx_mono hle8 ht₂)
                          DAGRes.mk st9 idT2 hltT2 hcT2
                            (hext0.trans (hext1.trans (hext2.trans (hext3.trans (hext4.trans
                              (hext5.trans (hext6.trans (hext7.trans (hext8.trans hext9)))))))))
                      | .ok st3 b₂'' idSub2 hb2''Eq _ _ hltSub2 hcSub2 hext3 =>
                          have hb2Eq : b₂'' = b₂ := hb2''Eq.trans hinv2
                          have hle03 : st0.cap ≤ st3.cap := Nat.le_trans hle02 hext3.cap_le
                          have hSub2 : NodeAt st3 idSub2 (mkSubst (.var z) (.var x₂) b₂' b₂) :=
                            ⟨hltSub2, by rw [hcSub2, hb2Eq]⟩
                          let ⟨st4, idRen2, hltRen2, hcRen2, hext4⟩ := emitAlphaBinderRenameDAG true st3 idSub2 hSub2
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle03)) (pubCtx_bound hx2Pos (Nat.le_trans hx20 hle03))
                            hnez2 (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle03) hA₂)
                            (hasType_pubCtx_mono hle03 hb2'Ty0) (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle03) hb₂)
                            hno2b2' hnzb2
                          have hle4 : st.cap ≤ st4.cap := Nat.le_trans hext0.cap_le (Nat.le_trans hle03 hext4.cap_le)
                          have hcB : CanonEq b₁ b₂' := by
                            have h := canonEq_body_rename (z := z) hbody (.inl hnzb1) (.inl hnzb2)
                            rwa [show replaceVar x₁ (.var z) b₁ = b₁ from hb1Eq] at h
                          let ⟨st5, idA, hltA, hcA0, hext5⟩ := emitAlphaPairDAG n st4 hszA
                            (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂) hcA
                          have hle5 : st.cap ≤ st5.cap := Nat.le_trans hle4 hext5.cap_le
                          let ⟨st6, idB, hltB, hcB0, hext6⟩ := emitAlphaPairDAG n st5 hszB
                            (hasType_pubCtx_mono hle5 hb₁)
                            (hasType_pubCtx_mono (Nat.le_trans hle03 (Nat.le_trans hext4.cap_le hext5.cap_le)) hb2'Ty0) hcB
                          have hle6 : st.cap ≤ st6.cap := Nat.le_trans hle5 hext6.cap_le
                          have hle06 : st0.cap ≤ st6.cap := Nat.le_trans hle03 (Nat.le_trans hext4.cap_le (Nat.le_trans hext5.cap_le hext6.cap_le))
                          let ⟨st7, idCong, hltCong, hcCong, hext7⟩ := emitAlphaBinderCongDAG true st6 idA idB
                            (NodeAt.preserve ⟨hltA, hcA0⟩ hext6) ⟨hltB, hcB0⟩
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle06))
                            (hasType_pubCtx_mono hle6 hA₁) (hasType_pubCtx_mono hle6 hA₂)
                            (hasType_pubCtx_mono hle6 hb₁) (hasType_pubCtx_mono hle06 hb2'Ty0)
                          have hle7 : st.cap ≤ st7.cap := Nat.le_trans hle6 hext7.cap_le
                          have hle07 : st0.cap ≤ st7.cap := Nat.le_trans hle06 hext7.cap_le
                          have hRen1P := NodeAt.preserve ⟨hltRen1, hcRen1⟩ (hext3.trans (hext4.trans (hext5.trans (hext6.trans hext7))))
                          let ⟨st8, idT1, hltT1, hcT1, hext8⟩ := emitAlphaTransDAG st7 idRen1 idCong hRen1P ⟨hltCong, hcCong⟩
                            (hasType_pubCtx_mono hle7 ht₁)
                            (hasType_mkPi (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₁) (hasType_pubCtx_mono hle7 hb₁))
                            (hasType_mkPi (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₂) (hasType_pubCtx_mono hle07 hb2'Ty0))
                          have hle8 : st.cap ≤ st8.cap := Nat.le_trans hle7 hext8.cap_le
                          have hle08 : st0.cap ≤ st8.cap := Nat.le_trans hle07 hext8.cap_le
                          have hRen2P := NodeAt.preserve ⟨hltRen2, hcRen2⟩ (hext5.trans (hext6.trans (hext7.trans hext8)))
                          let ⟨st9, idT2, hltT2, hcT2, hext9⟩ := emitAlphaTransDAG st8 idT1 idRen2 ⟨hltT1, hcT1⟩ hRen2P
                            (hasType_pubCtx_mono hle8 ht₁)
                            (hasType_mkPi (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle08))
                              (hasType_pubCtx_mono hle8 hA₂) (hasType_pubCtx_mono hle08 hb2'Ty0))
                            (hasType_pubCtx_mono hle8 ht₂)
                          DAGRes.mk st9 idT2 hltT2 hcT2
                            (hext0.trans (hext1.trans (hext2.trans (hext3.trans (hext4.trans
                              (hext5.trans (hext6.trans (hext7.trans (hext8.trans hext9)))))))))
                  | .ok st1 b₁r idSub1 hb1rEq hno1r hb1rTy hltSub1 hcSub1 hext1 =>
                      have hle01 : st0.cap ≤ st1.cap := hext1.cap_le
                      let ⟨st2, idRen1, hltRen1, hcRen1, hext2⟩ := emitAlphaBinderRenameDAG true st1 idSub1 ⟨hltSub1, hcSub1⟩
                        (pubCtx_bound hx1Pos (Nat.le_trans hx10 hle01)) (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle01))
                        hne1z (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle01) hA₁)
                        (hasType_pubCtx_mono hle01 hb10) hb1rTy hnzb1 hno1r
                      have hle02 : st0.cap ≤ st2.cap := Nat.le_trans hle01 hext2.cap_le
                      have hz2 : z ≤ st2.cap := Nat.le_trans hzCap0 hle02
                      have hx22 : x₂ ≤ st2.cap := Nat.le_trans hx20 hle02
                      match tryEmitSubstVarDAG z x₂ hzPos hx2Pos hnez2 st2 hz2 hx22 (pretermSize b₂') b₂' (Nat.le_refl _)
                          (hasType_pubCtx_mono hle02 hb2'Ty0) hno2b2' with
                      | .fail st3 hext3 =>
                          let ⟨st4, idF, hltF, hcF, hext4⟩ := emitAlphaFallbackDAG st3
                            (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le (Nat.le_trans hle02 hext3.cap_le)) ht₁)
                            (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le (Nat.le_trans hle02 hext3.cap_le)) ht₂) hc
                          DAGRes.mk st4 idF hltF hcF (hext0.trans (hext1.trans (hext2.trans (hext3.trans hext4))))
                      | .fresh st2' hnoz' hext2' =>
                          have hb2Eq : b₂' = b₂ := by rw [← hinv2, replaceVar_not_occurs hnoz']
                          let ⟨st3, idSub2, hltSub2, hcSub2, hext3'⟩ := emitSubstVarFreshDAG st2' hzPos (Nat.le_trans hz2 hext2'.cap_le)
                            hx2Pos (Nat.le_trans hx22 hext2'.cap_le) hnez2
                            (hasType_pubCtx_mono (Nat.le_trans hle02 hext2'.cap_le) hb2'Ty0) hnoz'
                          have hext3 : DAGExt st2 st3 := hext2'.trans hext3'
                          have hle03 : st0.cap ≤ st3.cap := Nat.le_trans hle02 hext3.cap_le
                          let ⟨st4, idRen2, hltRen2, hcRen2, hext4⟩ := emitAlphaBinderRenameDAG true st3 idSub2 ⟨hltSub2, hcSub2⟩
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle03)) (pubCtx_bound hx2Pos (Nat.le_trans hx20 hle03))
                            hnez2 (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle03) hA₂)
                            (hasType_pubCtx_mono hle03 hb2'Ty0) (hasType_pubCtx_mono hle03 hb2'Ty0) hno2b2' hnoz'
                          have hle4 : st.cap ≤ st4.cap := Nat.le_trans hext0.cap_le (Nat.le_trans hle03 hext4.cap_le)
                          have hcB : CanonEq b₁r b₂' := by
                            have h := canonEq_body_rename (z := z) hbody (.inl hnzb1) (.inl hnzb2)
                            rwa [← hb1rEq] at h
                          have hszBr : pretermSize b₁r ≤ n := by rw [hb1rEq, replaceVar_size]; exact hszB
                          let ⟨st5, idA, hltA, hcA0, hext5⟩ := emitAlphaPairDAG n st4 hszA
                            (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂) hcA
                          have hle15 : st1.cap ≤ st5.cap := Nat.le_trans hext2.cap_le (Nat.le_trans hext3.cap_le (Nat.le_trans hext4.cap_le hext5.cap_le))
                          let ⟨st6, idB, hltB, hcB0, hext6⟩ := emitAlphaPairDAG n st5 hszBr
                            (hasType_pubCtx_mono hle15 hb1rTy)
                            (hasType_pubCtx_mono (Nat.le_trans hle03 (Nat.le_trans hext4.cap_le hext5.cap_le)) hb2'Ty0) hcB
                          have hle6 : st.cap ≤ st6.cap := Nat.le_trans hle4 (Nat.le_trans hext5.cap_le hext6.cap_le)
                          have hle06 : st0.cap ≤ st6.cap := Nat.le_trans hle03 (Nat.le_trans hext4.cap_le (Nat.le_trans hext5.cap_le hext6.cap_le))
                          have hle16 : st1.cap ≤ st6.cap := Nat.le_trans hle15 hext6.cap_le
                          let ⟨st7, idCong, hltCong, hcCong, hext7⟩ := emitAlphaBinderCongDAG true st6 idA idB
                            (NodeAt.preserve ⟨hltA, hcA0⟩ hext6) ⟨hltB, hcB0⟩
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle06))
                            (hasType_pubCtx_mono hle6 hA₁) (hasType_pubCtx_mono hle6 hA₂)
                            (hasType_pubCtx_mono hle16 hb1rTy) (hasType_pubCtx_mono hle06 hb2'Ty0)
                          have hle7 : st.cap ≤ st7.cap := Nat.le_trans hle6 hext7.cap_le
                          have hle07 : st0.cap ≤ st7.cap := Nat.le_trans hle06 hext7.cap_le
                          have hle17 : st1.cap ≤ st7.cap := Nat.le_trans hle16 hext7.cap_le
                          have hRen1P := NodeAt.preserve ⟨hltRen1, hcRen1⟩ (hext3.trans (hext4.trans (hext5.trans (hext6.trans hext7))))
                          let ⟨st8, idT1, hltT1, hcT1, hext8⟩ := emitAlphaTransDAG st7 idRen1 idCong hRen1P ⟨hltCong, hcCong⟩
                            (hasType_pubCtx_mono hle7 ht₁)
                            (hasType_mkPi (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₁) (hasType_pubCtx_mono hle17 hb1rTy))
                            (hasType_mkPi (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₂) (hasType_pubCtx_mono hle07 hb2'Ty0))
                          have hle8 : st.cap ≤ st8.cap := Nat.le_trans hle7 hext8.cap_le
                          have hle08 : st0.cap ≤ st8.cap := Nat.le_trans hle07 hext8.cap_le
                          have hRen2P : NodeAt st8 idRen2 (mkAlpha (mkPi (.var z) A₂ b₂') (mkPi (.var x₂) A₂ b₂)) := by
                            have hp := NodeAt.preserve ⟨hltRen2, hcRen2⟩ (hext5.trans (hext6.trans (hext7.trans hext8)))
                            exact ⟨hp.1, by simpa [hb2Eq] using hp.2⟩
                          let ⟨st9, idT2, hltT2, hcT2, hext9⟩ := emitAlphaTransDAG st8 idT1 idRen2 ⟨hltT1, hcT1⟩ hRen2P
                            (hasType_pubCtx_mono hle8 ht₁)
                            (hasType_mkPi (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle08))
                              (hasType_pubCtx_mono hle8 hA₂) (hasType_pubCtx_mono hle08 hb2'Ty0))
                            (hasType_pubCtx_mono hle8 ht₂)
                          DAGRes.mk st9 idT2 hltT2 hcT2
                            (hext0.trans (hext1.trans (hext2.trans (hext3.trans (hext4.trans
                              (hext5.trans (hext6.trans (hext7.trans (hext8.trans hext9)))))))))
                      | .ok st3 b₂'' idSub2 hb2''Eq _ _ hltSub2 hcSub2 hext3 =>
                          have hb2Eq : b₂'' = b₂ := hb2''Eq.trans hinv2
                          have hle03 : st0.cap ≤ st3.cap := Nat.le_trans hle02 hext3.cap_le
                          have hSub2 : NodeAt st3 idSub2 (mkSubst (.var z) (.var x₂) b₂' b₂) :=
                            ⟨hltSub2, by rw [hcSub2, hb2Eq]⟩
                          let ⟨st4, idRen2, hltRen2, hcRen2, hext4⟩ := emitAlphaBinderRenameDAG true st3 idSub2 hSub2
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle03)) (pubCtx_bound hx2Pos (Nat.le_trans hx20 hle03))
                            hnez2 (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle03) hA₂)
                            (hasType_pubCtx_mono hle03 hb2'Ty0) (hasType_pubCtx_mono (Nat.le_trans hext0.cap_le hle03) hb₂)
                            hno2b2' hnzb2
                          have hle4 : st.cap ≤ st4.cap := Nat.le_trans hext0.cap_le (Nat.le_trans hle03 hext4.cap_le)
                          have hcB : CanonEq b₁r b₂' := by
                            have h := canonEq_body_rename (z := z) hbody (.inl hnzb1) (.inl hnzb2)
                            rwa [← hb1rEq] at h
                          have hszBr : pretermSize b₁r ≤ n := by rw [hb1rEq, replaceVar_size]; exact hszB
                          let ⟨st5, idA, hltA, hcA0, hext5⟩ := emitAlphaPairDAG n st4 hszA
                            (hasType_pubCtx_mono hle4 hA₁) (hasType_pubCtx_mono hle4 hA₂) hcA
                          have hle15 : st1.cap ≤ st5.cap := Nat.le_trans hext2.cap_le (Nat.le_trans hext3.cap_le (Nat.le_trans hext4.cap_le hext5.cap_le))
                          let ⟨st6, idB, hltB, hcB0, hext6⟩ := emitAlphaPairDAG n st5 hszBr
                            (hasType_pubCtx_mono hle15 hb1rTy)
                            (hasType_pubCtx_mono (Nat.le_trans hle03 (Nat.le_trans hext4.cap_le hext5.cap_le)) hb2'Ty0) hcB
                          have hle6 : st.cap ≤ st6.cap := Nat.le_trans hle4 (Nat.le_trans hext5.cap_le hext6.cap_le)
                          have hle06 : st0.cap ≤ st6.cap := Nat.le_trans hle03 (Nat.le_trans hext4.cap_le (Nat.le_trans hext5.cap_le hext6.cap_le))
                          have hle16 : st1.cap ≤ st6.cap := Nat.le_trans hle15 hext6.cap_le
                          let ⟨st7, idCong, hltCong, hcCong, hext7⟩ := emitAlphaBinderCongDAG true st6 idA idB
                            (NodeAt.preserve ⟨hltA, hcA0⟩ hext6) ⟨hltB, hcB0⟩
                            (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle06))
                            (hasType_pubCtx_mono hle6 hA₁) (hasType_pubCtx_mono hle6 hA₂)
                            (hasType_pubCtx_mono hle16 hb1rTy) (hasType_pubCtx_mono hle06 hb2'Ty0)
                          have hle7 : st.cap ≤ st7.cap := Nat.le_trans hle6 hext7.cap_le
                          have hle07 : st0.cap ≤ st7.cap := Nat.le_trans hle06 hext7.cap_le
                          have hle17 : st1.cap ≤ st7.cap := Nat.le_trans hle16 hext7.cap_le
                          have hRen1P := NodeAt.preserve ⟨hltRen1, hcRen1⟩ (hext3.trans (hext4.trans (hext5.trans (hext6.trans hext7))))
                          let ⟨st8, idT1, hltT1, hcT1, hext8⟩ := emitAlphaTransDAG st7 idRen1 idCong hRen1P ⟨hltCong, hcCong⟩
                            (hasType_pubCtx_mono hle7 ht₁)
                            (hasType_mkPi (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₁) (hasType_pubCtx_mono hle17 hb1rTy))
                            (hasType_mkPi (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle07))
                              (hasType_pubCtx_mono hle7 hA₂) (hasType_pubCtx_mono hle07 hb2'Ty0))
                          have hle8 : st.cap ≤ st8.cap := Nat.le_trans hle7 hext8.cap_le
                          have hle08 : st0.cap ≤ st8.cap := Nat.le_trans hle07 hext8.cap_le
                          have hRen2P := NodeAt.preserve ⟨hltRen2, hcRen2⟩ (hext5.trans (hext6.trans (hext7.trans hext8)))
                          let ⟨st9, idT2, hltT2, hcT2, hext9⟩ := emitAlphaTransDAG st8 idT1 idRen2 ⟨hltT1, hcT1⟩ hRen2P
                            (hasType_pubCtx_mono hle8 ht₁)
                            (hasType_mkPi (pubCtx_bound hzPos (Nat.le_trans hzCap0 hle08))
                              (hasType_pubCtx_mono hle8 hA₂) (hasType_pubCtx_mono hle08 hb2'Ty0))
                            (hasType_pubCtx_mono hle8 ht₂)
                          DAGRes.mk st9 idT2 hltT2 hcT2
                            (hext0.trans (hext1.trans (hext2.trans (hext3.trans (hext4.trans
                              (hext5.trans (hext6.trans (hext7.trans (hext8.trans hext9)))))))))
            | .var _, .univ _ => False.elim (by rw [canonAt_var, canonAt_nil_of_atomic_univ ht₂] at hcan0; simp [mkUniv, Preterm.applyArgs] at hcan0)
            | .var _, .const _ _ => False.elim (by rw [canonAt_var, canonAt_nil_of_atomic_const ht₂] at hcan0; simp [mkConst, Preterm.applyArgs] at hcan0)
            | .var _, .app _ _ => False.elim (by rw [canonAt_var, canonAt_mkApp] at hcan0; simp [mkApp, Preterm.applyArgs] at hcan0)
            | .var _, .lam _ _ _ => False.elim (by rw [canonAt_var, canonAt_mkLam] at hcan0; simp [mkLam, Preterm.applyArgs] at hcan0)
            | .var _, .pi _ _ _ => False.elim (by rw [canonAt_var, canonAt_mkPi] at hcan0; simp [mkPi, Preterm.applyArgs] at hcan0)
            | .univ _, .var _ => False.elim (by rw [canonAt_nil_of_atomic_univ ht₁, canonAt_var] at hcan0; simp [mkUniv, Preterm.applyArgs] at hcan0)
            | .univ _, .const _ _ => False.elim (by rw [canonAt_nil_of_atomic_univ ht₁, canonAt_nil_of_atomic_const ht₂] at hcan0; simp [mkUniv, mkConst, Preterm.applyArgs] at hcan0)
            | .univ _, .app _ _ => False.elim (by rw [canonAt_nil_of_atomic_univ ht₁, canonAt_mkApp] at hcan0; simp [mkUniv, mkApp, Preterm.applyArgs] at hcan0)
            | .univ _, .lam _ _ _ => False.elim (by rw [canonAt_nil_of_atomic_univ ht₁, canonAt_mkLam] at hcan0; simp [mkUniv, mkLam, Preterm.applyArgs] at hcan0)
            | .univ _, .pi _ _ _ => False.elim (by rw [canonAt_nil_of_atomic_univ ht₁, canonAt_mkPi] at hcan0; simp [mkUniv, mkPi, Preterm.applyArgs] at hcan0)
            | .const _ _, .var _ => False.elim (by rw [canonAt_nil_of_atomic_const ht₁, canonAt_var] at hcan0; simp [mkConst, Preterm.applyArgs] at hcan0)
            | .const _ _, .univ _ => False.elim (by rw [canonAt_nil_of_atomic_const ht₁, canonAt_nil_of_atomic_univ ht₂] at hcan0; simp [mkConst, mkUniv, Preterm.applyArgs] at hcan0)
            | .const _ _, .app _ _ => False.elim (by rw [canonAt_nil_of_atomic_const ht₁, canonAt_mkApp] at hcan0; simp [mkConst, mkApp, Preterm.applyArgs, constTermIdx, appTermIdx] at hcan0)
            | .const _ _, .lam _ _ _ => False.elim (by rw [canonAt_nil_of_atomic_const ht₁, canonAt_mkLam] at hcan0; simp [mkConst, mkLam, Preterm.applyArgs] at hcan0)
            | .const _ _, .pi _ _ _ => False.elim (by rw [canonAt_nil_of_atomic_const ht₁, canonAt_mkPi] at hcan0; simp [mkConst, mkPi, Preterm.applyArgs] at hcan0)
            | .app _ _, .var _ => False.elim (by rw [canonAt_mkApp, canonAt_var] at hcan0; simp [mkApp, Preterm.applyArgs] at hcan0)
            | .app _ _, .univ _ => False.elim (by rw [canonAt_mkApp, canonAt_nil_of_atomic_univ ht₂] at hcan0; simp [mkApp, mkUniv, Preterm.applyArgs] at hcan0)
            | .app _ _, .const _ _ => False.elim (by rw [canonAt_mkApp, canonAt_nil_of_atomic_const ht₂] at hcan0; simp [mkApp, mkConst, Preterm.applyArgs, appTermIdx, constTermIdx] at hcan0)
            | .app _ _, .lam _ _ _ => False.elim (by rw [canonAt_mkApp, canonAt_mkLam] at hcan0; simp [mkApp, mkLam, Preterm.applyArgs] at hcan0)
            | .app _ _, .pi _ _ _ => False.elim (by rw [canonAt_mkApp, canonAt_mkPi] at hcan0; simp [mkApp, mkPi, Preterm.applyArgs] at hcan0)
            | .lam _ _ _, .var _ => False.elim (by rw [canonAt_mkLam, canonAt_var] at hcan0; simp [mkLam, Preterm.applyArgs] at hcan0)
            | .lam _ _ _, .univ _ => False.elim (by rw [canonAt_mkLam, canonAt_nil_of_atomic_univ ht₂] at hcan0; simp [mkLam, mkUniv, Preterm.applyArgs] at hcan0)
            | .lam _ _ _, .const _ _ => False.elim (by rw [canonAt_mkLam, canonAt_nil_of_atomic_const ht₂] at hcan0; simp [mkLam, mkConst, Preterm.applyArgs] at hcan0)
            | .lam _ _ _, .app _ _ => False.elim (by rw [canonAt_mkLam, canonAt_mkApp] at hcan0; simp [mkLam, mkApp, Preterm.applyArgs] at hcan0)
            | .lam _ _ _, .pi _ _ _ => False.elim (by rw [canonAt_mkLam, canonAt_mkPi] at hcan0; simp [mkLam, mkPi, Preterm.applyArgs, lamTermIdx, piTermIdx] at hcan0)
            | .pi _ _ _, .var _ => False.elim (by rw [canonAt_mkPi, canonAt_var] at hcan0; simp [mkPi, Preterm.applyArgs] at hcan0)
            | .pi _ _ _, .univ _ => False.elim (by rw [canonAt_mkPi, canonAt_nil_of_atomic_univ ht₂] at hcan0; simp [mkPi, mkUniv, Preterm.applyArgs] at hcan0)
            | .pi _ _ _, .const _ _ => False.elim (by rw [canonAt_mkPi, canonAt_nil_of_atomic_const ht₂] at hcan0; simp [mkPi, mkConst, Preterm.applyArgs] at hcan0)
            | .pi _ _ _, .app _ _ => False.elim (by rw [canonAt_mkPi, canonAt_mkApp] at hcan0; simp [mkPi, mkApp, Preterm.applyArgs] at hcan0)
            | .pi _ _ _, .lam _ _ _ => False.elim (by rw [canonAt_mkPi, canonAt_mkLam] at hcan0; simp [mkPi, mkLam, Preterm.applyArgs, piTermIdx, lamTermIdx] at hcan0)

/-- Emit `mkAlpha e₁ e₂` directly into `DAGState` via `emitAlphaPairDAG`, short-circuiting to
1-node `alphaRefl` on syntactic equality and caching in `conclCache`. -/
def emitAlphaDAG {hs : List Preterm} (st : DAGState hs) {e₁ e₂ : Preterm}
    (ht₁ : LHasType (pubCtx st.cap) e₁ exprSortIdx)
    (ht₂ : LHasType (pubCtx st.cap) e₂ exprSortIdx)
    (hc : CanonEq e₁ e₂) : DAGRes hs st (mkAlpha e₁ e₂) :=
  if hEq : e₁ = e₂ then
    have hres := st.pushRule alphaReflAxIdx [e₁] [] [] (mkAlpha e₁ e₁) (check_alphaRefl ht₁) .nil
    hEq ▸ hres
  else
    match st.lookupId (mkAlpha e₁ e₂) with
    | some ⟨id, ⟨h⟩⟩ => ⟨st, id, h.1, h.2, DAGExt.refl st⟩
    | none => emitAlphaPairDAG (pretermSize e₁) st (Nat.le_refl _) ht₁ ht₂ hc

/-- Smart α-alignment on an `eq` DAG node: ZERO nodes pushed when `a = a' ∧ b = b' ∧ A = A'`,
otherwise emits `eqAlpha` with cached component `alpha` proofs. -/
def smartEqAlphaDAG {hs : List Preterm} {U : Nat} {G a b A a' b' A' : Preterm}
    (st : DAGState hs) (pId : Nat) (hpLt : pId < st.dag.nodes.size)
    (hpConcl : st.concls[pId]'(st.valid.size_eq ▸ hpLt) = mkEq world (num U) G a b A)
    (hG : LHasType (pubCtx st.cap) G scopeSortIdx)
    (ha : LHasType (pubCtx st.cap) a exprSortIdx)
    (hb : LHasType (pubCtx st.cap) b exprSortIdx)
    (hA : LHasType (pubCtx st.cap) A exprSortIdx)
    (ha' : LHasType (pubCtx st.cap) a' exprSortIdx)
    (hb' : LHasType (pubCtx st.cap) b' exprSortIdx)
    (hA' : LHasType (pubCtx st.cap) A' exprSortIdx)
    (hca : CanonEq a a') (hcb : CanonEq b b') (hcA : CanonEq A A') :
    DAGRes hs st (mkEq world (num U) G a' b' A') :=
  if hEq : a = a' ∧ b = b' ∧ A = A' then
    ⟨st, pId, hpLt, by rw [hpConcl, hEq.1, hEq.2.1, hEq.2.2], DAGExt.refl st⟩
  else
    let target := mkEq world (num U) G a' b' A'
    match st.lookupId target with
    | some ⟨id, ⟨h⟩⟩ => ⟨st, id, h.1, h.2, DAGExt.refl st⟩
    | none =>
        let ⟨stA, idA, hltA, hcA0, hextA⟩ := emitAlphaDAG st ha ha' hca
        let ⟨stB, idB, hltB, hcB0, hextB⟩ :=
          emitAlphaDAG stA (hasType_pubCtx_mono hextA.cap_le hb) (hasType_pubCtx_mono hextA.cap_le hb') hcb
        let ⟨stF, idT, hltT, hcT0, hextT⟩ := emitAlphaDAG stB
          (hasType_pubCtx_mono (Nat.le_trans hextA.cap_le hextB.cap_le) hA)
          (hasType_pubCtx_mono (Nat.le_trans hextA.cap_le hextB.cap_le) hA') hcA
        have hle : st.cap ≤ stF.cap := Nat.le_trans hextA.cap_le (Nat.le_trans hextB.cap_le hextT.cap_le)
        have hextF : DAGExt st stF := hextA.trans (hextB.trans hextT)
        have hpF : NodeAt stF pId (mkEq world (num U) G a b A) :=
          NodeAt.preserve ⟨hpLt, hpConcl⟩ hextF
        let ⟨stR, idR, hltR, hcR, hextR⟩ := stF.pushRule eqAlphaAxIdx [world, num U, G, a, b, a', b', A, A']
          [pId, idA, idB, idT]
          [mkEq world (num U) G a b A, mkAlpha a a', mkAlpha b b', mkAlpha A A']
          target
          (check_eqAlpha (pubCtx_world_typed stF.cap) (hasType_num U)
            (hasType_pubCtx_mono hle hG) (hasType_pubCtx_mono hle ha) (hasType_pubCtx_mono hle hb)
            (hasType_pubCtx_mono hle ha') (hasType_pubCtx_mono hle hb')
            (hasType_pubCtx_mono hle hA) (hasType_pubCtx_mono hle hA')
            (.hyp rfl) (.hyp rfl) (.hyp rfl) (.hyp rfl))
          (.cons hpF (.cons (NodeAt.preserve ⟨hltA, hcA0⟩ (hextB.trans hextT))
            (.cons (NodeAt.preserve ⟨hltB, hcB0⟩ hextT) (.cons ⟨hltT, hcT0⟩ .nil))))
        DAGRes.mk stR idR hltR hcR (hextF.trans hextR)

/-- Shared `substFresh` fast-path for `emitSubstApartDAG`. -/
def emitSubstFreshDAG {hs : List Preterm} {z : Nat} {a' eB : Preterm}
    (st : DAGState hs) (hzPos : 1 ≤ z) (hzCapLt : z ≤ st.cap)
    (hnza : ¬ Preterm.Occurs z a') (hno : ¬ Preterm.Occurs z eB)
    (haCap : LHasType (pubCtx st.cap) a' exprSortIdx)
    (heTy : LHasType (pubCtx st.cap) eB exprSortIdx) :
    DAGRes hs st (mkSubst (.var z) a' eB (substPreterm z a' eB)) :=
  have hzCap : (pubCtx st.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos hzCapLt
  have hsub : substPreterm z a' eB = eB := substPreterm_of_not_occurs hno
  have hres := st.pushRule substFreshAxIdx [.var z, a', eB] [] []
    (mkSubst (.var z) a' eB eB)
    (check_substFresh (pubCtx_ground st.cap) hzCap haCap heTy hnza hno) .nil
  (congrArg (mkSubst (.var z) a' eB) hsub.symm) ▸ hres

/-- Step combining two child `subst` DAG results via `substApp` (linear in `st2`, zero redundant
`apartTerm` or `substPreterm` recomputation). -/
def emitSubstAppStep {hs : List Preterm} {z nextB : Nat} {a' : Preterm} {σ : Nat → Term} {f u : VExpr}
    (st2 : DAGState hs) (hzPos : 1 ≤ z) (hzLt : z < nextB) (hnza : ¬ Preterm.Occurs z a')
    (haTy : ∀ cap, nextB ≤ cap + 1 → LHasType (pubCtx cap) a' exprSortIdx)
    (hσTy : ∀ cap i, nextB ≤ cap + 1 → LHasType (pubCtx cap) (σ i) exprSortIdx)
    (hσCase : ∀ i, σ i = .var z ∨ ¬ Preterm.Occurs z (σ i))
    (hcapF2 : nextB + binderCount f ≤ st2.cap + 1)
    (hcapU2 : nextB + binderCount u ≤ st2.cap + 1)
    (fVal fRes uVal uRes : Preterm)
    (hfVal : fVal = (apartTerm σ nextB f).1) (hfRes : fRes = substPreterm z a' fVal)
    (huVal : uVal = (apartTerm σ nextB u).1) (huRes : uRes = substPreterm z a' uVal)
    (id1 : Nat) (h1 : NodeAt st2 id1 (mkSubst (.var z) a' (apartTerm σ nextB f).1
      (substPreterm z a' (apartTerm σ nextB f).1)))
    (id2 : Nat) (h2 : NodeAt st2 id2 (mkSubst (.var z) a' (apartTerm σ nextB u).1
      (substPreterm z a' (apartTerm σ nextB u).1))) :
    DAGRes hs st2 (mkSubst (.var z) a' (apartTerm σ nextB (.app f u)).1
      (substPreterm z a' (apartTerm σ nextB (.app f u)).1)) := by
  have hzCap : (pubCtx st2.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos (by omega)
  have haCap : LHasType (pubCtx st2.cap) a' exprSortIdx := haTy st2.cap (by omega)
  have hfTy : LHasType (pubCtx st2.cap) fVal exprSortIdx :=
    hfVal ▸ apartTerm_hasType_total (by omega) hcapF2 (fun i => hσTy st2.cap i (by omega))
  have huTy : LHasType (pubCtx st2.cap) uVal exprSortIdx :=
    huVal ▸ apartTerm_hasType_total (by omega) hcapU2 (fun i => hσTy st2.cap i (by omega))
  have hσSubTy : ∀ i, LHasType (pubCtx st2.cap) (substPreterm z a' (σ i)) exprSortIdx := by
    intro i; rcases hσCase i with heq | hno
    · rw [heq]; simp [substPreterm]; exact haCap
    · rw [substPreterm_of_not_occurs hno]; exact hσTy st2.cap i (by omega)
  have hf'Ty : LHasType (pubCtx st2.cap) fRes exprSortIdx :=
    hfRes ▸ hfVal ▸ substPreterm_apartTerm_hasType (by omega) hcapF2 hzLt hσSubTy
  have hu'Ty : LHasType (pubCtx st2.cap) uRes exprSortIdx :=
    huRes ▸ huVal ▸ substPreterm_apartTerm_hasType (by omega) hcapU2 hzLt hσSubTy
  have hconclEq : mkSubst (.var z) a' (mkApp fVal uVal) (mkApp fRes uRes) =
      mkSubst (.var z) a' (apartTerm σ nextB (.app f u)).1
        (substPreterm z a' (apartTerm σ nextB (.app f u)).1) := by
    rw [hfRes, huRes, hfVal, huVal, apartTerm_app_eq, substPreterm_mkApp]
  have h1' : NodeAt st2 id1 (mkSubst (.var z) a' fVal fRes) := by
    rw [hfRes, hfVal]; exact h1
  have h2' : NodeAt st2 id2 (mkSubst (.var z) a' uVal uRes) := by
    rw [huRes, huVal]; exact h2
  have hres := st2.pushRule substAppAxIdx
    [.var z, a', fVal, uVal, fRes, uRes]
    [id1, id2]
    [mkSubst (.var z) a' fVal fRes, mkSubst (.var z) a' uVal uRes]
    (mkSubst (.var z) a' (mkApp fVal uVal) (mkApp fRes uRes))
    (check_substApp (pubCtx_ground st2.cap) hzCap haCap hfTy huTy hf'Ty hu'Ty
      hnza (hfRes ▸ substPreterm_not_occurs_self hnza) (huRes ▸ substPreterm_not_occurs_self hnza)
      (.hyp rfl) (.hyp rfl))
    (.cons h1' (.cons h2' .nil))
  exact hconclEq ▸ hres

/-- Step combining two child `subst` DAG results via `substLam` or `substPi` (linear in `st2`,
zero redundant `apartTerm` or `substPreterm` recomputation). -/
def emitSubstBinderStep {hs : List Preterm} {z nextB : Nat} {a' : Preterm} {σ : Nat → Term} {A b : VExpr}
    (st2 : DAGState hs) (isPi : Bool)
    (hzPos : 1 ≤ z) (hzLt : z < nextB) (hnza : ¬ Preterm.Occurs z a')
    (haVars : AllVarsIn 1 nextB a') (hσVars : ∀ i, AllVarsIn 1 nextB (σ i))
    (haTy : ∀ cap, nextB ≤ cap + 1 → LHasType (pubCtx cap) a' exprSortIdx)
    (hσTy : ∀ cap i, nextB ≤ cap + 1 → LHasType (pubCtx cap) (σ i) exprSortIdx)
    (hσCase : ∀ i, σ i = .var z ∨ ¬ Preterm.Occurs z (σ i))
    (hcapA2 : nextB + 1 + binderCount A ≤ st2.cap + 1)
    (hcapB2 : nextB + 1 + binderCount b ≤ st2.cap + 1)
    (AVal ARes bVal bRes : Preterm)
    (hAVal : AVal = (apartTerm σ (nextB + 1) A).1) (hARes : ARes = substPreterm z a' AVal)
    (hbVal : bVal = (apartTerm (LeanLogic.bind (.var nextB) σ) (nextB + 1) b).1) (hbRes : bRes = substPreterm z a' bVal)
    (id1 : Nat) (h1 : NodeAt st2 id1 (mkSubst (.var z) a' (apartTerm σ (nextB + 1) A).1
      (substPreterm z a' (apartTerm σ (nextB + 1) A).1)))
    (id2 : Nat) (h2 : NodeAt st2 id2 (mkSubst (.var z) a' (apartTerm (LeanLogic.bind (.var nextB) σ) (nextB + 1) b).1
      (substPreterm z a' (apartTerm (LeanLogic.bind (.var nextB) σ) (nextB + 1) b).1))) :
    DAGRes hs st2 (mkSubst (.var z) a'
      (apartTerm σ nextB (if isPi then .forallE A b else .lam A b)).1
      (substPreterm z a' (apartTerm σ nextB (if isPi then .forallE A b else .lam A b)).1)) := by
  have hne : z ≠ nextB := Nat.ne_of_lt hzLt
  have hzCap : (pubCtx st2.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos (by omega)
  have hyCap : (pubCtx st2.cap)[nextB]? = some (.bound exprSortIdx) := pubCtx_bound (by omega) (by omega)
  have haCap : LHasType (pubCtx st2.cap) a' exprSortIdx := haTy st2.cap (by omega)
  have hATy : LHasType (pubCtx st2.cap) AVal exprSortIdx :=
    hAVal ▸ apartTerm_hasType_total (by omega) hcapA2 (fun i => hσTy st2.cap i (by omega))
  have hσTy' : ∀ i, LHasType (pubCtx st2.cap) (LeanLogic.bind (.var nextB) σ i) exprSortIdx := by
    intro i; cases i with
    | zero => exact .var hyCap
    | succ j => exact hσTy st2.cap j (by omega)
  have hbTy : LHasType (pubCtx st2.cap) bVal exprSortIdx :=
    hbVal ▸ apartTerm_hasType_total (by omega) hcapB2 hσTy'
  have hσSubTy : ∀ i, LHasType (pubCtx st2.cap) (substPreterm z a' (σ i)) exprSortIdx := by
    intro i; rcases hσCase i with heq | hno
    · rw [heq]; simp [substPreterm]; exact haCap
    · rw [substPreterm_of_not_occurs hno]; exact hσTy st2.cap i (by omega)
  have hσSubTy' : ∀ i, LHasType (pubCtx st2.cap) (substPreterm z a' (LeanLogic.bind (.var nextB) σ i)) exprSortIdx := by
    intro i; cases i with
    | zero => simp [LeanLogic.bind, substPreterm, hne.symm]; exact .var hyCap
    | succ j => exact hσSubTy j
  have hA'Ty : LHasType (pubCtx st2.cap) ARes exprSortIdx :=
    hARes ▸ hAVal ▸ substPreterm_apartTerm_hasType (by omega) hcapA2 (Nat.lt_succ_of_lt hzLt) hσSubTy
  have hb'Ty : LHasType (pubCtx st2.cap) bRes exprSortIdx :=
    hbRes ▸ hbVal ▸ substPreterm_apartTerm_hasType (by omega) hcapB2 (Nat.lt_succ_of_lt hzLt) hσSubTy'
  have hnya : ¬ Preterm.Occurs nextB a' :=
    fun ho => Nat.lt_irrefl _ (allVarsIn_bounds haVars ho).2
  have hnyA : ¬ Preterm.Occurs nextB AVal :=
    hAVal ▸ apartTerm_not_occurs_total (Nat.lt_succ_self _)
      (fun i ho => Nat.lt_irrefl _ (allVarsIn_bounds (hσVars i) ho).2) A
  have hnyA' : ¬ Preterm.Occurs nextB ARes :=
    hARes ▸ substPreterm_not_occurs_other hnya hnyA
  have h1' : NodeAt st2 id1 (mkSubst (.var z) a' AVal ARes) := by rw [hARes, hAVal]; exact h1
  have h2' : NodeAt st2 id2 (mkSubst (.var z) a' bVal bRes) := by rw [hbRes, hbVal]; exact h2
  let args := [.var z, .var nextB, a', AVal, ARes, bVal, bRes]
  let pConcls := [mkSubst (.var z) a' AVal ARes, mkSubst (.var z) a' bVal bRes]
  cases isPi with
  | false =>
      have hconclEq : mkSubst (.var z) a' (mkLam (.var nextB) AVal bVal) (mkLam (.var nextB) ARes bRes) =
          mkSubst (.var z) a' (apartTerm σ nextB (.lam A b)).1
            (substPreterm z a' (apartTerm σ nextB (.lam A b)).1) := by
        rw [hARes, hbRes, hAVal, hbVal, apartTerm_lam_eq, substPreterm_mkLam hne.symm]
      have hres := st2.pushRule substLamAxIdx args [id1, id2] pConcls
        (mkSubst (.var z) a' (mkLam (.var nextB) AVal bVal) (mkLam (.var nextB) ARes bRes))
        (check_substLam (pubCtx_ground st2.cap) hzCap hyCap hne haCap hATy hA'Ty hbTy hb'Ty
          hnza (hARes ▸ substPreterm_not_occurs_self hnza) (hbRes ▸ substPreterm_not_occurs_self hnza)
          hnya hnyA hnyA' (.hyp rfl) (.hyp rfl))
        (.cons h1' (.cons h2' .nil))
      exact hconclEq ▸ hres
  | true =>
      have hconclEq : mkSubst (.var z) a' (mkPi (.var nextB) AVal bVal) (mkPi (.var nextB) ARes bRes) =
          mkSubst (.var z) a' (apartTerm σ nextB (.forallE A b)).1
            (substPreterm z a' (apartTerm σ nextB (.forallE A b)).1) := by
        rw [hARes, hbRes, hAVal, hbVal, apartTerm_pi_eq, substPreterm_mkPi hne.symm]
      have hres := st2.pushRule substPiAxIdx args [id1, id2] pConcls
        (mkSubst (.var z) a' (mkPi (.var nextB) AVal bVal) (mkPi (.var nextB) ARes bRes))
        (check_substPi (pubCtx_ground st2.cap) hzCap hyCap hne haCap hATy hA'Ty hbTy hb'Ty
          hnza (hARes ▸ substPreterm_not_occurs_self hnza) (hbRes ▸ substPreterm_not_occurs_self hnza)
          hnya hnyA hnyA' (.hyp rfl) (.hyp rfl))
        (.cons h1' (.cons h2' .nil))
      exact hconclEq ▸ hres

/-- Single-pass linear-ownership result for `emitSubstApartCore`: builds `val = (apartTerm σ nextB B).1`
and `res = substPreterm z a' val` bottom-up in `O(|B|)` with zero redundant traversals, collapsing
maximal `z`-free subtrees into a single `substFresh` node at the parent. -/
inductive SubstApartRes (hs : List Preterm) (st : DAGState hs) (z : Nat) (a' eB : Preterm) where
  | fresh (st' : DAGState hs) (val : Preterm) (hval : val = eB)
      (hno : ¬ Preterm.Occurs z eB) (ext : DAGExt st st')
  | changed (st' : DAGState hs) (val res : Preterm) (root : Nat)
      (hval : val = eB) (hres : res = substPreterm z a' eB)
      (root_lt : root < st'.dag.nodes.size)
      (concl_eq : st'.concls[root]'(st'.valid.size_eq ▸ root_lt) = mkSubst (.var z) a' eB (substPreterm z a' eB))
      (ext : DAGExt st st')

def emitSubstApartCore {hs : List Preterm} (z : Nat) (a' : Preterm)
    (hzPos : 1 ≤ z) (hnza : ¬ Preterm.Occurs z a') :
    (B : VExpr) → {nextB : Nat} → {σ : Nat → Term} →
      (hzLt : z < nextB) →
      (haVars : AllVarsIn 1 nextB a') →
      (haTy : ∀ cap, nextB ≤ cap + 1 → LHasType (pubCtx cap) a' exprSortIdx) →
      (hσVars : ∀ i, AllVarsIn 1 nextB (σ i)) →
      (hσTy : ∀ cap i, nextB ≤ cap + 1 → LHasType (pubCtx cap) (σ i) exprSortIdx) →
      (hσCase : ∀ i, σ i = .var z ∨ ¬ Preterm.Occurs z (σ i)) →
      (st : DAGState hs) →
      (hcap : nextB + binderCount B ≤ st.cap + 1) →
      SubstApartRes hs st z a' (apartTerm σ nextB B).1
  | .bvar i, nextB, σ, hzLt, _, haTy, _, _, hσCase, st, hcap =>
      let v := σ i
      if hEq : v = .var z then
        have hzCap : (pubCtx st.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos (by omega)
        let ⟨st1, id1, hlt1, hc1, hext1⟩ := st.pushRule substVarAxIdx [.var z, a'] [] []
          (mkSubst (.var z) a' (.var z) a')
          (check_substVar (pubCtx_ground st.cap) hzCap (haTy st.cap (by omega)) hnza) .nil
        .changed st1 (.var z) a' id1 (by simp only [apartTerm, v] at hEq ⊢; exact hEq.symm)
          (by simp only [apartTerm, v] at hEq ⊢; rw [hEq]; simp [substPreterm])
          hlt1 (by simp only [apartTerm, v] at hEq ⊢; rw [hEq, substPreterm]; simpa using hc1) hext1
      else
        .fresh st v rfl ((hσCase i).resolve_left hEq) (DAGExt.refl st)
  | .sort l, nextB, σ, _, _, _, _, _, _, st, _ =>
      have h0 : AllVarsIn 0 0 (apartTerm σ nextB (.sort l)).1 :=
        allVarsIn_op (lo := 0) (hi := 0) (fun t ht => by simp at ht; subst ht; exact allVarsIn_level 0 0 l)
      .fresh st (mkUniv (level l)) rfl
        (fun ho => absurd (allVarsIn_bounds h0 ho).2 (Nat.not_lt_zero _)) (DAGExt.refl st)
  | .const c ls, nextB, σ, _, _, _, _, _, _, st, _ =>
      have h0 : AllVarsIn 0 0 (apartTerm σ nextB (.const c ls)).1 :=
        allVarsIn_op (lo := 0) (hi := 0) (fun t ht => by
          simp at ht; rcases ht with rfl | rfl
          · exact allVarsIn_encodeName 0 0 c
          · exact allVarsIn_levels 0 0 ls)
      .fresh st (mkConst (encodeName c) (levels ls)) rfl
        (fun ho => absurd (allVarsIn_bounds h0 ho).2 (Nat.not_lt_zero _)) (DAGExt.refl st)
  | .app f u, nextB, σ, hzLt, haVars, haTy, hσVars, hσTy, hσCase, st, hcap =>
      have hcapF : nextB + binderCount f ≤ st.cap + 1 :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hcap
      have hcapU : nextB + binderCount u ≤ st.cap + 1 :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hcap
      match emitSubstApartCore z a' hzPos hnza f hzLt haVars haTy hσVars hσTy hσCase st hcapF with
      | .fresh st1 fVal hfVal hnf hext1 =>
          match emitSubstApartCore z a' hzPos hnza u hzLt haVars haTy hσVars hσTy hσCase st1
              (Nat.le_trans hcapU (Nat.add_le_add_right hext1.cap_le 1)) with
          | .fresh st2 uVal huVal hnu hext2 =>
              .fresh st2 (mkApp fVal uVal) (by rw [apartTerm_app_eq, hfVal, huVal])
                (fun ho => by
                  rw [apartTerm_app_eq] at ho
                  cases ho with
                  | function h1 => cases h1 with
                    | function h2 => cases h2
                    | argument h2 => exact hnf h2
                  | argument h1 => exact hnu h1)
                (hext1.trans hext2)
          | .changed st2 uVal uRes idU huVal huRes hltU hcU hext2 =>
              have hle2 : st.cap ≤ st2.cap := Nat.le_trans hext1.cap_le hext2.cap_le
              have hcapF2 : nextB + binderCount f ≤ st2.cap + 1 := Nat.le_trans hcapF (Nat.add_le_add_right hle2 1)
              let ⟨st3, idF, hltF, hcF, hext3⟩ :=
                emitSubstFreshDAG (eB := fVal) st2 hzPos (by omega) hnza (hfVal ▸ hnf)
                  (haTy st2.cap (by omega))
                  (hfVal ▸ apartTerm_hasType_total (by omega) hcapF2 (fun i => hσTy st2.cap i (by omega)))
              have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
              have hfNode : NodeAt st3 idF (mkSubst (.var z) a' (apartTerm σ nextB f).1 (substPreterm z a' (apartTerm σ nextB f).1)) := by
                refine ⟨hltF, ?_⟩; rw [hcF, hfVal]
              let ⟨st4, idA, hltA, hcA, hext4⟩ :=
                emitSubstAppStep st3 hzPos hzLt hnza haTy hσTy hσCase
                  (Nat.le_trans hcapF (Nat.add_le_add_right hle3 1))
                  (Nat.le_trans hcapU (Nat.add_le_add_right hle3 1))
                  fVal fVal uVal uRes hfVal (by rw [hfVal, substPreterm_of_not_occurs hnf]) huVal (huVal ▸ huRes)
                  idF hfNode idU (NodeAt.preserve ⟨hltU, hcU⟩ hext3)
              .changed st4 (mkApp fVal uVal) (mkApp fVal uRes) idA
                (by rw [apartTerm_app_eq, hfVal, huVal])
                (by rw [apartTerm_app_eq, substPreterm_mkApp, hfVal, huRes, substPreterm_of_not_occurs hnf])
                hltA hcA (hext1.trans (hext2.trans (hext3.trans hext4)))
      | .changed st1 fVal fRes idF hfVal hfRes hltF hcF hext1 =>
          match emitSubstApartCore z a' hzPos hnza u hzLt haVars haTy hσVars hσTy hσCase st1
              (Nat.le_trans hcapU (Nat.add_le_add_right hext1.cap_le 1)) with
          | .fresh st2 uVal huVal hnu hext2 =>
              have hle2 : st.cap ≤ st2.cap := Nat.le_trans hext1.cap_le hext2.cap_le
              have hcapU2 : nextB + binderCount u ≤ st2.cap + 1 := Nat.le_trans hcapU (Nat.add_le_add_right hle2 1)
              let ⟨st3, idU, hltU, hcU, hext3⟩ :=
                emitSubstFreshDAG (eB := uVal) st2 hzPos (by omega) hnza (huVal ▸ hnu)
                  (haTy st2.cap (by omega))
                  (huVal ▸ apartTerm_hasType_total (by omega) hcapU2 (fun i => hσTy st2.cap i (by omega)))
              have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
              have huNode : NodeAt st3 idU (mkSubst (.var z) a' (apartTerm σ nextB u).1 (substPreterm z a' (apartTerm σ nextB u).1)) := by
                refine ⟨hltU, ?_⟩; rw [hcU, huVal]
              let ⟨st4, idA, hltA, hcA, hext4⟩ :=
                emitSubstAppStep st3 hzPos hzLt hnza haTy hσTy hσCase
                  (Nat.le_trans hcapF (Nat.add_le_add_right hle3 1))
                  (Nat.le_trans hcapU (Nat.add_le_add_right hle3 1))
                  fVal fRes uVal uVal hfVal (hfVal ▸ hfRes) huVal (by rw [huVal, substPreterm_of_not_occurs hnu])
                  idF (NodeAt.preserve ⟨hltF, hcF⟩ (hext2.trans hext3)) idU huNode
              .changed st4 (mkApp fVal uVal) (mkApp fRes uVal) idA
                (by rw [apartTerm_app_eq, hfVal, huVal])
                (by rw [apartTerm_app_eq, substPreterm_mkApp, hfRes, huVal, substPreterm_of_not_occurs hnu])
                hltA hcA (hext1.trans (hext2.trans (hext3.trans hext4)))
          | .changed st2 uVal uRes idU huVal huRes hltU hcU hext2 =>
              have hle2 : st.cap ≤ st2.cap := Nat.le_trans hext1.cap_le hext2.cap_le
              let ⟨st3, idA, hltA, hcA, hext3⟩ :=
                emitSubstAppStep st2 hzPos hzLt hnza haTy hσTy hσCase
                  (Nat.le_trans hcapF (Nat.add_le_add_right hle2 1))
                  (Nat.le_trans hcapU (Nat.add_le_add_right hle2 1))
                  fVal fRes uVal uRes hfVal (hfVal ▸ hfRes) huVal (huVal ▸ huRes)
                  idF (NodeAt.preserve ⟨hltF, hcF⟩ hext2) idU ⟨hltU, hcU⟩
              .changed st3 (mkApp fVal uVal) (mkApp fRes uRes) idA
                (by rw [apartTerm_app_eq, hfVal, huVal])
                (by rw [apartTerm_app_eq, substPreterm_mkApp, hfRes, huRes])
                hltA hcA (hext1.trans (hext2.trans hext3))
  | .lam A b, nextB, σ, hzLt, haVars, haTy, hσVars, hσTy, hσCase, st, hcap =>
      have hcapA : nextB + 1 + binderCount A ≤ st.cap + 1 := by
        have h1 := Nat.le_max_left (binderCount A) (binderCount b)
        have h2 : nextB + (1 + max (binderCount A) (binderCount b)) ≤ st.cap + 1 := hcap; omega
      have hcapB : nextB + 1 + binderCount b ≤ st.cap + 1 := by
        have h1 := Nat.le_max_right (binderCount A) (binderCount b)
        have h2 : nextB + (1 + max (binderCount A) (binderCount b)) ≤ st.cap + 1 := hcap; omega
      have haVars' : AllVarsIn 1 (nextB + 1) a' := allVarsIn_mono (Nat.le_refl 1) (Nat.le_succ _) haVars
      have haTy' : ∀ cap, nextB + 1 ≤ cap + 1 → LHasType (pubCtx cap) a' exprSortIdx :=
        fun cap hc => haTy cap (Nat.le_of_succ_le hc)
      have hσVarsA : ∀ i, AllVarsIn 1 (nextB + 1) (σ i) :=
        fun i => allVarsIn_mono (Nat.le_refl 1) (Nat.le_succ _) (hσVars i)
      have hσVars' : ∀ i, AllVarsIn 1 (nextB + 1) (LeanLogic.bind (.var nextB) σ i) := by
        intro i; cases i with
        | zero => exact ⟨by omega, Nat.lt_succ_self _⟩
        | succ j => exact hσVarsA j
      have hσTy' : ∀ cap i, nextB + 1 ≤ cap + 1 → LHasType (pubCtx cap) (LeanLogic.bind (.var nextB) σ i) exprSortIdx := by
        intro cap i hc; cases i with
        | zero => exact .var (pubCtx_bound (by omega) (by omega))
        | succ j => exact hσTy cap j (by omega)
      have hσCase' : ∀ i, LeanLogic.bind (.var nextB) σ i = .var z ∨ ¬ Preterm.Occurs z (LeanLogic.bind (.var nextB) σ i) := by
        intro i; cases i with
        | zero => right; intro ho; cases ho; exact Nat.ne_of_lt hzLt rfl
        | succ j => exact hσCase j
      have hne : nextB ≠ z := Nat.ne_of_gt hzLt
      match emitSubstApartCore z a' hzPos hnza A (Nat.lt_succ_of_lt hzLt) haVars' haTy' hσVarsA
          (fun cap i hc => hσTy cap i (Nat.le_of_succ_le hc)) hσCase st hcapA with
      | .fresh st1 AVal hAVal hnA hext1 =>
          match emitSubstApartCore z a' hzPos hnza b (Nat.lt_succ_of_lt hzLt) haVars' haTy' hσVars'
              hσTy' hσCase' st1 (Nat.le_trans hcapB (Nat.add_le_add_right hext1.cap_le 1)) with
          | .fresh st2 bVal hbVal hnb hext2 =>
              .fresh st2 (mkLam (.var nextB) AVal bVal) (by rw [apartTerm_lam_eq, hAVal, hbVal])
                (fun ho => by
                  rw [apartTerm_lam_eq] at ho
                  cases ho with
                  | function h1 => cases h1 with
                    | function h2 => cases h2 with
                      | function h3 => cases h3
                      | argument h3 => cases h3; exact hne rfl
                    | argument h2 => exact hnA h2
                  | argument h1 => exact hnb h1)
                (hext1.trans hext2)
          | .changed st2 bVal bRes idB hbVal hbRes hltB hcB hext2 =>
              have hle2 : st.cap ≤ st2.cap := Nat.le_trans hext1.cap_le hext2.cap_le
              have hcapA2 : nextB + 1 + binderCount A ≤ st2.cap + 1 := Nat.le_trans hcapA (Nat.add_le_add_right hle2 1)
              let ⟨st3, idA, hltA, hcA, hext3⟩ :=
                emitSubstFreshDAG (eB := AVal) st2 hzPos (by omega) hnza (hAVal ▸ hnA)
                  (haTy st2.cap (by omega))
                  (hAVal ▸ apartTerm_hasType_total (by omega) hcapA2 (fun i => hσTy st2.cap i (by omega)))
              have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
              have hANode : NodeAt st3 idA (mkSubst (.var z) a' (apartTerm σ (nextB + 1) A).1 (substPreterm z a' (apartTerm σ (nextB + 1) A).1)) := by
                refine ⟨hltA, ?_⟩; rw [hcA, hAVal]
              let ⟨st4, idL, hltL, hcL, hext4⟩ :=
                emitSubstBinderStep st3 false hzPos hzLt hnza haVars hσVars haTy hσTy hσCase
                  (Nat.le_trans hcapA (Nat.add_le_add_right hle3 1))
                  (Nat.le_trans hcapB (Nat.add_le_add_right hle3 1))
                  AVal AVal bVal bRes hAVal (by rw [hAVal, substPreterm_of_not_occurs hnA]) hbVal (hbVal ▸ hbRes)
                  idA hANode idB (NodeAt.preserve ⟨hltB, hcB⟩ hext3)
              .changed st4 (mkLam (.var nextB) AVal bVal) (mkLam (.var nextB) AVal bRes) idL
                (by rw [apartTerm_lam_eq, hAVal, hbVal])
                (by rw [apartTerm_lam_eq, substPreterm_mkLam hne, hAVal, hbRes, substPreterm_of_not_occurs hnA])
                hltL hcL (hext1.trans (hext2.trans (hext3.trans hext4)))
      | .changed st1 AVal ARes idA hAVal hARes hltA hcA hext1 =>
          match emitSubstApartCore z a' hzPos hnza b (Nat.lt_succ_of_lt hzLt) haVars' haTy' hσVars'
              hσTy' hσCase' st1 (Nat.le_trans hcapB (Nat.add_le_add_right hext1.cap_le 1)) with
          | .fresh st2 bVal hbVal hnb hext2 =>
              have hle2 : st.cap ≤ st2.cap := Nat.le_trans hext1.cap_le hext2.cap_le
              have hcapB2 : nextB + 1 + binderCount b ≤ st2.cap + 1 := Nat.le_trans hcapB (Nat.add_le_add_right hle2 1)
              let ⟨st3, idB, hltB, hcB, hext3⟩ :=
                emitSubstFreshDAG (eB := bVal) st2 hzPos (by omega) hnza (hbVal ▸ hnb)
                  (haTy st2.cap (by omega))
                  (hbVal ▸ apartTerm_hasType_total (by omega) hcapB2 (fun i => hσTy' st2.cap i (by omega)))
              have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
              have hbNode : NodeAt st3 idB (mkSubst (.var z) a' (apartTerm (LeanLogic.bind (.var nextB) σ) (nextB + 1) b).1
                  (substPreterm z a' (apartTerm (LeanLogic.bind (.var nextB) σ) (nextB + 1) b).1)) := by
                refine ⟨hltB, ?_⟩; rw [hcB, hbVal]
              let ⟨st4, idL, hltL, hcL, hext4⟩ :=
                emitSubstBinderStep st3 false hzPos hzLt hnza haVars hσVars haTy hσTy hσCase
                  (Nat.le_trans hcapA (Nat.add_le_add_right hle3 1))
                  (Nat.le_trans hcapB (Nat.add_le_add_right hle3 1))
                  AVal ARes bVal bVal hAVal (hAVal ▸ hARes) hbVal (by rw [hbVal, substPreterm_of_not_occurs hnb])
                  idA (NodeAt.preserve ⟨hltA, hcA⟩ (hext2.trans hext3)) idB hbNode
              .changed st4 (mkLam (.var nextB) AVal bVal) (mkLam (.var nextB) ARes bVal) idL
                (by rw [apartTerm_lam_eq, hAVal, hbVal])
                (by rw [apartTerm_lam_eq, substPreterm_mkLam hne, hARes, hbVal, substPreterm_of_not_occurs hnb])
                hltL hcL (hext1.trans (hext2.trans (hext3.trans hext4)))
          | .changed st2 bVal bRes idB hbVal hbRes hltB hcB hext2 =>
              have hle2 : st.cap ≤ st2.cap := Nat.le_trans hext1.cap_le hext2.cap_le
              let ⟨st3, idL, hltL, hcL, hext3⟩ :=
                emitSubstBinderStep st2 false hzPos hzLt hnza haVars hσVars haTy hσTy hσCase
                  (Nat.le_trans hcapA (Nat.add_le_add_right hle2 1))
                  (Nat.le_trans hcapB (Nat.add_le_add_right hle2 1))
                  AVal ARes bVal bRes hAVal (hAVal ▸ hARes) hbVal (hbVal ▸ hbRes)
                  idA (NodeAt.preserve ⟨hltA, hcA⟩ hext2) idB ⟨hltB, hcB⟩
              .changed st3 (mkLam (.var nextB) AVal bVal) (mkLam (.var nextB) ARes bRes) idL
                (by rw [apartTerm_lam_eq, hAVal, hbVal])
                (by rw [apartTerm_lam_eq, substPreterm_mkLam hne, hARes, hbRes])
                hltL hcL (hext1.trans (hext2.trans hext3))
  | .forallE A b, nextB, σ, hzLt, haVars, haTy, hσVars, hσTy, hσCase, st, hcap =>
      have hcapA : nextB + 1 + binderCount A ≤ st.cap + 1 := by
        have h1 := Nat.le_max_left (binderCount A) (binderCount b)
        have h2 : nextB + (1 + max (binderCount A) (binderCount b)) ≤ st.cap + 1 := hcap; omega
      have hcapB : nextB + 1 + binderCount b ≤ st.cap + 1 := by
        have h1 := Nat.le_max_right (binderCount A) (binderCount b)
        have h2 : nextB + (1 + max (binderCount A) (binderCount b)) ≤ st.cap + 1 := hcap; omega
      have haVars' : AllVarsIn 1 (nextB + 1) a' := allVarsIn_mono (Nat.le_refl 1) (Nat.le_succ _) haVars
      have haTy' : ∀ cap, nextB + 1 ≤ cap + 1 → LHasType (pubCtx cap) a' exprSortIdx :=
        fun cap hc => haTy cap (Nat.le_of_succ_le hc)
      have hσVarsA : ∀ i, AllVarsIn 1 (nextB + 1) (σ i) :=
        fun i => allVarsIn_mono (Nat.le_refl 1) (Nat.le_succ _) (hσVars i)
      have hσVars' : ∀ i, AllVarsIn 1 (nextB + 1) (LeanLogic.bind (.var nextB) σ i) := by
        intro i; cases i with
        | zero => exact ⟨by omega, Nat.lt_succ_self _⟩
        | succ j => exact hσVarsA j
      have hσTy' : ∀ cap i, nextB + 1 ≤ cap + 1 → LHasType (pubCtx cap) (LeanLogic.bind (.var nextB) σ i) exprSortIdx := by
        intro cap i hc; cases i with
        | zero => exact .var (pubCtx_bound (by omega) (by omega))
        | succ j => exact hσTy cap j (by omega)
      have hσCase' : ∀ i, LeanLogic.bind (.var nextB) σ i = .var z ∨ ¬ Preterm.Occurs z (LeanLogic.bind (.var nextB) σ i) := by
        intro i; cases i with
        | zero => right; intro ho; cases ho; exact Nat.ne_of_lt hzLt rfl
        | succ j => exact hσCase j
      have hne : nextB ≠ z := Nat.ne_of_gt hzLt
      match emitSubstApartCore z a' hzPos hnza A (Nat.lt_succ_of_lt hzLt) haVars' haTy' hσVarsA
          (fun cap i hc => hσTy cap i (Nat.le_of_succ_le hc)) hσCase st hcapA with
      | .fresh st1 AVal hAVal hnA hext1 =>
          match emitSubstApartCore z a' hzPos hnza b (Nat.lt_succ_of_lt hzLt) haVars' haTy' hσVars'
              hσTy' hσCase' st1 (Nat.le_trans hcapB (Nat.add_le_add_right hext1.cap_le 1)) with
          | .fresh st2 bVal hbVal hnb hext2 =>
              .fresh st2 (mkPi (.var nextB) AVal bVal) (by rw [apartTerm_pi_eq, hAVal, hbVal])
                (fun ho => by
                  rw [apartTerm_pi_eq] at ho
                  cases ho with
                  | function h1 => cases h1 with
                    | function h2 => cases h2 with
                      | function h3 => cases h3
                      | argument h3 => cases h3; exact hne rfl
                    | argument h2 => exact hnA h2
                  | argument h1 => exact hnb h1)
                (hext1.trans hext2)
          | .changed st2 bVal bRes idB hbVal hbRes hltB hcB hext2 =>
              have hle2 : st.cap ≤ st2.cap := Nat.le_trans hext1.cap_le hext2.cap_le
              have hcapA2 : nextB + 1 + binderCount A ≤ st2.cap + 1 := Nat.le_trans hcapA (Nat.add_le_add_right hle2 1)
              let ⟨st3, idA, hltA, hcA, hext3⟩ :=
                emitSubstFreshDAG (eB := AVal) st2 hzPos (by omega) hnza (hAVal ▸ hnA)
                  (haTy st2.cap (by omega))
                  (hAVal ▸ apartTerm_hasType_total (by omega) hcapA2 (fun i => hσTy st2.cap i (by omega)))
              have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
              have hANode : NodeAt st3 idA (mkSubst (.var z) a' (apartTerm σ (nextB + 1) A).1 (substPreterm z a' (apartTerm σ (nextB + 1) A).1)) := by
                refine ⟨hltA, ?_⟩; rw [hcA, hAVal]
              let ⟨st4, idL, hltL, hcL, hext4⟩ :=
                emitSubstBinderStep st3 true hzPos hzLt hnza haVars hσVars haTy hσTy hσCase
                  (Nat.le_trans hcapA (Nat.add_le_add_right hle3 1))
                  (Nat.le_trans hcapB (Nat.add_le_add_right hle3 1))
                  AVal AVal bVal bRes hAVal (by rw [hAVal, substPreterm_of_not_occurs hnA]) hbVal (hbVal ▸ hbRes)
                  idA hANode idB (NodeAt.preserve ⟨hltB, hcB⟩ hext3)
              .changed st4 (mkPi (.var nextB) AVal bVal) (mkPi (.var nextB) AVal bRes) idL
                (by rw [apartTerm_pi_eq, hAVal, hbVal])
                (by rw [apartTerm_pi_eq, substPreterm_mkPi hne, hAVal, hbRes, substPreterm_of_not_occurs hnA])
                hltL hcL (hext1.trans (hext2.trans (hext3.trans hext4)))
      | .changed st1 AVal ARes idA hAVal hARes hltA hcA hext1 =>
          match emitSubstApartCore z a' hzPos hnza b (Nat.lt_succ_of_lt hzLt) haVars' haTy' hσVars'
              hσTy' hσCase' st1 (Nat.le_trans hcapB (Nat.add_le_add_right hext1.cap_le 1)) with
          | .fresh st2 bVal hbVal hnb hext2 =>
              have hle2 : st.cap ≤ st2.cap := Nat.le_trans hext1.cap_le hext2.cap_le
              have hcapB2 : nextB + 1 + binderCount b ≤ st2.cap + 1 := Nat.le_trans hcapB (Nat.add_le_add_right hle2 1)
              let ⟨st3, idB, hltB, hcB, hext3⟩ :=
                emitSubstFreshDAG (eB := bVal) st2 hzPos (by omega) hnza (hbVal ▸ hnb)
                  (haTy st2.cap (by omega))
                  (hbVal ▸ apartTerm_hasType_total (by omega) hcapB2 (fun i => hσTy' st2.cap i (by omega)))
              have hle3 : st.cap ≤ st3.cap := Nat.le_trans hle2 hext3.cap_le
              have hbNode : NodeAt st3 idB (mkSubst (.var z) a' (apartTerm (LeanLogic.bind (.var nextB) σ) (nextB + 1) b).1
                  (substPreterm z a' (apartTerm (LeanLogic.bind (.var nextB) σ) (nextB + 1) b).1)) := by
                refine ⟨hltB, ?_⟩; rw [hcB, hbVal]
              let ⟨st4, idL, hltL, hcL, hext4⟩ :=
                emitSubstBinderStep st3 true hzPos hzLt hnza haVars hσVars haTy hσTy hσCase
                  (Nat.le_trans hcapA (Nat.add_le_add_right hle3 1))
                  (Nat.le_trans hcapB (Nat.add_le_add_right hle3 1))
                  AVal ARes bVal bVal hAVal (hAVal ▸ hARes) hbVal (by rw [hbVal, substPreterm_of_not_occurs hnb])
                  idA (NodeAt.preserve ⟨hltA, hcA⟩ (hext2.trans hext3)) idB hbNode
              .changed st4 (mkPi (.var nextB) AVal bVal) (mkPi (.var nextB) ARes bVal) idL
                (by rw [apartTerm_pi_eq, hAVal, hbVal])
                (by rw [apartTerm_pi_eq, substPreterm_mkPi hne, hARes, hbVal, substPreterm_of_not_occurs hnb])
                hltL hcL (hext1.trans (hext2.trans (hext3.trans hext4)))
          | .changed st2 bVal bRes idB hbVal hbRes hltB hcB hext2 =>
              have hle2 : st.cap ≤ st2.cap := Nat.le_trans hext1.cap_le hext2.cap_le
              let ⟨st3, idL, hltL, hcL, hext3⟩ :=
                emitSubstBinderStep st2 true hzPos hzLt hnza haVars hσVars haTy hσTy hσCase
                  (Nat.le_trans hcapA (Nat.add_le_add_right hle2 1))
                  (Nat.le_trans hcapB (Nat.add_le_add_right hle2 1))
                  AVal ARes bVal bRes hAVal (hAVal ▸ hARes) hbVal (hbVal ▸ hbRes)
                  idA (NodeAt.preserve ⟨hltA, hcA⟩ hext2) idB ⟨hltB, hcB⟩
              .changed st3 (mkPi (.var nextB) AVal bVal) (mkPi (.var nextB) ARes bRes) idL
                (by rw [apartTerm_pi_eq, hAVal, hbVal])
                (by rw [apartTerm_pi_eq, substPreterm_mkPi hne, hARes, hbRes])
                hltL hcL (hext1.trans (hext2.trans hext3))

/-- Direct single-pass capture-free `subst` emission into `DAGState` on `apartTerm σ nextB B`:
`O(|B|)` with ZERO dummy allocation, ZERO redundant `apartTerm`/`substPreterm` passes,
and maximal `z`-free subtrees collapsed into 1-node `substFresh`. -/
def emitSubstApartDAG {hs : List Preterm} (z : Nat) (a' : Preterm)
    (hzPos : 1 ≤ z) (hnza : ¬ Preterm.Occurs z a')
    (B : VExpr) {nextB : Nat} {σ : Nat → Term}
    (hzLt : z < nextB)
    (haVars : AllVarsIn 1 nextB a')
    (haTy : ∀ cap, nextB ≤ cap + 1 → LHasType (pubCtx cap) a' exprSortIdx)
    (hσVars : ∀ i, AllVarsIn 1 nextB (σ i))
    (hσTy : ∀ cap i, nextB ≤ cap + 1 → LHasType (pubCtx cap) (σ i) exprSortIdx)
    (hσCase : ∀ i, σ i = .var z ∨ ¬ Preterm.Occurs z (σ i))
    (st : DAGState hs)
    (hcap : nextB + binderCount B ≤ st.cap + 1) :
    DAGRes hs st (mkSubst (.var z) a' (apartTerm σ nextB B).1
      (substPreterm z a' (apartTerm σ nextB B).1)) :=
  match emitSubstApartCore z a' hzPos hnza B hzLt haVars haTy hσVars hσTy hσCase st hcap with
  | .fresh st1 val hval hno hext1 =>
      have hcap1 : nextB + binderCount B ≤ st1.cap + 1 := Nat.le_trans hcap (Nat.add_le_add_right hext1.cap_le 1)
      let ⟨st2, idF, hltF, hcF, hext2⟩ :=
        emitSubstFreshDAG (eB := val) st1 hzPos (by omega) hnza (hval ▸ hno)
          (haTy st1.cap (by omega))
          (hval ▸ apartTerm_hasType_total (by omega) hcap1 (fun i => hσTy st1.cap i (by omega)))
      DAGRes.mk st2 idF hltF (by rw [hcF, hval]) (hext1.trans hext2)
  | .changed st1 _ _ id _ _ hlt hc hext => DAGRes.mk st1 id hlt hc hext

/-- `CanonEq` for shifting the body binder start inside `mkLam`. -/
theorem canonEq_mkLam_body_shift {xs : List Nat} {z next₁ next₂ : Nat} {A b : VExpr}
    (hxsZ : ∀ v ∈ xs, 1 ≤ v ∧ v < z)
    (hz1 : z < next₁) (hz2 : z < next₂) :
    CanonEq
      (mkLam (.var z) (apartTerm (scopeSubst xs) (z + 1) A).1
        (apartTerm (LeanLogic.bind (.var z) (scopeSubst xs)) next₁ b).1)
      (mkLam (.var z) (apartTerm (scopeSubst xs) (z + 1) A).1
        (apartTerm (LeanLogic.bind (.var z) (scopeSubst xs)) next₂ b).1) := by
  intro d _ _
  rw [canonAt_mkLam, canonAt_mkLam]
  congr 1
  exact canonAt_apartTerm_eq b (fun _ _ _ => rfl)
    (fun i v hv => by cases i with
      | zero => cases hv; exact hz1
      | succ j => exact Nat.lt_trans (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2 hz1)
    (fun i v hv => by cases i with
      | zero => cases hv; exact hz2
      | succ j => exact Nat.lt_trans (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2 hz2)

/-- `CanonEq` for shifting the body binder start inside `mkPi`. -/
theorem canonEq_mkPi_body_shift {xs : List Nat} {z next₁ next₂ : Nat} {A b : VExpr}
    (hxsZ : ∀ v ∈ xs, 1 ≤ v ∧ v < z)
    (hz1 : z < next₁) (hz2 : z < next₂) :
    CanonEq
      (mkPi (.var z) (apartTerm (scopeSubst xs) (z + 1) A).1
        (apartTerm (LeanLogic.bind (.var z) (scopeSubst xs)) next₁ b).1)
      (mkPi (.var z) (apartTerm (scopeSubst xs) (z + 1) A).1
        (apartTerm (LeanLogic.bind (.var z) (scopeSubst xs)) next₂ b).1) := by
  intro d _ _
  rw [canonAt_mkPi, canonAt_mkPi]
  congr 1
  exact canonAt_apartTerm_eq b (fun _ _ _ => rfl)
    (fun i v hv => by cases i with
      | zero => cases hv; exact hz1
      | succ j => exact Nat.lt_trans (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2 hz1)
    (fun i v hv => by cases i with
      | zero => cases hv; exact hz2
      | succ j => exact Nat.lt_trans (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2 hz2)

/-- `CanonEq` between `mkLam (.var z) A_z (mkApp (apartTerm σ next e).1 (.var z))`
and `apartTerm σ next (.lam A (.app e.lift (.bvar 0)))` (used by `Eta`). -/
theorem canonEq_eta_lhs {xs : List Nat} {next z : Nat} {A e : VExpr}
    (hnext : 1 ≤ next)
    (hxsN : ∀ v ∈ xs, 1 ≤ v ∧ v < next)
    (hez : next + binderCount e ≤ z) :
    CanonEq
      (mkLam (.var z) (apartTerm (scopeSubst xs) (z + 1) A).1
        (mkApp (apartTerm (scopeSubst xs) next e).1 (.var z)))
      (apartTerm (scopeSubst xs) next (.lam A (.app e.lift (.bvar 0)))).1 := by
  intro d _ _
  have hxsZ : ∀ v ∈ xs, 1 ≤ v ∧ v < z := fun v hv =>
    ⟨(hxsN v hv).1, Nat.lt_of_lt_of_le (hxsN v hv).2 (Nat.le_trans (Nat.le_add_right _ _) hez)⟩
  have heAll : AllVarsIn 1 (next + binderCount e) (apartTerm (scopeSubst xs) next e).1 :=
    apartTerm_allVarsIn_total hnext (scopeSubst_allVarsIn hxsN) e
  have hze : ¬ Preterm.Occurs z (apartTerm (scopeSubst xs) next e).1 :=
    fun ho => Nat.not_lt_of_ge hez (allVarsIn_bounds heAll ho).2
  rw [apartTerm_lam_eq, apartTerm_app_eq, apartTerm_liftN_total]
  have hfn : (fun i => if i < 0 then LeanLogic.bind (.var next) (scopeSubst xs) i
      else LeanLogic.bind (.var next) (scopeSubst xs) (i + 1)) = scopeSubst xs := by
    funext i; rfl
  rw [hfn]
  simp only [apartTerm, LeanLogic.bind]
  rw [canonAt_mkLam, canonAt_mkLam, canonAt_mkApp, canonAt_mkApp]
  congr 1
  · exact canonAt_apartTerm_eq A (fun _ _ _ => rfl)
      (fun i v hv => Nat.lt_succ_of_lt (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) hv).2)
      (fun i v hv => Nat.lt_succ_of_lt (allVarsIn_bounds (scopeSubst_allVarsIn hxsN i) hv).2)
  · congr 1
    · rw [canonAt_env_cons_of_not_occurs _ _ _ _ hze]
      exact canonAt_apartTerm_eq e (fun d' i _ =>
          (canonAt_env_cons_of_not_occurs d' [] next d
            (fun ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsN i) ho).2)).symm)
        (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn hxsN i) hv).2)
        (fun i v hv => Nat.lt_succ_of_lt (allVarsIn_bounds (scopeSubst_allVarsIn hxsN i) hv).2)
    · simp [canonAt_var, substEnv]

/-! ## Section 2b: Bottom-Up Height-Numbered Encoding (`encH`) and Direct `subst` Emission

Assigning each binder `λ y : A, b` / `Π y : A, b` the co-height slot
`y := base + max (binderCount A) (binderCount b)` keeps all inner binders strictly in
`[base, y)` without shifting when an outer binder is peeled by `appEq`. When the argument is
binder-free (`binderCount a = 0`) or the codomain is non-dependent (`z ∉ B_enc`), `subst` yields
`encH σ base (B.inst a)` *syntactically* (`=`), eliminating the `O(d³)` `alphaPiRename`/`substPi`
cascade across multi-argument recursor applications. -/

/-- Bottom-up height-numbered encoding of `VExpr`: every binder `y` is strictly larger than all
binders inside its domain and body, and every binder in `e` lies in `[base, base + binderCount e)`. -/
def encH (σ : Nat → Term) (base : Nat) : VExpr → Term
  | .bvar i => σ i
  | .sort l => mkUniv (level l)
  | .const c ls => mkConst (encodeName c) (levels ls)
  | .app f a => mkApp (encH σ base f) (encH σ base a)
  | .lam A b =>
      let y := base + max (binderCount A) (binderCount b)
      mkLam (.var y) (encH σ base A) (encH (LeanLogic.bind (.var y) σ) base b)
  | .forallE A b =>
      let y := base + max (binderCount A) (binderCount b)
      mkPi (.var y) (encH σ base A) (encH (LeanLogic.bind (.var y) σ) base b)

/-- Unified mode-switched encoding: `true` uses height-numbered `encH` (zero-`eqAlpha` `appEq`
compression), while `false` uses top-down `apartTerm` (zero root alpha-bridge on 55-binder terms).
Pattern-matches on `.bvar`/`.sort`/`.const`/`.app` first so ground and application heads reduce
definitionally (`rfl`) even for abstract `useHeight`. -/
def encTerm (useHeight : Bool) (σ : Nat → Term) (base : Nat) : VExpr → Term
  | .bvar i => σ i
  | .sort l => mkUniv (level l)
  | .const c ls => mkConst (encodeName c) (levels ls)
  | .app f a => mkApp (encTerm useHeight σ base f) (encTerm useHeight σ base a)
  | e => if useHeight then encH σ base e else (apartTerm σ base e).1

theorem encTerm_true (σ : Nat → Term) (base : Nat) (e : VExpr) :
    encTerm true σ base e = encH σ base e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ => rfl
  | app f a ihf iha => simp only [encTerm, encH, ihf, iha]

theorem encTerm_false (σ : Nat → Term) (base : Nat) (e : VExpr) :
    encTerm false σ base e = (apartTerm σ base e).1 := by
  induction e with
  | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ => rfl
  | app f a ihf iha => simp only [encTerm, apartTerm_app_eq, ihf, iha]

theorem encTerm_bvar (hm : Bool) (σ : Nat → Term) (base i : Nat) :
    encTerm hm σ base (.bvar i) = σ i := rfl

theorem encTerm_sort (hm : Bool) (σ : Nat → Term) (base : Nat) (l : VLevel) :
    encTerm hm σ base (.sort l) = mkUniv (level l) := rfl

theorem encTerm_const (hm : Bool) (σ : Nat → Term) (base : Nat) (c : Lean.Name) (ls : List VLevel) :
    encTerm hm σ base (.const c ls) = mkConst (encodeName c) (levels ls) := rfl

theorem encTerm_app (hm : Bool) (σ : Nat → Term) (base : Nat) (f a : VExpr) :
    encTerm hm σ base (.app f a) = mkApp (encTerm hm σ base f) (encTerm hm σ base a) := rfl

theorem binderCount_instN_zero {a : VExpr} (ha : binderCount a = 0) :
    ∀ (e : VExpr) (k : Nat), binderCount (e.inst a k) = binderCount e := by
  intro e
  induction e with
  | bvar i =>
      intro k
      simp only [VExpr.inst, VExpr.instVar]
      split
      · simp [binderCount]
      · split
        · simp [binderCount, binderCount_liftN, ha]
        · simp [binderCount]
  | sort _ | const _ _ => intro _; rfl
  | app f u ihf ihu => intro k; simp [VExpr.inst, binderCount, ihf, ihu]
  | lam A b ihA ihb | forallE A b ihA ihb => intro k; simp [VExpr.inst, binderCount, ihA, ihb]

theorem encH_allVarsIn {σ : Nat → Term} {base hi : Nat} {e : VExpr}
    (hpos : 1 ≤ base) (hbound : binderCount e = 0 ∨ base + binderCount e ≤ hi)
    (hσ : ∀ i, AllVarsIn 1 hi (σ i)) : AllVarsIn 1 hi (encH σ base e) := by
  induction e generalizing σ with
  | bvar i => exact hσ i
  | sort l => exact allVarsIn_mkUniv 1 hi l
  | const c ls => exact allVarsIn_mkConst 1 hi c ls
  | app f u ihf ihu =>
      simp only [encH, binderCount] at hbound ⊢
      have hfB : binderCount f = 0 ∨ base + binderCount f ≤ hi := by
        rcases hbound with h0 | hle
        · left; omega
        · right; omega
      have huB : binderCount u = 0 ∨ base + binderCount u ≤ hi := by
        rcases hbound with h0 | hle
        · left; omega
        · right; omega
      exact ⟨⟨trivial, ihf hfB hσ⟩, ihu huB hσ⟩
  | lam A b ihA ihb | forallE A b ihA ihb =>
      simp only [binderCount] at hbound
      have hle : base + (1 + max (binderCount A) (binderCount b)) ≤ hi := by
        rcases hbound with h0 | hle
        · omega
        · exact hle
      let y := base + max (binderCount A) (binderCount b)
      have hy : AllVarsIn 1 hi (.var y) := ⟨by omega, by omega⟩
      have hσ' : ∀ i, AllVarsIn 1 hi (LeanLogic.bind (.var y) σ i) := by
        rintro (_ | j); exact hy; exact hσ j
      exact ⟨⟨⟨trivial, hy⟩, ihA (.inr (by omega)) hσ⟩, ihb (.inr (by omega)) hσ'⟩

theorem encH_hasType_tight {σ : Nat → Term} {base cap : Nat} {e : VExpr}
    (hpos : 1 ≤ base) (hbound : binderCount e = 0 ∨ base + binderCount e ≤ cap + 1)
    (hσ : ∀ i, LHasType (pubCtx cap) (σ i) exprSortIdx) :
    LHasType (pubCtx cap) (encH σ base e) exprSortIdx := by
  induction e generalizing σ with
  | bvar i => exact hσ i
  | sort l => exact hasType_mkUniv (hasType_level l)
  | const c ls => exact hasType_mkConst (hasType_encodeName c) (hasType_levels ls)
  | app f u ihf ihu =>
      simp only [binderCount] at hbound
      have hfB : binderCount f = 0 ∨ base + binderCount f ≤ cap + 1 := by
        rcases hbound with h0 | hle <;> [left; right] <;> omega
      have huB : binderCount u = 0 ∨ base + binderCount u ≤ cap + 1 := by
        rcases hbound with h0 | hle <;> [left; right] <;> omega
      exact hasType_mkApp (ihf hfB hσ) (ihu huB hσ)
  | lam A b ihA ihb =>
      simp only [binderCount] at hbound
      have hle : base + (1 + max (binderCount A) (binderCount b)) ≤ cap + 1 := by
        rcases hbound with h0 | hle; omega; exact hle
      let y := base + max (binderCount A) (binderCount b)
      have hy : (pubCtx cap)[y]? = some (.bound exprSortIdx) := pubCtx_bound (by omega) (by omega)
      have hσ' : ∀ i, LHasType (pubCtx cap) (LeanLogic.bind (.var y) σ i) exprSortIdx := by
        rintro (_ | j); exact .var hy; exact hσ j
      exact hasType_mkLam hy (ihA (.inr (by omega)) hσ) (ihb (.inr (by omega)) hσ')
  | forallE A b ihA ihb =>
      simp only [binderCount] at hbound
      have hle : base + (1 + max (binderCount A) (binderCount b)) ≤ cap + 1 := by
        rcases hbound with h0 | hle; omega; exact hle
      let y := base + max (binderCount A) (binderCount b)
      have hy : (pubCtx cap)[y]? = some (.bound exprSortIdx) := pubCtx_bound (by omega) (by omega)
      have hσ' : ∀ i, LHasType (pubCtx cap) (LeanLogic.bind (.var y) σ i) exprSortIdx := by
        rintro (_ | j); exact .var hy; exact hσ j
      exact hasType_mkPi hy (ihA (.inr (by omega)) hσ) (ihb (.inr (by omega)) hσ')

theorem encH_hasType {σ : Nat → Term} {base cap : Nat} {e : VExpr}
    (hpos : 1 ≤ base) (hbound : base + binderCount e ≤ cap + 1)
    (hσ : ∀ i, LHasType (pubCtx cap) (σ i) exprSortIdx) :
    LHasType (pubCtx cap) (encH σ base e) exprSortIdx :=
  encH_hasType_tight hpos (.inr hbound) hσ

theorem encH_not_occurs {σ : Nat → Term} {base v : Nat} {e : VExpr}
    (hv : v < base ∨ base + binderCount e ≤ v)
    (hσ : ∀ i, ¬ Preterm.Occurs v (σ i)) : ¬ Preterm.Occurs v (encH σ base e) := by
  induction e generalizing σ with
  | bvar i => exact hσ i
  | sort l =>
      exact fun ho => absurd (allVarsIn_bounds (allVarsIn_mkUniv 0 0 l) ho).2 (Nat.not_lt_zero _)
  | const c ls =>
      exact fun ho => absurd (allVarsIn_bounds (allVarsIn_mkConst 0 0 c ls) ho).2 (Nat.not_lt_zero _)
  | app f u ihf ihu =>
      simp only [binderCount] at hv
      intro ho; cases ho with
      | function h1 => cases h1 with
        | function h2 => cases h2
        | argument hf => exact ihf (by rcases hv with h | h <;> [left; right] <;> omega) hσ hf
      | argument hu => exact ihu (by rcases hv with h | h <;> [left; right] <;> omega) hσ hu
  | lam A b ihA ihb | forallE A b ihA ihb =>
      simp only [binderCount] at hv
      let y := base + max (binderCount A) (binderCount b)
      have hne : y ≠ v := by rcases hv with h | h <;> omega
      have hσ' : ∀ i, ¬ Preterm.Occurs v (LeanLogic.bind (.var y) σ i) := by
        rintro (_ | j)
        · exact not_occurs_var_of_ne hne.symm
        · exact hσ j
      intro ho; cases ho with
      | function h1 => cases h1 with
        | function h2 => cases h2 with
          | function h3 => cases h3
          | argument hx => cases hx; exact hne rfl
        | argument hA => exact ihA (by rcases hv with h | h <;> [left; right] <;> omega) hσ hA
      | argument hb => exact ihb (by rcases hv with h | h <;> [left; right] <;> omega) hσ' hb

theorem encH_congr_closed {σ₁ σ₂ : Nat → Term} {base m : Nat} {e : VExpr}
    (hcl : e.ClosedN m) (hσ : ∀ i < m, σ₁ i = σ₂ i) :
    encH σ₁ base e = encH σ₂ base e := by
  induction e generalizing σ₁ σ₂ m with
  | bvar i => exact hσ i hcl
  | sort _ | const _ _ => rfl
  | app f a ihf iha =>
      simp only [VExpr.ClosedN] at hcl
      simp only [encH, ihf hcl.1 hσ, iha hcl.2 hσ]
  | lam A b ihA ihb | forallE A b ihA ihb =>
      simp only [VExpr.ClosedN] at hcl
      simp only [encH]
      have hσ' : ∀ i < m + 1,
          LeanLogic.bind (.var (base + max (binderCount A) (binderCount b))) σ₁ i =
          LeanLogic.bind (.var (base + max (binderCount A) (binderCount b))) σ₂ i := by
        rintro (_ | j) hj
        · rfl
        · exact hσ j (by omega)
      rw [ihA hcl.1 hσ, ihb hcl.2 hσ']

theorem encH_liftN (n k : Nat) (σ : Nat → Term) (base : Nat) (e : VExpr) :
    encH σ base (e.liftN n k) =
      encH (fun i => if i < k then σ i else σ (i + n)) base e := by
  induction e generalizing k σ with
  | bvar i =>
      simp only [VExpr.liftN, liftVar, encH]
      split
      · rfl
      · simp [Nat.add_comm]
  | sort _ | const _ _ => rfl
  | app f a ihf iha => simp only [VExpr.liftN, encH, ihf, iha]
  | lam A b ihA ihb | forallE A b ihA ihb =>
      simp only [VExpr.liftN, encH, binderCount_liftN]
      rw [ihA, ihb]
      congr 1
      have hfn :
          (fun i => if i < k + 1 then LeanLogic.bind (.var (base + max (binderCount A) (binderCount b))) σ i
            else LeanLogic.bind (.var (base + max (binderCount A) (binderCount b))) σ (i + n)) =
          LeanLogic.bind (.var (base + max (binderCount A) (binderCount b)))
            (fun i => if i < k then σ i else σ (i + n)) := by
        funext i; cases i with
        | zero => simp [LeanLogic.bind]
        | succ j => simp only [LeanLogic.bind, Nat.succ_lt_succ_iff, Nat.succ_add]
      rw [hfn]

theorem canonAt_encH_eq_apartTerm {d : Nat} {env₁ env₂ : List (Nat × Nat)}
    {σ₁ σ₂ : Nat → Term} {base next : Nat} (e : VExpr)
    (hσ : ∀ d' i, d ≤ d' → canonAt d' env₁ (σ₁ i) = canonAt d' env₂ (σ₂ i))
    (hno₁ : ∀ i, NoVarsIn base (base + binderCount e) (σ₁ i))
    (hfr₂ : ∀ i v, Preterm.Occurs v (σ₂ i) → v < next) :
    canonAt d env₁ (encH σ₁ base e) = canonAt d env₂ (apartTerm σ₂ next e).1 := by
  induction e generalizing d env₁ env₂ σ₁ σ₂ next with
  | bvar i => exact hσ d i (Nat.le_refl d)
  | sort l => exact canonAt_ground_eq d d env₁ env₂ (allVarsIn_mkUniv 0 0 l)
  | const c ls => exact canonAt_ground_eq d d env₁ env₂ (allVarsIn_mkConst 0 0 c ls)
  | app f a ihf iha =>
      simp only [encH, apartTerm_app_eq, canonAt_mkApp]
      simp only [binderCount] at hno₁
      rw [ihf hσ (fun i => noVarsIn_mono (Nat.le_refl _) (by omega) (hno₁ i)) hfr₂,
          iha hσ (fun i => noVarsIn_mono (Nat.le_refl _) (by omega) (hno₁ i)) hfr₂]
  | lam A b ihA ihb =>
      simp only [encH, apartTerm_lam_eq, canonAt_mkLam]
      simp only [binderCount] at hno₁
      let y := base + max (binderCount A) (binderCount b)
      have hA := ihA (d := d + 1) (fun d' i hd => hσ d' i (by omega))
        (fun i => noVarsIn_mono (Nat.le_refl _) (by omega) (hno₁ i))
        (fun i v hv => Nat.lt_succ_of_lt (hfr₂ i v hv))
      have hb := ihb (d := d + 1)
        (env₁ := (y, d) :: env₁) (env₂ := (next, d) :: env₂)
        (σ₁ := LeanLogic.bind (.var y) σ₁) (σ₂ := LeanLogic.bind (.var next) σ₂)
        (next := next + 1)
        (fun d' i hd => by
          cases i with
          | zero => simp [LeanLogic.bind, canonAt_var, substEnv]
          | succ j =>
              rw [LeanLogic.bind, LeanLogic.bind,
                canonAt_env_cons_of_not_occurs _ _ _ _ (not_occurs_of_noVarsIn (hno₁ j) (by omega) (by omega)),
                canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr₂ j next ho))]
              exact hσ d' j (by omega))
        (fun i => by
          cases i with
          | zero => intro v hv; cases hv; exact .inr (by omega)
          | succ j => exact noVarsIn_mono (Nat.le_refl _) (by omega) (hno₁ j))
        (fun i v hv => by
          cases i with
          | zero => cases hv; exact Nat.lt_succ_self _
          | succ j => exact Nat.lt_succ_of_lt (hfr₂ j v hv))
      rw [hA, hb]
  | forallE A b ihA ihb =>
      simp only [encH, apartTerm_pi_eq, canonAt_mkPi]
      simp only [binderCount] at hno₁
      let y := base + max (binderCount A) (binderCount b)
      have hA := ihA (d := d + 1) (fun d' i hd => hσ d' i (by omega))
        (fun i => noVarsIn_mono (Nat.le_refl _) (by omega) (hno₁ i))
        (fun i v hv => Nat.lt_succ_of_lt (hfr₂ i v hv))
      have hb := ihb (d := d + 1)
        (env₁ := (y, d) :: env₁) (env₂ := (next, d) :: env₂)
        (σ₁ := LeanLogic.bind (.var y) σ₁) (σ₂ := LeanLogic.bind (.var next) σ₂)
        (next := next + 1)
        (fun d' i hd => by
          cases i with
          | zero => simp [LeanLogic.bind, canonAt_var, substEnv]
          | succ j =>
              rw [LeanLogic.bind, LeanLogic.bind,
                canonAt_env_cons_of_not_occurs _ _ _ _ (not_occurs_of_noVarsIn (hno₁ j) (by omega) (by omega)),
                canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => Nat.lt_irrefl _ (hfr₂ j next ho))]
              exact hσ d' j (by omega))
        (fun i => by
          cases i with
          | zero => intro v hv; cases hv; exact .inr (by omega)
          | succ j => exact noVarsIn_mono (Nat.le_refl _) (by omega) (hno₁ j))
        (fun i v hv => by
          cases i with
          | zero => cases hv; exact Nat.lt_succ_self _
          | succ j => exact Nat.lt_succ_of_lt (hfr₂ j v hv))
      rw [hA, hb]

theorem encTerm_allVarsIn (hm : Bool) {σ : Nat → Term} {base : Nat} {e : VExpr}
    (hpos : 1 ≤ base) (hσ : ∀ i, AllVarsIn 1 base (σ i)) :
    AllVarsIn 1 (base + binderCount e) (encTerm hm σ base e) := by
  cases hm with
  | false => rw [encTerm_false]; exact apartTerm_allVarsIn_total hpos hσ e
  | true =>
      rw [encTerm_true]
      exact encH_allVarsIn hpos (.inr (Nat.le_refl _))
        (fun i => allVarsIn_mono (Nat.le_refl 1) (Nat.le_add_right _ _) (hσ i))

theorem encTerm_hasType (hm : Bool) {σ : Nat → Term} {base cap : Nat} {e : VExpr}
    (hpos : 1 ≤ base) (hbound : base + binderCount e ≤ cap + 1)
    (hσ : ∀ i, LHasType (pubCtx cap) (σ i) exprSortIdx) :
    LHasType (pubCtx cap) (encTerm hm σ base e) exprSortIdx := by
  cases hm with
  | false => rw [encTerm_false]; exact apartTerm_hasType_total hpos hbound hσ
  | true => rw [encTerm_true]; exact encH_hasType hpos hbound hσ

theorem encTerm_hasType_tight (hm : Bool) {σ : Nat → Term} {base cap : Nat} {e : VExpr}
    (hpos : 1 ≤ base) (hbound : binderCount e = 0 ∨ base + binderCount e ≤ cap + 1)
    (hσ : ∀ i, LHasType (pubCtx cap) (σ i) exprSortIdx) :
    LHasType (pubCtx cap) (encTerm hm σ base e) exprSortIdx := by
  cases hm with
  | false => rw [encTerm_false]; exact apartTerm_hasType_tight hpos hbound hσ
  | true => rw [encTerm_true]; exact encH_hasType_tight hpos hbound hσ

theorem canonAt_encTerm_eq_apartTerm (hm : Bool) {d : Nat} {env₁ env₂ : List (Nat × Nat)}
    {σ₁ σ₂ : Nat → Term} {base next : Nat} (e : VExpr)
    (hσ : ∀ d' i, d ≤ d' → canonAt d' env₁ (σ₁ i) = canonAt d' env₂ (σ₂ i))
    (hfr₁ : ∀ i v, Preterm.Occurs v (σ₁ i) → v < base)
    (hfr₂ : ∀ i v, Preterm.Occurs v (σ₂ i) → v < next) :
    canonAt d env₁ (encTerm hm σ₁ base e) = canonAt d env₂ (apartTerm σ₂ next e).1 := by
  cases hm with
  | false => rw [encTerm_false]; exact canonAt_apartTerm_eq e hσ hfr₁ hfr₂
  | true => rw [encTerm_true]; exact canonAt_encH_eq_apartTerm e hσ (fun i v hv => .inl (hfr₁ i v hv)) hfr₂

theorem canonEq_encTerm_apartTerm (hm : Bool) {xs : List Nat} {base next : Nat}
    (h1 : ∀ v ∈ xs, 1 ≤ v ∧ v < base) (h2 : ∀ v ∈ xs, 1 ≤ v ∧ v < next) (e : VExpr) :
    CanonEq (encTerm hm (scopeSubst xs) base e) (apartTerm (scopeSubst xs) next e).1 :=
  fun _ _ _ => canonAt_encTerm_eq_apartTerm hm e (fun _ _ _ => rfl)
    (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn h1 i) hv).2)
    (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn h2 i) hv).2)

theorem canonEq_apartTerm_encTerm (hm : Bool) {xs : List Nat} {next base : Nat}
    (h1 : ∀ v ∈ xs, 1 ≤ v ∧ v < next) (h2 : ∀ v ∈ xs, 1 ≤ v ∧ v < base) (e : VExpr) :
    CanonEq (apartTerm (scopeSubst xs) next e).1 (encTerm hm (scopeSubst xs) base e) :=
  canonEq_symm (canonEq_encTerm_apartTerm hm h2 h1 e)

theorem encH_noVarsIn {σ : Nat → Term} {lo base : Nat} {e : VExpr}
    (_hle : lo ≤ base) (hσ : ∀ i, NoVarsIn lo base (σ i)) :
    NoVarsIn lo base (encH σ base e) := by
  induction e generalizing σ with
  | bvar i => exact hσ i
  | sort l =>
      intro v hv; exact False.elim (Nat.not_lt_zero _ (allVarsIn_bounds (allVarsIn_mkUniv 0 0 l) hv).2)
  | const c ls =>
      intro v hv; exact False.elim (Nat.not_lt_zero _ (allVarsIn_bounds (allVarsIn_mkConst 0 0 c ls) hv).2)
  | app f u ihf ihu =>
      intro v hv; cases hv with
      | function h1 => cases h1 with
        | function h2 => cases h2
        | argument hf => exact ihf hσ v hf
      | argument hu => exact ihu hσ v hu
  | lam A b ihA ihb | forallE A b ihA ihb =>
      let y := base + max (binderCount A) (binderCount b)
      have hσ' : ∀ i, NoVarsIn lo base (LeanLogic.bind (.var y) σ i) := by
        rintro (_ | j) v hv
        · cases hv; exact .inr (by omega)
        · exact hσ j v hv
      intro v hv; cases hv with
      | function h1 => cases h1 with
        | function h2 => cases h2 with
          | function h3 => cases h3
          | argument hx => cases hx; exact .inr (by omega)
        | argument hA => exact ihA hσ v hA
      | argument hb => exact ihb hσ' v hb

theorem encTerm_allVarsIn_tight (hm : Bool) {σ : Nat → Term} {hi0 base : Nat} {e : VExpr}
    (h1 : 1 ≤ hi0) (hle : hi0 ≤ base) (hσ : ∀ i, AllVarsIn 1 hi0 (σ i)) :
    AllVarsIn 1 (if binderCount e = 0 then hi0 else base + binderCount e) (encTerm hm σ base e) := by
  cases hm with
  | false =>
      rw [encTerm_false]
      exact apartTerm_allVarsIn_tight h1 (by omega) hσ hle
  | true =>
      rw [encTerm_true]
      by_cases hbc : binderCount e = 0
      · simp only [hbc, ↓reduceIte]
        exact encH_allVarsIn (by omega) (.inl hbc) hσ
      · simp only [hbc, ↓reduceIte]
        exact encH_allVarsIn (by omega) (.inr (Nat.le_refl _))
          (fun i => allVarsIn_mono (Nat.le_refl 1) (by omega) (hσ i))

theorem encTerm_noVarsIn (hm : Bool) {σ : Nat → Term} {lo base : Nat} {e : VExpr}
    (hle : lo ≤ base) (hσ : ∀ i, NoVarsIn lo base (σ i)) :
    NoVarsIn lo base (encTerm hm σ base e) := by
  cases hm with
  | false => rw [encTerm_false]; exact apartTerm_noVarsIn (Nat.le_refl _) hσ e
  | true => rw [encTerm_true]; exact encH_noVarsIn hle hσ

theorem encTerm_not_occurs (hm : Bool) {σ : Nat → Term} {v base : Nat} {e : VExpr}
    (hlt : v < base) (hσ : ∀ i, ¬ Preterm.Occurs v (σ i)) :
    ¬ Preterm.Occurs v (encTerm hm σ base e) := by
  cases hm with
  | false => rw [encTerm_false]; exact apartTerm_not_occurs_total hlt hσ e
  | true => rw [encTerm_true]; exact encH_not_occurs (.inl hlt) hσ

theorem canonEq_encTerm_encTerm (hm₁ hm₂ : Bool) {xs : List Nat} {b₁ b₂ : Nat}
    (h1 : ∀ v ∈ xs, 1 ≤ v ∧ v < b₁) (h2 : ∀ v ∈ xs, 1 ≤ v ∧ v < b₂) (e : VExpr) :
    CanonEq (encTerm hm₁ (scopeSubst xs) b₁ e) (encTerm hm₂ (scopeSubst xs) b₂ e) :=
  canonEq_trans (canonEq_encTerm_apartTerm hm₁ h1 h2 e) (canonEq_apartTerm_encTerm hm₂ h2 h2 e)

theorem canonEq_exprApart_encTerm_of_closed (hm : Bool) {xs : List Nat} {base : Nat} {e : VExpr}
    (hcl : e.ClosedN 0) :
    CanonEq (exprApart e) (encTerm hm (scopeSubst xs) base e) := by
  have hEq : exprApart e = (apartTerm (scopeSubst []) 1 e).1 :=
    apartTerm_congr_closed hcl (fun _ h => absurd h (Nat.not_lt_zero _))
  have hEq2 : encTerm hm (scopeSubst []) base e = encTerm hm (scopeSubst xs) base e := by
    cases hm with
    | false => rw [encTerm_false, encTerm_false]; exact apartTerm_congr_closed hcl (fun _ h => absurd h (Nat.not_lt_zero _))
    | true => rw [encTerm_true, encTerm_true]; exact encH_congr_closed hcl (fun _ h => absurd h (Nat.not_lt_zero _))
  rw [hEq, ← hEq2]
  intro d _ _
  exact (canonAt_encTerm_eq_apartTerm hm e (fun _ _ _ => rfl)
    (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn (hi := base) (fun _ h => by simp at h) i) hv).2)
    (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn (hi := 1) (fun _ h => by simp at h) i) hv).2)).symm

theorem substPreterm_encH_hasType {z base cap : Nat} {a' : Preterm}
    {σ : Nat → Term} {B : VExpr}
    (hpos : 1 ≤ base) (hbound : base + binderCount B ≤ cap + 1)
    (hz : z < base ∨ base + binderCount B ≤ z)
    (hσ : ∀ i, LHasType (pubCtx cap) (substPreterm z a' (σ i)) exprSortIdx) :
    LHasType (pubCtx cap) (substPreterm z a' (encH σ base B)) exprSortIdx := by
  induction B generalizing σ with
  | bvar i => exact hσ i
  | sort l =>
      rw [encH, substPreterm_of_not_occurs (fun ho => absurd (allVarsIn_bounds (allVarsIn_mkUniv 0 0 l) ho).2 (Nat.not_lt_zero _))]
      exact hasType_mkUniv (hasType_level l)
  | const c ls =>
      rw [encH, substPreterm_of_not_occurs (fun ho => absurd (allVarsIn_bounds (allVarsIn_mkConst 0 0 c ls) ho).2 (Nat.not_lt_zero _))]
      exact hasType_mkConst (hasType_encodeName c) (hasType_levels ls)
  | app f u ihf ihu =>
      simp only [binderCount] at hbound hz
      rw [encH, substPreterm_mkApp]
      exact hasType_mkApp
        (ihf (by omega) (by rcases hz with hz | hz <;> [left; right] <;> omega) hσ)
        (ihu (by omega) (by rcases hz with hz | hz <;> [left; right] <;> omega) hσ)
  | lam A b ihA ihb =>
      simp only [binderCount] at hbound hz
      let y := base + max (binderCount A) (binderCount b)
      have hne : y ≠ z := by rcases hz with hz | hz <;> omega
      have hy : (pubCtx cap)[y]? = some (.bound exprSortIdx) := pubCtx_bound (by omega) (by omega)
      have hσ' : ∀ i, LHasType (pubCtx cap) (substPreterm z a' (LeanLogic.bind (.var y) σ i)) exprSortIdx := by
        rintro (_ | j)
        · simp [LeanLogic.bind, substPreterm, hne]; exact .var hy
        · exact hσ j
      simp only [encH]
      rw [substPreterm_mkLam hne]
      exact hasType_mkLam hy
        (ihA (by omega) (by rcases hz with hz | hz <;> [left; right] <;> omega) hσ)
        (ihb (by omega) (by rcases hz with hz | hz <;> [left; right] <;> omega) hσ')
  | forallE A b ihA ihb =>
      simp only [binderCount] at hbound hz
      let y := base + max (binderCount A) (binderCount b)
      have hne : y ≠ z := by rcases hz with hz | hz <;> omega
      have hy : (pubCtx cap)[y]? = some (.bound exprSortIdx) := pubCtx_bound (by omega) (by omega)
      have hσ' : ∀ i, LHasType (pubCtx cap) (substPreterm z a' (LeanLogic.bind (.var y) σ i)) exprSortIdx := by
        rintro (_ | j)
        · simp [LeanLogic.bind, substPreterm, hne]; exact .var hy
        · exact hσ j
      simp only [encH]
      rw [substPreterm_mkPi hne]
      exact hasType_mkPi hy
        (ihA (by omega) (by rcases hz with hz | hz <;> [left; right] <;> omega) hσ)
        (ihb (by omega) (by rcases hz with hz | hz <;> [left; right] <;> omega) hσ')

/-- **Exact syntactic substitution equality for height-numbered `encH`** when `binderCount a = 0`:
substituting `a'` for any binder `z ∉ [base, base + binderCount B)` in `encH σ base B` equals
`encH σ' base (B.inst a k)` with ZERO α-renaming! -/
theorem substPreterm_encH_eq_instN {a : VExpr} (ha : binderCount a = 0)
    {z base : Nat} {a' : Preterm} (B : VExpr) :
    ∀ (k : Nat) {σ σ' : Nat → Term},
      (z < base ∨ base + binderCount B ≤ z) →
      (∀ i, i < k → σ i = σ' i ∧ ¬ Preterm.Occurs z (σ' i)) →
      σ k = .var z →
      (∀ i, i ≥ k → σ (i + 1) = σ' i ∧ ¬ Preterm.Occurs z (σ' i)) →
      encH (fun i => σ' (i + k)) base a = a' →
      substPreterm z a' (encH σ base B) = encH σ' base (B.inst a k) := by
  induction B with
  | bvar i =>
      intro k σ σ' _ hlt hk hgt haEq
      simp only [VExpr.inst, VExpr.instVar, encH]
      by_cases h1 : i < k
      · simp only [h1, ↓reduceIte, encH]
        rw [(hlt i h1).1, substPreterm_of_not_occurs (hlt i h1).2]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i = k
        · subst h2
          simp only [↓reduceIte, hk, substPreterm]
          rw [encH_liftN]
          have hfn : (fun j => if j < 0 then σ' j else σ' (j + i)) = fun j => σ' (j + i) := by
            funext j; simp
          rw [hfn, haEq]
        · simp only [h2, ↓reduceIte, encH]
          have hpred : i = (i - 1) + 1 := by omega
          have hge : i - 1 ≥ k := by omega
          conv_lhs => rw [hpred]
          rw [(hgt (i - 1) hge).1, substPreterm_of_not_occurs (hgt (i - 1) hge).2]
  | sort l =>
      intro _ σ _ _ _ _ _ _
      exact substPreterm_of_not_occurs (fun ho => absurd (allVarsIn_bounds (allVarsIn_mkUniv 0 0 l) ho).2 (Nat.not_lt_zero _))
  | const c ls =>
      intro _ σ _ _ _ _ _ _
      exact substPreterm_of_not_occurs (fun ho => absurd (allVarsIn_bounds (allVarsIn_mkConst 0 0 c ls) ho).2 (Nat.not_lt_zero _))
  | app f u ihf ihu =>
      intro k σ σ' hz hlt hk hgt haEq
      simp only [binderCount] at hz
      simp only [VExpr.inst, encH, substPreterm_mkApp]
      rw [ihf k (by rcases hz with hz | hz <;> [left; right] <;> omega) hlt hk hgt haEq,
          ihu k (by rcases hz with hz | hz <;> [left; right] <;> omega) hlt hk hgt haEq]
  | lam A b ihA ihb =>
      intro k σ σ' hz hlt hk hgt haEq
      simp only [binderCount] at hz
      let y := base + max (binderCount A) (binderCount b)
      have hne : y ≠ z := by rcases hz with hz | hz <;> omega
      simp only [VExpr.inst, encH, binderCount_instN_zero ha]
      rw [substPreterm_mkLam hne, ihA k (by rcases hz with hz | hz <;> [left; right] <;> omega) hlt hk hgt haEq]
      congr 1
      refine ihb (k + 1) (by rcases hz with hz | hz <;> [left; right] <;> omega) ?_ (by simp [LeanLogic.bind, hk]) ?_ haEq
      · rintro (_ | j) hj
        · exact ⟨rfl, fun ho => by cases ho; exact hne rfl⟩
        · exact hlt j (by omega)
      · rintro (_ | j) hj
        · omega
        · exact hgt j (by omega)
  | forallE A b ihA ihb =>
      intro k σ σ' hz hlt hk hgt haEq
      simp only [binderCount] at hz
      let y := base + max (binderCount A) (binderCount b)
      have hne : y ≠ z := by rcases hz with hz | hz <;> omega
      simp only [VExpr.inst, encH, binderCount_instN_zero ha]
      rw [substPreterm_mkPi hne, ihA k (by rcases hz with hz | hz <;> [left; right] <;> omega) hlt hk hgt haEq]
      congr 1
      refine ihb (k + 1) (by rcases hz with hz | hz <;> [left; right] <;> omega) ?_ (by simp [LeanLogic.bind, hk]) ?_ haEq
      · rintro (_ | j) hj
        · exact ⟨rfl, fun ho => by cases ho; exact hne rfl⟩
        · exact hlt j (by omega)
      · rintro (_ | j) hj
        · omega
        · exact hgt j (by omega)

theorem substPreterm_encH_eq_inst {a B : VExpr} (ha : binderCount a = 0)
    {xs : List Nat} {z base : Nat}
    (hxsZ : ∀ v ∈ xs, 1 ≤ v ∧ v < z)
    (hz : z < base ∨ base + binderCount B ≤ z) :
    substPreterm z (encH (scopeSubst xs) base a)
      (encH (LeanLogic.bind (.var z) (scopeSubst xs)) base B) =
    encH (scopeSubst xs) base (B.inst a) :=
  substPreterm_encH_eq_instN ha B 0 hz
    (fun _ h => absurd h (Nat.not_lt_zero _))
    rfl
    (fun i _ => ⟨rfl, fun ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) ho).2⟩)
    rfl

/-- **Exact syntactic equality for non-dependent `encH`**, holding for *arbitrary* `a` (even with
`binderCount a > 0`) whenever the outer binder `z` does not occur in `encH σ base B`. -/
theorem encH_instN_of_not_occurs {a : VExpr} {z base : Nat} (B : VExpr) :
    ∀ (k : Nat) {σ σ' : Nat → Term},
      ¬ Preterm.Occurs z (encH σ base B) →
      (∀ i, i < k → σ i = σ' i) →
      σ k = .var z →
      (∀ i, i ≥ k → σ (i + 1) = σ' i) →
      binderCount (B.inst a k) = binderCount B ∧ encH σ base B = encH σ' base (B.inst a k) := by
  induction B with
  | bvar i =>
      intro k σ σ' hno hlt hk hgt
      simp only [VExpr.inst, VExpr.instVar]
      by_cases h1 : i < k
      · simp only [h1, ↓reduceIte, binderCount, encH]; exact ⟨trivial, hlt i h1⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i = k
        · subst h2; simp only [encH, hk] at hno; exact False.elim (hno .var)
        · simp only [h2, ↓reduceIte, binderCount, encH]
          have hpred : i = (i - 1) + 1 := by omega
          constructor
          · trivial
          · conv_lhs => rw [hpred]
            exact hgt (i - 1) (by omega)
  | sort _ | const _ _ => intro _ _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | app f u ihf ihu =>
      intro k σ σ' hno hlt hk hgt
      have hnf : ¬ Preterm.Occurs z (encH σ base f) := fun ho => hno (.function (.argument ho))
      have hnu : ¬ Preterm.Occurs z (encH σ base u) := fun ho => hno (.argument ho)
      have rf := ihf k hnf hlt hk hgt
      have ru := ihu k hnu hlt hk hgt
      simp only [VExpr.inst, binderCount, encH, rf.1, ru.1, rf.2, ru.2, and_self]
  | lam A b ihA ihb =>
      intro k σ σ' hno hlt hk hgt
      let y := base + max (binderCount A) (binderCount b)
      have hnA : ¬ Preterm.Occurs z (encH σ base A) := fun ho => hno (.function (.argument ho))
      have hnb : ¬ Preterm.Occurs z (encH (LeanLogic.bind (.var y) σ) base b) := fun ho => hno (.argument ho)
      have rA := ihA k hnA hlt hk hgt
      have rb := ihb (k + 1) (σ' := LeanLogic.bind (.var y) σ') hnb
        (fun i hi => by cases i with | zero => rfl | succ j => exact hlt j (by omega))
        (by simp [LeanLogic.bind, hk])
        (fun i hi => by cases i with | zero => omega | succ j => exact hgt j (by omega))
      constructor
      · simp only [VExpr.inst, binderCount, rA.1, rb.1]
      · simp only [VExpr.inst, encH, rA.1, rb.1, rA.2, rb.2, y]
  | forallE A b ihA ihb =>
      intro k σ σ' hno hlt hk hgt
      let y := base + max (binderCount A) (binderCount b)
      have hnA : ¬ Preterm.Occurs z (encH σ base A) := fun ho => hno (.function (.argument ho))
      have hnb : ¬ Preterm.Occurs z (encH (LeanLogic.bind (.var y) σ) base b) := fun ho => hno (.argument ho)
      have rA := ihA k hnA hlt hk hgt
      have rb := ihb (k + 1) (σ' := LeanLogic.bind (.var y) σ') hnb
        (fun i hi => by cases i with | zero => rfl | succ j => exact hlt j (by omega))
        (by simp [LeanLogic.bind, hk])
        (fun i hi => by cases i with | zero => omega | succ j => exact hgt j (by omega))
      constructor
      · simp only [VExpr.inst, binderCount, rA.1, rb.1]
      · simp only [VExpr.inst, encH, rA.1, rb.1, rA.2, rb.2, y]

theorem encH_inst_of_not_occurs {a B : VExpr} {z base : Nat} {σ : Nat → Term}
    (hno : ¬ Preterm.Occurs z (encH (LeanLogic.bind (.var z) σ) base B)) :
    binderCount (B.inst a) = binderCount B ∧
      encH (LeanLogic.bind (.var z) σ) base B = encH σ base (B.inst a) :=
  encH_instN_of_not_occurs B 0 hno (fun _ h => absurd h (Nat.not_lt_zero _)) rfl (fun _ _ => rfl)

/-- Step combining two child `subst` DAG results on `encH` via `substApp`. -/
def emitSubstEncHAppStep {hs : List Preterm} {z base : Nat} {a' : Preterm} {σ : Nat → Term}
    {f u : VExpr}
    (st2 : DAGState hs) (hzPos : 1 ≤ z) (hbase : 1 ≤ base)
    (hzF : z < base ∨ base + binderCount f ≤ z)
    (hzU : z < base ∨ base + binderCount u ≤ z)
    (hzCap : z ≤ st2.cap) (hbcCap : base + max (binderCount f) (binderCount u) ≤ st2.cap + 1)
    (hnza : ¬ Preterm.Occurs z a')
    (haTy : LHasType (pubCtx st2.cap) a' exprSortIdx)
    (hσTy : ∀ i, LHasType (pubCtx st2.cap) (σ i) exprSortIdx)
    (hσCase : ∀ i, σ i = .var z ∨ ¬ Preterm.Occurs z (σ i))
    (fVal fRes uVal uRes : Preterm)
    (hfVal : fVal = encH σ base f) (hfRes : fRes = substPreterm z a' fVal)
    (huVal : uVal = encH σ base u) (huRes : uRes = substPreterm z a' uVal)
    (id1 : Nat) (h1 : NodeAt st2 id1 (mkSubst (.var z) a' (encH σ base f) (substPreterm z a' (encH σ base f))))
    (id2 : Nat) (h2 : NodeAt st2 id2 (mkSubst (.var z) a' (encH σ base u) (substPreterm z a' (encH σ base u)))) :
    DAGRes hs st2 (mkSubst (.var z) a' (encH σ base (.app f u))
      (substPreterm z a' (encH σ base (.app f u)))) := by
  have hzB : (pubCtx st2.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos hzCap
  have hfTy : LHasType (pubCtx st2.cap) fVal exprSortIdx :=
    hfVal ▸ encH_hasType hbase (by omega) hσTy
  have huTy : LHasType (pubCtx st2.cap) uVal exprSortIdx :=
    huVal ▸ encH_hasType hbase (by omega) hσTy
  have hσSubTy : ∀ i, LHasType (pubCtx st2.cap) (substPreterm z a' (σ i)) exprSortIdx := by
    intro i; rcases hσCase i with heq | hno
    · rw [heq]; simp [substPreterm]; exact haTy
    · rw [substPreterm_of_not_occurs hno]; exact hσTy i
  have hf'Ty : LHasType (pubCtx st2.cap) fRes exprSortIdx :=
    hfRes ▸ hfVal ▸ substPreterm_encH_hasType hbase (by omega) hzF hσSubTy
  have hu'Ty : LHasType (pubCtx st2.cap) uRes exprSortIdx :=
    huRes ▸ huVal ▸ substPreterm_encH_hasType hbase (by omega) hzU hσSubTy
  have hconclEq : mkSubst (.var z) a' (mkApp fVal uVal) (mkApp fRes uRes) =
      mkSubst (.var z) a' (encH σ base (.app f u)) (substPreterm z a' (encH σ base (.app f u))) := by
    rw [hfRes, huRes, hfVal, huVal, encH, substPreterm_mkApp]
  have h1' : NodeAt st2 id1 (mkSubst (.var z) a' fVal fRes) := by rw [hfRes, hfVal]; exact h1
  have h2' : NodeAt st2 id2 (mkSubst (.var z) a' uVal uRes) := by rw [huRes, huVal]; exact h2
  have hres := st2.pushRule substAppAxIdx
    [.var z, a', fVal, uVal, fRes, uRes] [id1, id2]
    [mkSubst (.var z) a' fVal fRes, mkSubst (.var z) a' uVal uRes]
    (mkSubst (.var z) a' (mkApp fVal uVal) (mkApp fRes uRes))
    (check_substApp (pubCtx_ground st2.cap) hzB haTy hfTy huTy hf'Ty hu'Ty
      hnza (hfRes ▸ substPreterm_not_occurs_self hnza) (huRes ▸ substPreterm_not_occurs_self hnza)
      (.hyp rfl) (.hyp rfl))
    (.cons h1' (.cons h2' .nil))
  exact hconclEq ▸ hres

/-- Step combining two child `subst` DAG results on `encH` via `substLam` or `substPi`. -/
def emitSubstEncHBinderStep {hs : List Preterm} {z base : Nat} {a' : Preterm} {σ : Nat → Term}
    {A b : VExpr}
    (st2 : DAGState hs) (isPi : Bool) (hzPos : 1 ≤ z) (hbase : 1 ≤ base)
    (hz : z < base ∨ base + (1 + max (binderCount A) (binderCount b)) ≤ z)
    (hzCap : z ≤ st2.cap) (hbcCap : base + (1 + max (binderCount A) (binderCount b)) ≤ st2.cap + 1)
    (hnza : ¬ Preterm.Occurs z a')
    (haNo : NoVarsIn base (base + (1 + max (binderCount A) (binderCount b))) a')
    (hσNo : ∀ i, NoVarsIn base (base + (1 + max (binderCount A) (binderCount b))) (σ i))
    (haTy : LHasType (pubCtx st2.cap) a' exprSortIdx)
    (hσTy : ∀ i, LHasType (pubCtx st2.cap) (σ i) exprSortIdx)
    (hσCase : ∀ i, σ i = .var z ∨ ¬ Preterm.Occurs z (σ i))
    (AVal ARes bVal bRes : Preterm)
    (hAVal : AVal = encH σ base A) (hARes : ARes = substPreterm z a' AVal)
    (hbVal : bVal = encH (LeanLogic.bind (.var (base + max (binderCount A) (binderCount b))) σ) base b)
    (hbRes : bRes = substPreterm z a' bVal)
    (id1 : Nat) (h1 : NodeAt st2 id1 (mkSubst (.var z) a' (encH σ base A) (substPreterm z a' (encH σ base A))))
    (id2 : Nat) (h2 : NodeAt st2 id2 (mkSubst (.var z) a'
      (encH (LeanLogic.bind (.var (base + max (binderCount A) (binderCount b))) σ) base b)
      (substPreterm z a' (encH (LeanLogic.bind (.var (base + max (binderCount A) (binderCount b))) σ) base b)))) :
    DAGRes hs st2 (mkSubst (.var z) a'
      (encH σ base (if isPi then .forallE A b else .lam A b))
      (substPreterm z a' (encH σ base (if isPi then .forallE A b else .lam A b)))) := by
  let y := base + max (binderCount A) (binderCount b)
  have hne : z ≠ y := by rcases hz with hz | hz <;> omega
  have hzB : (pubCtx st2.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos hzCap
  have hyB : (pubCtx st2.cap)[y]? = some (.bound exprSortIdx) := pubCtx_bound (by omega) (by omega)
  have hATy : LHasType (pubCtx st2.cap) AVal exprSortIdx :=
    hAVal ▸ encH_hasType hbase (by omega) hσTy
  have hσTy' : ∀ i, LHasType (pubCtx st2.cap) (LeanLogic.bind (.var y) σ i) exprSortIdx := by
    rintro (_ | j); exact .var hyB; exact hσTy j
  have hbTy : LHasType (pubCtx st2.cap) bVal exprSortIdx :=
    hbVal ▸ encH_hasType hbase (by omega) hσTy'
  have hσSubTy : ∀ i, LHasType (pubCtx st2.cap) (substPreterm z a' (σ i)) exprSortIdx := by
    intro i; rcases hσCase i with heq | hno
    · rw [heq]; simp [substPreterm]; exact haTy
    · rw [substPreterm_of_not_occurs hno]; exact hσTy i
  have hσSubTy' : ∀ i, LHasType (pubCtx st2.cap) (substPreterm z a' (LeanLogic.bind (.var y) σ i)) exprSortIdx := by
    rintro (_ | j)
    · simp [LeanLogic.bind, substPreterm, hne.symm]; exact .var hyB
    · exact hσSubTy j
  have hA'Ty : LHasType (pubCtx st2.cap) ARes exprSortIdx :=
    hARes ▸ hAVal ▸ substPreterm_encH_hasType hbase (by omega) (by rcases hz with hz | hz <;> [left; right] <;> omega) hσSubTy
  have hb'Ty : LHasType (pubCtx st2.cap) bRes exprSortIdx :=
    hbRes ▸ hbVal ▸ substPreterm_encH_hasType hbase (by omega) (by rcases hz with hz | hz <;> [left; right] <;> omega) hσSubTy'
  have hnya : ¬ Preterm.Occurs y a' := not_occurs_of_noVarsIn haNo (by omega) (by omega)
  have hnyA : ¬ Preterm.Occurs y AVal :=
    hAVal ▸ encH_not_occurs (.inr (by omega)) (fun i => not_occurs_of_noVarsIn (hσNo i) (by omega) (by omega))
  have hnyA' : ¬ Preterm.Occurs y ARes := hARes ▸ substPreterm_not_occurs_other hnya hnyA
  have h1' : NodeAt st2 id1 (mkSubst (.var z) a' AVal ARes) := by rw [hARes, hAVal]; exact h1
  have h2' : NodeAt st2 id2 (mkSubst (.var z) a' bVal bRes) := by rw [hbRes, hbVal]; exact h2
  let args := [.var z, .var y, a', AVal, ARes, bVal, bRes]
  let pConcls := [mkSubst (.var z) a' AVal ARes, mkSubst (.var z) a' bVal bRes]
  cases isPi with
  | false =>
      have hconclEq : mkSubst (.var z) a' (mkLam (.var y) AVal bVal) (mkLam (.var y) ARes bRes) =
          mkSubst (.var z) a' (encH σ base (.lam A b)) (substPreterm z a' (encH σ base (.lam A b))) := by
        rw [hARes, hbRes, hAVal, hbVal]; simp only [encH]; rw [substPreterm_mkLam hne.symm]
      have hres := st2.pushRule substLamAxIdx args [id1, id2] pConcls
        (mkSubst (.var z) a' (mkLam (.var y) AVal bVal) (mkLam (.var y) ARes bRes))
        (check_substLam (pubCtx_ground st2.cap) hzB hyB hne haTy hATy hA'Ty hbTy hb'Ty
          hnza (hARes ▸ substPreterm_not_occurs_self hnza) (hbRes ▸ substPreterm_not_occurs_self hnza)
          hnya hnyA hnyA' (.hyp rfl) (.hyp rfl))
        (.cons h1' (.cons h2' .nil))
      exact hconclEq ▸ hres
  | true =>
      have hconclEq : mkSubst (.var z) a' (mkPi (.var y) AVal bVal) (mkPi (.var y) ARes bRes) =
          mkSubst (.var z) a' (encH σ base (.forallE A b)) (substPreterm z a' (encH σ base (.forallE A b))) := by
        rw [hARes, hbRes, hAVal, hbVal]; simp only [encH]; rw [substPreterm_mkPi hne.symm]
      have hres := st2.pushRule substPiAxIdx args [id1, id2] pConcls
        (mkSubst (.var z) a' (mkPi (.var y) AVal bVal) (mkPi (.var y) ARes bRes))
        (check_substPi (pubCtx_ground st2.cap) hzB hyB hne haTy hATy hA'Ty hbTy hb'Ty
          hnza (hARes ▸ substPreterm_not_occurs_self hnza) (hbRes ▸ substPreterm_not_occurs_self hnza)
          hnya hnyA hnyA' (.hyp rfl) (.hyp rfl))
        (.cons h1' (.cons h2' .nil))
      exact hconclEq ▸ hres

/-- Single-pass linear-ownership `subst` emitter on height-numbered `encH`: `O(|B|)` with ZERO
dummy allocation and maximal `z`-free subtrees collapsed into 1-node `substFresh`. -/
def emitSubstEncHCore {hs : List Preterm} (z base : Nat) (a' : Preterm)
    (hzPos : 1 ≤ z) (hbase : 1 ≤ base) (hnza : ¬ Preterm.Occurs z a') :
    (B : VExpr) → {σ : Nat → Term} →
      (hz : z < base ∨ base + binderCount B ≤ z) →
      (haNo : NoVarsIn base (base + binderCount B) a') →
      (hσNo : ∀ i, NoVarsIn base (base + binderCount B) (σ i)) →
      (hσCase : ∀ i, σ i = .var z ∨ ¬ Preterm.Occurs z (σ i)) →
      (st : DAGState hs) →
      (hzCap : z ≤ st.cap) →
      (hbcCap : base + binderCount B ≤ st.cap + 1) →
      (haTy : LHasType (pubCtx st.cap) a' exprSortIdx) →
      (hσTy : ∀ i, LHasType (pubCtx st.cap) (σ i) exprSortIdx) →
      SubstApartRes hs st z a' (encH σ base B)
  | .bvar i, σ, _, _, _, hσCase, st, hzCap, _, haTy, _ =>
      let v := σ i
      if hEq : v = .var z then
        have hzB : (pubCtx st.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos hzCap
        let ⟨st1, id1, hlt1, hc1, hext1⟩ := st.pushRule substVarAxIdx [.var z, a'] [] []
          (mkSubst (.var z) a' (.var z) a')
          (check_substVar (pubCtx_ground st.cap) hzB haTy hnza) .nil
        .changed st1 (.var z) a' id1 (by simp only [encH, v] at hEq ⊢; exact hEq.symm)
          (by simp only [encH, v] at hEq ⊢; rw [hEq]; simp [substPreterm])
          hlt1 (by simp only [encH, v] at hEq ⊢; rw [hEq, substPreterm]; simpa using hc1) hext1
      else
        .fresh st v rfl ((hσCase i).resolve_left hEq) (DAGExt.refl st)
  | .sort l, σ, _, _, _, _, st, _, _, _, _ =>
      .fresh st (mkUniv (level l)) rfl
        (fun ho => absurd (allVarsIn_bounds (allVarsIn_mkUniv 0 0 l) ho).2 (Nat.not_lt_zero _)) (DAGExt.refl st)
  | .const c ls, σ, _, _, _, _, st, _, _, _, _ =>
      .fresh st (mkConst (encodeName c) (levels ls)) rfl
        (fun ho => absurd (allVarsIn_bounds (allVarsIn_mkConst 0 0 c ls) ho).2 (Nat.not_lt_zero _)) (DAGExt.refl st)
  | .app f u, σ, hz, haNo, hσNo, hσCase, st, hzCap, hbcCap, haTy, hσTy =>
      have hzF : z < base ∨ base + binderCount f ≤ z := by simp only [binderCount] at hz; rcases hz with hz | hz <;> [left; right] <;> omega
      have hzU : z < base ∨ base + binderCount u ≤ z := by simp only [binderCount] at hz; rcases hz with hz | hz <;> [left; right] <;> omega
      have hbcF : base + binderCount f ≤ st.cap + 1 := by simp only [binderCount] at hbcCap; omega
      have hbcU : base + binderCount u ≤ st.cap + 1 := by simp only [binderCount] at hbcCap; omega
      have haNoF : NoVarsIn base (base + binderCount f) a' :=
        noVarsIn_mono (Nat.le_refl _) (by simp only [binderCount]; omega) haNo
      have haNoU : NoVarsIn base (base + binderCount u) a' :=
        noVarsIn_mono (Nat.le_refl _) (by simp only [binderCount]; omega) haNo
      have hσNoF : ∀ i, NoVarsIn base (base + binderCount f) (σ i) :=
        fun i => noVarsIn_mono (Nat.le_refl _) (by simp only [binderCount]; omega) (hσNo i)
      have hσNoU : ∀ i, NoVarsIn base (base + binderCount u) (σ i) :=
        fun i => noVarsIn_mono (Nat.le_refl _) (by simp only [binderCount]; omega) (hσNo i)
      match emitSubstEncHCore z base a' hzPos hbase hnza f hzF haNoF hσNoF hσCase st hzCap hbcF haTy hσTy with
      | .fresh st1 fVal hfVal hnf hext1 =>
          have hle1 := hext1.cap_le
          match emitSubstEncHCore z base a' hzPos hbase hnza u hzU haNoU hσNoU hσCase st1
              (Nat.le_trans hzCap hle1) (by omega)
              (hasType_pubCtx_mono hle1 haTy) (fun i => hasType_pubCtx_mono hle1 (hσTy i)) with
          | .fresh st2 uVal huVal hnu hext2 =>
              .fresh st2 (mkApp fVal uVal) (by simp only [encH, hfVal, huVal])
                (fun ho => by
                  simp only [encH] at ho
                  cases ho with
                  | function h1 => cases h1 with
                    | function h2 => cases h2
                    | argument h2 => exact hnf h2
                  | argument h1 => exact hnu h1)
                (hext1.trans hext2)
          | .changed st2 uVal uRes idU huVal huRes hltU hcU hext2 =>
              have hle2 := Nat.le_trans hle1 hext2.cap_le
              have hzCap2 : z ≤ st2.cap := Nat.le_trans hzCap hle2
              have hbcCap2 : base + max (binderCount f) (binderCount u) ≤ st2.cap + 1 := by
                simp only [binderCount] at hbcCap; omega
              let ⟨st3, idF, hltF, hcF, hext3⟩ :=
                emitSubstFreshDAG (eB := fVal) st2 hzPos hzCap2 hnza (hfVal ▸ hnf)
                  (hasType_pubCtx_mono hle2 haTy)
                  (hfVal ▸ encH_hasType hbase (by omega) (fun i => hasType_pubCtx_mono hle2 (hσTy i)))
              have hle3 := Nat.le_trans hle2 hext3.cap_le
              have hzCap3 : z ≤ st3.cap := Nat.le_trans hzCap hle3
              have hbcCap3 : base + max (binderCount f) (binderCount u) ≤ st3.cap + 1 := by omega
              have hfNode : NodeAt st3 idF (mkSubst (.var z) a' (encH σ base f) (substPreterm z a' (encH σ base f))) := by
                refine ⟨hltF, ?_⟩; rw [hcF, hfVal]
              let ⟨st4, idA, hltA, hcA, hext4⟩ :=
                emitSubstEncHAppStep st3 hzPos hbase hzF hzU hzCap3 hbcCap3 hnza
                  (hasType_pubCtx_mono hle3 haTy) (fun i => hasType_pubCtx_mono hle3 (hσTy i)) hσCase
                  fVal fVal uVal uRes hfVal (by rw [hfVal, substPreterm_of_not_occurs hnf]) huVal (huVal ▸ huRes)
                  idF hfNode idU (NodeAt.preserve ⟨hltU, hcU⟩ hext3)
              .changed st4 (mkApp fVal uVal) (mkApp fVal uRes) idA
                (by simp only [encH, hfVal, huVal])
                (by simp only [encH, substPreterm_mkApp, hfVal, huRes, substPreterm_of_not_occurs hnf])
                hltA hcA (hext1.trans (hext2.trans (hext3.trans hext4)))
      | .changed st1 fVal fRes idF hfVal hfRes hltF hcF hext1 =>
          have hle1 := hext1.cap_le
          match emitSubstEncHCore z base a' hzPos hbase hnza u hzU haNoU hσNoU hσCase st1
              (Nat.le_trans hzCap hle1) (by omega)
              (hasType_pubCtx_mono hle1 haTy) (fun i => hasType_pubCtx_mono hle1 (hσTy i)) with
          | .fresh st2 uVal huVal hnu hext2 =>
              have hle2 := Nat.le_trans hle1 hext2.cap_le
              have hzCap2 : z ≤ st2.cap := Nat.le_trans hzCap hle2
              have hbcCap2 : base + max (binderCount f) (binderCount u) ≤ st2.cap + 1 := by
                simp only [binderCount] at hbcCap; omega
              let ⟨st3, idU, hltU, hcU, hext3⟩ :=
                emitSubstFreshDAG (eB := uVal) st2 hzPos hzCap2 hnza (huVal ▸ hnu)
                  (hasType_pubCtx_mono hle2 haTy)
                  (huVal ▸ encH_hasType hbase (by omega) (fun i => hasType_pubCtx_mono hle2 (hσTy i)))
              have hle3 := Nat.le_trans hle2 hext3.cap_le
              have hzCap3 : z ≤ st3.cap := Nat.le_trans hzCap hle3
              have hbcCap3 : base + max (binderCount f) (binderCount u) ≤ st3.cap + 1 := by omega
              have huNode : NodeAt st3 idU (mkSubst (.var z) a' (encH σ base u) (substPreterm z a' (encH σ base u))) := by
                refine ⟨hltU, ?_⟩; rw [hcU, huVal]
              let ⟨st4, idA, hltA, hcA, hext4⟩ :=
                emitSubstEncHAppStep st3 hzPos hbase hzF hzU hzCap3 hbcCap3 hnza
                  (hasType_pubCtx_mono hle3 haTy) (fun i => hasType_pubCtx_mono hle3 (hσTy i)) hσCase
                  fVal fRes uVal uVal hfVal (hfVal ▸ hfRes) huVal (by rw [huVal]; exact (substPreterm_of_not_occurs hnu).symm)
                  idF (NodeAt.preserve ⟨hltF, hcF⟩ (hext2.trans hext3)) idU huNode
              .changed st4 (mkApp fVal uVal) (mkApp fRes uVal) idA
                (by simp only [encH, hfVal, huVal])
                (by simp only [encH, substPreterm_mkApp, hfRes, huVal, substPreterm_of_not_occurs hnu])
                hltA hcA (hext1.trans (hext2.trans (hext3.trans hext4)))
          | .changed st2 uVal uRes idU huVal huRes hltU hcU hext2 =>
              have hle2 := Nat.le_trans hle1 hext2.cap_le
              have hzCap2 : z ≤ st2.cap := Nat.le_trans hzCap hle2
              have hbcCap2 : base + max (binderCount f) (binderCount u) ≤ st2.cap + 1 := by
                simp only [binderCount] at hbcCap; omega
              let ⟨st3, idA, hltA, hcA, hext3⟩ :=
                emitSubstEncHAppStep st2 hzPos hbase hzF hzU hzCap2 hbcCap2 hnza
                  (hasType_pubCtx_mono hle2 haTy) (fun i => hasType_pubCtx_mono hle2 (hσTy i)) hσCase
                  fVal fRes uVal uRes hfVal (hfVal ▸ hfRes) huVal (huVal ▸ huRes)
                  idF (NodeAt.preserve ⟨hltF, hcF⟩ hext2) idU ⟨hltU, hcU⟩
              .changed st3 (mkApp fVal uVal) (mkApp fRes uRes) idA
                (by simp only [encH, hfVal, huVal])
                (by simp only [encH, substPreterm_mkApp, hfRes, huRes])
                hltA hcA (hext1.trans (hext2.trans hext3))
  | .lam A b, σ, hz, haNo, hσNo, hσCase, st, hzCap, hbcCap, haTy, hσTy =>
      let y := base + max (binderCount A) (binderCount b)
      have hne : y ≠ z := by simp only [binderCount] at hz; rcases hz with hz | hz <;> omega
      have hzA : z < base ∨ base + binderCount A ≤ z := by simp only [binderCount] at hz; rcases hz with hz | hz <;> [left; right] <;> omega
      have hzB : z < base ∨ base + binderCount b ≤ z := by simp only [binderCount] at hz; rcases hz with hz | hz <;> [left; right] <;> omega
      have hbcA : base + binderCount A ≤ st.cap + 1 := by simp only [binderCount] at hbcCap; omega
      have hbcB : base + binderCount b ≤ st.cap + 1 := by simp only [binderCount] at hbcCap; omega
      have haNoA : NoVarsIn base (base + binderCount A) a' :=
        noVarsIn_mono (Nat.le_refl _) (by simp only [binderCount]; omega) haNo
      have haNoB : NoVarsIn base (base + binderCount b) a' :=
        noVarsIn_mono (Nat.le_refl _) (by simp only [binderCount]; omega) haNo
      have hσNoA : ∀ i, NoVarsIn base (base + binderCount A) (σ i) :=
        fun i => noVarsIn_mono (Nat.le_refl _) (by simp only [binderCount]; omega) (hσNo i)
      have hσNoB : ∀ i, NoVarsIn base (base + binderCount b) (LeanLogic.bind (.var y) σ i) := by
        rintro (_ | j)
        · intro v hv; cases hv; exact .inr (by omega)
        · exact noVarsIn_mono (Nat.le_refl _) (by simp only [binderCount]; omega) (hσNo j)
      have hσTyB : ∀ i, LHasType (pubCtx st.cap) (LeanLogic.bind (.var y) σ i) exprSortIdx := by
        rintro (_ | j)
        · exact .var (pubCtx_bound (by omega) (by simp only [binderCount] at hbcCap; omega))
        · exact hσTy j
      have hσCaseB : ∀ i, LeanLogic.bind (.var y) σ i = .var z ∨ ¬ Preterm.Occurs z (LeanLogic.bind (.var y) σ i) := by
        rintro (_ | j)
        · exact .inr (not_occurs_var_of_ne hne.symm)
        · exact hσCase j
      match emitSubstEncHCore z base a' hzPos hbase hnza A hzA haNoA hσNoA hσCase st hzCap hbcA haTy hσTy with
      | .fresh st1 AVal hAVal hnA hext1 =>
          have hle1 := hext1.cap_le
          match emitSubstEncHCore z base a' hzPos hbase hnza b hzB haNoB hσNoB hσCaseB st1
              (Nat.le_trans hzCap hle1) (by omega)
              (hasType_pubCtx_mono hle1 haTy) (fun i => hasType_pubCtx_mono hle1 (hσTyB i)) with
          | .fresh st2 bVal hbVal hnb hext2 =>
              .fresh st2 (mkLam (.var y) AVal bVal) (by simp only [encH, y, hAVal, hbVal])
                (fun ho => by
                  simp only [encH] at ho
                  cases ho with
                  | function h1 => cases h1 with
                    | function h2 => cases h2 with
                      | function h3 => cases h3
                      | argument h3 => cases h3; exact hne rfl
                    | argument h2 => exact hnA h2
                  | argument h1 => exact hnb h1)
                (hext1.trans hext2)
          | .changed st2 bVal bRes idB hbVal hbRes hltB hcB hext2 =>
              have hle2 := Nat.le_trans hle1 hext2.cap_le
              have hzCap2 : z ≤ st2.cap := Nat.le_trans hzCap hle2
              have hbcCap2 : base + (1 + max (binderCount A) (binderCount b)) ≤ st2.cap + 1 := by
                simp only [binderCount] at hbcCap; omega
              let ⟨st3, idA, hltA, hcA, hext3⟩ :=
                emitSubstFreshDAG (eB := AVal) st2 hzPos hzCap2 hnza (hAVal ▸ hnA)
                  (hasType_pubCtx_mono hle2 haTy)
                  (hAVal ▸ encH_hasType hbase (by omega) (fun i => hasType_pubCtx_mono hle2 (hσTy i)))
              have hle3 := Nat.le_trans hle2 hext3.cap_le
              have hzCap3 : z ≤ st3.cap := Nat.le_trans hzCap hle3
              have hbcCap3 : base + (1 + max (binderCount A) (binderCount b)) ≤ st3.cap + 1 := by
                have := hext3.cap_le; omega
              have hANode : NodeAt st3 idA (mkSubst (.var z) a' (encH σ base A) (substPreterm z a' (encH σ base A))) := by
                refine ⟨hltA, ?_⟩; rw [hcA, hAVal]
              let ⟨st4, idL, hltL, hcL, hext4⟩ :=
                emitSubstEncHBinderStep st3 false hzPos hbase hz hzCap3 hbcCap3 hnza haNo hσNo
                  (hasType_pubCtx_mono hle3 haTy) (fun i => hasType_pubCtx_mono hle3 (hσTy i)) hσCase
                  AVal AVal bVal bRes hAVal (by rw [hAVal]; exact (substPreterm_of_not_occurs hnA).symm) hbVal (hbVal ▸ hbRes)
                  idA hANode idB (NodeAt.preserve ⟨hltB, hcB⟩ hext3)
              .changed st4 (mkLam (.var y) AVal bVal) (mkLam (.var y) AVal bRes) idL
                (by simp only [encH, y, hAVal, hbVal])
                (by simp only [encH, y]; rw [substPreterm_mkLam hne, hAVal, hbRes, substPreterm_of_not_occurs hnA])
                hltL hcL (hext1.trans (hext2.trans (hext3.trans hext4)))
      | .changed st1 AVal ARes idA hAVal hARes hltA hcA hext1 =>
          have hle1 := hext1.cap_le
          match emitSubstEncHCore z base a' hzPos hbase hnza b hzB haNoB hσNoB hσCaseB st1
              (Nat.le_trans hzCap hle1) (by omega)
              (hasType_pubCtx_mono hle1 haTy) (fun i => hasType_pubCtx_mono hle1 (hσTyB i)) with
          | .fresh st2 bVal hbVal hnb hext2 =>
              have hle2 := Nat.le_trans hle1 hext2.cap_le
              have hzCap2 : z ≤ st2.cap := Nat.le_trans hzCap hle2
              have hbcCap2 : base + (1 + max (binderCount A) (binderCount b)) ≤ st2.cap + 1 := by
                simp only [binderCount] at hbcCap; omega
              let ⟨st3, idB, hltB, hcB, hext3⟩ :=
                emitSubstFreshDAG (eB := bVal) st2 hzPos hzCap2 hnza (hbVal ▸ hnb)
                  (hasType_pubCtx_mono hle2 haTy)
                  (hbVal ▸ encH_hasType hbase (by omega) (fun i => hasType_pubCtx_mono hle2 (hσTyB i)))
              have hle3 := Nat.le_trans hle2 hext3.cap_le
              have hzCap3 : z ≤ st3.cap := Nat.le_trans hzCap hle3
              have hbcCap3 : base + (1 + max (binderCount A) (binderCount b)) ≤ st3.cap + 1 := by
                have := hext3.cap_le; omega
              have hbNode : NodeAt st3 idB (mkSubst (.var z) a' (encH (LeanLogic.bind (.var y) σ) base b)
                  (substPreterm z a' (encH (LeanLogic.bind (.var y) σ) base b))) := by
                refine ⟨hltB, ?_⟩; rw [hcB, hbVal]
              let ⟨st4, idL, hltL, hcL, hext4⟩ :=
                emitSubstEncHBinderStep st3 false hzPos hbase hz hzCap3 hbcCap3 hnza haNo hσNo
                  (hasType_pubCtx_mono hle3 haTy) (fun i => hasType_pubCtx_mono hle3 (hσTy i)) hσCase
                  AVal ARes bVal bVal hAVal (hAVal ▸ hARes) hbVal (by rw [hbVal]; exact (substPreterm_of_not_occurs hnb).symm)
                  idA (NodeAt.preserve ⟨hltA, hcA⟩ (hext2.trans hext3)) idB hbNode
              .changed st4 (mkLam (.var y) AVal bVal) (mkLam (.var y) ARes bVal) idL
                (by simp only [encH, y, hAVal, hbVal])
                (by simp only [encH, y]; rw [substPreterm_mkLam hne, hARes, hbVal, substPreterm_of_not_occurs hnb])
                hltL hcL (hext1.trans (hext2.trans (hext3.trans hext4)))
          | .changed st2 bVal bRes idB hbVal hbRes hltB hcB hext2 =>
              have hle2 := Nat.le_trans hle1 hext2.cap_le
              have hzCap2 : z ≤ st2.cap := Nat.le_trans hzCap hle2
              have hbcCap2 : base + (1 + max (binderCount A) (binderCount b)) ≤ st2.cap + 1 := by
                simp only [binderCount] at hbcCap; omega
              let ⟨st3, idL, hltL, hcL, hext3⟩ :=
                emitSubstEncHBinderStep st2 false hzPos hbase hz hzCap2 hbcCap2 hnza haNo hσNo
                  (hasType_pubCtx_mono hle2 haTy) (fun i => hasType_pubCtx_mono hle2 (hσTy i)) hσCase
                  AVal ARes bVal bRes hAVal (hAVal ▸ hARes) hbVal (hbVal ▸ hbRes)
                  idA (NodeAt.preserve ⟨hltA, hcA⟩ hext2) idB ⟨hltB, hcB⟩
              .changed st3 (mkLam (.var y) AVal bVal) (mkLam (.var y) ARes bRes) idL
                (by simp only [encH, y, hAVal, hbVal])
                (by simp only [encH, y]; rw [substPreterm_mkLam hne, hARes, hbRes])
                hltL hcL (hext1.trans (hext2.trans hext3))
  | .forallE A b, σ, hz, haNo, hσNo, hσCase, st, hzCap, hbcCap, haTy, hσTy =>
      let y := base + max (binderCount A) (binderCount b)
      have hne : y ≠ z := by simp only [binderCount] at hz; rcases hz with hz | hz <;> omega
      have hzA : z < base ∨ base + binderCount A ≤ z := by simp only [binderCount] at hz; rcases hz with hz | hz <;> [left; right] <;> omega
      have hzB : z < base ∨ base + binderCount b ≤ z := by simp only [binderCount] at hz; rcases hz with hz | hz <;> [left; right] <;> omega
      have hbcA : base + binderCount A ≤ st.cap + 1 := by simp only [binderCount] at hbcCap; omega
      have hbcB : base + binderCount b ≤ st.cap + 1 := by simp only [binderCount] at hbcCap; omega
      have haNoA : NoVarsIn base (base + binderCount A) a' :=
        noVarsIn_mono (Nat.le_refl _) (by simp only [binderCount]; omega) haNo
      have haNoB : NoVarsIn base (base + binderCount b) a' :=
        noVarsIn_mono (Nat.le_refl _) (by simp only [binderCount]; omega) haNo
      have hσNoA : ∀ i, NoVarsIn base (base + binderCount A) (σ i) :=
        fun i => noVarsIn_mono (Nat.le_refl _) (by simp only [binderCount]; omega) (hσNo i)
      have hσNoB : ∀ i, NoVarsIn base (base + binderCount b) (LeanLogic.bind (.var y) σ i) := by
        rintro (_ | j)
        · intro v hv; cases hv; exact .inr (by omega)
        · exact noVarsIn_mono (Nat.le_refl _) (by simp only [binderCount]; omega) (hσNo j)
      have hσTyB : ∀ i, LHasType (pubCtx st.cap) (LeanLogic.bind (.var y) σ i) exprSortIdx := by
        rintro (_ | j)
        · exact .var (pubCtx_bound (by omega) (by simp only [binderCount] at hbcCap; omega))
        · exact hσTy j
      have hσCaseB : ∀ i, LeanLogic.bind (.var y) σ i = .var z ∨ ¬ Preterm.Occurs z (LeanLogic.bind (.var y) σ i) := by
        rintro (_ | j)
        · exact .inr (not_occurs_var_of_ne hne.symm)
        · exact hσCase j
      match emitSubstEncHCore z base a' hzPos hbase hnza A hzA haNoA hσNoA hσCase st hzCap hbcA haTy hσTy with
      | .fresh st1 AVal hAVal hnA hext1 =>
          have hle1 := hext1.cap_le
          match emitSubstEncHCore z base a' hzPos hbase hnza b hzB haNoB hσNoB hσCaseB st1
              (Nat.le_trans hzCap hle1) (by omega)
              (hasType_pubCtx_mono hle1 haTy) (fun i => hasType_pubCtx_mono hle1 (hσTyB i)) with
          | .fresh st2 bVal hbVal hnb hext2 =>
              .fresh st2 (mkPi (.var y) AVal bVal) (by simp only [encH, y, hAVal, hbVal])
                (fun ho => by
                  simp only [encH] at ho
                  cases ho with
                  | function h1 => cases h1 with
                    | function h2 => cases h2 with
                      | function h3 => cases h3
                      | argument h3 => cases h3; exact hne rfl
                    | argument h2 => exact hnA h2
                  | argument h1 => exact hnb h1)
                (hext1.trans hext2)
          | .changed st2 bVal bRes idB hbVal hbRes hltB hcB hext2 =>
              have hle2 := Nat.le_trans hle1 hext2.cap_le
              have hzCap2 : z ≤ st2.cap := Nat.le_trans hzCap hle2
              have hbcCap2 : base + (1 + max (binderCount A) (binderCount b)) ≤ st2.cap + 1 := by
                simp only [binderCount] at hbcCap; omega
              let ⟨st3, idA, hltA, hcA, hext3⟩ :=
                emitSubstFreshDAG (eB := AVal) st2 hzPos hzCap2 hnza (hAVal ▸ hnA)
                  (hasType_pubCtx_mono hle2 haTy)
                  (hAVal ▸ encH_hasType hbase (by omega) (fun i => hasType_pubCtx_mono hle2 (hσTy i)))
              have hle3 := Nat.le_trans hle2 hext3.cap_le
              have hzCap3 : z ≤ st3.cap := Nat.le_trans hzCap hle3
              have hbcCap3 : base + (1 + max (binderCount A) (binderCount b)) ≤ st3.cap + 1 := by
                have := hext3.cap_le; omega
              have hANode : NodeAt st3 idA (mkSubst (.var z) a' (encH σ base A) (substPreterm z a' (encH σ base A))) := by
                refine ⟨hltA, ?_⟩; rw [hcA, hAVal]
              let ⟨st4, idL, hltL, hcL, hext4⟩ :=
                emitSubstEncHBinderStep st3 true hzPos hbase hz hzCap3 hbcCap3 hnza haNo hσNo
                  (hasType_pubCtx_mono hle3 haTy) (fun i => hasType_pubCtx_mono hle3 (hσTy i)) hσCase
                  AVal AVal bVal bRes hAVal (by rw [hAVal]; exact (substPreterm_of_not_occurs hnA).symm) hbVal (hbVal ▸ hbRes)
                  idA hANode idB (NodeAt.preserve ⟨hltB, hcB⟩ hext3)
              .changed st4 (mkPi (.var y) AVal bVal) (mkPi (.var y) AVal bRes) idL
                (by simp only [encH, y, hAVal, hbVal])
                (by simp only [encH, y]; rw [substPreterm_mkPi hne, hAVal, hbRes, substPreterm_of_not_occurs hnA])
                hltL hcL (hext1.trans (hext2.trans (hext3.trans hext4)))
      | .changed st1 AVal ARes idA hAVal hARes hltA hcA hext1 =>
          have hle1 := hext1.cap_le
          match emitSubstEncHCore z base a' hzPos hbase hnza b hzB haNoB hσNoB hσCaseB st1
              (Nat.le_trans hzCap hle1) (by omega)
              (hasType_pubCtx_mono hle1 haTy) (fun i => hasType_pubCtx_mono hle1 (hσTyB i)) with
          | .fresh st2 bVal hbVal hnb hext2 =>
              have hle2 := Nat.le_trans hle1 hext2.cap_le
              have hzCap2 : z ≤ st2.cap := Nat.le_trans hzCap hle2
              have hbcCap2 : base + (1 + max (binderCount A) (binderCount b)) ≤ st2.cap + 1 := by
                simp only [binderCount] at hbcCap; omega
              let ⟨st3, idB, hltB, hcB, hext3⟩ :=
                emitSubstFreshDAG (eB := bVal) st2 hzPos hzCap2 hnza (hbVal ▸ hnb)
                  (hasType_pubCtx_mono hle2 haTy)
                  (hbVal ▸ encH_hasType hbase (by omega) (fun i => hasType_pubCtx_mono hle2 (hσTyB i)))
              have hle3 := Nat.le_trans hle2 hext3.cap_le
              have hzCap3 : z ≤ st3.cap := Nat.le_trans hzCap hle3
              have hbcCap3 : base + (1 + max (binderCount A) (binderCount b)) ≤ st3.cap + 1 := by
                have := hext3.cap_le; omega
              have hbNode : NodeAt st3 idB (mkSubst (.var z) a' (encH (LeanLogic.bind (.var y) σ) base b)
                  (substPreterm z a' (encH (LeanLogic.bind (.var y) σ) base b))) := by
                refine ⟨hltB, ?_⟩; rw [hcB, hbVal]
              let ⟨st4, idL, hltL, hcL, hext4⟩ :=
                emitSubstEncHBinderStep st3 true hzPos hbase hz hzCap3 hbcCap3 hnza haNo hσNo
                  (hasType_pubCtx_mono hle3 haTy) (fun i => hasType_pubCtx_mono hle3 (hσTy i)) hσCase
                  AVal ARes bVal bVal hAVal (hAVal ▸ hARes) hbVal (by rw [hbVal]; exact (substPreterm_of_not_occurs hnb).symm)
                  idA (NodeAt.preserve ⟨hltA, hcA⟩ (hext2.trans hext3)) idB hbNode
              .changed st4 (mkPi (.var y) AVal bVal) (mkPi (.var y) ARes bVal) idL
                (by simp only [encH, y, hAVal, hbVal])
                (by simp only [encH, y]; rw [substPreterm_mkPi hne, hARes, hbVal, substPreterm_of_not_occurs hnb])
                hltL hcL (hext1.trans (hext2.trans (hext3.trans hext4)))
          | .changed st2 bVal bRes idB hbVal hbRes hltB hcB hext2 =>
              have hle2 := Nat.le_trans hle1 hext2.cap_le
              have hzCap2 : z ≤ st2.cap := Nat.le_trans hzCap hle2
              have hbcCap2 : base + (1 + max (binderCount A) (binderCount b)) ≤ st2.cap + 1 := by
                simp only [binderCount] at hbcCap; omega
              let ⟨st3, idL, hltL, hcL, hext3⟩ :=
                emitSubstEncHBinderStep st2 true hzPos hbase hz hzCap2 hbcCap2 hnza haNo hσNo
                  (hasType_pubCtx_mono hle2 haTy) (fun i => hasType_pubCtx_mono hle2 (hσTy i)) hσCase
                  AVal ARes bVal bRes hAVal (hAVal ▸ hARes) hbVal (hbVal ▸ hbRes)
                  idA (NodeAt.preserve ⟨hltA, hcA⟩ hext2) idB ⟨hltB, hcB⟩
              .changed st3 (mkPi (.var y) AVal bVal) (mkPi (.var y) ARes bRes) idL
                (by simp only [encH, y, hAVal, hbVal])
                (by simp only [encH, y]; rw [substPreterm_mkPi hne, hARes, hbRes])
                hltL hcL (hext1.trans (hext2.trans hext3))

/-- Direct single-pass capture-free `subst` emission into `DAGState` on `encH σ base B`. -/
def emitSubstEncH {hs : List Preterm} (z base : Nat) (a' : Preterm)
    (hzPos : 1 ≤ z) (hbase : 1 ≤ base) (hnza : ¬ Preterm.Occurs z a')
    (B : VExpr) {σ : Nat → Term}
    (hz : z < base ∨ base + binderCount B ≤ z)
    (haNo : NoVarsIn base (base + binderCount B) a')
    (hσNo : ∀ i, NoVarsIn base (base + binderCount B) (σ i))
    (hσCase : ∀ i, σ i = .var z ∨ ¬ Preterm.Occurs z (σ i))
    (st : DAGState hs) (hzCap : z ≤ st.cap) (hbcCap : base + binderCount B ≤ st.cap + 1)
    (haTy : LHasType (pubCtx st.cap) a' exprSortIdx)
    (hσTy : ∀ i, LHasType (pubCtx st.cap) (σ i) exprSortIdx) :
    DAGRes hs st (mkSubst (.var z) a' (encH σ base B) (substPreterm z a' (encH σ base B))) :=
  match emitSubstEncHCore z base a' hzPos hbase hnza B hz haNo hσNo hσCase st hzCap hbcCap haTy hσTy with
  | .fresh st1 val hval hno hext1 =>
      have hle1 := hext1.cap_le
      have hzCap1 : z ≤ st1.cap := Nat.le_trans hzCap hle1
      have hbcCap1 : base + binderCount B ≤ st1.cap + 1 := by omega
      let ⟨st2, idF, hltF, hcF, hext2⟩ :=
        emitSubstFreshDAG (eB := val) st1 hzPos hzCap1 hnza (hval ▸ hno)
          (hasType_pubCtx_mono hle1 haTy)
          (hval ▸ encH_hasType hbase hbcCap1 (fun i => hasType_pubCtx_mono hle1 (hσTy i)))
      DAGRes.mk st2 idF hltF (by rw [hcF, hval]) (hext1.trans hext2)
  | .changed st1 _ _ id _ _ hlt hc hext => DAGRes.mk st1 id hlt hc hext

/-! ## Section 3: Unified `ScopeCtx` and Direct Scope Lookup Emission -/

/-- Pushed scope variable list for `ScopeEncoding.scopeApart H Γ`:
`[H + Γ.length, H + Γ.length - 1, ..., H + 1]` (head = innermost `bvar 0`). -/
def xsOf (H : Nat) : List VExpr → List Nat
  | [] => []
  | _ :: Γ => (H + Γ.length + 1) :: xsOf H Γ

theorem xsOf_length (H : Nat) (Γ : List VExpr) : (xsOf H Γ).length = Γ.length := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => simp [xsOf, ih]

theorem xsOf_getElem (H : Nat) (Γ : List VExpr) (i : Nat) (hi : i < Γ.length) :
    (xsOf H Γ)[i]'(by rw [xsOf_length]; exact hi) = H + Γ.length - i := by
  induction Γ generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons _ Γ ih =>
      cases i with
      | zero => simp [xsOf]
      | succ j =>
          simp only [xsOf, List.getElem_cons_succ, List.length_cons]
          rw [ih j (Nat.lt_of_succ_lt_succ hi)]
          omega

theorem xsOf_bounds (H : Nat) (Γ : List VExpr) :
    ∀ v ∈ xsOf H Γ, 1 ≤ v ∧ v ≤ H + Γ.length := by
  induction Γ with
  | nil => intro _ hv; cases hv
  | cons _ Γ ih =>
      intro v hv
      simp only [xsOf, List.mem_cons] at hv
      rcases hv with rfl | htl
      · simp
      · have h := ih v htl; simp; omega

theorem scopeSubst_xsOf_eq_scopeVarSubst (H : Nat) (Γ : List VExpr) (i : Nat) (hi : i < Γ.length) :
    scopeSubst (xsOf H Γ) i = scopeVarSubst H Γ.length i := by
  have hi' : i < (xsOf H Γ).length := by rw [xsOf_length]; exact hi
  rw [scopeSubst, List.getElem?_eq_getElem hi', xsOf_getElem H Γ i hi, scopeVarSubst]

/-- Variable range predicate for `scopeApartAux H next Γ` and every type stored inside it:
all variables lie in `[1, H + len] ∪ [next, bound)`, leaving `(H + len, next)` strictly empty. -/
def ScopeApartRange (H len next bound : Nat) (e : Preterm) : Prop :=
  ∀ w, Preterm.Occurs w e → (1 ≤ w ∧ w ≤ H + len) ∨ (next ≤ w ∧ w < bound)

theorem scopeApartRange_mono {H len₁ len₂ next bound₁ bound₂ : Nat} {e : Preterm}
    (hlen : len₁ ≤ len₂) (hb : bound₁ ≤ bound₂)
    (h : ScopeApartRange H len₁ next bound₁ e) :
    ScopeApartRange H len₂ next bound₂ e := fun w hw => by
  rcases h w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, by omega⟩
  · exact .inr ⟨h1, by omega⟩

theorem scopeApartRange_allVarsIn {H len next bound : Nat} {e : Preterm}
    (hpos : 1 ≤ next) (hle : H + len + 1 ≤ bound)
    (h : ScopeApartRange H len next bound e) : AllVarsIn 1 bound e := by
  induction e with
  | var v =>
      rcases h v .var with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by omega⟩
      · exact ⟨by omega, h2⟩
  | term _ => trivial
  | app f a ihf iha =>
      exact ⟨ihf (fun w hw => h w (.function hw)), iha (fun w hw => h w (.argument hw))⟩

theorem scopeApartRange_not_occurs_gap {H len next bound v : Nat} {e : Preterm}
    (hlo : H + len < v) (hhi : v < next)
    (h : ScopeApartRange H len next bound e) : ¬ Preterm.Occurs v e := fun ho => by
  rcases h v ho with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega

theorem apartTerm_scopeApartRange {H next m : Nat} {e : VExpr}
    (hcl : e.ClosedN m) (hnext : H + m + 1 ≤ next) :
    ScopeApartRange H m next (next + binderCount e) (apartTerm (scopeVarSubst H m) next e).1 := by
  have hgen : ∀ (e : VExpr) (m next : Nat) (σ : Nat → Term),
      e.ClosedN m → H + m + 1 ≤ next →
      (∀ i < m, ScopeApartRange H m next next (σ i)) →
      ScopeApartRange H m next (next + binderCount e) (apartTerm σ next e).1 := by
    intro e
    induction e with
    | bvar i =>
        intro m next σ hcl _ hσ w hw
        simp only [apartTerm, binderCount] at hw ⊢
        exact hσ i hcl w hw
    | sort l =>
        intro m next σ _ _ _ w hw
        have h0 : AllVarsIn 0 0 (apartTerm σ next (.sort l)).1 :=
          allVarsIn_op (lo := 0) (hi := 0) (fun t ht => by simp at ht; subst ht; exact allVarsIn_level 0 0 l)
        exact absurd (allVarsIn_bounds h0 hw).2 (Nat.not_lt_zero _)
    | const c ls =>
        intro m next σ _ _ _ w hw
        have h0 : AllVarsIn 0 0 (apartTerm σ next (.const c ls)).1 :=
          allVarsIn_op (lo := 0) (hi := 0) (fun t ht => by
            simp at ht; rcases ht with rfl | rfl
            · exact allVarsIn_encodeName 0 0 c
            · exact allVarsIn_levels 0 0 ls)
        exact absurd (allVarsIn_bounds h0 hw).2 (Nat.not_lt_zero _)
    | app f u ihf ihu =>
        intro m next σ hcl hnext hσ w hw
        simp only [VExpr.ClosedN] at hcl
        rw [apartTerm_app_eq] at hw
        simp only [mkApp] at hw
        cases hw with
        | function hw1 =>
            cases hw1 with
            | function hw2 => cases hw2
            | argument hwf =>
                exact scopeApartRange_mono (Nat.le_refl m) (by simp only [binderCount]; omega)
                  (ihf m next σ hcl.1 hnext hσ) w hwf
        | argument hwu =>
            exact scopeApartRange_mono (Nat.le_refl m) (by simp only [binderCount]; omega)
              (ihu m next σ hcl.2 hnext hσ) w hwu
    | lam A b ihA ihb =>
        intro m next σ hcl hnext hσ w hw
        simp only [VExpr.ClosedN] at hcl
        rw [apartTerm_lam_eq] at hw
        simp only [mkLam] at hw
        have hσA : ∀ i < m, ScopeApartRange H m (next + 1) (next + 1) (σ i) := by
          intro i hi v hv
          rcases hσ i hi v hv with h1 | ⟨h1, h2⟩
          · exact .inl h1
          · omega
        cases hw with
        | function hw1 =>
            cases hw1 with
            | function hw2 =>
                cases hw2 with
                | function hw3 => cases hw3
                | argument hwv =>
                    cases hwv
                    right; simp only [binderCount]; omega
            | argument hwA =>
                rcases ihA m (next + 1) σ hcl.1 (by omega) hσA w hwA with h1 | ⟨h1, h2⟩
                · exact .inl h1
                · right; simp only [binderCount]; omega
        | argument hwb =>
            have hgenB : ScopeApartRange H m next (next + 1 + binderCount b)
                (apartTerm (LeanLogic.bind (.var next) σ) (next + 1) b).1 := by
              have hAll : ∀ (b : VExpr) (m' next' : Nat) (σ' : Nat → Term),
                  b.ClosedN m' → next < next' →
                  (∀ i < m', ScopeApartRange H m next next' (σ' i)) →
                  ScopeApartRange H m next (next' + binderCount b) (apartTerm σ' next' b).1 := by
                intro b'
                induction b' with
                | bvar i =>
                    intro m' next' σ' hcl' _ hσ' u hu
                    simp only [apartTerm, binderCount] at hu ⊢
                    exact hσ' i hcl' u hu
                | sort l =>
                    intro m' next' σ' _ _ _ u hu
                    have h0 : AllVarsIn 0 0 (apartTerm σ' next' (.sort l)).1 :=
                      allVarsIn_op (lo := 0) (hi := 0) (fun t ht => by simp at ht; subst ht; exact allVarsIn_level 0 0 l)
                    exact absurd (allVarsIn_bounds h0 hu).2 (Nat.not_lt_zero _)
                | const c ls =>
                    intro m' next' σ' _ _ _ u hu
                    have h0 : AllVarsIn 0 0 (apartTerm σ' next' (.const c ls)).1 :=
                      allVarsIn_op (lo := 0) (hi := 0) (fun t ht => by
                        simp at ht; rcases ht with rfl | rfl
                        · exact allVarsIn_encodeName 0 0 c
                        · exact allVarsIn_levels 0 0 ls)
                    exact absurd (allVarsIn_bounds h0 hu).2 (Nat.not_lt_zero _)
                | app f u ih1 ih2 =>
                    intro m' next' σ' hcl' hlt' hσ' v hv
                    simp only [VExpr.ClosedN] at hcl'
                    rw [apartTerm_app_eq] at hv
                    simp only [mkApp] at hv
                    cases hv with
                    | function hv1 =>
                        cases hv1 with
                        | function hv2 => cases hv2
                        | argument hvf =>
                            exact scopeApartRange_mono (Nat.le_refl m) (by simp only [binderCount]; omega)
                              (ih1 m' next' σ' hcl'.1 hlt' hσ') v hvf
                    | argument hvu =>
                        exact scopeApartRange_mono (Nat.le_refl m) (by simp only [binderCount]; omega)
                          (ih2 m' next' σ' hcl'.2 hlt' hσ') v hvu
                | lam A' b'' ih1 ih2 | forallE A' b'' ih1 ih2 =>
                    intro m' next' σ' hcl' hlt' hσ' v hv
                    simp only [VExpr.ClosedN] at hcl'
                    simp only [apartTerm, op, List.foldl_cons, List.foldl_nil] at hv
                    have hσ1 : ∀ i < m', ScopeApartRange H m next (next' + 1) (σ' i) :=
                      fun i hi => scopeApartRange_mono (Nat.le_refl m) (Nat.le_succ _) (hσ' i hi)
                    have hσ2 : ∀ i < m' + 1, ScopeApartRange H m next (next' + 1) (LeanLogic.bind (.var next') σ' i) := by
                      rintro (_ | j) hj
                      · intro u hu; cases hu; right; omega
                      · exact hσ1 j (Nat.lt_of_succ_lt_succ hj)
                    cases hv with
                    | function hv1 =>
                        cases hv1 with
                        | function hv2 =>
                            cases hv2 with
                            | function hv3 => cases hv3
                            | argument hvv => cases hvv; right; simp only [binderCount]; omega
                        | argument hvA =>
                            exact scopeApartRange_mono (Nat.le_refl m) (by simp only [binderCount]; omega)
                              (ih1 m' (next' + 1) σ' hcl'.1 (by omega) hσ1) v hvA
                    | argument hvb' =>
                        exact scopeApartRange_mono (Nat.le_refl m) (by simp only [binderCount]; omega)
                          (ih2 (m' + 1) (next' + 1) (LeanLogic.bind (.var next') σ') hcl'.2 (by omega) hσ2) v hvb'
              exact hAll b (m + 1) (next + 1) (LeanLogic.bind (.var next) σ) hcl.2 (Nat.lt_succ_self _) (by
                rintro (_ | j) hj
                · intro u hu; cases hu; right; omega
                · exact scopeApartRange_mono (Nat.le_refl m) (Nat.le_succ _) (hσ j (Nat.lt_of_succ_lt_succ hj)))
            exact scopeApartRange_mono (Nat.le_refl m) (by simp only [binderCount]; omega) hgenB w hwb
    | forallE A b ihA ihb =>
        intro m next σ hcl hnext hσ w hw
        simp only [VExpr.ClosedN] at hcl
        rw [apartTerm_pi_eq] at hw
        simp only [mkPi] at hw
        have hσA : ∀ i < m, ScopeApartRange H m (next + 1) (next + 1) (σ i) := by
          intro i hi v hv
          rcases hσ i hi v hv with h1 | ⟨h1, h2⟩
          · exact .inl h1
          · omega
        cases hw with
        | function hw1 =>
            cases hw1 with
            | function hw2 =>
                cases hw2 with
                | function hw3 => cases hw3
                | argument hwv =>
                    cases hwv
                    right; simp only [binderCount]; omega
            | argument hwA =>
                rcases ihA m (next + 1) σ hcl.1 (by omega) hσA w hwA with h1 | ⟨h1, h2⟩
                · exact .inl h1
                · right; simp only [binderCount]; omega
        | argument hwb =>
            have hgenB : ScopeApartRange H m next (next + 1 + binderCount b)
                (apartTerm (LeanLogic.bind (.var next) σ) (next + 1) b).1 := by
              have hAll : ∀ (b : VExpr) (m' next' : Nat) (σ' : Nat → Term),
                  b.ClosedN m' → next < next' →
                  (∀ i < m', ScopeApartRange H m next next' (σ' i)) →
                  ScopeApartRange H m next (next' + binderCount b) (apartTerm σ' next' b).1 := by
                intro b'
                induction b' with
                | bvar i =>
                    intro m' next' σ' hcl' _ hσ' u hu
                    simp only [apartTerm, binderCount] at hu ⊢
                    exact hσ' i hcl' u hu
                | sort l =>
                    intro m' next' σ' _ _ _ u hu
                    have h0 : AllVarsIn 0 0 (apartTerm σ' next' (.sort l)).1 :=
                      allVarsIn_op (lo := 0) (hi := 0) (fun t ht => by simp at ht; subst ht; exact allVarsIn_level 0 0 l)
                    exact absurd (allVarsIn_bounds h0 hu).2 (Nat.not_lt_zero _)
                | const c ls =>
                    intro m' next' σ' _ _ _ u hu
                    have h0 : AllVarsIn 0 0 (apartTerm σ' next' (.const c ls)).1 :=
                      allVarsIn_op (lo := 0) (hi := 0) (fun t ht => by
                        simp at ht; rcases ht with rfl | rfl
                        · exact allVarsIn_encodeName 0 0 c
                        · exact allVarsIn_levels 0 0 ls)
                    exact absurd (allVarsIn_bounds h0 hu).2 (Nat.not_lt_zero _)
                | app f u ih1 ih2 =>
                    intro m' next' σ' hcl' hlt' hσ' v hv
                    simp only [VExpr.ClosedN] at hcl'
                    rw [apartTerm_app_eq] at hv
                    simp only [mkApp] at hv
                    cases hv with
                    | function hv1 =>
                        cases hv1 with
                        | function hv2 => cases hv2
                        | argument hvf =>
                            exact scopeApartRange_mono (Nat.le_refl m) (by simp only [binderCount]; omega)
                              (ih1 m' next' σ' hcl'.1 hlt' hσ') v hvf
                    | argument hvu =>
                        exact scopeApartRange_mono (Nat.le_refl m) (by simp only [binderCount]; omega)
                          (ih2 m' next' σ' hcl'.2 hlt' hσ') v hvu
                | lam A' b'' ih1 ih2 | forallE A' b'' ih1 ih2 =>
                    intro m' next' σ' hcl' hlt' hσ' v hv
                    simp only [VExpr.ClosedN] at hcl'
                    simp only [apartTerm, op, List.foldl_cons, List.foldl_nil] at hv
                    have hσ1 : ∀ i < m', ScopeApartRange H m next (next' + 1) (σ' i) :=
                      fun i hi => scopeApartRange_mono (Nat.le_refl m) (Nat.le_succ _) (hσ' i hi)
                    have hσ2 : ∀ i < m' + 1, ScopeApartRange H m next (next' + 1) (LeanLogic.bind (.var next') σ' i) := by
                      rintro (_ | j) hj
                      · intro u hu; cases hu; right; omega
                      · exact hσ1 j (Nat.lt_of_succ_lt_succ hj)
                    cases hv with
                    | function hv1 =>
                        cases hv1 with
                        | function hv2 =>
                            cases hv2 with
                            | function hv3 => cases hv3
                            | argument hvv => cases hvv; right; simp only [binderCount]; omega
                        | argument hvA =>
                            exact scopeApartRange_mono (Nat.le_refl m) (by simp only [binderCount]; omega)
                              (ih1 m' (next' + 1) σ' hcl'.1 (by omega) hσ1) v hvA
                    | argument hvb' =>
                        exact scopeApartRange_mono (Nat.le_refl m) (by simp only [binderCount]; omega)
                          (ih2 (m' + 1) (next' + 1) (LeanLogic.bind (.var next') σ') hcl'.2 (by omega) hσ2) v hvb'
              exact hAll b (m + 1) (next + 1) (LeanLogic.bind (.var next) σ) hcl.2 (Nat.lt_succ_self _) (by
                rintro (_ | j) hj
                · intro u hu; cases hu; right; omega
                · exact scopeApartRange_mono (Nat.le_refl m) (Nat.le_succ _) (hσ j (Nat.lt_of_succ_lt_succ hj)))
            exact scopeApartRange_mono (Nat.le_refl m) (by simp only [binderCount]; omega) hgenB w hwb
  exact hgen e m next (scopeVarSubst H m) hcl hnext fun i hi w hw => by
    simp only [scopeVarSubst] at hw; cases hw; left; omega

theorem scopeApartAux_scopeApartRange {H next : Nat} {Γ : List VExpr}
    (hnext : H + Γ.length + 1 ≤ next) (hΓ : ArenaNDJSON.CtxClosed Γ) :
    ScopeApartRange H Γ.length next (next + scopeBinderCount Γ) (scopeApartAux H next Γ).1 := by
  induction Γ with
  | nil =>
      intro w hw; simp [scopeApartAux, op] at hw; cases hw
  | cons A Γ ih =>
      simp only [ArenaNDJSON.CtxClosed] at hΓ
      simp only [List.length_cons] at hnext
      intro w hw
      simp only [scopeApartAux, op, List.foldl_cons, List.foldl_nil] at hw
      cases hw with
      | function hw1 =>
          cases hw1 with
          | function hw2 =>
              cases hw2 with
              | function hw3 => cases hw3
              | argument hwG =>
                  exact scopeApartRange_mono (Nat.le_succ _) (by simp only [scopeBinderCount]; omega)
                    (ih (by omega) hΓ.2) w hwG
          | argument hwv =>
              cases hwv; left; simp
      | argument hwA =>
          exact scopeApartRange_mono (Nat.le_succ _) (by simp only [scopeBinderCount]; omega)
            (apartTerm_scopeApartRange hΓ.1 (by omega)) w hwA

/-- Direct lookup proof emission on `scopeApartAux H next Γ` using `here` and `there`
(zero `ScopeRebase` needed!). -/
def emitLookupScopeApart {hs : List Preterm} (H next : Nat) :
    (Γ : List VExpr) → (hΓ : ArenaNDJSON.CtxClosed Γ) → (hnext : H + Γ.length + 1 ≤ next) →
    {j : LJ} → (x : Mettapedia.TypeTheory.TelescopeJudgment.Var (LeanHypothetical.hyps Γ) j) →
    (st : DAGState hs) →
    Σ' (k : Nat) (_ : k < Γ.length) (T_in_G : Preterm) (T_vexpr : VExpr)
      (_ : j = lookupJ (.bvar k) T_vexpr)
      (_ : ScopeApartRange H Γ.length next (next + scopeBinderCount Γ) T_in_G)
      (_ : ∀ cap, next + scopeBinderCount Γ ≤ cap + 1 → LHasType (pubCtx cap) T_in_G exprSortIdx)
      (_ : ∀ nextR, H + Γ.length + 1 ≤ nextR →
        ∀ d, canonAt d [] T_in_G = canonAt d [] (apartTerm (scopeSubst (xsOf H Γ)) nextR T_vexpr).1),
      DAGRes hs st (mkLookup (scopeApartAux H next Γ).1 (.var (H + Γ.length - k)) T_in_G)
  | [], _, _, _, x, _ => nomatch x
  | A :: Γ, hΓ, hnext, _, .here, st => by
      simp only [ArenaNDJSON.CtxClosed] at hΓ
      simp only [List.length_cons] at hnext
      let x0 := H + Γ.length + 1
      let tG := (scopeApartAux H next Γ).1
      let tA := (apartTerm (scopeVarSubst H Γ.length) next A).1
      let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap (next + scopeBinderCount (A :: Γ))
      have hG_rng : ScopeApartRange H Γ.length next (next + scopeBinderCount Γ) tG :=
        scopeApartAux_scopeApartRange (by omega) hΓ.2
      have hA_rng : ScopeApartRange H Γ.length next (next + binderCount A) tA :=
        apartTerm_scopeApartRange hΓ.1 (by omega)
      have hA_rng' : ScopeApartRange H (A :: Γ).length next (next + scopeBinderCount (A :: Γ)) tA :=
        scopeApartRange_mono (Nat.le_succ _) (by simp only [scopeBinderCount]; omega) hA_rng
      have hA_ty : ∀ cap, next + scopeBinderCount (A :: Γ) ≤ cap + 1 → LHasType (pubCtx cap) tA exprSortIdx := by
        intro cap hc
        refine apartTerm_hasType_pubCtx (by omega) (by simp only [scopeBinderCount] at hc; omega) hΓ.1 ?_
        intro i hi; exact .var (pubCtx_bound (by omega) (by simp only [scopeBinderCount] at hc; omega))
      have hG_ty : LHasType (pubCtx st1.cap) tG scopeSortIdx :=
        scopeApartAux_hasType_pubCtx (by omega) (by simp only [scopeBinderCount] at hcap1; omega) hΓ.2
      have hx0_cap : (pubCtx st1.cap)[x0]? = some (.bound exprSortIdx) :=
        pubCtx_bound (by omega) (by simp only [scopeBinderCount] at hcap1; omega)
      have hnG : ¬ Preterm.Occurs x0 tG := scopeApartRange_not_occurs_gap (by omega) (by omega) hG_rng
      have hnA : ¬ Preterm.Occurs x0 tA := scopeApartRange_not_occurs_gap (by omega) (by omega) hA_rng
      have hcanon : ∀ nextR, H + (A :: Γ).length + 1 ≤ nextR →
          ∀ d, canonAt d [] tA = canonAt d [] (apartTerm (scopeSubst (xsOf H (A :: Γ))) nextR A.lift).1 := by
        intro nextR hR d
        change canonAt d [] tA = canonAt d [] (apartTerm (scopeSubst (xsOf H (A :: Γ))) nextR (A.liftN 1)).1
        rw [apartTerm_liftN_total]
        have hfn : (fun i => if i < 0 then scopeSubst (xsOf H (A :: Γ)) i
            else scopeSubst (xsOf H (A :: Γ)) (i + 1)) = scopeSubst (xsOf H Γ) := by
          funext i; simp [xsOf, scopeSubst]
        rw [hfn]
        have hEq : canonAt d [] tA = canonAt d [] (apartTerm (scopeSubst (xsOf H Γ)) next A).1 := by
          dsimp only [tA]
          rw [apartTerm_congr_closed (m := Γ.length) hΓ.1 (fun i hi => (scopeSubst_xsOf_eq_scopeVarSubst H Γ i hi).symm)]
        rw [hEq]
        exact canonAt_apartTerm_eq A (fun _ _ _ => rfl)
          (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn (fun w hw =>
            ⟨(xsOf_bounds H Γ w hw).1, by have := (xsOf_bounds H Γ w hw).2; omega⟩) i) hv).2)
          (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn (fun w hw =>
            ⟨(xsOf_bounds H Γ w hw).1, by have := (xsOf_bounds H Γ w hw).2; simp at hR; omega⟩) i) hv).2)
      have hconcl : mkLookup (mkPush tG (.var x0) tA) (.var x0) tA =
          mkLookup (scopeApartAux H next (A :: Γ)).1 (.var (H + (A :: Γ).length - 0)) tA := by
        simp [scopeApartAux, tG, tA, x0]; rfl
      let res := st1.pushRule hereAxIdx [.var x0, tG, tA] [] []
        (mkLookup (scopeApartAux H next (A :: Γ)).1 (.var (H + (A :: Γ).length - 0)) tA)
        (hconcl ▸ check_here (pubCtx_ground st1.cap) hx0_cap hG_ty (hA_ty st1.cap (by omega)) hnG hnA) .nil
      exact ⟨0, Nat.zero_lt_succ _, tA, A.lift, rfl, hA_rng', hA_ty, hcanon,
        DAGRes.mk res.st res.root res.root_lt res.concl_eq (hext1.trans res.ext)⟩
  | A :: Γ, hΓ, hnext, j, .there x', st => by
      simp only [ArenaNDJSON.CtxClosed] at hΓ
      simp only [List.length_cons] at hnext
      obtain ⟨j₀, x₀, ⟨hj₀⟩⟩ := unmapVar (actJ model leanDecls (· + 1)) x'
      let ⟨k', hk', tT, T', hjeq', hTrng, hTty, hTcan, ⟨st0, id0, hlt0, hc0, hext0⟩⟩ :=
        emitLookupScopeApart H next Γ hΓ.2 (by omega) x₀ st
      have hjeq : j = lookupJ (.bvar (k' + 1)) T'.lift := by
        rw [← hj₀, hjeq', act_lookupJ, LeanHypothetical.lift_eq]; rfl
      let x0 := H + Γ.length + 1
      let xk := H + Γ.length - k'
      let tG := (scopeApartAux H next Γ).1
      let tA := (apartTerm (scopeVarSubst H Γ.length) next A).1
      let ⟨st1, ⟨hcap1, hext1⟩⟩ := st0.ensureCap (next + scopeBinderCount (A :: Γ))
      have hG_rng : ScopeApartRange H Γ.length next (next + scopeBinderCount Γ) tG :=
        scopeApartAux_scopeApartRange (by omega) hΓ.2
      have hA_rng : ScopeApartRange H Γ.length next (next + binderCount A) tA :=
        apartTerm_scopeApartRange hΓ.1 (by omega)
      have hTrng' : ScopeApartRange H (A :: Γ).length next (next + scopeBinderCount (A :: Γ)) tT :=
        scopeApartRange_mono (Nat.le_succ _) (by simp only [scopeBinderCount]; omega) hTrng
      have hTty' : ∀ cap, next + scopeBinderCount (A :: Γ) ≤ cap + 1 → LHasType (pubCtx cap) tT exprSortIdx :=
        fun cap hc => hTty cap (by simp only [scopeBinderCount] at hc; omega)
      have hG_ty : LHasType (pubCtx st1.cap) tG scopeSortIdx :=
        scopeApartAux_hasType_pubCtx (by omega) (by simp only [scopeBinderCount] at hcap1; omega) hΓ.2
      have hA_ty : LHasType (pubCtx st1.cap) tA exprSortIdx :=
        apartTerm_hasType_pubCtx (by omega) (by simp only [scopeBinderCount] at hcap1; omega) hΓ.1
          (fun i hi => .var (pubCtx_bound (by omega) (by simp only [scopeBinderCount] at hcap1; omega)))
      have hxk_cap : (pubCtx st1.cap)[xk]? = some (.bound exprSortIdx) :=
        pubCtx_bound (by omega) (by simp only [scopeBinderCount] at hcap1; omega)
      have hx0_cap : (pubCtx st1.cap)[x0]? = some (.bound exprSortIdx) :=
        pubCtx_bound (by omega) (by simp only [scopeBinderCount] at hcap1; omega)
      have hne : xk ≠ x0 := by omega
      have hnG : ¬ Preterm.Occurs x0 tG := scopeApartRange_not_occurs_gap (by omega) (by omega) hG_rng
      have hnT : ¬ Preterm.Occurs x0 tT := scopeApartRange_not_occurs_gap (by omega) (by omega) hTrng
      have hnA : ¬ Preterm.Occurs x0 tA := scopeApartRange_not_occurs_gap (by omega) (by omega) hA_rng
      have hTcan' : ∀ nextR, H + (A :: Γ).length + 1 ≤ nextR →
          ∀ d, canonAt d [] tT = canonAt d [] (apartTerm (scopeSubst (xsOf H (A :: Γ))) nextR T'.lift).1 := by
        intro nextR hR d
        change canonAt d [] tT = canonAt d [] (apartTerm (scopeSubst (xsOf H (A :: Γ))) nextR (T'.liftN 1)).1
        rw [apartTerm_liftN_total]
        have hfn : (fun i => if i < 0 then scopeSubst (xsOf H (A :: Γ)) i
            else scopeSubst (xsOf H (A :: Γ)) (i + 1)) = scopeSubst (xsOf H Γ) := by
          funext i; simp [xsOf, scopeSubst]
        rw [hfn]
        exact hTcan nextR (by simp at hR; omega) d
      have hconcl : mkLookup (mkPush tG (.var x0) tA) (.var xk) tT =
          mkLookup (scopeApartAux H next (A :: Γ)).1 (.var (H + (A :: Γ).length - (k' + 1))) tT := by
        have hxEq : xk = H + (A :: Γ).length - (k' + 1) := by simp [xk]
        simp [scopeApartAux, tG, tA, x0, hxEq]; rfl
      let ⟨st2, id2, hlt2, hc2, hext2⟩ := st1.pushRule thereAxIdx [.var xk, .var x0, tG, tT, tA] [id0]
        [mkLookup tG (.var xk) tT]
        (mkLookup (scopeApartAux H next (A :: Γ)).1 (.var (H + (A :: Γ).length - (k' + 1))) tT)
        (hconcl ▸ check_there (pubCtx_ground st1.cap) hxk_cap hx0_cap hne hG_ty
          (hTty' st1.cap (by omega)) hA_ty hnG hnT hnA (.hyp rfl))
        (.cons (NodeAt.preserve ⟨hlt0, hc0⟩ hext1) .nil)
      exact ⟨k' + 1, Nat.succ_lt_succ hk', tT, T'.lift, hjeq, hTrng', hTty', hTcan',
        DAGRes.mk st2 id2 hlt2 hc2 (hext0.trans (hext1.trans hext2))⟩

/-- Raw cached two-band scope context storing precomputed `nextVar`, `exprStart`, `gMax`, `vars`,
pushed type `tA`, and pointer-shared MM0 scope term `G`. Free scope binders allocate upward from
`1` (`nextVar`), while internal bound variables of pushed types `tA` share a single band starting
at `exprStart` (avoiding summation of `binderCount A` along telescopes). -/
inductive ScopeCtxRaw : (n : Nat) → List LJ → Type where
  | empty (exprStart : Nat) (useHeight : Bool) : ScopeCtxRaw 0 []
  | base (H : Nat) (Γ : List VExpr) (hΓ : ArenaNDJSON.CtxClosed Γ)
      (exprStart nv gMax : Nat) (vs : List Nat) (g : Preterm) (useHeight : Bool) :
      ScopeCtxRaw Γ.length (LeanHypothetical.hyps Γ)
  | push {n : Nat} {Hs : List LJ} (sc : ScopeCtxRaw n Hs) (A : VExpr)
      (exprStart nv gMax : Nat) (vs : List Nat) (tA g : Preterm) (useHeight : Bool) :
      ScopeCtxRaw (n + 1) (lookupJ (.bvar 0) A.lift :: Hs.map (actJ model leanDecls (· + 1)))

def ScopeCtxRaw.nextVar : {n : Nat} → {Hs : List LJ} → ScopeCtxRaw n Hs → Nat
  | _, _, .empty _ _ => 1
  | _, _, .base _ _ _ _ nv _ _ _ _ => nv
  | _, _, .push _ _ _ nv _ _ _ _ _ => nv

def ScopeCtxRaw.exprStart : {n : Nat} → {Hs : List LJ} → ScopeCtxRaw n Hs → Nat
  | _, _, .empty es _ => es
  | _, _, .base _ _ _ es _ _ _ _ _ => es
  | _, _, .push _ _ es _ _ _ _ _ _ => es

def ScopeCtxRaw.gMax : {n : Nat} → {Hs : List LJ} → ScopeCtxRaw n Hs → Nat
  | _, _, .empty _ _ => 1
  | _, _, .base _ _ _ _ _ gm _ _ _ => gm
  | _, _, .push _ _ _ _ gm _ _ _ _ => gm

def ScopeCtxRaw.vars : {n : Nat} → {Hs : List LJ} → ScopeCtxRaw n Hs → List Nat
  | _, _, .empty _ _ => []
  | _, _, .base _ _ _ _ _ _ vs _ _ => vs
  | _, _, .push _ _ _ _ _ vs _ _ _ => vs

def ScopeCtxRaw.G : {n : Nat} → {Hs : List LJ} → ScopeCtxRaw n Hs → Preterm
  | _, _, .empty _ _ => mkEmpty
  | _, _, .base _ _ _ _ _ _ _ g _ => g
  | _, _, .push _ _ _ _ _ _ _ g _ => g

def ScopeCtxRaw.useHeight : {n : Nat} → {Hs : List LJ} → ScopeCtxRaw n Hs → Bool
  | _, _, .empty _ hm => hm
  | _, _, .base _ _ _ _ _ _ _ _ hm => hm
  | _, _, .push _ _ _ _ _ _ _ _ hm => hm

@[inline] def ScopeCtxRaw.encBase {n : Nat} {Hs : List LJ} (raw : ScopeCtxRaw n Hs) : Nat :=
  if raw.useHeight then raw.exprStart else raw.nextVar

/-- Next fresh MM0 bound-variable slot guaranteed absent from `raw.G` and `raw.vars`.
Uses `raw.nextVar` while inside `[raw.nextVar, raw.exprStart)`, falling back to `raw.gMax`
if the initial band is exhausted. -/
@[inline] def ScopeCtxRaw.freshZ {n : Nat} {Hs : List LJ} (raw : ScopeCtxRaw n Hs) : Nat :=
  if raw.nextVar < raw.exprStart then raw.nextVar else raw.gMax

/-- Shared internal-binder start for the type `tA` pushed onto `raw.G`. -/
@[inline] def ScopeCtxRaw.pushExprStart {n : Nat} {Hs : List LJ} (raw : ScopeCtxRaw n Hs) : Nat :=
  if raw.nextVar < raw.exprStart then raw.exprStart else raw.gMax + 33

def ScopeCtxRaw.WF : {n : Nat} → {Hs : List LJ} → ScopeCtxRaw n Hs → Prop
  | _, _, .empty es _ => 1 ≤ es
  | _, _, .base H Γ _ es nv gm vs g _ =>
      nv = H + Γ.length + 1 + scopeBinderCount Γ ∧
      nv ≤ es ∧
      gm = nv ∧
      vs = xsOf H Γ ∧
      g = scopeApart H Γ
  | _, _, .push sc A es nv gm vs tA g hm =>
      sc.WF ∧
      es = sc.pushExprStart ∧
      nv = sc.freshZ + 1 ∧
      gm = max sc.gMax (max (sc.freshZ + 1)
        (if binderCount A = 0 then sc.nextVar else sc.pushExprStart + binderCount A)) ∧
      vs = sc.freshZ :: sc.vars ∧
      tA = encTerm sc.useHeight (scopeSubst sc.vars) sc.pushExprStart A ∧
      g = mkPush sc.G (.var sc.freshZ) tA ∧
      hm = sc.useHeight

/-- Unified O(1)-cached two-band scope context for DAG compilation: covers empty contexts (`empty`),
pre-populated scoped contexts (`base H Γ hΓ` for `letE`), and binder extensions (`push`). -/
structure ScopeCtx (n : Nat) (Hs : List LJ) where
  raw : ScopeCtxRaw n Hs
  wf : raw.WF

def ScopeCtx.empty (exprStart : Nat) (h : 1 ≤ exprStart) (useHeight : Bool := true) : ScopeCtx 0 [] :=
  ScopeCtx.mk (.empty exprStart useHeight) h

def ScopeCtx.base (H : Nat) (Γ : List VExpr) (hΓ : ArenaNDJSON.CtxClosed Γ)
    (exprStart : Nat) (h : H + Γ.length + 1 + scopeBinderCount Γ ≤ exprStart)
    (useHeight : Bool := true) :
    ScopeCtx Γ.length (LeanHypothetical.hyps Γ) :=
  let nv := H + Γ.length + 1 + scopeBinderCount Γ
  ScopeCtx.mk (.base H Γ hΓ exprStart nv nv (xsOf H Γ) (scopeApart H Γ) useHeight)
    (by exact ⟨rfl, h, rfl, rfl, rfl⟩)

def ScopeCtx.push {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) (A : VExpr) :
    ScopeCtx (n + 1) (lookupJ (.bvar 0) A.lift :: Hs.map (actJ model leanDecls (· + 1))) :=
  let z := sc.raw.freshZ
  let es := sc.raw.pushExprStart
  let vs := sc.raw.vars
  let hm := sc.raw.useHeight
  let tA := encTerm hm (scopeSubst vs) es A
  let gm := max sc.raw.gMax (max (z + 1)
    (if binderCount A = 0 then sc.raw.nextVar else es + binderCount A))
  ScopeCtx.mk (.push sc.raw A es (z + 1) gm (z :: vs) tA (mkPush sc.raw.G (.var z) tA) hm)
    (by exact ⟨sc.wf, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- O(1) next sequential scope variable index (`> all v ∈ sc.vars`). -/
@[inline] def ScopeCtx.nextVar {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) : Nat :=
  sc.raw.nextVar

/-- O(1) start of the shared internal-binder band for scope types `tA`. -/
@[inline] def ScopeCtx.exprStart {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) : Nat :=
  sc.raw.exprStart

/-- O(1) strict upper bound (`AllVarsIn 1 sc.gMax sc.G`) on all variables occurring in `sc.G`. -/
@[inline] def ScopeCtx.gMax {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) : Nat :=
  sc.raw.gMax

/-- O(1) next fresh variable guaranteed absent from `sc.G` and `sc.vars`. -/
@[inline] def ScopeCtx.freshZ {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) : Nat :=
  sc.raw.freshZ

/-- O(1) shared internal-binder start for pushing a type onto `sc`. -/
@[inline] def ScopeCtx.pushExprStart {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) : Nat :=
  sc.raw.pushExprStart

/-- O(1) list of MM0 bound variable indices for de Bruijn variables `0 .. n-1` (head = `bvar 0`). -/
@[inline] def ScopeCtx.vars {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) : List Nat :=
  sc.raw.vars

/-- O(1) pointer-shared MM0 `scope` term for `sc`. -/
@[inline] def ScopeCtx.G {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) : Preterm :=
  sc.raw.G

/-- O(1) height-numbered mode bit (`true` = fixed-band `encH` at `sc.exprStart`, `false` = `apartTerm` at `sc.nextVar`). -/
@[inline] def ScopeCtx.useHeight {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) : Bool :=
  sc.raw.useHeight

/-- O(1) base variable for encoding expressions in `sc`: fixed `sc.exprStart` in height mode, `sc.nextVar` in `apartTerm` mode. -/
@[inline] def ScopeCtx.encBase {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) : Nat :=
  sc.raw.encBase

@[simp] theorem ScopeCtx.empty_nextVar (es : Nat) (h : 1 ≤ es) (hm : Bool) : (ScopeCtx.empty es h hm).nextVar = 1 := rfl
@[simp] theorem ScopeCtx.empty_exprStart (es : Nat) (h : 1 ≤ es) (hm : Bool) : (ScopeCtx.empty es h hm).exprStart = es := rfl
@[simp] theorem ScopeCtx.empty_gMax (es : Nat) (h : 1 ≤ es) (hm : Bool) : (ScopeCtx.empty es h hm).gMax = 1 := rfl
@[simp] theorem ScopeCtx.empty_vars (es : Nat) (h : 1 ≤ es) (hm : Bool) : (ScopeCtx.empty es h hm).vars = [] := rfl
@[simp] theorem ScopeCtx.empty_G (es : Nat) (h : 1 ≤ es) (hm : Bool) : (ScopeCtx.empty es h hm).G = mkEmpty := rfl
@[simp] theorem ScopeCtx.empty_useHeight (es : Nat) (h : 1 ≤ es) (hm : Bool) : (ScopeCtx.empty es h hm).useHeight = hm := rfl
@[simp] theorem ScopeCtx.base_nextVar (H : Nat) (Γ : List VExpr) (hΓ : ArenaNDJSON.CtxClosed Γ)
    (es : Nat) (h : H + Γ.length + 1 + scopeBinderCount Γ ≤ es) (hm : Bool) :
    (ScopeCtx.base H Γ hΓ es h hm).nextVar = H + Γ.length + 1 + scopeBinderCount Γ := rfl
@[simp] theorem ScopeCtx.base_exprStart (H : Nat) (Γ : List VExpr) (hΓ : ArenaNDJSON.CtxClosed Γ)
    (es : Nat) (h : H + Γ.length + 1 + scopeBinderCount Γ ≤ es) (hm : Bool) :
    (ScopeCtx.base H Γ hΓ es h hm).exprStart = es := rfl
@[simp] theorem ScopeCtx.base_gMax (H : Nat) (Γ : List VExpr) (hΓ : ArenaNDJSON.CtxClosed Γ)
    (es : Nat) (h : H + Γ.length + 1 + scopeBinderCount Γ ≤ es) (hm : Bool) :
    (ScopeCtx.base H Γ hΓ es h hm).gMax = H + Γ.length + 1 + scopeBinderCount Γ := rfl
@[simp] theorem ScopeCtx.base_vars (H : Nat) (Γ : List VExpr) (hΓ : ArenaNDJSON.CtxClosed Γ)
    (es : Nat) (h : H + Γ.length + 1 + scopeBinderCount Γ ≤ es) (hm : Bool) :
    (ScopeCtx.base H Γ hΓ es h hm).vars = xsOf H Γ := rfl
@[simp] theorem ScopeCtx.base_G (H : Nat) (Γ : List VExpr) (hΓ : ArenaNDJSON.CtxClosed Γ)
    (es : Nat) (h : H + Γ.length + 1 + scopeBinderCount Γ ≤ es) (hm : Bool) :
    (ScopeCtx.base H Γ hΓ es h hm).G = scopeApart H Γ := rfl
@[simp] theorem ScopeCtx.base_useHeight (H : Nat) (Γ : List VExpr) (hΓ : ArenaNDJSON.CtxClosed Γ)
    (es : Nat) (h : H + Γ.length + 1 + scopeBinderCount Γ ≤ es) (hm : Bool) :
    (ScopeCtx.base H Γ hΓ es h hm).useHeight = hm := rfl
@[simp] theorem ScopeCtx.push_nextVar {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) (A : VExpr) :
    (sc.push A).nextVar = sc.freshZ + 1 := rfl
@[simp] theorem ScopeCtx.push_exprStart {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) (A : VExpr) :
    (sc.push A).exprStart = sc.pushExprStart := rfl
@[simp] theorem ScopeCtx.push_gMax {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) (A : VExpr) :
    (sc.push A).gMax = max sc.gMax (max (sc.freshZ + 1)
      (if binderCount A = 0 then sc.nextVar else sc.pushExprStart + binderCount A)) := rfl
@[simp] theorem ScopeCtx.push_vars {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) (A : VExpr) :
    (sc.push A).vars = sc.freshZ :: sc.vars := rfl
@[simp] theorem ScopeCtx.push_G {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) (A : VExpr) :
    (sc.push A).G = mkPush sc.G (.var sc.freshZ) (encTerm sc.useHeight (scopeSubst sc.vars) sc.pushExprStart A) := rfl
@[simp] theorem ScopeCtx.push_useHeight {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) (A : VExpr) :
    (sc.push A).useHeight = sc.useHeight := rfl

/-- Encode any `VExpr` in `sc` using `encTerm sc.useHeight (scopeSubst sc.vars) sc.encBase`. -/
def ScopeCtx.enc {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) (e : VExpr) : Preterm :=
  encTerm sc.useHeight (scopeSubst sc.vars) sc.encBase e

theorem ScopeCtxRaw.vars_length : ∀ {n : Nat} {Hs : List LJ} (raw : ScopeCtxRaw n Hs),
    raw.WF → raw.vars.length = n
  | _, _, .empty _ _ => fun _ => rfl
  | _, _, .base H Γ _ _ _ _ _ _ _ => fun ⟨_, _, _, hvs, _⟩ => hvs ▸ xsOf_length H Γ
  | _, _, .push sc _ _ _ _ _ _ _ _ => fun ⟨hwf, _, _, _, hvs, _, _, _⟩ => hvs ▸ congrArg (· + 1) (sc.vars_length hwf)

theorem ScopeCtx.vars_length {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    sc.vars.length = n := sc.raw.vars_length sc.wf

theorem ScopeCtxRaw.bounds_invariants : ∀ {n : Nat} {Hs : List LJ} (raw : ScopeCtxRaw n Hs),
    raw.WF → 1 ≤ raw.nextVar ∧ raw.nextVar ≤ raw.exprStart ∧ raw.nextVar ≤ raw.gMax
  | _, _, .empty _ _ => fun h => ⟨Nat.le_refl 1, h, Nat.le_refl 1⟩
  | _, _, .base _ _ _ _ _ _ _ _ _ => fun ⟨hnv, hes, hgm, _, _⟩ => by
      simp only [ScopeCtxRaw.nextVar, ScopeCtxRaw.exprStart, ScopeCtxRaw.gMax]; omega
  | _, _, .push sc _ _ _ _ _ _ _ _ => fun ⟨hwf, hes, hnv, hgm, _, _, _, _⟩ => by
      have ⟨h1, h2, h3⟩ := sc.bounds_invariants hwf
      simp only [ScopeCtxRaw.nextVar, ScopeCtxRaw.exprStart, ScopeCtxRaw.gMax]
      simp only [ScopeCtxRaw.freshZ, ScopeCtxRaw.pushExprStart] at hes hnv hgm
      split at hes <;> split at hnv <;> split at hgm <;> omega

theorem ScopeCtxRaw.nextVar_pos {n : Nat} {Hs : List LJ} {raw : ScopeCtxRaw n Hs} (hwf : raw.WF) :
    1 ≤ raw.nextVar := (raw.bounds_invariants hwf).1

theorem ScopeCtxRaw.nextVar_le_exprStart {n : Nat} {Hs : List LJ} {raw : ScopeCtxRaw n Hs} (hwf : raw.WF) :
    raw.nextVar ≤ raw.exprStart := (raw.bounds_invariants hwf).2.1

theorem ScopeCtxRaw.nextVar_le_gMax {n : Nat} {Hs : List LJ} {raw : ScopeCtxRaw n Hs} (hwf : raw.WF) :
    raw.nextVar ≤ raw.gMax := (raw.bounds_invariants hwf).2.2

theorem ScopeCtxRaw.nextVar_le_freshZ {n : Nat} {Hs : List LJ} {raw : ScopeCtxRaw n Hs} (hwf : raw.WF) :
    raw.nextVar ≤ raw.freshZ := by
  have h3 := raw.nextVar_le_gMax hwf
  simp only [ScopeCtxRaw.freshZ]; split <;> omega

theorem ScopeCtxRaw.freshZ_pos {n : Nat} {Hs : List LJ} {raw : ScopeCtxRaw n Hs} (hwf : raw.WF) :
    1 ≤ raw.freshZ := Nat.le_trans (raw.nextVar_pos hwf) (raw.nextVar_le_freshZ hwf)

theorem ScopeCtxRaw.freshZ_lt_pushExprStart {n : Nat} {Hs : List LJ} {raw : ScopeCtxRaw n Hs} (_ : raw.WF) :
    raw.freshZ < raw.pushExprStart := by
  simp only [ScopeCtxRaw.freshZ, ScopeCtxRaw.pushExprStart]
  split <;> omega

theorem ScopeCtx.nextVar_pos {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    1 ≤ sc.nextVar := sc.raw.nextVar_pos sc.wf

theorem ScopeCtx.nextVar_le_exprStart {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    sc.nextVar ≤ sc.exprStart := sc.raw.nextVar_le_exprStart sc.wf

theorem ScopeCtx.nextVar_le_encBase {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    sc.nextVar ≤ sc.encBase := by
  simp only [ScopeCtx.encBase, ScopeCtxRaw.encBase]
  cases sc.raw.useHeight
  · exact Nat.le_refl _
  · exact sc.nextVar_le_exprStart

theorem ScopeCtx.encBase_pos {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    1 ≤ sc.encBase := Nat.le_trans sc.nextVar_pos sc.nextVar_le_encBase

theorem ScopeCtx.nextVar_le_gMax {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    sc.nextVar ≤ sc.gMax := sc.raw.nextVar_le_gMax sc.wf

theorem ScopeCtx.nextVar_le_freshZ {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    sc.nextVar ≤ sc.freshZ := sc.raw.nextVar_le_freshZ sc.wf

theorem ScopeCtx.freshZ_pos {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    1 ≤ sc.freshZ := sc.raw.freshZ_pos sc.wf

theorem ScopeCtx.freshZ_lt_pushExprStart {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    sc.freshZ < sc.pushExprStart := sc.raw.freshZ_lt_pushExprStart sc.wf

theorem ScopeCtxRaw.vars_bounds : ∀ {n : Nat} {Hs : List LJ} (raw : ScopeCtxRaw n Hs),
    raw.WF → ∀ v ∈ raw.vars, 1 ≤ v ∧ v < raw.nextVar
  | _, _, .empty _ _ => fun _ _ hv => nomatch hv
  | _, _, .base H Γ _ _ _ _ _ _ _ => fun ⟨hnv, _, _, hvs, _⟩ v hv => by
      simp only [ScopeCtxRaw.vars, hvs] at hv
      have h := xsOf_bounds H Γ v hv
      simp only [ScopeCtxRaw.nextVar]; omega
  | _, _, .push sc _ _ nv _ vs _ _ _ => fun ⟨hwf, _, hnv, _, hvs, _, _, _⟩ v hv => by
      change v ∈ vs at hv
      rw [hvs, List.mem_cons] at hv
      have hp := sc.freshZ_pos hwf
      have hnf := sc.nextVar_le_freshZ hwf
      rcases hv with rfl | htl
      · change 1 ≤ sc.freshZ ∧ sc.freshZ < nv; omega
      · have h := sc.vars_bounds hwf v htl
        change 1 ≤ v ∧ v < nv; omega

theorem ScopeCtx.vars_bounds {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    ∀ v ∈ sc.vars, 1 ≤ v ∧ v < sc.nextVar := sc.raw.vars_bounds sc.wf

theorem ScopeCtx.vars_bounds_encBase {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    ∀ v ∈ sc.vars, 1 ≤ v ∧ v < sc.encBase := fun v hv =>
  ⟨(sc.vars_bounds v hv).1, Nat.lt_of_lt_of_le (sc.vars_bounds v hv).2 sc.nextVar_le_encBase⟩

theorem ScopeCtx.vars_bounds_freshZ {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    ∀ v ∈ sc.vars, 1 ≤ v ∧ v < sc.freshZ := fun v hv =>
  ⟨(sc.vars_bounds v hv).1, Nat.lt_of_lt_of_le (sc.vars_bounds v hv).2 sc.nextVar_le_freshZ⟩

theorem ScopeCtxRaw.G_allVarsIn : ∀ {n : Nat} {Hs : List LJ} (raw : ScopeCtxRaw n Hs),
    raw.WF → AllVarsIn 1 raw.gMax raw.G
  | _, _, .empty _ _ => fun _ => trivial
  | _, _, .base H Γ hΓ _ _ _ _ _ _ => fun ⟨hnv, _, hgm, _, hg⟩ => by
      simp only [ScopeCtxRaw.gMax, ScopeCtxRaw.G, hgm, hnv, hg]
      exact allVarsIn_mono (by omega) (Nat.le_refl _) (scopeApart_allVarsIn hΓ)
  | _, _, .push sc A _ _ gm _ tA g _ => fun ⟨hwf, _, _, hgm, _, htA, hg, _⟩ => by
      have hp := sc.nextVar_pos hwf
      have hfzPos := sc.freshZ_pos hwf
      have hfzLt := sc.freshZ_lt_pushExprStart hwf
      have hnvFz := sc.nextVar_le_freshZ hwf
      have hG : AllVarsIn 1 gm sc.G :=
        allVarsIn_mono (Nat.le_refl 1) (by omega) (sc.G_allVarsIn hwf)
      have hA0 := encTerm_allVarsIn_tight sc.useHeight (base := sc.pushExprStart) hp (by omega)
        (scopeSubst_allVarsIn (sc.vars_bounds hwf)) (e := A)
      have hA : AllVarsIn 1 gm tA := by
        rw [htA]
        by_cases h0 : binderCount A = 0
        · simp only [h0, ↓reduceIte] at hA0 hgm
          exact allVarsIn_mono (Nat.le_refl 1) (by omega) hA0
        · simp only [h0, ↓reduceIte] at hA0 hgm
          exact allVarsIn_mono (Nat.le_refl 1) (by omega) hA0
      change AllVarsIn 1 gm g
      rw [hg]
      change AllVarsIn 1 gm ((((Preterm.term pushTermIdx).app sc.G).app (.var sc.freshZ)).app tA)
      exact ⟨⟨⟨trivial, hG⟩, ⟨hfzPos, by omega⟩⟩, hA⟩

theorem ScopeCtx.G_allVarsIn {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    AllVarsIn 1 sc.gMax sc.G := sc.raw.G_allVarsIn sc.wf

theorem ScopeCtxRaw.G_noVarsIn : ∀ {n : Nat} {Hs : List LJ} (raw : ScopeCtxRaw n Hs),
    raw.WF → NoVarsIn raw.nextVar raw.exprStart raw.G
  | _, _, .empty _ _ => fun _ v hv => by cases hv
  | _, _, .base H Γ hΓ _ nv _ _ g _ => fun ⟨hnv, _, _, _, hg⟩ v hv => by
      change Preterm.Occurs v g at hv; rw [hg] at hv
      have h := allVarsIn_bounds (scopeApart_allVarsIn hΓ) hv
      change v < nv ∨ _ ; exact .inl (by omega)
  | _, _, .push sc A es nv _ _ tA g _ => fun ⟨hwf, hes, hnv, _, _, htA, hg, _⟩ v hv => by
      change Preterm.Occurs v g at hv; rw [hg] at hv
      change v < nv ∨ es ≤ v
      have hnvFz := sc.nextVar_le_freshZ hwf
      cases hv with
      | function h1 =>
          cases h1 with
          | function h2 =>
              cases h2 with
              | function h3 => cases h3
              | argument hG =>
                  by_cases hlt : sc.nextVar < sc.exprStart
                  · have hfz : sc.freshZ = sc.nextVar := by simp [ScopeCtxRaw.freshZ, hlt]
                    have hpes : sc.pushExprStart = sc.exprStart := by simp [ScopeCtxRaw.pushExprStart, hlt]
                    rcases sc.G_noVarsIn hwf v hG with h1 | h2
                    · exact .inl (by omega)
                    · exact .inr (by omega)
                  · have hfz : sc.freshZ = sc.gMax := by simp [ScopeCtxRaw.freshZ, hlt]
                    have h1 := (allVarsIn_bounds (sc.G_allVarsIn hwf) hG).2
                    exact .inl (by omega)
          | argument hx =>
              cases hx; exact .inl (by omega)
      | argument hA =>
          rw [htA] at hA
          have hAno : NoVarsIn (sc.freshZ + 1) sc.pushExprStart
              (encTerm sc.useHeight (scopeSubst sc.vars) sc.pushExprStart A) :=
            encTerm_noVarsIn sc.useHeight (by have := sc.freshZ_lt_pushExprStart hwf; omega) (fun i v' hv' =>
              .inl (by have := (allVarsIn_bounds (scopeSubst_allVarsIn (sc.vars_bounds hwf) i) hv').2; omega))
          rcases hAno v hA with h1 | h2
          · exact .inl (by omega)
          · exact .inr (by omega)

theorem ScopeCtx.G_noVarsIn {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    NoVarsIn sc.nextVar sc.exprStart sc.G := sc.raw.G_noVarsIn sc.wf

theorem ScopeCtxRaw.freshZ_not_occurs_of_inv {n : Nat} {Hs : List LJ} {raw : ScopeCtxRaw n Hs}
    (_hwf : raw.WF) {e : Preterm}
    (hno : NoVarsIn raw.nextVar raw.exprStart e) (hall : AllVarsIn 1 raw.gMax e) :
    ¬ Preterm.Occurs raw.freshZ e := by
  by_cases hlt : raw.nextVar < raw.exprStart
  · have hfz : raw.freshZ = raw.nextVar := by simp [ScopeCtxRaw.freshZ, hlt]
    rw [hfz]; exact not_occurs_of_noVarsIn hno (Nat.le_refl _) hlt
  · have hfz : raw.freshZ = raw.gMax := by simp [ScopeCtxRaw.freshZ, hlt]
    rw [hfz]; exact fun ho => Nat.lt_irrefl _ (allVarsIn_bounds hall ho).2

theorem ScopeCtxRaw.freshZ_not_occurs_G {n : Nat} {Hs : List LJ} {raw : ScopeCtxRaw n Hs} (hwf : raw.WF) :
    ¬ Preterm.Occurs raw.freshZ raw.G :=
  raw.freshZ_not_occurs_of_inv hwf (raw.G_noVarsIn hwf) (raw.G_allVarsIn hwf)

theorem ScopeCtx.freshZ_not_occurs_G {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) :
    ¬ Preterm.Occurs sc.freshZ sc.G := sc.raw.freshZ_not_occurs_G sc.wf

theorem ScopeCtxRaw.G_hasType : ∀ {n : Nat} {Hs : List LJ} (raw : ScopeCtxRaw n Hs),
    raw.WF → ∀ cap, raw.gMax ≤ cap + 1 → LHasType (pubCtx cap) raw.G scopeSortIdx
  | _, _, .empty _ _ => fun _ _ _ => hasType_mkEmpty
  | _, _, .base H Γ hΓ _ _ _ _ _ _ => fun ⟨hnv, _, hgm, _, hg⟩ cap hc => by
      simp only [ScopeCtxRaw.gMax, hgm, hnv] at hc
      simp only [ScopeCtxRaw.G, hg]
      exact scopeApartAux_hasType_pubCtx (Nat.le_refl _) hc hΓ
  | _, _, .push sc A _ _ gm _ tA g _ => fun ⟨hwf, _, _, hgm, _, htA, hg, _⟩ cap hc => by
      change gm ≤ cap + 1 at hc
      change LHasType (pubCtx cap) g scopeSortIdx
      rw [hg, htA]
      have hfzPos := sc.freshZ_pos hwf
      have hfzLt := sc.freshZ_lt_pushExprStart hwf
      have hnvFz := sc.nextVar_le_freshZ hwf
      have hG := sc.G_hasType hwf cap (by omega)
      have hx : (pubCtx cap)[sc.freshZ]? = some (.bound exprSortIdx) :=
        pubCtx_bound hfzPos (by omega)
      have hA : LHasType (pubCtx cap) (encTerm sc.useHeight (scopeSubst sc.vars) sc.pushExprStart A) exprSortIdx :=
        encTerm_hasType_tight sc.useHeight (by omega) (by
          by_cases h0 : binderCount A = 0
          · exact .inl h0
          · right; simp only [h0, ↓reduceIte] at hgm; omega)
          (scopeSubst_hasType (fun v hv => ⟨(sc.vars_bounds hwf v hv).1,
            by have := (sc.vars_bounds hwf v hv).2; omega⟩))
      exact hasType_mkPush hG (.var hx) hA

theorem ScopeCtx.G_hasType {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) (cap : Nat)
    (hc : sc.gMax ≤ cap + 1) : LHasType (pubCtx cap) sc.G scopeSortIdx :=
  sc.raw.G_hasType sc.wf cap hc

theorem ScopeCtx.enc_allVarsIn {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) (e : VExpr) :
    AllVarsIn 1 (sc.encBase + binderCount e) (sc.enc e) :=
  encTerm_allVarsIn sc.useHeight sc.encBase_pos (scopeSubst_allVarsIn sc.vars_bounds_encBase)

theorem ScopeCtx.enc_allVarsIn_tight {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) (e : VExpr) :
    AllVarsIn 1 (if binderCount e = 0 then sc.nextVar else sc.encBase + binderCount e) (sc.enc e) :=
  encTerm_allVarsIn_tight sc.useHeight sc.nextVar_pos sc.nextVar_le_encBase
    (scopeSubst_allVarsIn sc.vars_bounds)

theorem ScopeCtx.enc_hasType {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) (cap : Nat) (e : VExpr)
    (hc : sc.encBase + binderCount e ≤ cap + 1) :
    LHasType (pubCtx cap) (sc.enc e) exprSortIdx :=
  encTerm_hasType sc.useHeight sc.encBase_pos hc
    (scopeSubst_hasType (fun v hv => ⟨(sc.vars_bounds_encBase v hv).1,
      by have := (sc.vars_bounds_encBase v hv).2; omega⟩))

theorem ScopeCtx.enc_hasType_tight {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) (cap : Nat) (e : VExpr)
    (_hvars : sc.nextVar ≤ cap + 1)
    (hc : binderCount e = 0 ∨ sc.encBase + binderCount e ≤ cap + 1) :
    LHasType (pubCtx cap) (sc.enc e) exprSortIdx :=
  encTerm_hasType_tight sc.useHeight sc.encBase_pos hc
    (scopeSubst_hasType (fun v hv => ⟨(sc.vars_bounds v hv).1,
      by have := (sc.vars_bounds v hv).2; omega⟩))

theorem ScopeCtxRaw.var_is_lookup : ∀ {n : Nat} {Hs : List LJ} (_raw : ScopeCtxRaw n Hs) {j : LJ},
    Mettapedia.TypeTheory.TelescopeJudgment.Var Hs j → ∃ k T, j = lookupJ (.bvar k) T
  | _, _, .empty _ _, _, x => nomatch x
  | _, _, .base _ Γ hΓ _ _ _ _ _ _, j, x => by
      induction Γ generalizing j with
      | nil => exact nomatch x
      | cons A Γ ih =>
          cases x with
          | here => exact ⟨0, A.lift, rfl⟩
          | there x' =>
              obtain ⟨j₀, x₀, ⟨hj₀⟩⟩ := unmapVar (actJ model leanDecls (· + 1)) x'
              obtain ⟨k, T, hjk⟩ := ih hΓ.2 j₀ x₀
              exact ⟨k + 1, T.lift, by rw [← hj₀, hjk, act_lookupJ, LeanHypothetical.lift_eq]; rfl⟩
  | _, _, .push _ A _ _ _ _ _ _ _, _, .here => ⟨0, A.lift, rfl⟩
  | _, _, .push sc _ _ _ _ _ _ _ _, _, .there x' => by
      obtain ⟨j₀, x₀, ⟨hj₀⟩⟩ := unmapVar (actJ model leanDecls (· + 1)) x'
      obtain ⟨k, T, hjk⟩ := sc.var_is_lookup x₀
      exact ⟨k + 1, T.lift, by rw [← hj₀, hjk, act_lookupJ, LeanHypothetical.lift_eq]; rfl⟩

theorem ScopeCtx.var_is_lookup {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) {j : LJ}
    (x : Mettapedia.TypeTheory.TelescopeJudgment.Var Hs j) : ∃ k T, j = lookupJ (.bvar k) T :=
  sc.raw.var_is_lookup x

theorem ScopeCtx.no_eqJ_hyp {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) {l r A : VExpr}
    (x : Mettapedia.TypeTheory.TelescopeJudgment.Var Hs (eqJ l r A)) : False := by
  obtain ⟨_, _, h⟩ := sc.var_is_lookup x
  cases h

theorem ScopeCtx.no_levelJ_hyp {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs) {l m : VLevel}
    (x : Mettapedia.TypeTheory.TelescopeJudgment.Var Hs (levelJ l m)) : False := by
  obtain ⟨_, _, h⟩ := sc.var_is_lookup x
  cases h

/-- Emit a `mkLookup raw.G (.var raw.vars[k]) T_in_G` DAG node directly from cached `ScopeCtxRaw`
fields (zero `apartTerm` or `G` recomputation along `here`/`there` chains!). -/
def ScopeCtxRaw.emitLookup {hs : List Preterm} :
    ∀ {n : Nat} {Hs : List LJ} (raw : ScopeCtxRaw n Hs),
    raw.WF → (st : DAGState hs) → {j : LJ} →
    (x : Mettapedia.TypeTheory.TelescopeJudgment.Var Hs j) →
    Σ' (k : Nat) (hk : k < raw.vars.length) (T_in_G : Preterm) (T_vexpr : VExpr)
      (_ : j = lookupJ (.bvar k) T_vexpr)
      (_ : NoVarsIn raw.nextVar raw.exprStart T_in_G)
      (_ : AllVarsIn 1 raw.gMax T_in_G)
      (_ : ∀ cap, raw.gMax ≤ cap + 1 → LHasType (pubCtx cap) T_in_G exprSortIdx)
      (_ : ∀ d, canonAt d [] T_in_G = canonAt d [] (apartTerm (scopeSubst raw.vars) raw.nextVar T_vexpr).1),
      DAGRes hs st (mkLookup raw.G (.var raw.vars[k]) T_in_G)
  | _, _, .empty _ _ => fun _ _ _ x => nomatch x
  | _, _, .base H Γ hΓ es nv gm vs g _ => fun ⟨hnv, hes, hgm, hvs, hg⟩ st _ x => by
      subst hnv; subst hgm; subst hvs; subst hg
      let r := emitLookupScopeApart H (H + Γ.length + 1) Γ hΓ (Nat.le_refl _) x st
      have hk' : r.1 < (xsOf H Γ).length := by rw [xsOf_length]; exact r.2.1
      have hvar : (xsOf H Γ)[r.1]'hk' = H + Γ.length - r.1 := xsOf_getElem H Γ r.1 r.2.1
      have hAll : AllVarsIn 1 (H + Γ.length + 1 + scopeBinderCount Γ) r.2.2.1 :=
        scopeApartRange_allVarsIn (by omega) (by omega) r.2.2.2.2.2.1
      have hNo : NoVarsIn (H + Γ.length + 1 + scopeBinderCount Γ) es r.2.2.1 :=
        fun v hv => .inl (allVarsIn_bounds hAll hv).2
      have hcan : ∀ d, canonAt d [] r.2.2.1 =
          canonAt d [] (apartTerm (scopeSubst (xsOf H Γ)) (H + Γ.length + 1 + scopeBinderCount Γ) r.2.2.2.1).1 :=
        r.2.2.2.2.2.2.2.1 (H + Γ.length + 1 + scopeBinderCount Γ) (by omega)
      exact ⟨r.1, hk', r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, hNo, hAll, r.2.2.2.2.2.2.1, hcan,
        hvar.symm ▸ r.2.2.2.2.2.2.2.2⟩
  | _, _, .push sc A es nv gm vs tA g _ => fun ⟨hwf, hes, hnv, hgm, hvs, htA, hg, _⟩ st j x => by
      cases x with
      | here =>
          let z := sc.freshZ
          let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap (gm - 1)
          have hnvPos := sc.nextVar_pos hwf
          have hzPos := sc.freshZ_pos hwf
          have hnvFz := sc.nextVar_le_freshZ hwf
          have hfzLt := sc.freshZ_lt_pushExprStart hwf
          have hzCap : (pubCtx st1.cap)[z]? = some (.bound exprSortIdx) :=
            pubCtx_bound hzPos (by omega)
          have hG_ty : LHasType (pubCtx st1.cap) sc.G scopeSortIdx :=
            sc.G_hasType hwf st1.cap (by omega)
          have hA_no : NoVarsIn nv es tA := by
            rw [hnv, hes, htA]
            exact encTerm_noVarsIn sc.useHeight (by omega) (fun i v' hv' =>
              .inl (by have := (allVarsIn_bounds (scopeSubst_allVarsIn (sc.vars_bounds hwf) i) hv').2; omega))
          have hA_all : AllVarsIn 1 gm tA := by
            rw [htA]
            have h0 := encTerm_allVarsIn_tight sc.useHeight (base := sc.pushExprStart) hnvPos (by omega)
              (scopeSubst_allVarsIn (sc.vars_bounds hwf)) (e := A)
            by_cases hbc : binderCount A = 0
            · simp only [hbc, ↓reduceIte] at h0 hgm
              exact allVarsIn_mono (Nat.le_refl 1) (by omega) h0
            · simp only [hbc, ↓reduceIte] at h0 hgm
              exact allVarsIn_mono (Nat.le_refl 1) (by omega) h0
          have hA_ty : ∀ cap, gm ≤ cap + 1 → LHasType (pubCtx cap) tA exprSortIdx := by
            intro cap hc; rw [htA]
            exact encTerm_hasType_tight sc.useHeight (by omega) (by
              by_cases h0 : binderCount A = 0
              · exact .inl h0
              · right; simp only [h0, ↓reduceIte] at hgm; omega)
              (scopeSubst_hasType (fun v hv => ⟨(sc.vars_bounds hwf v hv).1,
                by have := (sc.vars_bounds hwf v hv).2; omega⟩))
          have hnG : ¬ Preterm.Occurs z sc.G := sc.freshZ_not_occurs_G hwf
          have hnA : ¬ Preterm.Occurs z tA := by
            rw [htA]
            exact encTerm_not_occurs sc.useHeight hfzLt
              (fun i ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn (sc.vars_bounds hwf) i) ho).2; omega)
          have hcan : ∀ d, canonAt d [] tA = canonAt d [] (apartTerm (scopeSubst vs) nv A.lift).1 := by
            intro d; rw [hvs, hnv, htA]
            change canonAt d [] (encTerm sc.useHeight (scopeSubst sc.vars) sc.pushExprStart A) =
              canonAt d [] (apartTerm (scopeSubst (z :: sc.vars)) (z + 1) (A.liftN 1)).1
            rw [apartTerm_liftN_total]
            have hfn : (fun i => if i < 0 then scopeSubst (z :: sc.vars) i
                else scopeSubst (z :: sc.vars) (i + 1)) = scopeSubst sc.vars := by
              funext i; simp [scopeSubst]
            rw [hfn]
            exact canonAt_encTerm_eq_apartTerm sc.useHeight A (fun _ _ _ => rfl)
              (fun i v hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn (sc.vars_bounds hwf) i) hv).2; omega)
              (fun i v hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn (sc.vars_bounds hwf) i) hv).2; omega)
          let res := st1.pushRule hereAxIdx [.var z, sc.G, tA] [] []
            (mkLookup g (.var z) tA)
            (hg ▸ check_here (pubCtx_ground st1.cap) hzCap hG_ty (hA_ty st1.cap (by omega)) hnG hnA) .nil
          have hk0 : 0 < vs.length := by rw [hvs]; exact Nat.zero_lt_succ _
          have hvs0 : vs[0]'hk0 = z := by simp [hvs, z]
          exact ⟨0, hk0, tA, A.lift, rfl, hA_no, hA_all, hA_ty, hcan,
            DAGRes.mk res.st res.root res.root_lt (by change _ = mkLookup g (.var (vs[0]'hk0)) tA; rw [hvs0]; exact res.concl_eq) (hext1.trans res.ext)⟩
      | there x' =>
          obtain ⟨j₀, x₀, ⟨hj₀⟩⟩ := unmapVar (actJ model leanDecls (· + 1)) x'
          let ⟨k', hk', tT, T', hjeq', hTno, hTall, hTty, hTcan, ⟨st0, id0, hlt0, hc0, hext0⟩⟩ := sc.emitLookup hwf st x₀
          have hjeq : j = lookupJ (.bvar (k' + 1)) T'.lift := by
            rw [← hj₀, hjeq', act_lookupJ, LeanHypothetical.lift_eq]; rfl
          let z := sc.freshZ
          let xk := sc.vars[k']'hk'
          let ⟨st1, ⟨hcap1, hext1⟩⟩ := st0.ensureCap (gm - 1)
          have hzPos := sc.freshZ_pos hwf
          have hnvFz := sc.nextVar_le_freshZ hwf
          have hfzLt := sc.freshZ_lt_pushExprStart hwf
          have hxkB := sc.vars_bounds hwf xk (List.getElem_mem hk')
          have hxkCap : (pubCtx st1.cap)[xk]? = some (.bound exprSortIdx) :=
            pubCtx_bound hxkB.1 (by omega)
          have hzCap : (pubCtx st1.cap)[z]? = some (.bound exprSortIdx) :=
            pubCtx_bound hzPos (by omega)
          have hne : xk ≠ z := by omega
          have hG_ty : LHasType (pubCtx st1.cap) sc.G scopeSortIdx := sc.G_hasType hwf st1.cap (by omega)
          have hT_ty : LHasType (pubCtx st1.cap) tT exprSortIdx := hTty st1.cap (by omega)
          have hA_ty : LHasType (pubCtx st1.cap) tA exprSortIdx := by
            rw [htA]
            exact encTerm_hasType_tight sc.useHeight (by omega) (by
              by_cases h0 : binderCount A = 0
              · exact .inl h0
              · right; simp only [h0, ↓reduceIte] at hgm; omega)
              (scopeSubst_hasType (fun v hv => ⟨(sc.vars_bounds hwf v hv).1,
                by have := (sc.vars_bounds hwf v hv).2; omega⟩))
          have hnG : ¬ Preterm.Occurs z sc.G := sc.freshZ_not_occurs_G hwf
          have hnT : ¬ Preterm.Occurs z tT := sc.freshZ_not_occurs_of_inv hwf hTno hTall
          have hnA : ¬ Preterm.Occurs z tA := by
            rw [htA]
            exact encTerm_not_occurs sc.useHeight hfzLt
              (fun i ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn (sc.vars_bounds hwf) i) ho).2; omega)
          have hTno' : NoVarsIn nv es tT := by
            intro v hv
            by_cases hlt : sc.nextVar < sc.exprStart
            · have hfz : sc.freshZ = sc.nextVar := by simp [ScopeCtxRaw.freshZ, hlt]
              have hpes : sc.pushExprStart = sc.exprStart := by simp [ScopeCtxRaw.pushExprStart, hlt]
              rcases hTno v hv with h1 | h2
              · exact .inl (by omega)
              · exact .inr (by omega)
            · have hfz : sc.freshZ = sc.gMax := by simp [ScopeCtxRaw.freshZ, hlt]
              have h1 := (allVarsIn_bounds hTall hv).2
              exact .inl (by omega)
          have hTall' : AllVarsIn 1 gm tT :=
            allVarsIn_mono (Nat.le_refl 1) (by omega) hTall
          have hTty' : ∀ cap, gm ≤ cap + 1 → LHasType (pubCtx cap) tT exprSortIdx :=
            fun cap hc => hTty cap (by omega)
          have hTcan' : ∀ d, canonAt d [] tT = canonAt d [] (apartTerm (scopeSubst vs) nv T'.lift).1 := by
            intro d; rw [hvs, hnv]
            change canonAt d [] tT = canonAt d [] (apartTerm (scopeSubst (z :: sc.vars)) (z + 1) (T'.liftN 1)).1
            rw [apartTerm_liftN_total]
            have hfn : (fun i => if i < 0 then scopeSubst (z :: sc.vars) i
                else scopeSubst (z :: sc.vars) (i + 1)) = scopeSubst sc.vars := by
              funext i; simp [scopeSubst]
            rw [hfn]
            exact (hTcan d).trans (canonAt_apartTerm_eq T' (fun _ _ _ => rfl)
              (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn (sc.vars_bounds hwf) i) hv).2)
              (fun i v hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn (sc.vars_bounds hwf) i) hv).2; omega))
          let ⟨st2, id2, hlt2, hc2, hext2⟩ := st1.pushRule thereAxIdx [.var xk, .var z, sc.G, tT, tA] [id0]
            [mkLookup sc.G (.var xk) tT]
            (mkLookup g (.var xk) tT)
            (hg ▸ check_there (pubCtx_ground st1.cap) hxkCap hzCap hne hG_ty hT_ty hA_ty hnG hnT hnA (.hyp rfl))
            (.cons (NodeAt.preserve ⟨hlt0, hc0⟩ hext1) .nil)
          have hk1 : k' + 1 < vs.length := by rw [hvs]; exact Nat.succ_lt_succ hk'
          have hvs1 : vs[k' + 1]'hk1 = xk := by simp [hvs, xk]
          exact ⟨k' + 1, hk1, tT, T'.lift, hjeq, hTno', hTall', hTty', hTcan',
            DAGRes.mk st2 id2 hlt2 (by change _ = mkLookup g (.var (vs[k' + 1]'hk1)) tT; rw [hvs1]; exact hc2) (hext0.trans (hext1.trans hext2))⟩

/-- Emit a `mkLookup sc.G (.var sc.vars[k]) T_in_G` DAG node for any `Var Hs j` in `sc`,
returning `CanonEq T_in_G (sc.enc T_vexpr)` for immediate `smartEqAlphaDAG` alignment. -/
def ScopeCtx.emitLookup {hs : List Preterm} {n : Nat} {Hs : List LJ} (sc : ScopeCtx n Hs)
    (st : DAGState hs) {j : LJ} (x : Mettapedia.TypeTheory.TelescopeJudgment.Var Hs j) :
    Σ' (k : Nat) (hk : k < sc.vars.length) (T_in_G : Preterm) (T_vexpr : VExpr)
      (_ : j = lookupJ (.bvar k) T_vexpr)
      (_ : NoVarsIn sc.nextVar sc.exprStart T_in_G)
      (_ : AllVarsIn 1 sc.gMax T_in_G)
      (_ : ∀ cap, sc.gMax ≤ cap + 1 → LHasType (pubCtx cap) T_in_G exprSortIdx)
      (_ : ∀ d, canonAt d [] T_in_G = canonAt d [] (sc.enc T_vexpr)),
      DAGRes hs st (mkLookup sc.G (.var sc.vars[k]) T_in_G) :=
  match sc.raw.emitLookup sc.wf st x with
  | ⟨k, hk, tT, Tv, hjeq, hno, hall, hty, hcan, res⟩ =>
      ⟨k, hk, tT, Tv, hjeq, hno, hall, hty,
        fun d => (hcan d).trans
          (canonAt_encTerm_eq_apartTerm sc.useHeight Tv (fun _ _ _ => rfl)
            (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_encBase i) hv).2)
            (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2)).symm,
        res⟩

theorem ScopeCtx.cast_G {n : Nat} {Hs₁ Hs₂ : List LJ} (h : Hs₁ = Hs₂) (sc : ScopeCtx n Hs₁) :
    (h ▸ sc : ScopeCtx n Hs₂).G = sc.G := by
  subst h; rfl

theorem ScopeCtx.cast_enc {n : Nat} {Hs₁ Hs₂ : List LJ} (h : Hs₁ = Hs₂) (sc : ScopeCtx n Hs₁) (e : VExpr) :
    (h ▸ sc : ScopeCtx n Hs₂).enc e = sc.enc e := by
  subst h; rfl

/-! ## Section 4: Direct Single-Pass DAG Compiler (`compileEqDAG`) -/

theorem eqJ_inj {l₁ r₁ A₁ l₂ r₂ A₂ : VExpr} (h : eqJ l₁ r₁ A₁ = eqJ l₂ r₂ A₂) :
    l₁ = l₂ ∧ r₁ = r₂ ∧ A₁ = A₂ := by
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem lookupJ_inj {x₁ T₁ x₂ T₂ : VExpr} (h : lookupJ x₁ T₁ = lookupJ x₂ T₂) :
    x₁ = x₂ ∧ T₁ = T₂ := by
  cases h; exact ⟨rfl, rfl⟩

theorem levelJ_inj {l₁ m₁ l₂ m₂ : VLevel} (h : levelJ l₁ m₁ = levelJ l₂ m₂) :
    l₁ = l₂ ∧ m₁ = m₂ := by
  cases h; exact ⟨rfl, rfl⟩

theorem leanRow_concl_ne_lookup (o : Fin leanRows.length) {x T : VExpr}
    (i : Instance model leanDecls leanRows[o] (lookupJ x T)) : False := by
  have hc := i.concl
  fin_cases o <;> simp [leanRows, varRow, symmRow, transRow, sortEqRow, appRow, lamRow, piRow,
    convRow, betaRow, etaRow, proofIrrelRow, LeanHypothetical.readCall_eqC, lookupJ, eqJ] at hc

/-- Extract `(l.WF U ∧ m.WF U ∧ l ≈ m)` in O(1) from any derivation of `levelJ l m` in `ScopeCtx`. -/
theorem levelFacts_of_derives {env : VEnv} {U n : Nat} {Hs : List LJ} {j : LJ} {l m : VLevel}
    (sc : ScopeCtx n Hs) (d : LeanHypothetical.Derives env U ⟨n, Hs, j⟩) (hj : j = levelJ l m) :
    l.WF U ∧ m.WF U ∧ l ≈ m := by
  subst hj
  match d with
  | .node (.inl x) _ => exact False.elim (sc.no_levelJ_hyp x)
  | .node (.inr ⟨.inl o, i⟩) _ => exact False.elim (leanRow_concl_ne_level o i)
  | .node (.inr ⟨.inr (.const _ _), ⟨_, hv⟩⟩) _ =>
      have := hv.2.2.2.2.2; simp [levelJ, eqJ] at this
  | .node (.inr ⟨.inr (.defeq _), ⟨_, hv⟩⟩) _ =>
      have := hv.2.2.2.2.2.2; simp [levelJ, eqJ] at this
  | .node (.inr ⟨.inr .level, ⟨(l', m'), ⟨hl', hm', heq', hjeq⟩⟩⟩) _ =>
      obtain ⟨rfl, rfl⟩ := levelJ_inj hjeq
      exact ⟨hl', hm', heq'⟩

/-- Extract `Var Hs (lookupJ x T)` in O(1) from any derivation of `lookupJ x T`. -/
def lookupHyp_of_derives {env : VEnv} {U n : Nat} {Hs : List LJ} {j : LJ} {x T : VExpr}
    (d : LeanHypothetical.Derives env U ⟨n, Hs, j⟩) (hj : j = lookupJ x T) :
    Mettapedia.TypeTheory.TelescopeJudgment.Var Hs (lookupJ x T) :=
  match d with
  | .node (.inl v) _ => hj ▸ v
  | .node (.inr ⟨.inl o, i⟩) _ => False.elim (leanRow_concl_ne_lookup o (hj ▸ i))
  | .node (.inr ⟨.inr (.const _ _), ⟨_, hv⟩⟩) _ =>
      False.elim (by have := hj.symm.trans hv.2.2.2.2.2; simp [lookupJ, eqJ] at this)
  | .node (.inr ⟨.inr (.defeq _), ⟨_, hv⟩⟩) _ =>
      False.elim (by have := hj.symm.trans hv.2.2.2.2.2.2; simp [lookupJ, eqJ] at this)
  | .node (.inr ⟨.inr .level, ⟨_, hv⟩⟩) _ =>
      False.elim (by have := hj.symm.trans hv.2.2.2; simp [lookupJ, levelJ] at this)

/-- Extract level well-formedness and pairwise equivalence from `Fin k` level-judgment premises. -/
theorem levelListFacts_of_prems {env : VEnv} {U n k : Nat} {Hs : List LJ}
    (sc : ScopeCtx n Hs) (ls ms : List VLevel) (hls : ls.length = k) (hms : ms.length = k)
    (hprems : ∀ idx : Fin k,
      LeanHypothetical.Derives env U ⟨n, Hs,
        levelJ (ls.getD idx.val .zero) (ms.getD idx.val .zero)⟩) :
    (∀ l ∈ ls, l.WF U) ∧ (∀ m ∈ ms, m.WF U) ∧ List.Forall₂ (· ≈ ·) ls ms := by
  have hAt : ∀ (idx : Nat) (h1 : idx < ls.length) (h2 : idx < ms.length),
      ls[idx].WF U ∧ ms[idx].WF U ∧ ls[idx] ≈ ms[idx] := by
    intro idx h1 h2
    have h := levelFacts_of_derives sc (hprems ⟨idx, by omega⟩) rfl
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some, Option.getD_some] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hl
    exact (hAt idx hlt (by omega)).1
  · intro m hm
    obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hm
    exact (hAt idx (by omega) hlt).2.1
  · have haux : ∀ (xs ys : List VLevel), xs.length = ys.length →
        (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), xs[i] ≈ ys[i]) →
        List.Forall₂ (· ≈ ·) xs ys := by
      intro xs; induction xs with
      | nil => intro ys hlen _; cases ys with | nil => exact .nil | cons _ _ => simp at hlen
      | cons x xs ih =>
          intro ys hlen hrel
          cases ys with
          | nil => simp at hlen
          | cons y ys =>
              exact .cons (hrel 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
                (ih ys (by simp at hlen; exact hlen) fun i h1 h2 =>
                  hrel (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    exact haux ls ms (by omega) fun i h1 h2 => (hAt i h1 h2).2.2

/-- Step helper for Rule 0 (`Var`). -/
def emitVarStep {hs : List Preterm} {U n : Nat} {Hs : List LJ} {x T : VExpr}
    (sc : ScopeCtx n Hs) (st : DAGState hs)
    (hyp : Mettapedia.TypeTheory.TelescopeJudgment.Var Hs (lookupJ x T)) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc x) (sc.enc x) (sc.enc T)) := by
  let ⟨k, hk, tT, Tv, hjeq, _, _, hTty, hTcan, ⟨st0, id0, hlt0, hc0, hext0⟩⟩ := sc.emitLookup st hyp
  obtain ⟨hxEq, hTEq⟩ := lookupJ_inj hjeq
  let xk := sc.vars[k]'hk
  have hxkB := sc.vars_bounds xk (List.getElem_mem hk)
  have hnvPos := sc.nextVar_pos
  have hnvGm := sc.nextVar_le_gMax
  have hnvEb := sc.nextVar_le_encBase
  let need := max (sc.gMax - 1) (sc.encBase + binderCount Tv - 1)
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st0.ensureCap need
  have hxkCap : (pubCtx st1.cap)[xk]? = some (.bound exprSortIdx) :=
    pubCtx_bound hxkB.1 (by omega)
  have hGty : LHasType (pubCtx st1.cap) sc.G scopeSortIdx := sc.G_hasType st1.cap (by omega)
  have htTty : LHasType (pubCtx st1.cap) tT exprSortIdx := hTty st1.cap (by omega)
  let ⟨st2, idVar, hltVar, hcVar, hextVar⟩ := st1.pushRule varAxIdx [.var xk, world, num U, sc.G, tT] [id0]
    [mkLookup sc.G (.var xk) tT]
    (mkEq world (num U) sc.G (.var xk) (.var xk) tT)
    (check_var (pubCtx_wf st1.cap) (pubCtx_ground st1.cap) hxkCap
      (pubCtx_world_typed st1.cap) (hasType_num U) hGty htTty (.hyp rfl))
    (.cons (NodeAt.preserve ⟨hlt0, hc0⟩ hext1) .nil)
  have hle1 : st1.cap ≤ st2.cap := hextVar.cap_le
  have hEncVar : sc.enc (.bvar k) = .var xk := by
    simp only [ScopeCtx.enc, encTerm_bvar, scopeSubst, List.getElem?_eq_getElem hk, xk]
  let ⟨stAl, idAl, hltAl, hcAl, hextAl⟩ := smartEqAlphaDAG st2 idVar hltVar hcVar
    (sc.G_hasType st2.cap (by omega))
    (.var (pubCtx_bound hxkB.1 (by omega)))
    (.var (pubCtx_bound hxkB.1 (by omega)))
    (hTty st2.cap (by omega))
    (.var (pubCtx_bound hxkB.1 (by omega)))
    (.var (pubCtx_bound hxkB.1 (by omega)))
    (sc.enc_hasType st2.cap Tv (by omega))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun d _ _ => hTcan d)
  have hconcl : mkEq world (num U) sc.G (.var xk) (.var xk) (sc.enc Tv) =
      mkEq world (num U) sc.G (sc.enc x) (sc.enc x) (sc.enc T) := by
    rw [hxEq, hTEq, hEncVar]
  exact hconcl ▸ DAGRes.mk stAl idAl hltAl hcAl
    (hext0.trans (hext1.trans (hextVar.trans hextAl)))

/-- Step helper for Rule 1 (`Symm`, linear in `st`). -/
def emitSymmStep {hs : List Preterm} {U n : Nat} {Hs : List LJ} {a b T : VExpr}
    (sc : ScopeCtx n Hs) (st : DAGState hs)
    (id0 : Nat) (h0 : NodeAt st id0 (mkEq world (num U) sc.G (sc.enc a) (sc.enc b) (sc.enc T))) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc b) (sc.enc a) (sc.enc T)) := by
  have hnvPos := sc.nextVar_pos
  have hnvGm := sc.nextVar_le_gMax
  have hnvEb := sc.nextVar_le_encBase
  let need := max (sc.gMax - 1) (sc.encBase + max (binderCount a) (max (binderCount b) (binderCount T)) - 1)
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
  let ⟨st2, id2, hlt2, hc2, hext2⟩ := st1.pushRule symmAxIdx [world, num U, sc.G, sc.enc a, sc.enc b, sc.enc T] [id0]
    [mkEq world (num U) sc.G (sc.enc a) (sc.enc b) (sc.enc T)]
    (mkEq world (num U) sc.G (sc.enc b) (sc.enc a) (sc.enc T))
    (check_symm (pubCtx_world_typed st1.cap) (hasType_num U)
      (sc.G_hasType st1.cap (by omega))
      (sc.enc_hasType st1.cap a (by omega))
      (sc.enc_hasType st1.cap b (by omega))
      (sc.enc_hasType st1.cap T (by omega)) (.hyp rfl))
    (.cons (h0.preserve hext1) .nil)
  exact DAGRes.mk st2 id2 hlt2 hc2 (hext1.trans hext2)

/-- Step helper for Rule 2 (`Trans`, linear in `st`). -/
def emitTransStep {hs : List Preterm} {U n : Nat} {Hs : List LJ} {a b c T : VExpr}
    (sc : ScopeCtx n Hs) (st : DAGState hs)
    (id0 : Nat) (h0 : NodeAt st id0 (mkEq world (num U) sc.G (sc.enc a) (sc.enc b) (sc.enc T)))
    (id1 : Nat) (h1 : NodeAt st id1 (mkEq world (num U) sc.G (sc.enc b) (sc.enc c) (sc.enc T))) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc a) (sc.enc c) (sc.enc T)) := by
  have hnvPos := sc.nextVar_pos
  have hnvGm := sc.nextVar_le_gMax
  have hnvEb := sc.nextVar_le_encBase
  let need := max (sc.gMax - 1) (sc.encBase + max (binderCount a) (max (binderCount b) (max (binderCount c) (binderCount T))) - 1)
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
  let ⟨st2, id2, hlt2, hc2, hext2⟩ := st1.pushRule transAxIdx [world, num U, sc.G, sc.enc a, sc.enc b, sc.enc c, sc.enc T]
    [id0, id1]
    [mkEq world (num U) sc.G (sc.enc a) (sc.enc b) (sc.enc T),
     mkEq world (num U) sc.G (sc.enc b) (sc.enc c) (sc.enc T)]
    (mkEq world (num U) sc.G (sc.enc a) (sc.enc c) (sc.enc T))
    (check_trans (pubCtx_world_typed st1.cap) (hasType_num U)
      (sc.G_hasType st1.cap (by omega))
      (sc.enc_hasType st1.cap a (by omega))
      (sc.enc_hasType st1.cap b (by omega))
      (sc.enc_hasType st1.cap c (by omega))
      (sc.enc_hasType st1.cap T (by omega)) (.hyp rfl) (.hyp rfl))
    (.cons (h0.preserve hext1) (.cons (h1.preserve hext1) .nil))
  exact DAGRes.mk st2 id2 hlt2 hc2 (hext1.trans hext2)

/-- Step helper for Rule 3 (`SortEq`). -/
def emitSortEqStep {hs : List Preterm} {U n : Nat} {Hs : List LJ} {l m : VLevel}
    (sc : ScopeCtx n Hs) (st : DAGState hs) (hl : l.WF U) (hm : m.WF U) (heqv : l ≈ m) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc (.sort l)) (sc.enc (.sort m)) (sc.enc (.sort (.succ l)))) := by
  have hnvPos := sc.nextVar_pos
  have hnvGm := sc.nextVar_le_gMax
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap (sc.gMax - 1)
  let ⟨st2, idEqv, hltEqv, hcEqv, hextEqv⟩ := pushWitnessDAG st1 (universeProveTotal U l m hl hm heqv)
    (mkEquiv (num U) (level l) (level m))
    (universeProveTotal_checks hl hm heqv)
  have hle : st1.cap ≤ st2.cap := hextEqv.cap_le
  let ⟨st3, id3, hlt3, hc3, hext3⟩ := st2.pushRule sortEqAxIdx [world, num U, sc.G, level l, level m] [idEqv]
    [mkEquiv (num U) (level l) (level m)]
    (mkEq world (num U) sc.G (mkUniv (level l)) (mkUniv (level m)) (mkUniv (mkSucc (level l))))
    (check_sortEq (pubCtx_world_typed st2.cap) (hasType_num U)
      (sc.G_hasType st2.cap (by omega)) (hasType_level l) (hasType_level m) (.hyp rfl))
    (.cons ⟨hltEqv, hcEqv⟩ .nil)
  have hconcl : mkEq world (num U) sc.G (mkUniv (level l)) (mkUniv (level m)) (mkUniv (mkSucc (level l))) =
      mkEq world (num U) sc.G (sc.enc (.sort l)) (sc.enc (.sort m)) (sc.enc (.sort (.succ l))) := by
    simp only [ScopeCtx.enc, encTerm_sort]; rfl
  exact hconcl ▸ DAGRes.mk st3 id3 hlt3 hc3
    (hext1.trans (hextEqv.trans hext3))

theorem canonEq_app_pi {n : Nat} {Hs : List LJ}
    (sc : ScopeCtx n Hs) {A B : VExpr} {nextB : Nat} (hnextBGe : sc.freshZ + 1 ≤ nextB) :
    CanonEq (sc.enc (.forallE A B))
      (mkPi (.var sc.freshZ) (apartTerm (scopeSubst sc.vars) (sc.freshZ + 1) A).1
        (apartTerm (LeanLogic.bind (.var sc.freshZ) (scopeSubst sc.vars)) nextB B).1) := by
  have hnvFz := sc.nextVar_le_freshZ
  have hxsZ := sc.vars_bounds_freshZ
  intro d _ _
  rw [ScopeCtx.enc, canonAt_encTerm_eq_apartTerm sc.useHeight (.forallE A B) (fun _ _ _ => rfl)
    (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_encBase i) hv).2)
    (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2)]
  rw [apartTerm_pi_eq, canonAt_mkPi, canonAt_mkPi]
  congr 1
  · exact canonAt_apartTerm_eq A (fun _ _ _ => rfl)
      (fun i v hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2; omega)
      (fun i v hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) hv).2; omega)
  · exact canonAt_apartTerm_eq B
      (fun d' i _ => by
        cases i with
        | zero => simp [LeanLogic.bind, canonAt_var, substEnv]
        | succ j =>
            simp only [LeanLogic.bind]
            rw [canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) ho).2; omega),
                canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) ho).2; omega)])
      (fun i v hv => by cases i with | zero => cases hv; omega | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) hv).2; omega)
      (fun i v hv => by cases i with | zero => cases hv; omega | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2; omega)

theorem canonAt_app_nonDep {n : Nat} {Hs : List LJ}
    (sc : ScopeCtx n Hs) {a B : VExpr}
    (hnzB0 : ¬ Preterm.Occurs sc.freshZ (apartTerm (LeanLogic.bind (.var sc.freshZ) (scopeSubst sc.vars)) (sc.freshZ + 1) B).1) (d : Nat) :
    canonAt d [] (apartTerm (LeanLogic.bind (.var sc.freshZ) (scopeSubst sc.vars)) (sc.freshZ + 1) B).1 =
      canonAt d [] (sc.enc (B.inst a)) := by
  let z := sc.freshZ
  have hzPos := sc.freshZ_pos
  have hxsZ := sc.vars_bounds_freshZ
  have hxsZ1 : ∀ v ∈ sc.vars, 1 ≤ v ∧ v < z + 1 :=
    fun v hv => ⟨(hxsZ v hv).1, Nat.lt_succ_of_lt (hxsZ v hv).2⟩
  let a' := (apartTerm (scopeSubst sc.vars) (z + 1) a).1
  let nextHi := z + 1 + binderCount a
  let B_hi := (apartTerm (LeanLogic.bind (.var z) (scopeSubst sc.vars)) nextHi B).1
  have hnzHi : ¬ Preterm.Occurs z B_hi := fun ho =>
    hnzB0 (apartTerm_occurs_mono_shift (by omega) (Nat.lt_succ_self z) (fun _ h => h) B ho)
  have h1 : canonAt d [] (apartTerm (LeanLogic.bind (.var z) (scopeSubst sc.vars)) (z + 1) B).1 = canonAt d [] B_hi :=
    canonAt_apartTerm_eq B (fun _ _ _ => rfl)
      (fun i v hv => by cases i with | zero => cases hv; omega | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2; omega)
      (fun i v hv => by cases i with | zero => cases hv; omega | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2; omega)
  have h2 : canonAt d [] (substPreterm z a' B_hi) = canonAt d [] (apartTerm (scopeSubst sc.vars) sc.nextVar (B.inst a)).1 :=
    canonAt_substPreterm_inst (by omega) hxsZ hxsZ1 (by omega) (by omega) sc.vars_bounds d
  have h3 : canonAt d [] (apartTerm (scopeSubst sc.vars) sc.nextVar (B.inst a)).1 = canonAt d [] (sc.enc (B.inst a)) :=
    (canonAt_encTerm_eq_apartTerm sc.useHeight (B.inst a) (fun _ _ _ => rfl)
      (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_encBase i) hv).2)
      (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2)).symm
  exact h1.trans (by rw [← substPreterm_of_not_occurs hnzHi]; exact h2.trans h3)

def emitAppStepCore {hs : List Preterm} {U n : Nat} {Hs : List LJ} {f g a c A B : VExpr}
    (sc : ScopeCtx n Hs) (st : DAGState hs)
    (id0 : Nat) (h0 : NodeAt st id0 (mkEq world (num U) sc.G (sc.enc f) (sc.enc g) (sc.enc (.forallE A B))))
    (id1 : Nat) (h1 : NodeAt st id1 (mkEq world (num U) sc.G (sc.enc a) (sc.enc c) (sc.enc A)))
    (nextB : Nat) (hnextBGe : sc.freshZ + 1 ≤ nextB)
    (hbranch : (nextB = sc.freshZ + 1 ∧ ¬ Preterm.Occurs sc.freshZ
        (apartTerm (LeanLogic.bind (.var sc.freshZ) (scopeSubst sc.vars)) (sc.freshZ + 1) B).1) ∨
      nextB = sc.freshZ + 1 + binderCount a) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc (.app f a)) (sc.enc (.app g c)) (sc.enc (B.inst a))) := by
  let z := sc.freshZ
  let a' := (apartTerm (scopeSubst sc.vars) (z + 1) a).1
  let c' := (apartTerm (scopeSubst sc.vars) (z + 1) c).1
  let A_z := (apartTerm (scopeSubst sc.vars) (z + 1) A).1
  let B_z := (apartTerm (LeanLogic.bind (.var z) (scopeSubst sc.vars)) nextB B).1
  have hnvPos := sc.nextVar_pos
  have hnvGm := sc.nextVar_le_gMax
  have hnvFz := sc.nextVar_le_freshZ
  have hnvEb := sc.nextVar_le_encBase
  have hzPos : 1 ≤ z := sc.freshZ_pos
  have hxsZ : ∀ v ∈ sc.vars, 1 ≤ v ∧ v < z := sc.vars_bounds_freshZ
  have hxsZ1 : ∀ v ∈ sc.vars, 1 ≤ v ∧ v < z + 1 :=
    fun v hv => ⟨(hxsZ v hv).1, Nat.lt_succ_of_lt (hxsZ v hv).2⟩
  let need := max (sc.gMax - 1)
    (max (nextB + binderCount B - 1)
      (max (z + max (binderCount a) (max (binderCount c) (binderCount A)))
        (sc.encBase + max (binderCount f) (max (binderCount g) (max (binderCount a)
          (max (binderCount c) (max (binderCount (.forallE A B)) (binderCount (B.inst a)))))) - 1)))
  have hneedG : sc.gMax ≤ need + 1 := by
    have := Nat.le_max_left (sc.gMax - 1) (max (nextB + binderCount B - 1) (max (z + max (binderCount a) (max (binderCount c) (binderCount A))) (sc.encBase + max (binderCount f) (max (binderCount g) (max (binderCount a) (max (binderCount c) (max (binderCount (.forallE A B)) (binderCount (B.inst a)))))) - 1)))
    omega
  have hneedB : nextB + binderCount B ≤ need + 1 := by
    have h : nextB + binderCount B - 1 ≤ need :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    omega
  have hneedZ : z + max (binderCount a) (max (binderCount c) (binderCount A)) ≤ need :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hneedNV : sc.encBase + max (binderCount f) (max (binderCount g) (max (binderCount a)
      (max (binderCount c) (max (binderCount (.forallE A B)) (binderCount (B.inst a)))))) ≤ need + 1 := by
    have h : sc.encBase + max (binderCount f) (max (binderCount g) (max (binderCount a)
        (max (binderCount c) (max (binderCount (.forallE A B)) (binderCount (B.inst a)))))) - 1 ≤ need :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    omega
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
  have ha'Ty : ∀ cap, need ≤ cap → LHasType (pubCtx cap) a' exprSortIdx := fun cap hc =>
    apartTerm_hasType_total (by omega) (by omega)
      (scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩))
  have hc'Ty : ∀ cap, need ≤ cap → LHasType (pubCtx cap) c' exprSortIdx := fun cap hc =>
    apartTerm_hasType_total (by omega) (by omega)
      (scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩))
  have hAzTy : ∀ cap, need ≤ cap → LHasType (pubCtx cap) A_z exprSortIdx := fun cap hc =>
    apartTerm_hasType_total (by omega) (by omega)
      (scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩))
  have hBzTy : ∀ cap, need ≤ cap → LHasType (pubCtx cap) B_z exprSortIdx := fun cap hc => by
    refine apartTerm_hasType_total (by omega) (by omega) ?_
    rintro (_ | j)
    · exact .var (pubCtx_bound hzPos (by omega))
    · exact scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩) j
  have hPiTy : ∀ cap, need ≤ cap → LHasType (pubCtx cap) (mkPi (.var z) A_z B_z) exprSortIdx := fun cap hc =>
    hasType_mkPi (pubCtx_bound hzPos (by omega)) (hAzTy cap hc) (hBzTy cap hc)
  have hr0P := h0.preserve hext1
  let ⟨st2, id0', hlt0', hc0', hext0'⟩ := smartEqAlphaDAG st1 id0 hr0P.1 hr0P.2
    (sc.G_hasType st1.cap (by omega))
    (sc.enc_hasType st1.cap f (by omega))
    (sc.enc_hasType st1.cap g (by omega))
    (sc.enc_hasType st1.cap (.forallE A B) (by omega))
    (sc.enc_hasType st1.cap f (by omega))
    (sc.enc_hasType st1.cap g (by omega))
    (hPiTy st1.cap hcap1)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (canonEq_app_pi sc hnextBGe)
  have hr1P := h1.preserve (hext1.trans hext0')
  have hcap2 : need ≤ st2.cap := Nat.le_trans hcap1 hext0'.cap_le
  let ⟨st3, id1', hlt1', hc1', hext1'⟩ := smartEqAlphaDAG st2 id1 hr1P.1 hr1P.2
    (sc.G_hasType st2.cap (by omega))
    (sc.enc_hasType st2.cap a (by omega))
    (sc.enc_hasType st2.cap c (by omega))
    (sc.enc_hasType st2.cap A (by simp only [binderCount] at hneedNV; omega))
    (ha'Ty st2.cap hcap2) (hc'Ty st2.cap hcap2) (hAzTy st2.cap hcap2)
    (canonEq_encTerm_apartTerm sc.useHeight sc.vars_bounds_encBase hxsZ1 a)
    (canonEq_encTerm_apartTerm sc.useHeight sc.vars_bounds_encBase hxsZ1 c)
    (canonEq_encTerm_apartTerm sc.useHeight sc.vars_bounds_encBase hxsZ1 A)
  have hcap3 : need ≤ st3.cap := Nat.le_trans hcap2 hext1'.cap_le
  have hna : ¬ Preterm.Occurs z a' :=
    apartTerm_not_occurs_total (Nat.lt_succ_self z)
      (fun i ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) ho).2) a
  have hnc : ¬ Preterm.Occurs z c' :=
    apartTerm_not_occurs_total (Nat.lt_succ_self z)
      (fun i ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) ho).2) c
  have hnG : ¬ Preterm.Occurs z sc.G := sc.freshZ_not_occurs_G
  have hnA : ¬ Preterm.Occurs z A_z :=
    apartTerm_not_occurs_total (Nat.lt_succ_self z)
      (fun i ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) ho).2) A
  let R := substPreterm z a' B_z
  let hSubPack : Σ' (st4 : DAGState hs) (idSub : Nat) (hltSub : idSub < st4.dag.nodes.size)
      (_ : st4.concls[idSub]'(st4.valid.size_eq ▸ hltSub) = mkSubst (.var z) a' B_z R)
      (_ : LHasType (pubCtx st4.cap) R exprSortIdx)
      (_ : CanonEq R (sc.enc (B.inst a))), DAGExt st3 st4 :=
    if hnd : occursBool z B_z = false then by
      have hnzB : ¬ Preterm.Occurs z B_z := (occursBool_false_iff z B_z).mp hnd
      have hReq : R = B_z := substPreterm_of_not_occurs hnzB
      let ⟨st4, idF, hltF, hcF, hextF⟩ := emitSubstFreshDAG st3 hzPos (by omega)
        hna hnzB (ha'Ty st3.cap hcap3) (hBzTy st3.cap hcap3)
      have hcap4 : need ≤ st4.cap := Nat.le_trans hcap3 hextF.cap_le
      have hnzB0 : ¬ Preterm.Occurs z (apartTerm (LeanLogic.bind (.var z) (scopeSubst sc.vars)) (z + 1) B).1 :=
        fun ho => hnzB (apartTerm_occurs_mono_shift (Nat.lt_succ_self z) (by omega) (fun _ h => h) B ho)
      have hCan0 : ∀ d, canonAt d [] B_z = canonAt d [] (apartTerm (LeanLogic.bind (.var z) (scopeSubst sc.vars)) (z + 1) B).1 := fun d =>
        canonAt_apartTerm_eq B (fun _ _ _ => rfl)
          (fun i v hv => by cases i with | zero => cases hv; omega | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2; omega)
          (fun i v hv => by cases i with | zero => cases hv; omega | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2; omega)
      have hCanR : CanonEq R (sc.enc (B.inst a)) := by
        rw [hReq]
        intro d _ _
        exact (hCan0 d).trans (canonAt_app_nonDep sc hnzB0 d)
      exact ⟨st4, idF, hltF, hcF, hReq ▸ hBzTy st4.cap hcap4, hCanR, hextF⟩
    else by
      have hnbEq : nextB = z + 1 + binderCount a := by
        rcases hbranch with ⟨h1, hnz⟩ | h2
        · exfalso
          have hnz' : ¬ Preterm.Occurs z B_z := by simpa [B_z, h1] using hnz
          exact hnd ((occursBool_false_iff z B_z).mpr hnz')
        · exact h2
      have haVars : AllVarsIn 1 nextB a' := by
        rw [hnbEq]; exact apartTerm_allVarsIn_total (by omega) (scopeSubst_allVarsIn hxsZ1) a
      have hσVars : ∀ i, AllVarsIn 1 nextB (LeanLogic.bind (.var z) (scopeSubst sc.vars) i) := by
        rintro (_ | j)
        · exact ⟨hzPos, by omega⟩
        · exact scopeSubst_allVarsIn (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩) j
      have hσTy : ∀ cap i, nextB ≤ cap + 1 →
          LHasType (pubCtx cap) (LeanLogic.bind (.var z) (scopeSubst sc.vars) i) exprSortIdx := by
        intro cap i hc; cases i with
        | zero => exact .var (pubCtx_bound hzPos (by omega))
        | succ j => exact scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩) j
      have hσCase : ∀ i, LeanLogic.bind (.var z) (scopeSubst sc.vars) i = .var z ∨
          ¬ Preterm.Occurs z (LeanLogic.bind (.var z) (scopeSubst sc.vars) i) := by
        rintro (_ | j)
        · exact .inl rfl
        · exact .inr (fun ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) ho).2)
      let ⟨st4, idSub, hltSub, hcSub, hextSub⟩ := emitSubstApartDAG z a' hzPos hna B (by omega) haVars
        (fun cap hc => apartTerm_hasType_total (by omega) (by rw [hnbEq] at hc; omega)
          (scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩)))
        hσVars hσTy hσCase st3 (by omega)
      have hcap4 : need ≤ st4.cap := Nat.le_trans hcap3 hextSub.cap_le
      have hRty : LHasType (pubCtx st4.cap) R exprSortIdx := by
        refine substPreterm_apartTerm_hasType (by omega) (by omega) (by omega) ?_
        rintro (_ | j)
        · simp only [LeanLogic.bind, substPreterm, ↓reduceIte]; exact ha'Ty st4.cap hcap4
        · simp only [LeanLogic.bind]
          rw [substPreterm_of_not_occurs (fun ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) ho).2)]
          exact scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩) j
      have hCanR : CanonEq R (sc.enc (B.inst a)) :=
        canonEq_trans (canonEq_substPreterm_inst (by omega) hxsZ hxsZ1 (by omega) (by rw [hnbEq]) sc.vars_bounds)
          (canonEq_apartTerm_encTerm sc.useHeight sc.vars_bounds sc.vars_bounds_encBase (B.inst a))
      exact ⟨st4, idSub, hltSub, hcSub, hRty, hCanR, hextSub⟩
  let ⟨st4, idSub, hltSub, hcSub, hRty, hCanR, hextSub⟩ := hSubPack
  have hcap4 : need ≤ st4.cap := Nat.le_trans hcap3 hextSub.cap_le
  have hzCap : (pubCtx st4.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos (by omega)
  have hnR : ¬ Preterm.Occurs z R := substPreterm_not_occurs_self hna
  let ⟨st5, idApp, hltApp, hcApp, hextApp⟩ := st4.pushRule appEqAxIdx
    [.var z, world, num U, sc.G, sc.enc f, sc.enc g, a', c', A_z, B_z, R]
    [id0', id1', idSub]
    [mkEq world (num U) sc.G (sc.enc f) (sc.enc g) (mkPi (.var z) A_z B_z),
     mkEq world (num U) sc.G a' c' A_z,
     mkSubst (.var z) a' B_z R]
    (mkEq world (num U) sc.G (mkApp (sc.enc f) a') (mkApp (sc.enc g) c') R)
    (check_appEq (pubCtx_wf st4.cap) (pubCtx_ground st4.cap) hzCap
      (pubCtx_world_typed st4.cap) (hasType_num U)
      (sc.G_hasType st4.cap (by omega))
      (sc.enc_hasType st4.cap f (by omega))
      (sc.enc_hasType st4.cap g (by omega))
      (ha'Ty st4.cap hcap4) (hc'Ty st4.cap hcap4)
      (hAzTy st4.cap hcap4) (hBzTy st4.cap hcap4) hRty
      hnG hna hnc hnA hnR (.hyp rfl) (.hyp rfl) (.hyp rfl))
    (.cons (NodeAt.preserve ⟨hlt0', hc0'⟩ (hext1'.trans hextSub))
      (.cons (NodeAt.preserve ⟨hlt1', hc1'⟩ hextSub) (.cons ⟨hltSub, hcSub⟩ .nil)))
  have hcap5 : need ≤ st5.cap := Nat.le_trans hcap4 hextApp.cap_le
  have hRty5 : LHasType (pubCtx st5.cap) R exprSortIdx := hasType_pubCtx_mono hextApp.cap_le hRty
  let ⟨stAl, idAl, hltAl, hcAl, hextAl⟩ := smartEqAlphaDAG st5 idApp hltApp hcApp
    (sc.G_hasType st5.cap (by omega))
    (hasType_mkApp (sc.enc_hasType st5.cap f (by omega)) (ha'Ty st5.cap hcap5))
    (hasType_mkApp (sc.enc_hasType st5.cap g (by omega)) (hc'Ty st5.cap hcap5))
    hRty5
    (hasType_mkApp (sc.enc_hasType st5.cap f (by omega)) (sc.enc_hasType st5.cap a (by omega)))
    (hasType_mkApp (sc.enc_hasType st5.cap g (by omega)) (sc.enc_hasType st5.cap c (by omega)))
    (sc.enc_hasType st5.cap (B.inst a) (by omega))
    (fun d _ _ => by rw [canonAt_mkApp, canonAt_mkApp]; congr 1; exact (canonAt_encTerm_eq_apartTerm sc.useHeight a (fun _ _ _ => rfl) (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_encBase i) hv).2) (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ1 i) hv).2)).symm)
    (fun d _ _ => by rw [canonAt_mkApp, canonAt_mkApp]; congr 1; exact (canonAt_encTerm_eq_apartTerm sc.useHeight c (fun _ _ _ => rfl) (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_encBase i) hv).2) (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ1 i) hv).2)).symm)
    hCanR
  have hconcl : mkEq world (num U) sc.G (mkApp (sc.enc f) (sc.enc a)) (mkApp (sc.enc g) (sc.enc c)) (sc.enc (B.inst a)) =
      mkEq world (num U) sc.G (sc.enc (.app f a)) (sc.enc (.app g c)) (sc.enc (B.inst a)) := by
    simp only [ScopeCtx.enc, encTerm_app]
  exact hconcl ▸ DAGRes.mk stAl idAl hltAl hcAl
    (hext1.trans (hext0'.trans (hext1'.trans (hextSub.trans (hextApp.trans hextAl)))))

def emitAppStepFallback {hs : List Preterm} {U n : Nat} {Hs : List LJ} {f g a c A B : VExpr}
    (sc : ScopeCtx n Hs) (st : DAGState hs)
    (id0 : Nat) (h0 : NodeAt st id0 (mkEq world (num U) sc.G (sc.enc f) (sc.enc g) (sc.enc (.forallE A B))))
    (id1 : Nat) (h1 : NodeAt st id1 (mkEq world (num U) sc.G (sc.enc a) (sc.enc c) (sc.enc A))) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc (.app f a)) (sc.enc (.app g c)) (sc.enc (B.inst a))) :=
  let B_z0 := (apartTerm (LeanLogic.bind (.var sc.freshZ) (scopeSubst sc.vars)) (sc.freshZ + 1) B).1
  if hnd0 : occursBool sc.freshZ B_z0 = false then
    emitAppStepCore sc st id0 h0 id1 h1 (sc.freshZ + 1) (Nat.le_refl _)
      (.inl ⟨rfl, (occursBool_false_iff sc.freshZ B_z0).mp hnd0⟩)
  else
    emitAppStepCore sc st id0 h0 id1 h1 (sc.freshZ + 1 + binderCount a) (Nat.le_add_right _ _) (.inr rfl)

/-- Zero-`eqAlpha` fast path for `appEq` in fixed-band height-numbered mode (`sc.useHeight = true`):
peels the outer height-numbered binder `z0 := sc.exprStart + max (binderCount A) (binderCount B)`
directly without renaming either premise or conclusion.
- Non-dependent (`z0 ∉ B_enc`, `binderCount a, c ≤ max (bc A) (bc B)`): 2 nodes (`substFresh` + `appEq`).
- Dependent with binder-free argument (`binderCount a = 0`, `binderCount c ≤ max (bc A) (bc B)`):
  `emitSubstEncH` + `appEq`, zero `eqAlpha` / `alphaPiRename` / `alphaTrans`. -/
def emitAppStep {hs : List Preterm} {U n : Nat} {Hs : List LJ} {f g a c A B : VExpr}
    (sc : ScopeCtx n Hs) (st : DAGState hs)
    (id0 : Nat) (h0 : NodeAt st id0 (mkEq world (num U) sc.G (sc.enc f) (sc.enc g) (sc.enc (.forallE A B))))
    (id1 : Nat) (h1 : NodeAt st id1 (mkEq world (num U) sc.G (sc.enc a) (sc.enc c) (sc.enc A))) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc (.app f a)) (sc.enc (.app g c)) (sc.enc (B.inst a))) :=
  if hH : sc.useHeight = true then
    let z0 := sc.exprStart + max (binderCount A) (binderCount B)
    let hnotG? : Option (PLift (¬ Preterm.Occurs z0 sc.G)) :=
      if h2g : sc.gMax ≤ z0 then
        some ⟨fun ho => Nat.not_lt_of_ge h2g (allVarsIn_bounds sc.G_allVarsIn ho).2⟩
      else if h3g : occursBool z0 sc.G = false then
        some ⟨(occursBool_false_iff z0 sc.G).mp h3g⟩
      else none
    match hnotG? with
    | some ⟨hnG⟩ =>
        if hbc : binderCount a ≤ max (binderCount A) (binderCount B) ∧
            binderCount c ≤ max (binderCount A) (binderCount B) then
          let B_enc := encH (LeanLogic.bind (.var z0) (scopeSubst sc.vars)) sc.exprStart B
          if hnd : occursBool z0 B_enc = false then by
            have hnvPos := sc.nextVar_pos
            have hnvEs := sc.nextVar_le_exprStart
            have hnvGm := sc.nextVar_le_gMax
            have hEbEq : sc.encBase = sc.exprStart := by
              simp [ScopeCtx.encBase, ScopeCtxRaw.encBase, ScopeCtx.useHeight, ScopeCtx.exprStart] at hH ⊢; simp [hH]
            have hPiDef : sc.enc (.forallE A B) = mkPi (.var z0) (sc.enc A) B_enc := by
              rw [ScopeCtx.enc, hH, hEbEq, encTerm_true, encH, ScopeCtx.enc, hH, hEbEq, encTerm_true]
            have hna : ¬ Preterm.Occurs z0 (sc.enc a) := fun ho =>
              have h := (allVarsIn_bounds (sc.enc_allVarsIn a) ho).2; by omega
            have hnc : ¬ Preterm.Occurs z0 (sc.enc c) := fun ho =>
              have h := (allVarsIn_bounds (sc.enc_allVarsIn c) ho).2; by omega
            have hnA : ¬ Preterm.Occurs z0 (sc.enc A) := fun ho =>
              have h := (allVarsIn_bounds (sc.enc_allVarsIn A) ho).2; by omega
            let need := max (sc.gMax - 1) (max z0 (sc.exprStart + max (binderCount f) (binderCount g) - 1))
            have hnzB : ¬ Preterm.Occurs z0 B_enc := (occursBool_false_iff z0 B_enc).mp hnd
            have hInstEq := encH_inst_of_not_occurs (a := a) hnzB
            have hBencEq : B_enc = sc.enc (B.inst a) := by
              rw [ScopeCtx.enc, hH, hEbEq, encTerm_true]; exact hInstEq.2
            let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
            have hzLe1 : z0 ≤ st1.cap := by simp only [need] at hcap1; omega
            have hBTy1 : LHasType (pubCtx st1.cap) B_enc exprSortIdx := by
              refine encH_hasType (by omega) (by omega) ?_
              rintro (_ | j)
              · exact .var (pubCtx_bound (by omega) hzLe1)
              · exact scopeSubst_hasType (fun v hv => ⟨(sc.vars_bounds v hv).1,
                  by have := (sc.vars_bounds v hv).2; omega⟩) j
            let ⟨st2, idSub, hltSub, hcSub, hextSub⟩ :=
              emitSubstFreshDAG (a' := sc.enc a) (eB := B_enc) st1 (by omega) hzLe1 hna hnzB
                (sc.enc_hasType st1.cap a (by omega)) hBTy1
            have hcap2 : need ≤ st2.cap := Nat.le_trans hcap1 hextSub.cap_le
            have hzLe2 : z0 ≤ st2.cap := by simp only [need] at hcap2; omega
            have hSubEq : substPreterm z0 (sc.enc a) B_enc = B_enc := substPreterm_of_not_occurs hnzB
            have hcSub' : st2.concls[idSub]'(st2.valid.size_eq ▸ hltSub) = mkSubst (.var z0) (sc.enc a) B_enc B_enc := by
              rw [hcSub, hSubEq]
            have h0' := h0.preserve (hext1.trans hextSub)
            have h1' := h1.preserve (hext1.trans hextSub)
            have hBTy2 : LHasType (pubCtx st2.cap) B_enc exprSortIdx := hasType_pubCtx_mono hextSub.cap_le hBTy1
            let ⟨st3, idApp, hltApp, hcApp, hextApp⟩ := st2.pushRule appEqAxIdx
              [.var z0, world, num U, sc.G, sc.enc f, sc.enc g, sc.enc a, sc.enc c, sc.enc A, B_enc, B_enc]
              [id0, id1, idSub]
              [mkEq world (num U) sc.G (sc.enc f) (sc.enc g) (mkPi (.var z0) (sc.enc A) B_enc),
               mkEq world (num U) sc.G (sc.enc a) (sc.enc c) (sc.enc A),
               mkSubst (.var z0) (sc.enc a) B_enc B_enc]
              (mkEq world (num U) sc.G (mkApp (sc.enc f) (sc.enc a)) (mkApp (sc.enc g) (sc.enc c)) B_enc)
              (check_appEq (pubCtx_wf st2.cap) (pubCtx_ground st2.cap) (pubCtx_bound (by omega) hzLe2)
                (pubCtx_world_typed st2.cap) (hasType_num U)
                (sc.G_hasType st2.cap (by simp only [need] at hcap2; omega))
                (sc.enc_hasType st2.cap f (by simp only [need] at hcap2; omega))
                (sc.enc_hasType st2.cap g (by simp only [need] at hcap2; omega))
                (sc.enc_hasType st2.cap a (by omega))
                (sc.enc_hasType st2.cap c (by omega))
                (sc.enc_hasType st2.cap A (by omega))
                hBTy2 hBTy2 hnG hna hnc hnA hnzB (.hyp rfl) (.hyp rfl) (.hyp rfl))
              (.cons ⟨h0'.1, h0'.2.trans (congrArg (mkEq world (num U) sc.G (sc.enc f) (sc.enc g)) hPiDef)⟩
                (.cons h1' (.cons ⟨hltSub, hcSub'⟩ .nil)))
            have hconcl : mkEq world (num U) sc.G (mkApp (sc.enc f) (sc.enc a)) (mkApp (sc.enc g) (sc.enc c)) B_enc =
                mkEq world (num U) sc.G (sc.enc (.app f a)) (sc.enc (.app g c)) (sc.enc (B.inst a)) := by
              rw [hBencEq]; rfl
            exact hconcl ▸ DAGRes.mk st3 idApp hltApp hcApp (hext1.trans (hextSub.trans hextApp))
          else if hba0 : binderCount a = 0 then by
            have hnvPos := sc.nextVar_pos
            have hnvEs := sc.nextVar_le_exprStart
            have hnvGm := sc.nextVar_le_gMax
            have hEbEq : sc.encBase = sc.exprStart := by
              simp [ScopeCtx.encBase, ScopeCtxRaw.encBase, ScopeCtx.useHeight, ScopeCtx.exprStart] at hH ⊢; simp [hH]
            have hPiDef : sc.enc (.forallE A B) = mkPi (.var z0) (sc.enc A) B_enc := by
              rw [ScopeCtx.enc, hH, hEbEq, encTerm_true, encH, ScopeCtx.enc, hH, hEbEq, encTerm_true]
            have haTight : AllVarsIn 1 sc.nextVar (sc.enc a) := by
              have h := sc.enc_allVarsIn_tight a; simpa [hba0] using h
            have hna : ¬ Preterm.Occurs z0 (sc.enc a) := fun ho =>
              have h := (allVarsIn_bounds haTight ho).2; by omega
            have hnc : ¬ Preterm.Occurs z0 (sc.enc c) := fun ho =>
              have h := (allVarsIn_bounds (sc.enc_allVarsIn c) ho).2; by omega
            have hnA : ¬ Preterm.Occurs z0 (sc.enc A) := fun ho =>
              have h := (allVarsIn_bounds (sc.enc_allVarsIn A) ho).2; by omega
            let need := max (sc.gMax - 1) (max z0 (sc.exprStart + max (binderCount f) (binderCount g) - 1))
            let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
            have hzLe1 : z0 ≤ st1.cap := by simp only [need] at hcap1; omega
            have haNo : NoVarsIn sc.exprStart (sc.exprStart + binderCount B) (sc.enc a) := fun v hv =>
              .inl (by have := (allVarsIn_bounds haTight hv).2; omega)
            have hσNo : ∀ i, NoVarsIn sc.exprStart (sc.exprStart + binderCount B) (LeanLogic.bind (.var z0) (scopeSubst sc.vars) i) := by
              rintro (_ | j) v hv
              · simp only [LeanLogic.bind] at hv; cases hv; exact .inr (by omega)
              · exact .inl (by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) hv).2; omega)
            have hσTy1 : ∀ i, LHasType (pubCtx st1.cap) (LeanLogic.bind (.var z0) (scopeSubst sc.vars) i) exprSortIdx := by
              rintro (_ | j)
              · exact .var (pubCtx_bound (by omega) hzLe1)
              · exact scopeSubst_hasType (fun v hv => ⟨(sc.vars_bounds v hv).1,
                  by have := (sc.vars_bounds v hv).2; omega⟩) j
            have hσCase : ∀ i, LeanLogic.bind (.var z0) (scopeSubst sc.vars) i = .var z0 ∨
                ¬ Preterm.Occurs z0 (LeanLogic.bind (.var z0) (scopeSubst sc.vars) i) := by
              rintro (_ | j)
              · exact .inl rfl
              · exact .inr (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) ho).2; omega)
            let ⟨st2, idSub, hltSub, hcSub, hextSub⟩ := emitSubstEncH z0 sc.exprStart (sc.enc a)
              (by omega) (by omega) hna B (.inr (by omega)) haNo hσNo hσCase st1 hzLe1 (by omega)
              (sc.enc_hasType st1.cap a (by omega)) hσTy1
            have hcap2 : need ≤ st2.cap := Nat.le_trans hcap1 hextSub.cap_le
            have hzLe2 : z0 ≤ st2.cap := by simp only [need] at hcap2; omega
            have hSubEq : substPreterm z0 (sc.enc a) B_enc = sc.enc (B.inst a) := by
              rw [ScopeCtx.enc, hH, hEbEq, encTerm_true, ScopeCtx.enc, hH, hEbEq, encTerm_true]
              exact substPreterm_encH_eq_inst hba0
                (fun v hv => ⟨(sc.vars_bounds v hv).1, by have := (sc.vars_bounds v hv).2; omega⟩) (.inr (by omega))
            have hcSub' : st2.concls[idSub]'(st2.valid.size_eq ▸ hltSub) =
                mkSubst (.var z0) (sc.enc a) B_enc (sc.enc (B.inst a)) := by
              rw [hcSub, hSubEq]
            have h0' := h0.preserve (hext1.trans hextSub)
            have h1' := h1.preserve (hext1.trans hextSub)
            have hBTy2 : LHasType (pubCtx st2.cap) B_enc exprSortIdx :=
              encH_hasType (by omega) (by omega) (fun i => hasType_pubCtx_mono hextSub.cap_le (hσTy1 i))
            have hRTy2 : LHasType (pubCtx st2.cap) (sc.enc (B.inst a)) exprSortIdx := by
              have hbcInst : binderCount (B.inst a) = binderCount B := binderCount_instN_zero hba0 B 0
              exact sc.enc_hasType st2.cap (B.inst a) (by omega)
            have hnR : ¬ Preterm.Occurs z0 (sc.enc (B.inst a)) :=
              hSubEq ▸ substPreterm_not_occurs_self hna
            let ⟨st3, idApp, hltApp, hcApp, hextApp⟩ := st2.pushRule appEqAxIdx
              [.var z0, world, num U, sc.G, sc.enc f, sc.enc g, sc.enc a, sc.enc c, sc.enc A, B_enc, sc.enc (B.inst a)]
              [id0, id1, idSub]
              [mkEq world (num U) sc.G (sc.enc f) (sc.enc g) (mkPi (.var z0) (sc.enc A) B_enc),
               mkEq world (num U) sc.G (sc.enc a) (sc.enc c) (sc.enc A),
               mkSubst (.var z0) (sc.enc a) B_enc (sc.enc (B.inst a))]
              (mkEq world (num U) sc.G (mkApp (sc.enc f) (sc.enc a)) (mkApp (sc.enc g) (sc.enc c)) (sc.enc (B.inst a)))
              (check_appEq (pubCtx_wf st2.cap) (pubCtx_ground st2.cap) (pubCtx_bound (by omega) hzLe2)
                (pubCtx_world_typed st2.cap) (hasType_num U)
                (sc.G_hasType st2.cap (by simp only [need] at hcap2; omega))
                (sc.enc_hasType st2.cap f (by simp only [need] at hcap2; omega))
                (sc.enc_hasType st2.cap g (by simp only [need] at hcap2; omega))
                (sc.enc_hasType st2.cap a (by omega))
                (sc.enc_hasType st2.cap c (by omega))
                (sc.enc_hasType st2.cap A (by omega))
                hBTy2 hRTy2 hnG hna hnc hnA hnR (.hyp rfl) (.hyp rfl) (.hyp rfl))
              (.cons ⟨h0'.1, h0'.2.trans (congrArg (mkEq world (num U) sc.G (sc.enc f) (sc.enc g)) hPiDef)⟩
                (.cons h1' (.cons ⟨hltSub, hcSub'⟩ .nil)))
            exact DAGRes.mk st3 idApp hltApp hcApp (hext1.trans (hextSub.trans hextApp))
          else
            emitAppStepFallback sc st id0 h0 id1 h1
        else
          emitAppStepFallback sc st id0 h0 id1 h1
    | none =>
        emitAppStepFallback sc st id0 h0 id1 h1
  else
    emitAppStepFallback sc st id0 h0 id1 h1

/-- Step helper for Rule 5 (`Lam`, linear in `st`). -/
def emitLamStep {hs : List Preterm} {U n : Nat} {Hs : List LJ} {A C b d B : VExpr} {u : VLevel}
    (sc : ScopeCtx n Hs) (st : DAGState hs)
    (id0 : Nat) (h0 : NodeAt st id0 (mkEq world (num U) sc.G (sc.enc A) (sc.enc C) (sc.enc (.sort u))))
    (id1 : Nat) (h1 : NodeAt st id1 (mkEq world (num U) (sc.push A).G ((sc.push A).enc b) ((sc.push A).enc d) ((sc.push A).enc B))) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc (.lam A b)) (sc.enc (.lam C d)) (sc.enc (.forallE A B))) := by
  let z := sc.freshZ
  let es := sc.pushExprStart
  let A_enc := encTerm sc.useHeight (scopeSubst sc.vars) es A
  let C_enc := encTerm sc.useHeight (scopeSubst sc.vars) es C
  let sc' := sc.push A
  have hnvPos := sc.nextVar_pos
  have hnvEs := sc.nextVar_le_exprStart
  have hnvEb := sc.nextVar_le_encBase
  have hnvGm := sc.nextVar_le_gMax
  have hnvFz := sc.nextVar_le_freshZ
  have hzPos := sc.freshZ_pos
  have hfzLt := sc.freshZ_lt_pushExprStart
  have hxsZ := sc.vars_bounds_freshZ
  have hxsEs : ∀ v ∈ sc.vars, 1 ≤ v ∧ v < es :=
    fun v hv => ⟨(hxsZ v hv).1, Nat.lt_trans (hxsZ v hv).2 hfzLt⟩
  have hsc'EbPos := sc'.encBase_pos
  have hsc'NvEb := sc'.nextVar_le_encBase
  let need := max (sc'.gMax - 1)
    (max (es + max (binderCount C) (max (binderCount b) (max (binderCount d) (binderCount B))) - 1)
      (max (sc'.encBase + max (binderCount b) (max (binderCount d) (binderCount B)) - 1)
        (sc.encBase + max (binderCount (.lam A b)) (max (binderCount (.lam C d)) (binderCount (.forallE A B))) - 1)))
  have hneedGm : sc'.gMax ≤ need + 1 := by
    have := Nat.le_max_left (sc'.gMax - 1) (max (es + max (binderCount C) (max (binderCount b) (max (binderCount d) (binderCount B))) - 1) (max (sc'.encBase + max (binderCount b) (max (binderCount d) (binderCount B)) - 1) (sc.encBase + max (binderCount (.lam A b)) (max (binderCount (.lam C d)) (binderCount (.forallE A B))) - 1)))
    omega
  have hneedEs : es + max (binderCount C) (max (binderCount b) (max (binderCount d) (binderCount B))) ≤ need + 1 := by
    have h : es + max (binderCount C) (max (binderCount b) (max (binderCount d) (binderCount B))) - 1 ≤ need :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    omega
  have hneedSc' : sc'.encBase + max (binderCount b) (max (binderCount d) (binderCount B)) ≤ need + 1 := by
    have h : sc'.encBase + max (binderCount b) (max (binderCount d) (binderCount B)) - 1 ≤ need :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    omega
  have hneedSc : sc.encBase + max (binderCount (.lam A b)) (max (binderCount (.lam C d)) (binderCount (.forallE A B))) ≤ need + 1 := by
    have h : sc.encBase + max (binderCount (.lam A b)) (max (binderCount (.lam C d)) (binderCount (.forallE A B))) - 1 ≤ need :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    omega
  have hgmSc : sc.gMax ≤ sc'.gMax := Nat.le_max_left _ _
  have hgmZ : z + 1 ≤ sc'.gMax := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
  have hAty : ∀ cap, need ≤ cap → LHasType (pubCtx cap) A_enc exprSortIdx := fun cap hc =>
    encTerm_hasType_tight sc.useHeight (by omega) (by
      by_cases h0 : binderCount A = 0
      · exact .inl h0
      · right
        have hgm : sc'.gMax = max sc.gMax (max (z + 1) (if binderCount A = 0 then sc.nextVar else es + binderCount A)) := rfl
        simp only [h0, ↓reduceIte] at hgm; omega)
      (scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩))
  have hCty : ∀ cap, need ≤ cap → LHasType (pubCtx cap) C_enc exprSortIdx := fun cap hc =>
    encTerm_hasType sc.useHeight (by omega) (by omega)
      (scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩))
  have hr0P := h0.preserve hext1
  let ⟨st2, id0', hlt0', hc0', hext0'⟩ := smartEqAlphaDAG st1 id0 hr0P.1 hr0P.2
    (sc.G_hasType st1.cap (by omega))
    (sc.enc_hasType st1.cap A (by simp only [binderCount] at hneedSc; omega))
    (sc.enc_hasType st1.cap C (by simp only [binderCount] at hneedSc; omega))
    (hasType_mkUniv (hasType_level u))
    (hAty st1.cap hcap1) (hCty st1.cap hcap1)
    (hasType_mkUniv (hasType_level u))
    (canonEq_encTerm_encTerm sc.useHeight sc.useHeight sc.vars_bounds_encBase hxsEs A)
    (canonEq_encTerm_encTerm sc.useHeight sc.useHeight sc.vars_bounds_encBase hxsEs C)
    (fun _ _ _ => rfl)
  have hcap2 : need ≤ st2.cap := Nat.le_trans hcap1 hext0'.cap_le
  have hzCap : (pubCtx st2.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos (by omega)
  have hnG : ¬ Preterm.Occurs z sc.G := sc.freshZ_not_occurs_G
  have hnA : ¬ Preterm.Occurs z A_enc :=
    encTerm_not_occurs sc.useHeight hfzLt
      (fun i ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) ho).2)
  have hnC : ¬ Preterm.Occurs z C_enc :=
    encTerm_not_occurs sc.useHeight hfzLt
      (fun i ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) ho).2)
  let ⟨st3, idLam, hltLam, hcLam, hextLam⟩ := st2.pushRule lamEqAxIdx
    [.var z, world, num U, sc.G, A_enc, C_enc, sc'.enc b, sc'.enc d, sc'.enc B, level u]
    [id0', id1]
    [mkEq world (num U) sc.G A_enc C_enc (mkUniv (level u)),
     mkEq world (num U) (mkPush sc.G (.var z) A_enc) (sc'.enc b) (sc'.enc d) (sc'.enc B)]
    (mkEq world (num U) sc.G (mkLam (.var z) A_enc (sc'.enc b))
      (mkLam (.var z) C_enc (sc'.enc d)) (mkPi (.var z) A_enc (sc'.enc B)))
    (check_lamEq (pubCtx_wf st2.cap) (pubCtx_ground st2.cap) hzCap
      (pubCtx_world_typed st2.cap) (hasType_num U)
      (sc.G_hasType st2.cap (by omega))
      (hAty st2.cap hcap2) (hCty st2.cap hcap2)
      (sc'.enc_hasType st2.cap b (by omega))
      (sc'.enc_hasType st2.cap d (by omega))
      (sc'.enc_hasType st2.cap B (by omega))
      (hasType_level u) hnG hnA hnC (.hyp rfl) (.hyp rfl))
    (.cons ⟨hlt0', hc0'⟩ (.cons (h1.preserve (hext1.trans hext0')) .nil))
  have hcap3 : need ≤ st3.cap := Nat.le_trans hcap2 hextLam.cap_le
  have hzCap3 : (pubCtx st3.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos (by omega)
  have hsc'V : scopeSubst sc'.vars = LeanLogic.bind (.var z) (scopeSubst sc.vars) := by
    funext i; cases i <;> simp [sc', z, ScopeCtx.push_vars, scopeSubst, LeanLogic.bind]
  have hLamCan : ∀ (A0 : VExpr) (eA0 : Preterm),
      eA0 = encTerm sc.useHeight (scopeSubst sc.vars) es A0 → ∀ (body : VExpr),
      CanonEq (mkLam (.var z) eA0 (sc'.enc body)) (sc.enc (.lam A0 body)) := by
    intro A0 eA0 heA0 body d' _ _
    conv_rhs =>
      rw [ScopeCtx.enc, canonAt_encTerm_eq_apartTerm sc.useHeight (.lam A0 body) (fun _ _ _ => rfl)
        (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_encBase i) hv).2)
        (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2)]
    simp only [apartTerm_lam_eq, heA0, ScopeCtx.enc, hsc'V, sc', ScopeCtx.push_useHeight]
    rw [canonAt_mkLam, canonAt_mkLam]
    congr 1
    · exact canonAt_encTerm_eq_apartTerm sc.useHeight A0 (fun _ _ _ => rfl)
        (fun i v hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsEs i) hv).2; omega)
        (fun i v hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2; omega)
    · exact canonAt_encTerm_eq_apartTerm sc.useHeight body
        (fun d'' i _ => by
          cases i with
          | zero => simp [LeanLogic.bind, canonAt_var, substEnv]
          | succ j =>
              simp only [LeanLogic.bind]
              rw [canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) ho).2; omega),
                  canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) ho).2; omega)])
        (fun i v hv => by
          have hle := (sc.push A).nextVar_le_encBase
          have hnv' : (sc.push A).nextVar = z + 1 := rfl
          cases i with
          | zero => cases hv; omega
          | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2; omega)
        (fun i v hv => by cases i with | zero => cases hv; omega | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) hv).2; omega)
  have hPiCan : CanonEq (mkPi (.var z) A_enc (sc'.enc B)) (sc.enc (.forallE A B)) := by
    intro d' _ _
    conv_rhs =>
      rw [ScopeCtx.enc, canonAt_encTerm_eq_apartTerm sc.useHeight (.forallE A B) (fun _ _ _ => rfl)
        (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_encBase i) hv).2)
        (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2)]
    simp only [apartTerm_pi_eq, ScopeCtx.enc, hsc'V, sc', ScopeCtx.push_useHeight]
    rw [canonAt_mkPi, canonAt_mkPi]
    congr 1
    · exact canonAt_encTerm_eq_apartTerm sc.useHeight A (fun _ _ _ => rfl)
        (fun i v hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsEs i) hv).2; omega)
        (fun i v hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2; omega)
    · exact canonAt_encTerm_eq_apartTerm sc.useHeight B
        (fun d'' i _ => by
          cases i with
          | zero => simp [LeanLogic.bind, canonAt_var, substEnv]
          | succ j =>
              simp only [LeanLogic.bind]
              rw [canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) ho).2; omega),
                  canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) ho).2; omega)])
        (fun i v hv => by
          have hle := (sc.push A).nextVar_le_encBase
          have hnv' : (sc.push A).nextVar = z + 1 := rfl
          cases i with
          | zero => cases hv; omega
          | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2; omega)
        (fun i v hv => by cases i with | zero => cases hv; omega | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) hv).2; omega)
  let ⟨stAl, idAl, hltAl, hcAl, hextAl⟩ := smartEqAlphaDAG st3 idLam hltLam hcLam
    (sc.G_hasType st3.cap (by omega))
    (hasType_mkLam hzCap3 (hAty st3.cap hcap3) (sc'.enc_hasType st3.cap b (by omega)))
    (hasType_mkLam hzCap3 (hCty st3.cap hcap3) (sc'.enc_hasType st3.cap d (by omega)))
    (hasType_mkPi hzCap3 (hAty st3.cap hcap3) (sc'.enc_hasType st3.cap B (by omega)))
    (sc.enc_hasType st3.cap (.lam A b) (by omega))
    (sc.enc_hasType st3.cap (.lam C d) (by omega))
    (sc.enc_hasType st3.cap (.forallE A B) (by omega))
    (hLamCan A A_enc rfl b)
    (hLamCan C C_enc rfl d)
    hPiCan
  exact DAGRes.mk stAl idAl hltAl hcAl
    (hext1.trans (hext0'.trans (hextLam.trans hextAl)))

/-- Step helper for Rule 6 (`Pi`, linear in `st`). -/
def emitPiStep {hs : List Preterm} {U n : Nat} {Hs : List LJ} {A C b d : VExpr} {u v : VLevel}
    (sc : ScopeCtx n Hs) (st : DAGState hs)
    (id0 : Nat) (h0 : NodeAt st id0 (mkEq world (num U) sc.G (sc.enc A) (sc.enc C) (sc.enc (.sort u))))
    (id1 : Nat) (h1 : NodeAt st id1 (mkEq world (num U) (sc.push A).G ((sc.push A).enc b) ((sc.push A).enc d) ((sc.push A).enc (.sort v)))) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc (.forallE A b)) (sc.enc (.forallE C d)) (sc.enc (.sort (.imax u v)))) := by
  let z := sc.freshZ
  let es := sc.pushExprStart
  let A_enc := encTerm sc.useHeight (scopeSubst sc.vars) es A
  let C_enc := encTerm sc.useHeight (scopeSubst sc.vars) es C
  let sc' := sc.push A
  have hnvPos := sc.nextVar_pos
  have hnvEs := sc.nextVar_le_exprStart
  have hnvEb := sc.nextVar_le_encBase
  have hnvGm := sc.nextVar_le_gMax
  have hnvFz := sc.nextVar_le_freshZ
  have hzPos := sc.freshZ_pos
  have hfzLt := sc.freshZ_lt_pushExprStart
  have hxsZ := sc.vars_bounds_freshZ
  have hxsEs : ∀ v ∈ sc.vars, 1 ≤ v ∧ v < es :=
    fun v hv => ⟨(hxsZ v hv).1, Nat.lt_trans (hxsZ v hv).2 hfzLt⟩
  have hsc'EbPos := sc'.encBase_pos
  have hsc'NvEb := sc'.nextVar_le_encBase
  let need := max (sc'.gMax - 1)
    (max (es + max (binderCount C) (max (binderCount b) (binderCount d)) - 1)
      (max (sc'.encBase + max (binderCount b) (binderCount d) - 1)
        (sc.encBase + max (binderCount (.forallE A b)) (binderCount (.forallE C d)) - 1)))
  have hneedGm : sc'.gMax ≤ need + 1 := by
    have := Nat.le_max_left (sc'.gMax - 1) (max (es + max (binderCount C) (max (binderCount b) (binderCount d)) - 1) (max (sc'.encBase + max (binderCount b) (binderCount d) - 1) (sc.encBase + max (binderCount (.forallE A b)) (binderCount (.forallE C d)) - 1)))
    omega
  have hneedEs : es + max (binderCount C) (max (binderCount b) (binderCount d)) ≤ need + 1 := by
    have h : es + max (binderCount C) (max (binderCount b) (binderCount d)) - 1 ≤ need :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    omega
  have hneedSc' : sc'.encBase + max (binderCount b) (binderCount d) ≤ need + 1 := by
    have h : sc'.encBase + max (binderCount b) (binderCount d) - 1 ≤ need :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    omega
  have hneedSc : sc.encBase + max (binderCount (.forallE A b)) (binderCount (.forallE C d)) ≤ need + 1 := by
    have h : sc.encBase + max (binderCount (.forallE A b)) (binderCount (.forallE C d)) - 1 ≤ need :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    omega
  have hgmSc : sc.gMax ≤ sc'.gMax := Nat.le_max_left _ _
  have hgmZ : z + 1 ≤ sc'.gMax := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
  have hAty : ∀ cap, need ≤ cap → LHasType (pubCtx cap) A_enc exprSortIdx := fun cap hc =>
    encTerm_hasType_tight sc.useHeight (by omega) (by
      by_cases h0 : binderCount A = 0
      · exact .inl h0
      · right
        have hgm : sc'.gMax = max sc.gMax (max (z + 1) (if binderCount A = 0 then sc.nextVar else es + binderCount A)) := rfl
        simp only [h0, ↓reduceIte] at hgm; omega)
      (scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩))
  have hCty : ∀ cap, need ≤ cap → LHasType (pubCtx cap) C_enc exprSortIdx := fun cap hc =>
    encTerm_hasType sc.useHeight (by omega) (by omega)
      (scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩))
  have hr0P := h0.preserve hext1
  let ⟨st2, id0', hlt0', hc0', hext0'⟩ := smartEqAlphaDAG st1 id0 hr0P.1 hr0P.2
    (sc.G_hasType st1.cap (by omega))
    (sc.enc_hasType st1.cap A (by simp only [binderCount] at hneedSc; omega))
    (sc.enc_hasType st1.cap C (by simp only [binderCount] at hneedSc; omega))
    (hasType_mkUniv (hasType_level u))
    (hAty st1.cap hcap1) (hCty st1.cap hcap1)
    (hasType_mkUniv (hasType_level u))
    (canonEq_encTerm_encTerm sc.useHeight sc.useHeight sc.vars_bounds_encBase hxsEs A)
    (canonEq_encTerm_encTerm sc.useHeight sc.useHeight sc.vars_bounds_encBase hxsEs C)
    (fun _ _ _ => rfl)
  have hcap2 : need ≤ st2.cap := Nat.le_trans hcap1 hext0'.cap_le
  have hzCap : (pubCtx st2.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos (by omega)
  have hnG : ¬ Preterm.Occurs z sc.G := sc.freshZ_not_occurs_G
  have hnA : ¬ Preterm.Occurs z A_enc :=
    encTerm_not_occurs sc.useHeight hfzLt
      (fun i ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) ho).2)
  have hnC : ¬ Preterm.Occurs z C_enc :=
    encTerm_not_occurs sc.useHeight hfzLt
      (fun i ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) ho).2)
  let ⟨st3, idPi, hltPi, hcPi, hextPi⟩ := st2.pushRule piEqAxIdx
    [.var z, world, num U, sc.G, A_enc, C_enc, sc'.enc b, sc'.enc d, level u, level v]
    [id0', id1]
    [mkEq world (num U) sc.G A_enc C_enc (mkUniv (level u)),
     mkEq world (num U) (mkPush sc.G (.var z) A_enc) (sc'.enc b) (sc'.enc d) (mkUniv (level v))]
    (mkEq world (num U) sc.G (mkPi (.var z) A_enc (sc'.enc b))
      (mkPi (.var z) C_enc (sc'.enc d)) (mkUniv (mkImax (level u) (level v))))
    (check_piEq (pubCtx_wf st2.cap) (pubCtx_ground st2.cap) hzCap
      (pubCtx_world_typed st2.cap) (hasType_num U)
      (sc.G_hasType st2.cap (by omega))
      (hAty st2.cap hcap2) (hCty st2.cap hcap2)
      (sc'.enc_hasType st2.cap b (by omega))
      (sc'.enc_hasType st2.cap d (by omega))
      (hasType_level u) (hasType_level v) hnG hnA hnC (.hyp rfl) (.hyp rfl))
    (.cons ⟨hlt0', hc0'⟩ (.cons (h1.preserve (hext1.trans hext0')) .nil))
  have hcap3 : need ≤ st3.cap := Nat.le_trans hcap2 hextPi.cap_le
  have hzCap3 : (pubCtx st3.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos (by omega)
  have hsc'V : scopeSubst sc'.vars = LeanLogic.bind (.var z) (scopeSubst sc.vars) := by
    funext i; cases i <;> simp [sc', z, ScopeCtx.push_vars, scopeSubst, LeanLogic.bind]
  have hPiCan : ∀ (A0 : VExpr) (eA0 : Preterm),
      eA0 = encTerm sc.useHeight (scopeSubst sc.vars) es A0 → ∀ (body : VExpr),
      CanonEq (mkPi (.var z) eA0 (sc'.enc body)) (sc.enc (.forallE A0 body)) := by
    intro A0 eA0 heA0 body d' _ _
    conv_rhs =>
      rw [ScopeCtx.enc, canonAt_encTerm_eq_apartTerm sc.useHeight (.forallE A0 body) (fun _ _ _ => rfl)
        (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_encBase i) hv).2)
        (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2)]
    simp only [apartTerm_pi_eq, heA0, ScopeCtx.enc, hsc'V, sc', ScopeCtx.push_useHeight]
    rw [canonAt_mkPi, canonAt_mkPi]
    congr 1
    · exact canonAt_encTerm_eq_apartTerm sc.useHeight A0 (fun _ _ _ => rfl)
        (fun i v hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsEs i) hv).2; omega)
        (fun i v hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2; omega)
    · exact canonAt_encTerm_eq_apartTerm sc.useHeight body
        (fun d'' i _ => by
          cases i with
          | zero => simp [LeanLogic.bind, canonAt_var, substEnv]
          | succ j =>
              simp only [LeanLogic.bind]
              rw [canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) ho).2; omega),
                  canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) ho).2; omega)])
        (fun i v hv => by
          have hle := (sc.push A).nextVar_le_encBase
          have hnv' : (sc.push A).nextVar = z + 1 := rfl
          cases i with
          | zero => cases hv; omega
          | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2; omega)
        (fun i v hv => by cases i with | zero => cases hv; omega | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) hv).2; omega)
  let ⟨stAl, idAl, hltAl, hcAl, hextAl⟩ := smartEqAlphaDAG st3 idPi hltPi hcPi
    (sc.G_hasType st3.cap (by omega))
    (hasType_mkPi hzCap3 (hAty st3.cap hcap3) (sc'.enc_hasType st3.cap b (by omega)))
    (hasType_mkPi hzCap3 (hCty st3.cap hcap3) (sc'.enc_hasType st3.cap d (by omega)))
    (hasType_mkUniv (hasType_level (.imax u v)))
    (sc.enc_hasType st3.cap (.forallE A b) (by omega))
    (sc.enc_hasType st3.cap (.forallE C d) (by omega))
    (hasType_mkUniv (hasType_level (.imax u v)))
    (hPiCan A A_enc rfl b)
    (hPiCan C C_enc rfl d)
    (fun _ _ _ => rfl)
  exact DAGRes.mk stAl idAl hltAl hcAl
    (hext1.trans (hext0'.trans (hextPi.trans hextAl)))

/-- Step helper for Rule 7 (`Conv`, linear in `st`). -/
def emitConvStep {hs : List Preterm} {U n : Nat} {Hs : List LJ} {A B e f : VExpr} {u : VLevel}
    (sc : ScopeCtx n Hs) (st : DAGState hs)
    (id0 : Nat) (h0 : NodeAt st id0 (mkEq world (num U) sc.G (sc.enc A) (sc.enc B) (sc.enc (.sort u))))
    (id1 : Nat) (h1 : NodeAt st id1 (mkEq world (num U) sc.G (sc.enc e) (sc.enc f) (sc.enc A))) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc e) (sc.enc f) (sc.enc B)) := by
  have hnvPos := sc.nextVar_pos
  have hnvGm := sc.nextVar_le_gMax
  have hnvEb := sc.nextVar_le_encBase
  let need := max (sc.gMax - 1) (sc.encBase + max (binderCount A) (max (binderCount B) (max (binderCount e) (binderCount f))) - 1)
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
  let ⟨st2, id2, hlt2, hc2, hext2⟩ := st1.pushRule convAxIdx [world, num U, sc.G, sc.enc A, sc.enc B, sc.enc e, sc.enc f, level u]
    [id0, id1]
    [mkEq world (num U) sc.G (sc.enc A) (sc.enc B) (mkUniv (level u)),
     mkEq world (num U) sc.G (sc.enc e) (sc.enc f) (sc.enc A)]
    (mkEq world (num U) sc.G (sc.enc e) (sc.enc f) (sc.enc B))
    (check_conv (pubCtx_world_typed st1.cap) (hasType_num U)
      (sc.G_hasType st1.cap (by omega))
      (sc.enc_hasType st1.cap A (by omega))
      (sc.enc_hasType st1.cap B (by omega))
      (sc.enc_hasType st1.cap e (by omega))
      (sc.enc_hasType st1.cap f (by omega))
      (hasType_level u) (.hyp rfl) (.hyp rfl))
    (.cons (h0.preserve hext1) (.cons (h1.preserve hext1) .nil))
  exact DAGRes.mk st2 id2 hlt2 hc2 (hext1.trans hext2)

theorem canonEq_beta_lhs {n : Nat} {Hs : List LJ}
    (sc : ScopeCtx n Hs) {A e a : VExpr} :
    let z := sc.freshZ
    let es := sc.pushExprStart
    let nextB := z + 1 + binderCount a
    CanonEq
      (mkApp (mkLam (.var z) (apartTerm (scopeSubst sc.vars) es A).1
        (apartTerm (LeanLogic.bind (.var z) (scopeSubst sc.vars)) nextB e).1)
        (apartTerm (scopeSubst sc.vars) (z + 1) a).1)
      (sc.enc (.app (.lam A e) a)) := by
  dsimp only
  have hnvFz := sc.nextVar_le_freshZ
  have hfzLt := sc.freshZ_lt_pushExprStart
  have hxsZ := sc.vars_bounds_freshZ
  have hxsZ1 : ∀ v ∈ sc.vars, 1 ≤ v ∧ v < sc.freshZ + 1 :=
    fun v hv => ⟨(hxsZ v hv).1, Nat.lt_succ_of_lt (hxsZ v hv).2⟩
  intro d _ _
  rw [ScopeCtx.enc, canonAt_encTerm_eq_apartTerm sc.useHeight (.app (.lam A e) a) (fun _ _ _ => rfl)
    (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_encBase i) hv).2)
    (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2)]
  rw [apartTerm_app_eq, apartTerm_lam_eq]
  rw [canonAt_mkApp, canonAt_mkApp]
  congr 1
  · rw [canonAt_mkLam, canonAt_mkLam]
    congr 1
    · exact canonAt_apartTerm_eq A (fun _ _ _ => rfl)
        (fun i v hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) hv).2; omega)
        (fun i v hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2; omega)
    · exact canonAt_apartTerm_eq e
        (fun d' i _ => by
          cases i with
          | zero => simp [LeanLogic.bind, canonAt_var, substEnv]
          | succ j =>
              simp only [LeanLogic.bind]
              rw [canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) ho).2; omega),
                  canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) ho).2; omega)])
        (fun i v hv => by cases i with | zero => cases hv; omega | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) hv).2; omega)
        (fun i v hv => by cases i with | zero => cases hv; omega | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) hv).2; omega)
  · exact canonAt_apartTerm_eq a (fun _ _ _ => rfl)
      (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ1 i) hv).2)
      (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2)

/-- Fallback step helper for Rule 8 (`Beta`, linear in `st`). -/
def emitBetaStepFallback {hs : List Preterm} {U n : Nat} {Hs : List LJ} {A e B a : VExpr}
    (sc : ScopeCtx n Hs) (st : DAGState hs)
    (id0 : Nat) (h0 : NodeAt st id0 (mkEq world (num U) (sc.push A).G ((sc.push A).enc e) ((sc.push A).enc e) ((sc.push A).enc B)))
    (id1 : Nat) (h1 : NodeAt st id1 (mkEq world (num U) sc.G (sc.enc a) (sc.enc a) (sc.enc A))) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc (.app (.lam A e) a)) (sc.enc (e.inst a)) (sc.enc (B.inst a))) := by
  let z := sc.freshZ
  let es := sc.pushExprStart
  let sc' := sc.push A
  let A_enc := encTerm sc.useHeight (scopeSubst sc.vars) es A
  let a' := (apartTerm (scopeSubst sc.vars) (z + 1) a).1
  let nextB := z + 1 + binderCount a
  let e_b := (apartTerm (LeanLogic.bind (.var z) (scopeSubst sc.vars)) nextB e).1
  let B_b := (apartTerm (LeanLogic.bind (.var z) (scopeSubst sc.vars)) nextB B).1
  have hnvPos := sc.nextVar_pos
  have hnvEb := sc.nextVar_le_encBase
  have hnvGm := sc.nextVar_le_gMax
  have hnvFz := sc.nextVar_le_freshZ
  have hzPos := sc.freshZ_pos
  have hfzLt := sc.freshZ_lt_pushExprStart
  have hxsZ := sc.vars_bounds_freshZ
  have hxsZ1 : ∀ v ∈ sc.vars, 1 ≤ v ∧ v < z + 1 :=
    fun v hv => ⟨(hxsZ v hv).1, Nat.lt_succ_of_lt (hxsZ v hv).2⟩
  have hxsEs : ∀ v ∈ sc.vars, 1 ≤ v ∧ v < es :=
    fun v hv => ⟨(hxsZ v hv).1, Nat.lt_trans (hxsZ v hv).2 hfzLt⟩
  have hxsNB : ∀ v ∈ sc.vars, 1 ≤ v ∧ v < nextB :=
    fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩
  have hgmSc : sc.gMax ≤ sc'.gMax := Nat.le_max_left _ _
  have hsc'Nv : sc'.nextVar = z + 1 := rfl
  have hsc'Eb := sc'.nextVar_le_encBase
  let need := max (sc'.gMax - 1)
    (max (max (nextB + max (binderCount e) (binderCount B) - 1) (sc'.encBase + max (binderCount e) (binderCount B) - 1))
      (max (z + binderCount a)
        (sc.encBase + max (binderCount (.app (.lam A e) a)) (max (binderCount (e.inst a)) (binderCount (B.inst a))) - 1)))
  have hneedGm : sc'.gMax ≤ need + 1 := by
    have := Nat.le_max_left (sc'.gMax - 1) (max (max (nextB + max (binderCount e) (binderCount B) - 1) (sc'.encBase + max (binderCount e) (binderCount B) - 1)) (max (z + binderCount a) (sc.encBase + max (binderCount (.app (.lam A e) a)) (max (binderCount (e.inst a)) (binderCount (B.inst a))) - 1)))
    omega
  have hneedNb : nextB + max (binderCount e) (binderCount B) ≤ need + 1 := by
    have h : nextB + max (binderCount e) (binderCount B) - 1 ≤ need :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    omega
  have hneedSc' : sc'.encBase + max (binderCount e) (binderCount B) ≤ need + 1 := by
    have h : sc'.encBase + max (binderCount e) (binderCount B) - 1 ≤ need :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    omega
  have hneedA : z + binderCount a ≤ need :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hneedNV : sc.encBase + max (binderCount (.app (.lam A e) a)) (max (binderCount (e.inst a)) (binderCount (B.inst a))) ≤ need + 1 := by
    have h : sc.encBase + max (binderCount (.app (.lam A e) a)) (max (binderCount (e.inst a)) (binderCount (B.inst a))) - 1 ≤ need :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    omega
  have hbcApp : binderCount A ≤ binderCount (.app (.lam A e) a) ∧ binderCount a ≤ binderCount (.app (.lam A e) a) := by
    simp only [binderCount]; omega
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
  have hAty : ∀ cap, need ≤ cap → LHasType (pubCtx cap) A_enc exprSortIdx := fun cap hc =>
    encTerm_hasType_tight sc.useHeight (by omega) (by
      by_cases h0 : binderCount A = 0
      · exact .inl h0
      · right
        have hgm : sc'.gMax = max sc.gMax (max (z + 1) (if binderCount A = 0 then sc.nextVar else es + binderCount A)) := rfl
        simp only [h0, ↓reduceIte] at hgm; omega)
      (scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩))
  have haTy : ∀ cap, z + 1 + binderCount a ≤ cap + 1 → LHasType (pubCtx cap) a' exprSortIdx := fun cap hc =>
    apartTerm_hasType_total (by omega) hc
      (scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩))
  have hσVars : ∀ i, AllVarsIn 1 nextB (LeanLogic.bind (.var z) (scopeSubst sc.vars) i) := by
    rintro (_ | j)
    · exact ⟨hzPos, by omega⟩
    · exact scopeSubst_allVarsIn hxsNB j
  have hσTy : ∀ cap i, nextB ≤ cap + 1 →
      LHasType (pubCtx cap) (LeanLogic.bind (.var z) (scopeSubst sc.vars) i) exprSortIdx := by
    intro cap i hc; cases i with
    | zero => exact .var (pubCtx_bound hzPos (by omega))
    | succ j => exact scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩) j
  have hσCase : ∀ i, LeanLogic.bind (.var z) (scopeSubst sc.vars) i = .var z ∨
      ¬ Preterm.Occurs z (LeanLogic.bind (.var z) (scopeSubst sc.vars) i) := by
    rintro (_ | j)
    · exact .inl rfl
    · exact .inr (fun ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) ho).2)
  have hsc'V : scopeSubst sc'.vars = LeanLogic.bind (.var z) (scopeSubst sc.vars) := by
    funext i; cases i <;> simp [sc', z, ScopeCtx.push_vars, scopeSubst, LeanLogic.bind]
  have hr0P := h0.preserve hext1
  have he_bTy : ∀ cap, need ≤ cap → LHasType (pubCtx cap) e_b exprSortIdx := fun cap hc =>
    apartTerm_hasType_total (by omega) (by omega) (fun i => hσTy cap i (by omega))
  have hB_bTy : ∀ cap, need ≤ cap → LHasType (pubCtx cap) B_b exprSortIdx := fun cap hc =>
    apartTerm_hasType_total (by omega) (by omega) (fun i => hσTy cap i (by omega))
  have hsc'NB : ∀ v ∈ sc'.vars, 1 ≤ v ∧ v < nextB := by
    intro v hv
    simp only [sc', ScopeCtx.push_vars, List.mem_cons] at hv
    rcases hv with rfl | htl
    · exact ⟨hzPos, by omega⟩
    · exact hxsNB v htl
  let ⟨st2, id0', hlt0', hc0', hext0'⟩ := smartEqAlphaDAG st1 id0 hr0P.1 hr0P.2
    (sc'.G_hasType st1.cap (by omega))
    (sc'.enc_hasType st1.cap e (by omega))
    (sc'.enc_hasType st1.cap e (by omega))
    (sc'.enc_hasType st1.cap B (by omega))
    (he_bTy st1.cap hcap1) (he_bTy st1.cap hcap1) (hB_bTy st1.cap hcap1)
    (by dsimp only [e_b, ScopeCtx.enc]; rw [← hsc'V]; exact canonEq_encTerm_apartTerm sc'.useHeight sc'.vars_bounds_encBase hsc'NB e)
    (by dsimp only [e_b, ScopeCtx.enc]; rw [← hsc'V]; exact canonEq_encTerm_apartTerm sc'.useHeight sc'.vars_bounds_encBase hsc'NB e)
    (by dsimp only [B_b, ScopeCtx.enc]; rw [← hsc'V]; exact canonEq_encTerm_apartTerm sc'.useHeight sc'.vars_bounds_encBase hsc'NB B)
  have hr1P := h1.preserve (hext1.trans hext0')
  have hcap2 : need ≤ st2.cap := Nat.le_trans hcap1 hext0'.cap_le
  let ⟨st3, id1', hlt1', hc1', hext1'⟩ := smartEqAlphaDAG st2 id1 hr1P.1 hr1P.2
    (sc.G_hasType st2.cap (by omega))
    (sc.enc_hasType st2.cap a (by omega))
    (sc.enc_hasType st2.cap a (by omega))
    (sc.enc_hasType st2.cap A (by omega))
    (haTy st2.cap (by omega))
    (haTy st2.cap (by omega))
    (hAty st2.cap hcap2)
    (canonEq_encTerm_apartTerm sc.useHeight sc.vars_bounds_encBase hxsZ1 a)
    (canonEq_encTerm_apartTerm sc.useHeight sc.vars_bounds_encBase hxsZ1 a)
    (canonEq_encTerm_encTerm sc.useHeight sc.useHeight sc.vars_bounds_encBase hxsEs A)
  have hcap3 : need ≤ st3.cap := Nat.le_trans hcap2 hext1'.cap_le
  have hna' : ¬ Preterm.Occurs z a' :=
    apartTerm_not_occurs_total (Nat.lt_succ_self z)
      (fun i ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) ho).2) a
  have ha'Vars : AllVarsIn 1 nextB a' :=
    allVarsIn_mono (Nat.le_refl 1) (by omega) (apartTerm_allVarsIn_total (by omega) (scopeSubst_allVarsIn hxsZ1) a)
  let ⟨st4, idSubE, hltSubE, hcSubE, hextSubE⟩ := emitSubstApartDAG z a' hzPos hna' e (by omega) ha'Vars
    (fun cap hc => haTy cap (by omega)) hσVars hσTy hσCase st3 (by omega)
  have hcap4 : need ≤ st4.cap := Nat.le_trans hcap3 hextSubE.cap_le
  let ⟨st5, idSubB, hltSubB, hcSubB, hextSubB⟩ := emitSubstApartDAG z a' hzPos hna' B (by omega) ha'Vars
    (fun cap hc => haTy cap (by omega)) hσVars hσTy hσCase st4 (by omega)
  have hcap5 : need ≤ st5.cap := Nat.le_trans hcap4 hextSubB.cap_le
  let re := substPreterm z a' e_b
  let rT := substPreterm z a' B_b
  have hzCap : (pubCtx st5.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos (by omega)
  have hnG : ¬ Preterm.Occurs z sc.G := sc.freshZ_not_occurs_G
  have hnA : ¬ Preterm.Occurs z A_enc :=
    encTerm_not_occurs sc.useHeight hfzLt
      (fun i ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) ho).2)
  have hσSubTy : ∀ i, LHasType (pubCtx st5.cap) (substPreterm z a' (LeanLogic.bind (.var z) (scopeSubst sc.vars) i)) exprSortIdx := by
    rintro (_ | j)
    · simp only [LeanLogic.bind, substPreterm, ↓reduceIte]
      exact haTy st5.cap (by omega)
    · simp only [LeanLogic.bind]
      rw [substPreterm_of_not_occurs (fun ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ j) ho).2)]
      exact scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; omega⟩) j
  have hreTy : LHasType (pubCtx st5.cap) re exprSortIdx :=
    substPreterm_apartTerm_hasType (by omega) (by omega) (by omega) hσSubTy
  have hrTTy : LHasType (pubCtx st5.cap) rT exprSortIdx :=
    substPreterm_apartTerm_hasType (by omega) (by omega) (by omega) hσSubTy
  let ⟨st6, idBeta, hltBeta, hcBeta, hextBeta⟩ := st5.pushRule betaAxIdx
    [.var z, world, num U, sc.G, A_enc, a', e_b, B_b, re, rT]
    [id0', id1', idSubE, idSubB]
    [mkEq world (num U) (mkPush sc.G (.var z) A_enc) e_b e_b B_b,
     mkEq world (num U) sc.G a' a' A_enc,
     mkSubst (.var z) a' e_b re,
     mkSubst (.var z) a' B_b rT]
    (mkEq world (num U) sc.G (mkApp (mkLam (.var z) A_enc e_b) a') re rT)
    (check_beta (pubCtx_wf st5.cap) (pubCtx_ground st5.cap) hzCap
      (pubCtx_world_typed st5.cap) (hasType_num U)
      (sc.G_hasType st5.cap (by omega))
      (hAty st5.cap hcap5) (haTy st5.cap (by omega))
      (he_bTy st5.cap hcap5) (hB_bTy st5.cap hcap5) hreTy hrTTy
      hnG hnA hna' (substPreterm_not_occurs_self hna') (substPreterm_not_occurs_self hna')
      (.hyp rfl) (.hyp rfl) (.hyp rfl) (.hyp rfl))
    (.cons (NodeAt.preserve ⟨hlt0', hc0'⟩ (hext1'.trans (hextSubE.trans hextSubB)))
      (.cons (NodeAt.preserve ⟨hlt1', hc1'⟩ (hextSubE.trans hextSubB))
        (.cons (NodeAt.preserve ⟨hltSubE, hcSubE⟩ hextSubB) (.cons ⟨hltSubB, hcSubB⟩ .nil))))
  have hcap6 : need ≤ st6.cap := Nat.le_trans hcap5 hextBeta.cap_le
  have hzCap6 : (pubCtx st6.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos (by omega)
  have hLhsCan : CanonEq (mkApp (mkLam (.var z) A_enc e_b) a') (sc.enc (.app (.lam A e) a)) := by
    have h1 : CanonEq (mkApp (mkLam (.var z) A_enc e_b) a')
        (mkApp (mkLam (.var z) (apartTerm (scopeSubst sc.vars) es A).1 e_b) a') := by
      intro d _ _
      rw [canonAt_mkApp, canonAt_mkApp, canonAt_mkLam, canonAt_mkLam]
      congr 1; congr 1
      exact canonAt_encTerm_eq_apartTerm sc.useHeight A (fun _ _ _ => rfl)
        (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn hxsEs i) hv).2)
        (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn hxsEs i) hv).2)
    exact canonEq_trans h1 (canonEq_beta_lhs sc)
  let ⟨stAl, idAl, hltAl, hcAl, hextAl⟩ := smartEqAlphaDAG st6 idBeta hltBeta hcBeta
    (sc.G_hasType st6.cap (by omega))
    (hasType_mkApp (hasType_mkLam hzCap6 (hAty st6.cap hcap6) (he_bTy st6.cap hcap6))
      (haTy st6.cap (by omega)))
    (hasType_pubCtx_mono hextBeta.cap_le hreTy)
    (hasType_pubCtx_mono hextBeta.cap_le hrTTy)
    (sc.enc_hasType st6.cap (.app (.lam A e) a) (by omega))
    (sc.enc_hasType st6.cap (e.inst a) (by omega))
    (sc.enc_hasType st6.cap (B.inst a) (by omega))
    hLhsCan
    (canonEq_trans (canonEq_substPreterm_inst (by omega) hxsZ hxsZ1 (by omega) (by omega) sc.vars_bounds)
      (canonEq_apartTerm_encTerm sc.useHeight sc.vars_bounds sc.vars_bounds_encBase (e.inst a)))
    (canonEq_trans (canonEq_substPreterm_inst (by omega) hxsZ hxsZ1 (by omega) (by omega) sc.vars_bounds)
      (canonEq_apartTerm_encTerm sc.useHeight sc.vars_bounds sc.vars_bounds_encBase (B.inst a)))
  exact DAGRes.mk stAl idAl hltAl hcAl
    (hext1.trans (hext0'.trans (hext1'.trans (hextSubE.trans (hextSubB.trans (hextBeta.trans hextAl))))))

/-- Step helper for Rule 8 (`Beta`, linear in `st`): in fixed-band `encH` mode with binder-free
argument `a`, uses both premises directly (`0` premise `eqAlpha`), substitutes via `emitSubstEncH`
to exact `sc.enc (e.inst a)` and `sc.enc (B.inst a)` (`0` RHS/type `eqAlpha`), and renames only
the single outer `lam` binder on the LHS. -/
def emitBetaStep {hs : List Preterm} {U n : Nat} {Hs : List LJ} {A e B a : VExpr}
    (sc : ScopeCtx n Hs) (st : DAGState hs)
    (id0 : Nat) (h0 : NodeAt st id0 (mkEq world (num U) (sc.push A).G ((sc.push A).enc e) ((sc.push A).enc e) ((sc.push A).enc B)))
    (id1 : Nat) (h1 : NodeAt st id1 (mkEq world (num U) sc.G (sc.enc a) (sc.enc a) (sc.enc A))) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc (.app (.lam A e) a)) (sc.enc (e.inst a)) (sc.enc (B.inst a))) :=
  if hH : sc.useHeight = true then
    if hband : sc.nextVar < sc.exprStart then
      if hba0 : binderCount a = 0 then by
        let z := sc.freshZ
        let sc' := sc.push A
        have hnvPos := sc.nextVar_pos
        have hnvGm := sc.nextVar_le_gMax
        have hzEq : z = sc.nextVar := by
          simp [z, ScopeCtx.freshZ, ScopeCtxRaw.freshZ, ScopeCtx.nextVar, ScopeCtx.exprStart] at hband ⊢; simp [hband]
        have hpesEq : sc.pushExprStart = sc.exprStart := by
          simp [ScopeCtx.pushExprStart, ScopeCtxRaw.pushExprStart, ScopeCtx.nextVar, ScopeCtx.exprStart] at hband ⊢; simp [hband]
        have hzLt : z < sc.exprStart := by omega
        have hzPos : 1 ≤ z := sc.freshZ_pos
        have hEbEq : sc.encBase = sc.exprStart := by
          simp [ScopeCtx.encBase, ScopeCtxRaw.encBase, ScopeCtx.useHeight, ScopeCtx.exprStart] at hH ⊢; simp [hH]
        have hsc'EbEq : sc'.encBase = sc.exprStart := by
          change (if sc'.useHeight = true then sc'.exprStart else sc'.nextVar) = sc.exprStart
          simp only [sc', ScopeCtx.push_useHeight, ScopeCtx.push_exprStart, hH, ↓reduceIte, hpesEq]
        have hsc'H : sc'.useHeight = true := hH
        have hsc'G : sc'.G = mkPush sc.G (.var z) (sc.enc A) := by
          simp only [sc', z, ScopeCtx.push_G, ScopeCtx.enc, hpesEq, hEbEq]
        have hsc'V : scopeSubst sc'.vars = LeanLogic.bind (.var z) (scopeSubst sc.vars) := by
          funext i; cases i <;> simp [sc', z, ScopeCtx.push_vars, scopeSubst, LeanLogic.bind]
        have hsc'EncE : sc'.enc e = encH (LeanLogic.bind (.var z) (scopeSubst sc.vars)) sc.exprStart e := by
          rw [ScopeCtx.enc, hsc'H, hsc'EbEq, encTerm_true, hsc'V]
        have hsc'EncB : sc'.enc B = encH (LeanLogic.bind (.var z) (scopeSubst sc.vars)) sc.exprStart B := by
          rw [ScopeCtx.enc, hsc'H, hsc'EbEq, encTerm_true, hsc'V]
        have haTight : AllVarsIn 1 sc.nextVar (sc.enc a) := by
          have h := sc.enc_allVarsIn_tight a; simpa [hba0] using h
        have hna : ¬ Preterm.Occurs z (sc.enc a) := fun ho =>
          have h := (allVarsIn_bounds haTight ho).2; by omega
        have hnG : ¬ Preterm.Occurs z sc.G := sc.freshZ_not_occurs_G
        have hnA : ¬ Preterm.Occurs z (sc.enc A) := by
          rw [ScopeCtx.enc, hH, hEbEq]
          exact encTerm_not_occurs true hzLt
            (fun i ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_freshZ i) ho).2)
        have hbcInstE : binderCount (e.inst a) = binderCount e := binderCount_instN_zero hba0 e 0
        have hbcInstB : binderCount (B.inst a) = binderCount B := binderCount_instN_zero hba0 B 0
        let need := max (sc'.gMax - 1)
          (sc.exprStart + max (binderCount (.app (.lam A e) a)) (max (binderCount e) (binderCount B)) - 1)
        let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
        have hzLe1 : z ≤ st1.cap := by
          have hgm : sc'.gMax = max sc.gMax (max (z + 1) (if binderCount A = 0 then sc.nextVar else sc.pushExprStart + binderCount A)) := rfl
          simp only [need] at hcap1; omega
        have hσNoE : ∀ i, NoVarsIn sc.exprStart (sc.exprStart + binderCount e) (LeanLogic.bind (.var z) (scopeSubst sc.vars) i) := by
          rintro (_ | j) v hv
          · simp only [LeanLogic.bind] at hv; cases hv; exact .inl hzLt
          · exact .inl (by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) hv).2; omega)
        have hσNoB : ∀ i, NoVarsIn sc.exprStart (sc.exprStart + binderCount B) (LeanLogic.bind (.var z) (scopeSubst sc.vars) i) := by
          rintro (_ | j) v hv
          · simp only [LeanLogic.bind] at hv; cases hv; exact .inl hzLt
          · exact .inl (by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) hv).2; omega)
        have hσCase : ∀ i, LeanLogic.bind (.var z) (scopeSubst sc.vars) i = .var z ∨
            ¬ Preterm.Occurs z (LeanLogic.bind (.var z) (scopeSubst sc.vars) i) := by
          rintro (_ | j)
          · exact .inl rfl
          · exact .inr (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_freshZ j) ho).2; omega)
        have hσTy1 : ∀ i, LHasType (pubCtx st1.cap) (LeanLogic.bind (.var z) (scopeSubst sc.vars) i) exprSortIdx := by
          rintro (_ | j)
          · exact .var (pubCtx_bound hzPos hzLe1)
          · exact scopeSubst_hasType (fun v hv => ⟨(sc.vars_bounds_freshZ v hv).1,
              by have := (sc.vars_bounds_freshZ v hv).2; omega⟩) j
        have haNoE : NoVarsIn sc.exprStart (sc.exprStart + binderCount e) (sc.enc a) := fun v hv =>
          .inl (by have := (allVarsIn_bounds haTight hv).2; omega)
        have haNoB : NoVarsIn sc.exprStart (sc.exprStart + binderCount B) (sc.enc a) := fun v hv =>
          .inl (by have := (allVarsIn_bounds haTight hv).2; omega)
        let ⟨st2, idSubE, hltSubE, hcSubE, hextSubE⟩ := emitSubstEncH z sc.exprStart (sc.enc a)
          hzPos (by omega) hna e (.inl hzLt) haNoE hσNoE hσCase st1 hzLe1
          (by simp only [need] at hcap1; omega)
          (sc.enc_hasType_tight st1.cap a (by omega) (.inl hba0)) hσTy1
        have hcap2 : need ≤ st2.cap := Nat.le_trans hcap1 hextSubE.cap_le
        have hzLe2 : z ≤ st2.cap := Nat.le_trans hzLe1 hextSubE.cap_le
        let ⟨st3, idSubB, hltSubB, hcSubB, hextSubB⟩ := emitSubstEncH z sc.exprStart (sc.enc a)
          hzPos (by omega) hna B (.inl hzLt) haNoB hσNoB hσCase st2 hzLe2
          (by simp only [need] at hcap2; omega)
          (sc.enc_hasType_tight st2.cap a (by omega) (.inl hba0))
          (fun i => hasType_pubCtx_mono hextSubE.cap_le (hσTy1 i))
        have hcap3 : need ≤ st3.cap := Nat.le_trans hcap2 hextSubB.cap_le
        have hzLe3 : z ≤ st3.cap := Nat.le_trans hzLe2 hextSubB.cap_le
        have hSubEqE : substPreterm z (sc.enc a) (sc'.enc e) = sc.enc (e.inst a) := by
          rw [hsc'EncE, ScopeCtx.enc, hH, hEbEq, encTerm_true, ScopeCtx.enc, hH, hEbEq, encTerm_true]
          exact substPreterm_encH_eq_inst hba0 sc.vars_bounds_freshZ (.inl hzLt)
        have hSubEqB : substPreterm z (sc.enc a) (sc'.enc B) = sc.enc (B.inst a) := by
          rw [hsc'EncB, ScopeCtx.enc, hH, hEbEq, encTerm_true, ScopeCtx.enc, hH, hEbEq, encTerm_true]
          exact substPreterm_encH_eq_inst hba0 sc.vars_bounds_freshZ (.inl hzLt)
        have h0' := h0.preserve (hext1.trans (hextSubE.trans hextSubB))
        have h1' := h1.preserve (hext1.trans (hextSubE.trans hextSubB))
        have hSubE' := NodeAt.preserve ⟨hltSubE, hcSubE⟩ hextSubB
        have hSubE_node : NodeAt st3 idSubE (mkSubst (.var z) (sc.enc a) (sc'.enc e) (sc.enc (e.inst a))) :=
          ⟨hSubE'.1, hSubE'.2.trans (by rw [← hsc'EncE, hSubEqE])⟩
        have hSubB_node : NodeAt st3 idSubB (mkSubst (.var z) (sc.enc a) (sc'.enc B) (sc.enc (B.inst a))) :=
          ⟨hltSubB, hcSubB.trans (by rw [← hsc'EncB, hSubEqB])⟩
        have h0_node : NodeAt st3 id0 (mkEq world (num U) (mkPush sc.G (.var z) (sc.enc A)) (sc'.enc e) (sc'.enc e) (sc'.enc B)) :=
          ⟨h0'.1, h0'.2.trans (by rw [hsc'G])⟩
        have hnRE : ¬ Preterm.Occurs z (sc.enc (e.inst a)) := hSubEqE ▸ substPreterm_not_occurs_self hna
        have hnRB : ¬ Preterm.Occurs z (sc.enc (B.inst a)) := hSubEqB ▸ substPreterm_not_occurs_self hna
        have hzCap3 : (pubCtx st3.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos hzLe3
        let ⟨st4, idBeta, hltBeta, hcBeta, hextBeta⟩ := st3.pushRule betaAxIdx
          [.var z, world, num U, sc.G, sc.enc A, sc.enc a, sc'.enc e, sc'.enc B, sc.enc (e.inst a), sc.enc (B.inst a)]
          [id0, id1, idSubE, idSubB]
          [mkEq world (num U) (mkPush sc.G (.var z) (sc.enc A)) (sc'.enc e) (sc'.enc e) (sc'.enc B),
           mkEq world (num U) sc.G (sc.enc a) (sc.enc a) (sc.enc A),
           mkSubst (.var z) (sc.enc a) (sc'.enc e) (sc.enc (e.inst a)),
           mkSubst (.var z) (sc.enc a) (sc'.enc B) (sc.enc (B.inst a))]
          (mkEq world (num U) sc.G (mkApp (mkLam (.var z) (sc.enc A) (sc'.enc e)) (sc.enc a))
            (sc.enc (e.inst a)) (sc.enc (B.inst a)))
          (check_beta (pubCtx_wf st3.cap) (pubCtx_ground st3.cap) hzCap3
            (pubCtx_world_typed st3.cap) (hasType_num U)
            (sc.G_hasType st3.cap (by have : sc.gMax ≤ sc'.gMax := Nat.le_max_left _ _; simp only [need] at hcap3; omega))
            (sc.enc_hasType st3.cap A (by simp only [binderCount, need] at hcap3 ⊢; omega))
            (sc.enc_hasType_tight st3.cap a (by omega) (.inl hba0))
            (sc'.enc_hasType st3.cap e (by simp only [need] at hcap3; omega))
            (sc'.enc_hasType st3.cap B (by simp only [need] at hcap3; omega))
            (sc.enc_hasType st3.cap (e.inst a) (by simp only [need] at hcap3; omega))
            (sc.enc_hasType st3.cap (B.inst a) (by simp only [need] at hcap3; omega))
            hnG hnA hna hnRE hnRB (.hyp rfl) (.hyp rfl) (.hyp rfl) (.hyp rfl))
          (.cons h0_node (.cons h1' (.cons hSubE_node (.cons hSubB_node .nil))))
        have hcap4 : need ≤ st4.cap := Nat.le_trans hcap3 hextBeta.cap_le
        have hzCap4 : (pubCtx st4.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos (Nat.le_trans hzLe3 hextBeta.cap_le)
        have hLhsCan : CanonEq (mkApp (mkLam (.var z) (sc.enc A) (sc'.enc e)) (sc.enc a)) (sc.enc (.app (.lam A e) a)) := by
          intro d _ _
          simp only [ScopeCtx.enc, encTerm_app, canonAt_mkApp]
          congr 1
          conv_rhs =>
            rw [canonAt_encTerm_eq_apartTerm sc.useHeight (.lam A e) (fun _ _ _ => rfl)
              (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_encBase i) hv).2)
              (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2)]
          rw [apartTerm_lam_eq, canonAt_mkLam, canonAt_mkLam]
          congr 1
          · exact canonAt_encTerm_eq_apartTerm sc.useHeight A (fun _ _ _ => rfl)
              (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_encBase i) hv).2)
              (fun i _ hv => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2; omega)
          · change canonAt (d + 1) [(z, d)] (sc'.enc e) = _
            rw [hsc'EncE]
            exact canonAt_encH_eq_apartTerm e
              (fun d' i _ => by
                cases i with
                | zero => simp [LeanLogic.bind, canonAt_var, substEnv]
                | succ j =>
                    simp only [LeanLogic.bind]
                    rw [canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_freshZ j) ho).2; omega),
                        canonAt_env_cons_of_not_occurs _ _ _ _ (fun ho => by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) ho).2; omega)])
              (fun i v hv => by
                cases i with
                | zero => cases hv; exact .inl hzLt
                | succ j => exact .inl (by have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) hv).2; omega))
              (fun i v hv => by
                cases i with
                | zero => cases hv; omega
                | succ j => have := (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds j) hv).2; omega)
        let ⟨stAl, idAl, hltAl, hcAl, hextAl⟩ := smartEqAlphaDAG st4 idBeta hltBeta hcBeta
          (sc.G_hasType st4.cap (by have : sc.gMax ≤ sc'.gMax := Nat.le_max_left _ _; simp only [need] at hcap4; omega))
          (hasType_mkApp
            (hasType_mkLam hzCap4 (sc.enc_hasType st4.cap A (by simp only [binderCount, need] at hcap4 ⊢; omega))
              (sc'.enc_hasType st4.cap e (by simp only [need] at hcap4; omega)))
            (sc.enc_hasType_tight st4.cap a (by omega) (.inl hba0)))
          (sc.enc_hasType st4.cap (e.inst a) (by simp only [need] at hcap4; omega))
          (sc.enc_hasType st4.cap (B.inst a) (by simp only [need] at hcap4; omega))
          (sc.enc_hasType st4.cap (.app (.lam A e) a) (by simp only [need] at hcap4; omega))
          (sc.enc_hasType st4.cap (e.inst a) (by simp only [need] at hcap4; omega))
          (sc.enc_hasType st4.cap (B.inst a) (by simp only [need] at hcap4; omega))
          hLhsCan (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        exact DAGRes.mk stAl idAl hltAl hcAl
          (hext1.trans (hextSubE.trans (hextSubB.trans (hextBeta.trans hextAl))))
      else emitBetaStepFallback sc st id0 h0 id1 h1
    else emitBetaStepFallback sc st id0 h0 id1 h1
  else emitBetaStepFallback sc st id0 h0 id1 h1

/-- Step helper for Rule 9 (`Eta`, linear in `st`). -/
def emitEtaStep {hs : List Preterm} {U n : Nat} {Hs : List LJ} {e A B : VExpr}
    (sc : ScopeCtx n Hs) (st : DAGState hs)
    (id0 : Nat) (h0 : NodeAt st id0 (mkEq world (num U) sc.G (sc.enc e) (sc.enc e) (sc.enc (.forallE A B)))) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc (.lam A (.app e.lift (.bvar 0)))) (sc.enc e) (sc.enc (.forallE A B))) := by
  let z := sc.freshZ
  let e' := (apartTerm (scopeSubst sc.vars) (z + 1) e).1
  let A_z := (apartTerm (scopeSubst sc.vars) (z + 1) A).1
  let B_z := (apartTerm (LeanLogic.bind (.var z) (scopeSubst sc.vars)) (z + 1) B).1
  have hnvPos := sc.nextVar_pos
  have hnvGm := sc.nextVar_le_gMax
  have hnvFz := sc.nextVar_le_freshZ
  have hnvEb := sc.nextVar_le_encBase
  have hzPos : 1 ≤ z := sc.freshZ_pos
  have hxsZ : ∀ v ∈ sc.vars, 1 ≤ v ∧ v < z := sc.vars_bounds_freshZ
  have hxsZ1 : ∀ v ∈ sc.vars, 1 ≤ v ∧ v < z + 1 :=
    fun v hv => ⟨(hxsZ v hv).1, Nat.lt_succ_of_lt (hxsZ v hv).2⟩
  let need := max (sc.gMax - 1)
    (max (z + max (binderCount e) (max (binderCount A) (binderCount B)))
      (sc.encBase + max (binderCount (.lam A (.app e.lift (.bvar 0)))) (binderCount (.forallE A B)) - 1))
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
  have hPiEq : mkPi (.var z) A_z B_z = (apartTerm (scopeSubst sc.vars) z (.forallE A B)).1 :=
    (apartTerm_pi_eq (scopeSubst sc.vars) z A B).symm
  have he'Ty : ∀ cap, need ≤ cap → LHasType (pubCtx cap) e' exprSortIdx := fun cap hc =>
    apartTerm_hasType_total (by omega) (by simp only [need] at hc; omega)
      (scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; simp only [need] at hc; omega⟩))
  have hPiTy : ∀ cap, need ≤ cap → LHasType (pubCtx cap) (mkPi (.var z) A_z B_z) exprSortIdx := by
    intro cap hc; rw [hPiEq]
    exact apartTerm_hasType_total hzPos (by simp only [binderCount, need] at hc ⊢; omega)
      (scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; simp only [need] at hc; omega⟩))
  have hAzTy : ∀ cap, need ≤ cap → LHasType (pubCtx cap) A_z exprSortIdx := fun cap hc =>
    apartTerm_hasType_total (by omega) (by simp only [need] at hc; omega)
      (scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; simp only [need] at hc; omega⟩))
  have hBzTy : ∀ cap, need ≤ cap → LHasType (pubCtx cap) B_z exprSortIdx := by
    intro cap hc
    refine apartTerm_hasType_total (by omega) (by simp only [need] at hc; omega) ?_
    rintro (_ | j)
    · exact .var (pubCtx_bound hzPos (by simp only [need] at hc; omega))
    · exact scopeSubst_hasType (fun v hv => ⟨(hxsZ v hv).1, by have := (hxsZ v hv).2; simp only [need] at hc; omega⟩) j
  have hr0P := h0.preserve hext1
  let ⟨st2, id0', hlt0', hc0', hext0'⟩ := smartEqAlphaDAG st1 id0 hr0P.1 hr0P.2
    (sc.G_hasType st1.cap (by simp only [need] at hcap1; omega))
    (sc.enc_hasType st1.cap e (by simp only [binderCount, binderCount_liftN, need] at hcap1 ⊢; omega))
    (sc.enc_hasType st1.cap e (by simp only [binderCount, binderCount_liftN, need] at hcap1 ⊢; omega))
    (sc.enc_hasType st1.cap (.forallE A B) (by simp only [need] at hcap1; omega))
    (he'Ty st1.cap hcap1) (he'Ty st1.cap hcap1) (hPiTy st1.cap hcap1)
    (canonEq_encTerm_apartTerm sc.useHeight sc.vars_bounds_encBase hxsZ1 e)
    (canonEq_encTerm_apartTerm sc.useHeight sc.vars_bounds_encBase hxsZ1 e)
    (by rw [hPiEq]; exact canonEq_encTerm_apartTerm sc.useHeight sc.vars_bounds_encBase hxsZ (.forallE A B))
  have hcap2 : need ≤ st2.cap := Nat.le_trans hcap1 hext0'.cap_le
  have hzCap : (pubCtx st2.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos (by simp only [need] at hcap2; omega)
  have hnA : ¬ Preterm.Occurs z A_z :=
    apartTerm_not_occurs_total (Nat.lt_succ_self z)
      (fun i ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) ho).2) A
  have hne : ¬ Preterm.Occurs z e' :=
    apartTerm_not_occurs_total (Nat.lt_succ_self z)
      (fun i ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ i) ho).2) e
  let ⟨st3, idEta, hltEta, hcEta, hextEta⟩ := st2.pushRule etaAxIdx [.var z, world, num U, sc.G, A_z, e', B_z] [id0']
    [mkEq world (num U) sc.G e' e' (mkPi (.var z) A_z B_z)]
    (mkEq world (num U) sc.G (mkLam (.var z) A_z (mkApp e' (.var z))) e' (mkPi (.var z) A_z B_z))
    (check_eta (pubCtx_wf st2.cap) (pubCtx_ground st2.cap) hzCap
      (pubCtx_world_typed st2.cap) (hasType_num U)
      (sc.G_hasType st2.cap (by simp only [need] at hcap2; omega)) (hAzTy st2.cap hcap2)
      (he'Ty st2.cap hcap2) (hBzTy st2.cap hcap2) hnA hne (.hyp rfl))
    (.cons ⟨hlt0', hc0'⟩ .nil)
  have hcap3 : need ≤ st3.cap := Nat.le_trans hcap2 hextEta.cap_le
  have hzCap3 : (pubCtx st3.cap)[z]? = some (.bound exprSortIdx) := pubCtx_bound hzPos (by simp only [need] at hcap3; omega)
  have hEtaLhsCan : CanonEq (mkLam (.var z) A_z (mkApp e' (.var z))) (sc.enc (.lam A (.app e.lift (.bvar 0)))) := by
    intro d _ _
    rw [ScopeCtx.enc, canonAt_encTerm_eq_apartTerm sc.useHeight (.lam A (.app e.lift (.bvar 0))) (fun _ _ _ => rfl)
      (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds_encBase i) hv).2)
      (fun i _ hv => (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2)]
    simp only [apartTerm_lam_eq, apartTerm_app_eq, apartTerm_liftN_total]
    have hfn : (fun i => if i < 0 then LeanLogic.bind (.var sc.nextVar) (scopeSubst sc.vars) i
        else LeanLogic.bind (.var sc.nextVar) (scopeSubst sc.vars) (i + 1)) = scopeSubst sc.vars := by
      funext i; rfl
    rw [hfn]
    simp only [apartTerm, LeanLogic.bind]
    rw [canonAt_mkLam, canonAt_mkLam, canonAt_mkApp, canonAt_mkApp]
    congr 1
    · exact canonAt_apartTerm_eq A (fun _ _ _ => rfl)
        (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ1 i) hv).2)
        (fun i v hv => Nat.lt_succ_of_lt (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2)
    · congr 1
      · rw [canonAt_env_cons_of_not_occurs _ _ _ _ hne]
        exact canonAt_apartTerm_eq e (fun d' i _ =>
            (canonAt_env_cons_of_not_occurs d' [] sc.nextVar d
              (fun ho => Nat.lt_irrefl _ (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) ho).2)).symm)
          (fun i v hv => (allVarsIn_bounds (scopeSubst_allVarsIn hxsZ1 i) hv).2)
          (fun i v hv => Nat.lt_succ_of_lt (allVarsIn_bounds (scopeSubst_allVarsIn sc.vars_bounds i) hv).2)
      · simp [canonAt_var, substEnv]
  let ⟨stAl, idAl, hltAl, hcAl, hextAl⟩ := smartEqAlphaDAG st3 idEta hltEta hcEta
    (sc.G_hasType st3.cap (by simp only [need] at hcap3; omega))
    (hasType_mkLam hzCap3 (hAzTy st3.cap hcap3) (hasType_mkApp (he'Ty st3.cap hcap3) (.var hzCap3)))
    (he'Ty st3.cap hcap3)
    (hPiTy st3.cap hcap3)
    (sc.enc_hasType st3.cap (.lam A (.app e.lift (.bvar 0))) (by simp only [need] at hcap3; omega))
    (sc.enc_hasType st3.cap e (by simp only [binderCount, binderCount_liftN, need] at hcap3 ⊢; omega))
    (sc.enc_hasType st3.cap (.forallE A B) (by simp only [need] at hcap3; omega))
    hEtaLhsCan
    (canonEq_apartTerm_encTerm sc.useHeight hxsZ1 sc.vars_bounds_encBase e)
    (by rw [hPiEq]; exact canonEq_apartTerm_encTerm sc.useHeight hxsZ sc.vars_bounds_encBase (.forallE A B))
  exact DAGRes.mk stAl idAl hltAl hcAl
    (hext1.trans (hext0'.trans (hextEta.trans hextAl)))

/-- Step helper for Rule 10 (`ProofIrrel`, linear in `st`). -/
def emitProofIrrelStep {hs : List Preterm} {U n : Nat} {Hs : List LJ} {p h kE : VExpr}
    (sc : ScopeCtx n Hs) (st : DAGState hs)
    (id0 : Nat) (h0 : NodeAt st id0 (mkEq world (num U) sc.G (sc.enc p) (sc.enc p) (sc.enc (.sort .zero))))
    (id1 : Nat) (h1 : NodeAt st id1 (mkEq world (num U) sc.G (sc.enc h) (sc.enc h) (sc.enc p)))
    (id2 : Nat) (h2 : NodeAt st id2 (mkEq world (num U) sc.G (sc.enc kE) (sc.enc kE) (sc.enc p))) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc h) (sc.enc kE) (sc.enc p)) := by
  have hnvPos := sc.nextVar_pos
  have hnvGm := sc.nextVar_le_gMax
  have hnvEb := sc.nextVar_le_encBase
  let need := max (sc.gMax - 1) (sc.encBase + max (binderCount p) (max (binderCount h) (binderCount kE)) - 1)
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
  let ⟨st2, idRes, hltRes, hcRes, hextRes⟩ := st1.pushRule proofIrrelAxIdx [world, num U, sc.G, sc.enc p, sc.enc h, sc.enc kE]
    [id0, id1, id2]
    [mkEq world (num U) sc.G (sc.enc p) (sc.enc p) (mkUniv (.term baseTermIdx)),
     mkEq world (num U) sc.G (sc.enc h) (sc.enc h) (sc.enc p),
     mkEq world (num U) sc.G (sc.enc kE) (sc.enc kE) (sc.enc p)]
    (mkEq world (num U) sc.G (sc.enc h) (sc.enc kE) (sc.enc p))
    (check_proofIrrel (pubCtx_world_typed st1.cap) (hasType_num U)
      (sc.G_hasType st1.cap (by omega))
      (sc.enc_hasType st1.cap p (by omega))
      (sc.enc_hasType st1.cap h (by omega))
      (sc.enc_hasType st1.cap kE (by omega)) (.hyp rfl) (.hyp rfl) (.hyp rfl))
    (.cons (h0.preserve hext1) (.cons (h1.preserve hext1) (.cons (h2.preserve hext1) .nil)))
  exact DAGRes.mk st2 idRes hltRes hcRes (hext1.trans hextRes)

/-- Step helper for Rule 12 (`EnvOp.const`). -/
def emitConstStep {hs : List Preterm} {U n k : Nat} {Hs : List LJ}
    (hypMap : Std.HashMap Preterm Nat) (sc : ScopeCtx n Hs) (st : DAGState hs)
    (cn : Lean.Name) (ci : VConstant) (ls ms : List VLevel)
    (hmem : declarationApart cn ci ∈ hs) (hcl : ci.type.ClosedN 0)
    (huv : ci.uvars = k) (hls : ls.length = k)
    (hlWF : ∀ l ∈ ls, l.WF U) (hmWF : ∀ m ∈ ms, m.WF U) (hEqv : List.Forall₂ (· ≈ ·) ls ms) :
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc (.const cn ls)) (sc.enc (.const cn ms)) (sc.enc (ci.type.instL ls))) := by
  have hnvPos := sc.nextVar_pos
  have hnvGm := sc.nextVar_le_gMax
  have hnvEb := sc.nextVar_le_encBase
  let need := max (sc.gMax - 1) (max (binderCount ci.type) (sc.encBase + binderCount (ci.type.instL ls) - 1))
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
  let ⟨idx, hlk⟩ := findHypIdx hypMap hs (declarationApart cn ci) hmem
  let ⟨stHas, idHas, hltHas, hcHas, hextHas⟩ := st1.pushHyp idx (declarationApart cn ci) hlk.down
  have hNumEq : ls.length = ci.uvars := hls.trans huv.symm
  let ⟨stSame, idSame, hltSame, hcSame, hextSame⟩ := pushWitnessDAG stHas (levelListTotal U ls ms hlWF hmWF hEqv)
    (mkSameLevels (num U) (num ci.uvars) (levels ls) (levels ms))
    (hNumEq ▸ levelListTotal_checks hlWF hmWF hEqv)
  have hcap2 : need ≤ stSame.cap := Nat.le_trans hcap1 (Nat.le_trans hextHas.cap_le hextSame.cap_le)
  let ⟨st3, idInst, hltInst, hcInst, hextInst⟩ := pushWitnessDAG stSame (instExprProofApart ls ci.type)
    (mkInstExpr (levels ls) (exprApart ci.type) (exprApart (ci.type.instL ls)))
    (instExprProofApart_checks ls hcl (by simp only [need] at hcap2; omega))
  have hcap3 : need ≤ st3.cap := Nat.le_trans hcap2 hextInst.cap_le
  have hAty : LHasType (pubCtx st3.cap) (exprApart ci.type) exprSortIdx :=
    (exprApart_instReady hcl (by simp only [need] at hcap3; omega)).hasType
  have hBty : LHasType (pubCtx st3.cap) (exprApart (ci.type.instL ls)) exprSortIdx :=
    (exprApart_instReady hcl.instL (by simp only [need] at hcap3; omega)).hasType
  let ⟨st4, idCst, hltCst, hcCst, hextCst⟩ := st3.pushRule constEqAxIdx
    [world, num U, sc.G, encodeName cn, num ci.uvars, exprApart ci.type,
      exprApart (ci.type.instL ls), levels ls, levels ms]
    [idHas, idSame, idInst]
    [mkHas world (encodeName cn) (num ci.uvars) (exprApart ci.type),
     mkSameLevels (num U) (num ci.uvars) (levels ls) (levels ms),
     mkInstExpr (levels ls) (exprApart ci.type) (exprApart (ci.type.instL ls))]
    (mkEq world (num U) sc.G (mkConst (encodeName cn) (levels ls)) (mkConst (encodeName cn) (levels ms))
      (exprApart (ci.type.instL ls)))
    (check_constEq (pubCtx_world_typed st3.cap) (hasType_num U)
      (sc.G_hasType st3.cap (by simp only [need] at hcap3; omega))
      (hasType_encodeName cn) (hasType_num ci.uvars) hAty hBty
      (hasType_levels ls) (hasType_levels ms) (.hyp rfl) (.hyp rfl) (.hyp rfl))
    (.cons (NodeAt.preserve ⟨hltHas, hcHas⟩ (hextSame.trans hextInst))
      (.cons (NodeAt.preserve ⟨hltSame, hcSame⟩ hextInst) (.cons ⟨hltInst, hcInst⟩ .nil)))
  have hcap4 : need ≤ st4.cap := Nat.le_trans hcap3 hextCst.cap_le
  let ⟨stAl, idAl, hltAl, hcAl, hextAl⟩ := smartEqAlphaDAG st4 idCst hltCst hcCst
    (sc.G_hasType st4.cap (by simp only [need] at hcap4; omega))
    (hasType_mkConst (hasType_encodeName cn) (hasType_levels ls))
    (hasType_mkConst (hasType_encodeName cn) (hasType_levels ms))
    (hasType_pubCtx_mono hextCst.cap_le hBty)
    (hasType_mkConst (hasType_encodeName cn) (hasType_levels ls))
    (hasType_mkConst (hasType_encodeName cn) (hasType_levels ms))
    (sc.enc_hasType st4.cap (ci.type.instL ls) (by simp only [need] at hcap4; omega))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (canonEq_exprApart_encTerm_of_closed sc.useHeight hcl.instL)
  exact DAGRes.mk stAl idAl hltAl hcAl
    (hext1.trans (hextHas.trans (hextSame.trans (hextInst.trans (hextCst.trans hextAl)))))

/-- Step helper for Rule 13 (`EnvOp.defeq`). -/
def emitDefeqStep {hs : List Preterm} {U n k : Nat} {Hs : List LJ}
    (hypMap : Std.HashMap Preterm Nat) (sc : ScopeCtx n Hs) (st : DAGState hs)
    (df : VDefEq) (ls : List VLevel)
    (hmem : equationApart df ∈ hs)
    (hl : df.lhs.ClosedN 0) (hr : df.rhs.ClosedN 0) (ht : df.type.ClosedN 0)
    (huv : df.uvars = k) (hls : ls.length = k)
    (hlWF : ∀ l ∈ ls, l.WF U) (hEqv : List.Forall₂ (· ≈ ·) ls ls) :
    DAGRes hs st (mkEq world (num U) sc.G
      (sc.enc (df.lhs.instL ls)) (sc.enc (df.rhs.instL ls)) (sc.enc (df.type.instL ls))) := by
  have hnvPos := sc.nextVar_pos
  have hnvGm := sc.nextVar_le_gMax
  have hnvEb := sc.nextVar_le_encBase
  let need := max (sc.gMax - 1)
    (max (max (binderCount df.lhs) (max (binderCount df.rhs) (binderCount df.type)))
      (sc.encBase + max (binderCount (df.lhs.instL ls))
        (max (binderCount (df.rhs.instL ls)) (binderCount (df.type.instL ls))) - 1))
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st.ensureCap need
  let ⟨idx, hlk⟩ := findHypIdx hypMap hs (equationApart df) hmem
  let ⟨stEq, idEq, hltEq, hcEq, hextEq⟩ := st1.pushHyp idx (equationApart df) hlk.down
  have hNumEq : ls.length = df.uvars := hls.trans huv.symm
  let ⟨stSame, idSame, hltSame, hcSame, hextSame⟩ := pushWitnessDAG stEq (levelListTotal U ls ls hlWF hlWF hEqv)
    (mkSameLevels (num U) (num df.uvars) (levels ls) (levels ls))
    (hNumEq ▸ levelListTotal_checks hlWF hlWF hEqv)
  have hcap2 : need ≤ stSame.cap := Nat.le_trans hcap1 (Nat.le_trans hextEq.cap_le hextSame.cap_le)
  let ⟨stL, idL, hltL, hcL, hextL⟩ := pushWitnessDAG stSame (instExprProofApart ls df.lhs)
    (mkInstExpr (levels ls) (exprApart df.lhs) (exprApart (df.lhs.instL ls)))
    (instExprProofApart_checks ls hl (by simp only [need] at hcap2; omega))
  have hcap3 : need ≤ stL.cap := Nat.le_trans hcap2 hextL.cap_le
  let ⟨stR, idR, hltR, hcR, hextR⟩ := pushWitnessDAG stL (instExprProofApart ls df.rhs)
    (mkInstExpr (levels ls) (exprApart df.rhs) (exprApart (df.rhs.instL ls)))
    (instExprProofApart_checks ls hr (by simp only [need] at hcap3; omega))
  have hcap4 : need ≤ stR.cap := Nat.le_trans hcap3 hextR.cap_le
  let ⟨st5, idT, hltT, hcT, hextT⟩ := pushWitnessDAG stR (instExprProofApart ls df.type)
    (mkInstExpr (levels ls) (exprApart df.type) (exprApart (df.type.instL ls)))
    (instExprProofApart_checks ls ht (by simp only [need] at hcap4; omega))
  have hcap5 : need ≤ st5.cap := Nat.le_trans hcap4 hextT.cap_le
  have hl'Ty : LHasType (pubCtx st5.cap) (exprApart (df.lhs.instL ls)) exprSortIdx :=
    (exprApart_instReady hl.instL (by simp only [need] at hcap5; omega)).hasType
  have hr'Ty : LHasType (pubCtx st5.cap) (exprApart (df.rhs.instL ls)) exprSortIdx :=
    (exprApart_instReady hr.instL (by simp only [need] at hcap5; omega)).hasType
  have ht'Ty : LHasType (pubCtx st5.cap) (exprApart (df.type.instL ls)) exprSortIdx :=
    (exprApart_instReady ht.instL (by simp only [need] at hcap5; omega)).hasType
  let ⟨st6, idEx, hltEx, hcEx, hextEx⟩ := st5.pushRule extraAxIdx
    [world, num U, sc.G, num df.uvars, exprApart df.lhs, exprApart df.rhs, exprApart df.type,
      exprApart (df.lhs.instL ls), exprApart (df.rhs.instL ls), exprApart (df.type.instL ls), levels ls]
    [idEq, idSame, idL, idR, idT]
    [mkEquation world (num df.uvars) (exprApart df.lhs) (exprApart df.rhs) (exprApart df.type),
     mkSameLevels (num U) (num df.uvars) (levels ls) (levels ls),
     mkInstExpr (levels ls) (exprApart df.lhs) (exprApart (df.lhs.instL ls)),
     mkInstExpr (levels ls) (exprApart df.rhs) (exprApart (df.rhs.instL ls)),
     mkInstExpr (levels ls) (exprApart df.type) (exprApart (df.type.instL ls))]
    (mkEq world (num U) sc.G
      (exprApart (df.lhs.instL ls)) (exprApart (df.rhs.instL ls)) (exprApart (df.type.instL ls)))
    (check_extra (pubCtx_world_typed st5.cap) (hasType_num U)
      (sc.G_hasType st5.cap (by simp only [need] at hcap5; omega))
      (hasType_num df.uvars)
      (exprApart_instReady hl (by simp only [need] at hcap5; omega)).hasType
      (exprApart_instReady hr (by simp only [need] at hcap5; omega)).hasType
      (exprApart_instReady ht (by simp only [need] at hcap5; omega)).hasType
      hl'Ty hr'Ty ht'Ty (hasType_levels ls)
      (.hyp rfl) (.hyp rfl) (.hyp rfl) (.hyp rfl) (.hyp rfl))
    (.cons (NodeAt.preserve ⟨hltEq, hcEq⟩ (hextSame.trans (hextL.trans (hextR.trans hextT))))
      (.cons (NodeAt.preserve ⟨hltSame, hcSame⟩ (hextL.trans (hextR.trans hextT)))
        (.cons (NodeAt.preserve ⟨hltL, hcL⟩ (hextR.trans hextT))
          (.cons (NodeAt.preserve ⟨hltR, hcR⟩ hextT) (.cons ⟨hltT, hcT⟩ .nil)))))
  have hcap6 : need ≤ st6.cap := Nat.le_trans hcap5 hextEx.cap_le
  let ⟨stAl, idAl, hltAl, hcAl, hextAl⟩ := smartEqAlphaDAG st6 idEx hltEx hcEx
    (sc.G_hasType st6.cap (by simp only [need] at hcap6; omega))
    (hasType_pubCtx_mono hextEx.cap_le hl'Ty)
    (hasType_pubCtx_mono hextEx.cap_le hr'Ty)
    (hasType_pubCtx_mono hextEx.cap_le ht'Ty)
    (sc.enc_hasType st6.cap (df.lhs.instL ls) (by simp only [need] at hcap6; omega))
    (sc.enc_hasType st6.cap (df.rhs.instL ls) (by simp only [need] at hcap6; omega))
    (sc.enc_hasType st6.cap (df.type.instL ls) (by simp only [need] at hcap6; omega))
    (canonEq_exprApart_encTerm_of_closed sc.useHeight hl.instL)
    (canonEq_exprApart_encTerm_of_closed sc.useHeight hr.instL)
    (canonEq_exprApart_encTerm_of_closed sc.useHeight ht.instL)
  exact DAGRes.mk stAl idAl hltAl hcAl
    (hext1.trans (hextEq.trans (hextSame.trans (hextL.trans (hextR.trans (hextT.trans (hextEx.trans hextAl)))))))

/-! ### Non-recursive row-instance unpackers for the 11 authored `leanRows` -/

def unpackRow0 {env : VEnv} {U n : Nat} {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 0] j) :
    Σ' (x T : VExpr),
      j = eqJ x x T ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 0)) (Γ := n) i (mkRowSlot 0 0) = lookupJ x T := by
  have hinfo : (formalE i.assign "x").isSome = true ∧ (formalE i.assign "T").isSome = true := by
    have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.fv "x") (LeanHypothetical.fv "x") (LeanHypothetical.fv "T")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨x, hx, _, _, T, hT, _⟩ := hc
    exact ⟨formalE_isSome_of_eq hx, formalE_isSome_of_eq hT⟩
  let x := (formalE i.assign "x").get hinfo.1
  let T := (formalE i.assign "T").get hinfo.2
  have hx : formalE i.assign "x" = some x := (Option.some_get hinfo.1).symm
  have hT : formalE i.assign "T" = some T := (Option.some_get hinfo.2).symm
  refine ⟨x, T, ?_, ?_⟩
  · have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.fv "x") (LeanHypothetical.fv "x") (LeanHypothetical.fv "T")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
      hx, hT, Option.bind_some, Option.map_some, Option.some.injEq] at hc
    exact hc.symm
  · exact sig_premise_eq (LeanHypothetical.rowOp 0) i (mkRowSlot 0 0) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.lookupC (LeanHypothetical.fv "x") (LeanHypothetical.fv "T")) = _
      simp only [LeanHypothetical.readCall_lookupC, LeanHypothetical.readExpr_fv_nil, hx, hT,
        Option.bind_some, Option.map_some])

def unpackRow1 {env : VEnv} {U n : Nat} {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 1] j) :
    Σ' (a b T : VExpr),
      j = eqJ b a T ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 1)) (Γ := n) i (mkRowSlot 1 0) = eqJ a b T := by
  have hinfo : (formalE i.assign "a").isSome = true ∧
      (formalE i.assign "b").isSome = true ∧ (formalE i.assign "T").isSome = true := by
    have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.fv "b") (LeanHypothetical.fv "a") (LeanHypothetical.fv "T")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨b, hb, a, ha, T, hT, _⟩ := hc
    exact ⟨formalE_isSome_of_eq ha, formalE_isSome_of_eq hb, formalE_isSome_of_eq hT⟩
  let a := (formalE i.assign "a").get hinfo.1
  let b := (formalE i.assign "b").get hinfo.2.1
  let T := (formalE i.assign "T").get hinfo.2.2
  have ha : formalE i.assign "a" = some a := (Option.some_get hinfo.1).symm
  have hb : formalE i.assign "b" = some b := (Option.some_get hinfo.2.1).symm
  have hT : formalE i.assign "T" = some T := (Option.some_get hinfo.2.2).symm
  refine ⟨a, b, T, ?_, ?_⟩
  · have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.fv "b") (LeanHypothetical.fv "a") (LeanHypothetical.fv "T")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
      ha, hb, hT, Option.bind_some, Option.map_some, Option.some.injEq] at hc
    exact hc.symm
  · exact sig_premise_eq (LeanHypothetical.rowOp 1) i (mkRowSlot 1 0) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "b") (LeanHypothetical.fv "T")) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, ha, hb, hT,
        Option.bind_some, Option.map_some])

def unpackRow2 {env : VEnv} {U n : Nat} {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 2] j) :
    Σ' (a b c T : VExpr),
      j = eqJ a c T ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 2)) (Γ := n) i (mkRowSlot 2 0) = eqJ a b T ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 2)) (Γ := n) i (mkRowSlot 2 1) = eqJ b c T := by
  have hinfo : (formalE i.assign "a").isSome = true ∧ (formalE i.assign "b").isSome = true ∧
      (formalE i.assign "c").isSome = true ∧ (formalE i.assign "T").isSome = true := by
    have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "c") (LeanHypothetical.fv "T")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨a, ha, c', hc', T, hT, _⟩ := hc
    have hr0 := i.premises (slots leanRows[LeanHypothetical.rowOp 2])[mkRowSlot 2 0] (List.getElem_mem _)
    change (readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "b") (LeanHypothetical.fv "T"))).isSome = true at hr0
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, ha, hT,
      Option.bind_some] at hr0
    cases hb : formalE i.assign "b" with
    | none => simp [hb] at hr0
    | some _ => exact ⟨formalE_isSome_of_eq ha, rfl, formalE_isSome_of_eq hc', formalE_isSome_of_eq hT⟩
  let a := (formalE i.assign "a").get hinfo.1
  let b := (formalE i.assign "b").get hinfo.2.1
  let c' := (formalE i.assign "c").get hinfo.2.2.1
  let T := (formalE i.assign "T").get hinfo.2.2.2
  have ha : formalE i.assign "a" = some a := (Option.some_get hinfo.1).symm
  have hb : formalE i.assign "b" = some b := (Option.some_get hinfo.2.1).symm
  have hc' : formalE i.assign "c" = some c' := (Option.some_get hinfo.2.2.1).symm
  have hT : formalE i.assign "T" = some T := (Option.some_get hinfo.2.2.2).symm
  refine ⟨a, b, c', T, ?_, ?_, ?_⟩
  · have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "c") (LeanHypothetical.fv "T")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
      ha, hc', hT, Option.bind_some, Option.map_some, Option.some.injEq] at hc
    exact hc.symm
  · exact sig_premise_eq (LeanHypothetical.rowOp 2) i (mkRowSlot 2 0) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "b") (LeanHypothetical.fv "T")) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, ha, hb, hT,
        Option.bind_some, Option.map_some])
  · exact sig_premise_eq (LeanHypothetical.rowOp 2) i (mkRowSlot 2 1) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "b") (LeanHypothetical.fv "c") (LeanHypothetical.fv "T")) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, hb, hc', hT,
        Option.bind_some, Option.map_some])

def unpackRow3 {env : VEnv} {U n : Nat} {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 3] j) :
    Σ' (ll mm : VLevel),
      j = eqJ (.sort ll) (.sort mm) (.sort (.succ ll)) ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 3)) (Γ := n) i (mkRowSlot 3 0) = levelJ ll mm := by
  have hinfo : (formalL i.assign "l").isSome = true ∧ (formalL i.assign "m").isSome = true := by
    have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.sortP (LeanHypothetical.fv "l"))
          (LeanHypothetical.sortP (LeanHypothetical.fv "m"))
          (LeanHypothetical.sortP (LeanHypothetical.ap "lean:succ" [LeanHypothetical.fv "l"]))) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_sort,
      LeanHypothetical.readLevel_fv, LeanHypothetical.readLevel_succ,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨_, ⟨ll, hll, _⟩, _, ⟨mm, hmm, _⟩, _⟩ := hc
    exact ⟨formalL_isSome_of_eq hll, formalL_isSome_of_eq hmm⟩
  let ll := (formalL i.assign "l").get hinfo.1
  let mm := (formalL i.assign "m").get hinfo.2
  have hll : formalL i.assign "l" = some ll := (Option.some_get hinfo.1).symm
  have hmm : formalL i.assign "m" = some mm := (Option.some_get hinfo.2).symm
  refine ⟨ll, mm, ?_, ?_⟩
  · have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.sortP (LeanHypothetical.fv "l"))
          (LeanHypothetical.sortP (LeanHypothetical.fv "m"))
          (LeanHypothetical.sortP (LeanHypothetical.ap "lean:succ" [LeanHypothetical.fv "l"]))) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_sort,
      LeanHypothetical.readLevel_fv, LeanHypothetical.readLevel_succ, hll, hmm,
      Option.bind_some, Option.map_some, Option.some.injEq] at hc
    exact hc.symm
  · exact sig_premise_eq (LeanHypothetical.rowOp 3) i (mkRowSlot 3 0) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.levelC (LeanHypothetical.fv "l") (LeanHypothetical.fv "m")) = _
      simp only [LeanHypothetical.readCall_levelC, LeanHypothetical.readLevel_fv, hll, hmm,
        Option.bind_some, Option.map_some])

def unpackRow4 {env : VEnv} {U n : Nat} {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 4] j) :
    Σ' (f g a c A' B : VExpr),
      j = eqJ (.app f a) (.app g c) (B.inst a) ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 4)) (Γ := n) i (mkRowSlot 4 0) = eqJ f g (.forallE A' B) ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 4)) (Γ := n) i (mkRowSlot 4 1) = eqJ a c A' := by
  have hinfo : (formalE i.assign "f").isSome = true ∧ (formalE i.assign "g").isSome = true ∧
      (formalE i.assign "a").isSome = true ∧ (formalE i.assign "c").isSome = true ∧
      (formalE i.assign "A").isSome = true ∧ (formal1 i.assign "B").isSome = true := by
    have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.ap "lean:app" [LeanHypothetical.fv "f", LeanHypothetical.fv "a"])
          (LeanHypothetical.ap "lean:app" [LeanHypothetical.fv "g", LeanHypothetical.fv "c"])
          (LeanHypothetical.inst "B" (LeanHypothetical.fv "a"))) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_app,
      LeanHypothetical.readExpr_inst_nil, LeanHypothetical.readExpr_fv_nil,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨_, ⟨f, hf, a, ha, _⟩, _, ⟨g, hg, c', hc', _⟩, _, ⟨B, hB, _, _, _⟩, _⟩ := hc
    have hr1 := i.premises (slots leanRows[LeanHypothetical.rowOp 4])[mkRowSlot 4 1] (List.getElem_mem _)
    change (readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "c") (LeanHypothetical.fv "A"))).isSome = true at hr1
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, ha, hc',
      Option.bind_some] at hr1
    cases hA : formalE i.assign "A" with
    | none => simp [hA] at hr1
    | some _ => exact ⟨formalE_isSome_of_eq hf, formalE_isSome_of_eq hg, formalE_isSome_of_eq ha,
        formalE_isSome_of_eq hc', rfl, formal1_isSome_of_eq hB⟩
  let f := (formalE i.assign "f").get hinfo.1
  let g := (formalE i.assign "g").get hinfo.2.1
  let a := (formalE i.assign "a").get hinfo.2.2.1
  let c' := (formalE i.assign "c").get hinfo.2.2.2.1
  let A' := (formalE i.assign "A").get hinfo.2.2.2.2.1
  let B := (formal1 i.assign "B").get hinfo.2.2.2.2.2
  have hf : formalE i.assign "f" = some f := (Option.some_get hinfo.1).symm
  have hg : formalE i.assign "g" = some g := (Option.some_get hinfo.2.1).symm
  have ha : formalE i.assign "a" = some a := (Option.some_get hinfo.2.2.1).symm
  have hc' : formalE i.assign "c" = some c' := (Option.some_get hinfo.2.2.2.1).symm
  have hA' : formalE i.assign "A" = some A' := (Option.some_get hinfo.2.2.2.2.1).symm
  have hB : formal1 i.assign "B" = some B := (Option.some_get hinfo.2.2.2.2.2).symm
  refine ⟨f, g, a, c', A', B, ?_, ?_, ?_⟩
  · have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.ap "lean:app" [LeanHypothetical.fv "f", LeanHypothetical.fv "a"])
          (LeanHypothetical.ap "lean:app" [LeanHypothetical.fv "g", LeanHypothetical.fv "c"])
          (LeanHypothetical.inst "B" (LeanHypothetical.fv "a"))) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_app,
      LeanHypothetical.readExpr_inst_nil, LeanHypothetical.readExpr_fv_nil,
      hf, hg, ha, hc', hB, Option.bind_some, Option.map_some, Option.some.injEq] at hc
    exact hc.symm
  · exact sig_premise_eq (LeanHypothetical.rowOp 4) i (mkRowSlot 4 0) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "f") (LeanHypothetical.fv "g") (LeanHypothetical.piP (LeanHypothetical.fv "A") "B")) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
        LeanHypothetical.readExpr_pi_nil, hf, hg, hA', hB, Option.bind_some, Option.map_some])
  · exact sig_premise_eq (LeanHypothetical.rowOp 4) i (mkRowSlot 4 1) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "c") (LeanHypothetical.fv "A")) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
        ha, hc', hA', Option.bind_some, Option.map_some])

def unpackRow5 {env : VEnv} {U n : Nat} {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 5] j) :
    Σ' (A' C b d B : VExpr) (u : VLevel),
      formalE i.assign "A" = some A' ∧
      j = eqJ (.lam A' b) (.lam C d) (.forallE A' B) ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 5)) (Γ := n) i (mkRowSlot 5 0) = eqJ A' C (.sort u) ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 5)) (Γ := n) i (mkRowSlot 5 1) = eqJ b d B := by
  have hinfo : (formalE i.assign "A").isSome = true ∧ (formalE i.assign "C").isSome = true ∧
      (formalL i.assign "u").isSome = true ∧ (formal1 i.assign "b").isSome = true ∧
      (formal1 i.assign "d").isSome = true ∧ (formal1 i.assign "B").isSome = true := by
    have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.lamP (LeanHypothetical.fv "A") "b")
          (LeanHypothetical.lamP (LeanHypothetical.fv "C") "d")
          (LeanHypothetical.piP (LeanHypothetical.fv "A") "B")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_lam_nil,
      LeanHypothetical.readExpr_pi_nil, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨_, ⟨A', hA', b, hb, _⟩, _, ⟨C, hC, d, hd, _⟩, _, ⟨_, _, B, hB, _⟩, _⟩ := hc
    have hr0 := i.premises (slots leanRows[LeanHypothetical.rowOp 5])[mkRowSlot 5 0] (List.getElem_mem _)
    change (readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "A") (LeanHypothetical.fv "C") (LeanHypothetical.sortP (LeanHypothetical.fv "u")))).isSome = true at hr0
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
      LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_fv, hA', hC, Option.bind_some] at hr0
    cases hu : formalL i.assign "u" with
    | none => simp [hu] at hr0
    | some _ => exact ⟨formalE_isSome_of_eq hA', formalE_isSome_of_eq hC, rfl,
        formal1_isSome_of_eq hb, formal1_isSome_of_eq hd, formal1_isSome_of_eq hB⟩
  let A' := (formalE i.assign "A").get (binderA_isSome_lam i)
  let C := (formalE i.assign "C").get hinfo.2.1
  let u := (formalL i.assign "u").get hinfo.2.2.1
  let b := (formal1 i.assign "b").get hinfo.2.2.2.1
  let d := (formal1 i.assign "d").get hinfo.2.2.2.2.1
  let B := (formal1 i.assign "B").get hinfo.2.2.2.2.2
  have hA' : formalE i.assign "A" = some A' := (Option.some_get (binderA_isSome_lam i)).symm
  have hC : formalE i.assign "C" = some C := (Option.some_get hinfo.2.1).symm
  have hu : formalL i.assign "u" = some u := (Option.some_get hinfo.2.2.1).symm
  have hb : formal1 i.assign "b" = some b := (Option.some_get hinfo.2.2.2.1).symm
  have hd : formal1 i.assign "d" = some d := (Option.some_get hinfo.2.2.2.2.1).symm
  have hB : formal1 i.assign "B" = some B := (Option.some_get hinfo.2.2.2.2.2).symm
  refine ⟨A', C, b, d, B, u, hA', ?_, ?_, ?_⟩
  · have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.lamP (LeanHypothetical.fv "A") "b")
          (LeanHypothetical.lamP (LeanHypothetical.fv "C") "d")
          (LeanHypothetical.piP (LeanHypothetical.fv "A") "B")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_lam_nil,
      LeanHypothetical.readExpr_pi_nil, hA', hC, hb, hd, hB, Option.bind_some, Option.map_some,
      Option.some.injEq] at hc
    exact hc.symm
  · exact sig_premise_eq (LeanHypothetical.rowOp 5) i (mkRowSlot 5 0) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "A") (LeanHypothetical.fv "C") (LeanHypothetical.sortP (LeanHypothetical.fv "u"))) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
        LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_fv, hA', hC, hu,
        Option.bind_some, Option.map_some])
  · exact sig_premise_eq (LeanHypothetical.rowOp 5) i (mkRowSlot 5 1) (by
      show readCall model leanDecls ["x"] i.assign (LeanHypothetical.eqC (LeanHypothetical.inst "b" (LeanHypothetical.fv "x")) (LeanHypothetical.inst "d" (LeanHypothetical.fv "x")) (LeanHypothetical.inst "B" (LeanHypothetical.fv "x"))) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_inst_x, hb, hd, hB,
        Option.bind_some, Option.map_some])

def unpackRow6 {env : VEnv} {U n : Nat} {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 6] j) :
    Σ' (A' C b d : VExpr) (u v : VLevel),
      formalE i.assign "A" = some A' ∧
      j = eqJ (.forallE A' b) (.forallE C d) (.sort (.imax u v)) ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 6)) (Γ := n) i (mkRowSlot 6 0) = eqJ A' C (.sort u) ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 6)) (Γ := n) i (mkRowSlot 6 1) = eqJ b d (.sort v) := by
  have hinfo : (formalE i.assign "A").isSome = true ∧ (formalE i.assign "C").isSome = true ∧
      (formalL i.assign "u").isSome = true ∧ (formalL i.assign "v").isSome = true ∧
      (formal1 i.assign "b").isSome = true ∧ (formal1 i.assign "d").isSome = true := by
    have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.piP (LeanHypothetical.fv "A") "b")
          (LeanHypothetical.piP (LeanHypothetical.fv "C") "d")
          (LeanHypothetical.sortP (LeanHypothetical.ap "lean:imax"
            [LeanHypothetical.fv "u", LeanHypothetical.fv "v"]))) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_pi_nil,
      LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_imax, LeanHypothetical.readLevel_fv,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨_, ⟨A', hA', b, hb, _⟩, _, ⟨C, hC, d, hd, _⟩, _, ⟨_, ⟨u, hu, v, hv, _⟩, _⟩, _⟩ := hc
    exact ⟨formalE_isSome_of_eq hA', formalE_isSome_of_eq hC, formalL_isSome_of_eq hu,
      formalL_isSome_of_eq hv, formal1_isSome_of_eq hb, formal1_isSome_of_eq hd⟩
  let A' := (formalE i.assign "A").get (binderA_isSome_pi i)
  let C := (formalE i.assign "C").get hinfo.2.1
  let u := (formalL i.assign "u").get hinfo.2.2.1
  let v := (formalL i.assign "v").get hinfo.2.2.2.1
  let b := (formal1 i.assign "b").get hinfo.2.2.2.2.1
  let d := (formal1 i.assign "d").get hinfo.2.2.2.2.2
  have hA' : formalE i.assign "A" = some A' := (Option.some_get (binderA_isSome_pi i)).symm
  have hC : formalE i.assign "C" = some C := (Option.some_get hinfo.2.1).symm
  have hu : formalL i.assign "u" = some u := (Option.some_get hinfo.2.2.1).symm
  have hv : formalL i.assign "v" = some v := (Option.some_get hinfo.2.2.2.1).symm
  have hb : formal1 i.assign "b" = some b := (Option.some_get hinfo.2.2.2.2.1).symm
  have hd : formal1 i.assign "d" = some d := (Option.some_get hinfo.2.2.2.2.2).symm
  refine ⟨A', C, b, d, u, v, hA', ?_, ?_, ?_⟩
  · have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.piP (LeanHypothetical.fv "A") "b")
          (LeanHypothetical.piP (LeanHypothetical.fv "C") "d")
          (LeanHypothetical.sortP (LeanHypothetical.ap "lean:imax"
            [LeanHypothetical.fv "u", LeanHypothetical.fv "v"]))) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_pi_nil,
      LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_imax, LeanHypothetical.readLevel_fv,
      hA', hC, hu, hv, hb, hd, Option.bind_some, Option.map_some, Option.some.injEq] at hc
    exact hc.symm
  · exact sig_premise_eq (LeanHypothetical.rowOp 6) i (mkRowSlot 6 0) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "A") (LeanHypothetical.fv "C") (LeanHypothetical.sortP (LeanHypothetical.fv "u"))) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
        LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_fv, hA', hC, hu,
        Option.bind_some, Option.map_some])
  · exact sig_premise_eq (LeanHypothetical.rowOp 6) i (mkRowSlot 6 1) (by
      show readCall model leanDecls ["x"] i.assign (LeanHypothetical.eqC (LeanHypothetical.inst "b" (LeanHypothetical.fv "x")) (LeanHypothetical.inst "d" (LeanHypothetical.fv "x")) (LeanHypothetical.sortP (LeanHypothetical.fv "v"))) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_inst_x,
        LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_fv, hb, hd, hv,
        Option.bind_some, Option.map_some])

def unpackRow7 {env : VEnv} {U n : Nat} {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 7] j) :
    Σ' (A' B e f : VExpr) (u : VLevel),
      j = eqJ e f B ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 7)) (Γ := n) i (mkRowSlot 7 0) = eqJ A' B (.sort u) ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 7)) (Γ := n) i (mkRowSlot 7 1) = eqJ e f A' := by
  have hinfo : (formalE i.assign "A").isSome = true ∧ (formalE i.assign "B").isSome = true ∧
      (formalL i.assign "u").isSome = true ∧ (formalE i.assign "e").isSome = true ∧
      (formalE i.assign "f").isSome = true := by
    have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.fv "e") (LeanHypothetical.fv "f") (LeanHypothetical.fv "B")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨e, he, f, hf, B, hB, _⟩ := hc
    have hr1 := i.premises (slots leanRows[LeanHypothetical.rowOp 7])[mkRowSlot 7 1] (List.getElem_mem _)
    change (readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "e") (LeanHypothetical.fv "f") (LeanHypothetical.fv "A"))).isSome = true at hr1
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, he, hf,
      Option.bind_some] at hr1
    cases hA' : formalE i.assign "A" with
    | none => simp [hA'] at hr1
    | some _ =>
        have hr0 := i.premises (slots leanRows[LeanHypothetical.rowOp 7])[mkRowSlot 7 0] (List.getElem_mem _)
        change (readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "A") (LeanHypothetical.fv "B") (LeanHypothetical.sortP (LeanHypothetical.fv "u")))).isSome = true at hr0
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
          LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_fv, hA', hB, Option.bind_some] at hr0
        cases hu : formalL i.assign "u" with
        | none => simp [hu] at hr0
        | some _ => exact ⟨rfl, formalE_isSome_of_eq hB, rfl, formalE_isSome_of_eq he, formalE_isSome_of_eq hf⟩
  let A' := (formalE i.assign "A").get hinfo.1
  let B := (formalE i.assign "B").get hinfo.2.1
  let u := (formalL i.assign "u").get hinfo.2.2.1
  let e := (formalE i.assign "e").get hinfo.2.2.2.1
  let f := (formalE i.assign "f").get hinfo.2.2.2.2
  have hA' : formalE i.assign "A" = some A' := (Option.some_get hinfo.1).symm
  have hB : formalE i.assign "B" = some B := (Option.some_get hinfo.2.1).symm
  have hu : formalL i.assign "u" = some u := (Option.some_get hinfo.2.2.1).symm
  have he : formalE i.assign "e" = some e := (Option.some_get hinfo.2.2.2.1).symm
  have hf : formalE i.assign "f" = some f := (Option.some_get hinfo.2.2.2.2).symm
  refine ⟨A', B, e, f, u, ?_, ?_, ?_⟩
  · have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.fv "e") (LeanHypothetical.fv "f") (LeanHypothetical.fv "B")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
      he, hf, hB, Option.bind_some, Option.map_some, Option.some.injEq] at hc
    exact hc.symm
  · exact sig_premise_eq (LeanHypothetical.rowOp 7) i (mkRowSlot 7 0) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "A") (LeanHypothetical.fv "B") (LeanHypothetical.sortP (LeanHypothetical.fv "u"))) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
        LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_fv, hA', hB, hu,
        Option.bind_some, Option.map_some])
  · exact sig_premise_eq (LeanHypothetical.rowOp 7) i (mkRowSlot 7 1) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "e") (LeanHypothetical.fv "f") (LeanHypothetical.fv "A")) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
        he, hf, hA', Option.bind_some, Option.map_some])

def unpackRow8 {env : VEnv} {U n : Nat} {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 8] j) :
    Σ' (A' e B a : VExpr),
      formalE i.assign "A" = some A' ∧
      j = eqJ (.app (.lam A' e) a) (e.inst a) (B.inst a) ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 8)) (Γ := n) i (mkRowSlot 8 0) = eqJ e e B ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 8)) (Γ := n) i (mkRowSlot 8 1) = eqJ a a A' := by
  have hinfo : (formalE i.assign "A").isSome = true ∧ (formal1 i.assign "e").isSome = true ∧
      (formal1 i.assign "B").isSome = true ∧ (formalE i.assign "a").isSome = true := by
    have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC
          (LeanHypothetical.ap "lean:app" [LeanHypothetical.lamP (LeanHypothetical.fv "A") "e", LeanHypothetical.fv "a"])
          (LeanHypothetical.inst "e" (LeanHypothetical.fv "a"))
          (LeanHypothetical.inst "B" (LeanHypothetical.fv "a"))) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_app,
      LeanHypothetical.readExpr_lam_nil, LeanHypothetical.readExpr_inst_nil,
      LeanHypothetical.readExpr_fv_nil, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨_, ⟨_, ⟨A', hA', e, he, _⟩, a, ha, _⟩, _, _, _, ⟨B, hB, _, _, _⟩, _⟩ := hc
    exact ⟨formalE_isSome_of_eq hA', formal1_isSome_of_eq he, formal1_isSome_of_eq hB,
      formalE_isSome_of_eq ha⟩
  let A' := (formalE i.assign "A").get (binderA_isSome_beta i)
  let e := (formal1 i.assign "e").get hinfo.2.1
  let B := (formal1 i.assign "B").get hinfo.2.2.1
  let a := (formalE i.assign "a").get hinfo.2.2.2
  have hA' : formalE i.assign "A" = some A' := (Option.some_get (binderA_isSome_beta i)).symm
  have he : formal1 i.assign "e" = some e := (Option.some_get hinfo.2.1).symm
  have hB : formal1 i.assign "B" = some B := (Option.some_get hinfo.2.2.1).symm
  have ha : formalE i.assign "a" = some a := (Option.some_get hinfo.2.2.2).symm
  refine ⟨A', e, B, a, hA', ?_, ?_, ?_⟩
  · have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC
          (LeanHypothetical.ap "lean:app" [LeanHypothetical.lamP (LeanHypothetical.fv "A") "e", LeanHypothetical.fv "a"])
          (LeanHypothetical.inst "e" (LeanHypothetical.fv "a"))
          (LeanHypothetical.inst "B" (LeanHypothetical.fv "a"))) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_app,
      LeanHypothetical.readExpr_lam_nil, LeanHypothetical.readExpr_inst_nil,
      LeanHypothetical.readExpr_fv_nil, hA', he, hB, ha, Option.bind_some, Option.map_some,
      Option.some.injEq] at hc
    exact hc.symm
  · exact sig_premise_eq (LeanHypothetical.rowOp 8) i (mkRowSlot 8 0) (by
      show readCall model leanDecls ["x"] i.assign (LeanHypothetical.eqC (LeanHypothetical.inst "e" (LeanHypothetical.fv "x")) (LeanHypothetical.inst "e" (LeanHypothetical.fv "x")) (LeanHypothetical.inst "B" (LeanHypothetical.fv "x"))) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_inst_x, he, hB,
        Option.bind_some, Option.map_some])
  · exact sig_premise_eq (LeanHypothetical.rowOp 8) i (mkRowSlot 8 1) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "a") (LeanHypothetical.fv "A")) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, ha, hA',
        Option.bind_some, Option.map_some])

def unpackRow9 {env : VEnv} {U n : Nat} {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 9] j) :
    Σ' (e A' B : VExpr),
      j = eqJ (.lam A' (.app e.lift (.bvar 0))) e (.forallE A' B) ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 9)) (Γ := n) i (mkRowSlot 9 0) = eqJ e e (.forallE A' B) := by
  have hinfo : (formalE i.assign "e").isSome = true ∧
      (formalE i.assign "A").isSome = true ∧ (formal1 i.assign "B").isSome = true := by
    have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC
          (LeanHypothetical.ap "lean:lam" [LeanHypothetical.fv "A",
            LeanHypothetical.bind "x" (LeanHypothetical.ap "lean:app" [LeanHypothetical.fv "e", LeanHypothetical.fv "x"])])
          (LeanHypothetical.fv "e")
          (LeanHypothetical.piP (LeanHypothetical.fv "A") "B")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC,
      LeanHypothetical.readExpr_eta _ "A" "e" (by decide),
      LeanHypothetical.readExpr_fv_nil, LeanHypothetical.readExpr_pi_nil,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨_, ⟨A', hA', e, he, _⟩, _, _, _, ⟨_, _, B, hB, _⟩, _⟩ := hc
    exact ⟨formalE_isSome_of_eq he, formalE_isSome_of_eq hA', formal1_isSome_of_eq hB⟩
  let e := (formalE i.assign "e").get hinfo.1
  let A' := (formalE i.assign "A").get hinfo.2.1
  let B := (formal1 i.assign "B").get hinfo.2.2
  have he : formalE i.assign "e" = some e := (Option.some_get hinfo.1).symm
  have hA' : formalE i.assign "A" = some A' := (Option.some_get hinfo.2.1).symm
  have hB : formal1 i.assign "B" = some B := (Option.some_get hinfo.2.2).symm
  refine ⟨e, A', B, ?_, ?_⟩
  · have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC
          (LeanHypothetical.ap "lean:lam" [LeanHypothetical.fv "A",
            LeanHypothetical.bind "x" (LeanHypothetical.ap "lean:app" [LeanHypothetical.fv "e", LeanHypothetical.fv "x"])])
          (LeanHypothetical.fv "e")
          (LeanHypothetical.piP (LeanHypothetical.fv "A") "B")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC,
      LeanHypothetical.readExpr_eta _ "A" "e" (by decide),
      LeanHypothetical.readExpr_fv_nil, LeanHypothetical.readExpr_pi_nil,
      he, hA', hB, Option.bind_some, Option.map_some, Option.some.injEq] at hc
    exact hc.symm
  · exact sig_premise_eq (LeanHypothetical.rowOp 9) i (mkRowSlot 9 0) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "e") (LeanHypothetical.fv "e") (LeanHypothetical.piP (LeanHypothetical.fv "A") "B")) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
        LeanHypothetical.readExpr_pi_nil, he, hA', hB, Option.bind_some, Option.map_some])

def unpackRow10 {env : VEnv} {U n : Nat} {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 10] j) :
    Σ' (p h kE : VExpr),
      j = eqJ h kE p ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 10)) (Γ := n) i (mkRowSlot 10 0) = eqJ p p (.sort .zero) ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 10)) (Γ := n) i (mkRowSlot 10 1) = eqJ h h p ∧
      (LeanLogicSource.theory env U leanRows).premise (o := .inl (LeanHypothetical.rowOp 10)) (Γ := n) i (mkRowSlot 10 2) = eqJ kE kE p := by
  have hinfo : (formalE i.assign "p").isSome = true ∧
      (formalE i.assign "h").isSome = true ∧ (formalE i.assign "k").isSome = true := by
    have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.fv "h") (LeanHypothetical.fv "k") (LeanHypothetical.fv "p")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC,
      LeanHypothetical.readExpr_fv_nil, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨h, hh, kE, hkE, p, hp, _⟩ := hc
    exact ⟨formalE_isSome_of_eq hp, formalE_isSome_of_eq hh, formalE_isSome_of_eq hkE⟩
  let p := (formalE i.assign "p").get hinfo.1
  let h := (formalE i.assign "h").get hinfo.2.1
  let kE := (formalE i.assign "k").get hinfo.2.2
  have hp : formalE i.assign "p" = some p := (Option.some_get hinfo.1).symm
  have hh : formalE i.assign "h" = some h := (Option.some_get hinfo.2.1).symm
  have hkE : formalE i.assign "k" = some kE := (Option.some_get hinfo.2.2).symm
  refine ⟨p, h, kE, ?_, ?_, ?_, ?_⟩
  · have hc : readCall model leanDecls [] i.assign
        (LeanHypothetical.eqC (LeanHypothetical.fv "h") (LeanHypothetical.fv "k") (LeanHypothetical.fv "p")) = some j := i.concl
    simp only [LeanHypothetical.readCall_eqC,
      LeanHypothetical.readExpr_fv_nil, hp, hh, hkE, Option.bind_some, Option.map_some,
      Option.some.injEq] at hc
    exact hc.symm
  · exact sig_premise_eq (LeanHypothetical.rowOp 10) i (mkRowSlot 10 0) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "p") (LeanHypothetical.fv "p") (LeanHypothetical.sortP (LeanHypothetical.ap "lean:zero" []))) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
        LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_zero, hp,
        Option.bind_some, Option.map_some])
  · exact sig_premise_eq (LeanHypothetical.rowOp 10) i (mkRowSlot 10 1) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "h") (LeanHypothetical.fv "h") (LeanHypothetical.fv "p")) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, hh, hp,
        Option.bind_some, Option.map_some])
  · exact sig_premise_eq (LeanHypothetical.rowOp 10) i (mkRowSlot 10 2) (by
      show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "k") (LeanHypothetical.fv "k") (LeanHypothetical.fv "p")) = _
      simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, hkE, hp,
        Option.bind_some, Option.map_some])

/-- Syntactic-head alignment for row premise conclusions in `LeanHypothetical.leanJudgments`. -/
theorem leanJudgments_row_concl {env : VEnv} {U n : Nat} {Hs : List LJ}
    {o : Fin leanRows.length} {j j' : LJ}
    (i : Instance model leanDecls leanRows[o] j)
    (s : Fin (slots leanRows[o]).length)
    (h : (LeanLogicSource.theory env U leanRows).premise (o := .inl o) (Γ := n) i s = j') :
    ((LeanHypothetical.leanJudgments env U).hypothesis (judgment := ⟨n, Hs, j⟩) (.inr ⟨.inl o, i⟩) s).concl = j' :=
  h

/-- Syntactic-head alignment for binder-extending premise hypotheses in `LeanHypothetical.leanJudgments`. -/
theorem leanJudgments_binder_hyps {env : VEnv} {U n : Nat} {o : Fin leanRows.length} {j : LJ}
    (i : Instance model leanDecls leanRows[o] j)
    (s : Fin (slots leanRows[o]).length)
    (hsc : (slots leanRows[o])[s].scope = [("x", LeanHypothetical.E)])
    (hf : (slots leanRows[o])[s].facts =
      [([("x", LeanHypothetical.E)],
        LeanHypothetical.lookupC (LeanHypothetical.fv "x") (LeanHypothetical.fv "A"))])
    {A : VExpr} (hA : formalE i.assign "A" = some A) (Hs : List LJ) :
    ((LeanHypothetical.leanJudgments env U).hypothesis (judgment := ⟨n, Hs, j⟩) (.inr ⟨.inl o, i⟩) s).hyps =
      lookupJ (.bvar 0) A.lift :: Hs.map (actJ model leanDecls (· + 1)) :=
  binderAssumes_eq (env := env) (U := U) (n := n) i s hsc hf hA Hs

/-- Cast the conclusion index of a `DAGRes` along an equality `c₁ = c₂`. -/
def DAGRes.castConcl {hs : List Preterm} {st : DAGState hs} {c₁ c₂ : Preterm}
    (h : c₁ = c₂) (r : DAGRes hs st c₁) : DAGRes hs st c₂ :=
  h ▸ r

/-- Non-recursive one-step `eqJ` premise compiler callback for authored row `o`. -/
abbrev RowPremCompiler (env : VEnv) (U : Nat) (hs : List Preterm)
    (n : Nat) (Hs : List LJ) {j : LJ} (o : Fin leanRows.length)
    (i : Instance model leanDecls leanRows[o] j) : Type :=
  ∀ (s : Fin (slots leanRows[o]).length)
    (sc' : ScopeCtx
      ((LeanHypothetical.leanJudgments env U).hypothesis (judgment := ⟨n, Hs, j⟩) (.inr ⟨.inl o, i⟩) s).vars
      ((LeanHypothetical.leanJudgments env U).hypothesis (judgment := ⟨n, Hs, j⟩) (.inr ⟨.inl o, i⟩) s).hyps)
    {l' r' A' : VExpr} (st' : DAGState hs),
    ((LeanHypothetical.leanJudgments env U).hypothesis (judgment := ⟨n, Hs, j⟩) (.inr ⟨.inl o, i⟩) s).concl = eqJ l' r' A' →
    DAGRes hs st' (mkEq world (num U) sc'.G (sc'.enc l') (sc'.enc r') (sc'.enc A'))

/-- Non-recursive step dispatcher for authored rows `0..4` (`Var`, `Symm`, `Trans`, `SortEq`, `App`). -/
def compileRow0to4 {env : VEnv} {U n : Nat} {hs : List Preterm} {Hs : List LJ} {j : LJ}
    (sc : ScopeCtx n Hs) (st : DAGState hs) {l r A : VExpr} (hj : j = eqJ l r A) :
    (k : Nat) → (hk : k < leanRows.length) → (hk5 : k < 5) →
    (i : Instance model leanDecls leanRows[(⟨k, hk⟩ : Fin leanRows.length)] j) →
    (prems : ∀ s : Fin (slots leanRows[(⟨k, hk⟩ : Fin leanRows.length)]).length,
      LeanHypothetical.Derives env U
        ((LeanHypothetical.leanJudgments env U).hypothesis (judgment := ⟨n, Hs, j⟩)
          (.inr ⟨.inl (⟨k, hk⟩ : Fin leanRows.length), i⟩) s)) →
    RowPremCompiler env U hs n Hs (⟨k, hk⟩ : Fin leanRows.length) i →
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc l) (sc.enc r) (sc.enc A))
  | 0, _, _, i, prems, _ =>
      let ⟨x, T, hj', hp0⟩ := unpackRow0 (env := env) (U := U) (n := n) i
      have hEq := eqJ_inj (hj.symm.trans hj')
      (emitVarStep (U := U) sc st (lookupHyp_of_derives (prems (mkRowSlot 0 0)) (leanJudgments_row_concl i _ hp0))).castConcl
        (by rw [hEq.1, hEq.2.1, hEq.2.2])
  | 1, _, _, i, _, recEq =>
      let ⟨a, b, T, hj', hp0⟩ := unpackRow1 (env := env) (U := U) (n := n) i
      have hEq := eqJ_inj (hj.symm.trans hj')
      ((recEq (mkRowSlot 1 0) sc st (leanJudgments_row_concl i _ hp0)).bind1
        (emitSymmStep sc)).castConcl (by rw [hEq.1, hEq.2.1, hEq.2.2])
  | 2, _, _, i, _, recEq =>
      let ⟨a, b, c', T, hj', hp0, hp1⟩ := unpackRow2 (env := env) (U := U) (n := n) i
      have hEq := eqJ_inj (hj.symm.trans hj')
      ((recEq (mkRowSlot 2 0) sc st (leanJudgments_row_concl i _ hp0)).bind2
        (fun st0 => recEq (mkRowSlot 2 1) sc st0 (leanJudgments_row_concl i _ hp1))
        (emitTransStep sc)).castConcl (by rw [hEq.1, hEq.2.1, hEq.2.2])
  | 3, _, _, i, prems, _ =>
      let ⟨ll, mm, hj', hp0⟩ := unpackRow3 (env := env) (U := U) (n := n) i
      have hEq := eqJ_inj (hj.symm.trans hj')
      have hLF := levelFacts_of_derives sc (prems (mkRowSlot 3 0)) (leanJudgments_row_concl i _ hp0)
      (emitSortEqStep sc st hLF.1 hLF.2.1 hLF.2.2).castConcl (by rw [hEq.1, hEq.2.1, hEq.2.2])
  | 4, _, _, i, _, recEq =>
      let ⟨f, g, a, c', A', B, hj', hp0, hp1⟩ := unpackRow4 (env := env) (U := U) (n := n) i
      have hEq := eqJ_inj (hj.symm.trans hj')
      ((recEq (mkRowSlot 4 0) sc st (leanJudgments_row_concl i _ hp0)).bind2
        (fun st0 => recEq (mkRowSlot 4 1) sc st0 (leanJudgments_row_concl i _ hp1))
        (emitAppStep sc)).castConcl (by rw [hEq.1, hEq.2.1, hEq.2.2])
  | k + 5, _, hk5, _, _, _ => False.elim (by omega)

/-- Cast a `ScopeCtx` along an equality of hypothesis lists without `▸` motive inference issues. -/
def ScopeCtx.castHyps {n : Nat} {Hs₁ Hs₂ : List LJ} (h : Hs₁ = Hs₂) (sc : ScopeCtx n Hs₁) :
    ScopeCtx n Hs₂ :=
  h ▸ sc

theorem ScopeCtx.castHyps_G {n : Nat} {Hs₁ Hs₂ : List LJ} (h : Hs₁ = Hs₂) (sc : ScopeCtx n Hs₁) :
    (sc.castHyps h).G = sc.G := by
  cases h; rfl

theorem ScopeCtx.castHyps_enc {n : Nat} {Hs₁ Hs₂ : List LJ} (h : Hs₁ = Hs₂) (sc : ScopeCtx n Hs₁)
    (e : VExpr) : (sc.castHyps h).enc e = sc.enc e := by
  cases h; rfl

theorem ScopeCtx.castHyps_mkEq {n : Nat} {Hs₁ Hs₂ : List LJ} (h : Hs₁ = Hs₂)
    (sc : ScopeCtx n Hs₁) (U : Nat) (l r A : VExpr) :
    mkEq world (num U) (sc.castHyps h).G ((sc.castHyps h).enc l) ((sc.castHyps h).enc r) ((sc.castHyps h).enc A) =
    mkEq world (num U) sc.G (sc.enc l) (sc.enc r) (sc.enc A) := by
  cases h; rfl

/-- Non-recursive step dispatcher for authored rows `5..8` (`Lam`, `Pi`, `Conv`, `Beta`). -/
def compileRow5to8 {env : VEnv} {U n : Nat} {hs : List Preterm} {Hs : List LJ} {j : LJ}
    (sc : ScopeCtx n Hs) (st : DAGState hs) {l r A : VExpr} (hj : j = eqJ l r A) :
    (k : Nat) → (hk : k < leanRows.length) → (hklo : 5 ≤ k) → (hkhi : k < 9) →
    (i : Instance model leanDecls leanRows[(⟨k, hk⟩ : Fin leanRows.length)] j) →
    RowPremCompiler env U hs n Hs (⟨k, hk⟩ : Fin leanRows.length) i →
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc l) (sc.enc r) (sc.enc A))
  | 5, _, _, _, i, recEq =>
      let ⟨A', C, b, d, B, u, hA', hj', hp0, hp1⟩ := unpackRow5 (env := env) (U := U) (n := n) i
      have hEq := eqJ_inj (hj.symm.trans hj')
      have hEqH := leanJudgments_binder_hyps (env := env) (U := U) (n := n) i (mkRowSlot 5 1) rfl rfl hA' Hs
      let scCast := (sc.push A').castHyps hEqH.symm
      ((recEq (mkRowSlot 5 0) sc st (leanJudgments_row_concl i _ hp0)).bind2
        (fun st0 => (recEq (mkRowSlot 5 1) scCast st0 (leanJudgments_row_concl i _ hp1)).castConcl
          (ScopeCtx.castHyps_mkEq hEqH.symm (sc.push A') U b d B))
        (emitLamStep sc)).castConcl (by rw [hEq.1, hEq.2.1, hEq.2.2])
  | 6, _, _, _, i, recEq =>
      let ⟨A', C, b, d, u, v, hA', hj', hp0, hp1⟩ := unpackRow6 (env := env) (U := U) (n := n) i
      have hEq := eqJ_inj (hj.symm.trans hj')
      have hEqH := leanJudgments_binder_hyps (env := env) (U := U) (n := n) i (mkRowSlot 6 1) rfl rfl hA' Hs
      let scCast := (sc.push A').castHyps hEqH.symm
      ((recEq (mkRowSlot 6 0) sc st (leanJudgments_row_concl i _ hp0)).bind2
        (fun st0 => (recEq (mkRowSlot 6 1) scCast st0 (leanJudgments_row_concl i _ hp1)).castConcl
          (ScopeCtx.castHyps_mkEq hEqH.symm (sc.push A') U b d (.sort v)))
        (emitPiStep sc)).castConcl (by rw [hEq.1, hEq.2.1, hEq.2.2])
  | 7, _, _, _, i, recEq =>
      let ⟨A', B, e, f, u, hj', hp0, hp1⟩ := unpackRow7 (env := env) (U := U) (n := n) i
      have hEq := eqJ_inj (hj.symm.trans hj')
      ((recEq (mkRowSlot 7 0) sc st (leanJudgments_row_concl i _ hp0)).bind2
        (fun st0 => recEq (mkRowSlot 7 1) sc st0 (leanJudgments_row_concl i _ hp1))
        (emitConvStep sc)).castConcl (by rw [hEq.1, hEq.2.1, hEq.2.2])
  | 8, _, _, _, i, recEq =>
      let ⟨A', e, B, a, hA', hj', hp0, hp1⟩ := unpackRow8 (env := env) (U := U) (n := n) i
      have hEq := eqJ_inj (hj.symm.trans hj')
      have hEqH := leanJudgments_binder_hyps (env := env) (U := U) (n := n) i (mkRowSlot 8 0) rfl rfl hA' Hs
      let scCast := (sc.push A').castHyps hEqH.symm
      (((recEq (mkRowSlot 8 0) scCast st (leanJudgments_row_concl i _ hp0)).castConcl
          (ScopeCtx.castHyps_mkEq hEqH.symm (sc.push A') U e e B)).bind2
        (fun st0 => recEq (mkRowSlot 8 1) sc st0 (leanJudgments_row_concl i _ hp1))
        (emitBetaStep sc)).castConcl (by rw [hEq.1, hEq.2.1, hEq.2.2])
  | 0, _, hklo, _, _, _ | 1, _, hklo, _, _, _ | 2, _, hklo, _, _, _
  | 3, _, hklo, _, _, _ | 4, _, hklo, _, _, _ => False.elim (by omega)
  | k + 9, _, _, hkhi, _, _ => False.elim (by omega)

/-- Non-recursive step dispatcher for authored rows `9..10` (`Eta`, `ProofIrrel`). -/
def compileRow9to10 {env : VEnv} {U n : Nat} {hs : List Preterm} {Hs : List LJ} {j : LJ}
    (sc : ScopeCtx n Hs) (st : DAGState hs) {l r A : VExpr} (hj : j = eqJ l r A) :
    (k : Nat) → (hk : k < leanRows.length) → (hklo : 9 ≤ k) →
    (i : Instance model leanDecls leanRows[(⟨k, hk⟩ : Fin leanRows.length)] j) →
    RowPremCompiler env U hs n Hs (⟨k, hk⟩ : Fin leanRows.length) i →
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc l) (sc.enc r) (sc.enc A))
  | 9, _, _, i, recEq =>
      let ⟨e, A', B, hj', hp0⟩ := unpackRow9 (env := env) (U := U) (n := n) i
      have hEq := eqJ_inj (hj.symm.trans hj')
      ((recEq (mkRowSlot 9 0) sc st (leanJudgments_row_concl i _ hp0)).bind1
        (emitEtaStep sc)).castConcl (by rw [hEq.1, hEq.2.1, hEq.2.2])
  | 10, _, _, i, recEq =>
      let ⟨p, h, kE, hj', hp0, hp1, hp2⟩ := unpackRow10 (env := env) (U := U) (n := n) i
      have hEq := eqJ_inj (hj.symm.trans hj')
      ((recEq (mkRowSlot 10 0) sc st (leanJudgments_row_concl i _ hp0)).bind3
        (fun st0 => recEq (mkRowSlot 10 1) sc st0 (leanJudgments_row_concl i _ hp1))
        (fun st1 => recEq (mkRowSlot 10 2) sc st1 (leanJudgments_row_concl i _ hp2))
        (emitProofIrrelStep sc)).castConcl (by rw [hEq.1, hEq.2.1, hEq.2.2])
  | 0, _, hklo, _, _ | 1, _, hklo, _, _ | 2, _, hklo, _, _ | 3, _, hklo, _, _ | 4, _, hklo, _, _
  | 5, _, hklo, _, _ | 6, _, hklo, _, _ | 7, _, hklo, _, _ | 8, _, hklo, _, _ => False.elim (by omega)
  | k + 11, hk, _, _, _ => False.elim (by have : k + 11 < 11 := hk; omega)

/-- **Direct single-pass DAG compiler** over all 14 rules of `LeanLogicSource.theory`:
checks `st.lookupId` BEFORE recursing (O(1) DAG sharing on identical subgoals!) and emits
directly into `DAGState` with ZERO intermediate `DerivFrom`, `AlphaDeriv`, `ElimDeriv`, or
`restrictCited` tree walks. -/
def compileEqDAG {env : VEnv} {U : Nat} {hs : List Preterm}
    (hypMap : Std.HashMap Preterm Nat) :
    {p : Sequent (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.judgments model leanDecls)} →
    (d : LeanHypothetical.Derives env U p) →
    (sc : ScopeCtx p.vars p.hyps) →
    (hAll : AllCitedInFacts hs d) →
    (st : DAGState hs) →
    {l r A : VExpr} → (hj : p.concl = eqJ l r A) →
    DAGRes hs st (mkEq world (num U) sc.G (sc.enc l) (sc.enc r) (sc.enc A))
  | ⟨_, _, _⟩, .node (.inl hyp) _, sc, _, _, _, _, _, hj =>
      False.elim (sc.no_eqJ_hyp (hj ▸ hyp))
  | ⟨_, _, _⟩, .node (.inr ⟨.inr .level, ⟨_, hv⟩⟩) _, _, _, _, _, _, _, hj =>
      False.elim (by have h := hj.symm.trans hv.2.2.2; simp only [eqJ, levelJ] at h; cases h)
  | ⟨_, _, _⟩, .node (.inr ⟨.inr (.const cn _), ⟨(ci, ls, ms), ⟨_, hcl, huv, hls, hms, hjeq⟩⟩⟩) prems,
      sc, hAll, st, l, r, A, hj =>
      let target := mkEq world (num U) sc.G (sc.enc l) (sc.enc r) (sc.enc A)
      match st.lookupId target with
      | some ⟨id, ⟨h⟩⟩ => ⟨st, id, h.1, h.2, DAGExt.refl st⟩
      | none =>
          have hEq := eqJ_inj (hj.symm.trans hjeq)
          have hLF := levelListFacts_of_prems sc ls ms hls hms (fun idx => prems idx)
          (emitConstStep hypMap sc st cn ci ls ms hAll hcl huv hls hLF.1 hLF.2.1 hLF.2.2).castConcl
            (by rw [hEq.1, hEq.2.1, hEq.2.2])
  | ⟨_, _, _⟩, .node (.inr ⟨.inr (.defeq _), ⟨(df, ls), ⟨_, hl, hr, ht, huv, hls, hjeq⟩⟩⟩) prems,
      sc, hAll, st, l, r, A, hj =>
      let target := mkEq world (num U) sc.G (sc.enc l) (sc.enc r) (sc.enc A)
      match st.lookupId target with
      | some ⟨id, ⟨h⟩⟩ => ⟨st, id, h.1, h.2, DAGExt.refl st⟩
      | none =>
          have hEq := eqJ_inj (hj.symm.trans hjeq)
          have hLF := levelListFacts_of_prems sc ls ls hls hls (fun idx => prems idx)
          (emitDefeqStep hypMap sc st df ls hAll hl hr ht huv hls hLF.1 hLF.2.2).castConcl
            (by rw [hEq.1, hEq.2.1, hEq.2.2])
  | ⟨n, Hs, _⟩, .node (.inr ⟨.inl ⟨k, hk⟩, i⟩) prems, sc, hAll, st, l, r, A, hj =>
      let target := mkEq world (num U) sc.G (sc.enc l) (sc.enc r) (sc.enc A)
      match st.lookupId target with
      | some ⟨id, ⟨h⟩⟩ => ⟨st, id, h.1, h.2, DAGExt.refl st⟩
      | none =>
          let recEq : RowPremCompiler env U hs n Hs (⟨k, hk⟩ : Fin leanRows.length) i :=
            fun s sc' {_ _ _} st' hj' => compileEqDAG hypMap (prems s) sc' (hAll s) st' hj'
          if h5 : k < 5 then
            compileRow0to4 sc st hj k hk h5 i prems recEq
          else if h9 : k < 9 then
            compileRow5to8 sc st hj k hk (by omega) h9 i recEq
          else
            compileRow9to10 sc st hj k hk (by omega) i recEq

/-! ## Section 5: Verified Top-Down DAG Dummy Compaction (`compactDAG`) -/

theorem pubCtx_regDeps (base : Nat) :
    ∀ (i sr : Nat) (deps : Finset Nat),
      (pubCtx base)[i]? = some (Binder.regular sr deps) → ∀ d ∈ deps, d < (pubCtx base).length := by
  intro i sr deps hi d hd
  cases i with
  | zero =>
      simp only [pubCtx, List.getElem?_cons_zero, Option.some.injEq] at hi
      cases hi; exact absurd hd (Finset.notMem_empty d)
  | succ j =>
      simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hi
      split at hi <;> cases hi

theorem extCtxS_pubCtx {base cap : Nat} (hle : base ≤ cap) :
    DummyCompaction.extCtxS (pubCtx base) exprSortIdx (cap - base) = pubCtx cap := by
  rw [DummyCompaction.extCtxS, pubCtx_append_dummies, show base + (cap - base) = cap by omega]

theorem pubCtx_length (base : Nat) : (pubCtx base).length = base + 1 := by
  simp [pubCtx]

/-- Linear-time deduplicating collector of dummy variable indices (`≥ B`) in a `Preterm`,
avoiding `List.append` and `List.eraseDups`. -/
def collectDummiesPreterm (B : Nat) : Preterm → List Nat → List Nat
  | .var i, acc => if B ≤ i then (if acc.contains i then acc else i :: acc) else acc
  | .term _, acc => acc
  | .app fn arg, acc => collectDummiesPreterm B arg (collectDummiesPreterm B fn acc)

theorem mem_collectDummiesPreterm_iff (B : Nat) (e : Preterm) (acc : List Nat) (v : Nat) :
    v ∈ collectDummiesPreterm B e acc ↔ v ∈ acc ∨ (B ≤ v ∧ Preterm.Occurs v e) := by
  induction e generalizing acc with
  | var i =>
      simp only [collectDummiesPreterm]
      by_cases hbi : B ≤ i
      · simp only [hbi, ↓reduceIte]
        by_cases hc : acc.contains i
        · simp only [hc, ↓reduceIte]
          constructor
          · intro h; exact .inl h
          · rintro (h | ⟨_, hv⟩)
            · exact h
            · cases hv; exact List.contains_iff_mem.mp hc
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          constructor
          · rintro (rfl | h)
            · exact .inr ⟨hbi, .var⟩
            · exact .inl h
          · rintro (h | ⟨_, hv⟩)
            · exact .inr h
            · cases hv; exact .inl rfl
      · simp only [hbi, ↓reduceIte]
        constructor
        · intro h; exact .inl h
        · rintro (h | ⟨hbv, hv⟩)
          · exact h
          · cases hv; exact absurd hbv hbi
  | term _ =>
      simp only [collectDummiesPreterm]
      constructor
      · intro h; exact .inl h
      · rintro (h | ⟨_, hv⟩); exact h; cases hv
  | app fn arg ihF ihA =>
      simp only [collectDummiesPreterm, ihA, ihF]
      constructor
      · rintro ((h | ⟨hbv, hf⟩) | ⟨hbv, ha⟩)
        · exact .inl h
        · exact .inr ⟨hbv, .function hf⟩
        · exact .inr ⟨hbv, .argument ha⟩
      · rintro (h | ⟨hbv, ho⟩)
        · exact .inl (.inl h)
        · cases ho with
          | function hf => exact .inl (.inr ⟨hbv, hf⟩)
          | argument ha => exact .inr ⟨hbv, ha⟩

def collectDummiesList (B : Nat) : List Preterm → List Nat → List Nat
  | [], acc => acc
  | a :: as, acc => collectDummiesList B as (collectDummiesPreterm B a acc)

theorem mem_collectDummiesList_iff (B : Nat) (as : List Preterm) (acc : List Nat) (v : Nat) :
    v ∈ collectDummiesList B as acc ↔ v ∈ acc ∨ (B ≤ v ∧ ∃ a ∈ as, Preterm.Occurs v a) := by
  induction as generalizing acc with
  | nil => simp [collectDummiesList]
  | cons a as ih =>
      simp only [collectDummiesList, ih, mem_collectDummiesPreterm_iff, List.mem_cons]
      constructor
      · rintro ((h | ⟨hbv, ho⟩) | ⟨hbv, b, hbm, ho⟩)
        · exact .inl h
        · exact .inr ⟨hbv, a, .inl rfl, ho⟩
        · exact .inr ⟨hbv, b, .inr hbm, ho⟩
      · rintro (h | ⟨hbv, b, rfl | hbm, ho⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr ⟨hbv, ho⟩)
        · exact .inr ⟨hbv, b, hbm, ho⟩

def collectDummiesNodes (B : Nat) : List DAGNode → List Nat → List Nat
  | [], acc => acc
  | .hyp _ :: ns, acc => collectDummiesNodes B ns acc
  | .theoremApp _ args _ :: ns, acc =>
      collectDummiesNodes B ns (collectDummiesList B args acc)

theorem mem_collectDummiesNodes_iff (B : Nat) (ns : List DAGNode) (acc : List Nat) (v : Nat) :
    v ∈ collectDummiesNodes B ns acc ↔
      v ∈ acc ∨ (B ≤ v ∧ ∃ nd ∈ ns, match nd with
        | .hyp _ => False
        | .theoremApp _ args _ => ∃ a ∈ args, Preterm.Occurs v a) := by
  induction ns generalizing acc with
  | nil => simp [collectDummiesNodes]
  | cons nd ns ih =>
      cases nd with
      | hyp idx =>
          simp only [collectDummiesNodes, ih, List.mem_cons]
          constructor
          · rintro (h | ⟨hbv, nd', hmem, hoc⟩)
            · exact .inl h
            · exact .inr ⟨hbv, nd', .inr hmem, hoc⟩
          · rintro (h | ⟨hbv, nd', rfl | hmem, hoc⟩)
            · exact .inl h
            · exact False.elim hoc
            · exact .inr ⟨hbv, nd', hmem, hoc⟩
      | theoremApp rule args children =>
          simp only [collectDummiesNodes, ih, mem_collectDummiesList_iff, List.mem_cons]
          constructor
          · rintro ((h | ⟨hbv, a, ha, ho⟩) | ⟨hbv, nd', hmem, hoc⟩)
            · exact .inl h
            · exact .inr ⟨hbv, .theoremApp rule args children, .inl rfl, a, ha, ho⟩
            · exact .inr ⟨hbv, nd', .inr hmem, hoc⟩
          · rintro (h | ⟨hbv, nd', rfl | hmem, hoc⟩)
            · exact .inl (.inl h)
            · exact .inl (.inr ⟨hbv, hoc⟩)
            · exact .inr ⟨hbv, nd', hmem, hoc⟩

def collectDummiesDAG (B : Nat) (nodes : Array DAGNode) : List Nat :=
  (collectDummiesNodes B nodes.toList []).reverse

theorem mem_collectDummiesDAG_iff (B : Nat) (nodes : Array DAGNode) (v : Nat) :
    v ∈ collectDummiesDAG B nodes ↔
      B ≤ v ∧ ∃ (i : Nat) (hi : i < nodes.size), match nodes[i] with
        | .hyp _ => False
        | .theoremApp _ args _ => ∃ a ∈ args, Preterm.Occurs v a := by
  simp only [collectDummiesDAG, List.mem_reverse, mem_collectDummiesNodes_iff,
    List.not_mem_nil, false_or]
  constructor
  · rintro ⟨hbv, nd, hmem, hoc⟩
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    have hiA : i < nodes.size := by simpa using hi
    have hndEq : nodes[i]'hiA = nd := by simpa using hget
    exact ⟨hbv, i, hiA, hndEq.symm ▸ hoc⟩
  · rintro ⟨hbv, i, hi, hoc⟩
    have hmem : nodes[i] ∈ nodes.toList :=
      List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩
    exact ⟨hbv, nodes[i], hmem, hoc⟩

/-- Zero-allocation sharing-preserving variable renamer: returns `(false, e)` (reusing the exact
input pointer) whenever `f` fixes every variable occurring in `e`. -/
def renameVarsNoop (f : Nat → Nat) : Preterm → Bool × Preterm
  | e@(.var i) =>
      let j := f i
      if j == i then (false, e) else (true, .var j)
  | e@(.term _) => (false, e)
  | e@(.app a b) =>
      let (ca, a') := renameVarsNoop f a
      let (cb, b') := renameVarsNoop f b
      if ca || cb then (true, .app a' b') else (false, e)

theorem renameVarsNoop_spec (f : Nat → Nat) (e : Preterm) :
    (renameVarsNoop f e).2 = renameVars f e ∧ ((renameVarsNoop f e).1 = false → renameVars f e = e) := by
  induction e with
  | var i =>
      simp only [renameVarsNoop, renameVars]
      split
      · rename_i h; have heq := beq_iff_eq.mp h; exact ⟨by simp [heq], fun _ => by simp [heq]⟩
      · exact ⟨rfl, fun h => by cases h⟩
  | term t => exact ⟨rfl, fun _ => rfl⟩
  | app a b iha ihb =>
      simp only [renameVarsNoop, renameVars]
      cases ha : renameVarsNoop f a with
      | mk ca a' =>
        cases hb : renameVarsNoop f b with
        | mk cb b' =>
          rw [ha] at iha; rw [hb] at ihb
          dsimp only at iha ihb
          cases ca <;> cases cb
          · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by rw [iha.2 rfl, ihb.2 rfl], fun _ => by rw [iha.2 rfl, ihb.2 rfl]⟩
          · exact ⟨by simp only [Bool.false_or, ↓reduceIte]; rw [iha.1, ihb.1], fun h => by simp at h⟩
          · exact ⟨by simp only [Bool.true_or, ↓reduceIte]; rw [iha.1, ihb.1], fun h => by simp at h⟩
          · exact ⟨by simp only [Bool.true_or, ↓reduceIte]; rw [iha.1, ihb.1], fun h => by simp at h⟩

/-- O(1) check whether every entry in `ρ` maps its key to itself (`p.1 == p.2`). -/
def isIdentityRen (ρ : List (Nat × Nat)) : Bool :=
  ρ.all (fun p => p.1 == p.2)

theorem applyRen_of_isIdentityRen {B : Nat} {ρ : List (Nat × Nat)}
    (hid : isIdentityRen ρ = true) (v : Nat) : applyRen B ρ v = v := by
  simp only [applyRen]
  split
  · rfl
  · have hlk : ∀ (xs : List (Nat × Nat)), xs.all (fun p => p.1 == p.2) = true →
        (xs.lookup v).getD v = v := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons p tl ih =>
          intro hall
          simp only [List.all_cons, Bool.and_eq_true] at hall
          simp only [List.lookup]
          split
          · rename_i heq
            have h1 := beq_iff_eq.mp heq
            have h2 := beq_iff_eq.mp hall.1
            simp [h1, h2]
          · exact ih hall.2
    exact hlk ρ hid

/-- O(1)-fast-path sharing-preserving renamer for `applyRen B ρ`: returns `e` immediately without
traversing `e` when `isIdentityRen ρ = true`, and reuses unchanged subtrees via `renameVarsNoop`
otherwise. -/
def renameVarsFastRen (B : Nat) (ρ : List (Nat × Nat)) (e : Preterm) : Preterm :=
  if isIdentityRen ρ then e else (renameVarsNoop (applyRen B ρ) e).2

theorem renameVarsFastRen_eq (B : Nat) (ρ : List (Nat × Nat)) (e : Preterm) :
    renameVarsFastRen B ρ e = renameVars (applyRen B ρ) e := by
  unfold renameVarsFastRen
  split
  · rename_i hid
    exact (renameVars_id_of_eq fun v _ => applyRen_of_isIdentityRen hid v).symm
  · exact (renameVarsNoop_spec (applyRen B ρ) e).1

def renameArgsFastRen (B : Nat) (ρ : List (Nat × Nat)) (args : List Preterm) : List Preterm :=
  if isIdentityRen ρ then args else args.map (fun a => (renameVarsNoop (applyRen B ρ) a).2)

theorem renameArgsFastRen_eq (B : Nat) (ρ : List (Nat × Nat)) (args : List Preterm) :
    renameArgsFastRen B ρ args = args.map (renameVars (applyRen B ρ)) := by
  unfold renameArgsFastRen
  split
  · rename_i hid
    induction args with
    | nil => rfl
    | cons a as ih =>
        rw [List.map_cons, ← ih, renameVars_id_of_eq fun v _ => applyRen_of_isIdentityRen hid v]
  · induction args with
    | nil => rfl
    | cons a as ih =>
        simp only [List.map_cons, ih, (renameVarsNoop_spec (applyRen B ρ) a).1]

/-- Slot allocator that preserves identity slots `(v, v)` whenever `v ≤ lim` and `v` is not yet
occupied, falling back to `firstFreeFrom` only for variables above `lim` or conflicting slots.
Keeps `isIdentityRen ρNode = true` on all sub-DAGs within the MMB bound-variable limit. -/
def allocFreshPreferSelf (B lim : Nat) (ρ : List (Nat × Nat)) : List Nat → List (Nat × Nat)
  | [] => ρ
  | v :: vs =>
      if ρ.any (fun p => p.1 == v) then allocFreshPreferSelf B lim ρ vs
      else
        let used := ρ.map Prod.snd
        let slot :=
          if v ≤ lim && !used.contains v then v
          else firstFreeFrom used B (used.length + 1)
        allocFreshPreferSelf B lim ((v, slot) :: ρ) vs

theorem allocFreshPreferSelf_spec {B lim : Nat} {ρ : List (Nat × Nat)} {vs : List Nat}
    (hwf : RenWF B ρ) (hge : ∀ v ∈ vs, B ≤ v) :
    RenWF B (allocFreshPreferSelf B lim ρ vs) ∧
    (∀ p ∈ ρ, p ∈ allocFreshPreferSelf B lim ρ vs) ∧
    (∀ v ∈ vs, v ∈ (allocFreshPreferSelf B lim ρ vs).map Prod.fst) := by
  induction vs generalizing ρ with
  | nil => exact ⟨hwf, fun _ h => h, fun _ h => nomatch h⟩
  | cons v vs ih =>
      unfold allocFreshPreferSelf
      have hvGe : B ≤ v := hge v List.mem_cons_self
      have hvsGe : ∀ w ∈ vs, B ≤ w := fun w hw => hge w (List.mem_cons_of_mem _ hw)
      by_cases hany : ρ.any (fun p => p.1 == v) = true
      · simp only [hany, ↓reduceIte]
        obtain ⟨hwf', hsub', hcov'⟩ := ih hwf hvsGe
        refine ⟨hwf', hsub', fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | htl
        · obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.mp hany
          exact List.mem_map.mpr ⟨p, hsub' p hp, beq_iff_eq.mp hpeq⟩
        · exact hcov' w htl
      · simp only [hany, Bool.false_eq_true, ↓reduceIte]
        have hvNotKey : v ∉ ρ.map Prod.fst := by
          intro hm
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
          exact hany (List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hpeq⟩)
        let used := ρ.map Prod.snd
        let slot := if v ≤ lim && !used.contains v then v else firstFreeFrom used B (used.length + 1)
        have hslot : slot ∉ used ∧ B ≤ slot := by
          dsimp only [slot]
          split
          · rename_i hself
            have hnot : v ∉ used := by
              have h2 := (Bool.and_eq_true .. |>.mp hself).2
              simpa [Bool.not_eq_true'] using h2
            exact ⟨hnot, hvGe⟩
          · refine firstFreeFrom_spec used B (used.length + 1) ?_
            have hle := List.length_filter_le (fun x => decide (B ≤ x)) used
            omega
        have hwf1 : RenWF B ((v, slot) :: ρ) :=
          { keys_ge := fun p hp => by
              rcases List.mem_cons.mp hp with rfl | htl
              · exact hvGe
              · exact hwf.keys_ge p htl
            vals_ge := fun p hp => by
              rcases List.mem_cons.mp hp with rfl | htl
              · exact hslot.2
              · exact hwf.vals_ge p htl
            keys_nodup := List.nodup_cons.mpr ⟨hvNotKey, hwf.keys_nodup⟩
            vals_nodup := List.nodup_cons.mpr ⟨hslot.1, hwf.vals_nodup⟩ }
        obtain ⟨hwf', hsub', hcov'⟩ := ih hwf1 hvsGe
        refine ⟨hwf', fun p hp => hsub' p (List.mem_cons_of_mem _ hp), fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | htl
        · exact List.mem_map.mpr ⟨(w, slot), hsub' (w, slot) List.mem_cons_self, rfl⟩
        · exact hcov' w htl

/-- Non-mutual structural helper compacting a list of child DAG node IDs under renaming `f`,
given a one-step callback for child indices strictly smaller than `id`. -/
def compactChildren {base : Nat} {hs : List Preterm}
    {srcDag : WitnessDAG} {srcConcls : Array Preterm}
    (hsize : srcDag.nodes.size = srcConcls.size)
    (id : Nat) (hid : id < srcDag.nodes.size)
    (ρNode : List (Nat × Nat))
    (step : ∀ (c : Nat) (hc : c < id),
      (∀ v, Preterm.Occurs v (srcConcls[c]'(hsize ▸ Nat.lt_trans hc hid)) →
        v < base + 1 ∨ v ∈ ρNode.map Prod.fst) →
      (stCur : DAGState hs) → base ≤ stCur.cap →
      DAGRes hs stCur (renameVars (applyRen (base + 1) ρNode)
        (srcConcls[c]'(hsize ▸ Nat.lt_trans hc hid)))) :
    (cs : List Nat) →
    (∀ c ∈ cs, c < id) →
    (∀ c ∈ cs, ∃ hcid : c < srcDag.nodes.size,
      ∀ v, Preterm.Occurs v (srcConcls[c]'(hsize ▸ hcid)) →
        v < base + 1 ∨ v ∈ ρNode.map Prod.fst) →
    (stCur : DAGState hs) → base ≤ stCur.cap →
    Σ' (st' : DAGState hs) (cs' : List Nat),
      DAGExt stCur st' ∧
      List.Forall₂ (fun c c' =>
        ∃ (h1 : c < srcConcls.size) (h2 : c' < st'.concls.size),
          st'.concls[c'] = renameVars (applyRen (base + 1) ρNode) srcConcls[c]) cs cs'
  | [], _, _, stCur, _ => PSigma.mk stCur (PSigma.mk [] ⟨DAGExt.refl stCur, .nil⟩)
  | c :: cs, hltC, hcovC, stCur, hbCur =>
      have hcId : c < id := hltC c List.mem_cons_self
      have hcid : c < srcDag.nodes.size := Nat.lt_trans hcId hid
      have hcov1 : ∀ v, Preterm.Occurs v (srcConcls[c]'(hsize ▸ hcid)) →
          v < base + 1 ∨ v ∈ ρNode.map Prod.fst := (hcovC c List.mem_cons_self).2
      let ⟨st1, id1, hlt1, hc1, hext1⟩ := step c hcId hcov1 stCur hbCur
      let recRes := compactChildren hsize id hid ρNode step cs
        (fun x hx => hltC x (List.mem_cons_of_mem _ hx))
        (fun x hx => hcovC x (List.mem_cons_of_mem _ hx))
        st1 (Nat.le_trans hbCur hext1.cap_le)
      let st' := recRes.1
      let cs' := recRes.2.1
      have hr1P := NodeAt.preserve ⟨hlt1, hc1⟩ recRes.2.2.1;
      PSigma.mk st' (PSigma.mk (id1 :: cs')
        ⟨hext1.trans recRes.2.2.1,
          .cons ⟨hsize ▸ hcid, st'.valid.size_eq ▸ hr1P.1, hr1P.2⟩ recRes.2.2.2⟩)

/-- Top-down memoized dummy-variable compaction on a verified `WitnessDAG`, terminating
by topological node index `id` and reusing `conclCache` for O(1) sharing of compacted nodes. -/
def compactNodeDAG {base cap : Nat} {hs : List Preterm}
    (hbaseCap : base ≤ cap)
    (hhyps : ∀ h ∈ hs, Preterm.VarsBelow (base + 1) h)
    {srcDag : WitnessDAG} {srcConcls : Array Preterm}
    (hsrc : DAGChecks (pubCtx cap) hs srcDag srcConcls)
    (id : Nat) (hid : id < srcDag.nodes.size)
    (ρ : List (Nat × Nat)) (hwfρ : RenWF (base + 1) ρ)
    (hcov : ∀ v, Preterm.Occurs v (srcConcls[id]'(hsrc.size_eq ▸ hid)) →
      v < base + 1 ∨ v ∈ ρ.map Prod.fst)
    (st : DAGState hs) (hbase : base ≤ st.cap) :
    DAGRes hs st (renameVars (applyRen (base + 1) ρ) (srcConcls[id]'(hsrc.size_eq ▸ hid))) :=
  let B := base + 1
  let target := renameVarsFastRen B ρ (srcConcls[id]'(hsrc.size_eq ▸ hid))
  have htargetEq : target = renameVars (applyRen B ρ) (srcConcls[id]'(hsrc.size_eq ▸ hid)) :=
    renameVarsFastRen_eq B ρ _
  match st.lookupId target with
  | some ⟨idHit, ⟨hHit⟩⟩ => ⟨st, idHit, hHit.1, hHit.2.trans htargetEq, DAGExt.refl st⟩
  | none =>
      match hnd : srcDag.nodes[id] with
      | .hyp idx => by
          have hok := hsrc.nodes_ok id hid
          rw [hnd] at hok
          have hvb : Preterm.VarsBelow B (srcConcls[id]'(hsrc.size_eq ▸ hid)) :=
            hhyps _ (List.mem_of_getElem? hok)
          have hId : renameVars (applyRen B ρ) (srcConcls[id]'(hsrc.size_eq ▸ hid)) =
              srcConcls[id]'(hsrc.size_eq ▸ hid) :=
            renameVars_id_of_eq fun v hv => applyRen_of_lt (hvb.occurs_lt hv)
          exact (st.pushHyp idx (srcConcls[id]'(hsrc.size_eq ▸ hid)) hok).castConcl hId.symm
      | .theoremApp rule args children => by
          have hok := hsrc.nodes_ok id hid
          rw [hnd] at hok
          have hlt : ∀ c ∈ children, c < id := hok.1
          let conclDs := collectDummiesPreterm B (srcConcls[id]'(hsrc.size_eq ▸ hid)) []
          let ds := (collectDummiesList B args []).mergeSort (· ≤ ·)
          let ρKeep := ρ.filter (fun p => conclDs.contains p.1)
          let ρNode := allocFreshPreferSelf B ProofEncoding.maxBoundVars ρKeep ds
          let f := applyRen B ρNode
          let nodeMax := maxSlot B ρNode
          have hdsGe : ∀ v ∈ ds, B ≤ v := by
            intro v hv
            rcases (mem_collectDummiesList_iff B args [] v).mp (List.mem_mergeSort.mp hv) with h | ⟨hbv, _⟩
            · cases h
            · exact hbv
          have hwfKeep : RenWF B ρKeep := renWF_filter hwfρ _
          obtain ⟨hwfNode, hkeepSub, hdsCov⟩ := allocFreshPreferSelf_spec (lim := ProofEncoding.maxBoundVars) hwfKeep hdsGe
          have hargsCov : ∀ a ∈ args, ∀ v, Preterm.Occurs v a → v < B ∨ v ∈ ρNode.map Prod.fst := by
            intro a ha v hv
            by_cases hltB : v < B
            · exact .inl hltB
            · right
              exact hdsCov v (List.mem_mergeSort.mpr ((mem_collectDummiesList_iff B args [] v).mpr
                (.inr ⟨Nat.le_of_not_lt hltB, a, ha, hv⟩)))
          -- Extract existential witnesses in Prop, recurse on `children` directly (computably!).
          have hex : ∃ (decl : TheoremDecl) (inst : TheoremInstance),
              leanAlphaTheory.theoremSignature rule = some decl ∧
              TheoremDecl.Instantiates leanAlphaTheory.termSignature (pubCtx cap) decl args inst ∧
              inst.conclusion = srcConcls[id]'(hsrc.size_eq ▸ hid) ∧
              List.Forall₂ (fun c h => ∃ hc : c < srcConcls.size, srcConcls[c] = h) children inst.hypotheses :=
            hok.2
          -- Recurse on `children` using `compactPremList` via `children.map (fun c => ...)`?
          -- Wait: `inst.hypotheses` is in `Prop`! We don't need `inst.hypotheses` to recurse on `children`:
          -- we already have `srcConcls[c]` for every `c ∈ children` directly from `c < id < srcDag.nodes.size`!
          have hchildCov : ∀ (c : Nat) (hc : c ∈ children),
              ∃ hcid : c < srcDag.nodes.size,
                ∀ v, Preterm.Occurs v (srcConcls[c]'(hsrc.size_eq ▸ hcid)) →
                  v < B ∨ v ∈ ρNode.map Prod.fst := by
            intro c hc
            have hcid : c < srcDag.nodes.size := Nat.lt_trans (hlt c hc) hid
            refine ⟨hcid, fun v hv => ?_⟩
            obtain ⟨decl, inst, _, hinst, _, hfa⟩ := hex
            have hmemH : ∃ h ∈ inst.hypotheses, srcConcls[c]'(hsrc.size_eq ▸ hcid) = h := by
              have hgen : ∀ {cs : List Nat} {hs' : List Preterm},
                  List.Forall₂ (fun c' h' => ∃ hsz : c' < srcConcls.size, srcConcls[c'] = h') cs hs' →
                  ∀ {c'}, c' ∈ cs → ∃ h' ∈ hs', ∃ hsz : c' < srcConcls.size, srcConcls[c'] = h' := by
                intro cs hs' hrel; induction hrel with
                | nil => intro _ hmem; cases hmem
                | cons h1 _ ihr =>
                    intro c' hmem
                    rcases List.mem_cons.mp hmem with rfl | htl
                    · exact ⟨_, List.mem_cons_self, h1⟩
                    · obtain ⟨h', hm', h2⟩ := ihr htl
                      exact ⟨h', List.mem_cons_of_mem _ hm', h2⟩
              obtain ⟨h', hm', _, heq⟩ := hgen hfa hc
              exact ⟨h', hm', heq⟩
            obtain ⟨h', hm', heq⟩ := hmemH
            rw [heq] at hv
            have hsub : ∃ t, Preterm.Substitutes (Substitution.ofList args) t h' := by
              have hfaH := hinst.hypotheses
              generalize decl.hypotheses = dhyps at hfaH
              generalize inst.hypotheses = ihyps at hfaH hm'
              induction hfaH with
              | nil => cases hm'
              | cons h1 _ ihr =>
                  rcases List.mem_cons.mp hm' with rfl | htl
                  · exact ⟨_, h1⟩
                  · exact ihr htl
            obtain ⟨_, hsubC⟩ := hsub
            obtain ⟨a, ha, hva⟩ := occurs_of_substitutes hsubC hv
            exact hargsCov a ha v hva
          let chRes := compactChildren hsrc.size_eq id hid ρNode
            (fun c hcId hcov1 stCur hbCur =>
              compactNodeDAG hbaseCap hhyps hsrc c (Nat.lt_trans hcId hid) ρNode hwfNode hcov1 stCur hbCur)
            children hlt hchildCov st hbase
          let st1 := chRes.1
          let children' := chRes.2.1
          have hext1 := chRes.2.2.1
          have hchRel := chRes.2.2.2
          have hnodeMaxGe : B ≤ nodeMax := maxSlot_ge B ρNode
          let ⟨st2, ⟨hcap2, hext2⟩⟩ := st1.ensureCap (nodeMax - 1)
          have hbase2 : base ≤ st2.cap := Nat.le_trans hbase (Nat.le_trans hext1.cap_le hext2.cap_le)
          have hM : nodeMax ≤ st2.cap + 1 := by omega
          have hargsFastEq : renameArgsFastRen B ρNode args = args.map (renameVars f) :=
            renameArgsFastRen_eq B ρNode args
          have hnodeOk : NodeChecks (pubCtx st2.cap) hs st2.concls st2.dag.nodes.size
              (.theoremApp rule (renameArgsFastRen B ρNode args) children') target := by
            rw [hargsFastEq, htargetEq]
            obtain ⟨decl, inst, hsig, hinst, hconclEq, hfa⟩ := hex
            have hconclAgree : renameVars f inst.conclusion =
                renameVars (applyRen B ρ) (srcConcls[id]'(hsrc.size_eq ▸ hid)) := by
              rw [← hconclEq]
              apply renameVars_congr
              intro v hv
              rcases hcov v (hconclEq ▸ hv) with hltB | hmem
              · dsimp only [f, B]; rw [applyRen_of_lt hltB, applyRen_of_lt hltB]
              · obtain ⟨⟨v', slot⟩, hpMem, hpEq⟩ := List.mem_map.mp hmem
                dsimp only at hpEq; subst hpEq
                have hvGe : B ≤ v' := hwfρ.keys_ge _ hpMem
                have hvConcl : v' ∈ conclDs :=
                  (mem_collectDummiesPreterm_iff B _ [] v').mpr (.inr ⟨hvGe, hconclEq ▸ hv⟩)
                have hpKeep : (v', slot) ∈ ρKeep :=
                  List.mem_filter.mpr ⟨hpMem, by simpa using hvConcl⟩
                dsimp only [f, ρNode]; rw [applyRen_of_mem hwfNode (hkeepSub _ hpKeep), applyRen_of_mem hwfρ hpMem]
            have hadmSrc : Substitution.Admissible leanAlphaTheory.termSignature decl.arguments
                (DummyCompaction.extCtxS (pubCtx base) exprSortIdx (cap - base)) args := by
              rw [extCtxS_pubCtx hbaseCap]; exact hinst.admissible
            have hadm'0 : Substitution.Admissible leanAlphaTheory.termSignature decl.arguments
                (DummyCompaction.extCtxS (pubCtx base) exprSortIdx ((st2.cap + 1) - (pubCtx base).length))
                (args.map (renameVars (applyRen (pubCtx base).length ρNode))) :=
              renameVars_admissible (M := st2.cap + 1)
                (by simpa [pubCtx_length] using hwfNode)
                (by simpa [pubCtx_length] using hM)
                (pubCtx_regDeps base) hadmSrc
                (by rw [pubCtx_length]; exact hargsCov)
            have hadm' : Substitution.Admissible leanAlphaTheory.termSignature decl.arguments
                (pubCtx st2.cap) (args.map (renameVars f)) := by
              simpa [f, B, pubCtx_length, show st2.cap + 1 - (base + 1) = st2.cap - base by omega,
                extCtxS_pubCtx hbase2] using hadm'0
            have hinst' : TheoremDecl.Instantiates leanAlphaTheory.termSignature (pubCtx st2.cap) decl
                (args.map (renameVars f))
                ⟨inst.hypotheses.map (renameVars f), renameVars f inst.conclusion⟩ :=
              ⟨hadm', renameVars_substitutesList hinst.hypotheses, renameVars_substitutes hinst.conclusion⟩
            have hlt' : ∀ c' ∈ children', c' < st2.dag.nodes.size := by
              intro c' hc'
              have hsz : ∀ {cs cs' : List Nat},
                  List.Forall₂ (fun c c' => ∃ (_ : c < srcConcls.size) (h2 : c' < st1.concls.size),
                    st1.concls[c'] = renameVars f srcConcls[c]) cs cs' →
                  ∀ {x}, x ∈ cs' → x < st1.concls.size := by
                intro cs cs' hrel; induction hrel with
                | nil => intro _ hm; cases hm
                | cons h1 _ ihr =>
                    intro x hm; rcases List.mem_cons.mp hm with rfl | htl
                    · exact h1.2.1
                    · exact ihr htl
              have h1 := hsz hchRel hc'
              exact st2.valid.size_eq.symm ▸ Nat.lt_of_lt_of_le h1 hext2.size_le
            have hfa' : List.Forall₂ (fun c' h' => ∃ hc : c' < st2.concls.size, st2.concls[c'] = h')
                children' (inst.hypotheses.map (renameVars f)) := by
              have hcomb : ∀ {cs cs' : List Nat} {hs' : List Preterm},
                  List.Forall₂ (fun c h => ∃ hc : c < srcConcls.size, srcConcls[c] = h) cs hs' →
                  List.Forall₂ (fun c c' => ∃ (_ : c < srcConcls.size) (h2 : c' < st1.concls.size),
                    st1.concls[c'] = renameVars f srcConcls[c]) cs cs' →
                  List.Forall₂ (fun c' h' => ∃ hc : c' < st2.concls.size, st2.concls[c'] = h')
                    cs' (hs'.map (renameVars f)) := by
                intro cs cs' hs' h1 h2
                induction h1 generalizing cs' with
                | nil => cases h2; exact .nil
                | cons ha _ ihf =>
                    cases h2 with
                    | cons hb h2' =>
                        obtain ⟨_, h2sz, h2eq⟩ := hb
                        have hsz2 : _ < st2.concls.size := Nat.lt_of_lt_of_le h2sz hext2.size_le
                        refine .cons ⟨hsz2, ?_⟩ (ihf h2')
                        rw [hext2.concl_eq _ h2sz, h2eq, ha.2]
              exact hcomb hfa hchRel
            exact ⟨hlt', decl, ⟨inst.hypotheses.map (renameVars f), renameVars f inst.conclusion⟩,
              hsig, hinst', hconclAgree, hfa'⟩
          let res := st2.pushCheckedNode (.theoremApp rule (renameArgsFastRen B ρNode args) children') target hnodeOk
          exact DAGRes.mk res.st res.root res.root_lt (res.concl_eq.trans htargetEq) (hext1.trans (hext2.trans res.ext))
termination_by id
decreasing_by exact hcId

/-- Compacted DAG bundle carrying its verified `DAGChecks` invariant at `pubCtx (base + numDummies)`. -/
structure CompactedDAG (base : Nat) (hs : List Preterm) (targetConcl : Preterm) where
  dag : WitnessDAG
  concls : Array Preterm
  root : Nat
  numDummies : Nat
  root_lt : root < dag.nodes.size
  valid : DAGChecks (pubCtx (base + numDummies)) hs dag concls
  concl_eq : concls[root]'(valid.size_eq ▸ root_lt) = targetConcl

/-- Compact internal dummy variables (`≥ base + 1`) of a verified `WitnessDAG`, returning a
`CompactedDAG` checked at `pubCtx (base + numDummies)`. -/
def compactDAG {base cap : Nat} {hs : List Preterm} {targetConcl : Preterm}
    (hbaseCap : base ≤ cap)
    (hhyps : ∀ h ∈ hs, Preterm.VarsBelow (base + 1) h)
    (hconclVB : Preterm.VarsBelow (base + 1) targetConcl)
    {srcDag : WitnessDAG} {srcConcls : Array Preterm}
    (hsrc : DAGChecks (pubCtx cap) hs srcDag srcConcls)
    (root : Nat) (hroot : root < srcDag.nodes.size)
    (hrootConcl : srcConcls[root]'(hsrc.size_eq ▸ hroot) = targetConcl) :
    CompactedDAG base hs targetConcl := by
  if hfitCap : cap ≤ ProofEncoding.maxBoundVars then
    have hEqCap : base + (cap - base) = cap := by omega
    exact
      { dag := srcDag
        concls := srcConcls
        root := root
        numDummies := cap - base
        root_lt := hroot
        valid := hEqCap.symm ▸ hsrc
        concl_eq := hrootConcl }
  else
  let B := base + 1
  let used := (collectDummiesDAG B srcDag.nodes).mergeSort (· ≤ ·)
  let ρGlobal := allocFreshPreferSelf B ProofEncoding.maxBoundVars [] used
  let M := maxSlot B ρGlobal
  if hfit : M - 1 ≤ ProofEncoding.maxBoundVars then
    let f := applyRen B ρGlobal
    let numDummies := M - B
    let nodes' : Array DAGNode := srcDag.nodes.map fun nd =>
      match nd with
      | .hyp idx => .hyp idx
      | .theoremApp rule args children => .theoremApp rule (renameArgsFastRen B ρGlobal args) children
    let concls' : Array Preterm := srcConcls.map (renameVarsFastRen B ρGlobal)
    have husedGe : ∀ v ∈ used, B ≤ v := fun v hv =>
      ((mem_collectDummiesDAG_iff B srcDag.nodes v).mp (List.mem_mergeSort.mp hv)).1
    obtain ⟨hwfG, _, husedCov⟩ := allocFreshPreferSelf_spec (lim := ProofEncoding.maxBoundVars) (renWF_nil B) husedGe
    have hMge : B ≤ M := maxSlot_ge B ρGlobal
    have hM_eq : (base + numDummies) + 1 = M := by simp only [numDummies, B]; omega
    have hvalid' : DAGChecks (pubCtx (base + numDummies)) hs ⟨nodes'⟩ concls' := by
      refine ⟨by simp only [nodes', concls', Array.size_map]; exact hsrc.size_eq, fun i hi => ?_⟩
      have hiSrc : i < srcDag.nodes.size := by simpa [nodes', Array.size_map] using hi
      have hok := hsrc.nodes_ok i hiSrc
      have hgetN : nodes'[i]'hi = match srcDag.nodes[i]'hiSrc with
          | .hyp idx => .hyp idx
          | .theoremApp rule args children => .theoremApp rule (args.map (renameVars f)) children := by
        simp only [nodes', Array.getElem_map]
        cases srcDag.nodes[i]'hiSrc with
        | hyp _ => rfl
        | theoremApp _ args _ => simp [renameArgsFastRen_eq, f]
      have hgetC : concls'[i]'(by simp only [concls', Array.size_map]; exact hsrc.size_eq ▸ hiSrc) =
          renameVars f (srcConcls[i]'(hsrc.size_eq ▸ hiSrc)) := by
        simp only [concls', Array.getElem_map, renameVarsFastRen_eq, f]
      rw [hgetN, hgetC]
      cases hnd : srcDag.nodes[i]'hiSrc with
      | hyp idx =>
          rw [hnd] at hok
          have hvb : Preterm.VarsBelow B (srcConcls[i]'(hsrc.size_eq ▸ hiSrc)) :=
            hhyps _ (List.mem_of_getElem? hok)
          have hId : renameVars f (srcConcls[i]'(hsrc.size_eq ▸ hiSrc)) =
              srcConcls[i]'(hsrc.size_eq ▸ hiSrc) :=
            renameVars_id_of_eq fun v hv => applyRen_of_lt (hvb.occurs_lt hv)
          rw [hId]
          exact hok
      | theoremApp rule args children =>
          rw [hnd] at hok
          obtain ⟨hlt, decl, inst, hsig, hinst, hconclEq, hfa⟩ := hok
          have hargsCov : ∀ a ∈ args, ∀ v, Preterm.Occurs v a → v < B ∨ v ∈ ρGlobal.map Prod.fst := by
            intro a ha v hv
            by_cases hltB : v < B
            · exact .inl hltB
            · right
              exact husedCov v (List.mem_mergeSort.mpr ((mem_collectDummiesDAG_iff B srcDag.nodes v).mpr
                ⟨Nat.le_of_not_lt hltB, i, hiSrc, by rw [hnd]; exact ⟨a, ha, hv⟩⟩))
          have hadmSrc : Substitution.Admissible leanAlphaTheory.termSignature decl.arguments
              (DummyCompaction.extCtxS (pubCtx base) exprSortIdx (cap - base)) args := by
            rw [extCtxS_pubCtx hbaseCap]; exact hinst.admissible
          have hadm'0 : Substitution.Admissible leanAlphaTheory.termSignature decl.arguments
              (DummyCompaction.extCtxS (pubCtx base) exprSortIdx (M - (pubCtx base).length))
              (args.map (renameVars (applyRen (pubCtx base).length ρGlobal))) :=
            renameVars_admissible (M := M)
              (by simpa [pubCtx_length, B] using hwfG)
              (by rw [pubCtx_length])
              (pubCtx_regDeps base) hadmSrc
              (by rw [pubCtx_length]; exact hargsCov)
          have hadm' : Substitution.Admissible leanAlphaTheory.termSignature decl.arguments
              (pubCtx (base + numDummies)) (args.map (renameVars f)) := by
            rw [pubCtx_length] at hadm'0
            have hSub : M - (base + 1) = (base + numDummies) - base := by simp only [numDummies, B]; omega
            rw [hSub, extCtxS_pubCtx (Nat.le_add_right base numDummies)] at hadm'0
            exact hadm'0
          have hinst' : TheoremDecl.Instantiates leanAlphaTheory.termSignature (pubCtx (base + numDummies)) decl
              (args.map (renameVars f))
              ⟨inst.hypotheses.map (renameVars f), renameVars f inst.conclusion⟩ :=
            ⟨hadm', renameVars_substitutesList hinst.hypotheses, renameVars_substitutes hinst.conclusion⟩
          have hfa' : List.Forall₂ (fun c h' => ∃ hc : c < concls'.size, concls'[c] = h')
              children (inst.hypotheses.map (renameVars f)) := by
            have hgen : ∀ {cs : List Nat} {hs' : List Preterm},
                List.Forall₂ (fun c h => ∃ hc : c < srcConcls.size, srcConcls[c] = h) cs hs' →
                List.Forall₂ (fun c h' => ∃ hc : c < concls'.size, concls'[c] = h')
                  cs (hs'.map (renameVars f)) := by
              intro cs hs' hrel
              induction hrel with
              | nil => exact .nil
              | @cons c h cs' hs'' h1 _ ihr =>
                  obtain ⟨hc, hcEq⟩ := h1
                  have hc' : c < concls'.size := by simpa [concls', Array.size_map] using hc
                  refine .cons ⟨hc', ?_⟩ ihr
                  simp only [concls', Array.getElem_map, renameVarsFastRen_eq, f, hcEq]
            exact hgen hfa
          exact ⟨hlt, decl, ⟨inst.hypotheses.map (renameVars f), renameVars f inst.conclusion⟩,
            hsig, hinst', by rw [hconclEq], hfa'⟩
    have hroot' : root < nodes'.size := by simp only [nodes', Array.size_map]; exact hroot
    have hconclId : concls'[root]'(hvalid'.size_eq ▸ hroot') = targetConcl := by
      simp only [concls', Array.getElem_map, renameVarsFastRen_eq, hrootConcl]
      exact renameVars_id_of_eq fun v hv => applyRen_of_lt (hconclVB.occurs_lt hv)
    exact
      { dag := ⟨nodes'⟩
        concls := concls'
        root := root
        numDummies := numDummies
        root_lt := hroot'
        valid := hvalid'
        concl_eq := hconclId }
  else
  have hcov : ∀ v, Preterm.Occurs v (srcConcls[root]'(hsrc.size_eq ▸ hroot)) →
      v < base + 1 ∨ v ∈ ([] : List (Nat × Nat)).map Prod.fst :=
    fun v hv => .inl (hconclVB.occurs_lt (hrootConcl ▸ hv))
  let res := compactNodeDAG hbaseCap hhyps hsrc root hroot [] (renWF_nil (base + 1)) hcov
    (DAGState.empty hs base) (Nat.le_refl base)
  have hbaseLe : base ≤ res.st.cap := res.ext.cap_le
  let numDummies := res.st.cap - base
  have hcapEq : base + numDummies = res.st.cap := by simp only [numDummies]; omega
  have hconclId : renameVars (applyRen (base + 1) []) (srcConcls[root]'(hsrc.size_eq ▸ hroot)) = targetConcl := by
    rw [hrootConcl]
    exact renameVars_id_of_eq fun v hv => applyRen_of_lt (hconclVB.occurs_lt hv)
  exact
    { dag := res.st.dag
      concls := res.st.concls
      root := res.root
      numDummies := numDummies
      root_lt := res.root_lt
      valid := hcapEq.symm ▸ res.st.valid
      concl_eq := res.concl_eq.trans hconclId }

/-! ## Section 6: Top-Level Verified DAG Compilers (`compileViaDAG`, `compileViaDAGInScope`) -/

/-- Executable output of the DAG-native Lean→MM0 compiler: topologically sorted `WitnessDAG`,
root node index, and compacted dummy-variable count. -/
structure CompiledDAG where
  dag : WitnessDAG
  root : Nat
  numDummies : Nat

/-- Verified closed-context (`Γ = []`) DAG compiler returning a `CompactedDAG` for `judgmentApart U l r A`. -/
def compileViaDAGCore
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    CompactedDAG base hs (judgmentApart U l r A) := by
  have hhypsVB : ∀ h ∈ hs, Preterm.VarsBelow (base + 1) h := fun h hm => by
    simpa [pubCtx_length] using (derives_hasType_claim_of_worldHyp (hready h hm)).varsBelow
  have hconclVB : Preterm.VarsBelow (base + 1) (judgmentApart U l r A) := by
    have hty : LHasType (pubCtx base) (judgmentApart U l r A) claimSortIdx :=
      hasType_applyArgs_of_fits td_eq
        (.cons (.regular (pubCtx_world_typed base))
          (.cons (.regular (hasType_num U))
            (.cons (.regular hasType_mkEmpty)
              (.cons (.regular (exprApart_instReady hl hbl).hasType)
                (.cons (.regular (exprApart_instReady hr hbr).hasType)
                  (.cons (.regular (exprApart_instReady hA hbA).hasType) .nil))))))
    simpa [pubCtx_length] using hty.varsBelow
  if hsmall : base < 36 then
    let sc0 := ScopeCtx.empty (max (base + 1) 32) (by omega) true
    let ⟨st0, id0, hlt0, hc0, hext0⟩ := compileEqDAG (buildHypMap hs) deriv sc0 hAll (DAGState.empty hs base) rfl
    have hbase0 : base ≤ st0.cap := hext0.cap_le
    have heb0 : sc0.encBase = max (base + 1) 32 := rfl
    let need0 := max base (sc0.encBase + max (binderCount l) (max (binderCount r) (binderCount A)) - 1)
    let ⟨st1, ⟨hcap1, hext1⟩⟩ := st0.ensureCap need0
    have hbase1 : base ≤ st1.cap := Nat.le_trans hbase0 hext1.cap_le
    have hr0P := NodeAt.preserve ⟨hlt0, hc0⟩ hext1
    let ⟨stAl, idAl, hltAl, hcAl, hextAl⟩ := smartEqAlphaDAG st1 id0 hr0P.1 hr0P.2
      hasType_mkEmpty
      (sc0.enc_hasType st1.cap l (by simp only [need0] at hcap1; omega))
      (sc0.enc_hasType st1.cap r (by simp only [need0] at hcap1; omega))
      (sc0.enc_hasType st1.cap A (by simp only [need0] at hcap1; omega))
      (exprApart_instReady hl (by omega)).hasType
      (exprApart_instReady hr (by omega)).hasType
      (exprApart_instReady hA (by omega)).hasType
      (canonEq_symm (canonEq_exprApart_encTerm_of_closed true hl))
      (canonEq_symm (canonEq_exprApart_encTerm_of_closed true hr))
      (canonEq_symm (canonEq_exprApart_encTerm_of_closed true hA))
    exact compactDAG (Nat.le_trans hbase1 hextAl.cap_le) hhypsVB hconclVB
      stAl.valid idAl hltAl hcAl
  else
    let sc0 := ScopeCtx.empty (max (base + 1) 32) (by omega) false
    let r0 := compileEqDAG (buildHypMap hs) deriv sc0 hAll (DAGState.empty hs base) rfl
    have hEqConcl : mkEq world (num U) sc0.G (sc0.enc l) (sc0.enc r) (sc0.enc A) =
        judgmentApart U l r A := by
      have hL : sc0.enc l = exprApart l := by
        change encTerm false (scopeSubst []) 1 l = exprApart l; rw [encTerm_false]
        exact apartTerm_congr_closed hl (fun _ h => absurd h (Nat.not_lt_zero _))
      have hR : sc0.enc r = exprApart r := by
        change encTerm false (scopeSubst []) 1 r = exprApart r; rw [encTerm_false]
        exact apartTerm_congr_closed hr (fun _ h => absurd h (Nat.not_lt_zero _))
      have hT : sc0.enc A = exprApart A := by
        change encTerm false (scopeSubst []) 1 A = exprApart A; rw [encTerm_false]
        exact apartTerm_congr_closed hA (fun _ h => absurd h (Nat.not_lt_zero _))
      rw [hL, hR, hT]; rfl
    exact compactDAG r0.ext.cap_le hhypsVB hconclVB r0.st.valid r0.root r0.root_lt (r0.concl_eq.trans hEqConcl)

/-- **Executable closed-context DAG compiler** (`Γ = []`). -/
def compileViaDAG
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) : CompiledDAG :=
  let c := compileViaDAGCore hready hl hr hA hbl hbr hbA deriv hAll
  { dag := c.dag, root := c.root, numDummies := c.numDummies }

theorem compileViaDAG_topSorted
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    (compileViaDAG hready hl hr hA hbl hbr hbA deriv hAll).dag.TopSorted :=
  (compileViaDAGCore hready hl hr hA hbl hbr hbA deriv hAll).valid.topSorted

theorem compileViaDAG_root_lt
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    let res := compileViaDAG hready hl hr hA hbl hbr hbA deriv hAll
    res.root < res.dag.nodes.size :=
  (compileViaDAGCore hready hl hr hA hbl hbr hbA deriv hAll).root_lt

/-- Kernel `ProofWitness.Checks` soundness of `compileViaDAG` on `res.dag.unfold res.root`. -/
theorem compileViaDAG_checks
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    let res := compileViaDAG hready hl hr hA hbl hbr hbA deriv hAll
    LChecks (pubCtx (base + res.numDummies)) hs (res.dag.unfold res.root) (judgmentApart U l r A) := by
  dsimp only [compileViaDAG]
  set c := compileViaDAGCore hready hl hr hA hbl hbr hbA deriv hAll
  have h := c.valid.unfold_checks c.root c.root_lt
  rw [c.concl_eq] at h
  exact h

/-- Executable `ProofWitness.check = true` soundness of `compileViaDAG`. -/
theorem compileViaDAG_check_eq_true
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    let res := compileViaDAG hready hl hr hA hbl hbr hbA deriv hAll
    Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx (base + res.numDummies)) hs
      (res.dag.unfold res.root) (judgmentApart U l r A) = true :=
  (Kernel.ProofWitness.check_iff leanAlphaTheory.termSignature (fun _ => none)
    leanAlphaTheory.theoremSignature _ hs _ (judgmentApart U l r A)).mpr
    (compileViaDAG_checks hready hl hr hA hbl hbr hbA deriv hAll)

/-- Literal derivability in `leanAlphaTheory` (`GSLTQuotient.Literal`) from `compileViaDAG`. -/
theorem compileViaDAG_derives
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    GSLTQuotient.Literal leanAlphaTheory (pubCtx base) hs (judgmentApart U l r A) := by
  set res := compileViaDAG hready hl hr hA hbl hbr hbA deriv hAll
  have hchk := compileViaDAG_checks hready hl hr hA hbl hbr hbA deriv hAll
  have hder0 : LDerives (pubCtx (base + res.numDummies)) hs (judgmentApart U l r A) :=
    hchk.derives
  have hder : LDerives (pubCtx base ++ (List.replicate res.numDummies exprSortIdx).map Binder.bound) hs
      (judgmentApart U l r A) := by
    simpa [pubCtx_append_dummies, List.map_replicate] using hder0
  exact (GSLTQuotient.literal_iff leanAlphaTheory_tableWF (pubCtx_wf base)
    (fun h hm => (derives_hasType_claim_of_worldHyp (hready h hm)).varsBelow)
    (hasType_applyArgs_of_fits td_eq
      (.cons (.regular (pubCtx_world_typed base))
        (.cons (.regular (hasType_num U))
          (.cons (.regular hasType_mkEmpty)
            (.cons (.regular (exprApart_instReady hl hbl).hasType)
              (.cons (.regular (exprApart_instReady hr hbr).hasType)
                (.cons (.regular (exprApart_instReady hA hbA).hasType) .nil))))))).varsBelow).mpr
    ⟨List.replicate res.numDummies exprSortIdx, fun d hd => by
      rw [(List.mem_replicate.mp hd).2]; exact (leanAlpha_dummyAllowed_iff exprSortIdx).mpr rfl, hder⟩

/-- End-to-end MMB statement preservation for `compileViaDAG` through `DAGProofEncoding.encodeDAG`. -/
theorem compileViaDAG_encodeDAG_read
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv)
    {terms : List TermEntry} {rules : TheoremSignature} {resEnc : ProofEncoding.Encoded}
    (arities : ∀ i td, leanAlphaTheory.termSignature i = some td → Statements.arityOf terms i = some td.arguments.length)
    (ok : let c := compileViaDAG hready hl hr hA hbl hbr hbA deriv hAll
      encodeDAG rules ⟨pubCtx base, hs, judgmentApart U l r A⟩
        (Array.replicate c.numDummies exprSortIdx) c.dag c.root = .ok resEnc) :
    Statements.theoremDecl terms resEnc.entry = some ⟨pubCtx base, hs, judgmentApart U l r A⟩ :=
  encodeDAG_read
    (compileViaDAG_topSorted hready hl hr hA hbl hbr hbA deriv hAll)
    (compileViaDAG_root_lt hready hl hr hA hbl hbr hbA deriv hAll)
    arities
    ⟨claimSortIdx, hasType_applyArgs_of_fits td_eq
      (.cons (.regular (pubCtx_world_typed base))
        (.cons (.regular (hasType_num U))
          (.cons (.regular hasType_mkEmpty)
            (.cons (.regular (exprApart_instReady hl hbl).hasType)
              (.cons (.regular (exprApart_instReady hr hbr).hasType)
                (.cons (.regular (exprApart_instReady hA hbA).hasType) .nil))))))⟩
    (fun h hm => ⟨claimSortIdx, derives_hasType_claim_of_worldHyp (hready h hm)⟩)
    ok

/-- End-to-end MMB heap invariant for `compileViaDAG` through `DAGProofEncoding.encodeDAG`. -/
theorem compileViaDAG_encodeDAG_heap
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv)
    {rules : TheoremSignature} {resEnc : ProofEncoding.Encoded}
    (ok : let c := compileViaDAG hready hl hr hA hbl hbr hbA deriv hAll
      encodeDAG rules ⟨pubCtx base, hs, judgmentApart U l r A⟩
        (Array.replicate c.numDummies exprSortIdx) c.dag c.root = .ok resEnc) :
    resEnc.proof.foldlM ProofEncoding.heapStep resEnc.entry.args.length = some resEnc.heapSize :=
  encodeDAG_heap
    (compileViaDAG_topSorted hready hl hr hA hbl hbr hbA deriv hAll)
    (compileViaDAG_root_lt hready hl hr hA hbl hbr hbA deriv hAll)
    ok

/-- End-to-end MMB allocated-reference invariant for `compileViaDAG` through `DAGProofEncoding.encodeDAG`. -/
theorem compileViaDAG_encodeDAG_reference_allocated
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv)
    {rules : TheoremSignature} {resEnc : ProofEncoding.Encoded}
    (ok : let c := compileViaDAG hready hl hr hA hbl hbr hbA deriv hAll
      encodeDAG rules ⟨pubCtx base, hs, judgmentApart U l r A⟩
        (Array.replicate c.numDummies exprSortIdx) c.dag c.root = .ok resEnc)
    {before after : List ProofCmd} {idx : Nat}
    (atRef : resEnc.proof = before ++ .ref idx :: after)
    {t : Tables} {m : Mode} {a b : State}
    (size : a.heap.length = resEnc.entry.args.length)
    (executed : run t m a before = some b) :
    ∃ cell, b.heap[idx]? = some cell :=
  encodeDAG_reference_allocated
    (compileViaDAG_topSorted hready hl hr hA hbl hbr hbA deriv hAll)
    (compileViaDAG_root_lt hready hl hr hA hbl hbr hbA deriv hAll)
    ok atRef size executed

/-- Verified open-scope (`letE`) DAG compiler returning a `CompactedDAG` for
`judgmentApartInScope U H Γ l r A`, without any `ScopeRebase` pass! -/
def compileViaDAGInScopeCore
    {env : VEnv} {U H base : Nat} {hs : List Preterm}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    CompactedDAG base hs (judgmentApartInScope U H Γ l r A) := by
  let nv0 := H + Γ.length + 1 + scopeBinderCount Γ
  let sc := ScopeCtx.base H Γ hΓ (max nv0 (max (base + 1) 32)) (Nat.le_max_left _ _) (decide (base < 36))
  let ⟨st0, id0, hlt0, hc0, _⟩ := compileEqDAG (buildHypMap hs) deriv sc hAll (DAGState.empty hs base) rfl
  have hnvPos := sc.nextVar_pos
  have hnvGm := sc.nextVar_le_gMax
  have hnvEb := sc.nextVar_le_encBase
  let need := max base (max (sc.gMax - 1) (sc.encBase + max (binderCount l) (max (binderCount r) (binderCount A)) - 1))
  let ⟨st1, ⟨hcap1, hext1⟩⟩ := st0.ensureCap need
  have hbound' : H + Γ.length + max (scopeBinderCount Γ) (max (binderCount l) (max (binderCount r) (binderCount A))) ≤ base :=
    hbound
  have hBaseCap : base ≤ st1.cap := Nat.le_trans (Nat.le_max_left _ _) hcap1
  have hxsS : ∀ v ∈ xsOf H Γ, 1 ≤ v ∧ v < H + Γ.length + 1 :=
    fun v hv => ⟨(xsOf_bounds H Γ v hv).1, by have := (xsOf_bounds H Γ v hv).2; omega⟩
  have hCanL : CanonEq (sc.enc l) (exprApartInScope H Γ l) := by
    have hEq : exprApartInScope H Γ l = (apartTerm (scopeSubst (xsOf H Γ)) (H + Γ.length + 1) l).1 :=
      apartTerm_congr_closed hl (fun i hi => (scopeSubst_xsOf_eq_scopeVarSubst H Γ i hi).symm)
    rw [hEq]; exact canonEq_encTerm_apartTerm sc.useHeight sc.vars_bounds_encBase hxsS l
  have hCanR : CanonEq (sc.enc r) (exprApartInScope H Γ r) := by
    have hEq : exprApartInScope H Γ r = (apartTerm (scopeSubst (xsOf H Γ)) (H + Γ.length + 1) r).1 :=
      apartTerm_congr_closed hr (fun i hi => (scopeSubst_xsOf_eq_scopeVarSubst H Γ i hi).symm)
    rw [hEq]; exact canonEq_encTerm_apartTerm sc.useHeight sc.vars_bounds_encBase hxsS r
  have hCanA : CanonEq (sc.enc A) (exprApartInScope H Γ A) := by
    have hEq : exprApartInScope H Γ A = (apartTerm (scopeSubst (xsOf H Γ)) (H + Γ.length + 1) A).1 :=
      apartTerm_congr_closed hA (fun i hi => (scopeSubst_xsOf_eq_scopeVarSubst H Γ i hi).symm)
    rw [hEq]; exact canonEq_encTerm_apartTerm sc.useHeight sc.vars_bounds_encBase hxsS A
  have hr0P := NodeAt.preserve ⟨hlt0, hc0⟩ hext1
  let ⟨stAl, idAl, hltAl, hcAl, hextAl⟩ := smartEqAlphaDAG st1 id0 hr0P.1 hr0P.2
    (sc.G_hasType st1.cap (by simp only [need] at hcap1; omega))
    (sc.enc_hasType st1.cap l (by simp only [need] at hcap1; omega))
    (sc.enc_hasType st1.cap r (by simp only [need] at hcap1; omega))
    (sc.enc_hasType st1.cap A (by simp only [need] at hcap1; omega))
    (exprApartInScope_hasType_pubCtx (by omega) hl)
    (exprApartInScope_hasType_pubCtx (by omega) hr)
    (exprApartInScope_hasType_pubCtx (by omega) hA)
    hCanL hCanR hCanA
  have hhypsVB : ∀ h ∈ hs, Preterm.VarsBelow (base + 1) h := fun h hm => by
    have h1 := derives_hasType_claim_of_worldHyp (worldHypReady_pubCtx_mono (n₂ := base) (by omega) (hreadyH h hm))
    simpa [pubCtx_length] using h1.varsBelow
  have hconclVB : Preterm.VarsBelow (base + 1) (judgmentApartInScope U H Γ l r A) := by
    have hty : LHasType (pubCtx base) (judgmentApartInScope U H Γ l r A) claimSortIdx :=
      hasType_applyArgs_of_fits td_eq
        (.cons (.regular (pubCtx_world_typed base))
          (.cons (.regular (hasType_num U))
            (.cons (.regular (scopeApart_hasType_pubCtx (by omega) hΓ))
              (.cons (.regular (exprApartInScope_hasType_pubCtx (by omega) hl))
                (.cons (.regular (exprApartInScope_hasType_pubCtx (by omega) hr))
                  (.cons (.regular (exprApartInScope_hasType_pubCtx (by omega) hA)) .nil))))))
    simpa [pubCtx_length] using hty.varsBelow
  exact compactDAG (Nat.le_trans hBaseCap hextAl.cap_le) hhypsVB hconclVB
    stAl.valid idAl hltAl hcAl

/-- **Executable open-scope (`letE`) DAG compiler**. -/
def compileViaDAGInScope
    {env : VEnv} {U H base : Nat} {hs : List Preterm}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) : CompiledDAG :=
  let c := compileViaDAGInScopeCore hreadyH hΓ hl hr hA hbound deriv hAll
  { dag := c.dag, root := c.root, numDummies := c.numDummies }

theorem compileViaDAGInScope_topSorted
    {env : VEnv} {U H base : Nat} {hs : List Preterm}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    (compileViaDAGInScope hreadyH hΓ hl hr hA hbound deriv hAll).dag.TopSorted :=
  (compileViaDAGInScopeCore hreadyH hΓ hl hr hA hbound deriv hAll).valid.topSorted

theorem compileViaDAGInScope_root_lt
    {env : VEnv} {U H base : Nat} {hs : List Preterm}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    let res := compileViaDAGInScope hreadyH hΓ hl hr hA hbound deriv hAll
    res.root < res.dag.nodes.size :=
  (compileViaDAGInScopeCore hreadyH hΓ hl hr hA hbound deriv hAll).root_lt

theorem compileViaDAGInScope_checks
    {env : VEnv} {U H base : Nat} {hs : List Preterm}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    let res := compileViaDAGInScope hreadyH hΓ hl hr hA hbound deriv hAll
    LChecks (pubCtx (base + res.numDummies)) hs (res.dag.unfold res.root) (judgmentApartInScope U H Γ l r A) := by
  dsimp only [compileViaDAGInScope]
  set c := compileViaDAGInScopeCore hreadyH hΓ hl hr hA hbound deriv hAll
  have h := c.valid.unfold_checks c.root c.root_lt
  rw [c.concl_eq] at h
  exact h

theorem compileViaDAGInScope_check_eq_true
    {env : VEnv} {U H base : Nat} {hs : List Preterm}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    let res := compileViaDAGInScope hreadyH hΓ hl hr hA hbound deriv hAll
    Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx (base + res.numDummies)) hs
      (res.dag.unfold res.root) (judgmentApartInScope U H Γ l r A) = true :=
  (Kernel.ProofWitness.check_iff leanAlphaTheory.termSignature (fun _ => none)
    leanAlphaTheory.theoremSignature _ hs _ (judgmentApartInScope U H Γ l r A)).mpr
    (compileViaDAGInScope_checks hreadyH hΓ hl hr hA hbound deriv hAll)

theorem compileViaDAGInScope_derives
    {env : VEnv} {U H base : Nat} {hs : List Preterm}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    GSLTQuotient.Literal leanAlphaTheory (pubCtx base) hs (judgmentApartInScope U H Γ l r A) := by
  set res := compileViaDAGInScope hreadyH hΓ hl hr hA hbound deriv hAll
  have hchk := compileViaDAGInScope_checks hreadyH hΓ hl hr hA hbound deriv hAll
  have hder0 : LDerives (pubCtx (base + res.numDummies)) hs (judgmentApartInScope U H Γ l r A) :=
    hchk.derives
  have hder : LDerives (pubCtx base ++ (List.replicate res.numDummies exprSortIdx).map Binder.bound) hs
      (judgmentApartInScope U H Γ l r A) := by
    simpa [pubCtx_append_dummies, List.map_replicate] using hder0
  exact (GSLTQuotient.literal_iff leanAlphaTheory_tableWF (pubCtx_wf base)
    (fun h hm => (derives_hasType_claim_of_worldHyp
      (worldHypReady_pubCtx_mono (by simp [scopeJudgmentBound] at hbound; omega) (hreadyH h hm))).varsBelow)
    (hasType_applyArgs_of_fits td_eq
      (.cons (.regular (pubCtx_world_typed base))
        (.cons (.regular (hasType_num U))
          (.cons (.regular (scopeApart_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hΓ))
            (.cons (.regular (exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hl))
              (.cons (.regular (exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hr))
                (.cons (.regular (exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hA)) .nil))))))).varsBelow).mpr
    ⟨List.replicate res.numDummies exprSortIdx, fun d hd => by
      rw [(List.mem_replicate.mp hd).2]; exact (leanAlpha_dummyAllowed_iff exprSortIdx).mpr rfl, hder⟩

theorem compileViaDAGInScope_encodeDAG_read
    {env : VEnv} {U H base : Nat} {hs : List Preterm}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv)
    {terms : List TermEntry} {rules : TheoremSignature} {resEnc : ProofEncoding.Encoded}
    (arities : ∀ i td, leanAlphaTheory.termSignature i = some td → Statements.arityOf terms i = some td.arguments.length)
    (ok : let c := compileViaDAGInScope hreadyH hΓ hl hr hA hbound deriv hAll
      encodeDAG rules ⟨pubCtx base, hs, judgmentApartInScope U H Γ l r A⟩
        (Array.replicate c.numDummies exprSortIdx) c.dag c.root = .ok resEnc) :
    Statements.theoremDecl terms resEnc.entry = some ⟨pubCtx base, hs, judgmentApartInScope U H Γ l r A⟩ :=
  encodeDAG_read
    (compileViaDAGInScope_topSorted hreadyH hΓ hl hr hA hbound deriv hAll)
    (compileViaDAGInScope_root_lt hreadyH hΓ hl hr hA hbound deriv hAll)
    arities
    ⟨claimSortIdx, hasType_applyArgs_of_fits td_eq
      (.cons (.regular (pubCtx_world_typed base))
        (.cons (.regular (hasType_num U))
          (.cons (.regular (scopeApart_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hΓ))
            (.cons (.regular (exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hl))
              (.cons (.regular (exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hr))
                (.cons (.regular (exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hA)) .nil))))))⟩
    (fun h hm => ⟨claimSortIdx, derives_hasType_claim_of_worldHyp
      (worldHypReady_pubCtx_mono (by simp [scopeJudgmentBound] at hbound; omega) (hreadyH h hm))⟩)
    ok

theorem compileViaDAGInScope_encodeDAG_heap
    {env : VEnv} {U H base : Nat} {hs : List Preterm}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv)
    {rules : TheoremSignature} {resEnc : ProofEncoding.Encoded}
    (ok : let c := compileViaDAGInScope hreadyH hΓ hl hr hA hbound deriv hAll
      encodeDAG rules ⟨pubCtx base, hs, judgmentApartInScope U H Γ l r A⟩
        (Array.replicate c.numDummies exprSortIdx) c.dag c.root = .ok resEnc) :
    resEnc.proof.foldlM ProofEncoding.heapStep resEnc.entry.args.length = some resEnc.heapSize :=
  encodeDAG_heap
    (compileViaDAGInScope_topSorted hreadyH hΓ hl hr hA hbound deriv hAll)
    (compileViaDAGInScope_root_lt hreadyH hΓ hl hr hA hbound deriv hAll)
    ok

theorem compileViaDAGInScope_encodeDAG_reference_allocated
    {env : VEnv} {U H base : Nat} {hs : List Preterm}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv)
    {rules : TheoremSignature} {resEnc : ProofEncoding.Encoded}
    (ok : let c := compileViaDAGInScope hreadyH hΓ hl hr hA hbound deriv hAll
      encodeDAG rules ⟨pubCtx base, hs, judgmentApartInScope U H Γ l r A⟩
        (Array.replicate c.numDummies exprSortIdx) c.dag c.root = .ok resEnc)
    {before after : List ProofCmd} {idx : Nat}
    (atRef : resEnc.proof = before ++ .ref idx :: after)
    {t : Tables} {m : Mode} {a b : State}
    (size : a.heap.length = resEnc.entry.args.length)
    (executed : run t m a before = some b) :
    ∃ cell, b.heap[idx]? = some cell :=
  encodeDAG_reference_allocated
    (compileViaDAGInScope_topSorted hreadyH hΓ hl hr hA hbound deriv hAll)
    (compileViaDAGInScope_root_lt hreadyH hΓ hl hr hA hbound deriv hAll)
    ok atRef size executed

/-- End-to-end MMB statement preservation for `compileViaDAG` through `encodeDAGPruned`. -/
theorem compileViaDAG_encodeDAGPruned_read
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv)
    {terms : List TermEntry} {rules : TheoremSignature} {resEnc : ProofEncoding.Encoded}
    (arities : ∀ i td, leanAlphaTheory.termSignature i = some td → Statements.arityOf terms i = some td.arguments.length)
    (ok : let c := compileViaDAG hready hl hr hA hbl hbr hbA deriv hAll
      encodeDAGPruned rules ⟨pubCtx base, hs, judgmentApart U l r A⟩
        (Array.replicate c.numDummies exprSortIdx) c.dag c.root = .ok resEnc) :
    Statements.theoremDecl terms resEnc.entry = some ⟨pubCtx base, hs, judgmentApart U l r A⟩ :=
  encodeDAGPruned_read
    (compileViaDAG_topSorted hready hl hr hA hbl hbr hbA deriv hAll)
    (compileViaDAG_root_lt hready hl hr hA hbl hbr hbA deriv hAll)
    arities
    ⟨claimSortIdx, hasType_applyArgs_of_fits td_eq
      (.cons (.regular (pubCtx_world_typed base))
        (.cons (.regular (hasType_num U))
          (.cons (.regular hasType_mkEmpty)
            (.cons (.regular (exprApart_instReady hl hbl).hasType)
              (.cons (.regular (exprApart_instReady hr hbr).hasType)
                (.cons (.regular (exprApart_instReady hA hbA).hasType) .nil))))))⟩
    (fun h hm => ⟨claimSortIdx, derives_hasType_claim_of_worldHyp (hready h hm)⟩)
    ok

/-- End-to-end MMB heap invariant for `compileViaDAG` through `encodeDAGPruned`. -/
theorem compileViaDAG_encodeDAGPruned_heap
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv)
    {rules : TheoremSignature} {resEnc : ProofEncoding.Encoded}
    (ok : let c := compileViaDAG hready hl hr hA hbl hbr hbA deriv hAll
      encodeDAGPruned rules ⟨pubCtx base, hs, judgmentApart U l r A⟩
        (Array.replicate c.numDummies exprSortIdx) c.dag c.root = .ok resEnc) :
    resEnc.proof.foldlM ProofEncoding.heapStep resEnc.entry.args.length = some resEnc.heapSize :=
  encodeDAGPruned_heap
    (compileViaDAG_topSorted hready hl hr hA hbl hbr hbA deriv hAll)
    (compileViaDAG_root_lt hready hl hr hA hbl hbr hbA deriv hAll)
    ok

/-- End-to-end MMB allocated-reference invariant for `compileViaDAG` through `encodeDAGPruned`. -/
theorem compileViaDAG_encodeDAGPruned_reference_allocated
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv)
    {rules : TheoremSignature} {resEnc : ProofEncoding.Encoded}
    (ok : let c := compileViaDAG hready hl hr hA hbl hbr hbA deriv hAll
      encodeDAGPruned rules ⟨pubCtx base, hs, judgmentApart U l r A⟩
        (Array.replicate c.numDummies exprSortIdx) c.dag c.root = .ok resEnc)
    {before after : List ProofCmd} {idx : Nat}
    (atRef : resEnc.proof = before ++ .ref idx :: after)
    {t : Tables} {m : Mode} {a b : State}
    (size : a.heap.length = resEnc.entry.args.length)
    (executed : run t m a before = some b) :
    ∃ cell, b.heap[idx]? = some cell :=
  encodeDAGPruned_reference_allocated
    (compileViaDAG_topSorted hready hl hr hA hbl hbr hbA deriv hAll)
    (compileViaDAG_root_lt hready hl hr hA hbl hbr hbA deriv hAll)
    ok atRef size executed

end Mettapedia.Languages.MM0.LeanLogic.DAGEmitter
