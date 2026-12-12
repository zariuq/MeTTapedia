module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraphImports

/-! # Theory-genesis and grant-reference metagraph for HOL Light

Binds constant definitions, carrier-changing type definitions, imported theorem
grants, and ordinary proof inferences by explicit graph reference (`worldRef`,
`premise`, `grantRef`, `evidence`, and unrestricted `alternative` search ports)
on top of `TheoryContext`, `ProofExecution.Registered`, `HOLLightMetagraph.Grant`,
and `RegisteredReplayModels`.

Key authority properties proved below:
1. Definition vertices (`constantDef`, `typeDef`) must extend the active
   chronological frontier (`worldRef activeWorld`), run genuine HOL introduction
   checks (`admitConstantInTheory` / `admitSourceTypeInTheory` + `theoremFormedB`),
   and bind `typeDef` existence witnesses by backwards `.premise` port reference.
2. Scoped `proof` and `importGrant` vertices may cite any earlier `worldRef w`,
   while forbidding premise scope escape (`worldOfTheorem[p] ≤ w`) and verifying
   imported grants via genuine `HOLLightMetagraph.grantOK`.
3. Cyclic/arbitrary `.alternative` search ports have zero logical authority
   (`replayGenesis_ignores_alternatives`).
4. Every accepted `GenesisGraph` compiles (inlining certified grants with
   shifted cache addresses) into a single `List ProofExecution.Registered.Command`
   accepted by `Registered.replayFrom`, yielding `TheoryDerives`, full-domain
   extensional Henkin models (`replayGenesis_models`), and unprovability of
   falsity (`replayGenesis_refuses_falsity`).
5. Backwards-only unauthorized declarations (stale-world forked definitions,
   duplicate constant redeclarations, and cross-world premise scope escapes) are
   universally refused.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraphGenesis

open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Languages.OpenTheory.SignatureFormation
open Mettapedia.Languages.HOLLight.ProofExecution (Origin Receipt)
open Mettapedia.Languages.HOLLight.DefinitionAdapters
open Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraph
  (Mark Grant grantOK marks)

abbrev WorldAddr := Nat
abbrev ThmAddr := Nat
abbrev GrantAddr := Nat

/-- Authority and role annotations attached to `.evidence` ports of a genesis
metagraph vertex. -/
inductive GenesisMark where
  | proof (mark : Mark)
  | constantDef (name : Name) (body : SourceTerm)
  | typeDef (typeName abstractionName representationName : Name)
  | grant (slot : GrantAddr) (sourceName : Option String)

def GenesisMark.same : GenesisMark → GenesisMark → Bool
  | .proof a, .proof b => decide (a = b)
  | .constantDef n₁ b₁, .constantDef n₂ b₂ => decide (n₁ = n₂) && b₁.same b₂
  | .typeDef t₁ a₁ r₁, .typeDef t₂ a₂ r₂ =>
      decide (t₁ = t₂) && decide (a₁ = a₂) && decide (r₁ = r₂)
  | .grant s₁ n₁, .grant s₂ n₂ => decide (s₁ = s₂) && decide (n₁ = n₂)
  | _, _ => false

theorem GenesisMark.same_eq_true_iff (a b : GenesisMark) :
    a.same b = true ↔ a = b := by
  cases a <;> cases b <;>
    simp [GenesisMark.same, SourceTerm.same_eq_true_iff, and_assoc]

instance : DecidableEq GenesisMark := fun a b =>
  decidable_of_iff (a.same b = true) (GenesisMark.same_eq_true_iff a b)

/-- Five typed port species of a theory-genesis metagraph vertex.
`worldRef`, `premise`, `grantRef`, and `evidence` are checked authority ports;
`alternative` is an unrestricted (possibly cyclic) search-neighborhood port. -/
inductive GenesisPort where
  | worldRef (addr : WorldAddr)
  | premise (addr : ThmAddr)
  | grantRef (slot : GrantAddr)
  | evidence (mark : GenesisMark)
  | alternative (addr : Nat)
  deriving DecidableEq

/-- Payload of a metagraph vertex, covering proofs, constant definitions,
type-operator definitions, and imported theorem grants. -/
inductive GenesisPayload where
  | proof (request : RuleRequest) (conclusion : Theorem) (witnesses : InstanceWitnesses)
  | constantDef (name : Name) (body : SourceTerm) (witnesses : InstanceWitnesses)
  | typeDef (request : TypeOperatorDefinitionRequest) (witnesses : InstanceWitnesses)
  | importGrant (claim : Theorem)

/-- One vertex in a theory-genesis metagraph. -/
structure GenesisVertex where
  worldKey : String
  origin : Origin
  payload : GenesisPayload
  ports : List GenesisPort

abbrev GenesisGraph := List GenesisVertex

def worldRefs (ports : List GenesisPort) : List WorldAddr :=
  ports.filterMap fun
    | .worldRef addr => some addr
    | _ => none

def premiseRefs (ports : List GenesisPort) : List ThmAddr :=
  ports.filterMap fun
    | .premise addr => some addr
    | _ => none

def grantRefs (ports : List GenesisPort) : List GrantAddr :=
  ports.filterMap fun
    | .grantRef slot => some slot
    | _ => none

def evidenceMarks (ports : List GenesisPort) : List GenesisMark :=
  ports.filterMap fun
    | .evidence mark => some mark
    | _ => none

/-- Strip all `.alternative` search ports from a port list. -/
def stripAlternatives (ports : List GenesisPort) : List GenesisPort :=
  ports.filter fun
    | .alternative _ => false
    | _ => true

def GenesisVertex.stripAlternatives (v : GenesisVertex) : GenesisVertex :=
  { v with ports := HOLLightMetagraphGenesis.stripAlternatives v.ports }

theorem worldRefs_stripAlternatives (ports : List GenesisPort) :
    worldRefs (stripAlternatives ports) = worldRefs ports := by
  induction ports with
  | nil => rfl
  | cons p ps ih =>
      cases p <;> simp only [stripAlternatives, worldRefs, List.filter_cons, List.filterMap_cons]
      · exact congrArg _ ih
      · exact ih
      · exact ih
      · exact ih
      · exact ih

theorem premiseRefs_stripAlternatives (ports : List GenesisPort) :
    premiseRefs (stripAlternatives ports) = premiseRefs ports := by
  induction ports with
  | nil => rfl
  | cons p ps ih =>
      cases p <;> simp only [stripAlternatives, premiseRefs, List.filter_cons, List.filterMap_cons]
      · exact ih
      · exact congrArg _ ih
      · exact ih
      · exact ih
      · exact ih

theorem grantRefs_stripAlternatives (ports : List GenesisPort) :
    grantRefs (stripAlternatives ports) = grantRefs ports := by
  induction ports with
  | nil => rfl
  | cons p ps ih =>
      cases p <;> simp only [stripAlternatives, grantRefs, List.filter_cons, List.filterMap_cons]
      · exact ih
      · exact ih
      · exact congrArg _ ih
      · exact ih
      · exact ih

theorem evidenceMarks_stripAlternatives (ports : List GenesisPort) :
    evidenceMarks (stripAlternatives ports) = evidenceMarks ports := by
  induction ports with
  | nil => rfl
  | cons p ps ih =>
      cases p <;> simp only [stripAlternatives, evidenceMarks, List.filter_cons, List.filterMap_cons]
      · exact ih
      · exact ih
      · exact ih
      · exact congrArg _ ih
      · exact ih

/-- Per-vertex provenance receipt retained during chronological genesis replay. -/
inductive GenesisReceipt where
  | registered (receipt : ProofExecution.Registered.CommandReceipt)
  | imported (slot : GrantAddr) (name : String) (claim : Theorem)

/-- State threaded through one-pass chronological replay of a `GenesisGraph`. -/
structure GenesisState where
  worlds : Array TheoryContext
  worldOfTheorem : Array WorldAddr
  cache : Array Theorem
  receipts : Array GenesisReceipt

def GenesisState.initial (ctx : TheoryContext) : GenesisState :=
  ⟨#[ctx], #[], #[], #[]⟩

def GenesisState.activeWorld (st : GenesisState) : WorldAddr :=
  st.worlds.size - 1

def GenesisState.activeContext (st : GenesisState) : TheoryContext :=
  (st.worlds[st.activeWorld]?).getD TheoryContext.empty

/-- Check that every premise address exists in `worldOfTheorem` and was
certified in a world `≤ w` (forbidding later-world premise scope escape). -/
def premisesInWorld (worldOfTheorem : Array WorldAddr) (w : WorldAddr) : List ThmAddr → Bool
  | [] => true
  | p :: ps =>
      match worldOfTheorem[p]? with
      | some pw => decide (pw ≤ w) && premisesInWorld worldOfTheorem w ps
      | none => false

theorem premisesInWorld_eq_true_iff (worldOfTheorem : Array WorldAddr) (w : WorldAddr)
    (ps : List ThmAddr) :
    premisesInWorld worldOfTheorem w ps = true ↔
      ∀ p ∈ ps, ∃ pw, worldOfTheorem[p]? = some pw ∧ pw ≤ w := by
  induction ps with
  | nil => simp [premisesInWorld]
  | cons p ps ih =>
      unfold premisesInWorld
      cases h : worldOfTheorem[p]? with
      | none =>
          simp only [Bool.false_eq_true, false_iff, not_forall]
          exact ⟨p, List.mem_cons_self, fun ⟨pw, hp, _⟩ => by simp [h] at hp⟩
      | some pw =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, ih]
          constructor
          · rintro ⟨hle, hrest⟩ q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ⟨pw, h, hle⟩
            · exact hrest q hq'
          · intro hall
            obtain ⟨pw', h', hle⟩ := hall p List.mem_cons_self
            have heq : pw' = pw := Option.some.inj (h'.symm.trans h)
            exact ⟨heq ▸ hle, fun q hq => hall q (List.mem_cons_of_mem _ hq)⟩

/-- Check and execute one metagraph vertex against the live genesis state. -/
def stepGenesis (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (lib : List Grant) (st : GenesisState) (v : GenesisVertex) : Option GenesisState :=
  if v.worldKey != key then
    none
  else
    match worldRefs v.ports with
    | [w] =>
        let ps := premiseRefs v.ports
        let gs := grantRefs v.ports
        let ms := evidenceMarks v.ports
        match v.payload with
        | .proof request conclusion witnesses =>
            match st.worlds[w]? with
            | none => none
            | some ctx =>
                if gs.isEmpty &&
                    decide (ms = (marks request conclusion).map GenesisMark.proof) &&
                    premisesInWorld st.worldOfTheorem w ps then
                  let cmd := ProofExecution.Registered.Command.proof
                    ⟨conclusion, request, ps, v.origin⟩ witnesses
                  match cmd.check policy ctx st.cache with
                  | none => none
                  | some out =>
                      some ⟨st.worlds,
                        st.worldOfTheorem ++ (out.theorems.map fun _ => w).toArray,
                        st.cache ++ out.theorems.toArray,
                        st.receipts.push (.registered ⟨cmd, out.theorems⟩)⟩
                else none
        | .constantDef name body witnesses =>
            if decide (w = st.activeWorld) && ps.isEmpty && gs.isEmpty &&
                decide (ms = [.constantDef name body]) then
              match st.worlds[w]? with
              | none => none
              | some ctx =>
                  let cmd := ProofExecution.Registered.Command.constant v.origin name body witnesses
                  match cmd.check policy ctx st.cache with
                  | none => none
                  | some out =>
                      let nextW := st.worlds.size
                      some ⟨st.worlds.push out.context,
                        st.worldOfTheorem ++ (out.theorems.map fun _ => nextW).toArray,
                        st.cache ++ out.theorems.toArray,
                        st.receipts.push (.registered ⟨cmd, out.theorems⟩)⟩
            else none
        | .typeDef request witnesses =>
            if decide (w = st.activeWorld) && gs.isEmpty &&
                decide (ms = [.typeDef request.typeName request.abstractionName
                  request.representationName]) then
              match ps, st.worlds[w]? with
              | [exIdx], some ctx =>
                  if premisesInWorld st.worldOfTheorem w [exIdx] then
                    let cmd := ProofExecution.Registered.Command.typeDefinition
                      v.origin request exIdx witnesses
                    match cmd.check policy ctx st.cache with
                    | none => none
                    | some out =>
                        let nextW := st.worlds.size
                        some ⟨st.worlds.push out.context,
                          st.worldOfTheorem ++ (out.theorems.map fun _ => nextW).toArray,
                          st.cache ++ out.theorems.toArray,
                          st.receipts.push (.registered ⟨cmd, out.theorems⟩)⟩
                  else none
              | _, _ => none
            else none
        | .importGrant claim =>
            match gs, st.worlds[w]? with
            | [slot], some ctx =>
                if ps.isEmpty &&
                    decide (ms = [.grant slot (lib[slot]?.map Grant.name)]) then
                  match lib[slot]? with
                  | none => none
                  | some entry =>
                      if decide (entry.claim = claim) && grantOK policy ctx entry then
                        some ⟨st.worlds,
                          st.worldOfTheorem.push w,
                          st.cache.push claim,
                          st.receipts.push (.imported slot entry.name claim)⟩
                      else none
                else none
            | _, _ => none
    | _ => none

/-- Replay an entire `GenesisGraph` chronologically from an initial state. -/
def replayGenesisFrom (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (lib : List Grant) : GenesisState → GenesisGraph → Option GenesisState
  | st, [] => some st
  | st, v :: vs => (stepGenesis key policy lib st v).bind (replayGenesisFrom key policy lib · vs)

/-- Replay a `GenesisGraph` from a pinned initial root `TheoryContext`. -/
def replayGenesis (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (lib : List Grant) (initial : TheoryContext) (g : GenesisGraph) : Option GenesisState :=
  replayGenesisFrom key policy lib (GenesisState.initial initial) g

/-- Check a `GenesisGraph` and verify that cache slot `root` holds `claim`. -/
def checkGenesis (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (lib : List Grant) (initial : TheoryContext) (g : GenesisGraph)
    (root : ThmAddr) (claim : Theorem) : Bool :=
  match replayGenesis key policy lib initial g with
  | none => false
  | some st => decide (st.cache[root]? = some claim)

/-! ## Search-port irrelevance (cyclic `.alternative` edges carry zero authority) -/

theorem stepGenesis_stripAlternatives (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (lib : List Grant) (st : GenesisState) (v : GenesisVertex) :
    stepGenesis key policy lib st v.stripAlternatives = stepGenesis key policy lib st v := by
  unfold stepGenesis GenesisVertex.stripAlternatives
  simp only [worldRefs_stripAlternatives, premiseRefs_stripAlternatives,
    grantRefs_stripAlternatives, evidenceMarks_stripAlternatives]

theorem replayGenesisFrom_stripAlternatives (key : String) (policy : AxiomPolicy)
    [DecidablePred policy] (lib : List Grant) (st : GenesisState) (g : GenesisGraph) :
    replayGenesisFrom key policy lib st (g.map GenesisVertex.stripAlternatives) =
      replayGenesisFrom key policy lib st g := by
  induction g generalizing st with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.map_cons, replayGenesisFrom, stepGenesis_stripAlternatives]
      cases stepGenesis key policy lib st v with
      | none => rfl
      | some next => exact ih next

/-- Adding, deleting, or forming cycles with `.alternative` search ports cannot
alter acceptance, the evolved theory stack, or any cached theorem. -/
theorem replayGenesis_ignores_alternatives (key : String) (policy : AxiomPolicy)
    [DecidablePred policy] (lib : List Grant) (initial : TheoryContext)
    (g₁ g₂ : GenesisGraph)
    (same : g₁.map GenesisVertex.stripAlternatives = g₂.map GenesisVertex.stripAlternatives) :
    replayGenesis key policy lib initial g₁ = replayGenesis key policy lib initial g₂ := by
  unfold replayGenesis
  rw [← replayGenesisFrom_stripAlternatives key policy lib _ g₁, same,
    replayGenesisFrom_stripAlternatives]

/-! ## Helpers for compiling metagraph replay into `ProofExecution.Registered.replayFrom` -/

private theorem inferenceFormed_mono {before after : SignatureFormation.Signature}
    (included : before.Includes after) {request : InferenceRequest}
    (formed : InferenceFormation.Formed before request) :
    InferenceFormation.Formed after request :=
  ⟨fun ty h => (formed.1 ty h).mono included, fun tm h => (formed.2 tm h).mono included⟩

private theorem extendTypeNames_subset (names : NameContext)
    (request : TypeOperatorDefinitionRequest) :
    names ⊆ extendTypeNames names request := by
  intro x hx
  simp only [extendTypeNames, Finset.mem_insert]
  exact Or.inr (Or.inr (Or.inr hx))

private theorem lookupPremises_map_addr {cache₁ cache₂ : Array Theorem} {addr : Nat → Nat}
    (embed : ∀ i (hi : i < cache₁.size), cache₂[addr i]? = some (cache₁[i]'hi))
    {ps : List Nat} {facts : List Theorem}
    (found : DerivationGraph.lookupPremises cache₁ ps = some facts) :
    DerivationGraph.lookupPremises cache₂ (ps.map addr) = some facts := by
  induction ps generalizing facts with
  | nil =>
      cases Option.some.inj found
      rfl
  | cons p ps ih =>
      cases hp : cache₁[p]? with
      | none => simp [DerivationGraph.lookupPremises, hp] at found
      | some th =>
          cases htail : DerivationGraph.lookupPremises cache₁ ps with
          | none => simp [DerivationGraph.lookupPremises, hp, htail] at found
          | some rest =>
              simp only [DerivationGraph.lookupPremises, hp, htail, bind, Option.bind_some,
                pure, Option.some.injEq] at found
              subst facts
              have hlt : p < cache₁.size := (Array.getElem?_eq_some_iff.mp hp).1
              have hth : cache₁[p]'hlt = th := (Array.getElem?_eq_some_iff.mp hp).2
              have h2 : cache₂[addr p]? = some th := hth ▸ embed p hlt
              simp only [List.map_cons, DerivationGraph.lookupPremises, h2, ih htail,
                bind, Option.bind_some, pure]

private theorem replayFrom_append (policy : AxiomPolicy) [DecidablePred policy]
    (s₀ : ProofExecution.Registered.State) (c₁ c₂ : List ProofExecution.Registered.Command)
    {s₁ s₂ : ProofExecution.Registered.State}
    (h₁ : ProofExecution.Registered.replayFrom policy s₀ c₁ = some s₁)
    (h₂ : ProofExecution.Registered.replayFrom policy s₁ c₂ = some s₂) :
    ProofExecution.Registered.replayFrom policy s₀ (c₁ ++ c₂) = some s₂ := by
  induction c₁ generalizing s₀ with
  | nil =>
      cases Option.some.inj h₁
      exact h₂
  | cons cmd rest ih =>
      simp only [List.cons_append, ProofExecution.Registered.replayFrom] at h₁ ⊢
      cases hstep : ProofExecution.Registered.apply policy s₀ cmd with
      | none => simp [hstep] at h₁
      | some mid =>
          simp only [hstep, bind, Option.bind_some] at h₁ ⊢
          exact ih mid h₁

/-- Inline a sequence of `.proof` commands verified under an earlier context
`srcCtx` into a live registered state `reg` whose context includes `srcCtx`,
shifting parent addresses by an explicit embedding `addr`. -/
private theorem inline_proof_list (policy : AxiomPolicy) [DecidablePred policy]
    {srcCtx : TheoryContext} {srcWitnesses : InstanceWitnesses}
    {reg : ProofExecution.Registered.State}
    (included : srcCtx.signature.Includes reg.context.signature)
    (srcState : ProofExecution.Registered.State)
    (sameCtx : srcState.context = srcCtx)
    (nodes : List Receipt)
    {srcAfter : ProofExecution.Registered.State}
    (replayed : ProofExecution.Registered.replayFrom policy srcState
      (nodes.map fun r => .proof r srcWitnesses) = some srcAfter)
    (addr : Nat → Nat)
    (embed : ∀ i (hi : i < srcState.cache.size), reg.cache[addr i]? = some (srcState.cache[i]'hi)) :
    ∃ (cmds : List ProofExecution.Registered.Command) (regAfter : ProofExecution.Registered.State)
      (addr' : Nat → Nat),
      ProofExecution.Registered.replayFrom policy reg cmds = some regAfter ∧
      regAfter.context = reg.context ∧
      (∀ k (hk : k < reg.cache.size), regAfter.cache[k]? = some (reg.cache[k]'hk)) ∧
      (∀ i (hi : i < srcAfter.cache.size), regAfter.cache[addr' i]? = some (srcAfter.cache[i]'hi)) := by
  induction nodes generalizing srcState reg addr with
  | nil =>
      cases Option.some.inj replayed
      exact ⟨[], reg, addr, rfl, rfl, fun k hk => Array.getElem?_eq_getElem hk, embed⟩
  | cons node rest ih =>
      simp only [List.map_cons, ProofExecution.Registered.replayFrom] at replayed
      cases happ : ProofExecution.Registered.apply policy srcState (.proof node srcWitnesses) with
      | none => simp [happ] at replayed
      | some srcMid =>
          simp only [happ, bind, Option.bind_some] at replayed
          obtain ⟨out, hchk, hctxMid, hcacheMid, _⟩ :=
            ProofExecution.Registered.apply_result policy happ
          rw [sameCtx] at hchk
          simp only [ProofExecution.Registered.Command.check] at hchk
          cases hnode : node.replay (ruleWitness policy) srcState.cache with
          | none => simp [hnode] at hchk
          | some nextCache =>
              simp only [hnode, bind, Option.bind_some] at hchk
              split at hchk
              · rename_i hform
                have hout := Option.some.inj hchk
                subst out
                obtain ⟨premises, hfound, hinst, _⟩ :=
                  (node.replay_eq_some_iff (ruleWitness policy) srcState.cache nextCache).mp hnode
                obtain ⟨hpremsEq, hsem⟩ :=
                  (RuleRequest.isInstance_eq_true_iff policy _ _ _).mp hinst
                subst hpremsEq
                let remapped : Receipt := { node with parents := node.parents.map addr }
                have hfoundReg :
                    DerivationGraph.lookupPremises reg.cache remapped.parents =
                      some node.witness.premises :=
                  lookupPremises_map_addr embed hfound
                have hargFormed : ∀ req, remapped.witness = .inference req →
                    InferenceFormation.Formed reg.context.signature req := by
                  intro req hreq
                  have hreq' : node.witness = .inference req := hreq
                  have hf1 : ProofExecution.Registered.requestFormedB srcCtx.signature srcWitnesses
                      (.inference req) = true := hreq' ▸ hform.1
                  exact inferenceFormed_mono included
                    (InferenceFormation.check_sound _ _ _ hf1)
                have houtFormed : TheoremFormed reg.context.signature remapped.conclusion :=
                  (theoremFormedB_sound _ _ hform.2).mono included
                obtain ⟨w', hcmdReg⟩ :=
                  ProofExecution.Registered.Command.check_proof_complete policy reg.context reg.cache
                    remapped hfoundReg hsem hargFormed houtFormed
                let regMid : ProofExecution.Registered.State :=
                  ⟨reg.context, reg.cache ++ #[node.conclusion],
                    reg.receipts.push ⟨.proof remapped w', [node.conclusion]⟩⟩
                have happReg :
                    ProofExecution.Registered.apply policy reg (.proof remapped w') = some regMid := by
                  simp [ProofExecution.Registered.apply, hcmdReg, regMid, remapped]
                let addrMid : Nat → Nat :=
                  fun i => if i = srcState.cache.size then reg.cache.size else addr i
                have hembedMid : ∀ i (hi : i < srcMid.cache.size),
                    regMid.cache[addrMid i]? = some (srcMid.cache[i]'hi) := by
                  intro i hi
                  have hsz : srcMid.cache = srcState.cache ++ #[node.conclusion] := by
                    simpa using hcacheMid
                  have hi' : i < srcState.cache.size + 1 := by
                    simpa [hsz] using hi
                  by_cases heq : i = srcState.cache.size
                  · subst heq
                    simp [addrMid, regMid, hsz]
                  · have hlt : i < srcState.cache.size := by omega
                    have h1 : reg.cache[addr i]? = some (srcState.cache[i]'hlt) := embed i hlt
                    have hlt2 : addr i < reg.cache.size := (Array.getElem?_eq_some_iff.mp h1).1
                    simp only [addrMid, heq, ↓reduceIte, regMid, Array.getElem?_append_left hlt2]
                    rw [h1]
                    congr 1
                    simp [hsz, Array.getElem_push_lt hlt]
                have hsameCtxMid : srcMid.context = srcCtx := hctxMid
                obtain ⟨tailCmds, regAfter, addr', htailRep, hctxAfter, hpresMid, hembedAfter⟩ :=
                  ih (reg := regMid) included srcMid hsameCtxMid replayed addrMid hembedMid
                refine ⟨.proof remapped w' :: tailCmds, regAfter, addr', ?_, hctxAfter, ?_, hembedAfter⟩
                · simp only [ProofExecution.Registered.replayFrom, happReg, bind, Option.bind_some]
                  exact htailRep
                · intro k hk
                  have hkMid : k < regMid.cache.size := by simp [regMid]; omega
                  have h1 := hpresMid k hkMid
                  have h2 : regMid.cache[k]'hkMid = reg.cache[k]'hk := by
                    simp [regMid, Array.getElem_push_lt hk]
                  simpa [h2] using h1
              · contradiction

/-- Core compilation invariant maintained across every step of `replayGenesis`. -/
structure GenesisInvariant (policy : AxiomPolicy) [DecidablePred policy]
    (initial : TheoryContext) (st : GenesisState) : Prop where
  nonempty : 0 < st.worlds.size
  rootEq : st.worlds[0]'nonempty = initial
  monoSig : ∀ i j (hi : i < st.worlds.size) (hj : j < st.worlds.size),
    i ≤ j → (st.worlds[i]'hi).signature.Includes (st.worlds[j]'hj).signature
  monoNames : ∀ i j (hi : i < st.worlds.size) (hj : j < st.worlds.size),
    i ≤ j → (st.worlds[i]'hi).names ⊆ (st.worlds[j]'hj).names
  worldLen : st.worldOfTheorem.size = st.cache.size
  worldBound : ∀ i (hi : i < st.worldOfTheorem.size), st.worldOfTheorem[i]'hi < st.worlds.size
  registered : ∃ (cmds : List ProofExecution.Registered.Command)
    (reg : ProofExecution.Registered.State) (addr : Nat → Nat),
      ProofExecution.Registered.replayFrom policy (ProofExecution.Registered.empty initial) cmds =
        some reg ∧
      reg.context = st.activeContext ∧
      ∀ (i : Nat) (hi : i < st.cache.size), reg.cache[addr i]? = some (st.cache[i]'hi)

private theorem activeWorld_lt {st : GenesisState} (h : 0 < st.worlds.size) :
    st.activeWorld < st.worlds.size :=
  Nat.sub_lt h (by decide)

private theorem activeContext_eq {st : GenesisState} (h : 0 < st.worlds.size) :
    st.activeContext = st.worlds[st.activeWorld]'(activeWorld_lt h) := by
  unfold GenesisState.activeContext
  rw [Array.getElem?_eq_getElem (activeWorld_lt h)]
  rfl

private theorem initial_invariant (policy : AxiomPolicy) [DecidablePred policy]
    (initial : TheoryContext) :
    GenesisInvariant policy initial (GenesisState.initial initial) where
  nonempty := by simp [GenesisState.initial]
  rootEq := rfl
  monoSig := by
    intro i j hi hj _
    have hi0 : i = 0 := by simp [GenesisState.initial] at hi; omega
    have hj0 : j = 0 := by simp [GenesisState.initial] at hj; omega
    subst hi0; subst hj0; exact .refl _
  monoNames := by
    intro i j hi hj _
    have hi0 : i = 0 := by simp [GenesisState.initial] at hi; omega
    have hj0 : j = 0 := by simp [GenesisState.initial] at hj; omega
    subst hi0; subst hj0; exact Finset.Subset.refl _
  worldLen := rfl
  worldBound := by intro i hi; simp [GenesisState.initial] at hi
  registered := ⟨[], ProofExecution.Registered.empty initial, id, rfl, rfl,
    fun i hi => by simp [GenesisState.initial] at hi⟩

private theorem monoSig_push {worlds : Array TheoryContext} {nextCtx : TheoryContext}
    (hne : 0 < worlds.size)
    (hmono : ∀ i j (hi : i < worlds.size) (hj : j < worlds.size),
      i ≤ j → (worlds[i]'hi).signature.Includes (worlds[j]'hj).signature)
    (hext : (worlds[worlds.size - 1]'(by omega)).signature.Includes nextCtx.signature) :
    ∀ i j (hi : i < (worlds.push nextCtx).size) (hj : j < (worlds.push nextCtx).size),
      i ≤ j → ((worlds.push nextCtx)[i]'hi).signature.Includes ((worlds.push nextCtx)[j]'hj).signature := by
  intro i j hi hj hij
  have hi' : i < worlds.size + 1 := by simpa using hi
  have hj' : j < worlds.size + 1 := by simpa using hj
  by_cases hjlt : j < worlds.size
  · have hilt : i < worlds.size := by omega
    simp only [Array.getElem_push_lt hilt, Array.getElem_push_lt hjlt]
    exact hmono i j hilt hjlt hij
  · have hjeq : j = worlds.size := by omega
    subst hjeq
    simp only [Array.getElem_push_eq]
    by_cases hilt : i < worlds.size
    · simp only [Array.getElem_push_lt hilt]
      exact (hmono i (worlds.size - 1) hilt (by omega) (by omega)).trans hext
    · have hieq : i = worlds.size := by omega
      subst hieq
      simp only [Array.getElem_push_eq]
      exact .refl _

private theorem monoNames_push {worlds : Array TheoryContext} {nextCtx : TheoryContext}
    (hne : 0 < worlds.size)
    (hmono : ∀ i j (hi : i < worlds.size) (hj : j < worlds.size),
      i ≤ j → (worlds[i]'hi).names ⊆ (worlds[j]'hj).names)
    (hext : (worlds[worlds.size - 1]'(by omega)).names ⊆ nextCtx.names) :
    ∀ i j (hi : i < (worlds.push nextCtx).size) (hj : j < (worlds.push nextCtx).size),
      i ≤ j → ((worlds.push nextCtx)[i]'hi).names ⊆ ((worlds.push nextCtx)[j]'hj).names := by
  intro i j hi hj hij
  have hi' : i < worlds.size + 1 := by simpa using hi
  have hj' : j < worlds.size + 1 := by simpa using hj
  by_cases hjlt : j < worlds.size
  · have hilt : i < worlds.size := by omega
    simp only [Array.getElem_push_lt hilt, Array.getElem_push_lt hjlt]
    exact hmono i j hilt hjlt hij
  · have hjeq : j = worlds.size := by omega
    subst hjeq
    simp only [Array.getElem_push_eq]
    by_cases hilt : i < worlds.size
    · simp only [Array.getElem_push_lt hilt]
      exact Finset.Subset.trans (hmono i (worlds.size - 1) hilt (by omega) (by omega)) hext
    · have hieq : i = worlds.size := by omega
      subst hieq
      simp only [Array.getElem_push_eq]
      exact Finset.Subset.refl _

private theorem stepGenesis_preserves_invariant (key : String) (policy : AxiomPolicy)
    [DecidablePred policy] (lib : List Grant) {initial : TheoryContext}
    {st next : GenesisState} {v : GenesisVertex}
    (inv : GenesisInvariant policy initial st)
    (hstep : stepGenesis key policy lib st v = some next) :
    GenesisInvariant policy initial next := by
  unfold stepGenesis at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · rename_i w hworldRef
      dsimp only at hstep
      cases hpay : v.payload with
      | proof request conclusion witnesses =>
          rw [hpay] at hstep
          dsimp only at hstep
          cases hw : st.worlds[w]? with
          | none => simp [hw] at hstep
          | some ctx =>
              simp only [hw] at hstep
              split at hstep
              · rename_i hguard
                cases hchk : (ProofExecution.Registered.Command.proof
                    ⟨conclusion, request, premiseRefs v.ports, v.origin⟩ witnesses).check
                    policy ctx st.cache with
                | none => simp [hchk] at hstep
                | some out =>
                    simp only [hchk, Option.some.injEq] at hstep
                    subst next
                    have hwlt : w < st.worlds.size := (Array.getElem?_eq_some_iff.mp hw).1
                    have hctxEq : st.worlds[w]'hwlt = ctx := (Array.getElem?_eq_some_iff.mp hw).2
                    have hinc : ctx.signature.Includes st.activeContext.signature := by
                      rw [activeContext_eq inv.nonempty, ← hctxEq]
                      exact inv.monoSig w st.activeWorld hwlt (activeWorld_lt inv.nonempty)
                        (Nat.le_sub_one_of_lt hwlt)
                    -- Unpack `Command.check` on `.proof`
                    let node : Receipt := ⟨conclusion, request, premiseRefs v.ports, v.origin⟩
                    change (ProofExecution.Registered.Command.proof node witnesses).check
                      policy ctx st.cache = some out at hchk
                    simp only [ProofExecution.Registered.Command.check] at hchk
                    cases hnode : node.replay (ruleWitness policy) st.cache with
                    | none => simp [hnode] at hchk
                    | some nextC =>
                        simp only [hnode, bind, Option.bind_some] at hchk
                        split at hchk
                        · rename_i hform
                          have houtEq := Option.some.inj hchk
                          subst out
                          obtain ⟨premises, hfound, hinst, _⟩ :=
                            (DerivationGraph.Node.replay_eq_some_iff ..).mp hnode
                          obtain ⟨hpremsEq, hsem⟩ :=
                            (RuleRequest.isInstance_eq_true_iff policy _ _ _).mp hinst
                          subst hpremsEq
                          obtain ⟨cmds, reg, addr, hrep, hregCtx, hembed⟩ := inv.registered
                          have hincReg : ctx.signature.Includes reg.context.signature :=
                            hregCtx.symm ▸ hinc
                          let remapped : Receipt :=
                            ⟨conclusion, request, (premiseRefs v.ports).map addr, v.origin⟩
                          have hfoundReg :
                              DerivationGraph.lookupPremises reg.cache remapped.parents =
                                some request.premises :=
                            lookupPremises_map_addr hembed hfound
                          have hargFormed : ∀ req, remapped.witness = .inference req →
                              InferenceFormation.Formed reg.context.signature req := by
                            intro req hreq
                            have hf1 : ProofExecution.Registered.requestFormedB ctx.signature
                                witnesses (.inference req) = true := hreq ▸ hform.1
                            exact inferenceFormed_mono hincReg
                              (InferenceFormation.check_sound _ _ _ hf1)
                          have houtFormed : TheoremFormed reg.context.signature remapped.conclusion :=
                            (theoremFormedB_sound _ _ hform.2).mono hincReg
                          obtain ⟨w', hcmdReg⟩ :=
                            ProofExecution.Registered.Command.check_proof_complete policy reg.context
                              reg.cache remapped hfoundReg hsem hargFormed houtFormed
                          let reg' : ProofExecution.Registered.State :=
                            ⟨reg.context, reg.cache ++ #[conclusion],
                              reg.receipts.push ⟨.proof remapped w', [conclusion]⟩⟩
                          have happReg : ProofExecution.Registered.apply policy reg (.proof remapped w') =
                              some reg' := by
                            simp [ProofExecution.Registered.apply, hcmdReg, reg', remapped]
                          have hrep' : ProofExecution.Registered.replayFrom policy
                              (ProofExecution.Registered.empty initial)
                              (cmds ++ [.proof remapped w']) = some reg' :=
                            replayFrom_append policy _ cmds [.proof remapped w'] hrep
                              (by simp [ProofExecution.Registered.replayFrom, happReg])
                          let addr' : Nat → Nat :=
                            fun i => if i = st.cache.size then reg.cache.size else addr i
                          refine {
                            nonempty := inv.nonempty
                            rootEq := inv.rootEq
                            monoSig := inv.monoSig
                            monoNames := inv.monoNames
                            worldLen := by simp [inv.worldLen]
                            worldBound := by
                              intro i hi
                              have hi' : i < st.worldOfTheorem.size + 1 := by simpa using hi
                              by_cases hlt : i < st.worldOfTheorem.size
                              · simpa [Array.getElem_push_lt hlt] using inv.worldBound i hlt
                              · have heq : i = st.worldOfTheorem.size := by omega
                                subst heq
                                simp [hwlt]
                            registered := ⟨cmds ++ [.proof remapped w'], reg', addr', hrep', hregCtx, ?_⟩ }
                          intro i hi
                          have hi' : i < st.cache.size + 1 := by simpa using hi
                          by_cases heq : i = st.cache.size
                          · subst heq
                            simp [addr', reg', node]
                          · have hlt : i < st.cache.size := by omega
                            have h1 := hembed i hlt
                            have hlt2 : addr i < reg.cache.size :=
                              (Array.getElem?_eq_some_iff.mp h1).1
                            simp only [addr', heq, ↓reduceIte, reg', Array.getElem?_append_left hlt2]
                            rw [h1]
                            congr 1
                            simp [Array.getElem_push_lt hlt]
                        · contradiction
              · cases hstep
      | constantDef name body witnesses =>
          rw [hpay] at hstep
          dsimp only at hstep
          split at hstep
          · rename_i hguard
            have hwActive : w = st.activeWorld := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
              exact hguard.1.1.1
            cases hw : st.worlds[w]? with
            | none => simp [hw] at hstep
            | some ctx =>
                simp only [hw] at hstep
                cases hchk : (ProofExecution.Registered.Command.constant v.origin name body witnesses).check
                    policy ctx st.cache with
                | none => simp [hchk] at hstep
                | some out =>
                    simp only [hchk, Option.some.injEq] at hstep
                    subst next
                    have hctxActive : ctx = st.activeContext := by
                      rw [activeContext_eq inv.nonempty]
                      have hwlt := activeWorld_lt inv.nonempty
                      rw [hwActive, Array.getElem?_eq_getElem hwlt] at hw
                      exact (Option.some.inj hw).symm
                    -- Unpack `Command.check` on `.constant`
                    simp only [ProofExecution.Registered.Command.check] at hchk
                    cases hadm : admitConstantInTheory ctx witnesses name body with
                    | none => simp [hadm] at hchk
                    | some res =>
                        simp only [hadm, bind, Option.bind_some] at hchk
                        split at hchk
                        · rename_i hform
                          have houtEq := Option.some.inj hchk
                          subst out
                          have hadmRes := admitConstantInTheory_result hadm
                          have h1 : st.worlds[st.worlds.size - 1]'(Nat.sub_lt inv.nonempty (by decide)) = ctx :=
                            (activeContext_eq inv.nonempty).symm.trans hctxActive.symm
                          have hsigExt : (st.worlds[st.worlds.size - 1]'(Nat.sub_lt inv.nonempty (by decide))).signature.Includes
                              res.context.signature := h1 ▸ hadmRes.2.2.1
                          have hnamesExt : (st.worlds[st.worlds.size - 1]'(Nat.sub_lt inv.nonempty (by decide))).names ⊆
                              res.context.names := by
                            rw [h1, hadmRes.2.2.2.1]
                            exact Finset.subset_insert _ _
                          obtain ⟨cmds, reg, addr, hrep, hregCtx, hembed⟩ := inv.registered
                          have hregEqCtx : reg.context = ctx := hregCtx.trans hctxActive.symm
                          let cmd := ProofExecution.Registered.Command.constant v.origin name body witnesses
                          have hcmdReg : cmd.check policy reg.context reg.cache =
                              some ⟨res.context, [res.output.definitionTheorem]⟩ := by
                            simp [cmd, ProofExecution.Registered.Command.check, hregEqCtx, hadm, hform]
                          let reg' : ProofExecution.Registered.State :=
                            ⟨res.context, reg.cache ++ #[res.output.definitionTheorem],
                              reg.receipts.push ⟨cmd, [res.output.definitionTheorem]⟩⟩
                          have happReg : ProofExecution.Registered.apply policy reg cmd = some reg' := by
                            simp [ProofExecution.Registered.apply, hcmdReg, reg']
                          have hrep' : ProofExecution.Registered.replayFrom policy
                              (ProofExecution.Registered.empty initial) (cmds ++ [cmd]) = some reg' :=
                            replayFrom_append policy _ cmds [cmd] hrep
                              (by simp [ProofExecution.Registered.replayFrom, happReg])
                          let addr' : Nat → Nat :=
                            fun i => if i = st.cache.size then reg.cache.size else addr i
                          refine {
                            nonempty := by simp
                            rootEq := by simp [Array.getElem_push_lt inv.nonempty, inv.rootEq]
                            monoSig := monoSig_push inv.nonempty inv.monoSig hsigExt
                            monoNames := monoNames_push inv.nonempty inv.monoNames hnamesExt
                            worldLen := by simp [inv.worldLen]
                            worldBound := by
                              intro i hi
                              have hi' : i < st.worldOfTheorem.size + 1 := by simpa using hi
                              by_cases hlt : i < st.worldOfTheorem.size
                              · rw [Array.getElem_append_left hlt]
                                simpa using Nat.lt_succ_of_lt (inv.worldBound i hlt)
                              · have heq : i = st.worldOfTheorem.size := by omega
                                subst heq; simp
                            registered := ⟨cmds ++ [cmd], reg', addr', hrep', ?_, ?_⟩ }
                          · unfold GenesisState.activeContext GenesisState.activeWorld
                            simp [reg']
                          · intro i hi
                            have hi' : i < st.cache.size + 1 := by simpa using hi
                            by_cases heq : i = st.cache.size
                            · subst heq; simp [addr', reg']
                            · have hlt : i < st.cache.size := by omega
                              have h1 := hembed i hlt
                              have hlt2 : addr i < reg.cache.size :=
                                (Array.getElem?_eq_some_iff.mp h1).1
                              simp only [addr', heq, ↓reduceIte, reg', Array.getElem?_append_left hlt2]
                              rw [h1]
                              congr 1
                              simp [Array.getElem_push_lt hlt]
                        · contradiction
          · cases hstep
      | typeDef request witnesses =>
          rw [hpay] at hstep
          dsimp only at hstep
          split at hstep
          · rename_i hguard
            have hwActive : w = st.activeWorld := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
              exact hguard.1.1
            cases hps : premiseRefs v.ports with
            | nil => simp [hps] at hstep
            | cons exIdx restPs =>
                cases restPs with
                | cons _ _ => simp [hps] at hstep
                | nil =>
                    cases hw : st.worlds[w]? with
                    | none => simp [hps, hw] at hstep
                    | some ctx =>
                        simp only [hps, hw] at hstep
                        split at hstep
                        · cases hchk : (ProofExecution.Registered.Command.typeDefinition
                              v.origin request exIdx witnesses).check policy ctx st.cache with
                          | none => simp [hchk] at hstep
                          | some out =>
                              simp only [hchk, Option.some.injEq] at hstep
                              subst next
                              have hctxActive : ctx = st.activeContext := by
                                rw [activeContext_eq inv.nonempty]
                                have hwlt := activeWorld_lt inv.nonempty
                                rw [hwActive, Array.getElem?_eq_getElem hwlt] at hw
                                exact (Option.some.inj hw).symm
                              simp only [ProofExecution.Registered.Command.check] at hchk
                              cases hex : st.cache[exIdx]? with
                              | none => simp [hex] at hchk
                              | some existence =>
                                  simp only [hex, bind, Option.bind_some] at hchk
                                  split at hchk
                                  · rename_i hsame
                                    cases hadm : admitSourceTypeInTheory ctx witnesses request with
                                    | none => simp [hadm] at hchk
                                    | some res =>
                                        simp only [hadm, Option.bind_some] at hchk
                                        split at hchk
                                        · rename_i hform
                                          have houtEq := Option.some.inj hchk
                                          subst out
                                          have hadmRes := admitSourceTypeInTheory_result hadm
                                          have hcoreRes := admitTypeInTheory_result hadmRes.2.1
                                          have h1 : st.worlds[st.worlds.size - 1]'(Nat.sub_lt inv.nonempty (by decide)) = ctx :=
                                            (activeContext_eq inv.nonempty).symm.trans hctxActive.symm
                                          have hsigExt :
                                              (st.worlds[st.worlds.size - 1]'(Nat.sub_lt inv.nonempty (by decide))).signature.Includes
                                                res.context.signature := h1 ▸ hadmRes.1
                                          have hnamesExt :
                                              (st.worlds[st.worlds.size - 1]'(Nat.sub_lt inv.nonempty (by decide))).names ⊆
                                                res.context.names := by
                                            rw [h1]
                                            change ctx.names ⊆ res.core.context.names
                                            rw [hcoreRes.2.2.2.2.1]
                                            exact extendTypeNames_subset ctx.names request
                                          obtain ⟨cmds, reg, addr, hrep, hregCtx, hembed⟩ := inv.registered
                                          have hregEqCtx : reg.context = ctx := hregCtx.trans hctxActive.symm
                                          have hexLt : exIdx < st.cache.size :=
                                            (Array.getElem?_eq_some_iff.mp hex).1
                                          have hexEq : st.cache[exIdx]'hexLt = existence :=
                                            (Array.getElem?_eq_some_iff.mp hex).2
                                          have hexReg : reg.cache[addr exIdx]? = some existence :=
                                            hexEq ▸ hembed exIdx hexLt
                                          let cmd := ProofExecution.Registered.Command.typeDefinition
                                            v.origin request (addr exIdx) witnesses
                                          let t1 := res.output.abstractionRepresentationTheorem
                                          let t2 := res.output.representationAbstractionTheorem
                                          have hexEqReq : existence = request.existence :=
                                            (Theorem.structuralSame_eq_true_iff _ _).mp hsame
                                          have hcmdReg : cmd.check policy reg.context reg.cache =
                                              some ⟨res.context, [t1, t2]⟩ := by
                                            simp [cmd, ProofExecution.Registered.Command.check,
                                              hregEqCtx, hexReg, hexEqReq, hadm, hform, t1, t2]
                                          let reg' : ProofExecution.Registered.State :=
                                            ⟨res.context, reg.cache ++ #[t1, t2],
                                              reg.receipts.push ⟨cmd, [t1, t2]⟩⟩
                                          have happReg : ProofExecution.Registered.apply policy reg cmd =
                                              some reg' := by
                                            simp [ProofExecution.Registered.apply, hcmdReg, reg']
                                          have hrep' : ProofExecution.Registered.replayFrom policy
                                              (ProofExecution.Registered.empty initial) (cmds ++ [cmd]) =
                                              some reg' :=
                                            replayFrom_append policy _ cmds [cmd] hrep
                                              (by simp [ProofExecution.Registered.replayFrom, happReg])
                                          let addr' : Nat → Nat := fun i =>
                                            if i = st.cache.size then reg.cache.size
                                            else if i = st.cache.size + 1 then reg.cache.size + 1
                                            else addr i
                                          refine {
                                            nonempty := by simp
                                            rootEq := by simp [Array.getElem_push_lt inv.nonempty, inv.rootEq]
                                            monoSig := monoSig_push inv.nonempty inv.monoSig hsigExt
                                            monoNames := monoNames_push inv.nonempty inv.monoNames hnamesExt
                                            worldLen := by simp [inv.worldLen]
                                            worldBound := by
                                              intro i hi
                                              have hi' : i < st.worldOfTheorem.size + 2 := by simpa using hi
                                              by_cases hlt : i < st.worldOfTheorem.size
                                              · rw [Array.getElem_append_left hlt]
                                                simpa using Nat.lt_succ_of_lt (inv.worldBound i hlt)
                                              · by_cases heq0 : i = st.worldOfTheorem.size
                                                · subst heq0; simp
                                                · have heq1 : i = st.worldOfTheorem.size + 1 := by omega
                                                  subst heq1
                                                  simp [Array.getElem_append_right (by omega : st.worldOfTheorem.size ≤ st.worldOfTheorem.size + 1)]
                                            registered := ⟨cmds ++ [cmd], reg', addr', hrep', ?_, ?_⟩ }
                                          · unfold GenesisState.activeContext GenesisState.activeWorld
                                            simp [reg']
                                          · intro i hi
                                            have hi' : i < st.cache.size + 2 := by simpa using hi
                                            by_cases heq0 : i = st.cache.size
                                            · subst heq0
                                              simp [addr', reg', t1, t2]
                                            · by_cases heq1 : i = st.cache.size + 1
                                              · subst heq1
                                                simp [addr', reg', t1, t2,
                                                  Array.getElem_append_right (by omega : st.cache.size ≤ st.cache.size + 1)]
                                              · have hlt : i < st.cache.size := by omega
                                                have h1 := hembed i hlt
                                                have hlt2 : addr i < reg.cache.size :=
                                                  (Array.getElem?_eq_some_iff.mp h1).1
                                                simp only [addr', heq0, heq1, ↓reduceIte, reg',
                                                  Array.getElem?_append_left hlt2]
                                                rw [h1]
                                                congr 1
                                                simp [Array.getElem_append_left hlt]
                                        · contradiction
                                  · contradiction
                        · cases hstep
          · cases hstep
      | importGrant claim =>
          rw [hpay] at hstep
          dsimp only at hstep
          cases hgs : grantRefs v.ports with
          | nil => simp [hgs] at hstep
          | cons slot restGs =>
              cases restGs with
              | cons _ _ => simp [hgs] at hstep
              | nil =>
                  cases hw : st.worlds[w]? with
                  | none => simp [hgs, hw] at hstep
                  | some ctx =>
                      simp only [hgs, hw] at hstep
                      split at hstep
                      · cases hlib : lib[slot]? with
                        | none => simp [hlib] at hstep
                        | some entry =>
                            simp only [hlib] at hstep
                            split at hstep
                            · rename_i hgrantGuard
                              have hstepEq := Option.some.inj hstep
                              subst next
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrantGuard
                              obtain ⟨hclaimEq, hgrantOK⟩ := hgrantGuard
                              subst hclaimEq
                              unfold grantOK at hgrantOK
                              simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hgrantOK
                              obtain ⟨⟨grantAfter, hgrantRep⟩, hcertCheck⟩ := hgrantOK
                              have hcertRoot : grantAfter.cache[entry.proof.2]? = some entry.claim := by
                                have hcacheMap : ∀ (s : ProofExecution.Registered.State)
                                    (rs : List Receipt) (s' : ProofExecution.Registered.State),
                                    ProofExecution.Registered.replayFrom policy s
                                      (rs.map fun r => .proof r (ExportReplay.instanceCertificates ctx.signature)) =
                                      some s' →
                                    s'.cache = s.cache ++ (rs.map (fun r => r.conclusion)).toArray := by
                                  intro s rs
                                  induction rs generalizing s with
                                  | nil =>
                                      intro s' h
                                      cases Option.some.inj h; simp
                                  | cons r rs ih =>
                                      intro s' h
                                      simp only [List.map_cons, ProofExecution.Registered.replayFrom] at h
                                      cases ha : ProofExecution.Registered.apply policy s
                                          (.proof r (ExportReplay.instanceCertificates ctx.signature)) with
                                      | none => simp [ha] at h
                                      | some sm =>
                                          simp only [ha, bind, Option.bind_some] at h
                                          obtain ⟨o, hck, _, hcm, _⟩ :=
                                            ProofExecution.Registered.apply_result policy ha
                                          simp only [ProofExecution.Registered.Command.check] at hck
                                          cases hr : r.replay (ruleWitness policy) s.cache with
                                          | none => simp [hr] at hck
                                          | some nc =>
                                              simp only [hr, bind, Option.bind_some] at hck
                                              split at hck
                                              · cases Option.some.inj hck
                                                have htail := ih sm s' h
                                                rw [htail, hcm]
                                                simp
                                              · contradiction
                                have hgrantCache := hcacheMap (ProofExecution.Registered.empty ctx)
                                  entry.proof.1 grantAfter hgrantRep
                                obtain ⟨dgCache, hdg, hdgRoot⟩ :=
                                  (ProofSystem.checker_check_iff policy entry.claim entry.proof).mp hcertCheck
                                have hdgMap : ∀ (c : Array Theorem) (rs : List Receipt) (c' : Array Theorem),
                                    DerivationGraph.replayFrom (ruleWitness policy) c rs = some c' →
                                    c' = c ++ (rs.map (fun r => r.conclusion)).toArray := by
                                  intro c rs
                                  induction rs generalizing c with
                                  | nil =>
                                      intro c' h
                                      cases Option.some.inj h; simp
                                  | cons r rs ih =>
                                      intro c' h
                                      simp only [DerivationGraph.replayFrom] at h
                                      cases hr : r.replay (ruleWitness policy) c with
                                      | none => simp [hr] at h
                                      | some cm =>
                                          simp only [hr, bind, Option.bind_some] at h
                                          have hpush := DerivationGraph.Node.replay_eq_push _ hr
                                          have htail := ih cm c' h
                                          rw [htail, hpush]
                                          apply Array.ext'
                                          simp
                                have hdgEq := hdgMap #[] entry.proof.1 dgCache hdg
                                rw [hgrantCache, ProofExecution.Registered.empty]
                                simpa [hdgEq] using hdgRoot
                              have hwlt : w < st.worlds.size := (Array.getElem?_eq_some_iff.mp hw).1
                              have hctxEq : st.worlds[w]'hwlt = ctx := (Array.getElem?_eq_some_iff.mp hw).2
                              obtain ⟨cmds, reg, addr, hrep, hregCtx, hembed⟩ := inv.registered
                              have hincReg : ctx.signature.Includes reg.context.signature := by
                                rw [hregCtx, activeContext_eq inv.nonempty, ← hctxEq]
                                exact inv.monoSig w st.activeWorld hwlt (activeWorld_lt inv.nonempty)
                                  (Nat.le_sub_one_of_lt hwlt)
                              obtain ⟨inlinedCmds, reg', grantAddr, hinlineRep, hregCtx', hpresOld, hgrantEmbed⟩ :=
                                inline_proof_list policy hincReg (ProofExecution.Registered.empty ctx)
                                  rfl entry.proof.1 hgrantRep id
                                  (fun i hi => by simp [ProofExecution.Registered.empty] at hi)
                              have hrep' : ProofExecution.Registered.replayFrom policy
                                  (ProofExecution.Registered.empty initial) (cmds ++ inlinedCmds) =
                                  some reg' :=
                                replayFrom_append policy _ cmds inlinedCmds hrep hinlineRep
                              have hrootLt : entry.proof.2 < grantAfter.cache.size :=
                                (Array.getElem?_eq_some_iff.mp hcertRoot).1
                              have hrootVal : grantAfter.cache[entry.proof.2]'hrootLt = entry.claim :=
                                (Array.getElem?_eq_some_iff.mp hcertRoot).2
                              have hrootInReg' : reg'.cache[grantAddr entry.proof.2]? = some entry.claim :=
                                hrootVal ▸ hgrantEmbed entry.proof.2 hrootLt
                              let addr' : Nat → Nat :=
                                fun i => if i = st.cache.size then grantAddr entry.proof.2 else addr i
                              refine {
                                nonempty := inv.nonempty
                                rootEq := inv.rootEq
                                monoSig := inv.monoSig
                                monoNames := inv.monoNames
                                worldLen := by simp [inv.worldLen]
                                worldBound := by
                                  intro i hi
                                  simp only [Array.size_push] at hi ⊢
                                  by_cases hlt : i < st.worldOfTheorem.size
                                  · simpa [Array.getElem_push_lt hlt] using inv.worldBound i hlt
                                  · have heq : i = st.worldOfTheorem.size := by omega
                                    subst heq
                                    simpa [Array.getElem_push_eq] using hwlt
                                registered := ⟨cmds ++ inlinedCmds, reg', addr', hrep',
                                  hregCtx'.trans hregCtx, ?_⟩ }
                              intro i hi
                              have hi' : i < st.cache.size + 1 := by simpa using hi
                              by_cases heq : i = st.cache.size
                              · subst heq
                                simpa [addr', Array.getElem_push_eq] using hrootInReg'
                              · have hlt : i < st.cache.size := by omega
                                have h1 := hembed i hlt
                                have hlt2 : addr i < reg.cache.size :=
                                  (Array.getElem?_eq_some_iff.mp h1).1
                                have hval2 : reg.cache[addr i]'hlt2 = st.cache[i]'hlt :=
                                  (Array.getElem?_eq_some_iff.mp h1).2
                                simp only [addr', heq, ↓reduceIte, Array.getElem_push_lt hlt]
                                exact hval2 ▸ hpresOld (addr i) hlt2
                            · cases hstep
                      · cases hstep
    · cases hstep

private theorem replayGenesisFrom_preserves_invariant (key : String) (policy : AxiomPolicy)
    [DecidablePred policy] (lib : List Grant) {initial : TheoryContext}
    {st after : GenesisState} {g : GenesisGraph}
    (inv : GenesisInvariant policy initial st)
    (hrep : replayGenesisFrom key policy lib st g = some after) :
    GenesisInvariant policy initial after := by
  induction g generalizing st with
  | nil =>
      cases Option.some.inj hrep
      exact inv
  | cons v vs ih =>
      simp only [replayGenesisFrom] at hrep
      cases hstep : stepGenesis key policy lib st v with
      | none => simp [hstep] at hrep
      | some mid =>
          simp only [hstep, Option.bind_some] at hrep
          exact ih (stepGenesis_preserves_invariant key policy lib inv hstep) hrep

/-! ## Main Soundness, Compilation, Model, and Discriminator Theorems -/

/-- Every accepted `GenesisGraph` satisfies the full chronological invariant and
compiles (with certified grants inlined) into a single flat
`List ProofExecution.Registered.Command` accepted by `Registered.replayFrom`. -/
theorem replayGenesis_invariant (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (lib : List Grant) (initial : TheoryContext) {g : GenesisGraph} {st : GenesisState}
    (accepted : replayGenesis key policy lib initial g = some st) :
    GenesisInvariant policy initial st :=
  replayGenesisFrom_preserves_invariant key policy lib (initial_invariant policy initial) accepted

theorem replayGenesis_sound_registered (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (lib : List Grant) (initial : TheoryContext) {g : GenesisGraph} {st : GenesisState}
    (accepted : replayGenesis key policy lib initial g = some st) :
    ∃ (cmds : List ProofExecution.Registered.Command)
      (reg : ProofExecution.Registered.State) (addr : Nat → Nat),
        ProofExecution.Registered.replayFrom policy (ProofExecution.Registered.empty initial) cmds =
          some reg ∧
        reg.context = st.activeContext ∧
        ∀ (i : Nat) (hi : i < st.cache.size), reg.cache[addr i]? = some (st.cache[i]'hi) :=
  (replayGenesis_invariant key policy lib initial accepted).registered

/-- Every cached theorem in an accepted `GenesisGraph` (whether from a proof,
constant definition, type definition, or imported grant) is derivable in
`TheoryDerives policy st.activeContext` and respects the receiver's `policy`. -/
theorem replayGenesis_valid (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (lib : List Grant) (initial : TheoryContext) {g : GenesisGraph} {st : GenesisState}
    (accepted : replayGenesis key policy lib initial g = some st)
    {fact : Theorem} (present : fact ∈ st.cache) :
    TheoryDerives policy st.activeContext fact ∧ policy.AllowsTheorem fact := by
  obtain ⟨cmds, reg, addr, hrep, hctx, hembed⟩ :=
    replayGenesis_sound_registered key policy lib initial accepted
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp present
  have hinReg : st.cache[i]'hi ∈ reg.cache := Array.mem_of_getElem? (hembed i hi)
  have hvalid := ProofExecution.Registered.replayFrom_preserves_derivations policy
    (ProofExecution.Registered.empty initial) cmds reg
    (ProofExecution.Registered.empty_valid policy initial) hrep
  have hder : TheoryDerives policy st.activeContext (st.cache[i]'hi) :=
    hctx ▸ hvalid _ hinReg
  exact ⟨hder, hder.authorizedAxioms⟩

universe w

/-- Full-domain extensional Henkin model soundness for any accepted axiom-free
`GenesisGraph`, combining proofs, constant definitions, carrier-changing type
definitions, imported grants, and cyclic `.alternative` search ports. -/
theorem replayGenesis_models (key : String) (lib : List Grant) (initial : TheoryContext)
    (primitives : DefinitionModelFamily.Primitives initial)
    {g : GenesisGraph} {st : GenesisState}
    (accepted : replayGenesis key emptyAxiomPolicy lib initial g = some st)
    (other : TypeFamilySemantics.OperatorFamilies.{w})
    (assignment : TypeFamilySemantics.Assignment.{w}) :
    ∃ model : HOL.HenkinModel.{0, 0, w + 1} AtomicTy Symbol,
      model.FullDomains ∧ ∀ fact ∈ st.cache,
        ∃ formula, Translates [] fact.sequent.concl.term .prop formula ∧
          ((∀ hypothesis ∈ translatedHypotheses fact.sequent.hyp, model.models hypothesis) →
            model.models formula) := by
  obtain ⟨cmds, reg, addr, hrep, _, hembed⟩ :=
    replayGenesis_sound_registered key emptyAxiomPolicy lib initial accepted
  obtain ⟨model, hfull, hcache⟩ :=
    RegisteredReplayModels.replay_models initial primitives cmds reg hrep other assignment
  refine ⟨model, hfull, fun fact hmem => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hmem
  exact hcache _ (Array.mem_of_getElem? (hembed i hi))

/-- Falsity with empty hypotheses cannot be cached by any accepted empty-policy
`GenesisGraph`. -/
theorem replayGenesis_refuses_falsity (key : String) (lib : List Grant) (initial : TheoryContext)
    (primitives : DefinitionModelFamily.Primitives initial)
    {g : GenesisGraph} {st : GenesisState}
    (accepted : replayGenesis key emptyAxiomPolicy lib initial g = some st)
    (other : TypeFamilySemantics.OperatorFamilies.{0})
    (assignment : TypeFamilySemantics.Assignment.{0})
    (fact : Theorem) (emptyHyp : fact.sequent.hyp = ∅)
    (translated : Translates [] fact.sequent.concl.term .prop PrimitiveSentences.falsityFormula) :
    fact ∉ st.cache := by
  obtain ⟨cmds, reg, addr, hrep, _, hembed⟩ :=
    replayGenesis_sound_registered key emptyAxiomPolicy lib initial accepted
  intro hmem
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hmem
  have hinReg : st.cache[i]'hi ∈ reg.cache := Array.mem_of_getElem? (hembed i hi)
  have hframe := RegisteredReplayModels.replayFrame initial primitives cmds reg hrep
  exact RegisteredReplayModels.Frame.cached_falsity_refused hframe other assignment _
    emptyHyp translated hinReg

/-! ## Universal Refusal Theorems for Backwards-Only Unauthorized Declarations -/

/-- A strictly backwards `constantDef` referencing a stale earlier world
`w < st.activeWorld` is unconditionally refused, even if the name was fresh in
`st.worlds[w]`. -/
theorem backwards_stale_world_constantDef_refused (key : String) (policy : AxiomPolicy)
    [DecidablePred policy] (lib : List Grant) (st : GenesisState) (v : GenesisVertex)
    {w : WorldAddr} {name : Name} {body : SourceTerm} {witnesses : InstanceWitnesses}
    (hworld : worldRefs v.ports = [w])
    (hpay : v.payload = .constantDef name body witnesses)
    (hstale : w < st.activeWorld) :
    stepGenesis key policy lib st v = none := by
  unfold stepGenesis
  cases hkey : (v.worldKey != key) with
  | true => simp
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hworld, hpay]
      have hne : w ≠ st.activeWorld := Nat.ne_of_lt hstale
      simp [hne]

/-- A strictly backwards `typeDef` referencing a stale earlier world
`w < st.activeWorld` is unconditionally refused. -/
theorem backwards_stale_world_typeDef_refused (key : String) (policy : AxiomPolicy)
    [DecidablePred policy] (lib : List Grant) (st : GenesisState) (v : GenesisVertex)
    {w : WorldAddr} {request : TypeOperatorDefinitionRequest} {witnesses : InstanceWitnesses}
    (hworld : worldRefs v.ports = [w])
    (hpay : v.payload = .typeDef request witnesses)
    (hstale : w < st.activeWorld) :
    stepGenesis key policy lib st v = none := by
  unfold stepGenesis
  cases hkey : (v.worldKey != key) with
  | true => simp
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hworld, hpay]
      have hne : w ≠ st.activeWorld := Nat.ne_of_lt hstale
      simp [hne]

/-- Once a constant name is registered in `st.activeContext.names` (for instance,
after any earlier `constantDef` in the genesis history), NO `constantDef` vertex
for that name can succeed — neither at `activeWorld` (blocked by genuine
`admitConstantInTheory` freshness) nor via a backwards reference to any stale
earlier world `w < st.activeWorld` (blocked by frontier authority). -/
theorem backwards_duplicate_constantDef_refused (key : String) (policy : AxiomPolicy)
    [DecidablePred policy] (lib : List Grant) {initial : TheoryContext}
    {st : GenesisState} (inv : GenesisInvariant policy initial st)
    (v : GenesisVertex) {name : Name} {body : SourceTerm} {witnesses : InstanceWitnesses}
    (hpay : v.payload = .constantDef name body witnesses)
    (hused : DefinedSymbolName.constant name ∈ st.activeContext.names) :
    stepGenesis key policy lib st v = none := by
  unfold stepGenesis
  cases hkey : (v.worldKey != key) with
  | true => simp
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hwref : worldRefs v.ports with
      | nil => rfl
      | cons w rest =>
          cases rest with
          | cons _ _ => rfl
          | nil =>
              simp only [hpay]
              by_cases hactive : w = st.activeWorld
              · subst hactive
                have hwlt := activeWorld_lt inv.nonempty
                have hlookup : st.worlds[st.activeWorld]? = some st.activeContext := by
                  rw [activeContext_eq inv.nonempty, Array.getElem?_eq_getElem hwlt]
                have hrefused : admitConstantInTheory st.activeContext witnesses name body = none :=
                  admitConstantInTheory_repeated_refused st.activeContext witnesses name body hused
                simp only [decide_true, Bool.true_and]
                split
                · simp [hlookup, ProofExecution.Registered.Command.check, hrefused]
                · rfl
              · simp [hactive]

/-- A backwards-only `.proof` vertex targeting an earlier world `w` while citing
a cached premise `p` that was only certified in a strictly later world
`pw > w` is unconditionally refused (no cross-world premise scope escape). -/
theorem backwards_future_world_premise_refused (key : String) (policy : AxiomPolicy)
    [DecidablePred policy] (lib : List Grant) (st : GenesisState) (v : GenesisVertex)
    {w : WorldAddr} {p : ThmAddr} {pw : WorldAddr}
    {request : RuleRequest} {conclusion : Theorem} {witnesses : InstanceWitnesses}
    (hworld : worldRefs v.ports = [w])
    (hpay : v.payload = .proof request conclusion witnesses)
    (hpMem : p ∈ premiseRefs v.ports)
    (hpWorld : st.worldOfTheorem[p]? = some pw)
    (hlater : w < pw) :
    stepGenesis key policy lib st v = none := by
  have hnotIn : premisesInWorld st.worldOfTheorem w (premiseRefs v.ports) = false := by
    cases h : premisesInWorld st.worldOfTheorem w (premiseRefs v.ports) with
    | false => rfl
    | true =>
        obtain ⟨pw', hpw', hle⟩ :=
          (premisesInWorld_eq_true_iff st.worldOfTheorem w (premiseRefs v.ports)).mp h p hpMem
        have heq : pw' = pw := Option.some.inj (hpw'.symm.trans hpWorld)
        exact absurd (heq ▸ hle) (Nat.not_le.mpr hlater)
  unfold stepGenesis
  cases hkey : (v.worldKey != key) with
  | true => simp
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hworld, hpay]
      cases st.worlds[w]? <;> simp [hnotIn]

#print axioms replayGenesis_ignores_alternatives
#print axioms replayGenesis_sound_registered
#print axioms replayGenesis_valid
#print axioms replayGenesis_models
#print axioms replayGenesis_refuses_falsity
#print axioms backwards_stale_world_constantDef_refused
#print axioms backwards_stale_world_typeDef_refused
#print axioms backwards_duplicate_constantDef_refused
#print axioms backwards_future_world_premise_refused

end Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraphGenesis
