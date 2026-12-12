module

public import Mettapedia.Logic.TierZero.MetagraphReplay
public import Mettapedia.Logic.TierZero.ScopedProofSearch
public import Mettapedia.Logic.TierZero.Adequacy.HOLLightNativeReplay
public import Mettapedia.Languages.HOLLight.ProofDataEncoding
public import Mettapedia.Languages.HOLLight.RegisteredReplayModels

/-! # HOL proof ports and their interpretation

A certificate is received in an externally selected theory. The full HOL
theorem (hypotheses and axiom support included) is the judgment. Binder and
declaration-use addresses below refer to the preorder of its conclusion.
Explicit substitutions belong to the inference. The selected HOL rules decide
the logical step; role annotations must match its actual data.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraph
open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.OSLF.Binding.WireCodec Mettapedia.OSLF.Binding.WireCodec.Binary
open SyntaxEncoding
open ProofExecution (Origin Receipt)
open MetagraphReplay

inductive Mark where
  | context (hypotheses : Data)
  | declarationUse (site : Nat) (symbol type : Data)
  | binder (site : Nat) (type : Data)
  | occurrence (site index : Nat) (binder : Option Nat)
  | abstraction (parameter : Data)
  | termSubstitution (entries : Data)
  | typeSubstitution (entries : Data)
  | axiomUse (sequent : Data)
  | support (axioms : Data)
  deriving DecidableEq

/-- Continuation lists keep annotation production linear in the number of
syntax nodes visited. The binder stack is restored between application siblings. -/
def syntaxPorts (next : Nat) (scope : List Nat) : DBTerm → Nat × (List Mark → List Mark)
  | .const c ty => (next+1, (.declarationUse next (putConst c) (putTy ty) :: ·))
  | .free _ => (next+1, id)
  | .bound i => (next+1, (.occurrence next i scope[i]? :: ·))
  | .app f x =>
    let (n,fs) := syntaxPorts (next+1) scope f
    let (m,xs) := syntaxPorts n scope x
    (m, fs ∘ xs)
  | .abs ty t =>
    let (n,ts) := syntaxPorts (next+1) (next::scope) t
    (n, fun tail => .binder next (putTy ty) :: ts tail)

def marks (r : RuleRequest) (c : Theorem) : List Mark :=
  let step := match r with
    | .axiom s => [.axiomUse (sequentCodec.put s)]
    | .inference (.abs v _) => [.abstraction (sourceVarCodec.put v)]
    | .inference (.inst es _) => [.termSubstitution ((Codec.list ProofDataEncoding.termMapletCodec).put es)]
    | .inference (.instType es _) => [.typeSubstitution ((Codec.list ProofDataEncoding.typeMapletCodec).put es)]
    | .inference _ => []
  .context ((finsetCodec canonicalCodec).put c.sequent.hyp) ::
    (syntaxPorts 0 [] c.sequent.concl.term).2 (step ++ [.support ((finsetCodec sequentCodec).put c.axioms)])

abbrev Graph := List (MetagraphReplay.Vertex String Theorem RuleRequest Origin Mark)

def embed (key : String) (search : Origin → List Nat) (cert : ProofSystem.Certificate) : Graph :=
  cert.1.map (MetagraphReplay.decorate key marks search)

def check (key : String) (policy : AxiomPolicy) [DecidablePred policy] (g : Graph)
    (root : Nat) (claim : Theorem) : Bool :=
  match MetagraphReplay.replay (ruleWitness policy) key marks #[] g with
  | none => false
  | some cache => decide (cache[root]? = some claim)

theorem check_project (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (g : Graph) (root : Nat) (claim : Theorem) :
    check key policy g root claim =
      ((MetagraphReplay.project key marks g).any fun rs => (ProofSystem.checker policy).check claim (rs,root)) := by
  unfold check
  rw [MetagraphReplay.projection_triangle (ruleWitness policy) key marks #[] g]
  change (match (MetagraphReplay.project key marks g).bind (DerivationGraph.replayFrom (ruleWitness policy) #[]) with
    | none => false | some cache => decide (cache[root]? = some claim)) = _
  cases h : MetagraphReplay.project key marks g with
  | none => rfl
  | some rs =>
    cases run : DerivationGraph.replayFrom (ruleWitness policy) #[] rs <;>
      simp [Option.bind, ProofSystem.checker, DerivationGraph.replay, run]

theorem embedded_verdict (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (search : Origin → List Nat) (cert : ProofSystem.Certificate) (claim : Theorem) :
    check key policy (embed key search cert) cert.2 claim = (ProofSystem.checker policy).check claim cert := by
  rw [check_project]
  simp [embed, MetagraphReplay.project_decorate]

theorem checked_source (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    {g : Graph} {root : Nat} {claim : Theorem} (ok : check key policy g root claim = true) :
    ∃ rs, MetagraphReplay.project key marks g = some rs ∧ (ProofSystem.checker policy).check claim (rs,root) = true := by
  rw [check_project] at ok
  cases h : MetagraphReplay.project key marks g with
  | none => simp [h] at ok
  | some rs => exact ⟨rs,rfl,by simpa [h] using ok⟩

theorem models (key : String) {g : Graph} {root : Nat} {claim : Theorem}
    (ok : check key emptyAxiomPolicy g root claim = true)
    (model : HOL.HenkinModel AtomicTy Symbol) (extensional : model.FunctionsRespectEqv) :
    ∃ φ, Translates [] claim.sequent.concl.term .prop φ ∧
      ((∀ ψ ∈ translatedHypotheses claim.sequent.hyp, model.models ψ) → model.models φ) := by
  obtain ⟨_,_,accepted⟩ := checked_source key _ ok
  exact ProofSystem.checker_models accepted model extensional

universe w
/-- Use a node's search neighbors first, then the remaining node witnesses.
Only inference witnesses are proposed. Even a cyclic search neighborhood must
produce a finite successful frame script to issue a certificate. -/
def offers (key : String) (p : AxiomPolicy) [DecidablePred p] (g : Graph) (seed : Nat) :
    Scoped.Frames.Search.Offers (HOLLightTransport.theory p) :=
  let nearby := ((g[seed]?.map (·.ports)).getD [] |>.filterMap fun
    | .alternative i => g[i]?
    | _ => none)
  let candidates := (nearby ++ g).filter (·.licensed key marks)
  fun goal => candidates.filterMap (fun v =>
    if v.conclusion = goal.2 then some (.inference (.applyRule (v.witness,v.conclusion))) else none)

def search? (key : String) (p : AxiomPolicy) [DecidablePred p] (g : Graph)
    (seed fuel : Nat) (claim : Theorem) : Option ProofSystem.Certificate := do
  let tape ← Scoped.Frames.Search.find [] (offers key p g seed) fuel [[HOLLightTransport.closed p claim]]
  HOLLightTransport.fromFrames? p tape (fun i => ("frame search",i)) claim

theorem search_checked (key : String) (p : AxiomPolicy) [DecidablePred p] (g : Graph)
    (seed fuel : Nat) (claim : Theorem) {cert : ProofSystem.Certificate}
    (found : search? key p g seed fuel claim = some cert) : (ProofSystem.checker p).check claim cert = true := by
  obtain ⟨_,_,accepted⟩ := Option.bind_eq_some_iff.mp found
  exact HOLLightTransport.fromFrames_checked p accepted

open DefinitionAdapters DefinitionModelFamily TypeFamilySemantics

/-- Registered reception uses the independently selected signature and its
actual instance certificates for every inference. The world key is a route
selector; possession of its string supplies no signature or axiom grant. -/
def registered (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (context : TheoryContext) (b : HOLLightTransport.Backend) (g : Graph) :=
  (MetagraphReplay.project key marks g).bind fun rows =>
    HOLLightTransport.replayRegistered policy b (ProofExecution.Registered.empty context)
      (rows.map fun r => .proof r (ExportReplay.instanceCertificates context.signature))

theorem registered_triangle (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (context : TheoryContext) (b : HOLLightTransport.Backend) (g : Graph) :
    registered key policy context b g = (MetagraphReplay.project key marks g).bind (fun rows =>
      ProofExecution.Registered.replayFrom policy (ProofExecution.Registered.empty context)
        (rows.map fun r => .proof r (ExportReplay.instanceCertificates context.signature))) := by
  simp [registered,HOLLightTransport.replayRegistered_eq]

theorem registered_models (key : String) (ctx : TheoryContext) (prim : Primitives ctx)
    (b : HOLLightTransport.Backend) (g : Graph) (out : ProofExecution.Registered.State)
    (ok : registered key emptyAxiomPolicy ctx b g = some out)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    ∃ model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol,
      model.FullDomains ∧ ∀ fact ∈ out.cache,
        ∃ φ, Translates [] fact.sequent.concl.term .prop φ ∧
          ((∀ ψ ∈ translatedHypotheses fact.sequent.hyp, model.models ψ) → model.models φ) := by
  rw [registered_triangle] at ok
  obtain ⟨_,_,accepted⟩ := Option.bind_eq_some_iff.mp ok
  exact RegisteredReplayModels.replay_models ctx prim _ out accepted other assignment

end Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraph
