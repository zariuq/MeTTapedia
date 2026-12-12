module

public import Mettapedia.Logic.TierZero.Adequacy.HOLGraphInference
public import Mettapedia.Languages.HOLLight.RegisteredReplayModels

/-! A chronological stream for a many-sorted binding and proof graph.
A port is addressed within its sort. Binder and proof occurrences retain
their allocation identities. Search alternatives belong to the carrier and
can point in either direction. A declaration advances the signature frontier
only after the receiving HOL kernel has admitted it. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLBindingMetagraph

open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open ProofExecution (Origin)
open HOLGraphInference
abbrev RegisteredState := ProofExecution.Registered.State
abbrev Command := ProofExecution.Registered.Command
abbrev Backend := HOLLightTransport.Backend

inductive Event where
  | inference (node : HOLGraphInference.Node)
  | constant (origin : Origin) (name : Name) (body : Nat)
  | typeDefinition (origin : Origin) (typeName absName repName : Name) (params : List Name)
      (predicate existence : Nat)

inductive Vertex where
  | syntaxRow (row : HOLSyntaxArena.Row)
  | table (row : TableRow)
  | event (frontier : Nat) (body : Event)
  | alternatives (targets : List Nat)

structure Arena where
  syntaxNodes : HOLSyntaxArena.Cache := #[]
  tables : Tables := {}
  frontier : Nat := 0

def Event.command? (a : Arena) (s : RegisteredState) : Event → Option Command
  | .inference n => n.command? a.syntaxNodes a.tables s
  | .constant org name body => do
    return .constant org name (← a.tables.named[body]?) (ExportReplay.instanceCertificates s.context.signature)
  | .typeDefinition org ty absName repName params pred existence => do
    let body ← a.tables.named[pred]?
    let witness ← s.cache[existence]?
    return .typeDefinition org ⟨ty,absName,repName,params,body,witness⟩ existence
      (ExportReplay.instanceCertificates s.context.signature)

def Event.nextFrontier (n : Nat) : Event → Nat
  | .inference _ => n
  | .constant .. | .typeDefinition .. => n + 1

/-- Resolving a syntax or assertion address licenses no theorem. -/
def decode (a : Arena) (s : RegisteredState) : Vertex → Option (Arena × Option Command)
  | .syntaxRow r => do
    let v ← HOLSyntaxArena.step a.syntaxNodes r
    return ({a with syntaxNodes := a.syntaxNodes.push v},none)
  | .table r => do
    let db ← r.apply a.syntaxNodes a.tables
    return ({a with tables := db},none)
  | .event w e => do
    guard (w = a.frontier)
    let c ← e.command? a s
    return ({a with frontier := e.nextFrontier a.frontier},some c)
  | .alternatives _ => some (a,none)

/-- The three implementations differ only when they check a receiving command. -/
def run (policy : AxiomPolicy) [DecidablePred policy] (b : Backend)
    (a : Arena) (s : RegisteredState) : List Vertex → Option (Arena × RegisteredState)
  | [] => some (a,s)
  | v :: vs => do
    let (a',c) ← decode a s v
    match c with
    | none => run policy b a' s vs
    | some cmd => do
      let s' ← HOLLightTransport.replayRegistered policy b s [cmd]
      run policy b a' s' vs

/-- Project to ordinary LCF commands using the source registry to resolve each
successive signature. The command history retains original premise occurrences. -/
def project (policy : AxiomPolicy) [DecidablePred policy] (a : Arena) (s : RegisteredState) :
    List Vertex → Option (Arena × List Command)
  | [] => some (a,[])
  | v :: vs => do
    let (a',c) ← decode a s v
    match c with
    | none => project policy a' s vs
    | some cmd => do
      let s' ← ProofExecution.Registered.apply policy s cmd
      let (last,cs) ← project policy a' s' vs
      return (last, cmd :: cs)

theorem projection_triangle (policy : AxiomPolicy) [DecidablePred policy] (b : Backend)
    (a : Arena) (s : RegisteredState) (vs : List Vertex) :
    run policy b a s vs = (do
      let (last,cs) ← project policy a s vs
      let result ← ProofExecution.Registered.replayFrom policy s cs
      return (last,result)) := by
  induction vs generalizing a s with
  | nil => rfl
  | cons v vs ih =>
    cases h : decode a s v with
    | none => simp [run,project,h]
    | some p =>
      obtain ⟨a',c⟩ := p
      cases c with
      | none => simpa [run,project,h] using ih a' s
      | some cmd =>
        cases g : ProofExecution.Registered.apply policy s cmd with
        | none =>
          simp [run,project,h,HOLLightTransport.replayRegistered_eq,ProofExecution.Registered.replayFrom,g]
        | some s' =>
          cases tail : project policy a' s' vs with
          | none =>
            simpa [run,project,h,HOLLightTransport.replayRegistered_eq,ProofExecution.Registered.replayFrom,g,tail]
              using ih a' s'
          | some q =>
            obtain ⟨last,cs⟩ := q
            simpa [run,project,h,HOLLightTransport.replayRegistered_eq,ProofExecution.Registered.replayFrom,g,tail]
              using ih a' s'

theorem presentations_agree (policy : AxiomPolicy) [DecidablePred policy] (b c : Backend)
    (a : Arena) (s : RegisteredState) (vs : List Vertex) :
    run policy b a s vs = run policy c a s vs := by rw [projection_triangle,projection_triangle policy c]

theorem source_history (policy : AxiomPolicy) [DecidablePred policy] (b : Backend)
    (a : Arena) (s : RegisteredState) (vs : List Vertex) {last : Arena} {out : RegisteredState}
    (ok : run policy b a s vs = some (last,out)) :
    ∃ cs, project policy a s vs = some (last,cs) ∧
      ProofExecution.Registered.replayFrom policy s cs = some out := by
  rw [projection_triangle] at ok
  obtain ⟨⟨a',cs⟩,hp,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s',hr,fin⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj fin
  exact ⟨cs,hp,hr⟩

theorem admitted (policy : AxiomPolicy) [DecidablePred policy] (b : Backend)
    (ctx : DefinitionAdapters.TheoryContext) (vs : List Vertex) {a : Arena} {s : RegisteredState}
    (ok : run policy b {} (ProofExecution.Registered.empty ctx) vs = some (a,s)) :
    ProofExecution.Registered.Valid policy s := by
  obtain ⟨cs,_,hs⟩ := source_history policy b _ _ _ ok
  exact ProofExecution.Registered.replayFrom_preserves_derivations policy _ cs s
    (ProofExecution.Registered.empty_valid policy ctx) hs

open Mettapedia.Logic DefinitionAdapters DefinitionModelFamily TypeFamilySemantics

theorem replay_models (b : Backend) (ctx : DefinitionAdapters.TheoryContext) (prim : Primitives ctx)
    (vs : List Vertex) {a : Arena} {s : RegisteredState}
    (ok : run emptyAxiomPolicy b {} (ProofExecution.Registered.empty ctx) vs = some (a,s))
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    ∃ model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol,
      model.FullDomains ∧ ∀ fact ∈ s.cache,
        ∃ φ, Translates [] fact.sequent.concl.term .prop φ ∧
          ((∀ ψ ∈ translatedHypotheses fact.sequent.hyp, model.models ψ) → model.models φ) := by
  obtain ⟨cs,_,hs⟩ := source_history emptyAxiomPolicy b _ _ _ ok
  exact RegisteredReplayModels.replay_models ctx prim cs s hs other assignment

/-- Root and required statement are supplied independently of the submitted graph. -/
def accepts (policy : AxiomPolicy) [DecidablePred policy] (b : Backend) (ctx : DefinitionAdapters.TheoryContext)
    (root : Nat) (claim : Theorem) (vs : List Vertex) : Bool :=
  match run policy b {} (ProofExecution.Registered.empty ctx) vs with
  | none => false
  | some (_,s) => s.cache[root]? == some claim

theorem ignore_search (policy : AxiomPolicy) [DecidablePred policy] (b : Backend)
    (a : Arena) (s : RegisteredState) (alts : List Nat) (vs : List Vertex) :
    run policy b a s (.alternatives alts :: vs) = run policy b a s vs := rfl

theorem stale_world {a : Arena} {w : Nat} (different : w ≠ a.frontier) (s : RegisteredState) (e : Event) :
    decode a s (.event w e) = none := by simp [decode,different]

#print axioms projection_triangle
#print axioms admitted
#print axioms replay_models
end Mettapedia.Logic.TierZero.Adequacy.HOLBindingMetagraph
