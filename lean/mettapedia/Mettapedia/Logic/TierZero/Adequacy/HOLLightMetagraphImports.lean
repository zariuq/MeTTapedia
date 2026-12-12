module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraph

/-! # Import edges in the HOL metagraph

The receiver selects an ordered library of named certificates. Every entry
is checked under the selected world's signature and axiom policy before
citations become available. A citation occupies its own scoped proof vertex;
the checked grant edge identifies its address and its source name. -/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraph
open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open ProofExecution (Origin)
open DefinitionAdapters

structure Grant where
  name : String
  claim : Theorem
  proof : ProofSystem.Certificate

def grantOK (policy : AxiomPolicy) [DecidablePred policy] (ctx : TheoryContext) (g : Grant) : Bool :=
  let w := ExportReplay.instanceCertificates ctx.signature
  (ProofExecution.Registered.replayFrom policy (ProofExecution.Registered.empty ctx)
    (g.proof.1.map fun r => .proof r w)).isSome && (ProofSystem.checker policy).check g.claim g.proof

inductive ScopedMark where
  | detail (m : Mark)
  | grant (slot : Nat) (sourceName : Option String)
  deriving DecidableEq

abbrev Source := Scoped.Frames.Source (RuleRequest × Theorem)
abbrev LibraryGraph (p : AxiomPolicy) [DecidablePred p] :=
  List (MetagraphReplay.Vertex String (Scoped.Sequent (HOLLightTransport.theory p)) Source Origin ScopedMark)

def scopedMarks (policy : AxiomPolicy) [DecidablePred policy] (lib : List Grant)
    (w : Source) (s : Scoped.Sequent (HOLLightTransport.theory policy)) : List ScopedMark :=
  match w with
  | .citation i => [.grant i (lib[i]?.map Grant.name)]
  | .inference (.applyRule (r,_)) => (marks r s.2).map ScopedMark.detail
  | .inference (.localAt _) => []

def checkLibrary (key : String) (p : AxiomPolicy) [DecidablePred p] (ctx : TheoryContext)
    (lib : List Grant) (g : LibraryGraph p) (root : Nat) (claim : Theorem) : Bool :=
  let w := ExportReplay.instanceCertificates ctx.signature
  lib.all (grantOK p ctx) && g.all (fun v =>
    match v.witness with
    | .inference (.applyRule (r,_)) =>
      ProofExecution.Registered.requestFormedB ctx.signature w r && theoremFormedB ctx.signature w v.conclusion.2
    | _ => true) &&
  match MetagraphReplay.replay (Scoped.Metagraph.interface (lib.map (fun entry => HOLLightTransport.closed p entry.claim)))
      key (scopedMarks p lib) #[] g with
  | none => false
  | some cache => decide (cache[root]? = some (HOLLightTransport.closed p claim))

private theorem discharge_imports (p : AxiomPolicy) [DecidablePred p] (ctx : TheoryContext)
    (lib : List Grant) (ok : lib.all (grantOK p ctx) = true)
    {s : Scoped.Sequent (HOLLightTransport.theory p)}
    (d : Scoped.Derives (HOLLightTransport.theory p) (lib.map (fun e => HOLLightTransport.closed p e.claim)) s) :
    Derives (Rule p) s.2 := by
  induction d with
  | imported mem =>
    obtain ⟨entry,member,rfl⟩ := List.mem_map.mp mem
    have checks := (List.all_eq_true.mp ok) entry member
    exact (ProofSystem.checker_authority p).sound _ _ (Bool.and_eq_true_iff.mp checks).2
  | localAt impossible => contradiction
  | @applyRule Γ r ps j hit _ ih =>
    obtain ⟨request,expected⟩ := r
    change (if request.outputSameB p expected then some (request.premises.map (fun th => ([],th)),expected)
      else none) = some (ps,j) at hit
    split at hit
    · rename_i good
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      apply Derives.node request.premises expected
      · apply (ruleWitness p).sound request
        exact (RuleRequest.isInstance_eq_true_iff ..).mpr ⟨rfl,(RuleRequest.outputSameB_eq_true_iff ..).mp good⟩
      · intro fact member
        exact ih ([],fact) (List.mem_map.mpr ⟨fact,member,rfl⟩)
    · contradiction

theorem library_sound (key : String) (p : AxiomPolicy) [DecidablePred p] (ctx : TheoryContext)
    (lib : List Grant) {g : LibraryGraph p} {root : Nat} {claim : Theorem}
    (ok : checkLibrary key p ctx lib g root claim = true) : Derives (Rule p) claim := by
  unfold checkLibrary at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨grants,_⟩,found⟩ := ok
  let i := Scoped.Metagraph.interface (lib.map (fun entry => HOLLightTransport.closed p entry.claim))
  rw [MetagraphReplay.projection_triangle i key (scopedMarks p lib) #[] g] at found
  split at found
  · contradiction
  · rename_i cache reached
    obtain ⟨ns,_,run⟩ := Option.bind_eq_some_iff.mp reached
    apply discharge_imports p ctx lib grants (s := HOLLightTransport.closed p claim)
    exact (Scoped.Metagraph.licensed_iff (T := HOLLightTransport.theory p)
      (lib.map (fun entry => HOLLightTransport.closed p entry.claim)) (HOLLightTransport.closed p claim)).mp
      (DerivationGraph.root_sound i run (of_decide_eq_true found))

/-- Interpretation in a selected extensional model. Every axiom actually
used by the checked result must have meaning in the chosen background. -/
theorem library_models (key : String) (p : AxiomPolicy) [DecidablePred p] (ctx : TheoryContext)
    (lib : List Grant) {g : LibraryGraph p} {root : Nat} {claim : Theorem}
    (ok : checkLibrary key p ctx lib g root claim = true)
    {Θ : HOL.ClosedTheorySet Symbol} (background : VariableFreeSubstitutionClosed Θ)
    (licenses : ∀ tagged ∈ claim.axioms, TranslatedProvable Θ tagged)
    (model : HOL.HenkinModel AtomicTy Symbol) (extensional : model.FunctionsRespectEqv)
    (satisfies : ∀ ψ ∈ Θ, model.models ψ) :
    ∃ φ, Translates [] claim.sequent.concl.term .prop φ ∧
      ((∀ ψ ∈ translatedHypotheses claim.sequent.hyp, model.models ψ) → model.models φ) :=
  derives_models background (derives_shared p (library_sound key p ctx lib ok))
    licenses model extensional satisfies

end Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraph
