module

public import Mettapedia.Languages.Megalodon.ProofJudgment
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseContinuation

/-!
# Original Megalodon proof premises as scoped judgments

The context of an opening is the source proof context itself, including
the type depth, term assumptions and proof assumptions. The continuation
uses the native premise derivation, with the original proof constructors
and their side conditions. There is no second encoding of proofs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ScopedTransformPremises

open MathdataKernel
open ProofJudgment (Context Proves)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
open Mettapedia.Machines.VersionedValidation.Publication (Owner)

abbrev proofJudgments (environment : Environment) (fuel : Nat) : Judgments where
  Context := Context
  Claim _ := Pf × Tm
  Witness {Γ} claim := PLift (Proves environment fuel Γ claim.1 claim.2)

variable {environment : Environment} {fuel : Nat} {ctx : Context} {proof : Pf} {goal : Tm}

def useProof {A : Type} (owner : Owner) (witness : Proves environment fuel ctx proof goal)
    (next : Proves environment fuel ctx proof goal → Agenda (proofJudgments environment fuel) A) :
    Agenda (proofJudgments environment fuel) A :=
  .use (Γ := ctx) (claim := (proof, goal)) owner ⟨witness⟩ (fun supplied => next supplied.down)

abbrev RuleResult (environment : Environment) (fuel : Nat) (ctx : Context) (proof : Pf) (goal : Tm) :=
  Agenda (proofJudgments environment fuel) (PLift (Proves environment fuel ctx proof goal))

/-- A written hypothesis and a known theorem are the source's zero-call
proof rules. Their source lookup and normalization remain premises. -/
def hypothesis {index : Nat} (found : ctx.hypotheses[index]? = some goal) :
    RuleResult environment fuel ctx (.hyp index) goal :=
  .finish ⟨.hyp found⟩

def known {name : Name} {body : Tm} (lookup : environment.lookupKnown? name = some body)
    (normal : normalize environment fuel body = some goal) :
    RuleResult environment fuel ctx (.known name) goal :=
  .finish ⟨.known lookup normal⟩

def termApplication {argument body normal result : Tm} {domain : Tp}
    (owner : Owner) (fn : Proves environment fuel ctx proof (.all domain body))
    (typed : inferTerm environment ctx.typeDepth ctx.terms argument = some domain)
    (unfolded : deltaNormalize environment fuel argument = some normal)
    (instantiated : normalize environment fuel (Tm.instantiate normal body) = some result) :
    RuleResult environment fuel ctx (.termApp proof argument) result :=
  useProof owner fn (fun got => .finish ⟨.termApp got typed unfolded instantiated⟩)

def proofApplication {arg : Pf} {domain : Tm}
    (fnOwner argOwner : Owner) (fn : Proves environment fuel ctx proof (.imp domain goal))
    (argument : Proves environment fuel ctx arg domain) :
    RuleResult environment fuel ctx (.proofApp proof arg) goal :=
  useProof fnOwner fn (fun gotFn => useProof argOwner argument (fun gotArg =>
    .finish ⟨.proofApp gotFn gotArg⟩))

def termLambda {domain : Tp} (owner : Owner)
    (typeReady : domain.plainWellFormed ctx.typeDepth = true)
    (body : Proves environment fuel (ctx.termBinder domain) proof goal) :
    RuleResult environment fuel ctx (.termLam domain proof) (.all domain goal) :=
  useProof owner body (fun got => .finish ⟨.termLam typeReady got⟩)

def proofLambda {proposition normal : Tm} (owner : Owner)
    (typed : inferTerm environment ctx.typeDepth ctx.terms proposition = some .prop)
    (normalized : normalize environment fuel proposition = some normal)
    (body : Proves environment fuel (ctx.proofBinder normal) proof goal) :
    RuleResult environment fuel ctx (.proofLam proposition proof) (.imp normal goal) :=
  useProof owner body (fun got => .finish ⟨.proofLam typed normalized got⟩)

def typeApplication (type : Tp) {body : Tm} (owner : Owner)
    (fn : Proves environment fuel ctx proof (.typeAll body)) :
    RuleResult environment fuel ctx (.typeApp proof type) (Tm.typeInstantiate type body) :=
  useProof owner fn (fun got => .finish ⟨.typeApp got⟩)

/-- The source rule refuses live term/proof assumptions in its outer
context; its child has the incremented type depth and empty term and
proof families. It is not a permission to discard an open assumption. -/
def typeLambda (owner : Owner) (termFamily : ctx.terms = []) (hypFamily : ctx.hypotheses = [])
    (body : Proves environment fuel ctx.typeBinder proof goal) :
    RuleResult environment fuel ctx (.typeLam proof) (.typeAll goal) :=
  useProof owner body (fun got => .finish ⟨.typeLam termFamily hypFamily got⟩)

theorem typeLambda_source_exact {body : Tm} :
    inferProof environment fuel ctx.typeDepth ctx.terms ctx.hypotheses (.typeLam proof) =
        some (.typeAll body) ↔
      ctx.terms = [] ∧ ctx.hypotheses = [] ∧ Proves environment fuel ctx.typeBinder proof body := by
  constructor
  · intro native
    have derivation := ProofJudgment.proves_of_infer (context := ctx) native
    cases derivation with
    | typeLam terms hypotheses premise => exact ⟨terms, hypotheses, premise⟩
  · rintro ⟨terms, hypotheses, bodyProof⟩
    exact (Proves.typeLam (context := ctx) terms hypotheses bodyProof).infer

theorem result_is_native (checked : PLift (Proves environment fuel ctx proof goal)) :
    inferProof environment fuel ctx.typeDepth ctx.terms ctx.hypotheses proof = some goal :=
  checked.down.infer

/-- The source child occurrences and their lexical contexts. The result is
absent for a hole, a failed normalization or an illegal type opening.
This identifies the source premises, not a way of checking their proofs. -/
def immediateRequests (environment : Environment) (fuel : Nat) (ctx : Context) :
    Pf → Option (List (Context × Pf))
  | .gpa _ => none
  | .hyp _ | .known _ => some []
  | .termApp p _ | .typeApp p _ => some [(ctx, p)]
  | .proofApp f a => some [(ctx, f), (ctx, a)]
  | .termLam type p => some [(ctx.termBinder type, p)]
  | .proofLam proposition p =>
    (normalize environment fuel proposition).map (fun n => [(ctx.proofBinder n, p)])
  | .typeLam p =>
    if ctx.terms = [] ∧ ctx.hypotheses = [] then some [(ctx.typeBinder, p)] else none

def sources (plan : RuleResult environment fuel ctx proof goal) : List (Context × Pf) :=
  plan.requests.map (fun call => (call.1, call.2.1))

/-- All the ordinary source rules instantiate the same premise semantics.
The exact ordered child requests are preserved, including the source
context of each binder. Adequacy on termination is to the independent
native proof checker, not to another execution of the agenda. -/
theorem native_iff_plan (owner : Context → Owner) :
    inferProof environment fuel ctx.typeDepth ctx.terms ctx.hypotheses proof = some goal ↔
      ∃ plan : RuleResult environment fuel ctx proof goal,
        immediateRequests environment fuel ctx proof = some (sources plan) := by
  constructor
  · intro native
    have derivation := ProofJudgment.proves_of_infer (context := ctx) native
    cases derivation with
    | @hyp c index proposition found =>
      exact ⟨hypothesis found, rfl⟩
    | @known c name body proposition declared normal =>
      exact ⟨known declared normal, rfl⟩
    | @termApp c proof argument body normal proposition domain fn typed unfolded instantiated =>
      exact ⟨termApplication (owner ctx) fn typed unfolded instantiated, rfl⟩
    | @proofApp c fn arg domain codomain first second =>
      exact ⟨proofApplication (owner ctx) (owner ctx) first second, rfl⟩
    | @termLam c domain proof body typed premise =>
      exact ⟨termLambda (owner (ctx.termBinder domain)) typed premise, rfl⟩
    | @proofLam c proposition normal body proof typed normalized premise =>
      refine ⟨proofLambda (owner (ctx.proofBinder normal)) typed normalized premise, ?_⟩
      change (normalize environment fuel proposition).map (fun n => [(ctx.proofBinder n, proof)]) =
        some [(ctx.proofBinder normal, proof)]
      exact congrArg (Option.map (fun n => [(ctx.proofBinder n, proof)])) normalized
    | @typeApp c proof type body premise =>
      exact ⟨typeApplication type (owner ctx) premise, rfl⟩
    | @typeLam c proof body noTerms noHypotheses premise =>
      refine ⟨typeLambda (owner ctx.typeBinder) noTerms noHypotheses premise, ?_⟩
      change (if ctx.terms = [] ∧ ctx.hypotheses = [] then some [(ctx.typeBinder, proof)] else none) =
        some [(ctx.typeBinder, proof)]
      rw [ite_eq_left ⟨noTerms, noHypotheses⟩]
  · rintro ⟨plan, _⟩
    exact result_is_native plan.conclusion

theorem plan_completes_at_live_contexts (plan : RuleResult environment fuel ctx proof goal)
    (world : OpenScopes Context) (live : ∀ scope ∈ plan.openings, scope.live world = true) :
    run world plan.openings.length ⟨[], plan⟩ = .finished plan.conclusion :=
  run_completed world plan [] _ (Nat.le_refl _) (by simpa only [List.nil_append] using live)

end Mettapedia.Languages.Megalodon.ScopedTransformPremises
