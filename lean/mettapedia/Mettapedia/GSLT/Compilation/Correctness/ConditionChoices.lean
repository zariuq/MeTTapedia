module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentConditions
public import Mettapedia.GSLT.Compilation.Correctness.NominalProviders

/-!
# A conditional step inside the inference that could justify it

A step needs two citations of the same permission. In one context
there are two independent reasons to grant it, giving four choices of
children. The other context has only the circular inference.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentConditions.Examples

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.TypeTheory.JudgmentDerivation
open Hosting.Premises.CallReturn
open ScopedPremiseCorrespondence
open CallConversion (entries Read)
open RelationReads

inductive Place where
  | localScope | outside
  deriving DecidableEq

inductive Source where
  | fact (which : Bool)
  | consequence (place : Place)

def start (p : Pattern) := Pattern.apply "Start" [p]
def stop (p : Pattern) := Pattern.apply "Stop" [p]

def needs := Premise.relationQuery "allowed" [.fvar "x"]
def rule : RewriteRule := ⟨"Go", [], [needs, needs], start (.fvar "x"), stop (.fvar "x"), none⟩

def language := LanguageDef.Source.ofRows "Twice" [] [] [] [rule]
def name := Pattern.fvar "key"
def ticket : Use := ⟨"allowed",[name],[name]⟩

def declarations : Rules Place Place Source Bool where
  language _ := language
  equality _ := ⊥
  ambient _ := .empty
  request γ u j := u = ticket ∧ j = γ
  origin
    | .fact _ => false
    | .consequence _ => true
  head
    | .fact _ => .localScope
    | .consequence p => p
  body
    | .fact _ => []
    | .consequence p => [.step p (start name) (stop name)]

def known : Bindings := [("x",name)]
def choice := Witness.rule 0 known [.base known,.base known]
def service := extend .empty [ticket,ticket]
def code := image service language

theorem confirmed : checkStep service language (start name) choice = some (stop name) := by
  decide +kernel

open Correctness.ScopedPatterns (columns)

def lookup : Read ⊥ code :=
  .relation "allowed" known (columns (some (Inputs.schematic.start rule)) [.fvar "x"])
    [name] [name] (by decide +kernel) (.cons (show (⊥ : Setoid Pattern).r name name from rfl) .nil) [] known
    (by decide +kernel) (by decide +kernel)

/-- Both reads occur in the execution, even if a single answer
suffices to run the rule. -/
theorem twice : ∃ log, Executes ⊥ language service (start name) choice (stop name) log ∧
    reads log = [ticket,ticket] := by
  let ix : Fin language.rewrites.length := ⟨0,by decide +kernel⟩
  let input : (entries ⊥ code (.root ix)).Param := ⟨start name,⟨0,by decide +kernel⟩⟩
  have offer : Evaluation (CallConversion.calls ⊥ code) (.call (.inr lookup.question)) lookup.response
      [.enter (.read lookup), .yield lookup.response] :=
    .enter ⟨.read,lookup,rfl,rfl,rfl⟩ (.yield _)
  refine ⟨_,.enter ⟨.root ix,input,rfl,rfl,rfl⟩ (.invoke offer (.invoke offer (.yield _))),?_⟩
  rfl

theorem support : FreeNames.ProviderSupport service ["key"] := by
  have holds := FreeNames.provider_empty.extended [ticket,ticket]
  intro a b left right
  exact holds a b (by simpa [FreeNames.namesOf,ticket,name,Substitution.freeVars] using left)
    (by simpa [FreeNames.namesOf,ticket,name,Substitution.freeVars] using right)

theorem distinguishes : ¬FreeNames.ProviderSupport service [] := by
  intro independent
  have hit : [name] ∈ service.tuples "allowed" [name] := by decide +kernel
  have seen := independent "key" "other" (by simp) (by simp) _ _ _ hit
  simp [service,ticket,extend,name,LanguageDef.Pattern.renameFVars,Engine.RelationEnv.empty] at seen

noncomputable def visit (γ : Place) : declarations.Run γ (start name) (stop name) :=
  ⟨0,known,[.base known,.base known],[ticket,ticket],twice.choose,
    twice.choose_spec.1,twice.choose_spec.2⟩

noncomputable def door (γ : Place) : declarations.Rule (.step γ (start name) (stop name)) :=
  .move (visit γ) (.ask γ ⟨rfl,rfl⟩ (.ask γ ⟨rfl,rfl⟩ .nil))

abbrev Proof (g : Goal Place Place) := Derivation declarations.signature g

def grant (b : Bool) : Proof (.prove .localScope) :=
  .node (Rules.Rule.infer (R := declarations) (.fact b)) (fun i => Fin.elim0 i)

noncomputable def pair (p : Bool × Bool) : Proof (.step .localScope (start name) (stop name)) :=
  .node (door .localScope) (fun i => by
    change Fin 2 at i
    refine Fin.cases (grant p.1) (fun j => ?_) i
    refine Fin.cases (grant p.2) (fun k => Fin.elim0 k) j)

def cause : {q : Goal Place Place} → declarations.Rule q → Option Bool
  | _, .infer (.fact b) => some b
  | _, _ => none

theorem distinct_grants {b c : Bool} (h : grant b = grant c) : b = c := by
  obtain ⟨equal,_⟩ := Derivation.node.inj h
  exact Option.some.inj (congrArg (cause (q := .prove .localScope)) equal)

theorem four : Function.Injective (fun p => JudgmentCalls.emit declarations.layout (pair p)) := by
  intro p q eq
  have same := JudgmentCalls.emit_injective declarations.layout (j := .step .localScope (start name) (stop name)) eq
  have fields := eq_of_heq (Derivation.node.inj same).2
  exact Prod.ext (distinct_grants (congrFun fields (0 : Fin 2))) (distinct_grants (congrFun fields (1 : Fin 2)))

theorem delivered (p : Bool × Bool) :
    JudgmentCalls.returns declarations.layout (.step .localScope (start name) (stop name))
      (JudgmentCalls.emit declarations.layout (pair p)) :=
  (declarations.replay_iff _ _).mpr ⟨pair p,rfl,fun _ e => JudgmentCalls.emit_injective declarations.layout e⟩

theorem absent (s t : Pattern) (w : Witness) :
    ¬StepValid .empty language s w t (.equational ⊥) := by
  intro h
  cases h with
  | @equationalRule _ _ _ i r initial final ws selected matchHead check write =>
    cases i with
    | succ i => simp [language,LanguageDef.Source.ofRows] at selected
    | zero =>
      have identity : r = rule := (Option.some.inj selected).symm
      subst r
      cases check with
      | equationalCons head tail =>
        cases head with
        | equationalStep endPair => cases endPair
        | equationalQuery valid =>
          obtain ⟨tuple,seen,_⟩ := valid
          simp only [Guard.provided] at seen
          split at seen <;> simp [Engine.builtinRelationTuples,Engine.RelationEnv.empty] at seen

def here : Goal Place Place → Prop
  | .prove γ | .step γ .. => γ = .localScope

theorem outside_closed : declarations.Closed here := by
  constructor
  · intro i all
    cases i with
    | fact => rfl
    | consequence γ => exact all (.step γ (start name) (stop name)) List.mem_cons_self
  · intro γ s t w valid
    cases γ with
    | localScope => rfl
    | outside =>
      have blocked : ∀ u, ¬declarations.enabled here .outside u := by
        rintro u ⟨j,⟨_,rfl⟩,yes⟩
        cases yes
      exact False.elim (absent s t w ((no_extra blocked).mp valid))

theorem circular :
    ¬∃ t, JudgmentCalls.returns declarations.layout (.step .outside (start name) (stop name)) t := by
  intro run
  have yes := (declarations.answers_iff _).mp run here outside_closed
  cases yes

#print axioms confirmed
#print axioms twice
#print axioms support
#print axioms distinguishes
#print axioms four
#print axioms delivered
#print axioms circular

end Mettapedia.GSLT.Compilation.Correctness.JudgmentConditions.Examples
