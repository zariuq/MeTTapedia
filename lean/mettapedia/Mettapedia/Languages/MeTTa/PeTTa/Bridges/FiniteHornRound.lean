module

public import Mettapedia.GSLT.Compilation.FiniteHornRounds
public import Mettapedia.GSLT.Compilation.HornFactEncoding
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.FlatQuerySourceExecution
public import Mettapedia.Languages.MeTTa.PeTTa.ReadSourceAfterRender

/-! # Compiling a finite Horn round to PeTTa matches

The emitted PeTTa expressions match the supplied snapshot. Quotation
publishes the instantiated head and keeps any constructors in it inert.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.FiniteHornRound

open Mettapedia.GSLT.Compilation Mettapedia.GSLT.Parsing
open HornCertificate HornSideAdmission
open HornFactEncoding (Syntax atom fact term terms groundTerm groundTerms bindings integer)
open FiniteHornRounds (atSnapshot matchBody publish round rangeRestricted head_is_bound)
open Mettapedia.Languages.ProcessCalculi.MORK (applySubst Subst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic
  (unknownName)
open SpaceSemantics Eval
open FlatQueryRelationCompilation (sourceScan)
open FlatQueryConjunctionCompilation (sourceRun)

mutual
  theorem match_term (seed : Substitution) (p : Term) (v : GroundTerm) :
      matchValue (bindings seed) (term p) (groundTerm v) = (matchGroundTerm p v seed).map bindings := by
    cases p with
    | var index =>
      have exactVar := HornFactEncoding.match_variable seed index v
      cases v <;> simpa only [term, groundTerm, matchValue, matchGroundTerm] using exactVar
    | atom name => cases v <;> simp [term, groundTerm, integer, matchGroundTerm, matchValue,
        Mettapedia.Languages.ProcessCalculi.MORK.matchAtom]
    | integer number =>
      cases v with
      | integer other =>
        by_cases same : number = other <;>
          simp [term, groundTerm, integer, matchGroundTerm, matchValue, matchValue.matchValues,
            Mettapedia.Languages.ProcessCalculi.MORK.matchAtom, same]
      | atom _ | app _ _ => simp [term, groundTerm, integer, matchGroundTerm, matchValue,
          matchValue.matchValues, Mettapedia.Languages.ProcessCalculi.MORK.matchAtom]
    | app name args =>
      cases v with
      | atom _ | integer _ => simp [term, groundTerm, integer, matchGroundTerm, matchValue,
          matchValue.matchValues, Mettapedia.Languages.ProcessCalculi.MORK.matchAtom]
      | app constructor values =>
        by_cases same : name = constructor
        · subst constructor
          simpa [term, groundTerm, matchGroundTerm, matchValue, matchValue.matchValues,
            Mettapedia.Languages.ProcessCalculi.MORK.matchAtom] using match_terms seed args values
        · simp [term, groundTerm, matchGroundTerm, matchValue, matchValue.matchValues, same,
            Mettapedia.Languages.ProcessCalculi.MORK.matchAtom]
  termination_by sizeOf p

  theorem match_terms (seed : Substitution) (ps : Terms) (vs : GroundTerms) :
      matchValue.matchValues (bindings seed) (terms ps) (groundTerms vs) = (matchGroundTerms ps vs seed).map bindings := by
    cases ps with
    | nil => cases vs <;> simp [terms, groundTerms, matchValue.matchValues, matchGroundTerms]
    | cons first rest =>
      cases vs with
      | nil => simp [terms, groundTerms, matchValue.matchValues, matchGroundTerms]
      | cons value values =>
        simp only [terms, groundTerms, matchValue.matchValues, matchGroundTerms, match_term seed first value]
        cases checked : matchGroundTerm first value seed with
        | none => rfl
        | some next => simpa using match_terms next rest values
  termination_by sizeOf ps
end

theorem match_fact (seed : Substitution) (premise : Atom) (value : GroundAtom) :
    matchValue (bindings seed) (atom "known" premise) (fact "known" value) =
      (atSnapshot premise value seed).map bindings := by
  rcases premise with ⟨relation, args⟩
  rcases value with ⟨found, values⟩
  by_cases same : relation = found
  · subst found
    simpa [atom, fact, atSnapshot, matchValue, matchValue.matchValues,
      Mettapedia.Languages.ProcessCalculi.MORK.matchAtom] using match_terms seed args values
  · simp [atom, fact, atSnapshot, matchValue, matchValue.matchValues, same,
      Mettapedia.Languages.ProcessCalculi.MORK.matchAtom]

private theorem scan_branches (known : List GroundAtom) (pattern : Atom) (seed : Substitution)
    (ordinal : Nat) (consume : Subst → List Syntax) :
    (sourceScan (bindings seed) (atom "known" pattern) ordinal (known.map (fact "known"))).flatMap
      (fun selected => consume selected.2) =
    known.flatMap (fun value => (atSnapshot pattern value seed).toList.flatMap (consume ∘ bindings)) := by
  induction known generalizing ordinal with
  | nil => rfl
  | cons value known rest =>
    simp only [List.map_cons, sourceScan, List.flatMap_append, match_fact, List.flatMap_cons, rest]
    cases atSnapshot pattern value seed <;> rfl

private theorem body_branches (known : List GroundAtom) (body : List Atom) (seed : Substitution)
    (consume : Subst → List Syntax) :
    (sourceRun (known.map (fact "known")) (bindings seed) (body.map (atom "known"))).flatMap
      (fun selected => consume selected.1) = (matchBody known body seed).flatMap (consume ∘ bindings) := by
  induction body generalizing seed with
  | nil => simp [sourceRun, matchBody]
  | cons premise rest ih =>
    simp only [List.map_cons, sourceRun, List.flatMap_assoc, List.flatMap_map, Function.comp_def, matchBody]
    rw [scan_branches known premise seed 0
      (fun resolved => (sourceRun (known.map (fact "known")) resolved (rest.map (atom "known"))).flatMap
        fun found => consume found.1)]
    apply List.flatMap_congr
    intro value _
    cases matched : atSnapshot premise value seed with
    | none => rfl
    | some next => simpa [Function.comp_def] using ih next

def ruleBody (space : String) (rule : Rule) : Syntax :=
  FlatQuerySourceExecution.sourceTerm (.symbol space) (rule.body.map (atom "known"))
    (.expression [.symbol "quote", atom "published" rule.head])

def ruleQuery (space : String) (rule : Rule) : Syntax :=
  .expression [.symbol "collapse", ruleBody space rule]

theorem emitted_query_returns (program : SpaceSemantics.Program) (state : Effects.State)
    (space : String) (known : List GroundAtom) (snapshot :
      (Effects.readHandle (.symbol space) >>= state.read) = some (known.map (fact "known")))
    (rule : Rule) (admitted : rangeRestricted rule = true) :
    PureReturns program [] state (ruleQuery space rule) state
      (.expression ((publish known rule).map (fact "published"))) := by
  have queried := FlatQuerySourceExecution.nested_returns program state (bindings []) space _ snapshot
    (rule.body.map (atom "known")) (.expression [.symbol "quote", atom "published" rule.head])
    (fun resolved => [applySubst resolved (atom "published" rule.head)])
    (fun resolved => quote_returns program resolved state (atom "published" rule.head))
  rw [body_branches known rule.body [] (fun resolved => [applySubst resolved (atom "published" rule.head)])] at queried
  have output : (matchBody known rule.body []).flatMap
      ((fun resolved => [applySubst resolved (atom "published" rule.head)]) ∘ bindings) =
        (publish known rule).map (fact "published") := by
    unfold publish
    generalize allBindings : matchBody known rule.body [] = found
    have grounded : ∀ answer ∈ found, (instantiateAtom answer rule.head).isSome = true := by
      intro answer member
      exact head_is_bound admitted known (allBindings ▸ member)
    clear allBindings
    induction found with
    | nil => rfl
    | cons answer rest ih =>
      cases instantiated : instantiateAtom answer rule.head with
      | none => simpa [instantiated] using grounded answer List.mem_cons_self
      | some value =>
        simp only [List.flatMap_cons, Function.comp_apply, List.singleton_append, List.filterMap_cons,
          instantiated, List.map_cons, HornFactEncoding.apply_atom_of_instance _ _ _ _ instantiated]
        exact congrArg (List.cons _) (ih (fun item member => grounded item (List.mem_cons_of_mem _ member)))
  rw [output] at queried
  exact collapse_returns program [] state state _ _ queried

theorem query_returns_iff (program : SpaceSemantics.Program) (state : Effects.State)
    (space : String) (known : List GroundAtom)
    (snapshot : (Effects.readHandle (.symbol space) >>= state.read) = some (known.map (fact "known")))
    (rule : Rule) (admitted : rangeRestricted rule = true) (value : Syntax) :
    PureReturns program [] state (ruleQuery space rule) state value ↔
      value = .expression ((publish known rule).map (fact "published")) := by
  have computed := emitted_query_returns program state space known snapshot rule admitted
  constructor
  · intro other
    obtain ⟨fuel, ran⟩ := pure_returns_has_sufficient_fuel program [] state state _ _ other
    have witness := (path_completed_iff program _ _ _ _ _ computed state [value] [] []).mp ⟨fuel, ran⟩
    exact List.singleton_inj.mp witness.2.1
  · rintro rfl
    exact computed

/-- The rendered query is read back exactly, and every completed run of its
evaluation has the claimed answer list. -/
theorem rendered_query_completed_iff (program : SpaceSemantics.Program) (state : Effects.State)
    (space : String) (known : List GroundAtom)
    (snapshot : (Effects.readHandle (.symbol space) >>= state.read) = some (known.map (fact "known")))
    (rule : Rule) (admitted : rangeRestricted rule = true) {text : String}
    (rendered : ReadAfterRender.render? (ruleQuery space rule) = some text) (value : Syntax) :
    SpaceSemantics.readSource text = .ok [ruleQuery space rule] ∧
      (PureReturns program [] state (ruleQuery space rule) state value ↔
        value = .expression ((publish known rule).map (fact "published"))) :=
  ⟨ReadAfterRender.readSource_render rendered ⟨_, rfl⟩,
    query_returns_iff program state space known snapshot rule admitted value⟩

theorem all_queries_return (program : SpaceSemantics.Program) (state : Effects.State)
    (space : String) (known : List GroundAtom)
    (snapshot : (Effects.readHandle (.symbol space) >>= state.read) = some (known.map (fact "known")))
    (rules : HornCertificate.Program) (admitted : ∀ rule ∈ rules, rangeRestricted rule = true)
    (payloads : List (List Syntax))
    (returned : List.Forall₂ (fun rule payload =>
      PureReturns program [] state (ruleQuery space rule) state (.expression payload)) rules payloads) :
    payloads.flatten = (round rules known).map (fact "published") := by
  induction returned with
  | nil => rfl
  | @cons rule payload rules payloads ran _ ih =>
    have head := Mettapedia.Languages.MeTTa.OSLFCore.Atom.expression.inj
      ((query_returns_iff program state space known snapshot rule (admitted _ List.mem_cons_self) _).mp ran)
    have tail := ih (fun next inside => admitted next (List.mem_cons_of_mem _ inside))
    simp only [FiniteHornRounds.round, List.flatten_cons, List.flatMap_cons, List.map_append, head, tail]

def emit? (space : String) (rules : HornCertificate.Program) : Option (List String) := do
  if rules.all rangeRestricted then
    rules.mapM fun rule => ReadAfterRender.render? (ruleQuery space rule)
  else none

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.FiniteHornRound
