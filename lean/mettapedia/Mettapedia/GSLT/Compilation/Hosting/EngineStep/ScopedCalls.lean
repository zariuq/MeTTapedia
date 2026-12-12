module

public import TCalcSpec.Contexts
meta import TCalcSpec.Contexts
public import TCalcSpec.PatternCheck
meta import TCalcSpec.PatternCheck
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

/-!
# Clause calls with family contexts

The engine's terms travel from the premises to their private callers.
Opening or resetting a context affects the selected premise. Its return
resumes the original continuation. The same ordered-premise compiler
serves ordinary and scoped clause calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCalls

open TCalcSpec TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

local instance : DecidableEq Term := fun a b =>
  if h : a.beq b = true then isTrue ((HigherOrder.termBeq_iff a b).mp h)
  else isFalse (fun e => h ((HigherOrder.termBeq_iff a b).mpr e))

abbrev Judgment := Nat × Term × Term
abbrev Context := List (Nat × Judgment)
abbrev Request := Context × Nat × Term
abbrev Test := Context × List Nat
abbrev Rule := ScopedInst Nat Judgment
abbrev Choice := Sum (Nat × Term) Rule
abbrev Code := Body Request Term Test
abbrev Rules := Rule → Prop

def emptyHolds (t : Test) : Prop :=
  ∀ assumption ∈ t.1, assumption.1 ∉ t.2

def requirementWith {Q G : Type} (request : List Nat → Request → Q) (test : Test → G)
    (opened : List Nat) (Γ : Context) : ScopedPrem Nat Judgment → Premise Q Term G
  | .req (relation, input, output) => .reply (request opened (Γ, relation, input)) output
  | .withAssump family assumption p => requirementWith request test opened ((family, assumption) :: Γ) p
  | .reset families p => requirementWith request test opened (resetFams families Γ) p
  | .empty families => .test (test (Γ, families))
  | .all body => .all (.app "arguments" []) fun x => requirementWith request test (x :: opened) Γ (body x)

def requirement (Γ : Context) : ScopedPrem Nat Judgment → Premise Request Term Test :=
  requirementWith (fun _ q => q) id [] Γ

def body (Γ : Context) (rule : Rule) : Code :=
  require (.yield rule.concl.2.2) (rule.prems.map (requirement Γ))

def program (admitted : Rules) : Program Request Term Test Choice where
  entry q choice next := match choice with
    | .inl (family, output) =>
        (family, q.2.1, q.2.2, output) ∈ q.1 ∧ next = .yield output
    | .inr rule =>
        admitted rule ∧ q.2 = (rule.concl.1, rule.concl.2.1) ∧ next = body q.1 rule
  holds := emptyHolds
  opensNames := true

def derives (admitted : Rules) (q : Request) (output : Term) : Prop :=
  SDerivable admitted q.1 (q.2.1, q.2.2, output)

theorem requirementWith_holds {Q G : Type} {admitted : Rules} (request : List Nat → Request → Q)
    (test : Test → G) (tests : G → Prop) (answers : Q → Term → Prop)
    (testEq : ∀ t, tests (test t) ↔ emptyHolds t)
    (answerEq : ∀ active q value, answers (request active q) value ↔ derives admitted q value)
    (opened : List Nat) (Γ : Context) (p : ScopedPrem Nat Judgment) :
    (requirementWith request test opened Γ p).holdsIn tests answers ↔ SPremDerivable admitted Γ p := by
  induction p generalizing Γ opened with
  | req j =>
      rcases j with ⟨relation, input, output⟩
      constructor
      · exact fun h => .req ((answerEq _ _ _).mp h)
      · intro h
        cases h with
        | req step => exact (answerEq _ _ _).mpr step
  | withAssump family j p ih =>
      constructor
      · intro h
        exact .withAssump (ih _ _ |>.mp h)
      · intro h
        cases h with
        | withAssump step => exact ih _ _ |>.mpr step
  | reset families p ih =>
      constructor
      · intro h
        exact .reset (ih _ _ |>.mp h)
      · intro h
        cases h with
        | reset step => exact ih _ _ |>.mpr step
  | empty families =>
      constructor
      · exact fun h => .empty ((testEq _).mp h)
      · intro h
        cases h with
        | empty step => exact (testEq _).mpr step
  | all body ih =>
      constructor
      · rintro ⟨avoid, h⟩
        exact .all avoid fun x hx => (ih x _ _).mp (h x hx)
      · intro h
        cases h with
        | all avoid h => exact ⟨avoid, fun x hx => (ih x _ _).mpr (h x hx)⟩

theorem requirement_holds {admitted : Rules} (Γ : Context) (p : ScopedPrem Nat Judgment) :
    (requirement Γ p).holdsIn emptyHolds (derives admitted) ↔ SPremDerivable admitted Γ p :=
  requirementWith_holds _ _ _ _ (fun _ => Iff.rfl) (fun _ _ _ => Iff.rfl) [] Γ p

private theorem entered_sound {admitted : Rules} {q : Request} {choice : Choice}
    {code : Code} {output : Term}
    (enter : (program admitted).entry q choice code)
    (valid : code.holdsIn emptyHolds (derives admitted) output) :
    derives admitted q output := by
  cases choice with
  | inl assumed =>
      rcases assumed with ⟨family, value⟩
      obtain ⟨available, rfl⟩ := enter
      change value = output at valid
      subst output
      exact .assumption available
  | inr rule =>
      obtain ⟨allowed, key, rfl⟩ := enter
      obtain ⟨goals, result⟩ := (require_holds _ _ _ _ _).mp valid
      change rule.concl.2.2 = output at result
      have fires : SDerivable admitted q.1 rule.concl :=
        .rule allowed (fun p inside =>
          (requirement_holds q.1 p).mp (goals _ (List.mem_map.mpr ⟨p, inside, rfl⟩)))
      rcases q with ⟨Γ, relation, input⟩
      rcases rule with ⟨premises, label, left, right⟩
      simp only [Prod.mk.injEq] at key
      obtain ⟨rfl, rfl⟩ := key
      subst output
      exact fires

mutual

private theorem evaluate {admitted : Rules} {Γ : Context} {j : Judgment}
    (h : SDerivable admitted Γ j) :
    ∃ log, Evaluation (program admitted) (.call (Γ, j.1, j.2.1)) j.2.2 log :=
  match h with
  | .assumption (f := family) member => by
      have enter : (program admitted).entry (Γ, j.1, j.2.1) (.inl (family, j.2.2))
          (.yield j.2.2) := ⟨by simpa using member, rfl⟩
      exact ⟨_, .enter enter (.yield _)⟩
  | .rule (r := rule) allowed premises => by
      have evaluatesBody : ∃ log,
          Evaluation (program admitted) (.run (body Γ rule)) rule.concl.2.2 log := by
        refine evaluation_require _ _ _ _ ?_ ⟨_, .yield _⟩ ?_
        · intro p _
          cases p <;> first | exact True.intro | rfl
        intro p inside
        obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp inside
        exact evaluateRequirement (opened := []) (premises source sourceIn)
      obtain ⟨_, executed⟩ := evaluatesBody
      have enter : (program admitted).entry (Γ, rule.concl.1, rule.concl.2.1) (.inr rule)
          (body Γ rule) := ⟨allowed, rfl, rfl⟩
      exact ⟨_, .enter enter executed⟩

private theorem evaluateRequirement {admitted : Rules} {Γ : Context} {opened : List Nat}
    {p : ScopedPrem Nat Judgment}
    (h : SPremDerivable admitted Γ p) :
    (requirementWith (fun _ q => q) id opened Γ p).holdsIn (program admitted).holds
      (fun q v => ∃ log, Evaluation (program admitted) (.call q) v log) :=
  match p, h with
  | .req _, .req step => evaluate step
  | .withAssump family a child, .withAssump step =>
      evaluateRequirement (Γ := (family, a) :: Γ) (opened := opened) (p := child) step
  | .reset families child, .reset step =>
      evaluateRequirement (Γ := resetFams families Γ) (opened := opened) (p := child) step
  | .empty _, .empty holds => holds
  | .all body, .all avoid steps =>
      ⟨avoid, fun x hx => evaluateRequirement (opened := x :: opened) (p := body x) (steps x hx)⟩

end

def Returns (admitted : Rules) (q : Request) (output : Term) : Prop :=
  ∃ log, Walk (program admitted) ⟨.call q, []⟩ log ⟨.returned output, []⟩

theorem returns_iff_derives {admitted : Rules} {q : Request} {output : Term} :
    Returns admitted q output ↔ derives admitted q output := by
  constructor
  · rintro ⟨log, walk⟩
    exact ((walk_iff _).mp walk).sound _ (fun _ _ _ _ => entered_sound)
  · intro step
    obtain ⟨log, completed⟩ := evaluate step
    exact ⟨log, completed.walk _ []⟩

/-! ## Higher-order rule instances

The local match uses one list of equations for the entire instance. In
particular, the same unknown in an assumption, a reply, and a conclusion
must have the same instantiation. The pattern checker supplies the
substitution and the equation check certifies this particular instance.
-/

open HigherOrder

abbrev Equation := Term × Term

def Solves (σ : HOSolution) (equations : List Equation) : Prop :=
  ∀ eq ∈ equations, hoSW σ 0 eq.1 = hoSW σ 0 eq.2

def checkedMatch (scope : HOScope) (fuel : Nat) (equations : List Equation) : HOPatAnswer :=
  match hoPatUnify scope fuel (equations.map fun eq => (0, eq.1, eq.2)) [] with
  | .solved bindings =>
      let σ := hoBindsSol bindings
      if equations.all (fun eq => (hoSW σ 0 eq.1).beq (hoSW σ 0 eq.2))
      then .solved bindings else .unknown
  | other => other

private theorem matched {scope : HOScope} {fuel : Nat} {equations : List Equation}
    {bindings : List (VarKey × Term)} (found : checkedMatch scope fuel equations = .solved bindings) :
    hoPatUnify scope fuel (equations.map fun eq => (0, eq.1, eq.2)) [] = .solved bindings ∧
      Solves (hoBindsSol bindings) equations := by
  unfold checkedMatch at found
  split at found
  · next solution run =>
    dsimp only at found
    split at found
    · next verified =>
      cases found
      exact ⟨run, fun eq inside => (termBeq_iff _ _).mp (List.all_eq_true.mp verified eq inside)⟩
    · cases found
  · next _ unsolved => exact (unsolved _ found).elim

/-- The successful private match has the same factorization property as
    the pattern check used in the most-general firing law. -/
theorem checkedMatch_most_general {scope : HOScope} {fuel : Nat} {equations : List Equation}
    {bindings : List (VarKey × Term)} (found : checkedMatch scope fuel equations = .solved bindings)
    {τ : HOSolution} (keeps : scope.Keeps τ) (isSolution : Solves τ equations)
    (etaLong : ∀ eq ∈ equations, HOLongOn τ eq.1 ∧ HOLongOn τ eq.2) :
    ∀ key, hoValue τ key = hoSW τ 0 (hoValue (hoBindsSol bindings) key) := by
  apply hoPatUnify_mgu τ keeps (matched found).1
  · intro eq inside
    obtain ⟨pair, member, rfl⟩ := List.mem_map.mp inside
    exact isSolution pair member
  · intro eq inside
    obtain ⟨pair, member, rfl⟩ := List.mem_map.mp inside
    exact etaLong pair member

def writeJudgment (σ : HOSolution) (j : Judgment) : Judgment :=
  (j.1, hoSW σ 0 j.2.1, hoSW σ 0 j.2.2)

def writePremise (σ : HOSolution) : ScopedPrem Nat Judgment → ScopedPrem Nat Judgment
  | .req j => .req (writeJudgment σ j)
  | .withAssump family j next => .withAssump family (writeJudgment σ j) (writePremise σ next)
  | .reset families next => .reset families (writePremise σ next)
  | .empty families => .empty families
  | .all body => .all fun x => writePremise σ (body x)

def instantiate (σ : HOSolution) (template : Rule) : Rule :=
  ⟨template.prems.map (writePremise σ), writeJudgment σ template.concl⟩

def judgmentEquations (a b : Judgment) : Option (List Equation) :=
  if a.1 = b.1 then some [(a.2.1, b.2.1), (a.2.2, b.2.2)] else none

def premiseEquations : ScopedPrem Nat Judgment → ScopedPrem Nat Judgment → Option (List Equation)
  | .req a, .req b => judgmentEquations a b
  | .withAssump family a later, .withAssump other b rest =>
      if family = other then do
        let fields ← judgmentEquations a b
        let continuation ← premiseEquations later rest
        pure (fields ++ continuation)
      else none
  | .reset families later, .reset others rest =>
      if families = others then premiseEquations later rest else none
  | .empty families, .empty others =>
      if families = others then some [] else none
  | .all _, .all _ => some []
  | _, _ => none

/-- Opening a binder is separate from collecting the finite match equations.
    A checked match must respect the written body at every opening. -/
def scopesAgree (σ : HOSolution) : ScopedPrem Nat Judgment → ScopedPrem Nat Judgment → Prop
  | .all a, .all b => ∀ x, writePremise σ (a x) = writePremise σ (b x)
  | .withAssump _ _ a, .withAssump _ _ b => scopesAgree σ a b
  | .reset _ a, .reset _ b => scopesAgree σ a b
  | _, _ => True

def ruleScopesAgree (σ : HOSolution) (template candidate : Rule) : Prop :=
  ∀ p ∈ template.prems.zip candidate.prems, scopesAgree σ p.1 p.2

def premisesEquations : List (ScopedPrem Nat Judgment) → List (ScopedPrem Nat Judgment) →
    Option (List Equation)
  | [], [] => some []
  | a :: later, b :: rest => do
      let fields ← premiseEquations a b
      let continuation ← premisesEquations later rest
      pure (fields ++ continuation)
  | _, _ => none

def instanceEquations (template candidate : Rule) : Option (List Equation) := do
  let head ← judgmentEquations template.concl candidate.concl
  let premises ← premisesEquations template.prems candidate.prems
  pure (head ++ premises)

private theorem solve_append {σ : HOSolution} {first rest : List Equation}
    (h : Solves σ (first ++ rest)) : Solves σ first ∧ Solves σ rest :=
  ⟨fun eq inside => h eq (List.mem_append_left _ inside),
    fun eq inside => h eq (List.mem_append_right _ inside)⟩

private theorem judgment_equations {σ : HOSolution} {a b : Judgment} {eqs : List Equation}
    (found : judgmentEquations a b = some eqs) (valid : Solves σ eqs) :
    writeJudgment σ a = writeJudgment σ b := by
  unfold judgmentEquations at found
  split at found
  · next rel =>
    cases found
    exact Prod.ext rel (Prod.ext (valid _ List.mem_cons_self) (valid (a.2.2, b.2.2) (by simp)))
  · cases found

private theorem premise_equations {σ : HOSolution} :
    ∀ {a b : ScopedPrem Nat Judgment} {eqs : List Equation},
      premiseEquations a b = some eqs → Solves σ eqs → scopesAgree σ a b →
        writePremise σ a = writePremise σ b
  | .req _, .req _, _, found, valid, _ =>
      congrArg ScopedPrem.req (judgment_equations found valid)
  | .withAssump f a rest, .withAssump g b later, _, found, valid, sameScope => by
      simp only [premiseEquations] at found
      split at found
      · next same =>
        subst g
        obtain ⟨head, thisHead, remaining⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨tail, thisTail, combined⟩ := Option.bind_eq_some_iff.mp remaining
        change some (head ++ tail) = some _ at combined
        cases combined
        obtain ⟨vh, vp⟩ := solve_append valid
        simp only [writePremise, judgment_equations thisHead vh, premise_equations thisTail vp sameScope]
      · cases found
  | .reset f rest, .reset g later, _, found, valid, sameScope => by
      simp only [premiseEquations] at found
      split at found
      · next same => simp only [writePremise, same, premise_equations found valid sameScope]
      · cases found
  | .empty f, .empty g, _, found, _, _ => by
      simp only [premiseEquations] at found
      split at found
      · next same => simp only [writePremise, same]
      · cases found
  | .all _, .all _, _, _, _, sameScope => congrArg ScopedPrem.all (funext sameScope)

private theorem premises_equations {σ : HOSolution} :
    ∀ {as bs : List (ScopedPrem Nat Judgment)} {eqs : List Equation},
      premisesEquations as bs = some eqs → Solves σ eqs →
        (∀ p ∈ as.zip bs, scopesAgree σ p.1 p.2) →
        as.map (writePremise σ) = bs.map (writePremise σ)
  | [], [], _, _, _, _ => rfl
  | a :: rest, b :: later, _, found, valid, agreements => by
      obtain ⟨head, thisHead, remaining⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨tail, thisTail, combined⟩ := Option.bind_eq_some_iff.mp remaining
      change some (head ++ tail) = some _ at combined
      cases combined
      obtain ⟨vh, vp⟩ := solve_append valid
      have h := premise_equations thisHead vh (agreements _ List.mem_cons_self)
      have tail := premises_equations thisTail vp (fun p inside => agreements p (List.mem_cons_of_mem _ inside))
      simp only [List.map_cons, h, tail]

theorem instance_equations {σ : HOSolution} {template candidate : Rule} {eqs : List Equation}
    (found : instanceEquations template candidate = some eqs) (valid : Solves σ eqs) :
    ruleScopesAgree σ template candidate →
    instantiate σ template = instantiate σ candidate := by
  intro scopes
  obtain ⟨head, thisHead, remaining⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨tail, thisTail, combined⟩ := Option.bind_eq_some_iff.mp remaining
  change some (head ++ tail) = some _ at combined
  cases combined
  obtain ⟨vh, vp⟩ := solve_append valid
  simp only [instantiate, judgment_equations thisHead vh, premises_equations thisTail vp scopes]

/-- A candidate supplies the concrete ports from a call and its replies.
    Rigid ports are unchanged under the solution. -/
def checkedInstance (scope : HOScope) (fuel : Nat) (templates : List Rule) (candidate : Rule) : Prop :=
  ∃ template ∈ templates, ∃ eqs bindings,
    instanceEquations template candidate = some eqs ∧ checkedMatch scope fuel eqs = .solved bindings ∧
      instantiate (hoBindsSol bindings) candidate = candidate ∧
      ruleScopesAgree (hoBindsSol bindings) template candidate

theorem checkedInstance_is_instance {scope : HOScope} {fuel : Nat} {templates : List Rule}
    {candidate : Rule} (accepted : checkedInstance scope fuel templates candidate) :
    ∃ template ∈ templates, ∃ σ, instantiate σ template = candidate := by
  obtain ⟨template, member, eqs, bindings, found, solved, rigid, scopes⟩ := accepted
  exact ⟨template, member, hoBindsSol bindings, (instance_equations found (matched solved).2 scopes).trans rigid⟩

theorem returns_iff_checked_derivation {scope : HOScope} {fuel : Nat} {templates : List Rule}
    {q : Request} {output : Term} :
    Returns (checkedInstance scope fuel templates) q output ↔
      SDerivable (checkedInstance scope fuel templates) q.1 (q.2.1, q.2.2, output) :=
  returns_iff_derives

def templateInstances (templates : List Rule) : Rules :=
  fun r => ∃ template ∈ templates, ∃ σ, instantiate σ template = r

theorem checked_returns_sound {scope : HOScope} {fuel : Nat} {templates : List Rule}
    {q : Request} {output : Term} (returned : Returns (checkedInstance scope fuel templates) q output) :
    derives (templateInstances templates) q output :=
  (returns_iff_derives.mp returned).mono (fun _ => checkedInstance_is_instance)

/-- Every checked instance of one template remains checked in a theory
    containing that template. -/
theorem checkedInstance.of_member {scope : HOScope} {fuel : Nat} {templates : List Rule}
    {template candidate : Rule} (member : template ∈ templates)
    (h : checkedInstance scope fuel [template] candidate) :
    checkedInstance scope fuel templates candidate := by
  obtain ⟨single, hs, rest⟩ := h
  simp only [List.mem_singleton] at hs
  subst single
  exact ⟨template, member, rest⟩

#guard match checkedMatch HOScope.flat 30
    [(.lam (.app "@apply" [.loc 0, .bvar 0]), .lam (.app "pair" [.bvar 0, .app "a" []]))] with
  | .solved bindings =>
      (hoSW (hoBindsSol bindings) 0 (.loc 0)).beq (.lam (.app "pair" [.bvar 0, .app "a" []]))
  | _ => false

#guard match checkedMatch HOScope.flat 30
    [(.lam (.loc 0), .lam (.bvar 0))] with
  | .solved _ => false
  | _ => true

#guard match checkedMatch HOScope.flat 0 [(.app "a" [], .app "b" [])] with
  | .unknown => true
  | _ => false

#print axioms returns_iff_derives
#print axioms checkedMatch_most_general
#print axioms checkedInstance_is_instance
#print axioms returns_iff_checked_derivation
#print axioms checked_returns_sound

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCalls
