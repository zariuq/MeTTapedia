module

import all Init.Prelude
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCalls

/-!
# Bindings learned from scoped replies

A rule starts with its call input. Each reply adds equations to the rule's
local frame and can determine a later request. The final check uses the
actual input, context operations and replies of that run as its instance
witness. Inside a fresh premise, the local name is visible to the scoped
calls. Finishing that premise resumes the caller's original name scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.ProductiveScopedCalls

open TCalcSpec (Term)
open TCalcSpec.Theory (ScopedPrem SPremDerivable)
open TCalcSpec.HigherOrder
open Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
open ScopedCalls (Judgment Context Rule Rules Equation)

structure Request where
  opened : List Nat
  call : ScopedCalls.Request

def root (q : ScopedCalls.Request) : Request := ⟨[], q⟩

abbrev Prem := ScopedPrem Nat Judgment
abbrev Test := Sum ScopedCalls.Test (Rule × Rule)
abbrev Code := Body Request Term Test
abbrev Choice := Sum (Nat × Term) Rule

local instance : DecidableEq Term := fun a b =>
  if h : a.beq b = true then isTrue ((termBeq_iff a b).mp h)
  else isFalse (fun e => h ((termBeq_iff a b).mpr e))

def holds (scope : HOScope) (fuel : Nat) : Test → Prop
  | .inl test => ScopedCalls.emptyHolds test
  | .inr (template, candidate) => ScopedCalls.checkedInstance scope fuel [template] candidate

mutual

/-- Every name is ambient or belongs to the branch's open binders. -/
def groundAt (names : Nat) (opened : List Nat) (depth : Nat) : Term → Bool
  | .name x => decide (x < names) || opened.contains x
  | .bvar i => decide (i < depth)
  | .lam b => groundAt names opened (depth + 1) b
  | .app _ fields => groundFields names opened depth fields
  | .var _ | .loc _ | .fresh _ => false
  | .code _ | .str _ => true

def groundFields (names : Nat) (opened : List Nat) (depth : Nat) : List Term → Bool
  | [] => true
  | t :: ts => groundAt names opened depth t && groundFields names opened depth ts

end

def ground (names : Nat) (t : Term) : Bool := groundAt names [] 0 t

def groundRequest (names : Nat) (q : Request) : Bool :=
  let visible := groundAt names q.opened 0
  visible q.call.2.2 && q.call.1.all (fun (_, _, input, output) => visible input && visible output)

def requirement (opened : List Nat) (Γ : Context) (p : Prem) : Premise Request Term Test :=
  ScopedCalls.requirementWith Request.mk Sum.inl opened Γ p

def recordReply (reply : Term) : Prem → Prem
  | .req (relation, input, _) => .req (relation, input, reply)
  | .withAssump family j next => .withAssump family j (recordReply reply next)
  | .reset families next => .reset families (recordReply reply next)
  | .empty families => .empty families
  | .all body => .all body

def receive (names : Nat) (opened : List Nat) (Γ : Context) (p : Prem) (next : Prem → Code) : Code :=
  match requirement opened Γ p with
  | .reply q _ =>
      if groundRequest names q then
        .invoke q fun reply => if groundAt names q.opened 0 reply then next (recordReply reply p) else .refuse
      else .refuse
  | .test g => .check g (next p)
  | .all ack body => requireOne (next p) (.all ack body)

private theorem recordReply_derives {allowed : Rules} {Γ : Context} {opened : List Nat} {p : Prem}
    {q : Request} {expected reply : Term}
    (selected : requirement opened Γ p = .reply q expected)
    (answered : ScopedCalls.derives allowed q.call reply) :
    SPremDerivable allowed Γ (recordReply reply p) := by
  induction p generalizing Γ with
  | req j =>
      rcases j with ⟨_, _, _⟩
      cases selected
      exact .req answered
  | withAssump _ _ _ ih => exact .withAssump (ih selected)
  | reset _ _ ih => exact .reset (ih selected)
  | empty _ => cases selected
  | all _ => cases selected

private theorem premise_holds {scope : HOScope} {fuel : Nat} {allowed : Rules}
    (opened : List Nat) (Γ : Context) (p : Prem) :
    (requirement opened Γ p).holdsIn (holds scope fuel) (fun q => ScopedCalls.derives allowed q.call) ↔
      SPremDerivable allowed Γ p :=
  ScopedCalls.requirementWith_holds Request.mk Sum.inl (holds scope fuel)
    (fun q => ScopedCalls.derives allowed q.call) (fun _ => Iff.rfl) (fun _ _ _ => Iff.rfl) opened Γ p

private theorem receive_sound {scope : HOScope} {fuel names : Nat} {allowed : Rules}
    {opened : List Nat} {Γ : Context} {p : Prem} {next : Prem → Code} {v : Term}
    (run : (receive names opened Γ p next).holdsIn (holds scope fuel) (fun q => ScopedCalls.derives allowed q.call) v) :
    ∃ observed, SPremDerivable allowed Γ observed ∧
      (next observed).holdsIn (holds scope fuel) (fun q => ScopedCalls.derives allowed q.call) v := by
  unfold receive at run
  split at run
  · next q expected selected =>
      split at run
      · rcases run with ⟨reply, answer, resumed⟩
        dsimp only at resumed
        split at resumed
        · exact ⟨_, recordReply_derives selected answer, resumed⟩
        · exact resumed.elim
      · exact run.elim
  · next g selected =>
      refine ⟨p, (premise_holds (scope := scope) (fuel := fuel) opened Γ p).mp ?_, run.2⟩
      rw [selected]
      exact run.1
  · next ack branch selected =>
      have checked := (requireOne_holds _ _ (.all ack branch) _ _).mp run
      refine ⟨p, (premise_holds (scope := scope) (fuel := fuel) opened Γ p).mp ?_, checked.2⟩
      rw [selected]
      exact checked.1

def solveThen (scope : HOScope) (fuel : Nat) (eqs : List Equation) (next : HOSolution → Code) : Code :=
  match ScopedCalls.checkedMatch scope fuel eqs with
  | .solved bindings => next (hoBindsSol bindings)
  | _ => .refuse

private theorem solveThen_sound {scope : HOScope} {fuel : Nat} {allowed : Rules}
    {eqs : List Equation} {next : HOSolution → Code} {v : Term}
    (run : (solveThen scope fuel eqs next).holdsIn (holds scope fuel) (fun q => ScopedCalls.derives allowed q.call) v) :
    ∃ σ, (next σ).holdsIn (holds scope fuel) (fun q => ScopedCalls.derives allowed q.call) v := by
  unfold solveThen at run
  split at run
  · exact ⟨_, run⟩
  · exact run.elim

def execute (scope : HOScope) (fuel names : Nat) (opened : List Nat) (Γ : Context) :
    List Prem → List Equation → (List Prem → HOSolution → Code) → Code
  | [], equations, finish => solveThen scope fuel equations (finish [])
  | p :: later, equations, finish =>
      solveThen scope fuel equations fun σ =>
        receive names opened Γ (ScopedCalls.writePremise σ p) fun observed =>
          match ScopedCalls.premiseEquations p observed with
          | some frontier =>
              execute scope fuel names opened Γ later (equations ++ frontier) fun rest => finish (observed :: rest)
          | none => .refuse

private theorem execute_sound {scope : HOScope} {fuel names : Nat} {allowed : Rules}
    {opened : List Nat} {Γ : Context} {v : Term} :
    ∀ {prems : List Prem} {eqs : List Equation} {finish : List Prem → HOSolution → Code},
      (execute scope fuel names opened Γ prems eqs finish).holdsIn (holds scope fuel)
        (fun q => ScopedCalls.derives allowed q.call) v →
      ∃ observed σ, (∀ p ∈ observed, SPremDerivable allowed Γ p) ∧
          (finish observed σ).holdsIn (holds scope fuel) (fun q => ScopedCalls.derives allowed q.call) v
  | [], _, _, run => by
      obtain ⟨σ, next⟩ := solveThen_sound run
      exact ⟨[], σ, by simp, next⟩
  | p :: later, _, _, run => by
      obtain ⟨σ, next⟩ := solveThen_sound run
      obtain ⟨observed, here, after⟩ := receive_sound next
      split at after
      · obtain ⟨rest, θ, remaining, checked⟩ := execute_sound (prems := later) after
        exact ⟨observed :: rest, θ, by simpa only [List.forall_mem_cons] using ⟨here, remaining⟩, checked⟩
      · exact after.elim

def body (scope : HOScope) (fuel names : Nat) (q : Request) (template : Rule) : Code :=
  execute scope fuel names q.opened q.call.1 template.prems [(template.concl.2.1, q.call.2.2)] fun observed σ =>
    let reply := hoSW σ 0 template.concl.2.2
    let candidate : Rule := ⟨observed, (q.call.2.1, q.call.2.2, reply)⟩
    if groundAt names q.opened 0 reply then .check (.inr (template, candidate)) (.yield reply) else .refuse

def program (scope : HOScope) (fuel names : Nat) (templates : List Rule) :
    Program Request Term Test Choice where
  entry q choice next := match choice with
    | .inl (family, output) =>
        groundRequest names q = true ∧ (family, q.call.2.1, q.call.2.2, output) ∈ q.call.1 ∧ next = .yield output
    | .inr t =>
        groundRequest names q = true ∧ t ∈ templates ∧ t.concl.1 = q.call.2.1 ∧ next = body scope fuel names q t
  holds := holds scope fuel
  opensNames := true

private theorem entered_sound {scope : HOScope} {fuel names : Nat} {templates : List Rule}
    {q : Request} {choice : Choice} {next : Code} {v : Term}
    (enter : (program scope fuel names templates).entry q choice next)
    (run : next.holdsIn (holds scope fuel)
      (fun q => ScopedCalls.derives (ScopedCalls.checkedInstance scope fuel templates) q.call) v) :
    ScopedCalls.derives (ScopedCalls.checkedInstance scope fuel templates) q.call v := by
  cases choice with
  | inl a =>
      obtain ⟨_, value⟩ := a
      obtain ⟨_, known, rfl⟩ := enter
      change value = v at run
      subst v
      exact .assumption known
  | inr t =>
      obtain ⟨_, member, _, rfl⟩ := enter
      obtain ⟨observed, σ, premises, done⟩ := execute_sound run
      dsimp only at done
      split at done
      · obtain ⟨candidate, same⟩ := done
        change hoSW σ 0 t.concl.2.2 = v at same
        subst v
        exact .rule (candidate.of_member member) premises
      · exact done.elim

/-- Every completed productive run checks the same ordered scoped premises
    when replayed as a rule instance. -/
theorem returns_scoped {scope : HOScope} {fuel names : Nat} {templates : List Rule}
    {q : Request} {output : Term} {events : List (Event Request Term Test Choice)}
    (run : Walk (program scope fuel names templates) ⟨.call q, []⟩ events ⟨.returned output, []⟩) :
    ScopedCalls.Returns (ScopedCalls.checkedInstance scope fuel templates) q.call output :=
  ScopedCalls.returns_iff_derives.mpr
    (((walk_iff _).mp run).sound _ (fun _ _ _ _ => entered_sound))

/-- Replay gives an ordinary derivation from instances of the theory's
    higher-order schemata. -/
theorem returns_sound {scope : HOScope} {fuel names : Nat} {templates : List Rule}
    {q : Request} {output : Term} {events : List (Event Request Term Test Choice)}
    (run : Walk (program scope fuel names templates) ⟨.call q, []⟩ events ⟨.returned output, []⟩) :
    ScopedCalls.derives (ScopedCalls.templateInstances templates) q.call output :=
  ScopedCalls.checked_returns_sound (returns_scoped run)

/-! The first reply binds a function under a binder. That function is the
input and an assumption of the second call. The final emptiness test runs
in the caller's original context. -/

private def a : Term := .app "a" []
private def yes : Term := .app "yes" []
private def function : Term := .lam (.app "pair" [.bvar 0, a])
private def pattern : Term := .lam (.app "@apply" [.loc 0, .bvar 0])

private def first (reply : Term) : Prem :=
  .withAssump 5 (1, a, function) (.req (1, a, reply))

private def second (input : Term) : Prem :=
  .withAssump 6 (2, input, yes) (.req (2, input, yes))

private def exampleTemplate : Rule :=
  ⟨[first pattern, second (.loc 0), .empty [5, 6]], (3, a, .loc 0)⟩

private def exampleInstance : Rule :=
  ⟨[first function, second function, .empty [5, 6]], (3, a, function)⟩

private abbrev exampleProgram := program HOScope.flat 80 0 [exampleTemplate]

private theorem exampleChecked : ScopedCalls.checkedInstance HOScope.flat 80 [exampleTemplate] exampleInstance :=
  ⟨exampleTemplate, by simp, _, [(.vLocal 0, function)], rfl, rfl, rfl, by simp
    [ScopedCalls.ruleScopesAgree, exampleTemplate, exampleInstance, first, second, ScopedCalls.scopesAgree]⟩

example : ∃ log, Walk exampleProgram ⟨.call (root ([], 3, a)), []⟩ log ⟨.returned function, []⟩ := by
  have rootEntry : exampleProgram.entry (root ([], 3, a)) (.inr exampleTemplate)
      (body HOScope.flat 80 0 (root ([], 3, a)) exampleTemplate) := ⟨rfl, by simp, rfl, rfl⟩
  have firstEntry : exampleProgram.entry (root ([(5, 1, a, function)], 1, a))
      (.inl (5, function)) (.yield function) := ⟨rfl, List.mem_cons_self, rfl⟩
  have secondEntry : exampleProgram.entry (root ([(6, 2, function, yes)], 2, function))
      (.inl (6, yes)) (.yield yes) := ⟨rfl, List.mem_cons_self, rfl⟩
  have answeredFirst := Evaluation.enter firstEntry (.yield _)
  have answeredSecond := Evaluation.enter secondEntry (.yield _)
  have finish : Evaluation exampleProgram
      (.run (.check (.inl ([], [5, 6])) (.check (.inr (exampleTemplate, exampleInstance)) (.yield function))))
      function [.checked (.inl ([], [5, 6])), .checked (.inr (exampleTemplate, exampleInstance)),
        .yield function] :=
    .check (by simp [program, holds, ScopedCalls.emptyHolds]) (.check exampleChecked (.yield _))
  have run := Evaluation.enter rootEntry (Evaluation.invoke answeredFirst (Evaluation.invoke answeredSecond finish))
  exact ⟨_, run.walk _ []⟩

example : body HOScope.flat 80 0 (root ([], 3, a))
    { exampleTemplate with prems := [second (.loc 0), first pattern] } =
    .refuse := rfl

example : ground 1 (.name 0) = true ∧ ground 1 (.name 1) = false ∧ ground 1 (.fresh 0) = false :=
  ⟨rfl, rfl, rfl⟩

#print axioms returns_scoped
#print axioms returns_sound

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.ProductiveScopedCalls
