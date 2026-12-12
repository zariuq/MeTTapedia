module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.ProductiveScopedCalls

/-!
# Completeness of productive scoped calls

An instantiated derivation can fix a term that a caller has yet to learn.
The converse checks the modes of that derivation: at each premise, the
equations known so far must determine the next request and its context.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.ProductiveScopedCalls

open TCalcSpec (Term VarKey)
open TCalcSpec.Theory (ScopedPrem SDerivable SPremDerivable resetFams)
open TCalcSpec.HigherOrder
open Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
open ScopedCalls (Judgment Context Rule Equation)

def ReadyPort (names : Nat) : Premise Request Term Test → Prop
  | .reply q _ => groundRequest names q = true
  | .test _ => True
  | .all _ branch => ∃ avoid : List Nat, ∀ x, x ∉ avoid → ReadyPort names (branch x)

/-- The observed premise fixes the reply while keeping the request and its scope. -/
inductive Receives (names : Nat) (opened : List Nat) (Γ : Context) : Prem → Prem → Prop where
  | reply {p q expected reply} (request : requirement opened Γ p = .reply q expected)
      (ready : groundRequest names q = true) (written : groundAt names q.opened 0 reply = true) :
      Receives names opened Γ p (recordReply reply p)
  | test {p g} (request : requirement opened Γ p = .test g) : Receives names opened Γ p p
  | fresh {p ack branch} (request : requirement opened Γ p = .all ack branch)
      (ready : ReadyPort names (.all ack branch)) : Receives names opened Γ p p

/-- A successful prefix match prepares each premise, using previous replies in order. -/
inductive ReadyPremises (scope : HOScope) (fuel names : Nat) (opened : List Nat) (Γ : Context) :
    List Prem → List Equation → List Prem → List (VarKey × Term) → Prop where
  | done {eqs bindings}
      (written : ScopedCalls.checkedMatch scope fuel eqs = .solved bindings) :
      ReadyPremises scope fuel names opened Γ [] eqs [] bindings
  | next {p rest eqs before received newEq observed bindings}
      (written : ScopedCalls.checkedMatch scope fuel eqs = .solved before)
      (port : Receives names opened Γ (ScopedCalls.writePremise (hoBindsSol before) p) received)
      (observedEq : ScopedCalls.premiseEquations p received = some newEq)
      (remaining : ReadyPremises scope fuel names opened Γ rest (eqs ++ newEq) observed bindings) :
      ReadyPremises scope fuel names opened Γ (p :: rest) eqs (received :: observed) bindings

def ReadyInstance (scope : HOScope) (fuel names : Nat) (opened : List Nat) (Γ : Context)
    (template checked : Rule) : Prop :=
  ∃ bindings,
    ReadyPremises scope fuel names opened Γ template.prems [(template.concl.2.1, checked.concl.2.1)]
      checked.prems bindings ∧
    hoSW (hoBindsSol bindings) 0 template.concl.2.2 = checked.concl.2.2 ∧
    groundAt names opened 0 checked.concl.2.2 = true ∧
    ScopedCalls.checkedInstance scope fuel [template] checked

/-- A checked instance can be selected with only the request and the ordered premise
    replies. This condition includes successful finite pattern matching at each prefix. -/
def CompleteModes (scope : HOScope) (fuel names : Nat) (templates : List Rule) : Prop :=
  ∀ opened Γ checked, groundRequest names ⟨opened, Γ, checked.concl.1, checked.concl.2.1⟩ = true →
    ScopedCalls.checkedInstance scope fuel templates checked →
    ∃ template ∈ templates, template.concl.1 = checked.concl.1 ∧
      ReadyInstance scope fuel names opened Γ template checked

abbrev Called (scope : HOScope) (fuel names : Nat) (templates : List Rule) (q : Request) (v : Term) :
    Prop :=
  ∃ log, Evaluation (program scope fuel names templates) (.call q) v log

private def PreparedPremise (scope : HOScope) (fuel names : Nat) (templates : List Rule)
    (opened : List Nat) (Γ : Context) (p : Prem) : Prop :=
  (requirement opened Γ p).holdsIn (holds scope fuel)
    (fun q v => groundRequest names q = true → Called scope fuel names templates q v)

private theorem requirement_recordReply {opened : List Nat} {Γ : Context} {p : Prem}
    {q : Request} {expected : Term}
    (reply : Term) (selected : requirement opened Γ p = .reply q expected) :
    requirement opened Γ (recordReply reply p) = .reply q reply := by
  induction p generalizing Γ with
  | req j =>
      rcases j with ⟨_, _, _⟩
      cases selected
      rfl
  | withAssump _ _ _ ih => exact ih selected
  | reset _ _ ih => exact ih selected
  | empty _ => cases selected
  | all _ => cases selected

private theorem ready_evaluates {scope : HOScope} {fuel names : Nat} {templates : List Rule}
    (premise : Premise Request Term Test) (ready : ReadyPort names premise)
    (known : premise.holdsIn (holds scope fuel)
      (fun q v => groundRequest names q = true → Called scope fuel names templates q v)) :
    premise.holdsIn (program scope fuel names templates).holds (Called scope fuel names templates) := by
  induction premise with
  | reply q v => exact known ready
  | test g => exact known
  | all ack body ih =>
      obtain ⟨unready, ready⟩ := ready
      obtain ⟨assumed, known⟩ := known
      refine ⟨unready ++ assumed, fun x outside => ?_⟩
      exact ih x (ready x (fun h => outside (List.mem_append_left _ h)))
        (known x (fun h => outside (List.mem_append_right _ h)))

local instance : DecidableEq Term := fun a b =>
  if h : a.beq b = true then isTrue ((termBeq_iff a b).mp h)
  else isFalse (fun e => h ((termBeq_iff a b).mpr e))

private theorem receive_complete {scope : HOScope} {fuel names : Nat} {templates : List Rule}
    {opened : List Nat} {Γ : Context} {p observed : Prem} {next : Prem → Code} {v : Term}
    (selected : Receives names opened Γ p observed)
    (available : PreparedPremise scope fuel names templates opened Γ observed)
    (continued : ∃ log, Evaluation (program scope fuel names templates) (.run (next observed)) v log) :
    ∃ log, Evaluation (program scope fuel names templates) (.run (receive names opened Γ p next)) v log := by
  obtain ⟨_, later⟩ := continued
  cases selected with
  | reply which ready written =>
      unfold PreparedPremise at available
      rw [requirement_recordReply _ which] at available
      obtain ⟨_, called⟩ := available ready
      simp only [receive, which, ready, ite_true]
      exact ⟨_, .invoke called (by simpa only [written, ite_true] using later)⟩
  | test which =>
      unfold PreparedPremise at available
      rw [which] at available
      simp only [receive, which]
      exact ⟨_, .check available later⟩
  | fresh which ready =>
      unfold PreparedPremise at available
      rw [which] at available
      simp only [receive, which]
      exact evaluation_requireOne _ _ _ _ rfl ⟨_, later⟩ (ready_evaluates _ ready available)

private theorem execute_complete {scope : HOScope} {fuel names : Nat} {templates : List Rule}
    {opened : List Nat} {Γ : Context} {v : Term} {prems : List Prem} {eqs : List Equation} {observed : List Prem}
    {bindings : List (VarKey × Term)} {finish : List Prem → HOSolution → Code}
    (ready : ReadyPremises scope fuel names opened Γ prems eqs observed bindings)
    (available : ∀ p ∈ observed, PreparedPremise scope fuel names templates opened Γ p)
    (checked : ∃ log, Evaluation (program scope fuel names templates)
      (.run (finish observed (hoBindsSol bindings))) v log) :
    ∃ log, Evaluation (program scope fuel names templates)
      (.run (execute scope fuel names opened Γ prems eqs finish)) v log := by
  induction ready generalizing finish with
  | done matched => simpa only [execute, solveThen, matched] using checked
  | next matched selected equations _ ih =>
      simp only [execute, solveThen, matched]
      apply receive_complete selected (available _ List.mem_cons_self)
      simpa only [equations] using ih (finish := fun rest => finish (_ :: rest))
        (fun p member => available p (List.mem_cons_of_mem _ member)) checked

private theorem evaluate_instance {scope : HOScope} {fuel names : Nat} {templates : List Rule}
    {opened : List Nat} {Γ : Context} {template checked : Rule}
    (ready : ReadyInstance scope fuel names opened Γ template checked)
    (available : ∀ p ∈ checked.prems, PreparedPremise scope fuel names templates opened Γ p) :
    ∃ log, Evaluation (program scope fuel names templates)
      (.run (body scope fuel names ⟨opened, Γ, checked.concl.1, checked.concl.2.1⟩ template))
      checked.concl.2.2 log := by
  obtain ⟨bindings, prems, result, groundResult, checkedInstance⟩ := ready
  unfold body
  apply execute_complete prems available
  simp only [result, groundResult, ite_true]
  exact ⟨_, .check checkedInstance (.yield _)⟩

variable {scope : HOScope} {fuel names : Nat} {templates : List Rule}

mutual

private theorem evaluate_derivation (modes : CompleteModes scope fuel names templates)
    {opened : List Nat} {Γ : Context} {j : Judgment}
    (derivation : SDerivable (ScopedCalls.checkedInstance scope fuel templates) Γ j)
    (grounded : groundRequest names ⟨opened, Γ, j.1, j.2.1⟩ = true) :
    Called scope fuel names templates ⟨opened, Γ, j.1, j.2.1⟩ j.2.2 :=
  match derivation with
  | .assumption (f := family) member => by
      have entry : (program scope fuel names templates).entry ⟨opened, Γ, j.1, j.2.1⟩
          (.inl (family, j.2.2)) (.yield j.2.2) := ⟨grounded, by simpa using member, rfl⟩
      exact ⟨_, .enter entry (.yield _)⟩
  | .rule (r := candidate) allowed premises => by
      obtain ⟨template, member, same, ready⟩ := modes opened Γ candidate grounded allowed
      obtain ⟨_, run⟩ := evaluate_instance ready (fun p inside => evaluate_premise modes (premises p inside))
      have entry : (program scope fuel names templates).entry ⟨opened, Γ, candidate.concl.1, candidate.concl.2.1⟩
          (.inr template) (body scope fuel names ⟨opened, Γ, candidate.concl.1, candidate.concl.2.1⟩ template) :=
        ⟨grounded, member, same, rfl⟩
      exact ⟨_, .enter entry run⟩

private theorem evaluate_premise (modes : CompleteModes scope fuel names templates)
    {opened : List Nat} {Γ : Context} {p : Prem}
    (derivation : SPremDerivable (ScopedCalls.checkedInstance scope fuel templates) Γ p) :
    PreparedPremise scope fuel names templates opened Γ p :=
  match p, derivation with
  | .req _, .req step => evaluate_derivation modes step
  | .withAssump family assumption child, .withAssump step =>
      evaluate_premise modes (opened := opened) (Γ := (family, assumption) :: Γ) (p := child) step
  | .reset families child, .reset step =>
      evaluate_premise modes (opened := opened) (Γ := resetFams families Γ) (p := child) step
  | .empty _, .empty holds => holds
  | .all body, .all avoid steps =>
      ⟨avoid, fun x hx => evaluate_premise modes (opened := x :: opened) (p := body x) (steps x hx)⟩

end

def Returns (scope : HOScope) (fuel names : Nat) (templates : List Rule) (q : Request) (output : Term) :
    Prop :=
  ∃ log, Walk (program scope fuel names templates) ⟨.call q, []⟩ log ⟨.returned output, []⟩

theorem returns_iff_scoped {q : Request} {output : Term} (modes : CompleteModes scope fuel names templates)
    (grounded : groundRequest names q = true) :
    Returns scope fuel names templates q output ↔
      ScopedCalls.Returns (ScopedCalls.checkedInstance scope fuel templates) q.call output := by
  constructor
  · rintro ⟨_, walk⟩
    exact returns_scoped walk
  · intro returned
    have derivation := ScopedCalls.returns_iff_derives.mp returned
    obtain ⟨_, run⟩ := evaluate_derivation modes (opened := q.opened) derivation grounded
    exact ⟨_, run.walk _ []⟩

/-! An instance can use its final output to solve a premise input. The
caller has to learn that input before it can make the premise call. -/

private def seed : Term := .app "a" []
private def ok : Term := .app "yes" []
private def early : Rule := ⟨[.req (1, .loc 0, ok)], (3, seed, .loc 0)⟩
private def closed : Rule := ⟨[.req (1, seed, ok)], (3, seed, seed)⟩
private def ambient : Context := [(5, 1, seed, ok)]

example : ScopedCalls.Returns (ScopedCalls.checkedInstance HOScope.flat 20 [early]) (ambient, 3, seed) seed ∧
    ¬ Returns HOScope.flat 20 0 [early] (root (ambient, 3, seed)) seed := by
  constructor
  · refine ScopedCalls.returns_iff_derives.mpr (SDerivable.rule (r := closed) ?_ ?_)
    · exact ⟨early, by simp, _, [(.vLocal 0, seed)], rfl, rfl, rfl,
        by simp [ScopedCalls.ruleScopesAgree, early, closed, ScopedCalls.scopesAgree]⟩
    · intro p inside
      change p ∈ [ScopedPrem.req (1, seed, ok)] at inside
      simp only [List.mem_singleton] at inside
      subst p
      exact .req (.assumption (f := 5) List.mem_cons_self)
  · rintro ⟨_, ran⟩
    have evaluated := (walk_iff _).mp ran
    cases evaluated with
    | enter chosen run =>
      rename_i choice _ _
      cases choice with
      | inl assumption =>
          obtain ⟨family, value⟩ := assumption
          obtain ⟨_, found, _⟩ := chosen
          simp [ambient, root] at found
      | inr template =>
          obtain ⟨_, member, _, rfl⟩ := chosen
          simp only [List.mem_singleton] at member
          subst template
          change Evaluation _ (.run .refuse) _ _ at run
          cases run

private def staged : Rule :=
  ⟨[.req (1, seed, .loc 0), .req (1, .loc 0, seed)], (3, seed, .loc 0)⟩
private def received : Rule :=
  ⟨[.req (1, seed, ok), .req (1, ok, seed)], (3, seed, ok)⟩
private def available : Context := [(5, 1, seed, ok), (5, 1, ok, seed)]

example : Returns HOScope.flat 30 0 [staged] (root (available, 3, seed)) ok := by
  have ready : ReadyInstance HOScope.flat 30 0 [] available staged received := by
    refine ⟨[(.vLocal 0, ok)], ?_, rfl, rfl, ?_⟩
    · refine .next (before := []) (newEq := [(seed, seed), (.loc 0, ok)]) rfl ?_ rfl ?_
      · exact .reply (p := .req (1, seed, .loc 0)) (q := root (available, 1, seed))
          (expected := .loc 0) (reply := ok) rfl rfl rfl
      · refine .next (before := [(.vLocal 0, ok)]) (newEq := [(.loc 0, ok), (seed, seed)]) rfl ?_ rfl ?_
        · exact .reply (p := .req (1, ok, seed)) (q := root (available, 1, ok))
            (expected := seed) (reply := seed) rfl rfl rfl
        · exact .done rfl
    · exact ⟨staged, by simp, _, [(.vLocal 0, ok)], rfl, rfl, rfl, by simp
        [ScopedCalls.ruleScopesAgree, staged, received, ScopedCalls.scopesAgree]⟩
  have premises : ∀ p ∈ received.prems, PreparedPremise HOScope.flat 30 0 [staged] [] available p := by
    intro p member
    simp only [received, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · intro _
      have entry : (program HOScope.flat 30 0 [staged]).entry (root (available, 1, seed))
          (.inl (5, ok)) (.yield ok) := ⟨rfl, List.mem_cons_self, rfl⟩
      exact ⟨_, .enter entry (.yield _)⟩
    · intro _
      have entry : (program HOScope.flat 30 0 [staged]).entry (root (available, 1, ok))
          (.inl (5, seed)) (.yield seed) := ⟨rfl, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      exact ⟨_, .enter entry (.yield _)⟩
  obtain ⟨_, executed⟩ := evaluate_instance ready premises
  have entry : (program HOScope.flat 30 0 [staged]).entry (root (available, 3, seed)) (.inr staged)
      (body HOScope.flat 30 0 (root (available, 3, seed)) staged) := ⟨rfl, by simp, rfl, rfl⟩
  exact ⟨_, (Evaluation.enter entry executed).walk _ []⟩

private def eigen (x : Nat) : Prem :=
  .withAssump 5 (1, .name x, .name x) (.req (1, .name x, .name x))

private def quantified : Rule := ⟨[.all eigen], (3, seed, ok)⟩

example : Returns HOScope.flat 20 0 [quantified] (root ([], 3, seed)) ok := by
  have ready : ReadyInstance HOScope.flat 20 0 [] [] quantified quantified := by
    refine ⟨[], ?_, rfl, rfl, ?_⟩
    · refine .next (before := []) (newEq := []) rfl ?_ rfl (.done rfl)
      refine .fresh (ack := .app "arguments" []) (branch := fun x =>
        .reply ⟨[x], [(5, 1, .name x, .name x)], 1, .name x⟩ (.name x)) rfl ?_
      refine ⟨[], fun x _ => ?_⟩
      simp [ReadyPort, groundRequest, groundAt]
    · refine ⟨quantified, by simp, _, [], rfl, rfl, rfl, ?_⟩
      simp [ScopedCalls.ruleScopesAgree, quantified, ScopedCalls.scopesAgree]
  obtain ⟨_, run⟩ := evaluate_instance ready (fun p member => by
    change p ∈ [ScopedPrem.all eigen] at member
    simp only [List.mem_singleton] at member
    subst p
    refine ⟨[], fun x _ grounded => ?_⟩
    have entry : (program HOScope.flat 20 0 [quantified]).entry
        ⟨[x], [(5, 1, .name x, .name x)], 1, .name x⟩
        (.inl (5, .name x)) (.yield (.name x)) := ⟨grounded, List.mem_cons_self, rfl⟩
    exact ⟨_, .enter entry (.yield _)⟩)
  have enter : (program HOScope.flat 20 0 [quantified]).entry (root ([], 3, seed)) (.inr quantified)
      (body HOScope.flat 20 0 (root ([], 3, seed)) quantified) := ⟨rfl, by simp, rfl, rfl⟩
  exact ⟨_, (Evaluation.enter enter run).walk _ []⟩

example : groundAt 0 [1, 3] 0 (.name 2) = false := rfl

#print axioms returns_iff_scoped

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.ProductiveScopedCalls
