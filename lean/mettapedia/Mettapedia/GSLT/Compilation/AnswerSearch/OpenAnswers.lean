module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Calls
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingConstraintReadout
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingDecides

/-!
# Open answers of positive recursive queries

A free unknown stands for one value throughout its scope. A branch
can constrain it by ordinary term unification and pass the refined
environment through arbitrarily many calls. The logical meaning uses
one model, independently of the unifier. All observations of an answer
are read together.

`Shape` checks the clause constructors and the positions of calls.
Its call identifiers already include any required freshening. It
provides no license for treating an unknown function symbol as an
ordinary callable, for testing unbound variables by host equality,
or for moving a cut across an existential.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.OpenAnswers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open Unifying (Idempotent unify)
open EagerDFS
open UnifyingConstraintPresentation (presentation successful_models_iff unifyTerms_refutes_model)
open Hosting.Premises.CallReturn (Answers)

abbrev Env := Destination.Environment
abbrev Reading (Q : Type) := Env → (Q → Prop) → Prop
abbrev Branch (Q : Type) := Subst → Clause (Q × Subst) Subst

def Satisfies (σ : Env) (b : Subst) := Destination.Solves σ (presentation b)

variable {Q : Type}

/-- The exhaustion case is unreachable for these input substitutions,
as shown by `unify_decides` in the completeness proof below. -/
def constrain (l r : Atom) (k : Branch Q) : Branch Q := fun b =>
  match unify b l r with
  | .ok b' => k b'
  | .clash | .exhausted => .fail

inductive Shape : Branch Q → Reading Q → Prop where
  | accept : Shape (fun b => .give b) (fun _ _ => True)
  | empty : Shape (fun _ => .fail) (fun _ _ => False)
  | choice {a b : Branch Q} {A B : Reading Q} :
      Shape a A → Shape b B → Shape (fun s => .alt (a s) (b s)) (fun σ M => A σ M ∨ B σ M)
  | equation (l r : Atom) {a : Branch Q} {A : Reading Q} :
      Shape a A → Shape (constrain l r a) (fun σ M =>
        Destination.read σ l = Destination.read σ r ∧ A σ M)
  | invoke (q : Q) {k : Branch Q} {K : Reading Q} :
      Shape k K → Shape (fun b => .use (q,b) k) (fun σ M => M q ∧ K σ M)

variable {b : Subst} {σ : Env} {a : Branch Q} {A : Reading Q}
    {ρ : Answers (Q × Subst) Subst} {M : Q → Prop}

theorem Shape.positive (ok : Shape a A) (b : Subst) : Positive (a b) := by
  induction ok generalizing b with
  | accept => exact .give
  | empty => exact .fail
  | choice _ _ l r => exact .alt (l b) (r b)
  | equation _ _ _ next =>
    unfold constrain
    split
    · exact next _
    · exact .fail
    · exact .fail
  | invoke _ _ next => exact .use next

theorem Shape.sound (ok : Shape a A)
    (calls : ∀ q z u, Idempotent z → ρ (q,z) u →
      Idempotent u ∧ (Satisfies σ u → Satisfies σ z ∧ M q))
    {u : Subst} (valid : Idempotent b) (result : holds ρ (a b) u) :
    Idempotent u ∧ (Satisfies σ u → Satisfies σ b ∧ A σ M) := by
  induction ok generalizing b u with
  | accept =>
    obtain rfl : b = u := result
    exact ⟨valid,fun old => ⟨old,trivial⟩⟩
  | empty => cases result
  | choice _ _ left right =>
    rcases result with l|r
    · obtain ⟨good,h⟩ := left valid l
      exact ⟨good,fun sat => (h sat).imp_right Or.inl⟩
    · obtain ⟨good,h⟩ := right valid r
      exact ⟨good,fun sat => (h sat).imp_right Or.inr⟩
  | equation l r _ next =>
    unfold constrain at result
    cases un : unify b l r with
    | clash | exhausted => rw [un] at result;cases result
    | ok z =>
      rw [un] at result
      have validZ := (Unifying.unifyTerms_sound _ b z l r valid un).1
      obtain ⟨good,h⟩ := next validZ result
      refine ⟨good,fun sat => ?_⟩
      obtain ⟨before,rest⟩ := h sat
      obtain ⟨old,equal⟩ := (successful_models_iff _ b z l r valid un σ).mp before
      exact ⟨old,equal,rest⟩
  | invoke q _ next =>
    obtain ⟨z,called,rest⟩ := result
    obtain ⟨validZ,call⟩ := calls q b z valid called
    obtain ⟨good,h⟩ := next validZ rest
    refine ⟨good,fun sat => ?_⟩
    obtain ⟨before,tail⟩ := h sat
    exact ⟨(call before).1,(call before).2,tail⟩

theorem Shape.complete (ok : Shape a A)
    (calls : ∀ q, M q → ∀ z, Idempotent z → Satisfies σ z →
      ∃ u, ρ (q,z) u ∧ Idempotent u ∧ Satisfies σ u)
    (valid : Idempotent b) (sat : Satisfies σ b) (trueAt : A σ M) :
    ∃ u, holds ρ (a b) u ∧ Idempotent u ∧ Satisfies σ u := by
  induction ok generalizing b with
  | accept => exact ⟨b,rfl,valid,sat⟩
  | empty => cases trueAt
  | choice _ _ left right =>
    rcases trueAt with l|r
    · obtain ⟨z,res,info⟩ := left valid sat l
      exact ⟨z,Or.inl res,info⟩
    · obtain ⟨z,res,info⟩ := right valid sat r
      exact ⟨z,Or.inr res,info⟩
  | equation l r _ next =>
    unfold constrain
    cases un : unify b l r with
    | exhausted => exact (Unifying.unify_decides b l r valid un).elim
    | clash => exact (unifyTerms_refutes_model _ b l r valid un σ sat trueAt.1).elim
    | ok z =>
      have validZ := (Unifying.unifyTerms_sound _ b z l r valid un).1
      have model := (successful_models_iff _ b z l r valid un σ).mpr ⟨sat,trueAt.1⟩
      exact next validZ model trueAt.2
  | invoke q _ next =>
    obtain ⟨z,hit,validZ,model⟩ := calls q trueAt.1 b valid sat
    obtain ⟨u,tail,good⟩ := next validZ model trueAt.2
    exact ⟨u,⟨z,hit,tail⟩,good⟩

/-- An authored positive system specifies entailment by closure of
relations in each model. It has no notion of unification or search. -/
def Proves (F : Q → Reading Q) (σ : Env) (q : Q) : Prop :=
  ∀ M : Q → Prop, (∀ i, F i σ M → M i) → M q

variable {F : Q → Reading Q} {D : Definition (Q × Subst) Subst}

def Checked (D : Definition (Q × Subst) Subst) (F : Q → Reading Q) : Prop :=
  ∀ q, Shape (fun b => D (q,b)) (F q)

theorem Checked.positive (ok : Checked D F) : ∀ i, Positive (D i) :=
  fun i => (ok i.1).positive i.2

theorem Checked.sound (ok : Checked D F) (σ : Env) (M : Q → Prop)
    (closed : ∀ i, F i σ M → M i) :
    supported D ≤ (fun i z => Idempotent i.2 →
      Idempotent z ∧ (Satisfies σ z → Satisfies σ i.2 ∧ M i.1)) := by
  apply supported_le
  rintro ⟨i,s⟩ z h valid
  obtain ⟨good,proof⟩ := (ok i).sound (σ := σ) (M := M)
    (ρ := fun j u => Idempotent j.2 →
      Idempotent u ∧ (Satisfies σ u → Satisfies σ j.2 ∧ M j.1))
    (fun _ _ _ admissible proof => proof admissible) valid h
  exact ⟨good,fun sat => (proof sat).imp_right (closed i)⟩

theorem Checked.complete (ok : Checked D F) {q : Q} (h : Proves F σ q)
    (valid : Idempotent b) (sat : Satisfies σ b) :
    ∃ z, supported D (q,b) z ∧ Idempotent z ∧ Satisfies σ z := by
  let M := fun i => ∀ s, Idempotent s → Satisfies σ s →
    ∃ z, supported D (i,s) z ∧ Idempotent z ∧ Satisfies σ z
  have closed : ∀ i, F i σ M → M i := by
    intro i rule s good solved
    obtain ⟨z,branch,validZ,preserves⟩ :=
      (ok i).complete (M := M) (ρ := supported D) (fun _ call => call) good solved rule
    exact ⟨z,realizes D (D (i,s)) z branch,validZ,preserves⟩
  exact h M closed b valid sat

variable {o : Order} {q : Q} {answers : Multiset Subst}

/-- The claim is per model, so later constraints on previously open
variables use precisely the same witnesses as the earlier premises. -/
theorem models (ok : Checked D F) (valid : Idempotent b)
    (done : (compile D).Returns o (q,b) answers) (σ : Env) :
    Satisfies σ b ∧ Proves F σ q ↔ ∃ z ∈ answers, Satisfies σ z := by
  constructor
  · rintro ⟨sat,h⟩
    obtain ⟨z,trace,_,solved⟩ := ok.complete h valid sat
    exact ⟨z,(answers_iff ok.positive done z).mpr trace,solved⟩
  · rintro ⟨z,inAnswers,solved⟩
    have trace : supported D (q,b) z := (answers_iff ok.positive done z).mp inAnswers
    have reads (M : Q → Prop) (closed : ∀ i, F i σ M → M i) :
        Satisfies σ b ∧ M q :=
      (ok.sound σ M closed _ _ trace valid).2 solved
    exact ⟨(reads (fun _ => True) (fun _ _ => trivial)).1,fun M h => (reads M h).2⟩

theorem answer_valid (ok : Checked D F) (valid : Idempotent b)
    (done : (compile D).Returns o (q,b) answers) {z : Subst} (hit : z ∈ answers) :
    Idempotent z := by
  have trace : supported D (q,b) z := (answers_iff ok.positive done z).mp hit
  exact (ok.sound (UnifyingConstraintPresentation.environment b)
    (fun _ => True) (fun _ _ => trivial) _ _ trace valid).1

open UnifyingConstraintPresentation (environment read_environment absorbs_of_solves
  environment_models_presentation encode_read)

theorem read_after (σ τ : Env) (a : Atom) :
    Destination.read (Mettapedia.Logic.LP.Subst.comp τ σ) a =
      Destination.read τ (Destination.read σ a) := by
  rw [Destination.read,Destination.read,encode_read,Mettapedia.Logic.LP.Subst.applyTerm_comp]

theorem Satisfies.after (holds : Satisfies σ b) (τ : Env) :
    Satisfies (Mettapedia.Logic.LP.Subst.comp τ σ) b := by
  intro pair h
  rw [read_after,read_after,holds pair h]

/-- Every residual occurrence represents the entire joint tuple,
including repeated variables in different positions. -/
def InstanceOf (terms values : List Atom) : Prop :=
  ∃ σ : Env, terms.map (Destination.read σ) = values

theorem instances (valid : Idempotent b) (terms values : List Atom) :
    InstanceOf (terms.map (Unifying.resolve b)) values ↔
      values ∈ Destination.solutionTuples (presentation b) terms := by
  constructor
  · rintro ⟨τ,rfl⟩
    have solved : Satisfies (environment b) b := environment_models_presentation b valid
    refine ⟨_,solved.after τ,?_⟩
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    rw [read_after,read_environment]
    rfl
  · rintro ⟨σ,solved,rfl⟩
    refine ⟨σ,?_⟩
    rw [List.map_map]
    exact List.map_congr_left (fun x _ => absorbs_of_solves σ b solved x)

/-- A finite symbolic answer bag can describe infinitely many joint
tuples. This is coverage. Counting applications of a continuation
uses the symbolic occurrences, not the cardinality of this set. -/
theorem covers (ok : Checked D F) (valid : Idempotent b)
    (done : (compile D).Returns o (q,b) answers) (terms values : List Atom) :
    (∃ σ, Satisfies σ b ∧ Proves F σ q ∧ terms.map (Destination.read σ) = values) ↔
      ∃ z ∈ answers, InstanceOf (terms.map (Unifying.resolve z)) values := by
  constructor
  · rintro ⟨σ,solved,holds,tuple⟩
    obtain ⟨z,member,satisfied⟩ := (models ok valid done σ).mp ⟨solved,holds⟩
    exact ⟨z,member,(instances (answer_valid ok valid done member) ..).mpr ⟨σ,satisfied,tuple⟩⟩
  · rintro ⟨z,member,reads⟩
    obtain ⟨σ,satisfied,tuple⟩ := (instances (answer_valid ok valid done member) ..).mp reads
    obtain ⟨initial,proof⟩ := (models ok valid done σ).mpr ⟨z,member,satisfied⟩
    exact ⟨σ,initial,proof,tuple⟩

/-- At the public entry, all unknowns outside the observation tuple
are existential. A single realization of the call constrains all of
them together. -/
theorem existential (ok : Checked D F) (done : (compile D).Returns o (q,[]) answers)
    (terms values : List Atom) :
    (∃ σ, Proves F σ q ∧ terms.map (Destination.read σ) = values) ↔
      ∃ z ∈ answers, InstanceOf (terms.map (Unifying.resolve z)) values := by
  have valid : Idempotent [] := by intro n t look;cases look
  have free : ∀ σ, Satisfies σ [] := by intro σ p h;cases h
  simpa only [free,true_and] using covers ok valid done terms values

end Mettapedia.GSLT.Compilation.AnswerSearch.OpenAnswers
