module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedRanges

/-!
# Declarative meaning of checked guarded rules

An instance uses one assignment for the head, every premise and the
conclusion. A negative premise asks whether the lower relation has
any answer to the supplied input. This reading mentions neither the
unifier nor the evaluator.

For a range-restricted module the executable matcher constructs
exactly those instances on ground inputs. The locally stratified
model is closed under the original schemata and least on ground
inputs with negative tests frozen. Every completed run of the
compiled equations has precisely that support.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Stratified.Schema

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst atomFreeVars)
open Mettapedia.Languages.MeTTa.PeTTa
open EagerDFS
open Unifying (Idempotent resolve unify)
open UnifyingConstraintPresentation (environment read_environment environment_models_presentation
  successful_models_iff unifyTerms_refutes_model absorbs_of_solves)
open OpenAnswers
open Hosting.Premises.CallReturn (Answers)

variable {H : Type} {A N : Answers (Query H) Atom} {σ : Env} {b : Subst}
    {names : List String} {a v : Atom}

def Grounded (A : Answers (Query H) Atom) :=
  ∀ q v, Ground q.2 → A q v → Ground v

def Body.holds (A N : Answers (Query H) Atom) (σ : Env) : Body H → Atom → Prop
  | .answer out, v => Destination.read σ out = v
  | .ask h i p next, v =>
    A (h,Destination.read σ i) (Destination.read σ p) ∧ next.holds A N σ v
  | .absent h i next, v =>
    (¬ ∃ y, N (h,Destination.read σ i) y) ∧ next.holds A N σ v

def consequence (rules : List (Rule H)) (A N : Answers (Query H) Atom) (q : Query H) (v : Atom) :=
  ∃ r ∈ rules, r.head = q.1 ∧ ∃ σ, Destination.read σ r.input = q.2 ∧ r.body.holds A N σ v

theorem Bound.agrees (bound : Bound b names) (available : covered names a = true)
    (sat : Satisfies σ b) : Destination.read σ a = resolve b a :=
  (absorbs_of_solves σ b sat a).symm.trans (read_ground σ _ (bound.ground available))

theorem unifies_iff (valid : Idempotent b) (sat : Satisfies σ b) (ground : Ground v) :
    Destination.read σ a = v ↔ ∃ z, unify b a v = .ok z ∧ Satisfies σ z := by
  constructor
  · intro h
    have equality : Destination.read σ a = Destination.read σ v :=
      h.trans (read_ground _ _ ground).symm
    cases un : unify b a v with
    | exhausted => exact (Unifying.unify_decides b a v valid un).elim
    | clash => exact (unifyTerms_refutes_model _ b a v valid un σ sat equality).elim
    | ok z => exact ⟨z,rfl,(successful_models_iff _ _ _ _ _ valid un σ).mpr ⟨sat,equality⟩⟩
  · rintro ⟨z,un,solved⟩
    exact ((successful_models_iff _ _ _ _ _ valid un σ).mp solved).2.trans (read_ground _ _ ground)

theorem Body.emit_iff {body : Body H} (safe : body.safe names = true)
    (valid : Idempotent b) (bound : Bound b names) (typed : Grounded A) :
    fires A N (body.emit b) v ↔ ∃ σ, Satisfies σ b ∧ body.holds A N σ v := by
  induction body generalizing b names with
  | answer out =>
    constructor
    · intro h
      exact ⟨environment b,environment_models_presentation _ valid,(read_environment _ _).trans h⟩
    · rintro ⟨σ,sat,h⟩
      exact (bound.agrees safe sat).symm.trans h
  | ask h arg pat next ih =>
    rw [Body.safe,Bool.and_eq_true] at safe
    rw [emit,fires]
    constructor
    · rintro ⟨x,yes,rest⟩
      have g := typed _ _ (bound.ground safe.1) yes
      cases un : unify b pat x with
      | exhausted => exact (Unifying.unify_decides b pat x valid un).elim
      | clash => rw [un] at rest; cases rest
      | ok z =>
        rw [un] at rest
        obtain ⟨valid',known⟩ := bound.extend valid g un
        obtain ⟨σ,solved,more⟩ := (ih safe.2 valid' known).mp rest
        have sat := ((successful_models_iff _ _ _ _ _ valid un σ).mp solved).1
        have hit := (unifies_iff valid sat g).mpr ⟨_,un,solved⟩
        refine ⟨σ,sat,?_,more⟩
        rwa [bound.agrees safe.1 sat,hit]
    · rintro ⟨σ,sat,yes,rest⟩
      rw [bound.agrees safe.1 sat] at yes
      have g := typed _ _ (bound.ground safe.1) yes
      obtain ⟨z,un,solved⟩ := (unifies_iff (a := pat) valid sat g).mp rfl
      obtain ⟨valid',known⟩ := bound.extend valid g un
      refine ⟨_,yes,?_⟩
      rw [un]
      exact (ih safe.2 valid' known).mpr ⟨σ,solved,rest⟩
  | absent h arg next ih =>
    rw [Body.safe,Bool.and_eq_true] at safe
    rw [emit,fires,ih safe.2 valid bound]
    constructor
    · rintro ⟨no,σ,sat,rest⟩
      refine ⟨σ,sat,?_,rest⟩
      rwa [bound.agrees safe.1 sat]
    · rintro ⟨σ,sat,no,rest⟩
      rw [bound.agrees safe.1 sat] at no
      exact ⟨no,σ,sat,rest⟩

private theorem alternatives (rows : List (Clause (Query H) Atom)) :
    fires A N (rows.foldr Clause.alt .fail) v ↔ ∃ c ∈ rows, fires A N c v := by
  induction rows with
  | nil => simp [fires]
  | cons c cs ih =>
    rw [List.foldr_cons,fires,ih]
    simp

variable [DecidableEq H] {rules : List (Rule H)} {q : Query H}

theorem instance_iff (ok : safe rules = true) (typed : Grounded A) (input : Ground q.2) :
    fires A N ((block rules).definition q) v ↔ consequence rules A N q v := by
  rw [Block.definition,alternatives]
  constructor
  · rintro ⟨c,mem,yes⟩
    obtain ⟨r,inRules,head,env,un,rfl⟩ := (row_iff _).mp mem
    obtain ⟨valid,bound⟩ := input_bound input un
    have ready : r.safe = true := List.all_eq_true.mp ok _ inRules
    obtain ⟨σ,sat,rest⟩ := (r.body.emit_iff ready valid bound typed).mp yes
    have sat0 : Satisfies σ [] := by intro pair h; cases h
    exact ⟨r,inRules,head,σ,(unifies_iff empty_valid sat0 input).mpr ⟨env,un,sat⟩,rest⟩
  · rintro ⟨r,inRules,head,σ,hit,rest⟩
    have sat0 : Satisfies σ [] := by intro pair h; cases h
    obtain ⟨env,un,sat⟩ := (unifies_iff empty_valid sat0 input).mp hit
    obtain ⟨valid,bound⟩ := input_bound input un
    have ready : r.safe = true := List.all_eq_true.mp ok _ inRules
    exact ⟨_,(row_iff _).mpr ⟨r,inRules,head,env,un,rfl⟩,
      (r.body.emit_iff ready valid bound typed).mpr ⟨σ,sat,rest⟩⟩

variable {rank : Query H → Nat}

theorem grounded (ok : safe rules = true) (order : Ranked (block rules).definition rank) :
    Grounded (model (block rules).definition rank) :=
  fun _ _ g h => (range_safe ok).result order g h

theorem model_iff (ok : safe rules = true) (order : Ranked (block rules).definition rank)
    (input : Ground q.2) :
    let M := model (block rules).definition rank
    M q v ↔ consequence rules M M q v :=
  (order.stable.fires_iff q v).trans (instance_iff ok (grounded ok order) input)

theorem compiled_iff (ok : safe rules = true) (order : Ranked (block rules).definition rank)
    (input : Ground q.2) {o : Order} {answers : Multiset Atom}
    (finished : (compile (block rules).definition).Returns o q answers) :
    let M := model (block rules).definition rank
    v ∈ answers ↔ consequence rules M M q v :=
  (order.compiled finished v).trans (model_iff ok order input)

omit [DecidableEq H] in
/-- Calling a rule at a ground input never requires the positive
interpretation to agree at an open input. -/
private theorem restrict_positive {c : Clause (Query H) Atom}
    (typed : Grounded A) (safe : Restricted (ports H) Ground c)
    (proof : fires (fun i a => Ground i.2 → A i a) N c v) :
    fires A N c v := by
  induction safe with
  | fail | give => exact proof
  | alt _ _ l r => exact Or.imp l r proof
  | use known _ k =>
    obtain ⟨x,yes,rest⟩ := proof
    exact ⟨x,yes known,k x (typed _ _ known (yes known)) rest⟩
  | absent _ _ body => exact ⟨proof.1,body proof.2⟩

/-- Leastness for the original schemata under the frozen interpretation
N. Only ground calls of a competing relation have to be closed. -/
theorem least (ok : safe rules = true) (typed : Grounded A)
    (closed : ∀ i a, Ground i.2 → consequence rules A N i a → A i a)
    (input : Ground q.2) : reduct (block rules).definition N q ≤ A q := by
  let B : Answers (Query H) Atom := fun i a => Ground i.2 → A i a
  have below : reduct (block rules).definition N ≤ B := by
    refine reduct_le ?_
    intro i a proof given
    apply closed _ _ given
    apply (instance_iff ok typed given).mp
    obtain ⟨c,mem,yes⟩ := (alternatives _).mp proof
    exact (alternatives _).mpr ⟨_,mem,restrict_positive typed ((range_safe ok) i given c mem) yes⟩
  exact fun a h => below _ _ h input

theorem stable_least (ok : safe rules = true)
    (order : Ranked (block rules).definition rank) (typed : Grounded A)
    (closed : ∀ i a, Ground i.2 →
      consequence rules A (model (block rules).definition rank) i a → A i a)
    (input : Ground q.2) : model (block rules).definition rank q ≤ A q := by
  have h := least ok typed closed input
  rw [← show model (block rules).definition rank =
    reduct (block rules).definition (model (block rules).definition rank) from order.stable] at h
  exact h

end Mettapedia.GSLT.Compilation.AnswerSearch.Stratified.Schema
