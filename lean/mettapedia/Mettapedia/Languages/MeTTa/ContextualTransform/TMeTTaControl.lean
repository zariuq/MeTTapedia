module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa

/-!
# Sequential binding and ordered cases

The reader assigns lexical sites to pattern variables. Each binding in a
sequence scopes over the rest. Case alternatives are siblings. A failed
pattern contributes no equations to the next arm. An undecided pattern
cannot be skipped. Empty is offered once, on exhaustion without a result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration

structure LetBinding where
  site : List Nat
  pattern : MData
  producer : SComp

def letStar (bindings : List LetBinding) (body : SComp) : SComp :=
  bindings.foldr (fun b rest => .let_ b.site b.pattern b.producer rest) body

/-- Concatenation preserves the lexical order of dependencies. -/
theorem letStar_append (xs ys : List LetBinding) (body : SComp) :
    letStar (xs ++ ys) body = letStar xs (letStar ys body) := by
  simp [letStar]

/-- Every producer is entered with just its own continuation. Its pattern
is opened by the existing `letBind` move when the producer returns. -/
theorem letStar_enter (p : Preset) (ops decls env path) (b : LetBinding)
    (bs : List LetBinding) (body : SComp) (program : SourceLanguage.Program mkeys [] () MTy)
    (supply world K fs ps) :
    Move numbers.discipline program supply world
      ⟨K, .eval (lower p ops decls env path (letStar (b :: bs) body)), fs, ps⟩ world
      {⟨K, .eval (lower p ops decls env (path ++ [0]) b.producer),
        .bindTo b.site b.pattern (lower p ops decls env (path ++ [1]) (letStar bs body)) :: fs, ps⟩} :=
  .letStart ..

namespace Cases
variable {S : Signature} {κ : Keys S} {Γ : Ctx S} {s : S.Srt} {Ty : Type}

structure Arm (κ : Keys S) (Γ : Ctx S) (s : S.Srt) (Ty : Type) where
  site : κ.Site
  pattern : Data κ Γ s
  body : Comp κ Γ s Ty

variable (scope : Nat) (K : List (Constraint κ Γ s)) (value : Data κ Γ s)

def attempt (arm : Arm κ Γ s Ty) : Branch κ Γ s Ty :=
  let openNames := openAt κ arm.site scope
  ⟨K ++ [(instantiate openNames arm.pattern, value)], .eval (arm.body.inst openNames), [], []⟩

/-- The only observations needed from a solver. A pending decision keeps
the original caller and the untried suffix available. -/
inductive Decision (α : Type) where
  | miss
  | pending
  | hit (answer : α)
  deriving DecidableEq

variable {α β : Type}

def first (test : α → Decision β) : List α → Decision β
  | [] => .miss
  | arm :: rest => match test arm with
    | .miss => first test rest
    | other => other

theorem first_hit_iff (test : α → Decision β) (arms : List α) (b : β) :
    first test arms = .hit b ↔
      ∃ before arm after, arms = before ++ arm :: after ∧
        (∀ a ∈ before, test a = .miss) ∧ test arm = .hit b := by
  constructor
  · induction arms with
    | nil => simp [first]
    | cons a rest ih =>
      cases h : test a with
      | miss =>
        simp only [first, h]
        intro step
        obtain ⟨pre, arm, post, rfl, no, yes⟩ := ih step
        exact ⟨a :: pre, arm, post, rfl, by simpa [h] using no, yes⟩
      | pending => simp [first, h]
      | hit v =>
        simp only [first, h, Decision.hit.injEq]
        rintro rfl
        exact ⟨[], a, rest, rfl, by simp, h⟩
  · rintro ⟨pre, arm, post, rfl, no, yes⟩
    induction pre with
    | nil => simp [first, yes]
    | cons a pre ih =>
      rw [List.cons_append, first, no a (by simp)]
      exact ih (fun x hx => no x (List.mem_cons_of_mem _ hx))

/-- The search is sound even if its solver cannot decide every arm. -/
theorem selected (solve : List (Constraint κ Γ s) → Option Bool)
    (correct : ∀ k b, solve k = some b → (b = true ↔ Solvable k))
    (arms : List (Arm κ Γ s Ty)) (out : Branch κ Γ s Ty)
    (chosen : first (fun a =>
      let trial := attempt scope K value a
      match solve trial.store with
      | some true => .hit trial
      | some false => .miss
      | none => .pending) arms = .hit out) :
    ∃ before arm after, arms = before ++ arm :: after ∧
      (∀ a ∈ before, ¬ Solvable (attempt scope K value a).store) ∧
      out = attempt scope K value arm ∧ Solvable out.store := by
  obtain ⟨pre, arm, post, eq, no, yes⟩ := (first_hit_iff ..).mp chosen
  refine ⟨pre, arm, post, eq, ?_, ?_⟩
  · intro a ha live
    have rejected := no a ha
    cases h : solve (attempt scope K value a).store with
    | none => simp [h] at rejected
    | some b =>
      have hb := (correct _ _ h).mpr live
      simp [h, hb] at rejected
  · cases h : solve (attempt scope K value arm).store with
    | none => simp [h] at yes
    | some b =>
      cases b <;> simp [h] at yes
      subst out
      exact ⟨rfl, (correct _ _ h).mp rfl⟩

/-- Each yield is delivered even with unfinished siblings. The empty
alternative depends on input exhaustion, independently of arm success. -/
def inputs (empty : α) (finished : Bool) (answers : List α) : List α :=
  if finished && answers.isEmpty then [empty] else answers

theorem pending_inputs (empty : α) (answers : List α) :
    inputs empty false answers = answers := by simp [inputs]

theorem nonempty_inputs (empty a : α) (finished : Bool) (rest : List α) :
    inputs empty finished (a :: rest) = a :: rest := by simp [inputs]

theorem only_empty_when_exhausted (empty : α) (finished : Bool) :
    inputs empty finished [] = [empty] ↔ finished = true := by cases finished <;> simp [inputs]

open AnswerCollection

/-- Only exhausted work with an empty answer journal can cause the
special offer. Even a failed body cannot change that journal. -/
theorem offer_empty_iff {D : Discipline S Γ s} (state : State κ Γ s D)
    (valid : state.Valid) :
    (∃ bag, reify state valid = some bag ∧ bag.rows = 0) ↔
      state.current.branches = 0 ∧ state.reverseAnswers = [] := by
  by_cases done : state.current.branches = 0
  · simp [reify, done]
  · have active : state.current.branches.card ≠ 0 := fun h => done (Multiset.card_eq_zero.mp h)
    simp [reify, active, done]

end Cases

namespace Collection

open AnswerCollection
variable {S : Signature} {κ : Keys S} {Γ : Ctx S} {s : S.Srt} {D : Discipline S Γ s}

/-- Reuse an answer in a caller that already knows its shared equations.
All stored observations of the answer, including unresolved output names,
are still interpreted with the caller's knowledge. -/
theorem project_answers (bag : AnswerSpace κ Γ s D) (world : World κ Γ s)
    (caller : Branch κ Γ s D.Ty)
    (known : ∀ b ∈ bag.rows, ∀ e ∈ b.store, EntailsEq caller.store e.1 e.2) :
    (bag.reflect world caller).answers (D := D) =
      (Config.answers (D := D) ⟨world, bag.rows.map (fun b =>
        { resume (D := D) caller b with store := caller.store })⟩) := by
  classical
  have models (b) (member : b ∈ bag.rows) :=
    (captured_information_erasure_iff (D := D) caller b).mpr
      (fun _ _ point h e he => known b member e he _ point h)
  let projected := fun b => { resume (D := D) caller b with store := caller.store }
  have eligible (b) (member : b ∈ bag.rows) :
      ((resume (D := D) caller b).Finished (D := D) ∧
        Solvable (resume (D := D) caller b).store) ↔
      ((projected b).Finished (D := D) ∧ Solvable (projected b).store) :=
    and_congr Iff.rfl (exists_congr fun X => exists_congr fun arity => exists_congr fun point =>
      models b member X arity point)
  simp only [AnswerSpace.reflect, Config.answers, Multiset.filter_map, Multiset.map_map,
    Function.comp_def]
  apply Multiset.map_congr
  · apply Multiset.filter_congr
    exact eligible
  · intro b member
    have present := (Multiset.mem_filter.mp member).1
    ext ground
    exact exists_congr fun _ => and_congr Iff.rfl
      (exists_congr fun X => exists_congr fun arity => exists_congr fun point =>
        and_congr (models b present X arity point) Iff.rfl)

end Collection
end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa
