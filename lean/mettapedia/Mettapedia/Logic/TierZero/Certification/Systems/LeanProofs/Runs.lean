module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Questions

/-!
# Every question has a run to its end

The clauses ask their own questions about the parts of a term. For every term, typable or not, a run answers all of them
(`run_exists`), and what it leaves is known in advance (`answerAt`): an expression over the operations with which the
clauses answer (`performing`) and over the formers and constants that the term mentions, which asks nothing more
(`Run`, `Over`). So the clauses only say what to compute, and whether a term has a type is found by the operations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.RuleBinding (occurrenceAssignment)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute substitute_comp substituteList_eq_map)
open Mettapedia.OSLF.MeTTaIL.GeneralScopedMatch (fires placed_eq)
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst allNoExplicitSubst liftBVars)
open Mettapedia.OSLF.Framework.FiniteModels
open Lean4Lean
open ProofLanguage
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalSearch

/-! ## Each clause answers its question at any operands -/

theorem clauses_fire : definition.rewrites.all (fun clause => clause.premises.isEmpty &&
    fires clause (declaration clause)) = true := by decide +kernel

/-- **A clause answers its question**, whatever expressions its operands are. -/
theorem clause_answers {clause : RewriteRule} (member : clause ∈ definition.rewrites) (operands : String → Pattern) :
    Rewrites definition (questionTerm clause operands) (answerTerm clause operands) := by
  have shape := List.all_eq_true.mp clauses_fire clause member
  simp only [Bool.and_eq_true, List.isEmpty_iff] at shape
  refine .here member shape.1 (answers_instance
    (ambient := (clause.left.freeFvarNames.map fun name => (operands name).looseBVarRange).sum) shape.2
    fun name inside => (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr ?_)
  exact Nat.le_add_left_of_le (List.le_sum_of_mem (List.mem_map_of_mem inside))

/-- An operand of a clause that stands below binders of the answer. -/
def below (depth : ℕ) (operand : Pattern) : Pattern := substitute (occurrenceAssignment 0 depth []) operand

/-- The body of a binder at the variable that the answer introduces for it, which stands below one more binder. -/
def atLocal (body : Pattern) : Pattern := substitute (occurrenceAssignment 1 2 [.apply "Local" [.bvar 0]]) body

section Steps

/-! What one step of a run does, for each clause. -/

theorem variable_step (x : Pattern) :
    Rewrites definition (.apply "derive" [.apply "Local" [x]]) (.apply "Type" [.apply "LocalType" [x]]) :=
  clause_answers (List.getElem_mem (n := 0) (by decide)) fun _ => x

theorem universe_step (u : Pattern) :
    Rewrites definition (.apply "derive" [.apply "lean:sort" [u]])
      (.apply "Type" [.apply "lean:sort" [.apply "lean:succ" [u]]]) :=
  clause_answers (List.getElem_mem (n := 1) (by decide)) fun _ => u

theorem constant_step (c ls : Pattern) :
    Rewrites definition (.apply "derive" [.apply "lean:const" [c, ls]])
      (.apply "Type" [.apply "AtLevels" [.apply "TypeScheme" [c], ls]]) :=
  clause_answers (List.getElem_mem (n := 2) (by decide)) fun | "c" => c | _ => ls

theorem application_step (f x : Pattern) :
    Rewrites definition (.apply "derive" [.apply "lean:app" [f, x]])
      (.apply "AsPi" [.apply "derive" [f], .lambda (some "a") (.lambda (some "b")
        (.apply "Check" [.apply "derive" [below 2 x], .bvar 1,
          .apply "Type" [.apply "Instantiate" [.bvar 0, below 2 x]]]))]) :=
  clause_answers (List.getElem_mem (n := 3) (by decide)) fun | "f" => f | _ => x

theorem abstraction_step (a b : Pattern) :
    Rewrites definition (.apply "derive" [.apply "lean:lam" [a, .lambda none b]])
      (.apply "AsSort" [.apply "derive" [a], .lambda (some "u") (.apply "Under" [below 1 a,
        .lambda (some "x") (.apply "derive" [atLocal b]),
        .lambda (some "c") (.apply "Type" [.apply "lean:pi" [below 2 a,
          .lambda (some "x") (.apply "Instantiate" [.bvar 1, .bvar 0])]])])]) :=
  clause_answers (List.getElem_mem (n := 4) (by decide)) fun | "a" => a | _ => b

theorem product_step (a b : Pattern) :
    Rewrites definition (.apply "derive" [.apply "lean:pi" [a, .lambda none b]])
      (.apply "AsSort" [.apply "derive" [a], .lambda (some "u") (.apply "UnderSort" [below 1 a,
        .lambda (some "x") (.apply "derive" [atLocal b]),
        .lambda (some "v") (.apply "Type" [.apply "lean:sort" [.apply "lean:imax" [.bvar 1, .bvar 0]]])])]) :=
  clause_answers (List.getElem_mem (n := 5) (by decide)) fun | "a" => a | _ => b

end Steps

/-! ## Expressions under the binders of the answers -/

/-- The expression for a term whose free variables are at other places outside: `write` is the one in which each is at
its own. -/
def writeAt (places : ℕ → ℕ) (e : VExpr) : Pattern :=
  substitute (fun index => .apply "Local" [.bvar (places index)]) (Candidates.term e)

theorem writeAt_id (e : VExpr) : writeAt id e = write e := rfl

/-- The places in the body of a binder of the term: the new variable is the innermost one, and the answer has one
more binder around it. -/
def inside (places : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | index + 1 => 2 + places index

theorem below_writeAt (depth : ℕ) (places : ℕ → ℕ) (e : VExpr) :
    below depth (writeAt places e) = writeAt (fun index => depth + places index) e := by
  rw [below, writeAt, substitute_comp]
  rfl

theorem atLocal_body (places : ℕ → ℕ) (e : VExpr) :
    atLocal (substitute (ContextSubstitution.lift 1 fun index => .apply "Local" [.bvar (places index)])
      (Candidates.term e)) = writeAt (inside places) e := by
  rw [atLocal, writeAt, substitute_comp]
  congr 1
  funext index
  cases index with
  | zero => rfl
  | succ index =>
    simp [ContextSubstitution.lift, inside, liftBVars, substitute, occurrenceAssignment]

theorem substitute_universe (σ : ContextSubstitution.Assignment) (u : VLevel) :
    substitute σ (Candidates.universeTerm u) = Candidates.universeTerm u := by
  induction u <;> simp_all [Candidates.universeTerm, LeanHypothetical.ap, substitute]

theorem substitute_name (σ : ContextSubstitution.Assignment) (c : Name) :
    substitute σ (Candidates.name c) = Candidates.name c := by
  induction c <;> simp_all [Candidates.name, LeanHypothetical.ap, substitute]

/-! ## The run for a term -/

/-- **The answer for a term**: the expression that a run of the clauses leaves for the question about it. The clauses
decide it from the form of the term alone, before anything is computed. -/
def answerAt : (ℕ → ℕ) → VExpr → Pattern
  | places, .bvar index => .apply "Type" [.apply "LocalType" [.bvar (places index)]]
  | _, .sort u => .apply "Type" [.apply "lean:sort" [.apply "lean:succ" [Candidates.universeTerm u]]]
  | _, .const c us => .apply "Type" [.apply "AtLevels" [.apply "TypeScheme" [Candidates.name c],
      .collection .vec (us.map Candidates.universeTerm) none]]
  | places, .app f x => .apply "AsPi" [answerAt places f, .lambda (some "a") (.lambda (some "b")
      (.apply "Check" [answerAt (fun index => 2 + places index) x, .bvar 1,
        .apply "Type" [.apply "Instantiate" [.bvar 0, writeAt (fun index => 2 + places index) x]]]))]
  | places, .lam A b => .apply "AsSort" [answerAt places A, .lambda (some "u")
      (.apply "Under" [writeAt (fun index => 1 + places index) A, .lambda (some "x") (answerAt (inside places) b),
        .lambda (some "c") (.apply "Type" [.apply "lean:pi" [writeAt (fun index => 2 + places index) A,
          .lambda (some "x") (.apply "Instantiate" [.bvar 1, .bvar 0])]])])]
  | places, .forallE A b => .apply "AsSort" [answerAt places A, .lambda (some "u")
      (.apply "UnderSort" [writeAt (fun index => 1 + places index) A, .lambda (some "x") (answerAt (inside places) b),
        .lambda (some "v") (.apply "Type" [.apply "lean:sort" [.apply "lean:imax" [.bvar 1, .bvar 0]]])])]

section Answered

/-- A run inside an argument. -/
theorem inArgument (name : String) (before after : List Pattern) {part part' : Pattern}
    (run : Relation.ReflTransGen (Rewrites definition) part part') :
    Relation.ReflTransGen (Rewrites definition) (.apply name (before ++ part :: after))
      (.apply name (before ++ part' :: after)) :=
  run.lift (fun part => Pattern.apply name (before ++ part :: after)) fun _ _ step => .argument name before after step

/-- A run under a binder. -/
theorem underBinder (name : Option String) {body body' : Pattern}
    (run : Relation.ReflTransGen (Rewrites definition) body body') :
    Relation.ReflTransGen (Rewrites definition) (.lambda name body) (.lambda name body') :=
  run.lift (Pattern.lambda name) fun _ _ step => .under name step

/-- **The clauses answer the question about every term.** -/
theorem answered (places : ℕ → ℕ) (e : VExpr) :
    Relation.ReflTransGen (Rewrites definition) (.apply "derive" [writeAt places e]) (answerAt places e) := by
  induction e generalizing places with
  | bvar index => exact .single (variable_step _)
  | sort u =>
    have written : writeAt places (.sort u) = .apply "lean:sort" [Candidates.universeTerm u] :=
      congrArg (fun u => Pattern.apply "lean:sort" [u]) (substitute_universe _ u)
    rw [written]
    exact .single (universe_step _)
  | const c us =>
    have written : writeAt places (.const c us) =
        .apply "lean:const" [Candidates.name c, .collection .vec (us.map Candidates.universeTerm) none] := by
      simp [writeAt, Candidates.term, LeanHypothetical.ap, substitute, substitute_name, Function.comp_def,
        substitute_universe]
    rw [written]
    exact .single (constant_step _ _)
  | app f x ih ih' =>
    refine .head (application_step (writeAt places f) (writeAt places x)) ?_
    rw [below_writeAt]
    exact (inArgument "AsPi" [] _ (ih places)).trans
      (inArgument "AsPi" [answerAt places f] [] (underBinder _ (underBinder _ (inArgument "Check" [] _ (ih' _)))))
  | lam A b ih ih' =>
    refine .head (abstraction_step (writeAt places A) _) ?_
    rw [below_writeAt, below_writeAt, atLocal_body]
    exact (inArgument "AsSort" [] _ (ih places)).trans (inArgument "AsSort" [answerAt places A] []
      (underBinder _ (inArgument "Under" [_] [_] (underBinder _ (ih' _)))))
  | forallE A b ih ih' =>
    refine .head (product_step (writeAt places A) _) ?_
    rw [below_writeAt, atLocal_body]
    exact (inArgument "AsSort" [] _ (ih places)).trans (inArgument "AsSort" [answerAt places A] []
      (underBinder _ (inArgument "UnderSort" [_] [_] (underBinder _ (ih' _)))))

end Answered

/-! ## What a run leaves -/

/-- What a runtime performs: the formers of levels and terms that the answers write, and the operations with which the
definition answers. The question `derive` is not among them. -/
def performing : List String :=
  ["lean:succ", "lean:imax", "lean:sort", "lean:pi", "Local", "Type", "LocalType", "TypeScheme", "AtLevels",
    "Instantiate", "AsSort", "AsPi", "Check", "Under", "UnderSort"]

mutual
/-- Whether an expression still contains a question: `derive` of an expression. (The text `derive` in the name of a
constant is none.) -/
def asks : Pattern → Bool
  | .bvar _ | .fvar _ => false
  | .apply name arguments => (name == "derive" && arguments.length == 1) || asksList arguments
  | .lambda _ body => asks body
  | .multiLambda _ _ body => asks body
  | .subst body replacement => asks body || asks replacement
  | .collection _ elements _ => asksList elements

def asksList : List Pattern → Bool
  | [] => false
  | pattern :: patterns => asks pattern || asksList patterns
end

/-- An expression over the operations `names` that asks nothing, with every substitution carried out. -/
structure Over (names : List String) (pattern : Pattern) : Prop where
  plain : noExplicitSubst pattern = true
  quiet : asks pattern = false
  performed : ∀ name ∈ ProofLanguage.operations pattern, name ∈ names

/-- **A run of the clauses to its end**: what is left is an expression over the operations `names` that asks nothing
more. -/
structure Run (names : List String) (asked answer : Pattern) : Prop where
  steps : Relation.ReflTransGen (Rewrites definition) asked answer
  left : Over names answer

section Left

variable {names : List String}

theorem over_list {patterns : List Pattern} : (allNoExplicitSubst patterns = true ∧ asksList patterns = false ∧
    ∀ name ∈ operationsList patterns, name ∈ names) ↔ ∀ p ∈ patterns, Over names p := by
  induction patterns with
  | nil => simp [allNoExplicitSubst, asksList, operationsList]
  | cons p ps ih =>
    simp only [allNoExplicitSubst, asksList, operationsList, Bool.and_eq_true, Bool.or_eq_false_iff, List.mem_append,
      List.forall_mem_cons, ← ih]
    exact ⟨fun ⟨⟨one, more⟩, ⟨quiet, quiets⟩, inside⟩ => ⟨⟨one, quiet, fun name member => inside name (.inl member)⟩,
        more, quiets, fun name member => inside name (.inr member)⟩,
      fun ⟨one, more, quiets, inside⟩ => ⟨⟨one.plain, more⟩, ⟨one.quiet, quiets⟩, fun name member =>
        member.elim (one.performed name) (inside name)⟩⟩

theorem over_apply {name : String} {arguments : List Pattern} : Over names (.apply name arguments) ↔
    (name ∈ names ∧ (name == "derive" && arguments.length == 1) = false) ∧ ∀ p ∈ arguments, Over names p := by
  rw [← over_list]
  constructor
  · rintro ⟨plain, quiet, inside⟩
    simp only [asks, Bool.or_eq_false_iff] at quiet
    exact ⟨⟨inside _ List.mem_cons_self, quiet.1⟩, plain, quiet.2, fun _ member =>
      inside _ (List.mem_cons_of_mem _ member)⟩
  · rintro ⟨⟨here, quiet⟩, plain, quiets, inside⟩
    exact ⟨plain, by simp only [asks, quiet, quiets, Bool.or_self], List.forall_mem_cons.mpr ⟨here, inside⟩⟩

theorem over_collection {kind : CollType} {elements : List Pattern} {rest : Option String} :
    Over names (.collection kind elements rest) ↔ ∀ p ∈ elements, Over names p := by
  rw [← over_list]
  exact ⟨fun ⟨plain, quiet, inside⟩ => ⟨plain, quiet, inside⟩, fun ⟨plain, quiet, inside⟩ => ⟨plain, quiet, inside⟩⟩

theorem over_lambda {binder : Option String} {body : Pattern} :
    Over names (.lambda binder body) ↔ Over names body :=
  ⟨fun ⟨plain, quiet, inside⟩ => ⟨plain, quiet, inside⟩, fun ⟨plain, quiet, inside⟩ => ⟨plain, quiet, inside⟩⟩

theorem over_bvar (index : ℕ) : Over names (.bvar index) := ⟨rfl, rfl, by simp [ProofLanguage.operations]⟩

/-- The expression for a term is over the formers and constants that it mentions. -/
theorem over_term (e : VExpr) :
    Over names (Candidates.term e) ↔ ∀ name ∈ ProofLanguage.operations (Candidates.term e), name ∈ names := by
  have universe_ : ∀ u : VLevel, noExplicitSubst (Candidates.universeTerm u) = true ∧
      asks (Candidates.universeTerm u) = false := fun u => by
    induction u <;>
      simp_all [Candidates.universeTerm, LeanHypothetical.ap, noExplicitSubst, allNoExplicitSubst, asks, asksList]
  have name_ : ∀ c : Name, noExplicitSubst (Candidates.name c) = true ∧ asks (Candidates.name c) = false := fun c => by
    induction c <;>
      simp_all [Candidates.name, LeanHypothetical.ap, noExplicitSubst, allNoExplicitSubst, asks, asksList]
  have levels : ∀ us : List VLevel, allNoExplicitSubst (us.map Candidates.universeTerm) = true ∧
      asksList (us.map Candidates.universeTerm) = false := fun us => by
    induction us <;> simp_all [allNoExplicitSubst, asksList]
  have whole : noExplicitSubst (Candidates.term e) = true ∧ asks (Candidates.term e) = false := by
    induction e <;>
      simp_all [Candidates.term, LeanHypothetical.ap, noExplicitSubst, allNoExplicitSubst, asks, asksList]
  exact ⟨fun left => left.performed, fun inside => ⟨whole.1, whole.2, inside⟩⟩

/-- Writing the free variables of a term as positions adds the operation `Local` only. -/
theorem over_substitute (performs : "Local" ∈ names) (e : VExpr) : ∀ {σ : ContextSubstitution.Assignment},
    (∀ index, ∃ place, σ index = .bvar place ∨ σ index = .apply "Local" [.bvar place]) →
    Over names (Candidates.term e) → Over names (substitute σ (Candidates.term e)) := by
  induction e with
  | bvar index =>
    intro σ images _
    obtain ⟨place, same | same⟩ := images index
    · exact (show substitute σ (.bvar index) = _ from same) ▸ over_bvar place
    · exact (show substitute σ (.bvar index) = _ from same) ▸
        over_apply.mpr ⟨⟨performs, rfl⟩, by simpa using over_bvar place⟩
  | sort u =>
    intro σ _ mentions
    simpa [Candidates.term, LeanHypothetical.ap, substitute, substitute_universe] using mentions
  | const c us =>
    intro σ _ mentions
    simpa [Candidates.term, LeanHypothetical.ap, substitute, substitute_name, Function.comp_def,
      substitute_universe] using mentions
  | app f x ih ih' =>
    intro σ images mentions
    simp only [Candidates.term, LeanHypothetical.ap, over_apply, List.forall_mem_cons] at mentions
    simp only [Candidates.term, LeanHypothetical.ap, substitute, substituteList_eq_map, List.map_cons, List.map_nil,
      over_apply, List.forall_mem_cons]
    exact ⟨mentions.1, ih images mentions.2.1, ih' images mentions.2.2.1, List.forall_mem_nil _⟩
  | lam A b ih ih' | forallE A b ih ih' =>
    intro σ images mentions
    simp only [Candidates.term, LeanHypothetical.ap, over_apply, List.forall_mem_cons, over_lambda] at mentions
    simp only [Candidates.term, LeanHypothetical.ap, substitute, substituteList_eq_map, List.map_cons, List.map_nil,
      over_apply, List.forall_mem_cons, over_lambda]
    refine ⟨mentions.1, ih images mentions.2.1, ih' (fun index => ?_) mentions.2.2.1, List.forall_mem_nil _⟩
    cases index with
    | zero => exact ⟨0, .inl rfl⟩
    | succ index =>
      obtain ⟨place, same | same⟩ := images index
      · exact ⟨place + 1, .inl (by simp [ContextSubstitution.lift, same, liftBVars])⟩
      · exact ⟨place + 1, .inr (by simp [ContextSubstitution.lift, same, liftBVars])⟩

theorem over_writeAt (performs : "Local" ∈ names) (places : ℕ → ℕ) {e : VExpr}
    (mentions : Over names (Candidates.term e)) : Over names (writeAt places e) :=
  over_substitute performs e (fun index => ⟨places index, .inr rfl⟩) mentions

/-- **A run leaves no question**: the answer for a term is over the operations with which the clauses answer, and over
the formers and constants that the term mentions. -/
theorem over_answerAt (performs : ∀ name ∈ performing, name ∈ names) (e : VExpr) : ∀ (places : ℕ → ℕ),
    Over names (Candidates.term e) → Over names (answerAt places e) := by
  have places_ : "Local" ∈ names := performs _ (by decide)
  simp only [performing, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at performs
  induction e with
  | bvar index =>
    intro places _
    simp [answerAt, over_apply, over_bvar, performs]
  | sort u =>
    intro places mentions
    simp only [Candidates.term, LeanHypothetical.ap, over_apply, List.forall_mem_cons] at mentions
    simp [answerAt, over_apply, performs, mentions]
  | const c us =>
    intro places mentions
    simp only [Candidates.term, LeanHypothetical.ap, over_apply, List.forall_mem_cons] at mentions
    simp [answerAt, over_apply, performs, mentions.2.1, mentions.2.2.1]
  | app f x ih ih' =>
    intro places mentions
    simp only [Candidates.term, LeanHypothetical.ap, over_apply, List.forall_mem_cons] at mentions
    simp [answerAt, over_apply, over_lambda, over_bvar, performs, ih _ mentions.2.1, ih' _ mentions.2.2.1,
      over_writeAt places_ _ mentions.2.2.1]
  | lam A b ih ih' | forallE A b ih ih' =>
    intro places mentions
    simp only [Candidates.term, LeanHypothetical.ap, over_apply, List.forall_mem_cons, over_lambda] at mentions
    simp [answerAt, over_apply, over_lambda, over_bvar, performs, ih _ mentions.2.1, ih' _ mentions.2.2.1,
      over_writeAt places_ _ mentions.2.1]

end Left

/-- **Every question has a run to its end.** What it leaves is over the operations with which the clauses answer, and
over the formers and constants that the term mentions. -/
theorem run_answerAt (e : VExpr) :
    Run (performing ++ ProofLanguage.operations (Candidates.term e)) (ask e) (answerAt id e) where
  steps := answered id e
  left := over_answerAt (fun _ => List.mem_append_left _) e id
    ((over_term e).mpr fun _ => List.mem_append_right _)

theorem run_exists (e : VExpr) :
    ∃ answer, Run (performing ++ ProofLanguage.operations (Candidates.term e)) (ask e) answer :=
  ⟨_, run_answerAt e⟩

end Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs
