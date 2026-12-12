module

public import Mettapedia.GSLT.Compilation.ProgramText

/-!
# A library of clauses, as rules of a program text

A clause answers a question to a relation by asking other questions in turn. As text it is a chain of rules that read and
make atoms (the demand transformation): the question starts the chain, each question of the clause is asked and its answer
read, and the last rule gives the answer. An atom for each stage of the chain keeps the values of the variables known so
far.

For any program that contains the rules of some clauses (`Clause.rules`):

* **what they answer is right** (`rules_keep`), when each clause is right (`Sound`): the atoms of the library stay within
  `Kept`, which the rest of the program may assume when it reads an answer;
* **what can be answered is answered** (`answered`): a question that a clause matches gets the answer of the clause, as soon
  as the questions it asks get theirs.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.Publication (form)

/-! ## Variables -/

mutual
/-- The variables of an atom, in the order of their occurrences. -/
def unknowns : Atom → List String
  | .var x => [x]
  | .expression xs => unknownsAll xs
  | _ => []

/-- The variables of some atoms. -/
def unknownsAll : List Atom → List String
  | [] => []
  | x :: xs => unknowns x ++ unknownsAll xs
end

theorem substitute_expression (value : String → Atom) (xs : List Atom) :
    substitute value (.expression xs) = .expression (xs.map (substitute value)) := by
  rw [substitute]
  simp

mutual
/-- An atom depends on the values of its variables only. -/
theorem substitute_agree {first second : String → Atom} : ∀ a : Atom, (∀ x ∈ unknowns a, first x = second x) →
    substitute first a = substitute second a
  | .var x, agree => by simpa using agree x (by simp [unknowns])
  | .symbol _, _ => by simp
  | .grounded _, _ => by simp [substitute]
  | .expression xs, agree => by
      rw [substitute_expression, substitute_expression, substituteAll_agree xs fun x inside => agree x (by simpa [unknowns])]

theorem substituteAll_agree {first second : String → Atom} : ∀ xs : List Atom, (∀ x ∈ unknownsAll xs, first x = second x) →
    xs.map (substitute first) = xs.map (substitute second)
  | [], _ => rfl
  | x :: xs, agree => by
      rw [List.map_cons, List.map_cons, substitute_agree x fun y inside => agree y (by simp [unknownsAll, inside]),
        substituteAll_agree xs fun y inside => agree y (by simp [unknownsAll, inside])]
end

/-! ## Clauses -/

/-- A question to a relation. -/
def ask (relation : String) (input : Atom) : Atom := form "demand" [.symbol relation, input]

/-- An answer of a relation. -/
def reply (relation : String) (input output : Atom) : Atom := form "answer" [.symbol relation, input, output]

/-- A question of a clause, and its answer. -/
structure Goal where
  /-- The relation. -/
  relation : String
  /-- The question. -/
  input : Atom
  /-- The answer. -/
  output : Atom
  deriving DecidableEq

/-- **A clause**: the question it answers, the questions it asks in turn, and its answer. -/
structure Clause where
  /-- The name of its stages. -/
  name : String
  /-- The relation. -/
  relation : String
  /-- The question. -/
  input : Atom
  /-- The questions it asks. -/
  goals : List Goal
  /-- The answer. -/
  output : Atom
  deriving DecidableEq

namespace Clause

/-- The variables known after some of the questions are answered. -/
def known (c : Clause) (answered : ℕ) : List String :=
  (unknowns c.input ++ unknownsAll ((c.goals.take answered).map Goal.output)).eraseDups

/-- The name of a stage. -/
def stageName (c : Clause) (answered : ℕ) : String := c.name ++ "/" ++ toString answered

/-- The atom of a stage. -/
def stage (c : Clause) (answered : ℕ) : Atom := form (c.stageName answered) ((c.known answered).map .var)

/-- The rules of one question: it is asked, and its answer is read. -/
def goalRules (c : Clause) (g : Goal) (answered : ℕ) : List Rule :=
  [⟨[c.stage answered], [], [ask g.relation g.input]⟩,
    ⟨[c.stage answered, reply g.relation g.input g.output], [], [c.stage (answered + 1)]⟩]

/-- **The rules of a clause.** -/
def rules (c : Clause) : List Rule :=
  ⟨[ask c.relation c.input], [], [c.stage 0]⟩ ::
    ⟨[c.stage c.goals.length], [], [reply c.relation c.input c.output]⟩ ::
      c.goals.zipIdx.flatMap fun g => c.goalRules g.1 g.2

end Clause

/-! ## Clauses that can be told apart -/

/-- **The stages of some clauses have names of their own**, and a clause asks only what it knows by then. -/
structure Readable (clauses : List Clause) : Prop where
  /-- No stage is called like a question or an answer. -/
  apart : ∀ c ∈ clauses, ∀ i ≤ c.goals.length, c.stageName i ≠ "demand" ∧ c.stageName i ≠ "answer"
  /-- No two stages have one name. -/
  unique : ∀ c ∈ clauses, ∀ i ≤ c.goals.length, ∀ d ∈ clauses, ∀ j ≤ d.goals.length, c.stageName i = d.stageName j →
    c = d ∧ i = j
  /-- A question of a clause uses variables that are known. -/
  moded : ∀ c ∈ clauses, ∀ i (inside : i < c.goals.length), ∀ x ∈ unknowns c.goals[i].input, x ∈ c.known i

/-- Forms that are equal have one head. -/
theorem form_head {first second : String} {xs ys : List Atom} (same : form first xs = form second ys) :
    first = second := by
  simp only [form, Atom.expression.injEq, List.cons.injEq, Atom.symbol.injEq] at same
  exact same.1

theorem substitute_stage (value : String → Atom) (c : Clause) (i : ℕ) :
    substitute value (c.stage i) = form (c.stageName i) ((c.known i).map value) := by
  rw [Clause.stage, EvaluationLocalWords.Frames.substitute_form, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => by simp

theorem substitute_ask (value : String → Atom) (relation : String) (input : Atom) :
    substitute value (ask relation input) = ask relation (substitute value input) := by
  simp [ask]

theorem substitute_reply (value : String → Atom) (relation : String) (input output : Atom) :
    substitute value (reply relation input output) = reply relation (substitute value input) (substitute value output) := by
  simp [reply]

theorem unknownsAll_mem {xs : List Atom} {a : Atom} (inside : a ∈ xs) {x : String} (member : x ∈ unknowns a) :
    x ∈ unknownsAll xs := by
  induction xs with
  | nil => cases inside
  | cons b xs ih =>
    rcases List.mem_cons.mp inside with rfl | later
    · simp [unknownsAll, member]
    · simp [unknownsAll, ih later]

namespace Clause

theorem known_input (c : Clause) (i : ℕ) {x : String} (member : x ∈ unknowns c.input) : x ∈ c.known i := by
  simp [known, List.mem_eraseDups, member]

theorem known_output (c : Clause) {i : ℕ} {g : Goal} (inside : g ∈ c.goals.take i) {x : String}
    (member : x ∈ unknowns g.output) : x ∈ c.known i := by
  simp only [known, List.mem_eraseDups, List.mem_append]
  exact .inr (unknownsAll_mem (List.mem_map_of_mem inside) member)

theorem known_mono (c : Clause) {i j : ℕ} (le : i ≤ j) {x : String} (member : x ∈ c.known i) : x ∈ c.known j := by
  simp only [known, List.mem_eraseDups, List.mem_append] at member ⊢
  refine member.imp id fun later => ?_
  have grows : ∀ {xs ys : List Goal}, (∀ g ∈ xs, g ∈ ys) → x ∈ unknownsAll (xs.map Goal.output) →
      x ∈ unknownsAll (ys.map Goal.output) := by
    intro xs ys within
    induction xs with
    | nil => simp [unknownsAll]
    | cons g xs ih =>
      simp only [List.map_cons, unknownsAll, List.mem_append]
      rintro (here | rest)
      · exact unknownsAll_mem (List.mem_map_of_mem (within g (by simp))) here
      · exact ih (fun h inside => within h (by simp [inside])) rest
  exact grows (fun g inside => List.take_subset_take_left c.goals le inside) later

end Clause

/-! ## What they answer is right -/

section Right

variable (Fits : String → Atom → Prop) (Right : String → Atom → Atom → Prop)

/-- **A clause is right**: on a question that fits, the questions it asks fit, once those before are answered rightly, and
its answer is right when theirs are. -/
structure Sound (c : Clause) : Prop where
  /-- Its questions fit. -/
  asks : ∀ value : String → Atom, Fits c.relation (substitute value c.input) → ∀ i (inside : i < c.goals.length),
    (∀ j (earlier : j < i), Right c.goals[j].relation (substitute value c.goals[j].input) (substitute value c.goals[j].output)) →
      Fits c.goals[i].relation (substitute value c.goals[i].input)
  /-- Its answer is right. -/
  answers : ∀ value : String → Atom, Fits c.relation (substitute value c.input) →
    (∀ g ∈ c.goals, Right g.relation (substitute value g.input) (substitute value g.output)) →
      Right c.relation (substitute value c.input) (substitute value c.output)

/-- **The atoms of a library**: questions that fit, right answers, and stages whose answers so far are right. -/
inductive Kept (clauses : List Clause) : Atom → Prop
  /-- A question that fits. -/
  | ask {relation : String} {input : Atom} : Fits relation input → Kept clauses (ask relation input)
  /-- A right answer. -/
  | reply {relation : String} {input output : Atom} : Right relation input output →
      Kept clauses (reply relation input output)
  /-- A stage whose answers so far are right. -/
  | stage {c : Clause} {answered : ℕ} (value : String → Atom) : c ∈ clauses → answered ≤ c.goals.length →
      Fits c.relation (substitute value c.input) →
      (∀ g ∈ c.goals.take answered, Right g.relation (substitute value g.input) (substitute value g.output)) →
      Kept clauses (substitute value (c.stage answered))

variable {Fits Right} {clauses : List Clause}

/-- What a stage says, under the values it keeps. -/
theorem stage_right (readable : Readable clauses) {c : Clause} (member : c ∈ clauses) {i : ℕ} (bound : i ≤ c.goals.length)
    {value : String → Atom} (kept : Kept Fits Right clauses (substitute value (c.stage i))) :
    Fits c.relation (substitute value c.input) ∧
      ∀ g ∈ c.goals.take i, Right g.relation (substitute value g.input) (substitute value g.output) := by
  rw [substitute_stage] at kept
  generalize whole : form (c.stageName i) ((c.known i).map value) = a at kept
  cases kept with
  | ask _ => exact absurd (form_head whole) (readable.apart c member i bound).1
  | reply _ => exact absurd (form_head whole) (readable.apart c member i bound).2
  | @stage d j other inside within fits right =>
    rw [substitute_stage] at whole
    simp only [form, Atom.expression.injEq, List.cons.injEq, Atom.symbol.injEq] at whole
    obtain ⟨rfl, rfl⟩ := readable.unique c member i bound d inside j within whole.1
    have agree : ∀ x ∈ c.known i, value x = other x := List.map_inj_left.mp whole.2
    refine ⟨?_, fun g goal => ?_⟩
    · rw [substitute_agree c.input fun x occurs => agree x (c.known_input i occurs)]
      exact fits
    · obtain ⟨k, small, rfl⟩ := List.getElem_of_mem goal
      rw [List.length_take] at small
      have before : k < c.goals.length := by omega
      rw [List.getElem_take] at goal ⊢
      rw [substitute_agree c.goals[k].input fun x occurs => agree x
          (c.known_mono (show k ≤ i by omega) (readable.moded c member k before x occurs)),
        substitute_agree c.goals[k].output fun x occurs => agree x (c.known_output goal occurs)]
      exact right _ goal

theorem ask_fits (readable : Readable clauses) {relation : String} {input : Atom}
    (kept : Kept Fits Right clauses (ask relation input)) : Fits relation input := by
  generalize whole : ask relation input = a at kept
  cases kept with
  | ask fits =>
    simp only [ask, form, Atom.expression.injEq, List.cons.injEq, Atom.symbol.injEq, and_true, true_and] at whole
    obtain ⟨rfl, rfl⟩ := whole
    exact fits
  | reply _ => simp [ask, reply, form] at whole
  | @stage d j other inside within _ _ =>
    rw [substitute_stage] at whole
    exact absurd (form_head whole.symm) (readable.apart d inside j within).1

theorem reply_right (readable : Readable clauses) {relation : String} {input output : Atom}
    (kept : Kept Fits Right clauses (reply relation input output)) : Right relation input output := by
  generalize whole : reply relation input output = a at kept
  cases kept with
  | ask _ => simp [ask, reply, form] at whole
  | reply right =>
    simp only [reply, form, Atom.expression.injEq, List.cons.injEq, Atom.symbol.injEq, and_true, true_and] at whole
    obtain ⟨rfl, rfl, rfl⟩ := whole
    exact right
  | @stage d j other inside within _ _ =>
    rw [substitute_stage] at whole
    exact absurd (form_head whole.symm) (readable.apart d inside j within).2

/-- **The rules of right clauses keep the atoms of the library right.** -/
theorem rules_keep (readable : Readable clauses) (sound : ∀ c ∈ clauses, Sound Fits Right c) {c : Clause}
    (member : c ∈ clauses) {r : Rule} (rule : r ∈ c.rules) (value : String → Atom)
    (reads : ∀ a ∈ r.reads, Kept Fits Right clauses (substitute value a)) :
    ∀ a ∈ r.makes, Kept Fits Right clauses (substitute value a) := by
  intro a made
  simp only [Clause.rules, List.mem_cons, List.mem_flatMap, Prod.exists] at rule
  rcases rule with rfl | rfl | ⟨g, i, listed, rule⟩
  · obtain rfl := List.mem_singleton.mp made
    have asked := reads _ (List.mem_singleton_self _)
    rw [substitute_ask] at asked
    exact .stage value member (Nat.zero_le _) (ask_fits readable asked) (by simp)
  · obtain rfl := List.mem_singleton.mp made
    obtain ⟨fits, right⟩ := stage_right readable member le_rfl (reads _ (List.mem_singleton_self _))
    rw [List.take_length] at right
    rw [substitute_reply]
    exact .reply ((sound c member).answers value fits right)
  · have inside : i < c.goals.length := (List.mem_zipIdx' listed).1
    obtain rfl : g = c.goals[i] := (List.mem_zipIdx' listed).2
    have bound : i ≤ c.goals.length := inside.le
    simp only [Clause.goalRules, List.mem_cons, List.not_mem_nil, or_false] at rule
    rcases rule with rfl | rfl
    · obtain rfl := List.mem_singleton.mp made
      obtain ⟨fits, right⟩ := stage_right readable member bound (reads _ (List.mem_singleton_self _))
      rw [substitute_ask]
      refine .ask ((sound c member).asks value fits i inside fun j earlier => right _ ?_)
      exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
    · obtain rfl := List.mem_singleton.mp made
      obtain ⟨fits, right⟩ := stage_right readable member bound (reads _ (by simp))
      have answered := reads (reply c.goals[i].relation c.goals[i].input c.goals[i].output) (by simp)
      rw [substitute_reply] at answered
      refine .stage value member inside fits fun g goal => ?_
      rw [List.take_succ_eq_append_getElem inside, List.mem_append, List.mem_singleton] at goal
      rcases goal with before | rfl
      · exact right g before
      · exact reply_right readable answered

end Right

/-! ## What can be answered is answered -/

/-- **A question that a clause matches is answered**, as soon as the questions the clause asks are. -/
theorem answered {rules : List Rule} {start : Finset Atom} {c : Clause} (installed : ∀ r ∈ c.rules, r ∈ rules)
    (value : String → Atom) (asked : ask c.relation (substitute value c.input) ∈ store rules start)
    (goals : ∀ g ∈ c.goals, ask g.relation (substitute value g.input) ∈ store rules start →
      reply g.relation (substitute value g.input) (substitute value g.output) ∈ store rules start) :
    reply c.relation (substitute value c.input) (substitute value c.output) ∈ store rules start := by
  have fire : ∀ {r : Rule}, r ∈ c.rules → r.checks = [] → (∀ a ∈ r.reads, substitute value a ∈ store rules start) →
      ∀ a ∈ r.makes, substitute value a ∈ store rules start := fun inside plain reads =>
    store_fires (installed _ inside) value (by simp [plain]) reads
  have stages : ∀ i ≤ c.goals.length, substitute value (c.stage i) ∈ store rules start := by
    intro i
    induction i with
    | zero =>
      intro _
      refine fire (r := ⟨[ask c.relation c.input], [], [c.stage 0]⟩) (by simp [Clause.rules]) rfl ?_ _ (by simp)
      simpa [substitute_ask] using asked
    | succ i ih =>
      intro bound
      have inside : i < c.goals.length := bound
      have here := ih inside.le
      have listed : (c.goals[i], i) ∈ c.goals.zipIdx := by simp [List.mem_zipIdx_iff_getElem?, inside]
      have rulesOf : ∀ r ∈ c.goalRules c.goals[i] i, r ∈ c.rules := fun r member => by
        simp only [Clause.rules, List.mem_cons, List.mem_flatMap, Prod.exists]
        exact .inr (.inr ⟨_, _, listed, member⟩)
      have question := fire (rulesOf ⟨[c.stage i], [], [ask c.goals[i].relation c.goals[i].input]⟩ (by simp [Clause.goalRules]))
        rfl (by simpa using here) _ (List.mem_singleton_self _)
      rw [substitute_ask] at question
      have answer := goals c.goals[i] (List.getElem_mem inside) question
      refine fire (rulesOf ⟨[c.stage i, reply c.goals[i].relation c.goals[i].input c.goals[i].output], [], [c.stage (i + 1)]⟩
        (by simp [Clause.goalRules])) rfl ?_ _ (List.mem_singleton_self _)
      simpa [substitute_reply] using ⟨here, answer⟩
  have last := fire (r := ⟨[c.stage c.goals.length], [], [reply c.relation c.input c.output]⟩) (by simp [Clause.rules]) rfl
    (by simpa using stages _ le_rfl) _ (List.mem_singleton_self _)
  rwa [substitute_reply] at last

end Mettapedia.GSLT.Compilation.ProgramText
