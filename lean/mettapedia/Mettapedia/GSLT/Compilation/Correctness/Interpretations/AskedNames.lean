module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.DeniedJudgments

/-!
# Which names the inferences of a module ask

A module can be tested for circles through `not` by the names that are written in it. The names are the declared
judgments, one more for all steps, paths and equations, and one for comparisons of terms as they are written (`a /= b`),
which ask nothing further. A name leads to another one if an inference or a rewrite for the first has a premise of the
second, if a provider answers the first by steps or equations, or if the first is `not:J` and the second `J`.

The compiled program has more inferences than are written: conversions around a step, congruence, positions below
constructors, providers, and claims in another spelling. `Program.asks_declared` shows that they lead to no other names.
So **the test of the written names is right**: if none of them leads back to itself through `not`, the module has
exactly one meaning (`Program.existsUnique_of_written`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open DependentJudgments
open Hosting.Premises
open Motion (Query observe)
open PathPremises (follows step)
open Motion.Consequences (calls)

variable {P : Program}

/-! ### The premises of a rule, one by one -/

private theorem calls_sequence (qs : List (Query P.root)) :
    calls P.root (PathPremises.sequence (T := DependentJudgments.Packet) qs) = some qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [PathPremises.sequence, calls, ih, Option.map_some]

private theorem calls_require {b : CallReturn.Body (Query P.root) Unit DependentJudgments.Packet} :
    ∀ {qs ps : List (Query P.root)},
    calls P.root (PathConversion.require b qs) = some ps → ∃ rest, calls P.root b = some rest ∧ ps = qs ++ rest
  | [], ps, seen => ⟨ps, seen, rfl⟩
  | q :: qs, ps, seen => by
      simp only [PathConversion.require, calls, Option.map_eq_some_iff] at seen
      obtain ⟨later, found, rfl⟩ := seen
      obtain ⟨rest, same, rfl⟩ := calls_require found
      exact ⟨rest, same, rfl⟩

private theorem calls_body {w : Motion.Tasks P.root.judgments} {h : Receipts w.checks} {ps : List (Query P.root)}
    (seen : calls P.root (Motion.body P.root w h) = some ps) : ps = w.children := by
  simp only [Motion.body, calls, calls_sequence] at seen
  split at seen
  · exact (Option.some.inj seen).symm
  · cases seen

/-! ### Steps and equations have no name of their own -/

private theorem name_of_step {q : Query P.root} {x y : Motion.Point P.root.judgments} (seen : observe q = .step x y) :
    P.name q = .movement := by
  obtain ⟨n, Γ, hs, g⟩ := q
  cases g <;> first | rfl | cases seen

private theorem name_of_equation {q : Query P.root} {x y : Motion.Point P.root.judgments}
    (seen : observe q = .equation x y) : P.name q = .movement := by
  obtain ⟨n, Γ, hs, g⟩ := q
  cases g <;> first | rfl | cases seen

private theorem name_of_path {q : Query P.root} {x y : Motion.Point P.root.judgments} (seen : observe q = .path x y) :
    P.name q = .movement := by
  obtain ⟨n, Γ, hs, g⟩ := q
  cases g <;> first | rfl | cases seen

private theorem step_seen {q : Query P.root} {x y : Motion.Point P.root.judgments} (seen :
    step observe q = some (x, y)) :
    observe q = .step x y := by
  unfold step at seen
  split at seen
  · cases seen
    assumption
  · cases seen

private theorem names_of_steps {y : Motion.Point P.root.judgments} : ∀ {qs : List (Query P.root)}
    {x : Motion.Point P.root.judgments}, follows observe x y qs = true → ∀ q ∈ qs, P.name q = .movement
  | [], _, _, _, mem => (List.not_mem_nil mem).elim
  | q :: qs, x, linked, r, mem => by
      rw [follows] at linked
      split at linked
      · cases linked
      · rename_i a next arrow
        rcases List.mem_cons.mp mem with rfl | mem
        · exact name_of_step (step_seen arrow)
        · exact names_of_steps (Bool.and_eq_true_iff.mp linked).2 r mem

private theorem names_of_equations {y : Motion.Point P.root.judgments} : ∀ {qs : List (Query P.root × Bool)}
    {x : Motion.Point P.root.judgments}, follows (PathConversion.directed observe) x y qs = true →
      ∀ q ∈ qs, P.name q.1 = .movement
  | [], _, _, _, mem => (List.not_mem_nil mem).elim
  | q :: qs, x, linked, r, mem => by
      rw [follows] at linked
      split at linked
      · cases linked
      · rename_i a next arrow
        rcases List.mem_cons.mp mem with rfl | mem
        · unfold step PathConversion.directed at arrow
          cases seen : observe r.1 with
          | equation => exact name_of_equation seen
          | _ => simp [seen] at arrow
        · exact names_of_equations (Bool.and_eq_true_iff.mp linked).2 r mem

/-! ### What is written -/

/-- An instance of a declaration for the first name has a premise of the second name. -/
def Declares (P : Program) (one other : Name P.root.judgments.length) : Prop :=
  ∃ (i : P.root.Index) (n : ℕ) (Γ : Context n) (hs : List (Call P.root.judgments n))
    (σ : Assignment (P.root.atIndex i).size n), P.name (Motion.applyAt (P.root.atIndex i) Γ hs σ).result = one ∧
      ∃ q ∈ (Motion.applyAt (P.root.atIndex i) Γ hs σ).obligations.children, P.name q = other

/-- The first name is a judgment that a provider answers. -/
def Provided (P : Program) (one : Name P.root.judgments.length) : Prop :=
  ∃ s ∈ P.services, ∃ j, one = .judgment j ∧ (P.root.judgments.get j).header.name = s.name

private theorem direct_names {q : Query P.root} {i : Motion.Citation P.root}
    {b : CallReturn.Body (Query P.root) Unit DependentJudgments.Packet} (core : (Motion.direct P.root).entry q i b)
    {ps : List (Query P.root)} (seen : calls P.root b = some ps) {r : Query P.root} (mem : r ∈ ps) :
    P.name r = P.name q ∨ P.Declares (P.name q) (P.name r) := by
  obtain ⟨allowed, rfl, h, rfl⟩ := core
  obtain rfl := calls_body seen
  cases i with
  | site i Γ hs σ => exact .inr ⟨i, _, Γ, hs, σ, rfl, r, mem, rfl⟩
  | assumption => exact (List.not_mem_nil mem).elim
  | structural => exact (List.not_mem_nil mem).elim
  | conversion Γ hs a x y chain =>
    obtain ⟨u, inside, rfl⟩ := List.mem_map.mp mem
    exact .inl (names_of_equations allowed u inside)

private theorem ordinary_names {q : Query P.root} {ps : List (Query P.root)} (used :
    Motion.Consequences.Use P.root q ps)
    {r : Query P.root} (mem : r ∈ ps) : P.name r = P.name q ∨ P.Declares (P.name q) (P.name r) := by
  obtain ⟨i, b, entered, seen⟩ := used
  cases entered with
  | source _ entry =>
    cases entry with
    | source core => exact direct_names core seen mem
    | @via u _ _ aligned entry =>
      obtain ⟨rest, below, rfl⟩ := calls_require seen
      unfold PathConversion.aligned at aligned
      split at aligned
      · rename_i x y s t start center
        obtain ⟨front, back⟩ := Bool.and_eq_true_iff.mp aligned
        rw [name_of_step (step_seen start)]
        rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨u, inside, rfl⟩ := List.mem_map.mp mem
          rcases List.mem_append.mp inside with inside | inside
          · exact .inl (names_of_equations front u inside)
          · exact .inl (names_of_equations back u inside)
        · have found := direct_names entry below mem
          rwa [name_of_step (step_seen center)] at found
      · cases aligned
  | @chain qs linked =>
    rw [calls_sequence] at seen
    obtain rfl := Option.some.inj seen
    unfold PathPremises.checks PathPremises.path at linked
    split at linked
    · rename_i x y path
      rw [name_of_path path]
      exact .inl (names_of_steps linked r mem)
    · cases linked

/-! ### The other inferences -/

private theorem under_names (k : ℕ) : ∀ {n : ℕ} {Γ : Context n} {hs : List (Call P.root.judgments n)}
    {x y : Motion.Endpoint n} {q : Query P.root}, under k Γ hs x y = some q → ∃ u v, q.goal = .step u v := by
  induction k with
  | zero =>
    intro n Γ hs x y q opened
    cases opened
    exact ⟨x, y, rfl⟩
  | succ k ih =>
    intro n Γ hs x y q opened
    rw [under] at opened
    split at opened
    · split at opened
      · exact ih opened
      · cases opened
    · cases opened

private theorem position_names {p : Port} {site : Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes.Site}
    {q r : Query P.root} (inside : p.child P.root site q = some r) : P.name q = .movement ∧ P.name r = .movement := by
  obtain ⟨n, Γ, hs, g⟩ := q
  cases g with
  | step x y =>
    refine ⟨rfl, ?_⟩
    simp only [Port.child, bind, pure, Option.bind_some, Option.bind_eq_some_iff] at inside
    obtain ⟨_, _, _, _, _, _, _, _, sub, opened, inside⟩ := inside
    obtain ⟨u, v, goal⟩ := under_names p.width opened
    simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at inside
    subst inside
    simp only [Program.name, goal]
  | equation t u v =>
    refine ⟨rfl, ?_⟩
    simp only [Port.child, bind, pure, Option.bind_some, Option.bind_eq_some_iff] at inside
    obtain ⟨_, _, _, _, _, _, _, _, sub, opened, inside⟩ := inside
    obtain ⟨u, v, goal⟩ := under_names p.width opened
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, goal, Option.bind_eq_some_iff,
      Option.some.injEq] at inside
    obtain ⟨_, _, rfl⟩ := inside
    rfl
  | _ => simp [Port.child] at inside

private theorem provider_names {s : Service} {q r : Query P.root} (inside : s.child P.root q = some r) :
    (∃ j, P.name q = .judgment j ∧ (P.root.judgments.get j).header.name = s.name) ∧ P.name r = .movement := by
  obtain ⟨n, Γ, hs, g⟩ := q
  cases g with
  | judgment c =>
    unfold Service.child at inside
    obtain ⟨_, named, inside⟩ := Option.bind_eq_some_iff.mp inside
    refine ⟨⟨c.index, rfl, by simpa [guard] using named⟩, ?_⟩
    split at inside
    · simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at inside
      obtain ⟨_, _, u, _, v, _, _, rfl, rfl⟩ := inside
      rfl
    · cases inside
    · cases inside
    · simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at inside
      obtain ⟨_, _, goal, asked, rfl⟩ := inside
      obtain ⟨_, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := (Service.observation_iff c _).mp asked <;> rfl
  | _ => simp [Service.child] at inside

private theorem answer_names {s : Service} {q : Query P.root} {i : ℕ} {ps : List (Query P.root)}
    (used : s.supports P.root q i ps) {r : Query P.root} (mem : r ∈ ps) :
    (∃ j, P.name q = .judgment j ∧ (P.root.judgments.get j).header.name = s.name) ∧ P.name r = .movement := by
  unfold Service.supports at used
  split at used
  · rename_i types rows c kind goal
    simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at used
    obtain ⟨⟨named, _⟩, row, _, _, rfl⟩ := used
    refine ⟨⟨c.index, by unfold name; rw [goal], named⟩, ?_⟩
    simp only [Service.conversions, List.mem_map] at mem
    obtain ⟨_, _, rfl⟩ := mem
    rfl
  · have none := (Bool.and_eq_true_iff.mp used).1
    rw [List.isEmpty_iff.mp none] at mem
    exact (List.not_mem_nil mem).elim

private theorem equationContext_name {q : Query P.root} {k : ℕ} {found : ℕ × Query P.root}
    (seen : equationContext P.root k q = some found) : P.name q = .movement := by
  obtain ⟨n, Γ, hs, g⟩ := q
  cases g <;> first | rfl | simp [equationContext] at seen

private theorem spelling_names {r q : P.Claim} (shown : Shows r q) : P.name r.val = P.name q.val := by
  obtain ⟨fuel, agrees⟩ := shown
  obtain ⟨⟨n, Γ, hs, g⟩, _⟩ := r
  obtain ⟨h, ks, pairs, made, _, written, _⟩ := Motion.Display.agrees_sound P.root agrees
  rw [← made]
  cases g <;> cases h <;> simp only [Motion.fields] at written <;> first
    | rfl
    | cases written
    | (split at written
       · rename_i same
         exact congrArg Name.judgment same
       · cases written)

/-- **The rules of the compiled program ask no other names than those that are written**: a premise has the name of what
is asked, or an instance of a declaration has a premise of its name, or a provider answers the judgment and the premise
is a step or an equation. -/
theorem asks_declared {x : P.Claim} {ps : List P.Claim} (rule : P.system.rule x ps) {y : P.Claim} (mem : y ∈ ps) :
    P.asked y = P.asked x ∨ P.Declares (P.asked x) (P.asked y) ∨ P.asked y = .movement ∧ P.Provided (P.asked x) := by
  rcases rule with ordinary | ⟨use, granted, rfl⟩
  · exact (ordinary_names ordinary (List.mem_map_of_mem mem)).imp id .inl
  · rcases use with ⟨k, center, before, inner, after⟩ | (law | ⟨i, j, answers⟩) | ⟨fuel | i, r⟩
    · have part := P.central granted
      have inside : P.name inner.val = .movement ∧
          (P.name center.val = .movement ∨ P.Provided (P.name center.val)) := by
        rcases k with j | j
        · obtain ⟨_, _, _, _, _, _, step⟩ := P.at_position part
          exact ⟨(position_names step).2, .inl (position_names step).1⟩
        · obtain ⟨s, found, step⟩ := Option.bind_eq_some_iff.mp part
          obtain ⟨⟨j, named, same⟩, other⟩ := provider_names step
          exact ⟨other, .inr ⟨s, List.mem_of_getElem? found, j, named, same⟩⟩
      have around := (Bool.and_eq_true_iff.mp granted).2
      split at around
      · rename_i empty
        obtain ⟨one, two⟩ := Bool.and_eq_true_iff.mp empty
        obtain rfl := List.isEmpty_iff.mp one
        obtain rfl := List.isEmpty_iff.mp two
        obtain rfl := of_decide_eq_true around
        obtain rfl := List.mem_singleton.mp mem
        rcases inside.2 with other | provided
        · exact .inl (inside.1.trans other.symm)
        · exact .inr (.inr ⟨inside.1, provided⟩)
      · unfold PathConversion.aligned at around
        split at around
        · rename_i x' y' s t start center'
          obtain ⟨front, back⟩ := Bool.and_eq_true_iff.mp around
          have own : P.asked x = .movement := name_of_step (step_seen start)
          rw [own]
          rcases List.mem_append.mp mem with mem | mem
          · exact .inl (names_of_equations front (y.val, false) (List.mem_map_of_mem mem))
          · rcases List.mem_cons.mp mem with rfl | mem
            · exact .inl inside.1
            · exact .inl (names_of_equations back (y.val, false) (List.mem_map_of_mem mem))
        · cases around
    · obtain ⟨_, _, _, first, second⟩ := (P.conversion_iff .modulo x law).mp granted
      obtain rfl := List.mem_singleton.mp mem
      exact .inl ((name_of_equation second).trans (name_of_path first).symm)
    · obtain ⟨s, found, used⟩ := (P.provider_iff .modulo x i j answers).mp granted
      obtain ⟨⟨k, named, same⟩, other⟩ := answer_names used (List.mem_map_of_mem mem)
      exact .inr (.inr ⟨other, s, List.mem_of_getElem? found, k, named, same⟩)
    · obtain rfl := List.mem_singleton.mp mem
      exact .inl (spelling_names ⟨fuel, display_iff.mp granted⟩)
    · obtain ⟨_, width, seen⟩ := (P.congruence_iff .modulo x r i).mp granted
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨_, _, second⟩ := equationContext_equation seen
      have first : P.asked x = .movement := equationContext_name seen
      exact .inl ((name_of_equation second).trans first.symm)

/-! ### The test of the names -/

/-- The first name leads to the second by what is written: a premise of a declaration, a provider, or `not`. -/
def LeadsTo (P : Program) (table : List (Denial P.root.judgments))
    (one other : Name P.root.judgments.length) : Prop :=
  P.Declares one other ∨ other = .movement ∧ P.Provided one ∨
    ∃ d ∈ table, one = .judgment d.denial ∧ other = .judgment d.judgment

/-- **The test of the written names is right**: if none leads back to itself through `not`, the module has exactly one
meaning. -/
theorem existsUnique_of_written (table : List (Denial P.root.judgments))
    (noCircle : ∀ d ∈ table, ¬ Relation.ReflTransGen (P.LeadsTo table) (.judgment d.judgment) (.judgment d.denial)) :
    ∃! holds, (P.negations table).theory.Meaning holds := by
  have written : ∀ {one other}, P.Asks table one other → one = other ∨ P.LeadsTo table one other := by
    rintro _ _ (⟨x, ps, rule, rfl, y, mem, rfl⟩ | ⟨d, listed, rfl, rfl⟩)
    · rcases asks_declared rule mem with same | declared | provided
      · exact .inl same.symm
      · exact .inr (.inl declared)
      · exact .inr (.inr (.inl provided))
    · exact .inr (.inr (.inr ⟨d, listed, rfl, rfl⟩))
  have leads : ∀ {one other}, Relation.ReflTransGen (P.Asks table) one other →
      Relation.ReflTransGen (P.LeadsTo table) one other := by
    intro one other path
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      rcases written step with rfl | step
      · exact ih
      · exact ih.tail step
  exact P.existsUnique_meaning table fun d listed path => noCircle d listed (leads path)

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
