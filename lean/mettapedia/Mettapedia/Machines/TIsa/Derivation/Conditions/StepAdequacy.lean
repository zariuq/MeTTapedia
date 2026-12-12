module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Evaluator
public import Mettapedia.Machines.TIsa.Derivation.StepAdequacy

/-!
# The evaluator of rules with conditions against the step theory

The step theory reads a program of rules with conditions at a graph `G` of points: its program is
every rule specialized at points of `G`, one per condition (`specialized`), and the specialization at
points tells each condition's call row equal to its point (`RuleWithCondition.at`). A firing of the
evaluator of `Conditions.Evaluator` is a firing of that program: the rule specialized at the points
its conditions chose, with the identity opening (`conditionFiring`).

* **Soundness** (`admits_conditionFiring`): when every listed value is a point of the graph
  (`Sound`), every firing the evaluator finds is admitted by the step theory, with any fresh made
  identities, and its result reads as the published store.
* **Completeness** (`conditionFiring_of_admits`): every admitted firing of the step theory, with any
  fresh opening and any fresh made identities, is found by the evaluator with the same taken and read
  occurrences and seen sets, and reads as the same published store. This needs that the points of the
  graph are values (`Ground`), that the listed values lose no point of the graph at the bindings a
  rule reaches at the store (`CompleteAt`), and that after its premises and conditions a rule's other
  terms instantiate (`RangeRestricted`).

A rule without conditions is specialized at no points to itself (`RuleWithCondition.at_nil`), and
then both theorems are those of `Derivation.StepAdequacy`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled fire)
open RuleSyntax.OneFrame (Terms frames ext)
open RuleSyntax.ComputedConditions (Condition RuleWithCondition Tabulation callRow specialized
  specializedOccurrence mem_specialized)

universe uF u s v w

variable {F : Type uF} {T : Type u} {S : Type s} {V : Type v} {B : Type w}

/-! ## Answered conditions denote the solutions of their call equations -/

section Answered

variable [DecidableEq V] {A : SubstitutionAction T S} {M : Matcher T V B} (Sem : Semantics A M)
  {Ans : Answers F T V B}

omit [DecidableEq V] in
theorem answer_denotes {c : Condition F T} {m m' : PointedMatch V B} {point : V}
    (answered : answer M Ans c m point = some m') (σ : S) :
    Sem.Denotes m'.base.bindings σ ↔
      Sem.Denotes m.base.bindings σ ∧ A.E (A.apply σ (callRow Ans.table c)) (Sem.embed point) := by
  obtain ⟨θ, extended, rfl⟩ := (answer_some_iff c m m' point).mp answered
  rw [← Sem.extend_iff]
  constructor
  · intro denoted
    exact ⟨θ, extended, denoted⟩
  · rintro ⟨θ', again, denoted⟩
    rw [extended] at again
    cases again
    exact denoted

omit [DecidableEq V] in
/-- **Answered conditions denote exactly the solutions of their call equations.** -/
theorem answerAll_denotes :
    ∀ (cs : List (Condition F T)) (m m' : PointedMatch V B) (points : List V),
      answerAll M Ans cs m points = some m' → ∀ σ : S,
        (Sem.Denotes m'.base.bindings σ ↔ Sem.Denotes m.base.bindings σ ∧
          List.Forall₂ (fun c point => A.E (A.apply σ (callRow Ans.table c)) (Sem.embed point)) cs points)
  | [], m, m', [], accepted, σ => by
      simp only [answerAll, Option.some.injEq] at accepted
      subst accepted
      simp
  | [], _, _, _ :: _, accepted, _ => by simp [answerAll] at accepted
  | _ :: _, _, _, [], accepted, _ => by simp [answerAll] at accepted
  | c :: cs, m, m', point :: points, accepted, σ => by
      simp only [answerAll] at accepted
      cases tried : answer M Ans c m point with
      | none => simp [tried] at accepted
      | some m₁ =>
          rw [tried, Option.bind_some] at accepted
          rw [answerAll_denotes cs m₁ m' points accepted σ, answer_denotes Sem tried σ, List.forall₂_cons]
          tauto

omit [DecidableEq V] in
/-- Answered conditions have a denoted substitution. -/
theorem answerAll_inhabited :
    ∀ (cs : List (Condition F T)) (m m' : PointedMatch V B) (points : List V),
      answerAll M Ans cs m points = some m' → (∃ σ, Sem.Denotes m.base.bindings σ) →
        ∃ σ, Sem.Denotes m'.base.bindings σ
  | [], m, m', [], accepted, start => by
      simp only [answerAll, Option.some.injEq] at accepted
      subst accepted
      exact start
  | [], _, _, _ :: _, accepted, _ => by simp [answerAll] at accepted
  | _ :: _, _, _, [], accepted, _ => by simp [answerAll] at accepted
  | c :: cs, m, m', point :: points, accepted, _ => by
      simp only [answerAll] at accepted
      cases tried : answer M Ans c m point with
      | none => simp [tried] at accepted
      | some m₁ =>
          rw [tried, Option.bind_some] at accepted
          apply answerAll_inhabited cs m₁ m' points accepted
          obtain ⟨θ, extended, rfl⟩ := (answer_some_iff c m m₁ point).mp tried
          exact Sem.extend_inhabited _ _ _ _ extended

omit [DecidableEq V] in
/-- Conditions answered at a word of points, then one more. -/
theorem answerAll_snoc :
    ∀ (cs : List (Condition F T)) (m : PointedMatch V B) (points : List V), cs.length = points.length →
      ∀ (c : Condition F T) (point : V),
        answerAll M Ans (cs ++ [c]) m (points ++ [point]) =
          (answerAll M Ans cs m points).bind fun m' => answer M Ans c m' point
  | [], m, [], _, c, point => by
      simp only [List.nil_append, answerAll, Option.bind_some]
      cases answer M Ans c m point <;> rfl
  | [], _, _ :: _, lengths, _, _ => by simp at lengths
  | _ :: _, _, [], lengths, _, _ => by simp at lengths
  | c' :: cs, m, point' :: points, lengths, c, point => by
      simp only [List.cons_append, answerAll]
      cases answer M Ans c' m point' with
      | none => rfl
      | some m₁ =>
          simp only [Option.bind_some]
          exact answerAll_snoc cs m₁ points (Nat.succ.inj lengths) c point

/-- The points of listed conditions are listed values. -/
theorem answerListed_listed :
    ∀ (cs : List (Condition F T)) (m m' : PointedMatch V B) (points : List V),
      answerListed M Ans cs m points = some m' → ∀ point ∈ points, ∃ c θ, point ∈ Ans.list c θ
  | [], _, _, [], _, _, inside => by simp at inside
  | [], _, _, _ :: _, listed, _, _ => by simp [answerListed] at listed
  | _ :: _, _, _, [], listed, _, _ => by simp [answerListed] at listed
  | c :: cs, m, m', point :: points, listed, point', inside => by
      simp only [answerListed] at listed
      split at listed
      · rename_i here
        cases tried : answer M Ans c m point with
        | none => simp [tried] at listed
        | some m₁ =>
            rw [tried, Option.bind_some] at listed
            rcases List.mem_cons.mp inside with rfl | later
            · exact ⟨c, _, here⟩
            · exact answerListed_listed cs m₁ m' points listed point' later
      · cases listed

end Answered

/-! ## The firing of a rule specialized at its points -/

/-- **The firings of the step theory of a program of rules with conditions** at a graph of points,
at the one frame. -/
abbrev SpecializedFiring (A : SubstitutionAction T S) (table : Tabulation F T) (G : Set T)
    (P : List (RuleWithCondition F T)) :=
  RuleSyntax.Firing ℕ (ext A) (specialized table G {ρ | ρ ∈ P}) PUnit.unit

/-- **A firing as a firing of the program of its one rule**: the same rule, extension, opening,
selection and seen sets. Admission and the result do not depend on the rest of the program. -/
def alone {A : SubstitutionAction T S} {table : Tabulation F T} {G : Set T}
    {P : List (RuleWithCondition F T)} (f : SpecializedFiring A table G P) : StepFiring A [f.rule] :=
  ⟨f.rule, ⟨none, rfl⟩, f.ext, f.opening, f.selection, f.seen⟩

/-- **An evaluator firing of a rule with conditions as a firing of the step theory**: the rule
specialized at its points, the identity opening, the taken and read occurrences, the made identities
and the seen sets. -/
def conditionFiring (A : SubstitutionAction T S) (table : Tabulation F T) (G : Set T)
    (P : List (RuleWithCondition F T)) (r : Rule T) (member : (specialized table G {ρ | ρ ∈ P}).Occurrences r)
    (m : Match V B) (ids : List ℕ) : SpecializedFiring A table G P :=
  ⟨r, member, PUnit.unit, A.identity, ⟨m.taken, m.read, ids⟩, m.seen⟩

section Points

variable {A : SubstitutionAction T S} {M : Matcher T V B} (Sem : Semantics A M)

/-- **The tells of a rule specialized at embedded points** are its call equations and its own
tells. -/
theorem tells_at_iff (table : Tabulation F T) (ρ : RuleWithCondition F T) (points : List V)
    (lengths : ρ.conditions.length = points.length) (σ : S) :
    (∀ e ∈ (ρ.at table (points.map Sem.embed)).body.tell, A.E (A.apply σ e.1) (A.apply σ e.2)) ↔
      List.Forall₂ (fun c point => A.E (A.apply σ (callRow table c)) (Sem.embed point)) ρ.conditions points ∧
        ∀ e ∈ ρ.rule.body.tell, A.E (A.apply σ e.1) (A.apply σ e.2) := by
  rw [RuleWithCondition.at_tell, List.forall_mem_append]
  apply and_congr _ Iff.rfl
  unfold RuleWithCondition.calls
  generalize ρ.conditions = cs at lengths ⊢
  induction cs generalizing points with
  | nil =>
      cases points with
      | nil => simp
      | cons _ _ => simp at lengths
  | cons c cs ih =>
      cases points with
      | nil => simp at lengths
      | cons point points =>
          simp only [List.map_cons, List.zip_cons_cons, List.forall_mem_cons, List.forall₂_cons]
          rw [ih points (Nat.succ.inj lengths), Sem.to_embed_iff]

/-- Points of a graph whose points are values are values. -/
theorem values_of_points {G : Set T} (ground : ∀ g ∈ G, ∃ point, Sem.embed point = g) :
    ∀ (gs : List T), (∀ g ∈ gs, g ∈ G) →
      ∃ points : List V, gs = points.map Sem.embed ∧ ∀ point ∈ points, Sem.embed point ∈ G
  | [], _ => ⟨[], rfl, by simp⟩
  | g :: gs, onGraph => by
      obtain ⟨point, rfl⟩ := ground g (onGraph g List.mem_cons_self)
      obtain ⟨points, rfl, within⟩ := values_of_points ground gs fun g' inside => onGraph g' (List.mem_cons_of_mem _ inside)
      refine ⟨point :: points, rfl, ?_⟩
      intro point' inside
      rcases List.mem_cons.mp inside with rfl | later
      · exact onGraph _ List.mem_cons_self
      · exact within point' later

end Points

/-! ## Soundness -/

section Adequacy

variable [DecidableEq V] [Inhabited T] {A : SubstitutionAction T S} {M : Matcher T V B}
  (Sem : Semantics A M) (Ans : Answers F T V B) (G : Set T)

/-- **Sound answers**: every listed value is a point of the graph. -/
def Sound : Prop := ∀ c θ point, point ∈ Ans.list c θ → Sem.embed point ∈ G

/-- **The points of the graph are values.** -/
def Ground : Prop := ∀ g ∈ G, ∃ point, Sem.embed point = g

/-- **Answers that lose no point at a store**: at the bindings a rule of the program reaches at the
store, by occurrences of the store for its premises and points of the graph for its earlier
conditions, every point of the graph that the next condition's call row matches is listed. -/
def CompleteAt (P : List (RuleWithCondition F T)) (s : Store V) : Prop :=
  ∀ ρ ∈ P, ∀ (xs ys : List (ℕ × V)) (m₁ m₂ : Match V B),
    (∀ x ∈ xs, x ∈ s.occurrences) → (∀ y ∈ ys, y ∈ s.occurrences) →
    attemptAll M .take ρ.rule.body.take (Match.start M) xs = some m₁ →
    attemptAll M .read ρ.rule.body.read m₁ ys = some m₂ →
    ∀ (before after : List (Condition F T)) (c : Condition F T), ρ.conditions = before ++ c :: after →
    ∀ (points : List V) (m₃ : PointedMatch V B), answerAll M Ans before ⟨m₂, []⟩ points = some m₃ →
      (∀ point ∈ points, Sem.embed point ∈ G) →
      ∀ point, Sem.embed point ∈ G → (M.extend m₃.base.bindings (callRow Ans.table c) point).isSome →
        point ∈ Ans.list c m₃.base.bindings

/-- **Range restriction with conditions**: after its premises and its conditions, every other term of
the rule instantiates. -/
def RangeRestricted (ρ : RuleWithCondition F T) : Prop :=
  ∀ (xs ys : List (ℕ × V)) (points : List V) (m₁ m₂ : Match V B) (m₃ : PointedMatch V B),
    attemptAll M .take ρ.rule.body.take (Match.start M) xs = some m₁ →
    attemptAll M .read ρ.rule.body.read m₁ ys = some m₂ →
    answerAll M Ans ρ.conditions ⟨m₂, []⟩ points = some m₃ →
    ∀ t ∈ groundedTerms ρ.rule, (M.instantiate m₃.base.bindings t).isSome

variable {Sem Ans G}

/-- **Soundness**: with sound answers, every firing the evaluator finds is admitted by the step
theory of the program at the graph, as the rule specialized at its points, with any fresh made
identities, and its result reads as the published store. -/
theorem admits_conditionFiring (sound : Sound Sem Ans G) (P : List (RuleWithCondition F T))
    (s : Store V) (wf : s.Distinct) (ρ : RuleWithCondition F T) (m : PointedMatch V B)
    (found : (ρ, m) ∈ firings M Ans P s) (ids : List ℕ) (idsNodup : ids.Nodup)
    (idsFresh : ∀ o ∈ ids, o ∉ s.ids) (idsLength : ids.length = m.base.made.length) :
    ∃ member : (specialized Ans.table G {ρ | ρ ∈ P}).Occurrences (ρ.at Ans.table (m.points.map Sem.embed)),
      (conditionFiring A Ans.table G P _ member m.base ids).Admits (frames A) (Sem.state s) ∧
      Sem.ReadsAs ((conditionFiring A Ans.table G P _ member m.base ids).result (frames A) (Sem.state s))
        (publishWith s m.base ids) := by
  obtain ⟨inP, solved⟩ := (mem_firings P s ρ m).mp found
  obtain ⟨xs, ys, points, m₁, m₂, m₃, xsIn, ysIn, takes, reads, listed, dets, pointsEq⟩ :=
    (mem_solve_goals s ρ m).mp solved
  have answered := answerAll_of_listed _ _ _ _ listed
  obtain ⟨taken₃, read₃, seen₃, made₃, points₃, conditionLength⟩ := answerAll_fields _ _ _ _ answered
  simp only [List.nil_append] at points₃
  obtain ⟨takenEq, readEq₁, _, _, nodup₁, _⟩ := attemptAll_take ρ.rule.body.take _ m₁ xs takes
  obtain ⟨readEq₂, takenEq₂, seenEq₂, madeEq₂, apart₂⟩ := attemptAll_read ρ.rule.body.read m₁ m₂ ys reads
  have takeLength := attemptAll_length .take ρ.rule.body.take _ m₁ xs takes
  have readLength := attemptAll_length .read ρ.rule.body.read m₁ m₂ ys reads
  obtain ⟨tells, checks, cs, ws, csRel, wsRel, baseEq⟩ :=
    (applyAll_determinates_iff s ρ.rule m₃.base m.base).mp dets
  simp only [Match.start, List.nil_append] at takenEq readEq₁ nodup₁
  have seenStart : m₁.seen = [] := by
    obtain ⟨_, _, seen, _, _, _⟩ := attemptAll_take ρ.rule.body.take _ m₁ xs takes
    exact seen
  have madeStart : m₁.made = [] := by
    obtain ⟨_, _, _, made, _, _⟩ := attemptAll_take ρ.rule.body.take _ m₁ xs takes
    exact made
  have mPoints : m.points = points := pointsEq.trans points₃
  have onGraph : ∀ g ∈ m.points.map Sem.embed, g ∈ G := by
    intro g inside
    obtain ⟨point, member, rfl⟩ := List.mem_map.mp inside
    rw [mPoints] at member
    obtain ⟨c, θ, listedHere⟩ := answerListed_listed _ _ _ _ listed point member
    exact sound c θ point listedHere
  let member : (specialized Ans.table G {ρ | ρ ∈ P}).Occurrences (ρ.at Ans.table (m.points.map Sem.embed)) :=
    specializedOccurrence (R := Ans.table) (P := {ρ | ρ ∈ P}) inP
      (by rw [List.length_map, mPoints, conditionLength]) onGraph
  refine ⟨member, ?_⟩
  let f := conditionFiring A Ans.table G P _ member m.base ids
  have fTaken : f.selection.taken = xs.map Prod.fst := by
    change m.base.taken = _
    rw [baseEq]
    change m₃.base.taken = _
    rw [taken₃]
    change m₂.taken = _
    rw [takenEq₂, takenEq]
  have fRead : f.selection.read = ys.map Prod.fst := by
    change m.base.read = _
    rw [baseEq]
    change m₃.base.read = _
    rw [read₃]
    change m₂.read = _
    rw [readEq₂, readEq₁]
    rfl
  have fSeen : f.seen = cs.map fun w => (s.carrying w).toFinset := by
    change m.base.seen = _
    rw [baseEq]
    change m₃.base.seen ++ _ = _
    rw [seen₃]
    change m₂.seen ++ _ = _
    rw [seenEq₂, seenStart]
    rfl
  have fMadeValues : m.base.made = ws := by
    rw [baseEq]
    change m₃.base.made ++ ws = ws
    rw [made₃]
    change m₂.made ++ ws = ws
    rw [madeEq₂, madeStart]
    rfl
  have composite : ∀ σ : S, ∀ t, A.apply σ (A.apply f.opening t) = A.apply σ t :=
    fun σ t => by change A.apply σ (A.apply A.identity t) = _; rw [A.apply_identity]
  -- the bindings after the conditions denote the solutions of the premise and call equations
  have denotes : ∀ σ : S, Sem.Denotes m₃.base.bindings σ ↔
      (List.Forall₂ (fun p x => A.E (A.apply σ p) (Sem.embed x.2)) ρ.rule.body.take xs ∧
        List.Forall₂ (fun p x => A.E (A.apply σ p) (Sem.embed x.2)) ρ.rule.body.read ys) ∧
      List.Forall₂ (fun c point => A.E (A.apply σ (callRow Ans.table c)) (Sem.embed point))
        ρ.conditions points := by
    intro σ
    rw [answerAll_denotes Sem _ _ _ _ answered σ]
    change Sem.Denotes m₂.bindings σ ∧ _ ↔ _
    rw [Sem.attemptAll_denotes .read _ _ _ ys reads, Sem.attemptAll_denotes .take _ _ _ xs takes]
    simp only [Match.start, Sem.denotes_empty, true_and]
  have pointsLength : ρ.conditions.length = points.length := conditionLength
  have information : ∀ σ : S, (frames A).Models (a := PUnit.unit) (b := PUnit.unit) σ
      (f.information (frames A) (Sem.state s)) ↔
      ((List.Forall₂ (fun p x => A.E (A.apply σ p) (Sem.embed x.2)) ρ.rule.body.take xs ∧
        List.Forall₂ (fun p x => A.E (A.apply σ p) (Sem.embed x.2)) ρ.rule.body.read ys) ∧
        List.Forall₂ (fun c point => A.E (A.apply σ (callRow Ans.table c)) (Sem.embed point))
          ρ.conditions points) ∧
        ∀ e ∈ ρ.rule.body.tell, A.E (A.apply σ e.1) (A.apply σ e.2) := by
    intro σ
    refine (Sem.models_information wf (alone f) xs ys fTaken.symm fRead.symm xsIn ysIn takeLength readLength
      (composite σ)).trans ?_
    change _ ∧ _ ∧ (∀ e ∈ (ρ.at Ans.table (m.points.map Sem.embed)).body.tell, _) ↔ _
    rw [mPoints, tells_at_iff Sem Ans.table ρ points pointsLength σ]
    tauto
  have shapes : f.Shapes (frames A) (Sem.state s) := by
    refine ⟨Sem.identity_fresh s wf (alone f) rfl, ?_, idsNodup, ?_, ?_, ?_, ?_⟩
    · rw [fTaken, ← takenEq]; exact nodup₁ List.nodup_nil
    · rw [fTaken, List.length_map]; exact takeLength
    · rw [fRead, List.length_map]; exact readLength
    · change ρ.rule.body.produce.length = ids.length
      rw [idsLength, fMadeValues]
      exact wsRel.length_eq
    · change ρ.rule.collect.length = f.seen.length
      rw [fSeen, List.length_map]
      exact csRel.length_eq
  have enabled : Enabled (fun _ : ℕ => ()) (Sem.state s).present (f.selection.commit (T := Unit)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro o member
      have inside : o ∈ xs.map Prod.fst := by
        rw [← fTaken]; simpa [Selection.commit] using member
      obtain ⟨x, xMember, rfl⟩ := List.mem_map.mp inside
      exact List.mem_toFinset.mpr (Store.mem_ids.mpr ⟨x.2, xsIn x xMember⟩)
    · intro o member
      have inside : o ∈ ys.map Prod.fst := by
        rw [← fRead]; simpa [Selection.commit] using member
      obtain ⟨y, yMember, rfl⟩ := List.mem_map.mp inside
      exact List.mem_toFinset.mpr (Store.mem_ids.mpr ⟨y.2, ysIn y yMember⟩)
    · apply Finset.disjoint_left.mpr
      intro o takenMember readMember
      have isTaken : o ∈ xs.map Prod.fst := by
        rw [← fTaken]; simpa [Selection.commit] using takenMember
      have isRead : o ∈ ys.map Prod.fst := by
        rw [← fRead]; simpa [Selection.commit] using readMember
      exact apart₂ o isRead (by rw [takenEq]; exact isTaken)
    · apply Finset.disjoint_left.mpr
      intro o madeMember present
      change o ∈ ids.toFinset at madeMember
      exact idsFresh o (List.mem_toFinset.mp madeMember) (List.mem_toFinset.mp present)
    · intro query member
      simp [Selection.commit] at member
  obtain ⟨σ₀, denoted₀⟩ := answerAll_inhabited Sem _ _ _ _ answered
    (Sem.attemptAll_inhabited .read _ _ _ ys reads
      (Sem.attemptAll_inhabited .take _ _ _ xs takes ⟨A.identity, Sem.denotes_empty _⟩))
  have solvable : (frames A).Solvable (a := PUnit.unit) (f.information (frames A) (Sem.state s)) := by
    refine ⟨PUnit.unit, σ₀, (information σ₀).mpr ⟨(denotes σ₀).mp denoted₀, ?_⟩⟩
    intro e member
    exact Sem.agree_sound denoted₀ (tells e member)
  refine ⟨⟨shapes, enabled, solvable, ?_⟩, ?_⟩
  · intro b σ solved
    cases b
    have denoted := (denotes σ).mpr ((information σ).mp solved).1
    refine ⟨?_, ?_⟩
    · intro c member
      obtain ⟨c', member', rfl⟩ := List.mem_map.mp member
      exact Sem.checkHolds_of_passes wf (alone f) (composite σ) denoted c' (checks c' member')
    · intro q member
      change q ∈ (ρ.rule.collect.map (A.apply f.opening)).zip f.seen at member
      rw [fSeen] at member
      exact Sem.collect_holds wf (alone f) (composite σ) denoted ρ.rule.collect cs csRel q member
  · apply Sem.readsAs_result wf (alone f) _ shapes rfl idsFresh idsLength
    intro σ solved
    have denoted := (denotes σ).mpr ((information σ).mp solved).1
    change List.Forall₂ _ ρ.rule.body.produce m.base.made
    rw [fMadeValues]
    exact wsRel.imp fun t w inst => by
      change A.E (A.apply σ (A.apply A.identity t)) _
      rw [A.apply_identity]
      exact Sem.instantiate_sound _ t w σ inst denoted

/-! ## Completeness -/

omit [Inhabited T] in
/-- The listed points of conditions whose call equations a denoted substitution solves, when the
answers lose no point at the bindings reached. -/
theorem answerListed_complete (P : List (RuleWithCondition F T)) (s : Store V)
    (complete : CompleteAt Sem Ans G P s) (ρ : RuleWithCondition F T) (inP : ρ ∈ P)
    (xs ys : List (ℕ × V)) (m₁ m₂ : Match V B) (xsIn : ∀ x ∈ xs, x ∈ s.occurrences)
    (ysIn : ∀ y ∈ ys, y ∈ s.occurrences)
    (takes : attemptAll M .take ρ.rule.body.take (Match.start M) xs = some m₁)
    (reads : attemptAll M .read ρ.rule.body.read m₁ ys = some m₂) (τ : S) :
    ∀ (cs before : List (Condition F T)) (done : List V) (m : PointedMatch V B) (points : List V),
      ρ.conditions = before ++ cs → before.length = done.length →
      answerAll M Ans before ⟨m₂, []⟩ done = some m → (∀ point ∈ done, Sem.embed point ∈ G) →
      Sem.Denotes m.base.bindings τ → (∀ point ∈ points, Sem.embed point ∈ G) →
      List.Forall₂ (fun c point => A.E (A.apply τ (callRow Ans.table c)) (Sem.embed point)) cs points →
      ∃ m', answerListed M Ans cs m points = some m' ∧ Sem.Denotes m'.base.bindings τ
  | [], _, _, m, [], _, _, _, _, denoted, _, _ => ⟨m, rfl, denoted⟩
  | [], _, _, _, _ :: _, _, _, _, _, _, _, related => by simp at related
  | _ :: _, _, _, _, [], _, _, _, _, _, _, related => by simp at related
  | c :: cs, before, done, m, point :: points, split, lengths, answered, doneIn, denoted, inG, related => by
      obtain ⟨first, rest⟩ := List.forall₂_cons.mp related
      have pointIn : Sem.embed point ∈ G := inG point List.mem_cons_self
      obtain ⟨θ, extended, denotedθ⟩ := (Sem.extend_iff m.base.bindings (callRow Ans.table c) point τ).mpr
        ⟨denoted, first⟩
      have listedHere : point ∈ Ans.list c m.base.bindings :=
        complete ρ inP xs ys m₁ m₂ xsIn ysIn takes reads before cs c split done m answered doneIn point
          pointIn (by rw [extended]; rfl)
      let m₁' : PointedMatch V B := ⟨{ m.base with bindings := θ }, m.points ++ [point]⟩
      have tried : answer M Ans c m point = some m₁' := by simp [answer, extended, m₁']
      obtain ⟨m', listed, denoted'⟩ := answerListed_complete P s complete ρ inP xs ys m₁ m₂ xsIn ysIn takes
        reads τ cs (before ++ [c]) (done ++ [point]) m₁' points (by rw [split]; simp)
        (by simp [lengths])
        (by rw [answerAll_snoc before ⟨m₂, []⟩ done lengths c point, answered, Option.bind_some, tried])
        (by
          intro point' inside
          rcases List.mem_append.mp inside with old | new
          · exact doneIn point' old
          · rw [List.mem_singleton.mp new]; exact pointIn)
        denotedθ (fun point' inside => inG point' (List.mem_cons_of_mem _ inside)) rest
      exact ⟨m', by simp [answerListed, listedHere, tried, listed], denoted'⟩

/-- **Completeness**: every admitted firing of the step theory of the program at the graph, with any
fresh opening and any fresh made identities, is a firing of the evaluator of a rule whose
specialization it fires, with the same taken and read occurrences and the same seen sets, and its
result reads as the store published with its made identities. -/
theorem conditionFiring_of_admits (P : List (RuleWithCondition F T)) (s : Store V) (wf : s.Distinct)
    (ground : Ground Sem G) (complete : CompleteAt Sem Ans G P s)
    (ranged : ∀ ρ ∈ P, RangeRestricted (M := M) Ans ρ)
    (f : SpecializedFiring A Ans.table G P) (admitted : f.Admits (frames A) (Sem.state s)) :
    ∃ (ρ : RuleWithCondition F T) (m : PointedMatch V B),
      f.rule = ρ.at Ans.table (m.points.map Sem.embed) ∧ (ρ, m) ∈ firings M Ans P s ∧
      m.base.taken = f.selection.taken ∧ m.base.read = f.selection.read ∧ m.base.seen = f.seen ∧
      m.base.made.length = f.selection.made.length ∧
      Sem.ReadsAs (f.result (frames A) (Sem.state s)) (publishWith s m.base f.selection.made) := by
  obtain ⟨ρ, inP, gs, gsLength, gsOnGraph, ruleEq⟩ := mem_specialized.mp f.member
  obtain ⟨points, rfl, pointsIn⟩ := values_of_points Sem ground gs gsOnGraph
  rw [List.length_map] at gsLength
  obtain ⟨shapes, enabled, ⟨_, σ, solved⟩, entails⟩ := admitted
  obtain ⟨_, takenNodup, _, takeLength, readLength, produceLength, collectLength⟩ := shapes
  have takeRule : f.rule.body.take = ρ.rule.body.take := by rw [ruleEq]; rfl
  have readRule : f.rule.body.read = ρ.rule.body.read := by rw [ruleEq]; rfl
  have tellRule : f.rule.body.tell = (ρ.at Ans.table (points.map Sem.embed)).body.tell := by rw [ruleEq]
  have checksRule : f.rule.body.checks = ρ.rule.body.checks := by rw [ruleEq]; rfl
  have produceRule : f.rule.body.produce = ρ.rule.body.produce := by rw [ruleEq]; rfl
  have collectRule : f.rule.collect = ρ.rule.collect := by rw [ruleEq]; rfl
  have takenPresent : ∀ o ∈ f.selection.taken, o ∈ s.ids := fun o member =>
    List.mem_toFinset.mp (enabled.taken_subset (by simpa [Selection.commit] using member))
  have readPresent : ∀ o ∈ f.selection.read, o ∈ s.ids := fun o member =>
    List.mem_toFinset.mp (enabled.kept_subset (by simpa [Selection.commit] using member))
  obtain ⟨xs, xsIds, xsIn⟩ := Store.lift_ids f.selection.taken takenPresent
  obtain ⟨ys, ysIds, ysIn⟩ := Store.lift_ids f.selection.read readPresent
  have xsLength : f.rule.body.take.length = xs.length := by
    rw [takeLength, ← xsIds, List.length_map]
  have ysLength : f.rule.body.read.length = ys.length := by
    rw [readLength, ← ysIds, List.length_map]
  have information : ∀ σ' : S, (frames A).Models (a := PUnit.unit) (b := PUnit.unit) σ'
      (f.information (frames A) (Sem.state s)) ↔
      List.Forall₂ (fun p x => A.E (A.apply (A.compose σ' f.opening) p) (Sem.embed x.2)) ρ.rule.body.take xs ∧
      List.Forall₂ (fun p x => A.E (A.apply (A.compose σ' f.opening) p) (Sem.embed x.2)) ρ.rule.body.read ys ∧
      (List.Forall₂ (fun c point => A.E (A.apply (A.compose σ' f.opening) (callRow Ans.table c))
          (Sem.embed point)) ρ.conditions points ∧
        ∀ e ∈ ρ.rule.body.tell,
          A.E (A.apply (A.compose σ' f.opening) e.1) (A.apply (A.compose σ' f.opening) e.2)) := by
    intro σ'
    refine (Sem.models_information wf (alone f) xs ys xsIds ysIds xsIn ysIn xsLength ysLength
      (fun t => (A.apply_compose σ' f.opening t).symm)).trans ?_
    change List.Forall₂ _ f.rule.body.take xs ∧ List.Forall₂ _ f.rule.body.read ys ∧
      (∀ e ∈ f.rule.body.tell, _) ↔ _
    rw [takeRule, readRule, tellRule, tells_at_iff Sem Ans.table ρ points gsLength.symm]
  obtain ⟨takeSolved, readSolved, callSolved, tellSolved⟩ := (information σ).mp solved
  let τ := A.compose σ f.opening
  have composite : ∀ t, A.apply σ (A.apply f.opening t) = A.apply τ t :=
    fun t => (A.apply_compose σ f.opening t).symm
  obtain ⟨m₁, takes⟩ := Sem.attemptAll_take_complete ρ.rule.body.take (Match.start M) xs τ
    (by simpa [Match.start, xsIds] using takenNodup) (by simp [Match.start])
    (Sem.denotes_empty τ) takeSolved
  have denoted₁ : Sem.Denotes m₁.bindings τ :=
    (Sem.attemptAll_denotes .take _ _ _ xs takes τ).mpr ⟨Sem.denotes_empty τ, takeSolved⟩
  obtain ⟨takenEq, readEq₁, seenEq₁, madeEq₁, _, _⟩ := attemptAll_take ρ.rule.body.take _ m₁ xs takes
  simp only [Match.start, List.nil_append] at takenEq readEq₁ seenEq₁ madeEq₁
  obtain ⟨m₂, reads⟩ := Sem.attemptAll_read_complete ρ.rule.body.read m₁ ys τ
    (by
      intro o member taken
      rw [takenEq, xsIds] at taken
      rw [ysIds] at member
      exact Finset.disjoint_left.mp enabled.apart (List.mem_toFinset.mpr taken)
        (List.mem_toFinset.mpr member))
    denoted₁ readSolved
  have denoted₂ : Sem.Denotes m₂.bindings τ :=
    (Sem.attemptAll_denotes .read _ _ _ ys reads τ).mpr ⟨denoted₁, readSolved⟩
  obtain ⟨readEq₂, takenEq₂, seenEq₂, madeEq₂, _⟩ := attemptAll_read ρ.rule.body.read m₁ m₂ ys reads
  obtain ⟨m₃, listed, denoted₃⟩ := answerListed_complete P s complete ρ inP xs ys m₁ m₂ xsIn ysIn
    takes reads τ ρ.conditions [] [] ⟨m₂, []⟩ points (by simp) rfl rfl (by simp) denoted₂ pointsIn
    callSolved
  have answered := answerAll_of_listed _ _ _ _ listed
  obtain ⟨taken₃, read₃, seen₃, made₃, points₃, _⟩ := answerAll_fields _ _ _ _ answered
  have defined := ranged ρ inP xs ys points m₁ m₂ m₃ takes reads answered
  have tellsAgree : ∀ e ∈ ρ.rule.body.tell, agree M m₃.base.bindings e.1 e.2 = true := by
    intro e member
    exact Sem.agree_complete denoted₃
      (defined e.1 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map_of_mem member))))))
      (defined e.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem member))))))
      (tellSolved e member)
  have holds := entails PUnit.unit σ solved
  have checksPass : ∀ c ∈ ρ.rule.body.checks, passes M s m₃.base.bindings c = true := by
    intro c member
    refine Sem.passes_of_checkHolds wf (alone f) composite denoted₃ c ?_
      (holds.1 _ (List.mem_map.mpr ⟨c, by rw [checksRule]; exact member, rfl⟩))
    intro t inside
    exact defined t (by
      simp only [groundedTerms, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl (Or.inr ⟨c, member, inside⟩)))
  obtain ⟨cs, csRel⟩ := forall₂_of_isSome (M := M) ρ.rule.collect
    (fun t inside => defined t (by simp [groundedTerms, inside]))
  obtain ⟨ws, wsRel⟩ := forall₂_of_isSome (M := M) ρ.rule.body.produce
    (fun t inside => defined t (by simp [groundedTerms, inside]))
  let base := Match.record m₃.base (cs.map fun w => (s.carrying w).toFinset) ws
  have dets : applyAll M s (determinates ρ.rule) m₃.base = some base :=
    (applyAll_determinates_iff s ρ.rule m₃.base base).mpr ⟨tellsAgree, checksPass, cs, ws, csRel, wsRel, rfl⟩
  let m : PointedMatch V B := ⟨base, m₃.points⟩
  have mPoints : m.points = points := by
    change m₃.points = points
    rw [points₃]
    rfl
  have found : (ρ, m) ∈ firings M Ans P s :=
    (mem_firings P s ρ m).mpr ⟨inP, (mem_solve_goals s ρ m).mpr
      ⟨xs, ys, points, m₁, m₂, m₃, xsIn, ysIn, takes, reads, listed, dets, rfl⟩⟩
  have mTaken : m.base.taken = f.selection.taken := by
    change m₃.base.taken = _
    rw [taken₃]
    change m₂.taken = _
    rw [takenEq₂, takenEq, xsIds]
  have mRead : m.base.read = f.selection.read := by
    change m₃.base.read = _
    rw [read₃]
    change m₂.read = _
    rw [readEq₂, readEq₁, ysIds]
    rfl
  have mSeen : m.base.seen = f.seen := by
    change m₃.base.seen ++ _ = _
    rw [seen₃]
    change m₂.seen ++ _ = _
    rw [seenEq₂, seenEq₁, List.nil_append]
    refine (Sem.seen_eq wf (alone f) composite denoted₃ ρ.rule.collect cs f.seen csRel
      (by rw [← collectRule]; exact collectLength) ?_).symm
    intro q member
    exact holds.2 q (by
      change q ∈ (f.rule.collect.map (A.apply f.opening)).zip f.seen
      rw [collectRule]
      exact member)
  have mMade : m.base.made = ws := by
    change m₃.base.made ++ ws = ws
    rw [made₃]
    change m₂.made ++ ws = ws
    rw [madeEq₂, madeEq₁, List.nil_append]
  have madeLength : m.base.made.length = f.selection.made.length := by
    rw [mMade, ← wsRel.length_eq, ← produceRule, produceLength]
  refine ⟨ρ, m, by rw [ruleEq, mPoints], found, mTaken, mRead, mSeen, madeLength, ?_⟩
  apply Sem.readsAs_result wf (alone f) m.base ⟨‹_›, takenNodup, ‹_›, takeLength, readLength, produceLength,
    collectLength⟩ mTaken.symm
    (fun o member present => Finset.disjoint_left.mp enabled.fresh
      (by
        have member' : o ∈ f.selection.made := member
        simpa [Selection.commit] using member') (List.mem_toFinset.mpr present)) madeLength.symm
  intro σ' solved'
  obtain ⟨takeSolved', readSolved', callSolved', _⟩ := (information σ').mp solved'
  have denoted' : Sem.Denotes m₃.base.bindings (A.compose σ' f.opening) := by
    rw [answerAll_denotes Sem _ _ _ _ answered]
    refine ⟨?_, callSolved'⟩
    change Sem.Denotes m₂.bindings _
    exact (Sem.attemptAll_denotes .read _ _ _ ys reads _).mpr
      ⟨(Sem.attemptAll_denotes .take _ _ _ xs takes _).mpr ⟨Sem.denotes_empty _, takeSolved'⟩, readSolved'⟩
  change List.Forall₂ _ f.rule.body.produce m.base.made
  rw [mMade, produceRule]
  exact wsRel.imp fun t w inst => by
    rw [← A.apply_compose]
    exact Sem.instantiate_sound _ t w _ inst denoted'

end Adequacy

end Mettapedia.Machines.TIsa.Derivation.Conditions
