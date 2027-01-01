module

public import Mettapedia.Machines.MixedExecution.LetPatterns

/-!
# Matching the pattern of a let directly

A pattern like `(pair ($f $x) $rest)` may be matched against the value as it is, or `($f $x)` may be done by
a goal of its own after the meeting (`Machines.MixedExecution.LetPatterns`). The first is cheaper. This
module says when it is right.

* `direct_known`: if every list of the pattern is data, then the goals of the pattern come to the same
  knowledge as the direct match, but for the new variables, which nobody mentions any more.
* **`direct_match`**, `direct_let`: the direct match may be used if no head is a function when its turn comes
  (`DataAtTheirTurn`), whatever the functions do and whatever comes after the pattern. It makes no more
  steps than the goals, so it may be used at all places of a program at once.
* **`direct_match_only_if`**: and only then: otherwise there are functions with which somebody who watches can
  tell the two apart.
* **`firstTime_data`**: a test for this on the text of the program, `firstTime`. It goes through the goals in
  their order, and asks of each head whether it has occurred before.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution.LetPatterns

open AnswerRecipes (Tm)
open Mettapedia.Machines.CreditSimulation

variable {V : Type}

/-! ## Patterns, and patterns as data -/

mutual
/-- The code is a pattern: variables, symbols and lists. -/
def Code.isPattern : Code V → Bool
  | .var _ => true
  | .sym _ => true
  | .list head args => head.isPattern && arePatterns args
  | .letIn _ _ _ => false
  | .inOrder _ _ => false
/-- All of them are patterns. -/
def arePatterns : List (Code V) → Bool
  | [] => true
  | a :: as => a.isPattern && arePatterns as
end

mutual
/-- **The pattern as it is**, with every list as data. -/
def Code.data : Code V → Tm (Names V)
  | .var x => .var (.inl x)
  | .sym c => .sym c
  | .list head args => .app head.data (dataOf args)
  | .letIn _ _ _ => nil
  | .inOrder _ _ => nil
/-- The arguments of a list, as data. -/
def dataOf : List (Code V) → Tm (Names V)
  | [] => nil
  | a :: as => .app a.data (dataOf as)
end

/-! ## Which variables occur -/

/-- The variables that a goal mentions. -/
def Goal.vars : Goal V → List (Names V)
  | .meet s t => s.vars ++ t.vars
  | .call _ args result => args.vars ++ result.vars
  | .apply y args result => y :: (args.vars ++ result.vars)
  | .forget _ _ => []

/-- If it is a new variable, it is one of those from `a` up to `b`. -/
def Within (a b : ℕ) (y : Names V) : Prop := ∀ m, y = .inr m → a ≤ m ∧ m < b

theorem Within.mono {a b a' b' : ℕ} {y : Names V} (within : Within a b y) (le : a' ≤ a) (le' : b ≤ b') :
    Within a' b' y := fun m same => ⟨le.trans (within m same).1, (within m same).2.trans_le le'⟩

theorem Within.outside {a b c d : ℕ} {y : Names V} (within : Within a b y)
    (apart : d ≤ a ∨ b ≤ c) : Outside c d y := by
  rintro n le less rfl
  have := within n rfl
  omega

/-- What is read mentions only variables of the program, and new ones that were made for it. -/
structure Tidy (a : ℕ) (w : Written V) : Prop where
  grows : a ≤ w.next
  visible : ∀ y ∈ w.visible.vars, Within a w.next y
  goals : ∀ g ∈ w.goals, ∀ y ∈ g.vars, Within a w.next y

theorem listed_tidy {isFun : ℕ → Bool} {a : ℕ} {h r : Written V} (first : Tidy a h)
    (second : Tidy h.next r) : Tidy a (listed isFun h r) := by
  have both : ∀ g ∈ h.goals ++ r.goals, ∀ y ∈ g.vars, Within a r.next y := by
    intro g member y inside
    rcases List.mem_append.mp member with member | member
    · exact (first.goals g member y inside).mono le_rfl second.grows
    · exact (second.goals g member y inside).mono first.grows le_rfl
  have args : ∀ y ∈ r.visible.vars, Within a r.next y := fun y inside =>
    (second.visible y inside).mono first.grows le_rfl
  have head : ∀ y ∈ h.visible.vars, Within a r.next y := fun y inside =>
    (first.visible y inside).mono le_rfl second.grows
  have fresh : Within a (r.next + 1) (.inr r.next : Names V) := by
    rintro m same
    cases same
    exact ⟨first.grows.trans second.grows, Nat.lt_succ_self _⟩
  have grows := first.grows.trans second.grows
  unfold listed
  split
  · next c shape =>
      split
      · refine ⟨grows.trans (Nat.le_succ _), fun y inside => ?_, fun g member y inside => ?_⟩
        · obtain rfl := List.mem_singleton.mp inside
          exact fresh
        · rcases List.mem_append.mp member with member | member
          · exact (both g member y inside).mono le_rfl (Nat.le_succ _)
          · obtain rfl := List.mem_singleton.mp member
            rcases List.mem_append.mp inside with inside | inside
            · exact (args y inside).mono le_rfl (Nat.le_succ _)
            · obtain rfl := List.mem_singleton.mp inside
              exact fresh
      · refine ⟨grows, fun y inside => ?_, both⟩
        rcases List.mem_append.mp inside with inside | inside
        · cases inside
        · exact args y inside
  · next z shape =>
      refine ⟨grows.trans (Nat.le_succ _), fun y inside => ?_, fun g member y inside => ?_⟩
      · obtain rfl := List.mem_singleton.mp inside
        exact fresh
      · rcases List.mem_append.mp member with member | member
        · exact (both g member y inside).mono le_rfl (Nat.le_succ _)
        · obtain rfl := List.mem_singleton.mp member
          rcases List.mem_cons.mp inside with rfl | inside
          · exact (head y (by rw [shape]; exact List.mem_singleton_self _)).mono le_rfl (Nat.le_succ _)
          · rcases List.mem_append.mp inside with inside | inside
            · exact (args y inside).mono le_rfl (Nat.le_succ _)
            · obtain rfl := List.mem_singleton.mp inside
              exact fresh
  · next s t shape =>
      refine ⟨grows, fun y inside => ?_, both⟩
      rcases List.mem_append.mp inside with inside | inside
      · exact head y (by rw [shape]; exact inside)
      · exact args y inside

mutual
theorem written_tidy (isFun : ℕ → Bool) : ∀ (e : Code V) (a : ℕ), Tidy a (written isFun e a)
  | .var x, a => by
      refine ⟨le_rfl, fun y inside m same => ?_, fun g member => by cases member⟩
      obtain rfl := List.mem_singleton.mp inside
      cases same
  | .sym c, a => ⟨le_rfl, (fun y inside => by cases inside), fun g member => by cases member⟩
  | .list head args, a => by
      simp only [written]
      exact listed_tidy (written_tidy isFun head a) (writtenAll_tidy isFun args _)
  | .letIn pattern value body, a => by
      have p := written_tidy isFun pattern a
      have v := written_tidy isFun value (written isFun pattern a).next
      have b := written_tidy isFun body (written isFun value (written isFun pattern a).next).next
      have grows := p.grows.trans v.grows
      simp only [written]
      refine ⟨grows.trans b.grows, fun y inside => (b.visible y inside).mono grows le_rfl,
        fun g member y inside => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · rcases List.mem_append.mp inside with inside | inside
        · exact (p.visible y inside).mono le_rfl (v.grows.trans b.grows)
        · exact (v.visible y inside).mono p.grows b.grows
      · rcases List.mem_append.mp member with member | member
        · exact (p.goals g member y inside).mono le_rfl (v.grows.trans b.grows)
        · rcases List.mem_append.mp member with member | member
          · exact (v.goals g member y inside).mono p.grows b.grows
          · exact (b.goals g member y inside).mono grows le_rfl
  | .inOrder first last, a => by
      have f := written_tidy isFun first a
      have l := written_tidy isFun last (written isFun first a).next
      simp only [written]
      refine ⟨f.grows.trans l.grows, fun y inside => (l.visible y inside).mono f.grows le_rfl,
        fun g member y inside => ?_⟩
      rcases List.mem_append.mp member with member | member
      · exact (f.goals g member y inside).mono le_rfl l.grows
      · exact (l.goals g member y inside).mono f.grows le_rfl
theorem writtenAll_tidy (isFun : ℕ → Bool) :
    ∀ (es : List (Code V)) (a : ℕ), Tidy a (writtenAll isFun es a)
  | [], a => ⟨le_rfl, (fun y inside => by cases inside), fun g member => by cases member⟩
  | e :: es, a => by
      have f := written_tidy isFun e a
      have r := writtenAll_tidy isFun es (written isFun e a).next
      simp only [writtenAll]
      refine ⟨f.grows.trans r.grows, fun y inside => ?_, fun g member y inside => ?_⟩
      · rcases List.mem_append.mp inside with inside | inside
        · exact (f.visible y inside).mono le_rfl r.grows
        · exact (r.visible y inside).mono f.grows le_rfl
      · rcases List.mem_append.mp member with member | member
        · exact (f.goals g member y inside).mono le_rfl r.grows
        · exact (r.goals g member y inside).mono f.grows le_rfl
end

/-! ## Values that fit the goals -/

/-- **These values fit the goal**, if every list is data. -/
def Goal.Fits (θ : Names V → Val) : Goal V → Prop
  | .meet s t => value θ s = value θ t
  | .call f args result => value θ result = .app (.sym f) (value θ args)
  | .apply y args result => value θ result = .app (θ y) (value θ args)
  | .forget _ _ => True

theorem Goal.fits_congr {θ θ' : Names V → Val} {g : Goal V} (same : ∀ y ∈ g.vars, θ y = θ' y)
    (fits : g.Fits θ) : g.Fits θ' := by
  cases g with
  | meet s t =>
      rw [Goal.Fits, ← value_congr fun y inside => same y (List.mem_append_left _ inside),
        ← value_congr fun y inside => same y (List.mem_append_right _ inside)]
      exact fits
  | call f args result =>
      rw [Goal.Fits, ← value_congr fun y inside => same y (List.mem_append_right _ inside),
        ← value_congr fun y inside => same y (List.mem_append_left _ inside)]
      exact fits
  | apply z args result =>
      rw [Goal.Fits, ← same z (List.mem_cons_self ..),
        ← value_congr fun y inside => same y (List.mem_cons_of_mem _ (List.mem_append_right _ inside)),
        ← value_congr fun y inside => same y (List.mem_cons_of_mem _ (List.mem_append_left _ inside))]
      exact fits
  | forget a b => trivial

/-- A list has the value of the data, if its goals fit. -/
theorem listed_value {isFun : ℕ → Bool} {h r : Written V} {θ : Names V → Val}
    (fits : ∀ g ∈ (listed isFun h r).goals, g.Fits θ) :
    (∀ g ∈ h.goals ++ r.goals, g.Fits θ) ∧
      value θ (listed isFun h r).visible = .app (value θ h.visible) (value θ r.visible) := by
  revert fits
  unfold listed
  split
  · next c shape =>
      rw [shape]
      split
      · intro fits
        exact ⟨fun g member => fits g (List.mem_append_left _ member),
          fits _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
      · exact fun fits => ⟨fits, rfl⟩
  · next z shape =>
      rw [shape]
      intro fits
      exact ⟨fun g member => fits g (List.mem_append_left _ member),
        fits _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
  · next s t shape =>
      rw [shape]
      exact fun fits => ⟨fits, rfl⟩

mutual
/-- **If its goals fit, the visible part of a pattern has the value of the pattern as data.** -/
theorem written_value (isFun : ℕ → Bool) {θ : Names V → Val} : ∀ (e : Code V) (a : ℕ),
    e.isPattern = true → (∀ g ∈ (written isFun e a).goals, g.Fits θ) →
      value θ (written isFun e a).visible = value θ e.data
  | .var x, a, _, _ => rfl
  | .sym c, a, _, _ => rfl
  | .list head args, a, pattern, fits => by
      simp only [Code.isPattern, Bool.and_eq_true] at pattern
      simp only [written] at fits ⊢
      obtain ⟨both, same⟩ := listed_value fits
      rw [same, written_value isFun head a pattern.1 fun g member => both g (List.mem_append_left _ member),
        writtenAll_value isFun args _ pattern.2 fun g member => both g (List.mem_append_right _ member)]
      rfl
theorem writtenAll_value (isFun : ℕ → Bool) {θ : Names V → Val} : ∀ (es : List (Code V)) (a : ℕ),
    arePatterns es = true → (∀ g ∈ (writtenAll isFun es a).goals, g.Fits θ) →
      value θ (writtenAll isFun es a).visible = value θ (dataOf es)
  | [], a, _, _ => rfl
  | e :: es, a, pattern, fits => by
      simp only [arePatterns, Bool.and_eq_true] at pattern
      simp only [writtenAll] at fits ⊢
      exact congrArg₂ Tm.app
        (written_value isFun e a pattern.1 fun g member => fits g (List.mem_append_left _ member))
        (writtenAll_value isFun es _ pattern.2 fun g member => fits g (List.mem_append_right _ member))
end

/-- Values for the new variables from `a` up to `b` can be found so that the goals fit, whatever values the
other variables have. -/
def Fillable (a b : ℕ) (goals : List (Goal V)) : Prop :=
  ∀ θ : Names V → Val, ∃ θ' : Names V → Val, (∀ y, Outside a b y → θ' y = θ y) ∧ ∀ g ∈ goals, g.Fits θ'

/-- First for some goals, and then for others that come after them. -/
theorem Fillable.append {a b c : ℕ} {gs hs : List (Goal V)} (first : Fillable a b gs)
    (second : Fillable b c hs) (le : a ≤ b) (le' : b ≤ c)
    (mentions : ∀ g ∈ gs, ∀ y ∈ g.vars, Within a b y) : Fillable a c (gs ++ hs) := by
  intro θ
  obtain ⟨θ₁, same₁, fits₁⟩ := first θ
  obtain ⟨θ₂, same₂, fits₂⟩ := second θ₁
  refine ⟨θ₂, fun y outside => ?_, fun g member => ?_⟩
  · rw [same₂ y fun n l l' => outside n (le.trans l) l', same₁ y fun n l l' => outside n l (l'.trans_le le')]
  · rcases List.mem_append.mp member with member | member
    · exact Goal.fits_congr (fun y inside =>
        (same₂ y ((mentions g member y inside).outside (.inr le_rfl))).symm) (fits₁ g member)
    · exact fits₂ g member

/-- A goal whose result is a variable that is still free. -/
theorem fillable_result {b : ℕ} {g : Goal V} {want : (Names V → Val) → Val}
    (fits : ∀ θ : Names V → Val, θ (.inr b) = want θ → g.Fits θ)
    (blind : ∀ θ θ' : Names V → Val, (∀ y, y ≠ .inr b → θ y = θ' y) → want θ = want θ') :
    Fillable b (b + 1) [g] := by
  classical
  intro θ
  refine ⟨Function.update θ (.inr b) (want θ), fun y outside => ?_, fun g' member => ?_⟩
  · exact Function.update_of_ne (outside b le_rfl (Nat.lt_succ_self b)) _ _
  · obtain rfl := List.mem_singleton.mp member
    refine fits _ ?_
    rw [Function.update_self]
    exact blind _ _ fun y other => (Function.update_of_ne other _ _).symm

theorem listed_fillable {isFun : ℕ → Bool} {a : ℕ} {h r : Written V} (first : Tidy a h)
    (second : Tidy h.next r) (fill : Fillable a h.next h.goals) (fill' : Fillable h.next r.next r.goals) :
    Fillable a (listed isFun h r).next (listed isFun h r).goals := by
  have both : Fillable a r.next (h.goals ++ r.goals) :=
    fill.append fill' first.grows second.grows first.goals
  have mentions : ∀ g ∈ h.goals ++ r.goals, ∀ y ∈ g.vars, Within a r.next y := by
    intro g member y inside
    rcases List.mem_append.mp member with member | member
    · exact (first.goals g member y inside).mono le_rfl second.grows
    · exact (second.goals g member y inside).mono first.grows le_rfl
  have free : ∀ y ∈ r.visible.vars, y ≠ .inr r.next := fun y inside same => by
    have := second.visible y inside r.next same
    omega
  have args : ∀ θ θ' : Names V → Val, (∀ y, y ≠ .inr r.next → θ y = θ' y) →
      value θ r.visible = value θ' r.visible := fun θ θ' same =>
    value_congr fun y inside => same y (free y inside)
  unfold listed
  split
  · next c shape =>
      split
      · exact both.append (fillable_result (want := fun θ => .app (.sym c) (value θ r.visible))
          (fun θ same => same) fun θ θ' same => congrArg (Tm.app (.sym c)) (args θ θ' same))
            (first.grows.trans second.grows) (Nat.le_succ _) mentions
      · exact both
  · next z shape =>
      have other : z ≠ .inr r.next := fun same => by
        have := first.visible z (by rw [shape]; exact List.mem_singleton_self _) r.next same
        have := second.grows
        omega
      exact both.append (fillable_result (want := fun θ => .app (θ z) (value θ r.visible))
        (fun θ same => same) fun θ θ' same => congrArg₂ Tm.app (same z other) (args θ θ' same))
          (first.grows.trans second.grows) (Nat.le_succ _) mentions
  · exact both

mutual
/-- **The new variables of a pattern can always be given values that fit its goals.** -/
theorem written_fillable (isFun : ℕ → Bool) : ∀ (e : Code V) (a : ℕ), e.isPattern = true →
    Fillable a (written isFun e a).next (written isFun e a).goals
  | .var x, a, _ => fun θ => ⟨θ, fun _ _ => rfl, fun g member => by cases member⟩
  | .sym c, a, _ => fun θ => ⟨θ, fun _ _ => rfl, fun g member => by cases member⟩
  | .list head args, a, pattern => by
      simp only [Code.isPattern, Bool.and_eq_true] at pattern
      simp only [written]
      exact listed_fillable (written_tidy isFun head a) (writtenAll_tidy isFun args _)
        (written_fillable isFun head a pattern.1) (writtenAll_fillable isFun args _ pattern.2)
theorem writtenAll_fillable (isFun : ℕ → Bool) : ∀ (es : List (Code V)) (a : ℕ), arePatterns es = true →
    Fillable a (writtenAll isFun es a).next (writtenAll isFun es a).goals
  | [], a, _ => fun θ => ⟨θ, fun _ _ => rfl, fun g member => by cases member⟩
  | e :: es, a, pattern => by
      simp only [arePatterns, Bool.and_eq_true] at pattern
      simp only [writtenAll]
      exact (written_fillable isFun e a pattern.1).append (writtenAll_fillable isFun es _ pattern.2)
        (written_tidy isFun e a).grows (writtenAll_tidy isFun es _).grows (written_tidy isFun e a).goals
end

mutual
/-- The pattern as data mentions no new variable. -/
theorem data_vars : ∀ (e : Code V), ∀ y ∈ e.data.vars, ∃ x, y = .inl x
  | .var x, y, inside => ⟨x, List.mem_singleton.mp inside⟩
  | .sym c, y, inside => by cases inside
  | .list head args, y, inside => by
      rcases List.mem_append.mp inside with inside | inside
      · exact data_vars head y inside
      · exact dataOf_vars args y inside
  | .letIn _ _ _, y, inside => by cases inside
  | .inOrder _ _, y, inside => by cases inside
theorem dataOf_vars : ∀ (es : List (Code V)), ∀ y ∈ (dataOf es).vars, ∃ x, y = .inl x
  | [], y, inside => by cases inside
  | e :: es, y, inside => by
      rcases List.mem_append.mp inside with inside | inside
      · exact data_vars e y inside
      · exact dataOf_vars es y inside
end

/-! ## The direct match knows as much -/

/-- What is known after some goals, if every list is data: the values that fit all of them. -/
theorem mem_knownAfter {gs : List (Goal V)} (none : ∀ a b, Goal.forget a b ∉ gs) {σ : Known V}
    {θ : Names V → Val} : θ ∈ knownAfter gs σ ↔ θ ∈ σ ∧ ∀ g ∈ gs, g.Fits θ := by
  induction gs generalizing σ with
  | nil => simp [knownAfter]
  | cons g gs ih =>
      have here : θ ∈ g.then_ σ ↔ θ ∈ σ ∧ g.Fits θ := by
        cases g with
        | forget a b => exact absurd (List.mem_cons_self ..) (none a b)
        | _ => rfl
      rw [knownAfter, List.foldl_cons]
      have others := ih (σ := g.then_ σ) fun a b member => none a b (List.mem_cons_of_mem _ member)
      rw [knownAfter] at others
      rw [others, here, List.forall_mem_cons, and_assoc]

mutual
theorem written_no_forget (isFun : ℕ → Bool) : ∀ (e : Code V) (a b c : ℕ),
    Goal.forget b c ∉ (written isFun e a).goals
  | .var _, _, _, _ => by simp [written]
  | .sym _, _, _, _ => by simp [written]
  | .list head args, a, b, c => by
      have h := written_no_forget isFun head a b c
      have r := writtenAll_no_forget isFun args (written isFun head a).next b c
      simp only [written, listed]
      split
      · split <;> simp [h, r]
      · simp [h, r]
      · simp [h, r]
  | .letIn pattern value body, a, b, c => by
      have p := written_no_forget isFun pattern a b c
      have v := written_no_forget isFun value (written isFun pattern a).next b c
      have w := written_no_forget isFun body (written isFun value (written isFun pattern a).next).next b c
      simp [written, p, v, w]
  | .inOrder first last, a, b, c => by
      have f := written_no_forget isFun first a b c
      have l := written_no_forget isFun last (written isFun first a).next b c
      simp [written, f, l]
theorem writtenAll_no_forget (isFun : ℕ → Bool) : ∀ (es : List (Code V)) (a b c : ℕ),
    Goal.forget b c ∉ (writtenAll isFun es a).goals
  | [], _, _, _ => by simp [writtenAll]
  | e :: es, a, b, c => by
      have f := written_no_forget isFun e a b c
      have r := writtenAll_no_forget isFun es (written isFun e a).next b c
      simp [writtenAll, f, r]
end

/-- **The direct match knows as much as the goals of the pattern**, if every list is data: the same values of
all variables but the new ones of the pattern, of which nobody speaks any more. `v` is what the pattern
meets, and mentions none of them. -/
theorem direct_known (isFun : ℕ → Bool) {pattern : Code V} (is : pattern.isPattern = true) {a : ℕ}
    {v : Tm (Names V)} {σ : Known V} (new : New a (written isFun pattern a).next σ)
    (apart : ∀ y ∈ v.vars, Outside a (written isFun pattern a).next y) :
    forgotten a (written isFun pattern a).next
        (knownAfter (.meet (written isFun pattern a).visible v :: (written isFun pattern a).goals) σ) =
      equal pattern.data v σ := by
  have none : ∀ b c, Goal.forget b c ∉
      .meet (written isFun pattern a).visible v :: (written isFun pattern a).goals := by
    intro b c member
    rcases List.mem_cons.mp member with same | member
    · cases same
    · exact written_no_forget isFun pattern a b c member
  have source : ∀ {θ θ' : Names V → Val},
      (∀ y, Outside a (written isFun pattern a).next y → θ' y = θ y) →
        value θ' pattern.data = value θ pattern.data := fun same => value_congr fun y inside => by
    obtain ⟨x, rfl⟩ := data_vars pattern y inside
    exact same _ fun n _ _ no => nomatch no
  have other : ∀ {θ θ' : Names V → Val},
      (∀ y, Outside a (written isFun pattern a).next y → θ' y = θ y) → value θ' v = value θ v :=
    fun same => value_congr fun y inside => same y (apart y inside)
  ext θ
  constructor
  · rintro ⟨θ', inside, same⟩
    obtain ⟨known, fits⟩ := (mem_knownAfter none).mp inside
    refine ⟨new θ' known θ fun y outside => (same y outside).symm, ?_⟩
    have met : value θ' (written isFun pattern a).visible = value θ' v := fits _ (List.mem_cons_self ..)
    rw [← source same, ← other same, ← met]
    exact (written_value isFun pattern a is fun g member =>
      fits g (List.mem_cons_of_mem _ member)).symm
  · rintro ⟨known, met⟩
    obtain ⟨θ', same, fits⟩ := written_fillable isFun pattern a is θ
    refine ⟨θ', (mem_knownAfter none).mpr ⟨new θ known θ' same, fun g member => ?_⟩, same⟩
    rcases List.mem_cons.mp member with rfl | member
    · change value θ' (written isFun pattern a).visible = value θ' v
      rw [written_value isFun pattern a is fits, source same, other same]
      exact met
    · exact fits g member

/-! ## The direct match in a program -/

section Programs

variable {B S E X : Type*} {isFun : List E → ℕ → Bool}
  {fn : List E → ℕ → Tm (Names V) → Tm (Names V) → Known V → Row V B S E X}
  {P : Program (Goal V × Known V) (List (Goal V)) B S (Known V) E X}

/-- **The pattern may be matched directly** if none of its heads is a function when its turn comes.

`pattern.data` is the pattern as it is, `v` the visible part of the value, and `rest` all goals that come
after the pattern: those of the value, the body, and whatever comes after the let. The goals of the pattern
end with `forget`, since from there on nobody mentions its new variables. The direct match stands for them
with the credit 0: it makes no more steps, and may be used at all places at once
(`Machines.MixedExecution.any_choice`). -/
theorem direct_match {past : List E} {read : ℕ → Bool} {pattern : Code V}
    (is : pattern.isPattern = true) {a : ℕ} {v : Tm (Names V)} {σ : Known V} (some : σ.Nonempty)
    (new : New a (written read pattern a).next σ)
    (apart : ∀ y ∈ v.vars, Outside a (written read pattern a).next y)
    (data : DataAtTheirTurn (isFun past)
      (.meet (written read pattern a).visible v :: (written read pattern a).goals) σ)
    (rest : List (Goal V)) :
    StandsFor (inRows isFun fn P).handingOver (inRows isFun fn P).handingOver 0 past
      (row (.meet pattern.data v :: rest) σ)
      (row (.meet (written read pattern a).visible v ::
        ((written read pattern a).goals ++ .forget a (written read pattern a).next :: rest)) σ) := by
  have same := direct_known read is new apart
  by_cases left : (knownAfter (.meet (written read pattern a).visible v ::
      (written read pattern a).goals) σ).Nonempty
  · refine data_passed (hs := .forget a (written read pattern a).next :: rest) data left (.of_step ?_)
    rw [row_begins]
    refine .works (k' := 0) (.step (row_begins ..) (.stay _)) ?_ (by simp)
    have both : begun isFun fn past (.meet pattern.data v, σ) =
        begun isFun fn past (.forget a (written read pattern a).next, _) :=
      congrArg answerIf same.symm
    rw [both]
    exact .refl _ past _
  · obtain ⟨n, w, ran, stopped⟩ := data_fails (fn := fn) (P := P)
      (hs := .forget a (written read pattern a).next :: rest) data some left
    refine .of_step ?_
    have nothing : begun isFun fn past (.meet pattern.data v, σ) = .ends := by
      refine ite_eq_right fun ⟨θ, inside⟩ => ?_
      rw [← same] at inside
      obtain ⟨θ', there, -⟩ := inside
      exact left ⟨θ', there⟩
    rw [row_begins, nothing]
    refine .works (k' := 0) ran (.of_step (.ends (.stay w) stopped)) ?_
    push_cast
    rw [zero_add, zero_add]
    exact le_add_self

/-- **The same for a whole let**, with a value that may contain calls, and may be a let itself. -/
theorem direct_let {past : List E} (read : ℕ → Bool) {pattern : Code V} (is : pattern.isPattern = true)
    (val body : Code V) {n : ℕ} {σ : Known V} (some : σ.Nonempty)
    (new : New n (written read pattern n).next σ)
    (data : DataAtTheirTurn (isFun past) (.meet (written read pattern n).visible
      (written read val (written read pattern n).next).visible :: (written read pattern n).goals) σ)
    (others : List (Goal V)) :
    let p := written read pattern n
    let v := written read val p.next
    let b := written read body v.next
    StandsFor (inRows isFun fn P).handingOver (inRows isFun fn P).handingOver 0 past
      (row (.meet pattern.data v.visible :: (v.goals ++ (b.goals ++ others))) σ)
      (row (.meet p.visible v.visible ::
        (p.goals ++ .forget n p.next :: (v.goals ++ (b.goals ++ others)))) σ) :=
  direct_match is some new (fun y inside => ((written_tidy read val _).visible y inside).outside
    (.inl le_rfl)) data _

/-! ### And only then -/

/-- The meaning in which every function only shows that it was called. -/
def showsCalled (e : E) : List E → ℕ → Tm (Names V) → Tm (Names V) → Known V → Row V B S E X :=
  fun _ _ _ _ _ => .shows e .ends

/-- If some goal calls a function when its turn comes, this is shown. -/
theorem call_is_shown {past : List E} {gs hs : List (Goal V)} {σ : Known V} (e : E)
    (not : ¬ DataAtTheirTurn (isFun past) gs σ) :
    ∃ n w w', Quietly ((inRows isFun (showsCalled e) P).handingOver past) n (row (gs ++ hs) σ) w ∧
      (inRows isFun (showsCalled e) P).handingOver past w = .shows e w' := by
  induction gs generalizing σ with
  | nil => exact absurd trivial not
  | cons g gs ih =>
      have calls (called : begun isFun (showsCalled e) past (g, σ) = (.shows e .ends : Row V B S E X)) :
          ∃ n w w', Quietly ((inRows isFun (showsCalled e) P).handingOver past) n
            (row (g :: gs ++ hs) σ) w ∧
              (inRows isFun (showsCalled e) P).handingOver past w = .shows e w' :=
        ⟨1, .andThen (.shows e .ends) (gs ++ hs), .andThen .ends (gs ++ hs),
          .step (by rw [List.cons_append, row_begins, called]) (.stay _), rfl⟩
      have goes (data : begun isFun (showsCalled e) past (g, σ) =
          (answerIf (g.then_ σ) : Row V B S E X))
          (later : ¬ ((g.then_ σ).Nonempty → DataAtTheirTurn (isFun past) gs (g.then_ σ))) :
          ∃ n w w', Quietly ((inRows isFun (showsCalled e) P).handingOver past) n
            (row (g :: gs ++ hs) σ) w ∧
              (inRows isFun (showsCalled e) P).handingOver past w = .shows e w' := by
        obtain ⟨more, not'⟩ := Classical.not_imp.mp later
        obtain ⟨n, w, w', ran, shown⟩ := ih not'
        have answers : begun isFun (showsCalled e) past (g, σ) =
            (.answer (g.then_ σ) : Row V B S E X) := data.trans (ite_eq_left more)
        refine ⟨_, _, .either w' (.andThen .ends (gs ++ hs)),
          (row_answers (P := P) answers).trans (ran.either _), ?_⟩
        exact congrArg (orElse _) shown
      cases g with
      | meet s t => exact goes rfl fun data => not ⟨trivial, data⟩
      | call f args result => exact calls rfl
      | apply y args result =>
          by_cases bound : FunctionNow (isFun past) y σ
          · exact calls (dite_eq_left bound)
          · exact goes (dite_eq_right bound) fun data => not ⟨bound, data⟩
      | forget a b => exact goes rfl fun data => not ⟨trivial, data⟩

/-- A single goal that calls nothing gives one answer, or none. -/
theorem gives_one {past : List E} {g : Goal V} {σ σ' : Known V}
    (data : ∀ past', begun isFun fn past' (g, σ) = answerIf σ') :
    ∃ as, Gives (inRows isFun fn P).handingOver past (row [g] σ) as := by
  by_cases more : σ'.Nonempty
  · have answers : begun isFun fn past (g, σ) = .answer σ' := (data past).trans (ite_eq_left more)
    exact ⟨[σ'], .answers (row_answers answers) rfl fun later _ =>
      .ends (.step (w₁ := .andThen .ends []) rfl (.stay _)) rfl⟩
  · have fails : begun isFun fn past (g, σ) = .ends := (data past).trans (ite_eq_right more)
    exact ⟨[], .ends (row_fails fails) rfl⟩

/-- **And only then.** If a head of the pattern is a function when its turn comes, then there is a meaning of
the functions for which somebody who watches can tell the direct match from the goals: he sees the call,
or he does not. Here nothing comes after the pattern, so there is nothing else to see. -/
theorem direct_match_only_if (e : E) {read : ℕ → Bool} {pattern : Code V} {a : ℕ} {v : Tm (Names V)}
    {σ : Known V} {shown : List (Shown (Known V) E)}
    (not : ¬ DataAtTheirTurn (isFun (effects shown))
      (.meet (written read pattern a).visible v :: (written read pattern a).goals) σ) :
    ∃ fn : List E → ℕ → Tm (Names V) → Tm (Names V) → Known V → Row V B S E X,
      ¬ SameToWhoeverWatches
        ((inRows isFun fn P).machine (inRows isFun fn P).general)
          ⟨shown, row [.meet pattern.data v] σ, none⟩
        ((inRows isFun fn P).machine (inRows isFun fn P).general)
          ⟨shown, row (.meet (written read pattern a).visible v ::
            ((written read pattern a).goals ++ [.forget a (written read pattern a).next])) σ, none⟩ := by
  refine ⟨showsCalled e, fun same => ?_⟩
  obtain ⟨n, w, w', ran, called⟩ := call_is_shown (P := P)
    (hs := [.forget a (written read pattern a).next]) e not
  have next : ((inRows isFun (showsCalled e) P).machine (inRows isFun (showsCalled e) P).general).next
      ⟨shown, w, none⟩ = some ⟨shown ++ [Shown.effect e], w', none⟩ :=
    congrArg (Stand.after shown none) called
  have seen := (same.shown (shown ++ [Shown.effect e])).mpr
    ⟨n + 1, _, Machine.run_trans (ran.run (shown := shown) none) ((Machine.run_one ..).trans next),
      List.prefix_rfl⟩
  obtain ⟨m, c, ran', prefix_⟩ := seen
  obtain ⟨as, gives⟩ := gives_one (isFun := isFun) (fn := showsCalled e) (P := P)
    (past := effects shown) (g := .meet pattern.data v) (σ := σ) fun _ => rfl
  obtain ⟨-, as₁, -, grown⟩ := gives.shows_only ran'
  change shown ++ [.effect e] <+: c.shown at prefix_
  rw [grown, List.prefix_append_right_inj] at prefix_
  rcases as₁ with _ | ⟨x, as₁⟩
  · simp at prefix_
  · rw [List.map_cons, List.cons_prefix_cons] at prefix_
    cases prefix_.1

end Programs

/-! ## A test when the program is compiled -/

/-- Nothing is known of this variable: it may have any value, whatever the others have. -/
def Free (y : Names V) (σ : Known V) : Prop :=
  ∀ θ ∈ σ, ∀ θ', (∀ z, z ≠ y → θ' z = θ z) → θ' ∈ σ

/-- **Each head variable occurs for the first time where it is a head.** `seen` are the variables that have
occurred before, in the order in which the goals come, and `made` those that stand for lists of the pattern
that have been done. -/
def firstTime [DecidableEq V] : List (Names V) → List (Names V) → List (Goal V) → Bool
  | _, _, [] => true
  | seen, made, .meet s t :: gs => firstTime (s.vars ++ (t.vars ++ seen)) made gs
  | seen, made, .apply y args result :: gs =>
      (decide (y ∈ made) || !decide (y ∈ seen)) &&
        firstTime (y :: (args.vars ++ (result.vars ++ seen)))
          (match result with
            | .var r => r :: made
            | _ => made) gs
  | _, _, .call _ _ _ :: _ => false
  | _, _, .forget _ _ :: _ => false

theorem Free.equal {y : Names V} {s t : Tm (Names V)} {σ : Known V} (free : Free y σ) (hs : y ∉ s.vars)
    (ht : y ∉ t.vars) : Free y (equal s t σ) := by
  rintro θ ⟨known, met⟩ θ' same
  refine ⟨free θ known θ' same, ?_⟩
  rw [value_congr fun z inside => same z fun other => hs (other ▸ inside),
    value_congr fun z inside => same z fun other => ht (other ▸ inside)]
  exact met

/-- **The test is enough**, whichever symbols are functions. Of the variables that have not occurred before
the let nothing may be known when it begins; the wanted result, which has met the body before, counts as
something that has occurred. -/
theorem firstTime_data [DecidableEq V] (isFun : ℕ → Bool) {gs : List (Goal V)}
    {seen made : List (Names V)} {σ : Known V} (test : firstTime seen made gs = true)
    (free : ∀ y, y ∉ seen → Free y σ) (lists : ∀ r ∈ made, ∀ θ ∈ σ, ∃ s t, θ r = .app s t)
    (some : σ.Nonempty) : DataAtTheirTurn isFun gs σ := by
  classical
  induction gs generalizing seen made σ with
  | nil => trivial
  | cons g gs ih =>
      cases g with
      | call => cases test
      | forget => cases test
      | meet s t =>
          refine ⟨trivial, fun more => ih test (fun y fresh => ?_) (fun r member θ inside =>
            lists r member θ inside.1) more⟩
          simp only [List.mem_append, not_or] at fresh
          exact (free y fresh.2.2).equal fresh.1 fresh.2.1
      | apply y args result =>
          simp only [firstTime, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            Bool.not_eq_true', decide_eq_false_iff_not] at test
          obtain ⟨first, others⟩ := test
          refine ⟨?_, fun more => ih others (fun z fresh => ?_) ?_ more⟩
          · rintro ⟨f, -, bound⟩
            obtain ⟨θ, inside⟩ := some
            rcases first with made' | new
            · obtain ⟨s, t, shape⟩ := lists y made' θ inside
              rw [bound θ inside] at shape
              cases shape
            · have there := free y new θ inside (Function.update θ y (.app nil nil)) fun z other =>
                Function.update_of_ne other _ _
              have same := bound _ there
              rw [Function.update_self] at same
              cases same
          · simp only [List.mem_cons, List.mem_append, not_or] at fresh
            refine (free z fresh.2.2.2).equal fresh.2.2.1 fun inside => ?_
            rcases List.mem_cons.mp inside with same | inside
            · exact fresh.1 same
            · exact fresh.2.1 inside
          · intro r member θ inside
            cases result with
            | var r' =>
                rcases List.mem_cons.mp member with rfl | member
                · exact ⟨_, _, inside.2⟩
                · exact lists r member θ inside.1
            | sym c => exact lists r member θ inside.1
            | app s t => exact lists r member θ inside.1

end Mettapedia.Machines.MixedExecution.LetPatterns
