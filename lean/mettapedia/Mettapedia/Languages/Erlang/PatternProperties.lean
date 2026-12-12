module

public import Mettapedia.Languages.Erlang.PatternMatching

/-! Successful Core patterns supply exactly their declared number of fresh
slots. Pinned outer slots supply none; aliases supply the whole value before
the inner pattern's bindings. A pinned slot matches only its own binding. This source property does not assume the
shared GSLT matcher or frontend lowering. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang

theorem matchPattern_binding_count (environment : Environment) (pattern : MatchPattern) :
    ∀ (value : Value) (bindings : List Value),
      matchPattern environment pattern value = .ok (some bindings) → bindings.length = pattern.binders := by
  refine MatchPattern.rec
    (motive_1 := fun pattern => ∀ (value : Value) (bindings : List Value),
      matchPattern environment pattern value = .ok (some bindings) → bindings.length = pattern.binders)
    (motive_2 := fun patterns => ∀ (values : List Value) (bindings : List Value),
      matchFields environment patterns values = .ok (some bindings) →
        bindings.length = (patterns.map MatchPattern.binders).sum)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ pattern
  · intro value bindings matched
    simp only [matchPattern, Except.ok.injEq, Option.some.injEq] at matched
    subst matched
    simp [MatchPattern.binders]
  · intro value bindings matched
    simp only [matchPattern, Except.ok.injEq, Option.some.injEq] at matched
    subst matched
    simp [MatchPattern.binders]
  · intro expected value bindings matched
    simp only [matchPattern] at matched
    cases same : sameData (.literal expected) value with
    | error _ => simp [same, Except.map] at matched
    | ok b =>
        cases b <;> simp [same, Except.map] at matched
        subst matched
        simp [MatchPattern.binders]
  · intro index value bindings matched
    simp only [matchPattern] at matched
    cases found : environment[index]? with
    | none => simp [found] at matched
    | some existing =>
        cases same : sameData existing value with
        | error _ => simp [found, same, Except.map] at matched
        | ok b =>
            cases b <;> simp [found, same, Except.map] at matched
            subst matched
            simp [MatchPattern.binders]
  · intro pattern ih value bindings matched
    simp only [matchPattern] at matched
    cases found : matchPattern environment pattern value with
    | error _ => simp [found, Except.map] at matched
    | ok inner =>
        cases inner with
        | none => simp [found, Except.map] at matched
        | some inner =>
            simp only [found, Except.map, Option.map_some, Except.ok.injEq, Option.some.injEq] at matched
            subst matched
            simpa [MatchPattern.binders, Nat.add_comm] using congrArg Nat.succ (ih value inner found)
  · intro fields ih value bindings matched
    cases value
    case tuple actual => simpa only [MatchPattern.binders] using ih actual bindings matched
    all_goals simp [matchPattern] at matched
  · intro head tail firstIH restIH value bindings matched
    cases value
    case cons first rest =>
      simp only [matchPattern] at matched
      obtain ⟨a, b, firstMatch, restMatch, rfl⟩ := both_isOk_some matched
      rw [List.length_append, firstIH first _ firstMatch, restIH rest _ restMatch]
      simp [MatchPattern.binders]
    all_goals simp [matchPattern] at matched
  · intro values bindings matched
    cases values <;> simp [matchFields] at matched
    subst matched
    rfl
  · intro pattern rest firstIH restIH values bindings matched
    cases values with
    | nil => simp [matchFields] at matched
    | cons first tail =>
        simp only [matchFields] at matched
        obtain ⟨a, b, firstMatch, restMatch, rfl⟩ := both_isOk_some matched
        rw [List.length_append, firstIH first _ firstMatch, restIH tail _ restMatch]
        rfl

theorem matchFields_binding_count (environment : Environment) (patterns : List MatchPattern)
    (values bindings : List Value) (matched : matchFields environment patterns values = .ok (some bindings)) :
    bindings.length = (patterns.map MatchPattern.binders).sum := by
  simpa only [MatchPattern.binders] using
    matchPattern_binding_count environment (.tuple patterns) (.tuple values) bindings matched

/-- Literal equality is decided equality. -/
theorem literal_beq (a b : Literal) : (a == b) = decide (a = b) := by
  rcases a with x | i | _ <;> rcases b with y | j | _
  · show (x == y) = decide (Literal.atom x = .atom y)
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, Literal.atom.injEq]
  · rfl
  · rfl
  · rfl
  · show (i == j) = decide (Literal.integer i = .integer j)
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, Literal.integer.injEq]
  all_goals rfl

theorem sameBoth_true {x y : Except InternalError Bool} : sameBoth x y = .ok true ↔ x = .ok true ∧ y = .ok true := by
  rcases x with e | (_ | _) <;> rcases y with f | (_ | _) <;> simp [sameBoth]

theorem sameBoth_error {x y : Except InternalError Bool} {e : InternalError} (failed : sameBoth x y = .error e) :
    x = .error e ∨ y = .error e := by
  rcases x with e' | (_ | _) <;> rcases y with f | (_ | _) <;> simp [sameBoth] at failed ⊢ <;> simp [failed]

/-- Data equality answers yes only for equal values. -/
theorem sameData_true (v : Value) : ∀ w, sameData v w = .ok true → v = w := by
  refine Value.rec
    (motive_1 := fun v => ∀ w, sameData v w = .ok true → v = w)
    (motive_2 := fun vs => ∀ ws, sameFields vs ws = .ok true → vs = ws) ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro literal w same
    cases w with
    | literal other =>
        simp only [sameData, Except.ok.injEq, literal_beq, decide_eq_true_eq] at same
        rw [same]
    | _ => simp [sameData] at same
  · intro identity w same
    cases w with
    | pid other => simpa [sameData] using same
    | _ => simp [sameData] at same
  · intro fields ih w same
    cases w with
    | tuple others => simp only [sameData] at same; rw [ih others same]
    | _ => simp [sameData] at same
  · intro head tail headIH tailIH w same
    cases w with
    | cons first rest =>
        simp only [sameData] at same
        obtain ⟨heads, tails⟩ := sameBoth_true.mp same
        rw [headIH first heads, tailIH rest tails]
    | _ => simp [sameData] at same
  · intro arity function captured ih w same
    cases w with
    | closure otherArity other rest =>
        simp only [sameData] at same
        split at same
        · exact (Value.sameTerm_eq_true_iff _ _).mp ‹_›
        · cases same
    | _ => simp [sameData] at same
  · intro ws same
    cases ws <;> simp [sameFields] at same
    rfl
  · intro head tail headIH tailIH ws same
    cases ws with
    | nil => simp [sameFields] at same
    | cons first rest =>
        simp only [sameFields] at same
        obtain ⟨heads, tails⟩ := sameBoth_true.mp same
        rw [headIH first heads, tailIH rest tails]

/-- A pinned variable matches exactly when data equality says its binding is the value; then they are equal. -/
theorem match_pinned_iff (environment : Environment) (index : Nat) (value : Value) :
    matchPattern environment (.pinned index) value = .ok (some []) ↔
      ∃ existing, environment[index]? = some existing ∧ sameData existing value = .ok true := by
  simp only [matchPattern]
  cases found : environment[index]? with
  | none => simp
  | some existing =>
      simp only [Option.some.injEq, exists_eq_left']
      cases same : sameData existing value with
      | error _ => simp [Except.map]
      | ok b => cases b <;> simp [Except.map]

theorem match_pinned_equal {environment : Environment} {index : Nat} {value : Value}
    (matched : matchPattern environment (.pinned index) value = .ok (some [])) : environment[index]? = some value := by
  obtain ⟨existing, found, same⟩ := (match_pinned_iff environment index value).mp matched
  rw [found, sameData_true existing value same]

/-- Data equality of a literal never needs the identity profile. -/
theorem sameData_literal (datum : Literal) (v : Value) : ∃ b, sameData (.literal datum) v = .ok b := by
  cases v <;> simp [sameData]

/-- The only diagnostic of data equality is that the identity profile is required. -/
theorem sameData_error (v : Value) : ∀ w e, sameData v w = .error e → ∃ l r, e = .comparisonProfileRequired l r := by
  refine Value.rec
    (motive_1 := fun v => ∀ w e, sameData v w = .error e → ∃ l r, e = .comparisonProfileRequired l r)
    (motive_2 := fun vs => ∀ ws e, sameFields vs ws = .error e → ∃ l r, e = .comparisonProfileRequired l r)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro literal w e failed
    cases w <;> simp [sameData] at failed
  · intro identity w e failed
    cases w <;> simp [sameData] at failed
  · intro fields ih w e failed
    cases w <;> simp [sameData] at failed
    exact ih _ e failed
  · intro head tail headIH tailIH w e failed
    cases w with
    | cons first rest =>
        simp only [sameData] at failed
        rcases sameBoth_error failed with heads | tails
        · exact headIH first e heads
        · exact tailIH rest e tails
    | _ => simp [sameData] at failed
  · intro arity function captured ih w e failed
    cases w with
    | closure otherArity other rest =>
        simp only [sameData] at failed
        split at failed
        · cases failed
        · cases failed
          exact ⟨_, _, rfl⟩
    | _ => simp [sameData] at failed
  · intro ws e failed
    cases ws <;> simp [sameFields] at failed
  · intro head tail headIH tailIH ws e failed
    cases ws with
    | nil => simp [sameFields] at failed
    | cons first rest =>
        simp only [sameFields] at failed
        rcases sameBoth_error failed with heads | tails
        · exact headIH first e heads
        · exact tailIH rest e tails

theorem matchPattern_literal_literal (environment : Environment) (expected actual : Literal) :
    matchPattern environment (.literal expected) (.literal actual) =
      .ok (if expected = actual then some [] else none) := by
  simp only [matchPattern, sameData, literal_beq, Except.map]
  by_cases same : expected = actual <;> simp [same]

theorem matchPattern_literal_other (environment : Environment) (expected : Literal) (v : Value)
    (other : ∀ actual, v ≠ .literal actual) : matchPattern environment (.literal expected) v = .ok none := by
  cases v with
  | literal actual => exact absurd rfl (other actual)
  | _ => simp [matchPattern, sameData, Except.map]

end Mettapedia.Languages.Erlang
