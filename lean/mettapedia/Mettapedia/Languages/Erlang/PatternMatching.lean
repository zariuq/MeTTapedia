module

public import Mettapedia.Languages.Erlang.Primitives

/-! Core patterns bind a vector in source order. Pinned slots refer to the
outer environment and are not rebound. Guards are evaluated separately by
the sequential machine; a successful pattern does not choose a clause until
its guard returns the atom true.

Literals and pinned variables match by data equality (`sameData`), the
comparison `==` makes: where it needs the identity profile (two closures), so
does the match, reported as an internal diagnostic. Erlang fixes no order
for the tests of a pattern, so the parts of a pattern combine without one
(`both`): a part that does not match makes the whole not match, whatever the
other parts need; otherwise a part needing the profile makes the whole need
it. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang

/-- **The match of two parts of a pattern**, in no order: no match if either does not match; otherwise the profile
diagnostic of either; otherwise the bindings of both, the first part's first. -/
def both : Except InternalError (Option (List Value)) → Except InternalError (Option (List Value)) →
    Except InternalError (Option (List Value))
  | .ok (some first), .ok (some second) => .ok (some (first ++ second))
  | .ok none, _ => .ok none
  | _, .ok none => .ok none
  | .error error, _ => .error error
  | _, .error error => .error error

mutual
  def matchPattern (environment : Environment) :
      MatchPattern → Value → Except InternalError (Option (List Value))
    | .bind, value => .ok (some [value])
    | .wildcard, _ => .ok (some [])
    | .literal expected, value => (sameData (.literal expected) value).map fun same => if same then some [] else none
    | .pinned index, value => match environment[index]? with
      | none => .ok none
      | some existing => (sameData existing value).map fun same => if same then some [] else none
    | .alias pattern, value => (matchPattern environment pattern value).map (·.map (value :: ·))
    | .tuple patterns, .tuple values => matchFields environment patterns values
    | .cons head tail, .cons first rest =>
        both (matchPattern environment head first) (matchPattern environment tail rest)
    | _, _ => .ok none

  def matchFields (environment : Environment) :
      List MatchPattern → List Value → Except InternalError (Option (List Value))
    | [], [] => .ok (some [])
    | pattern :: rest, value :: tail => both (matchPattern environment pattern value)
        (matchFields environment rest tail)
    | _, _ => .ok none
end

mutual
  /-- **A pattern with its pinned variables erased** to wildcards. It binds what the pattern binds, and matching it
  never compares a closure by identity. -/
  def MatchPattern.erasePins : MatchPattern → MatchPattern
    | .pinned _ => .wildcard
    | .alias inner => .alias inner.erasePins
    | .tuple fields => .tuple (MatchPattern.erasePinsFields fields)
    | .cons head tail => .cons head.erasePins tail.erasePins
    | .bind => .bind
    | .wildcard => .wildcard
    | .literal datum => .literal datum

  /-- A vector of patterns with their pinned variables erased. -/
  def MatchPattern.erasePinsFields : List MatchPattern → List MatchPattern
    | [] => []
    | pattern :: rest => pattern.erasePins :: MatchPattern.erasePinsFields rest
end

theorem match_pinned_success {environment : Environment} {index : Nat} {existing value : Value}
    (found : environment[index]? = some existing) (same : sameData existing value = .ok true) :
    matchPattern environment (.pinned index) value = .ok (some []) := by
  simp [matchPattern, found, same, Except.map]

theorem match_pinned_failure {environment : Environment} {index : Nat} {existing value : Value}
    (found : environment[index]? = some existing) (different : sameData existing value = .ok false) :
    matchPattern environment (.pinned index) value = .ok none := by
  simp [matchPattern, found, different, Except.map]

theorem match_alias {environment : Environment} {pattern : MatchPattern} {value : Value} {bindings : List Value}
    (matched : matchPattern environment pattern value = .ok (some bindings)) :
    matchPattern environment (.alias pattern) value = .ok (some (value :: bindings)) := by
  simp [matchPattern, matched, Except.map]

@[simp] theorem both_none_left (second : Except InternalError (Option (List Value))) : both (.ok none) second
    = .ok none := by
  cases second with
  | error _ => rfl
  | ok found => cases found <;> rfl

@[simp] theorem both_none_right (first : Except InternalError (Option (List Value))) : both first (.ok none)
    = .ok none := by
  cases first with
  | error _ => rfl
  | ok found => cases found <;> rfl

/-- When `both` binds, both parts bound. -/
theorem both_isOk_some {first second : Except InternalError (Option (List Value))} {bindings : List Value}
    (matched : both first second = .ok (some bindings)) :
    ∃ a b, first = .ok (some a) ∧ second = .ok (some b) ∧ bindings = a ++ b := by
  rcases first with _ | (_ | a) <;> rcases second with _ | (_ | b) <;> simp [both] at matched
  exact ⟨a, b, rfl, rfl, matched.symm⟩

end Mettapedia.Languages.Erlang
