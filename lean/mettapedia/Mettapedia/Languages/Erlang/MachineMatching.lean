module

public import Mettapedia.Languages.Erlang.MachineUtilities

/-!
# The machine's matching judgments

Match and MatchFields interpret encoded patterns (`matchPattern`, `matchFields`), the program's patterns as data: one
arm per pattern constructor, the value's constructor asked only by tuple and cons patterns. Literals and pinned
variables ask the data equality of the primitives module (`ErSameData`, `sameData`), the comparison `==` makes, so the
two read the identity profile alike. Both combines the matches of two parts of a pattern in no order (`both`). Each is a
dispatch group whose first match computes its function (`…_dispatches`), whose arms are sound (`…_sound`) and whose
lowered rules make every step relation closed under the groups and the primitives module answer it (`…_complete`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang.MachineJudgments

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control
open TermEncoding
open Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic (node nibble word orderIs lexQ)
open Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives (decision sameDataQ sameIs sameAs sameProfile sameResult)

/-! ## Yes premises and the first match -/

/-- A premise asking a decision that must be yes. -/
def yesThat (reads : List Nat) (ask : List (Option Pattern) → Pattern) : Premise machine Pattern :=
  ⟨reads, ask, .decision, .con "ErYes" []⟩

theorem run_yes {p : Premise machine Pattern} {rest : List (Premise machine Pattern)} {σ : List Pattern}
    (answered : answer (p.ask σ) = some (decision true)) (yes : p.shape = .con "ErYes" []) :
    run answer (p :: rest) σ = run answer rest σ := by
  have fitted : p.shape.binds (V := terms) (decision true) = some [] := by rw [yes]; rfl
  exact Eq.trans (run_fit (V := terms) answer answered fitted) (congrArg (run answer rest) (List.append_nil σ))

theorem run_no {p : Premise machine Pattern} {rest : List (Premise machine Pattern)} {σ : List Pattern}
    (answered : answer (p.ask σ) = some (decision false)) (yes : p.shape = .con "ErYes" []) :
    run answer (p :: rest) σ = .fails := by
  have unfitted : p.shape.binds (V := terms) (decision false) = none := by rw [yes]; rfl
  exact run_misfit (V := terms) answer answered unfitted

theorem yesThat_sound {reads : List Nat} {ask : List (Option Pattern) → Pattern}
    (conforming : ∀ xs a, answer (ask xs) = some a → Conforms values .decision a) :
    (yesThat reads ask).Sound machineValues answer :=
  ⟨by show WellSorted values .decision (.con "ErYes" []); sorted, conforming⟩

/-- Skip the arms whose shapes do not fit. -/
macro "skip_arms" : tactic => `(tactic| repeat (refine (firstMatch_skip (V := terms) answer rfl).trans ?_))

/-- Skip to an arm whose shape fits and whose premises fail, and pass it. -/
macro "pass_arm " arm:term:max σ:term:max ran:term:max : tactic =>
  `(tactic| (skip_arms
             refine (firstMatch_pass (V := terms) (arm := $arm) (σ := $σ) answer ?_ $ran).trans ?_
             · rfl))

/-- Skip to a catch-all arm without premises and fire it. -/
macro "catch_all " arm:term:max : tactic =>
  `(tactic| (skip_arms
             exact firstMatch_fire (V := terms) (arm := $arm) answer rfl (run_nil (V := terms) answer _)))

/-- The question of a premise on known bindings is its question. -/
theorem asked_head {step : Pattern → Pattern → Prop} {p : Premise machine Pattern} {σ : List Pattern}
    (first : Agrees step (p.ask σ)) : ∀ q, p.question? (σ.map some) = some q → Agrees step q := by
  intro q asked
  rw [Premise.question?_map_some] at asked
  cases asked
  exact first

/-- One premise without holes asked, then the rest. The question is named, so the premise is found from the goal. -/
theorem asked_closed {step : Pattern → Pattern → Prop} {p : Premise machine Pattern}
    {ps : List (Premise machine Pattern)} {σ : List Pattern} {q : Pattern} (first : Agrees step q)
    (rest : AskedWithin answer (Agrees step) ps (σ.map some)) (holeFree : p.shape.holeCount = 0 := by rfl)
    (asked : p.ask σ = q := by rfl) : AskedWithin answer (Agrees step) (p :: ps) (σ.map some) := by
  subst asked
  refine ⟨asked_head first, ?_⟩
  rw [stepPremise_closed answer holeFree, List.append_nil]
  exact rest

/-! ## Premises of the matching groups -/

/-- A premise whose answer must be bindings, which it binds. -/
def boundThat (reads : List Nat) (ask : List (Option Pattern) → Pattern) : Premise machine Pattern :=
  ⟨reads, ask, .matched, .con "ErBound" [.hole]⟩

/-- A premise whose answer must be that data equality holds. -/
def sameYes (reads : List Nat) (ask : List (Option Pattern) → Pattern) : Premise machine Pattern :=
  ⟨reads, ask, .sameJ, .con "ErSameIs" [.con "ErSameAs" [.con "ErYes" []]]⟩

/-- A premise whose answer must be that data equality needs the identity profile, binding the two values. -/
def sameNeedsProfile (reads : List Nat) (ask : List (Option Pattern) → Pattern) : Premise machine Pattern :=
  ⟨reads, ask, .sameJ, .con "ErSameIs" [.con "ErSameProfileRequired" [.hole, .hole]]⟩

theorem run_bound {p : Premise machine Pattern} {rest : List (Premise machine Pattern)} {σ : List Pattern}
    {bs : List Value} (answered : answer (p.ask σ) = some (matchedA (.ok (some bs))))
    (shape : p.shape = .con "ErBound" [.hole]) :
    run answer (p :: rest) σ = run answer rest (σ ++ [TermEncoding.values bs]) := by
  have fitted : p.shape.binds (V := terms) (matchedA (.ok (some bs))) = some [TermEncoding.values bs] := by
    rw [shape]; rfl
  exact run_fit (V := terms) answer answered fitted

theorem run_unbound {p : Premise machine Pattern} {rest : List (Premise machine Pattern)} {σ : List Pattern}
    {found : Except InternalError (Option (List Value))} (answered : answer (p.ask σ) = some (matchedA found))
    (unbound : ∀ bs, found ≠ .ok (some bs)) (shape : p.shape = .con "ErBound" [.hole]) :
    run answer (p :: rest) σ = .fails := by
  have unfitted : p.shape.binds (V := terms) (matchedA found) = none := by
    rw [shape]
    rcases found with e | (_ | bs)
    · rfl
    · rfl
    · exact absurd rfl (unbound bs)
  exact run_misfit (V := terms) answer answered unfitted

theorem run_found {p : Premise machine Pattern} {rest : List (Premise machine Pattern)} {σ : List Pattern}
    {v : Value} (answered : answer (p.ask σ) = some (lookupA (some v))) (shape : p.shape = .con "ErFound" [.hole]) :
    run answer (p :: rest) σ = run answer rest (σ ++ [value v]) := by
  have fitted : p.shape.binds (V := terms) (lookupA (some v)) = some [value v] := by rw [shape]; rfl
  exact run_fit (V := terms) answer answered fitted

theorem run_missing {p : Premise machine Pattern} {rest : List (Premise machine Pattern)} {σ : List Pattern}
    (answered : answer (p.ask σ) = some (lookupA none)) (shape : p.shape = .con "ErFound" [.hole]) :
    run answer (p :: rest) σ = .fails := by
  have unfitted : p.shape.binds (V := terms) (lookupA none) = none := by rw [shape]; rfl
  exact run_misfit (V := terms) answer answered unfitted

theorem run_hole {p : Premise machine Pattern} {rest : List (Premise machine Pattern)} {σ : List Pattern}
    {a : Pattern} (answered : answer (p.ask σ) = some a) (shape : p.shape = .hole) :
    run answer (p :: rest) σ = run answer rest (σ ++ [a]) := by
  have fitted : p.shape.binds (V := terms) a = some [a] := by rw [shape]; rfl
  exact run_fit (V := terms) answer answered fitted

theorem run_same {p : Premise machine Pattern} {rest : List (Premise machine Pattern)} {σ : List Pattern}
    (answered : answer (p.ask σ) = some (sameIs (sameResult (.ok true))))
    (shape : p.shape = .con "ErSameIs" [.con "ErSameAs" [.con "ErYes" []]]) :
    run answer (p :: rest) σ = run answer rest σ := by
  have fitted : p.shape.binds (V := terms) (sameIs (sameResult (.ok true))) = some [] := by rw [shape]; rfl
  exact Eq.trans (run_fit (V := terms) answer answered fitted) (congrArg (run answer rest) (List.append_nil σ))

theorem run_notSame {p : Premise machine Pattern} {rest : List (Premise machine Pattern)} {σ : List Pattern}
    {result : Except InternalError Bool} (answered : answer (p.ask σ) = some (sameIs (sameResult result)))
    (differ : result ≠ .ok true) (shape : p.shape = .con "ErSameIs" [.con "ErSameAs" [.con "ErYes" []]]) :
    run answer (p :: rest) σ = .fails := by
  have unfitted : p.shape.binds (V := terms) (sameIs (sameResult result)) = none := by
    rw [shape]
    rcases result with e | (_ | _)
    · cases e <;> rfl
    · rfl
    · exact absurd rfl differ
  exact run_misfit (V := terms) answer answered unfitted

theorem answer_sameData_of {v w : Value} {result : Except InternalError Bool} (same : sameData v w = result) :
    answer (sameDataQ (value v) (value w)) = some (sameIs (sameResult result)) := by rw [answer_sameData, same]

theorem answer_match_of {env : Environment} {p : MatchPattern} {v : Value}
    {found : Except InternalError (Option (List Value))} (matched : Erlang.matchPattern env p v = found) :
    answer (matchQ (TermEncoding.matchPattern p) (value v) (TermEncoding.environment env)) = some (matchedA found) := by
  rw [answer_match, matched]

theorem answer_matchFields_of {env : Environment} {ps : List MatchPattern} {vs : List Value}
    {found : Except InternalError (Option (List Value))} (matched : matchFields env ps vs = found) :
    answer (matchFieldsQ (matchPatterns ps) (TermEncoding.values vs) (TermEncoding.environment env)) =
      some (matchedA found) := by
  rw [answer_matchFields, matched]

theorem answer_lookup_of {env : Environment} {i : Nat} {found : Option Value} (looked : env[i]? = found) :
    answer (lookupQ (TermEncoding.environment env) (count i)) = some (lookupA found) := by
  rw [answer_lookup, looked]

/-! ## Both -/

/-- Both parts bound: the bindings of the first, then of the second. -/
def bothBound : MArm :=
  ⟨"BothBound", .con "ErBoth" [.con "ErBound" [.hole], .con "ErBound" [.hole]],
    [⟨[0, 1], fun xs => appendQ (read xs 0) (read xs 1), .values, .hole⟩], fun σ => node "ErBound" [bound σ 2]⟩

/-- `ErBoth(ErNoMatch, _) ~> ErNoMatch`. -/
def bothNoneFirst : MArm :=
  ⟨"BothNoneFirst", .con "ErBoth" [.con "ErNoMatch" [], .hole], [], fun _ => node "ErNoMatch"⟩

/-- `ErBoth(_, ErNoMatch) ~> ErNoMatch`. -/
def bothNoneSecond : MArm :=
  ⟨"BothNoneSecond", .con "ErBoth" [.hole, .con "ErNoMatch" []], [], fun _ => node "ErNoMatch"⟩

/-- `ErBoth(ErMatchInvalid(d), _) ~> ErMatchInvalid(d)`. -/
def bothInvalidFirst : MArm :=
  ⟨"BothInvalidFirst", .con "ErBoth" [.con "ErMatchInvalid" [.hole], .hole], [],
    fun σ => node "ErMatchInvalid" [bound σ 0]⟩

/-- `ErBoth(_, ErMatchInvalid(d)) ~> ErMatchInvalid(d)`. -/
def bothInvalidSecond : MArm :=
  ⟨"BothInvalidSecond", .con "ErBoth" [.hole, .con "ErMatchInvalid" [.hole]], [],
    fun σ => node "ErMatchInvalid" [bound σ 1]⟩

/-- **The match of two parts of a pattern, in no order** (`both`). -/
def bothGroup : Group machine String :=
  ⟨"ErBoth", [bothBound, bothNoneFirst, bothNoneSecond, bothInvalidFirst, bothInvalidSecond]⟩

theorem both_dispatches (x y : Except InternalError (Option (List Value))) : ∃ label,
    firstMatch answer bothGroup.arms (bothQ (matchedA x) (matchedA y)) = .dispatched label (matchedA (both x y)) := by
  show ∃ label, firstMatch answer [bothBound, bothNoneFirst, bothNoneSecond, bothInvalidFirst, bothInvalidSecond] _ = _
  rcases x with e | (_ | a) <;> rcases y with f | (_ | b)
  · exact ⟨"BothInvalidFirst", rfl⟩
  · exact ⟨"BothNoneSecond", rfl⟩
  · exact ⟨"BothInvalidFirst", rfl⟩
  · exact ⟨"BothNoneFirst", rfl⟩
  · exact ⟨"BothNoneFirst", rfl⟩
  · exact ⟨"BothNoneFirst", rfl⟩
  · exact ⟨"BothInvalidSecond", rfl⟩
  · exact ⟨"BothNoneSecond", rfl⟩
  · exact ⟨"BothBound", by
      fire_arm bothBound [TermEncoding.values a, TermEncoding.values b] (run_one (answer_append a b) rfl)⟩

theorem both_sound : ∀ arm ∈ bothGroup.arms, arm.Sound machineValues answer "ErBoth" := by
  intro arm member
  simp only [bothGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [bothBound, List.mem_singleton] at premise
    subst premise
    exact ⟨.hole, fun σ a answered => append_conforms answered⟩
  all_goals exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩

/-! ## Match and MatchFields -/

/-- `ErMatch(ErPBind, v, _) ~> ErBound([v])`. -/
def matchBind : MArm :=
  ⟨"MatchBind", .con "ErMatch" [.con "ErPBind" [], .hole, .hole], [],
    fun σ => node "ErBound" [node "ErValuesCons" [bound σ 0, node "ErValuesNil"]]⟩

/-- `ErMatch(ErPWildcard, _, _) ~> ErBound([])`. -/
def matchWildcard : MArm :=
  ⟨"MatchWildcard", .con "ErMatch" [.con "ErPWildcard" [], .hole, .hole], [], fun _ =>
      node "ErBound" [node "ErValuesNil"]⟩

/-- A literal pattern matches a value equal to it as data, binding nothing. -/
def matchLiteral : MArm :=
  ⟨"MatchLiteral", .con "ErMatch" [.con "ErPLiteral" [.hole], .hole, .hole],
    [sameYes [0, 1] fun xs => sameDataQ (read xs 0) (read xs 1)], fun _ => node "ErBound" [node "ErValuesNil"]⟩

/-- A pinned variable matches a value equal to its binding as data, binding nothing. -/
def matchPinned : MArm :=
  ⟨"MatchPinned", .con "ErMatch" [.con "ErPPinned" [.hole], .hole, .hole],
    [⟨[2, 0], fun xs => lookupQ (read xs 0) (read xs 1), .lookup, .con "ErFound" [.hole]⟩,
      sameYes [3, 1] fun xs => sameDataQ (read xs 0) (read xs 1)], fun _ => node "ErBound" [node "ErValuesNil"]⟩

/-- Where data equality of the binding and the value needs the identity profile, so does the match. -/
def matchPinnedProfile : MArm :=
  ⟨"MatchPinnedProfile", .con "ErMatch" [.con "ErPPinned" [.hole], .hole, .hole],
    [⟨[2, 0], fun xs => lookupQ (read xs 0) (read xs 1), .lookup, .con "ErFound" [.hole]⟩,
      sameNeedsProfile [3, 1] fun xs => sameDataQ (read xs 0) (read xs 1)],
    fun σ => node "ErMatchInvalid" [node "ErComparisonProfileRequired" [bound σ 4, bound σ 5]]⟩

/-- An alias binds the value before the inner pattern's bindings. -/
def matchAlias : MArm :=
  ⟨"MatchAlias", .con "ErMatch" [.con "ErPAlias" [.hole], .hole, .hole],
    [boundThat [0, 1, 2] fun xs => matchQ (read xs 0) (read xs 1) (read xs 2)],
    fun σ => node "ErBound" [node "ErValuesCons" [bound σ 1, bound σ 3]]⟩

/-- An alias whose inner pattern binds nothing answers as the inner pattern does. -/
def matchAliasOther : MArm :=
  ⟨"MatchAliasOther", .con "ErMatch" [.con "ErPAlias" [.hole], .hole, .hole],
    [⟨[0, 1, 2], fun xs => matchQ (read xs 0) (read xs 1) (read xs 2), .matched, .hole⟩], fun σ => bound σ 3⟩

/-- A tuple pattern matches a tuple field by field. -/
def matchTuple : MArm :=
  ⟨"MatchTuple", .con "ErMatch" [.con "ErPTuple" [.hole], .con "ErTuple" [.hole], .hole],
    [⟨[0, 1, 2], fun xs => matchFieldsQ (read xs 0) (read xs 1) (read xs 2), .matched, .hole⟩], fun σ => bound σ 3⟩

/-- A cons pattern matches a cons: the head and the tail, combined in no order. -/
def matchCons : MArm :=
  ⟨"MatchCons", .con "ErMatch" [.con "ErPCons" [.hole, .hole], .con "ErCons" [.hole, .hole], .hole],
    [⟨[0, 2, 4], fun xs => matchQ (read xs 0) (read xs 1) (read xs 2), .matched, .hole⟩,
      ⟨[1, 3, 4], fun xs => matchQ (read xs 0) (read xs 1) (read xs 2), .matched, .hole⟩,
      ⟨[5, 6], fun xs => bothQ (read xs 0) (read xs 1), .matched, .hole⟩], fun σ => bound σ 7⟩

/-- `ErMatch(_, _, _) ~> ErNoMatch`. -/
def noMatch : MArm := ⟨"NoMatch", .con "ErMatch" [.hole, .hole, .hole], [], fun _ => node "ErNoMatch"⟩

/-- **Matching a pattern against a value** (`matchPattern`), the program's patterns as data. -/
def matchGroup : Group machine String :=
  ⟨"ErMatch", [matchBind, matchWildcard, matchLiteral, matchPinned, matchPinnedProfile, matchAlias, matchAliasOther,
    matchTuple, matchCons, noMatch]⟩

/-- `ErMatchFields(ErPatternsNil, ErValuesNil, _) ~> ErBound([])`. -/
def matchFieldsNil : MArm :=
  ⟨"MatchFieldsNil", .con "ErMatchFields" [.con "ErPatternsNil" [], .con "ErValuesNil" [], .hole], [],
    fun _ => node "ErBound" [node "ErValuesNil"]⟩

/-- Patterns match values position by position: the first position and the rest, combined in no order. -/
def matchFieldsCons : MArm :=
  ⟨"MatchFieldsCons", .con "ErMatchFields" [.con "ErPatternsCons" [.hole, .hole], .con "ErValuesCons" [.hole, .hole],
      .hole],
    [⟨[0, 2, 4], fun xs => matchQ (read xs 0) (read xs 1) (read xs 2), .matched, .hole⟩,
      ⟨[1, 3, 4], fun xs => matchFieldsQ (read xs 0) (read xs 1) (read xs 2), .matched, .hole⟩,
      ⟨[5, 6], fun xs => bothQ (read xs 0) (read xs 1), .matched, .hole⟩], fun σ => bound σ 7⟩

/-- `ErMatchFields(_, _, _) ~> ErNoMatch`. -/
def noMatchFields : MArm := ⟨"NoMatchFields", .con "ErMatchFields" [.hole, .hole, .hole], [], fun _ => node "ErNoMatch"⟩

/-- **Matching patterns against values position by position** (`matchFields`). -/
def matchFieldsGroup : Group machine String := ⟨"ErMatchFields", [matchFieldsNil, matchFieldsCons, noMatchFields]⟩

theorem match_dispatches (env : Environment) (p : MatchPattern) (v : Value) : ∃ label,
    firstMatch answer matchGroup.arms (matchQ (TermEncoding.matchPattern p) (value v) (TermEncoding.environment env)) =
      .dispatched label (matchedA (Erlang.matchPattern env p v)) := by
  show ∃ label, firstMatch answer [matchBind, matchWildcard, matchLiteral, matchPinned, matchPinnedProfile, matchAlias,
    matchAliasOther, matchTuple, matchCons, noMatch] _ = _
  cases p with
  | bind => exact ⟨"MatchBind", rfl⟩
  | wildcard => exact ⟨"MatchWildcard", rfl⟩
  | literal datum =>
      obtain ⟨b, same⟩ := sameData_literal datum v
      have matched : Erlang.matchPattern env (.literal datum) v = .ok (if b then some [] else none) := by
        simp [Erlang.matchPattern, same, Except.map]
      rw [matched]
      cases b
      · exact ⟨"NoMatch", by
          pass_arm matchLiteral [TermEncoding.literal datum, value v, TermEncoding.environment env]
            (run_notSame (answer_sameData_of same) (by simp) rfl)
          catch_all noMatch⟩
      · exact ⟨"MatchLiteral", by
          fire_arm matchLiteral [TermEncoding.literal datum, value v, TermEncoding.environment env]
            (Eq.trans (run_same (answer_sameData_of same) rfl) (run_nil (V := terms) answer _))⟩
  | pinned index =>
      cases found : env[index]? with
      | none =>
          rw [show Erlang.matchPattern env (.pinned index) v = .ok none by simp [Erlang.matchPattern, found]]
          exact ⟨"NoMatch", by
            pass_arm matchPinned [count index, value v, TermEncoding.environment env]
              (run_missing (answer_lookup_of found) rfl)
            pass_arm matchPinnedProfile [count index, value v, TermEncoding.environment env]
              (run_missing (answer_lookup_of found) rfl)
            catch_all noMatch⟩
      | some existing =>
          cases same : sameData existing v with
          | error e =>
              obtain ⟨l, r, rfl⟩ := sameData_error existing v e same
              rw [show Erlang.matchPattern env (.pinned index) v = .error (.comparisonProfileRequired l r) by
                simp [Erlang.matchPattern, found, same, Except.map]]
              exact ⟨"MatchPinnedProfile", by
                pass_arm matchPinned [count index, value v, TermEncoding.environment env]
                  (Eq.trans (run_found (answer_lookup_of found) rfl)
                    (run_notSame (answer_sameData_of same) (by simp) rfl))
                fire_arm matchPinnedProfile [count index, value v, TermEncoding.environment env]
                  (Eq.trans (run_found (answer_lookup_of found) rfl)
                    (Eq.trans (run_fit (V := terms) answer (answer_sameData_of same) rfl)
                        (run_nil (V := terms) answer _)))⟩
          | ok b =>
              cases b
              · rw [show Erlang.matchPattern env (.pinned index) v = .ok none by
                  simp [Erlang.matchPattern, found, same, Except.map]]
                exact ⟨"NoMatch", by
                  pass_arm matchPinned [count index, value v, TermEncoding.environment env]
                    (Eq.trans (run_found (answer_lookup_of found) rfl)
                      (run_notSame (answer_sameData_of same) (by simp) rfl))
                  pass_arm matchPinnedProfile [count index, value v, TermEncoding.environment env]
                    (Eq.trans (run_found (answer_lookup_of found) rfl)
                      (run_misfit (V := terms) answer (answer_sameData_of same) rfl))
                  catch_all noMatch⟩
              · rw [show Erlang.matchPattern env (.pinned index) v = .ok (some []) by
                  simp [Erlang.matchPattern, found, same, Except.map]]
                exact ⟨"MatchPinned", by
                  fire_arm matchPinned [count index, value v, TermEncoding.environment env]
                    (Eq.trans (run_found (answer_lookup_of found) rfl)
                        (Eq.trans (run_same (answer_sameData_of same) rfl)
                      (run_nil (V := terms) answer _)))⟩
  | «alias» inner =>
      cases matched : Erlang.matchPattern env inner v with
      | error e =>
          rw [show Erlang.matchPattern env (.alias inner) v = .error e by simp
              [Erlang.matchPattern, matched, Except.map]]
          exact ⟨"MatchAliasOther", by
            pass_arm matchAlias [TermEncoding.matchPattern inner, value v, TermEncoding.environment env]
              (run_unbound (answer_match_of matched) (fun _ => by simp) rfl)
            fire_arm matchAliasOther [TermEncoding.matchPattern inner, value v, TermEncoding.environment env]
              (run_one (answer_match_of matched) rfl)⟩
      | ok found =>
          cases found with
          | none =>
              rw [show Erlang.matchPattern env (.alias inner) v = .ok none by
                simp [Erlang.matchPattern, matched, Except.map]]
              exact ⟨"MatchAliasOther", by
                pass_arm matchAlias [TermEncoding.matchPattern inner, value v, TermEncoding.environment env]
                  (run_unbound (answer_match_of matched) (fun _ => by simp) rfl)
                fire_arm matchAliasOther [TermEncoding.matchPattern inner, value v, TermEncoding.environment env]
                  (run_one (answer_match_of matched) rfl)⟩
          | some bs =>
              rw [show Erlang.matchPattern env (.alias inner) v = .ok (some (v :: bs)) by
                simp [Erlang.matchPattern, matched, Except.map]]
              exact ⟨"MatchAlias", by
                fire_arm matchAlias [TermEncoding.matchPattern inner, value v, TermEncoding.environment env]
                  (Eq.trans (run_bound (answer_match_of matched) rfl) (run_nil (V := terms) answer _))⟩
  | tuple fields =>
      cases v with
      | tuple vs =>
          exact ⟨"MatchTuple", by
            fire_arm matchTuple [matchPatterns fields, TermEncoding.values vs, TermEncoding.environment env]
              (run_one (answer_matchFields env fields vs) rfl)⟩
      | literal datum => cases datum <;> exact ⟨"NoMatch", by catch_all noMatch⟩
      | _ => exact ⟨"NoMatch", by catch_all noMatch⟩
  | cons head tail =>
      cases v with
      | cons first rest =>
          exact ⟨"MatchCons", by
            fire_arm matchCons [TermEncoding.matchPattern head, TermEncoding.matchPattern tail, value first, value rest,
                TermEncoding.environment env]
              (Eq.trans (run_hole (answer_match env head first) rfl)
                  (Eq.trans (run_hole (answer_match env tail rest) rfl)
                (run_one (answer_both _ _) rfl)))⟩
      | literal datum => cases datum <;> exact ⟨"NoMatch", by catch_all noMatch⟩
      | _ => exact ⟨"NoMatch", by catch_all noMatch⟩

theorem matchFields_dispatches (env : Environment) (ps : List MatchPattern) (vs : List Value) : ∃ label,
    firstMatch answer matchFieldsGroup.arms
        (matchFieldsQ (matchPatterns ps) (TermEncoding.values vs) (TermEncoding.environment env)) =
      .dispatched label (matchedA (matchFields env ps vs)) := by
  show ∃ label, firstMatch answer [matchFieldsNil, matchFieldsCons, noMatchFields] _ = _
  cases ps with
  | nil => cases vs with
    | nil => exact ⟨"MatchFieldsNil", rfl⟩
    | cons _ _ => exact ⟨"NoMatchFields", rfl⟩
  | cons p ps => cases vs with
    | nil => exact ⟨"NoMatchFields", rfl⟩
    | cons v vs =>
        exact ⟨"MatchFieldsCons", by
          fire_arm matchFieldsCons [TermEncoding.matchPattern p, matchPatterns ps, value v, TermEncoding.values vs,
              TermEncoding.environment env]
            (Eq.trans (run_hole (answer_match env p v) rfl) (Eq.trans (run_hole (answer_matchFields env ps vs) rfl)
              (run_one (answer_both _ _) rfl)))⟩

/-- The premises of the matching groups are sound. -/
macro "match_premises_sound" : tactic =>
  `(tactic| first
    | exact ⟨by sorted, fun σ a answered => sameData_conforms answered⟩
    | exact ⟨by sorted, fun σ a answered => answer_lookup_conforms answered⟩
    | exact ⟨by sorted, fun σ a answered => match_conforms answered⟩
    | exact ⟨.hole, fun σ a answered => match_conforms answered⟩
    | exact ⟨.hole, fun σ a answered => matchFields_conforms answered⟩
    | exact ⟨.hole, fun σ a answered => both_conforms answered⟩)

theorem match_sound : ∀ arm ∈ matchGroup.arms, arm.Sound machineValues answer "ErMatch" := by
  intro arm member
  simp only [matchGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩ <;>
    simp only [matchBind, matchWildcard, matchLiteral, matchPinned, matchPinnedProfile, matchAlias, matchAliasOther,
      matchTuple, matchCons, noMatch, sameYes, sameNeedsProfile, boundThat, List.mem_cons, List.not_mem_nil,
      or_false] at premise <;>
    rcases premise with rfl | rfl | rfl <;> match_premises_sound

theorem matchFields_sound : ∀ arm ∈ matchFieldsGroup.arms, arm.Sound machineValues answer "ErMatchFields" := by
  intro arm member
  simp only [matchFieldsGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [matchFieldsCons, List.mem_cons, List.not_mem_nil, or_false] at premise
    rcases premise with rfl | rfl | rfl <;> match_premises_sound
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩

/-! ## The matching groups are complete -/

/-- A premise answered with bindings, then the rest under the bindings; where it answers anything else, the rest
reads its binding and is not asked. -/
theorem asked_bound {step : Pattern → Pattern → Prop} {p : Premise machine Pattern}
    {ps : List (Premise machine Pattern)} {σ : List Pattern} {found : Except InternalError (Option (List Value))}
    {q : Pattern} (answers : answer q = some (matchedA found)) (first : Agrees step q)
    (blocked : ∀ r ∈ ps, σ.length ∈ r.reads)
    (rest : ∀ bs, found = .ok (some bs) →
      AskedWithin answer (Agrees step) ps ((σ ++ [TermEncoding.values bs]).map some))
    (shape : p.shape = .con "ErBound" [.hole] := by rfl) (asked : p.ask σ = q := by rfl) :
    AskedWithin answer (Agrees step) (p :: ps) (σ.map some) := by
  subst asked
  refine ⟨asked_head first, ?_⟩
  have misfit (unbound : p.shape.binds (V := terms) (matchedA found) = none) :
      AskedWithin answer (Agrees step) ps (σ.map some ++ (stepPremise answer p (σ.map some)).2) := by
    rw [stepPremise_misfit answer answers unbound, shape]
    exact asked_blocked blocked (by simp [Shape.holeCount, Shape.holeCountArgs])
  rcases found with e | (_ | bs)
  · exact misfit (by rw [shape]; cases e <;> rfl)
  · exact misfit (by rw [shape]; rfl)
  · rw [stepPremise_fit answer (p := p) (σ := σ) (σ' := [TermEncoding.values bs]) answers (by rw [shape]; rfl)]
    simpa using rest bs rfl

/-- A premise answered with a binding found, then the rest under the binding; where nothing is found, the rest reads
the binding and is not asked. -/
theorem asked_found {step : Pattern → Pattern → Prop} {p : Premise machine Pattern}
    {ps : List (Premise machine Pattern)} {σ : List Pattern} {found : Option Value} {q : Pattern}
    (answers : answer q = some (lookupA found)) (first : Agrees step q) (blocked : ∀ r ∈ ps, σ.length ∈ r.reads)
    (rest : ∀ v, found = some v → AskedWithin answer (Agrees step) ps ((σ ++ [value v]).map some))
    (shape : p.shape = .con "ErFound" [.hole] := by rfl) (asked : p.ask σ = q := by rfl) :
    AskedWithin answer (Agrees step) (p :: ps) (σ.map some) := by
  subst asked
  refine ⟨asked_head first, ?_⟩
  cases found with
  | none =>
      rw [stepPremise_misfit answer (p := p) (σ := σ) answers (by rw [shape]; rfl), shape]
      exact asked_blocked blocked (by simp [Shape.holeCount, Shape.holeCountArgs])
  | some v =>
      rw [stepPremise_fit answer (p := p) (σ := σ) (σ' := [value v]) answers (by rw [shape]; rfl)]
      simpa using rest v rfl

/-- A premise binding its answer, then the rest under the answer. -/
theorem asked_hole {step : Pattern → Pattern → Prop} {p : Premise machine Pattern}
    {ps : List (Premise machine Pattern)} {σ : List Pattern} {a₀ q : Pattern}
    (answers : answer q = some a₀) (first : Agrees step q)
    (rest : AskedWithin answer (Agrees step) ps ((σ ++ [a₀]).map some)) (shape : p.shape = .hole := by rfl)
    (asked : p.ask σ = q := by rfl) : AskedWithin answer (Agrees step) (p :: ps) (σ.map some) := by
  subst asked
  refine ⟨asked_head first, ?_⟩
  rw [stepPremise_fit answer (p := p) (σ := σ) (σ' := [a₀]) answers (by rw [shape]; rfl)]
  simpa using rest

/-- A step relation closed under the matching groups, the groups they ask, and the primitives module. -/
structure MatchClosed (step : Pattern → Pattern → Prop) : Prop where
  pattern : matchGroup.Closed machineValues step
  fields : matchFieldsGroup.Closed machineValues step
  both : bothGroup.Closed machineValues step
  lookup : lookupGroup.Closed machineValues step
  append : appendGroup.Closed machineValues step
  primitives : Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.Rules step

section MatchComplete

variable {step : Pattern → Pattern → Prop}

theorem both_complete (closed : MatchClosed step) (x y : Except InternalError (Option (List Value))) :
    step (bothQ (matchedA x) (matchedA y)) (matchedA (both x y)) := by
  obtain ⟨label, fired⟩ := both_dispatches x y
  refine Group.derives (g := bothGroup) closed.both (ts := [matchedA x, matchedA y]) rfl
    (.cons (conforms_matchedA x) (.cons (conforms_matchedA y) .nil)) both_sound (P := Agrees step) ?_
    (fun q a agrees answered => agrees a answered) fired
  intro arm member σ bound
  simp only [bothGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · rcases x with e | (_ | a) <;> rcases y with f | (_ | b) <;> cases bound
    exact asked_one (agrees_of (answer_append a b) (append_complete closed.append a b))
  all_goals exact trivial

theorem sameData_agrees (closed : MatchClosed step) (v w : Value) : Agrees step (sameDataQ (value v) (value w)) :=
  agrees_of (answer_sameData v w) (Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.sameData_answer
      closed.primitives v w)

mutual

theorem match_complete (closed : MatchClosed step) (env : Environment) :
    ∀ (p : MatchPattern) (v : Value), step (matchQ (TermEncoding.matchPattern p) (value v)
      (TermEncoding.environment env)) (matchedA (Erlang.matchPattern env p v)) := fun p v => by
  obtain ⟨label, fired⟩ := match_dispatches env p v
  refine Group.derives (g := matchGroup) closed.pattern
    (ts := [TermEncoding.matchPattern p, value v, TermEncoding.environment env]) rfl
    (.cons (conforms_matchPattern p) (.cons (conforms_value v) (.cons (conforms_environment env) .nil))) match_sound
    (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  intro arm member σ bound
  simp only [matchGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact trivial
  · exact trivial
  · rcases p with _ | _ | datum | index | inner | fields | ⟨head, tail⟩ <;> cases bound
    exact asked_closed (sameData_agrees closed (.literal datum) v) trivial
  · rcases p with _ | _ | datum | index | inner | fields | ⟨head, tail⟩ <;> cases bound
    exact asked_found (answer_lookup env index)
      (agrees_of (answer_lookup env index) (lookup_complete closed.lookup env index)) (by simp [sameYes])
          fun existing _ =>
        asked_closed (sameData_agrees closed existing v) trivial
  · rcases p with _ | _ | datum | index | inner | fields | ⟨head, tail⟩ <;> cases bound
    exact asked_found (answer_lookup env index)
      (agrees_of (answer_lookup env index) (lookup_complete closed.lookup env index)) (by simp [sameNeedsProfile])
          fun existing _ =>
        asked_one (sameData_agrees closed existing v)
  · rcases p with _ | _ | datum | index | inner | fields | ⟨head, tail⟩ <;> cases bound
    exact asked_bound (answer_match env inner v)
      (agrees_of (answer_match env inner v) (match_complete closed env inner v)) (by simp []) fun _ _ => trivial
  · rcases p with _ | _ | datum | index | inner | fields | ⟨head, tail⟩ <;> cases bound
    exact asked_one (agrees_of (answer_match env inner v) (match_complete closed env inner v))
  · rcases p with _ | _ | datum | index | inner | fields | ⟨head, tail⟩ <;>
      rcases v with ((a | i | _) | identity | vs | ⟨first, rest⟩ | ⟨n, f, e⟩) <;> cases bound
    exact asked_one (agrees_of (answer_matchFields env fields vs) (matchFields_complete closed env fields vs))
  · rcases p with _ | _ | datum | index | inner | fields | ⟨head, tail⟩ <;>
      rcases v with ((a | i | _) | identity | vs | ⟨first, rest⟩ | ⟨n, f, e⟩) <;> cases bound
    exact asked_hole (answer_match env head first)
      (agrees_of (answer_match env head first) (match_complete closed env head first))
      (asked_hole (answer_match env tail rest)
        (agrees_of (answer_match env tail rest) (match_complete closed env tail rest))
        (asked_one (agrees_of (answer_both _ _) (both_complete closed _ _))))
  · exact trivial

theorem matchFields_complete (closed : MatchClosed step) (env : Environment) :
    ∀ (ps : List MatchPattern) (vs : List Value), step (matchFieldsQ (matchPatterns ps) (TermEncoding.values vs)
      (TermEncoding.environment env)) (matchedA (matchFields env ps vs)) := fun ps vs => by
  obtain ⟨label, fired⟩ := matchFields_dispatches env ps vs
  refine Group.derives (g := matchFieldsGroup) closed.fields
    (ts := [matchPatterns ps, TermEncoding.values vs, TermEncoding.environment env]) rfl
    (.cons (conforms_matchPatterns ps) (.cons (conforms_values vs) (.cons (conforms_environment env) .nil)))
    matchFields_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  intro arm member σ bound
  simp only [matchFieldsGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact trivial
  · rcases ps with _ | ⟨p, ps'⟩ <;> rcases vs with _ | ⟨v, vs'⟩ <;> cases bound
    exact asked_hole (answer_match env p v)
      (agrees_of (answer_match env p v) (match_complete closed env p v))
      (asked_hole (answer_matchFields env ps' vs')
        (agrees_of (answer_matchFields env ps' vs') (matchFields_complete closed env ps' vs'))
        (asked_one (agrees_of (answer_both _ _) (both_complete closed _ _))))
  · exact trivial

end

end MatchComplete

/-! ## Rule counts

Match is one arm per pattern constructor, with a second arm where a pinned variable needs the profile and where an
alias's inner pattern binds nothing, and no match: ten arms against seven pattern and seven value constructors. Its
lowered rules number 89, of which the complements of the pattern position (six per pattern-headed arm) and of the value
position (six for tuples and conses) are 72. -/

set_option maxRecDepth 100000 in
theorem matchGroup_ruleCount : loweredRuleCount machineValues matchGroup.arms = 89 := by decide

set_option maxRecDepth 100000 in
theorem matchFieldsGroup_ruleCount : loweredRuleCount machineValues matchFieldsGroup.arms = 8 := by decide

set_option maxRecDepth 100000 in
theorem bothGroup_ruleCount : loweredRuleCount machineValues bothGroup.arms = 18 := by decide

end Mettapedia.Languages.Erlang.MachineJudgments
