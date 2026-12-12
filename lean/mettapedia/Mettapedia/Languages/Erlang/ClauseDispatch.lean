module

public import Mettapedia.GSLT.Control.Dispatch
public import Mettapedia.GSLT.Control.PatternTerms
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitivesAnswers
public import Mettapedia.Languages.Erlang.Supervaluation

/-!
# Erlang clause selection as a dispatch group

A `case` selects the first clause whose patterns match the values and whose guard returns `true`; a guard returning
anything else, or faulting, passes to the next clause (`GuardProperties`). Over the data terms of `ErlangData`, a clause
of a fixed program is an arm of a dispatch group at the sort of value vectors. This is the compiled, per-program view of
clause selection.

* Its shape keeps the constructors of its patterns: tuples, conses, `nil`, and the constructor and sign of a literal.
  Variables, wildcards and pinned variables are holes, and so are the digits of a literal, a word of radix-16 digits,
  which dispatch does not inspect.
* Its premises ask whether the digits of each literal are the expected ones, whether each pinned variable is equal as
  data to its binding, with no answer where that needs the identity profile, and the guard in the environment the
  clause's bindings extend. Each answer is a decision of the primitives module (`ErDecisionIs`), and the premise accepts
  `ErDecisionIs(ErYes)`. They read only the bindings of the shape, so they combine in no order: a guard returning
  `false` passes to the next clause even where a pinned variable needs the identity profile, as under every completion
  of the profile.

`read_agrees`: a pattern's shape and premises decide exactly what `matchPattern` decides, with the same bindings; the
order-free combination of premises is the order-free combination of matches (`Outcome.both`).
`dispatch_eq_select`: first match over the arms of a clause list, on the question `ErSelect` of the argument values, is
Erlang's clause selection, for any verdicts of the guards. `lowered_iff_select`: the lowered positive rules answer
exactly its decided outcomes.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang.ClauseDispatch

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control
open Mettapedia.Logic.Supervaluation (kleeneAnd)
open TermEncoding
open Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic (node nibble word)
open Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives (decision decisionIs)

/-- MeTTaIL patterns as terms. -/
noncomputable abbrev terms : TermView := TermView.ofPattern

/-- The sorts of `ErlangData`, and the decisions of the primitives module; words of radix-16 digits are opaque to
dispatch. -/
inductive DataSort where
  | value | values | sign | code | count | function | environment | word | decision | decisionJ | selection
  deriving DecidableEq

/-- **The sorted signature of `ErlangData`**, with the decisions of the primitives module. -/
def data : SortedSignature terms where
  Sorts := DataSort
  constructors
    | .value => ["ErAtom", "ErInteger", "ErPid", "ErNil", "ErCons", "ErTuple", "ErClosure"]
    | .values => ["ErValuesNil", "ErValuesCons"]
    | .sign => ["ErNonnegative", "ErNegative"]
    | .code => ["ErCodeNumber"]
    | .count => ["ErZero", "ErSucc"]
    | .function => ["ErLambdaFunction", "ErRecursiveFunction"]
    | .environment => ["ErEnvironmentNil", "ErEnvironmentCons"]
    | .word => []
    | .decision => ["ErYes", "ErNo"]
    | .decisionJ => ["ErDecisionIs"]
    | .selection => ["ErSelect"]
  arguments
    | "ErAtom" => [.word]
    | "ErInteger" => [.sign, .word]
    | "ErPid" => [.word]
    | "ErCons" => [.value, .value]
    | "ErTuple" => [.values]
    | "ErClosure" => [.count, .function, .environment]
    | "ErValuesCons" => [.value, .values]
    | "ErCodeNumber" => [.word]
    | "ErSucc" => [.count]
    | "ErLambdaFunction" => [.code]
    | "ErRecursiveFunction" => [.code, .count]
    | "ErEnvironmentCons" => [.value, .environment]
    | "ErDecisionIs" => [.decision]
    | "ErSelect" => [.values]
    | _ => []
  nodup s := by cases s <;> decide

/-- **The values of `ErlangData` and of decisions**: every data constructor, and the decisions. Answers of decision
premises are values, so their complements are taken in the value view `data.values dataValues`. -/
def dataValues : Declaration terms :=
  ⟨["ErAtom", "ErInteger", "ErPid", "ErNil", "ErCons", "ErTuple", "ErClosure", "ErValuesNil", "ErValuesCons",
    "ErNonnegative", "ErNegative", "ErCodeNumber", "ErZero", "ErSucc", "ErLambdaFunction", "ErRecursiveFunction",
    "ErEnvironmentNil", "ErEnvironmentCons", "ErYes", "ErNo", "ErDecisionIs"], fun _ => []⟩

/-! ## Shapes and premises of patterns -/

/-- The sign constructor of an integer. -/
def signLabel (i : Int) : String := if decide (i < 0) then "ErNegative" else "ErNonnegative"

mutual
/-- **The shape of a pattern**: its constructors, with holes for variables, wildcards, pinned variables and the digits
of literals. -/
def shape : MatchPattern → Shape String
  | .bind | .wildcard | .pinned _ => .hole
  | .literal (.atom _) => .con "ErAtom" [.hole]
  | .literal (.integer i) => .con "ErInteger" [.con (signLabel i) [], .hole]
  | .literal .nil => .con "ErNil" []
  | .alias inner => shape inner
  | .tuple fields => .con "ErTuple" [shapes fields]
  | .cons head tail => .con "ErCons" [shape head, shape tail]

/-- The shape of a vector of patterns. -/
def shapes : List MatchPattern → Shape String
  | [] => .con "ErValuesNil" []
  | p :: ps => .con "ErValuesCons" [shape p, shapes ps]
end

/-- **The verdict on a pinned variable**: whether the bound term is its binding as data, none where that needs the
identity profile; a pinned variable without a binding matches nothing. -/
noncomputable def pinVerdict : Option Value × Pattern → Option Bool
  | (none, _) => some false
  | (some expected, actual) => match decode value actual with
    | some v => (sameData expected v).toOption
    | none => some false

theorem pinVerdict_value (expected : Option Value) (v : Value) :
    pinVerdict (expected, value v) = match expected with
      | none => some false
      | some e => (sameData e v).toOption := by
  cases expected with
  | none => rfl
  | some e => simp only [pinVerdict, decode_encode value_injective]

/-- Questions of clause selection: whether a term is the expected one, whether the term bound at a pinned variable is
its binding as data, and the verdict of a guard. -/
inductive Question where
  | same (expected : Option Pattern) (actual : Pattern)
  | pin (expected : Option Value) (actual : Pattern)
  | guard (body : Code) (environment : List Pattern)

/-- Answers, as decisions: equality of terms is decided; a pinned variable has no answer where it needs the identity
profile; a guard's verdict is given. -/
noncomputable def answer (guardVerdict : Code → List Pattern → Option Bool) : Question → Option Pattern
  | .same expected actual => some (decisionIs (decide (expected = some actual)))
  | .pin expected actual => (pinVerdict (expected, actual)).map decisionIs
  | .guard body environment => (guardVerdict body environment).map decisionIs

/-- The accepted answer: a yes. -/
def yesShape : Shape String := .con "ErDecisionIs" [.con "ErYes" []]

/-- A premise whose answer must be yes, reading the bindings at `reads`. -/
noncomputable def yes (reads : List Nat) (ask : List (Option Pattern) → Question) : Premise data Question :=
  ⟨reads, ask, .decisionJ, yesShape⟩

theorem fits_yes (b : Bool) : yesShape.fits (V := terms) (decisionIs b) = b := by
  cases b <;> rfl

/-- The term standing for a missing binding. -/
abbrev missing : Pattern := .bvar 0

/-- The binding at a position a question reads. -/
def read (xs : List (Option Pattern)) (k : Nat) : Pattern := (xs.getD k none).getD missing

mutual
/-- **The premises of a pattern**, asked of the bindings of its shape: the digits of its literals, and its pinned
variables, with their bindings in `environment`. -/
noncomputable def checks (environment : Environment) : MatchPattern → List (Premise data Question)
  | .bind | .wildcard | .literal .nil => []
  | .pinned index => [yes [0] fun xs => .pin environment[index]? (read xs 0)]
  | .literal (.atom name) => [yes [0] fun xs => .same (some (word (Hex.nibbles name))) (read xs 0)]
  | .literal (.integer i) => [yes [0] fun xs => .same (some (number i.natAbs)) (read xs 0)]
  | .alias inner => checks environment inner
  | .tuple fields => checksFields environment fields
  | .cons head tail =>
      checks environment head ++ (checks environment tail).map (Premise.shift (shape head).holeCount)

/-- The premises of a vector of patterns. -/
noncomputable def checksFields (environment : Environment) : List MatchPattern → List (Premise data Question)
  | [] => []
  | p :: ps => checks environment p ++ (checksFields environment ps).map (Premise.shift (shape p).holeCount)
end

mutual
/-- **The bindings of a pattern** from the bindings of its shape: the terms its variables bind, in Erlang's order. -/
noncomputable def collect : MatchPattern → List Pattern → List Pattern
  | .bind, σ => [σ.headD missing]
  | .wildcard, _ | .pinned _, _ | .literal _, _ => []
  | .alias inner, σ => (shape inner).instantiate (V := terms) missing σ :: collect inner σ
  | .tuple fields, σ => collectFields fields σ
  | .cons head tail, σ => collect head (σ.take (shape head).holeCount) ++ collect tail (σ.drop (shape head).holeCount)

/-- The bindings of a vector of patterns. -/
noncomputable def collectFields : List MatchPattern → List Pattern → List Pattern
  | [], _ => []
  | p :: ps, σ => collect p (σ.take (shape p).holeCount) ++ collectFields ps (σ.drop (shape p).holeCount)
end

/-! ## Shapes and premises decide what matching decides -/

variable (guardVerdict : Code → List Pattern → Option Bool)

/-- **What a fitting shape decides**, from the verdict of its premises and its bindings: a match where the verdict is
yes, with the collected bindings; no match where it is no; the profile diagnostic where there is none. -/
def Outcome (decided : Option Bool) (collected : List Pattern) : Except InternalError (Option (List Value)) → Prop
  | .ok (some bs) => decided = some true ∧ collected = bs.map value
  | .ok none => decided = some false
  | .error _ => decided = none

/-- **A shape with its premises and bindings agrees with a matching result** on a term: where the shape does not fit,
nothing matches; where it fits, the verdict of its premises decides the result. -/
def Agrees (p : Shape String) (t : Pattern) (matched : Except InternalError (Option (List Value)))
    (collected : List Pattern → List Pattern) (premises : List (Premise data Question)) : Prop :=
  (p.binds (V := terms) t = none ∧ matched = .ok none) ∨
    ∃ σ, p.binds (V := terms) t = some σ ∧
      Outcome (verdict (answer guardVerdict) premises σ) (collected σ) matched

variable {guardVerdict}

theorem binds_apply {c c' : String} {args : List (Shape String)} {ts : List Pattern} :
    (Shape.con c args).binds (V := terms) (.apply c' ts) =
      if c = c' then Shape.bindsArgs (V := terms) args ts else none :=
  Shape.binds_con (V := terms) rfl

/-- A shape whose constructor is not the term's agrees with failed matching. -/
theorem agrees_apart {c c' : String} (apart : c ≠ c') (args : List (Shape String)) (ts : List Pattern)
    (collected : List Pattern → List Pattern) (premises : List (Premise data Question)) :
    Agrees guardVerdict (.con c args) (.apply c' ts) (.ok none) collected premises :=
  .inl ⟨by simp [binds_apply, apart], rfl⟩

theorem binds_single (c : String) (p : Shape String) (t : Pattern) :
    (Shape.con c [p]).binds (V := terms) (.apply c [t]) = p.binds (V := terms) t := by
  simp only [binds_apply, ↓reduceIte, Shape.bindsArgs]
  cases p.binds (V := terms) t <;> simp

/-- Under a constructor with one argument. -/
theorem Agrees.single {p : Shape String} {t : Pattern} {matched : Except InternalError (Option (List Value))}
    {collected : List Pattern → List Pattern} {premises : List (Premise data Question)}
    (agrees : Agrees guardVerdict p t matched collected premises) (c : String) :
    Agrees guardVerdict (.con c [p]) (.apply c [t]) matched collected premises := by
  rw [Agrees, binds_single]
  exact agrees

/-- **Two parts of a pattern compose**: their verdicts combine in no order, as their matches do by `both`. -/
theorem Outcome.both {v₁ v₂ : Option Bool} {c₁ c₂ : List Pattern} {m₁ m₂ : Except InternalError (Option (List Value))}
    (first : Outcome v₁ c₁ m₁) (second : Outcome v₂ c₂ m₂) :
    Outcome (kleeneAnd v₁ v₂) (c₁ ++ c₂) (both m₁ m₂) := by
  rcases m₁ with e₁ | (_ | a) <;> rcases m₂ with e₂ | (_ | b) <;>
    simp only [Outcome] at first second <;> simp only [Outcome, Erlang.both]
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := first; obtain ⟨rfl, rfl⟩ := second; exact ⟨rfl, by simp⟩)
    | (subst first; subst second; rfl)
    | (obtain ⟨rfl, rfl⟩ := first; subst second; rfl)
    | (subst first; obtain ⟨rfl, rfl⟩ := second; rfl)

/-- Under a constructor with two arguments. -/
theorem Agrees.pair {p p' : Shape String} {t t' : Pattern} {m m' : Except InternalError (Option (List Value))}
    {r r' : List Pattern → List Pattern} {qs qs' : List (Premise data Question)}
    (first : Agrees guardVerdict p t m r qs) (second : Agrees guardVerdict p' t' m' r' qs')
    (closed : ∀ q ∈ qs, q.Closed) (closed' : ∀ q ∈ qs', q.Closed) (below : ∀ q ∈ qs, ∀ i ∈ q.reads, i < p.holeCount)
    (c : String) :
    Agrees guardVerdict (.con c [p, p']) (.apply c [t, t']) (both m m')
      (fun σ => r (σ.take p.holeCount) ++ r' (σ.drop p.holeCount)) (qs ++ qs'.map (Premise.shift p.holeCount)) := by
  have bound : (Shape.con c [p, p']).binds (V := terms) (.apply c [t, t']) =
      Shape.bindsArgs (V := terms) [p, p'] [t, t'] := by
    simp only [binds_apply, ↓reduceIte]
  rw [Agrees, bound]
  rcases first with ⟨b₁, rfl⟩ | ⟨σ₁, b₁, outcome₁⟩
  · exact .inl ⟨by simp [Shape.bindsArgs, b₁], both_none_left m'⟩
  rcases second with ⟨b₂, rfl⟩ | ⟨σ₂, b₂, outcome₂⟩
  · refine .inl ⟨?_, both_none_right m⟩
    simp only [Shape.bindsArgs, b₁, b₂]
  have length : σ₁.length = p.holeCount := Shape.binds_length (V := terms) p b₁
  have take : (σ₁ ++ σ₂).take p.holeCount = σ₁ := by rw [← length]; exact List.take_left
  have drop : (σ₁ ++ σ₂).drop p.holeCount = σ₂ := by rw [← length]; exact List.drop_left
  refine .inr ⟨σ₁ ++ σ₂, by simp [Shape.bindsArgs, b₁, b₂], ?_⟩
  rw [verdict_append_closed (answer guardVerdict) closed, verdict_shift (answer guardVerdict) _ _ closed', drop,
    ← verdict_take (answer guardVerdict) qs closed below (σ₁ ++ σ₂), take]
  exact outcome₁.both outcome₂

theorem Agrees.of_eq {p : Shape String} {t : Pattern} {m m' : Except InternalError (Option (List Value))}
    {r r' : List Pattern → List Pattern} {qs qs' : List (Premise data Question)}
    (agrees : Agrees guardVerdict p t m r qs) (sameMatch : m = m') (sameCollect : ∀ σ, r σ = r' σ)
    (samePremises : qs = qs') : Agrees guardVerdict p t m' r' qs' := by
  subst sameMatch samePremises
  obtain rfl : r = r' := funext sameCollect
  exact agrees

/-- A hole agrees where its verdicts on the term decide matching. -/
theorem agrees_hole {t : Pattern} {m : Except InternalError (Option (List Value))} {r : List Pattern → List Pattern}
    {qs : List (Premise data Question)} (outcome : Outcome (verdict (answer guardVerdict) qs [t]) (r [t]) m) :
    Agrees guardVerdict .hole t m r qs :=
  .inr ⟨[t], rfl, outcome⟩

/-- A constant agrees with matching that succeeds without bindings exactly at the same constant. -/
theorem agrees_constant {label label' : String} {r : List Pattern → List Pattern} (collected : r [] = []) :
    Agrees guardVerdict (.con label []) (.apply label' [])
      (.ok (if label = label' then some [] else none)) r [] := by
  by_cases same : label = label'
  · subst same
    refine .inr ⟨[], by simp [binds_apply, Shape.bindsArgs], ?_⟩
    simp only [↓reduceIte]
    exact ⟨rfl, collected⟩
  · exact .inl ⟨by simp [binds_apply, same], by simp [same]⟩

theorem yes_closed (reads : List Nat) (ask : List (Option Pattern) → Question) : (yes reads ask).Closed := rfl

/-- The verdict of one yes premise asking whether a term is the expected one. -/
theorem verdict_yes (reads : List Nat) (ask : List (Option Pattern) → Question) (σ : List Pattern)
    (expected : Option Pattern) (actual : Pattern) (asked : (yes reads ask).ask σ = .same expected actual) :
    verdict (answer guardVerdict) [yes reads ask] σ = some (decide (expected = some actual)) := by
  rw [verdict_cons_closed _ (yes_closed reads ask)]
  simp only [Premise.verdictOn, asked, answer, Option.map_some]
  show kleeneAnd (some (yesShape.fits (V := terms) (decisionIs _))) (some true) = _
  rw [fits_yes, kleeneAnd_true_right]

/-- The verdict of one yes premise asking about a pinned variable. -/
theorem verdict_pin (reads : List Nat) (ask : List (Option Pattern) → Question) (σ : List Pattern)
    (expected : Option Value) (actual : Pattern) (asked : (yes reads ask).ask σ = .pin expected actual) :
    verdict (answer guardVerdict) [yes reads ask] σ = pinVerdict (expected, actual) := by
  rw [verdict_cons_closed _ (yes_closed reads ask)]
  simp only [Premise.verdictOn, asked, answer, Option.map_map]
  show kleeneAnd ((pinVerdict (expected, actual)).map fun b => yesShape.fits (V := terms) (decisionIs b))
      (some true) = _
  simp only [fits_yes, Option.map_id', kleeneAnd_true_right]

theorem word_nibbles_inj {a b : String} : word (Hex.nibbles a) = word (Hex.nibbles b) ↔ a = b :=
  ⟨fun same => (Hex.nibbles_eq_iff a b).mp (word_injective (Hex.nibbles_lt_16 a) (Hex.nibbles_lt_16 b) same),
    fun same => same ▸ rfl⟩

theorem int_eq_iff_sign_natAbs {i j : Int} : i = j ↔ decide (i < 0) = decide (j < 0) ∧ i.natAbs = j.natAbs := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨sign, abs⟩
    rcases Int.natAbs_eq_natAbs_iff.mp abs with same | opposite
    · exact same
    · by_cases negative : j < 0
      · have : ¬ i < 0 := by omega
        simp [negative, this] at sign
      · by_cases positive : 0 < j
        · have : i < 0 := by omega
          simp [negative, this] at sign
        · omega

theorem signLabel_eq_iff {i j : Int} : signLabel i = signLabel j ↔ decide (i < 0) = decide (j < 0) := by
  unfold signLabel
  cases decide (i < 0) <;> cases decide (j < 0) <;> simp

/-- A matching result that succeeds without bindings or not at all. -/
theorem outcome_decided {c : Prop} [Decidable c] {collected : List Pattern} (empty : collected = []) :
    Outcome (some (decide c)) collected (.ok (if c then some [] else none)) := by
  subst empty
  by_cases holds : c
  · simp only [holds, decide_true, ↓reduceIte]
    exact ⟨rfl, rfl⟩
  · simp only [holds, decide_false, ↓reduceIte]
    rfl

theorem literal_apart_matched (environment : Environment) {d d' : Literal} (apart : d ≠ d') :
    Erlang.matchPattern environment (.literal d) (.literal d') = .ok none := by
  rw [matchPattern_literal_literal]
  simp [apart]

/-- A literal pattern against a value of another kind. -/
macro "literal_apart" : tactic =>
  `(tactic| first
    | (rw [literal_apart_matched]
       · exact agrees_apart (by decide) _ _ _ _
       · simp)
    | (rw [matchPattern_literal_other]
       · exact agrees_apart (by decide) _ _ _ _
       · intro _ h; cases h))

variable (guardVerdict) (environment : Environment)

mutual
/-- The premises of a pattern ask for a yes. -/
theorem checks_yes : ∀ (p : MatchPattern), ∀ q ∈ checks environment p, q.sort = .decisionJ ∧ q.shape = yesShape
  | .bind, _, member | .wildcard, _, member | .literal .nil, _, member => by
      simp [checks] at member
  | .pinned _, q, member | .literal (.atom _), q, member | .literal (.integer _), q, member => by
      simp only [checks, List.mem_singleton] at member
      subst member
      exact ⟨rfl, rfl⟩
  | .alias inner, q, member => checks_yes inner q member
  | .tuple fields, q, member => checksFields_yes fields q member
  | .cons head tail, q, member => by
      simp only [checks, List.mem_append, List.mem_map] at member
      rcases member with member | ⟨q', member, rfl⟩
      · exact checks_yes head q member
      · exact checks_yes tail q' member

/-- The premises of a vector of patterns ask for a yes. -/
theorem checksFields_yes : ∀ (ps : List MatchPattern), ∀ q ∈ checksFields environment ps,
    q.sort = .decisionJ ∧ q.shape = yesShape
  | [], _, member => by simp [checksFields] at member
  | p :: ps, q, member => by
      simp only [checksFields, List.mem_append, List.mem_map] at member
      rcases member with member | ⟨q', member, rfl⟩
      · exact checks_yes p q member
      · exact checksFields_yes ps q' member
end

theorem checks_closed (p : MatchPattern) : ∀ q ∈ checks environment p, q.Closed := fun q member => by
  rw [Premise.Closed, (checks_yes environment p q member).2]
  rfl

theorem checksFields_closed (ps : List MatchPattern) : ∀ q ∈ checksFields environment ps, q.Closed :=
  fun q member => by
    rw [Premise.Closed, (checksFields_yes environment ps q member).2]
    rfl

mutual
/-- The premises of a pattern read only the bindings of its shape. -/
theorem checks_reads : ∀ (p : MatchPattern), ∀ q ∈ checks environment p, ∀ i ∈ q.reads, i < (shape p).holeCount
  | .bind, _, member, _, _ | .wildcard, _, member, _, _ | .literal .nil, _, member, _, _ => by
      simp [checks] at member
  | .pinned _, q, member, i, reading | .literal (.atom _), q, member, i, reading
  | .literal (.integer _), q, member, i, reading => by
      simp only [checks, List.mem_singleton] at member
      subst member
      simp only [yes, List.mem_singleton] at reading
      subst reading
      simp [shape, Shape.holeCount, Shape.holeCountArgs]
  | .alias inner, q, member, i, reading => checks_reads inner q member i reading
  | .tuple fields, q, member, i, reading => by
      have := checksFields_reads fields q member i reading
      simpa [shape, Shape.holeCount, Shape.holeCountArgs] using this
  | .cons head tail, q, member, i, reading => by
      simp only [checks, List.mem_append, List.mem_map] at member
      rcases member with member | ⟨q', member, rfl⟩
      · have := checks_reads head q member i reading
        simp only [shape, Shape.holeCount, Shape.holeCountArgs]
        omega
      · simp only [Premise.shift, List.mem_map] at reading
        obtain ⟨j, readJ, rfl⟩ := reading
        have := checks_reads tail q' member j readJ
        simp only [shape, Shape.holeCount, Shape.holeCountArgs]
        omega

/-- The premises of a vector of patterns read only the bindings of its shape. -/
theorem checksFields_reads : ∀ (ps : List MatchPattern), ∀ q ∈ checksFields environment ps, ∀ i ∈ q.reads,
    i < (shapes ps).holeCount
  | [], _, member, _, _ => by simp [checksFields] at member
  | p :: ps, q, member, i, reading => by
      simp only [checksFields, List.mem_append, List.mem_map] at member
      rcases member with member | ⟨q', member, rfl⟩
      · have := checks_reads p q member i reading
        simp only [shapes, Shape.holeCount, Shape.holeCountArgs]
        omega
      · simp only [Premise.shift, List.mem_map] at reading
        obtain ⟨j, readJ, rfl⟩ := reading
        have := checksFields_reads ps q' member j readJ
        simp only [shapes, Shape.holeCount, Shape.holeCountArgs]
        omega
end

mutual
/-- **A pattern's shape and premises decide what matching decides**, with the same bindings. -/
theorem read_agrees : ∀ (p : MatchPattern) (v : Value),
    Agrees guardVerdict (shape p) (value v) (Erlang.matchPattern environment p v) (collect p) (checks environment p)
  | .bind, v => agrees_hole ⟨rfl, rfl⟩
  | .wildcard, v => agrees_hole ⟨rfl, rfl⟩
  | .pinned index, v => by
      refine agrees_hole ?_
      rw [checks, verdict_pin (guardVerdict := guardVerdict) [0] (fun xs => .pin environment[index]? (read xs 0))
        [value v] environment[index]? (value v) rfl, pinVerdict_value]
      cases found : environment[index]? with
      | none =>
          rw [show Erlang.matchPattern environment (.pinned index) v = .ok none by simp [Erlang.matchPattern, found]]
          rfl
      | some existing =>
          rw [show Erlang.matchPattern environment (.pinned index) v =
              (sameData existing v).map fun same => if same then some [] else none by
            simp [Erlang.matchPattern, found]]
          dsimp only
          rcases same : sameData existing v with e | (_ | _)
          · rfl
          · rfl
          · exact ⟨rfl, rfl⟩
  | .literal (.atom name), v => by
      cases v with
      | literal datum =>
          cases datum with
          | atom other =>
              have decided := verdict_yes (guardVerdict := guardVerdict) [0]
                (fun xs => .same (some (word (Hex.nibbles name))) (read xs 0)) [word (Hex.nibbles other)]
                (some (word (Hex.nibbles name))) (word (Hex.nibbles other)) rfl
              rw [matchPattern_literal_literal]
              refine (Agrees.single (agrees_hole (t := word (Hex.nibbles other))
                (m := .ok (if Literal.atom name = Literal.atom other then some [] else none))
                (r := collect (.literal (.atom name))) (qs := checks environment (.literal (.atom name))) ?_)
                "ErAtom").of_eq rfl (fun _ => rfl) rfl
              rw [checks, decided]
              have same : decide (some (word (Hex.nibbles name)) = some (word (Hex.nibbles other))) =
                  decide (Literal.atom name = Literal.atom other) := by simp [word_nibbles_inj]
              rw [same]
              exact outcome_decided rfl
          | integer _ => literal_apart
          | nil => literal_apart
      | pid _ => literal_apart
      | tuple _ => literal_apart
      | cons _ _ => literal_apart
      | closure _ _ _ => literal_apart
  | .literal (.integer i), v => by
      cases v with
      | literal datum =>
          cases datum with
          | atom _ => literal_apart
          | nil => literal_apart
          | integer j =>
              have sign := agrees_constant (guardVerdict := guardVerdict) (label := signLabel i)
                (label' := signLabel j) (r := fun _ => []) rfl
              have decided := verdict_yes (guardVerdict := guardVerdict) [0]
                (fun xs => .same (some (number i.natAbs)) (read xs 0)) [number j.natAbs]
                (some (number i.natAbs)) (number j.natAbs) rfl
              have digits : Agrees guardVerdict .hole (number j.natAbs)
                  (.ok (if i.natAbs = j.natAbs then some [] else none)) (fun _ => [])
                  [yes [0] fun xs => .same (some (number i.natAbs)) (read xs 0)] := by
                refine agrees_hole ?_
                rw [decided]
                have same : decide (some (number i.natAbs) = some (number j.natAbs)) = decide
                    (i.natAbs = j.natAbs) := by
                  simp
                rw [same]
                exact outcome_decided rfl
              rw [matchPattern_literal_literal]
              refine (sign.pair digits (fun _ member => by cases member)
                (fun q member => by simp only [List.mem_singleton] at member; subst member; rfl)
                (fun _ member => by cases member) "ErInteger").of_eq ?_ (fun σ => ?_) ?_
              · by_cases same : i = j
                · subst same
                  simp [both]
                · have := mt int_eq_iff_sign_natAbs.mpr same
                  by_cases signs : signLabel i = signLabel j
                  · have abs : i.natAbs ≠ j.natAbs := fun abs => this ⟨signLabel_eq_iff.mp signs, abs⟩
                    simp [signs, abs, same, both]
                  · simp [signs, same, both]
              · simp [collect]
              · simp [checks, Premise.shift, yes, Shape.holeCount, Shape.holeCountArgs]
      | pid _ => literal_apart
      | tuple _ => literal_apart
      | cons _ _ => literal_apart
      | closure _ _ _ => literal_apart
  | .literal .nil, v => by
      cases v with
      | literal datum =>
          cases datum with
          | atom _ => literal_apart
          | integer _ => literal_apart
          | nil => exact (agrees_constant rfl).of_eq (by rw [matchPattern_literal_literal]; simp) (fun _ => rfl) rfl
      | pid _ => literal_apart
      | tuple _ => literal_apart
      | cons _ _ => literal_apart
      | closure _ _ _ => literal_apart
  | .alias inner, v => by
      have inside := read_agrees inner v
      have matched : Erlang.matchPattern environment (.alias inner) v =
          (Erlang.matchPattern environment inner v).map (·.map (v :: ·)) := by simp [Erlang.matchPattern]
      rw [matched]
      rcases inside with ⟨unbound, found⟩ | ⟨σ, bound, outcome⟩
      · exact .inl ⟨unbound, by rw [found]; rfl⟩
      · refine .inr ⟨σ, bound, ?_⟩
        rcases found : Erlang.matchPattern environment inner v with e | (_ | bs) <;> rw [found] at outcome
        · exact outcome
        · exact outcome
        · obtain ⟨premised, collected⟩ := outcome
          refine ⟨premised, ?_⟩
          simp only [collect, List.map_cons, collected]
          rw [Shape.instantiate_binds (V := terms) missing (shape inner) bound]
  | .tuple fields, v => by
      cases v with
      | tuple vs => exact ((readFields_agrees fields vs).single "ErTuple").of_eq rfl (fun _ => rfl) rfl
      | literal datum => cases datum <;> exact agrees_apart (by decide) _ _ _ _
      | pid _ => exact agrees_apart (by decide) _ _ _ _
      | cons _ _ => exact agrees_apart (by decide) _ _ _ _
      | closure _ _ _ => exact agrees_apart (by decide) _ _ _ _
  | .cons head tail, v => by
      cases v with
      | cons first rest =>
          exact ((read_agrees head first).pair (read_agrees tail rest) (checks_closed environment head)
            (checks_closed environment tail) (checks_reads environment head) "ErCons").of_eq rfl (fun _ => rfl) rfl
      | literal datum => cases datum <;> exact agrees_apart (by decide) _ _ _ _
      | pid _ => exact agrees_apart (by decide) _ _ _ _
      | tuple _ => exact agrees_apart (by decide) _ _ _ _
      | closure _ _ _ => exact agrees_apart (by decide) _ _ _ _

/-- The shape and premises of a vector of patterns decide what matching decides. -/
theorem readFields_agrees : ∀ (ps : List MatchPattern) (vs : List Value),
    Agrees guardVerdict (shapes ps) (values vs) (matchFields environment ps vs) (collectFields ps)
      (checksFields environment ps)
  | [], [] => (agrees_constant rfl).of_eq (by simp [matchFields]) (fun _ => rfl) rfl
  | [], _ :: _ => agrees_apart (by decide) _ _ _ _
  | _ :: _, [] => agrees_apart (by decide) _ _ _ _
  | p :: ps, v :: vs =>
      ((read_agrees p v).pair (readFields_agrees ps vs) (checks_closed environment p)
        (checksFields_closed environment ps) (checks_reads environment p) "ErValuesCons").of_eq rfl (fun _ => rfl) rfl
end

theorem binds_pair {c : String} {p p' : Shape String} {t t' : Pattern} {σ : List Pattern}
    (bound : (Shape.con c [p, p']).binds (V := terms) (.apply c [t, t']) = some σ) :
    ∃ σ₁ σ₂, p.binds (V := terms) t = some σ₁ ∧ p'.binds (V := terms) t' = some σ₂ ∧ σ = σ₁ ++ σ₂ := by
  simp only [binds_apply, ↓reduceIte, Shape.bindsArgs] at bound
  cases b₁ : p.binds (V := terms) t <;> cases b₂ : p'.binds (V := terms) t' <;> simp_all

mutual
/-- **The bindings of a pattern are those of matching under any completion of the profile**: where the shape fits and
matching under the completion succeeds, the shape's bindings collect to its bindings. -/
theorem collect_under (c : Completion) : ∀ (p : MatchPattern) (v : Value) (σ : List Pattern) (bs : List Value),
    (shape p).binds (V := terms) (value v) = some σ → matchPatternUnder c environment p v = some bs →
      collect p σ = bs.map value
  | .bind, v, σ, bs, bound, matched => by
      simp only [shape] at bound
      have : σ = [value v] := (Option.some.inj bound).symm
      subst this
      simp only [matchPatternUnder, Option.some.injEq] at matched
      subst matched
      rfl
  | .wildcard, _, _, bs, _, matched => by
      simp only [matchPatternUnder, Option.some.injEq] at matched
      subst matched
      rfl
  | .pinned index, v, _, bs, _, matched => by
      simp only [matchPatternUnder] at matched
      split at matched
      · cases matched
      · split at matched
        · cases matched; rfl
        · cases matched
  | .literal d, v, _, bs, _, matched => by
      simp only [matchPatternUnder] at matched
      split at matched
      · cases matched; rfl
      · cases matched
  | .alias inner, v, σ, bs, bound, matched => by
      simp only [matchPatternUnder, Option.map_eq_some_iff] at matched
      obtain ⟨bs', inside, rfl⟩ := matched
      simp only [shape] at bound
      simp only [collect, List.map_cons, collect_under c inner v σ bs' bound inside,
        Shape.instantiate_binds (V := terms) missing (shape inner) bound]
  | .tuple fields, .tuple vs, σ, bs, bound, matched => by
      simp only [shape, value, node, binds_single] at bound
      simp only [matchPatternUnder] at matched
      exact collectFields_under c fields vs σ bs bound matched
  | .tuple _, .literal _, _, _, _, matched | .tuple _, .pid _, _, _, _, matched
  | .tuple _, .cons _ _, _, _, _, matched | .tuple _, .closure _ _ _, _, _, _, matched => by
      simp [matchPatternUnder] at matched
  | .cons head tail, .cons first rest, σ, bs, bound, matched => by
      simp only [shape, value, node] at bound
      obtain ⟨σ₁, σ₂, b₁, b₂, rfl⟩ := binds_pair bound
      simp only [matchPatternUnder] at matched
      cases m₁ : matchPatternUnder c environment head first with
      | none => simp [m₁, bothUnder] at matched
      | some bs₁ =>
      cases m₂ : matchPatternUnder c environment tail rest with
      | none => simp [m₁, m₂, bothUnder] at matched
      | some bs₂ =>
      simp only [m₁, m₂, bothUnder, Option.some.injEq] at matched
      subst matched
      have length : σ₁.length = (shape head).holeCount := Shape.binds_length (V := terms) _ b₁
      simp only [collect, ← length, List.take_left, List.drop_left, List.map_append,
        collect_under c head first σ₁ _ b₁ m₁, collect_under c tail rest σ₂ _ b₂ m₂]
  | .cons _ _, .literal _, _, _, _, matched | .cons _ _, .pid _, _, _, _, matched
  | .cons _ _, .tuple _, _, _, _, matched | .cons _ _, .closure _ _ _, _, _, _, matched => by
      simp [matchPatternUnder] at matched

/-- The bindings of a vector of patterns are those of matching under any completion. -/
theorem collectFields_under (c : Completion) : ∀ (ps : List MatchPattern) (vs : List Value) (σ : List Pattern)
    (bs : List Value), (shapes ps).binds (V := terms) (values vs) = some σ →
      matchFieldsUnder c environment ps vs = some bs → collectFields ps σ = bs.map value
  | [], [], _, bs, _, matched => by
      simp only [matchFieldsUnder, Option.some.injEq] at matched
      subst matched
      rfl
  | [], _ :: _, _, _, _, matched | _ :: _, [], _, _, _, matched => by simp [matchFieldsUnder] at matched
  | p :: ps, v :: vs, σ, bs, bound, matched => by
      simp only [shapes, values, node] at bound
      obtain ⟨σ₁, σ₂, b₁, b₂, rfl⟩ := binds_pair bound
      simp only [matchFieldsUnder] at matched
      cases m₁ : matchPatternUnder c environment p v with
      | none => simp [m₁, bothUnder] at matched
      | some bs₁ =>
      cases m₂ : matchFieldsUnder c environment ps vs with
      | none => simp [m₁, m₂, bothUnder] at matched
      | some bs₂ =>
      simp only [m₁, m₂, bothUnder, Option.some.injEq] at matched
      subst matched
      have length : σ₁.length = (shape p).holeCount := Shape.binds_length (V := terms) _ b₁
      simp only [collectFields, ← length, List.take_left, List.drop_left, List.map_append,
        collect_under c p v σ₁ _ b₁ m₁, collectFields_under c ps vs σ₂ _ b₂ m₂]
end

/-! ## Clauses as arms -/

/-- The environment a clause's bindings extend, from the bindings of its shape. -/
noncomputable def bound (clause : Clause) (σ : List Pattern) : List Pattern :=
  (collectFields clause.patterns σ).reverse ++ environment.map value

/-- The bindings a question reads, when it reads every position. -/
def readAll (xs : List (Option Pattern)) : List Pattern := xs.map (·.getD missing)

theorem readAll_range (σ : List Pattern) : readAll ((List.range σ.length).map (σ[·]?)) = σ := by
  apply List.ext_getElem (by simp [readAll])
  intro i below _
  simp [readAll] at below ⊢
  simp [below]

/-- **The premise on a clause's guard**, in the environment its bindings extend: it reads every binding of the
clause's shape. -/
noncomputable def guardPremise (clause : Clause) : Premise data Question :=
  yes (List.range (shapes clause.patterns).holeCount) fun xs =>
    .guard clause.guard (bound environment clause (readAll xs))

/-- **The arm of a clause**: its shape, and the premises on its literals, its pinned variables and its guard, which
read only the bindings of its shape and so combine in no order; its result is its body in the extended environment. -/
noncomputable def arm (index : Nat) (clause : Clause) : Arm data Nat Question (Code × List Pattern) where
  label := index
  shape := .con "ErSelect" [shapes clause.patterns]
  premises := checksFields environment clause.patterns ++ [guardPremise environment clause]
  result σ := (clause.body, bound environment clause σ)

/-- The question of clause selection on argument values. -/
def selectQ (arguments : Pattern) : Pattern := node "ErSelect" [arguments]

theorem binds_select (p : Shape String) (t : Pattern) :
    (Shape.con "ErSelect" [p]).binds (V := terms) (selectQ t) = p.binds (V := terms) t :=
  binds_single "ErSelect" p t

/-- The arms of a clause list, labelled by position from `index`. -/
noncomputable def arms : Nat → List Clause → List (Arm data Nat Question (Code × List Pattern))
  | _, [] => []
  | index, clause :: rest => arm environment index clause :: arms (index + 1) rest

/-- **Clause selection with a matcher**: the first clause whose patterns the matcher binds and whose guard returns
`true` is chosen, in the environment its bindings extend; a guard returning anything else or faulting passes to the
next clause; a guard with no verdict yet leaves the choice pending. Patterns that need the identity profile leave the
choice pending too, unless the guard returns something other than `true` in the environment the bindings every
completion of the profile shares extend (`assumed`): then every completion passes to the next clause. -/
def selectWith (matched : List MatchPattern → Except InternalError (Option (List Value)))
    (assumed : List MatchPattern → Option (List Value)) : Nat → List Clause → Resolution Nat (Code × List Pattern)
  | _, [] => .exhausted
  | index, clause :: rest =>
      match matched clause.patterns with
      | .ok none => selectWith matched assumed (index + 1) rest
      | .error _ =>
          match (assumed clause.patterns).bind fun bindings =>
              guardVerdict clause.guard ((extend environment bindings).map value) with
          | some false => selectWith matched assumed (index + 1) rest
          | _ => .pending index
      | .ok (some bindings) =>
          match guardVerdict clause.guard ((extend environment bindings).map value) with
          | some true => .dispatched index (clause.body, (extend environment bindings).map value)
          | some false => selectWith matched assumed (index + 1) rest
          | none => .pending index

/-- **The bindings every completion of the profile shares**: those of the patterns with their pinned variables erased
(`matchFields_required_shared`). -/
def sharedBindings (arguments : List Value) (patterns : List MatchPattern) : Option (List Value) :=
  match matchFields environment (MatchPattern.erasePinsFields patterns) arguments with
  | .ok found => found
  | .error _ => none

/-- **Erlang's clause selection**: clause selection with Erlang's matching (`matchFields`), and the bindings every
completion of the profile shares. -/
def select (arguments : List Value) : Nat → List Clause → Resolution Nat (Code × List Pattern) :=
  selectWith guardVerdict environment (fun patterns => matchFields environment patterns arguments)
    (sharedBindings environment arguments)

theorem arm_closed (index : Nat) (clause : Clause) : ∀ q ∈ (arm environment index clause).premises, q.Closed := by
  intro q member
  simp only [arm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with member | rfl
  · exact checksFields_closed environment clause.patterns q member
  · rfl

theorem verdict_guard (clause : Clause) (σ : List Pattern) (length : σ.length = (shapes clause.patterns).holeCount) :
    verdict (answer guardVerdict) [guardPremise environment clause] σ =
      guardVerdict clause.guard (bound environment clause σ) := by
  rw [verdict_cons_closed _ (p := guardPremise environment clause) rfl]
  simp only [Premise.verdictOn, guardPremise, yes, Premise.ask, ← length, readAll_range, answer, Option.map_map]
  show kleeneAnd ((guardVerdict clause.guard (bound environment clause σ)).map
    fun b => yesShape.fits (V := terms) (decisionIs b)) (some true) = _
  simp only [fits_yes, Option.map_id', kleeneAnd_true_right]

theorem verdict_arm (index : Nat) (clause : Clause) (σ : List Pattern)
    (length : σ.length = (shapes clause.patterns).holeCount) :
    verdict (answer guardVerdict) (arm environment index clause).premises σ =
      kleeneAnd (verdict (answer guardVerdict) (checksFields environment clause.patterns) σ)
        (guardVerdict clause.guard (bound environment clause σ)) := by
  show verdict (answer guardVerdict) (checksFields environment clause.patterns ++ [guardPremise environment clause]) σ =
      _
  rw [verdict_append_closed _ (checksFields_closed environment clause.patterns),
      verdict_guard guardVerdict environment clause σ length]

/-- **First match over the arms of a clause list is Erlang's clause selection**, for any verdicts of the guards. -/
theorem dispatch_eq_select (arguments : List Value) :
    ∀ (index : Nat) (clauses : List Clause),
      firstMatch (answer guardVerdict) (arms environment index clauses) (selectQ (values arguments)) =
        select guardVerdict environment arguments index clauses
  | _, [] => rfl
  | index, clause :: rest => by
      have agrees := readFields_agrees guardVerdict environment clause.patterns arguments
      have ih := dispatch_eq_select arguments (index + 1) rest
      have ran := run_closed (answer guardVerdict) (arm_closed environment index clause)
      simp only [arms, select, selectWith, firstMatch]
      rcases agrees with ⟨unbound, matched⟩ | ⟨σ, boundσ, outcome⟩
      · rw [matched]
        simp only [arm, binds_select, unbound]
        exact ih
      · have shapeBound : (arm environment index clause).shape.binds (V := terms) (selectQ (values arguments)) =
            some σ := by
          simp only [arm, binds_select, boundσ]
        have length : σ.length = (shapes clause.patterns).holeCount := Shape.binds_length (V := terms) _ boundσ
        rw [shapeBound]
        dsimp only
        rw [ran σ, verdict_arm guardVerdict environment index clause σ length]
        rcases matched : matchFields environment clause.patterns arguments with e | (_ | bindings) <;>
          rw [matched] at outcome
        · obtain ⟨bs, total, erased⟩ := matchFields_required_shared environment clause.patterns arguments e matched
          have assumed : sharedBindings environment arguments clause.patterns = some bs := by
            simp [sharedBindings, erased]
          have collected := collectFields_under environment Completion.total clause.patterns arguments σ bs boundσ
            total
          have environmentEq : bound environment clause σ = (extend environment bs).map value := by
            simp only [bound, collected, extend, List.map_append, List.map_reverse]
          simp only [Outcome] at outcome
          rw [outcome, assumed, Option.bind_some, ← environmentEq]
          dsimp only
          cases guardVerdict clause.guard (bound environment clause σ) with
          | none => rfl
          | some verdict =>
              cases verdict
              · exact ih
              · rfl
        · simp only [Outcome] at outcome
          rw [outcome, kleeneAnd_false_left]
          exact ih
        · obtain ⟨premised, collected⟩ := outcome
          have environmentEq : bound environment clause σ = (extend environment bindings).map value := by
            simp only [bound, collected, extend, List.map_append, List.map_reverse]
          rw [premised, kleeneAnd_true_left, environmentEq]
          dsimp only
          cases guardVerdict clause.guard ((extend environment bindings).map value) with
          | none => rfl
          | some verdict =>
              cases verdict
              · exact ih
              · show Resolution.dispatched index (clause.body, bound environment clause σ) = _
                rw [environmentEq]

/-! ## The lowered rules of clause selection -/

theorem data_count (n : Nat) : Conforms (data.values dataValues) .count (count n) := by
  induction n with
  | zero => exact .mk rfl (by decide) .nil
  | succ n ih => exact .mk rfl (by decide) (.cons ih .nil)

theorem data_code (reference : Nat) : Conforms (data.values dataValues) .code (code reference) :=
  .mk rfl (by decide) (.cons (.unshaped rfl rfl) .nil)

theorem data_function (f : FunctionRef) : Conforms (data.values dataValues) .function (function f) := by
  cases f with
  | lambda reference => exact .mk rfl (by decide) (.cons (data_code reference) .nil)
  | recursive group slot => exact .mk rfl (by decide) (.cons (data_code group) (.cons (data_count slot) .nil))

theorem data_literal (datum : Literal) : Conforms (data.values dataValues) .value (literal datum) := by
  cases datum with
  | atom name => exact .mk rfl (by decide) (.cons (.unshaped rfl rfl) .nil)
  | integer i =>
      refine .mk rfl (by decide) (.cons ?_ (.cons (.unshaped rfl rfl) .nil))
      unfold sign
      split
      · exact .mk rfl (by decide) .nil
      · exact .mk rfl (by decide) .nil
  | nil => exact .mk rfl (by decide) .nil

mutual
/-- Encoded values conform to the value sort. -/
theorem data_value : ∀ v : Value, Conforms (data.values dataValues) .value (value v)
  | .literal datum => data_literal datum
  | .pid identity => .mk rfl (by decide) (.cons (.unshaped rfl rfl) .nil)
  | .tuple fields => .mk rfl (by decide) (.cons (data_values fields) .nil)
  | .cons head tail => .mk rfl (by decide) (.cons (data_value head) (.cons (data_value tail) .nil))
  | .closure arity reference captured =>
      .mk rfl (by decide) (.cons (data_count arity) (.cons (data_function reference)
        (.cons (data_environment captured) .nil)))

/-- Encoded value vectors conform to the vector sort. -/
theorem data_values : ∀ vs : List Value, Conforms (data.values dataValues) .values (values vs)
  | [] => .mk rfl (by decide) .nil
  | v :: vs => .mk rfl (by decide) (.cons (data_value v) (.cons (data_values vs) .nil))

/-- Encoded environments conform to the environment sort. -/
theorem data_environment : ∀ vs : List Value, Conforms (data.values dataValues) .environment
    (TermEncoding.environment vs)
  | [] => .mk rfl (by decide) .nil
  | v :: vs => .mk rfl (by decide) (.cons (data_value v) (.cons (data_environment vs) .nil))
end

theorem data_decision (b : Bool) : Conforms (data.values dataValues) .decisionJ (decisionIs b) := by
  refine .mk rfl (by decide) (.cons ?_ .nil)
  cases b
  · exact .mk rfl (by decide) .nil
  · exact .mk rfl (by decide) .nil

mutual
/-- The shape of a pattern is a well-sorted value shape. -/
theorem shape_sorted : ∀ p : MatchPattern, WellSorted (data.values dataValues) .value (shape p)
  | .bind | .wildcard | .pinned _ => .hole
  | .literal (.atom _) => .con (by decide) (.cons .hole .nil)
  | .literal (.integer i) => by
      refine .con (by decide) (.cons ?_ (.cons .hole .nil))
      unfold signLabel
      split
      · exact .con (by decide) .nil
      · exact .con (by decide) .nil
  | .literal .nil => .con (by decide) .nil
  | .alias inner => shape_sorted inner
  | .tuple fields => .con (by decide) (.cons (shapes_sorted fields) .nil)
  | .cons head tail => .con (by decide) (.cons (shape_sorted head) (.cons (shape_sorted tail) .nil))

/-- The shape of a vector of patterns is a well-sorted vector shape. -/
theorem shapes_sorted : ∀ ps : List MatchPattern, WellSorted (data.values dataValues) .values (shapes ps)
  | [] => .con (by decide) .nil
  | p :: ps => .con (by decide) (.cons (shape_sorted p) (.cons (shapes_sorted ps) .nil))
end

theorem yes_sound (reads : List Nat) (ask : List (Option Pattern) → Question) :
    (yes reads ask).Sound dataValues (answer guardVerdict) := by
  refine ⟨(show WellSorted (data.values dataValues) .decisionJ yesShape from
      .con (by decide) (.cons (.con (by decide) .nil) .nil)),
    fun xs a answered => ?_⟩
  simp only [yes] at answered ⊢
  cases asked : ask xs with
  | same expected actual =>
      rw [asked] at answered
      simp only [answer, Option.some.injEq] at answered
      subst answered
      exact data_decision _
  | pin expected actual =>
      rw [asked] at answered
      simp only [answer, Option.map_eq_some_iff] at answered
      obtain ⟨b, _, rfl⟩ := answered
      exact data_decision b
  | guard body environment' =>
      rw [asked] at answered
      simp only [answer, Option.map_eq_some_iff] at answered
      obtain ⟨b, _, rfl⟩ := answered
      exact data_decision b

theorem arm_sound (index : Nat) (clause : Clause) :
    (arm environment index clause).Sound dataValues (answer guardVerdict) "ErSelect" := by
  refine ⟨.inr ⟨_, rfl, .cons (shapes_sorted clause.patterns) .nil⟩, fun q member => ?_⟩
  simp only [arm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with member | rfl
  · obtain ⟨sort, shape⟩ := checksFields_yes environment clause.patterns q member
    have := yes_sound guardVerdict q.reads q.askOn
    obtain ⟨reads, ask, s, sh⟩ := q
    simp only at sort shape
    subst sort shape
    exact this
  · exact yes_sound guardVerdict _ _

theorem arms_sound : ∀ (index : Nat) (clauses : List Clause),
    ∀ a ∈ arms environment index clauses, a.Sound dataValues (answer guardVerdict) "ErSelect"
  | _, [], _, member => by cases member
  | index, clause :: rest, a, member => by
      rcases List.mem_cons.mp member with rfl | later
      · exact arm_sound guardVerdict environment index clause
      · exact arms_sound (index + 1) rest a later

/-- **The lowered positive rules of clause selection** answer exactly its decided outcomes, and nothing where a guard
has
no verdict. -/
theorem lowered_iff_select (arguments : List Value) (index : Nat) (clauses : List Clause)
    (r : Resolution Nat (Code × List Pattern)) :
    Lowered dataValues (graph (answer guardVerdict)) (sig := data) (arms environment index clauses)
        (selectQ (values arguments)) r ↔
      select guardVerdict environment arguments index clauses = r ∧ r.decided = true := by
  rw [lowered_iff (sig := data) dataValues (answer guardVerdict) (c := "ErSelect") rfl
      (.cons (data_values arguments) .nil) (arms_sound guardVerdict environment index clauses),
    dispatch_eq_select]

theorem data_bounded : ∀ s, (data.constructors s).length ≤ 7 := by
  intro s
  cases s <;> decide

/-- **Clause selection lowers proportionally**: one rule per clause and at most seven per constructor node of its
patterns and premises, and one more. -/
theorem loweredRuleCount_select (index : Nat) (clauses : List Clause) :
    loweredRuleCount (sig := data) dataValues (arms environment index clauses) ≤
      ((arms environment index clauses).map fun a => 1 + a.nodes * 7).sum + 1 :=
  loweredRuleCount_le dataValues data_bounded _

end Mettapedia.Languages.Erlang.ClauseDispatch
