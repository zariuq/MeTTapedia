module

public import Mettapedia.Languages.Erlang.MachineDenotation

/-!
# The machine's utility judgments

Lookup, Extend, Length, CountEq, ReverseOnto, Append, OneValue, AcceptsGuard, GuardActive, Nth and RecBindings: each a
dispatch group whose first match computes the function of `Machine.lean` or `Syntax.lean` it states
(`…_dispatches`), whose arms are sound in the value view (`…_sound`), and whose lowered rules make every closed step
relation answer it (`…_complete`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang.MachineJudgments

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control
open TermEncoding
open Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic (node nibble word orderIs lexQ)
open Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives (decision)

/-! ## Lookup -/

/-- `ErLookup(ErEnvironmentCons(v, _), ErZero) ~> ErFound(v)`. -/
def lookupHere : MArm :=
  ⟨"LookupHere", .con "ErLookup" [.con "ErEnvironmentCons" [.hole, .hole], .con "ErZero" []], [],
    fun σ => node "ErFound" [bound σ 0]⟩

/-- `ErLookup(ErEnvironmentCons(_, rest), ErSucc(n)) ~> a if ErLookup(rest, n) ~> a`. -/
def lookupThere : MArm :=
  ⟨"LookupThere", .con "ErLookup" [.con "ErEnvironmentCons" [.hole, .hole], .con "ErSucc" [.hole]],
    [⟨[1, 2], fun xs => lookupQ (read xs 0) (read xs 1), .lookup, .hole⟩], fun σ => bound σ 3⟩

/-- `ErLookup(ErEnvironmentNil, _) ~> ErMissing`. -/
def lookupMissing : MArm :=
  ⟨"LookupMissing", .con "ErLookup" [.con "ErEnvironmentNil" [], .hole], [], fun _ => node "ErMissing"⟩

/-- **Looking up a position of an environment**: the head at zero, the tail's position below a successor, missing in the
empty environment. -/
def lookupGroup : Group machine String := ⟨"ErLookup", [lookupHere, lookupThere, lookupMissing]⟩

theorem lookup_dispatches (env : Environment) (i : Nat) :
    ∃ label, firstMatch answer lookupGroup.arms (lookupQ (TermEncoding.environment env) (count i)) =
      .dispatched label (lookupA env[i]?) := by
  show ∃ label, firstMatch answer [lookupHere, lookupThere, lookupMissing] _ = _
  cases env with
  | nil => exact ⟨"LookupMissing", by cases i <;> rfl⟩
  | cons v rest =>
      cases i with
      | zero => exact ⟨"LookupHere", rfl⟩
      | succ i =>
          refine ⟨"LookupThere", (firstMatch_skip (V := terms) answer rfl).trans ?_⟩
          have ran : run answer lookupThere.premises [value v, TermEncoding.environment rest, count i] =
              .fires ([value v, TermEncoding.environment rest, count i] ++ [lookupA rest[i]?]) :=
            Eq.trans (run_fit (V := terms) answer (answer_lookup rest i) rfl) (run_nil (V := terms) answer _)
          exact firstMatch_fire (V := terms) (arm := lookupThere) answer rfl ran

theorem lookup_sound : ∀ arm ∈ lookupGroup.arms, arm.Sound machineValues answer "ErLookup" := by
  intro arm member
  simp only [lookupGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨.inr ⟨_, rfl, .cons (.con (by decide) (.cons .hole (.cons .hole .nil)))
      (.cons (.con (by decide) .nil) .nil)⟩, fun p premise => by cases premise⟩
  · refine ⟨.inr ⟨_, rfl, .cons (.con (by decide) (.cons .hole (.cons .hole .nil)))
      (.cons (.con (by decide) (.cons .hole .nil)) .nil)⟩, fun p premise => ?_⟩
    simp only [lookupThere, List.mem_singleton] at premise
    subst premise
    exact ⟨.hole, fun σ a answered => answer_lookup_conforms answered⟩
  · exact ⟨.inr ⟨_, rfl, .cons (.con (by decide) .nil) (.cons .hole .nil)⟩, fun p premise => by cases premise⟩

/-- **The lookup rules answer every lookup** of a step relation closed under them. -/
theorem lookup_complete {step : Pattern → Pattern → Prop} (closed : lookupGroup.Closed machineValues step) :
    ∀ (env : Environment) (i : Nat), step (lookupQ (TermEncoding.environment env) (count i)) (lookupA env[i]?)
  | env, i => by
      obtain ⟨label, fired⟩ := lookup_dispatches env i
      refine Group.derives (g := lookupGroup) closed (ts := [TermEncoding.environment env, count i]) rfl
        (.cons (conforms_environment env) (.cons (conforms_count i) .nil)) lookup_sound (P := Agrees step)
        ?_ (fun q a agrees answered => agrees a answered) fired
      intro arm member σ bound
      simp only [lookupGroup, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact trivial
      · cases env with
        | nil => cases bound
        | cons v rest =>
            cases i with
            | zero => cases bound
            | succ j =>
                obtain rfl : σ = [value v, TermEncoding.environment rest, count j] := (Option.some.inj bound).symm
                exact asked_one (agrees_of (answer_lookup rest j) (lookup_complete closed rest j))
      · exact trivial

/-! ## Extend, Length, CountEq, ReverseOnto, Append -/

def extendDone : MArm :=
  ⟨"ExtendDone", .con "ErExtend" [.hole, .con "ErValuesNil" []], [], fun σ => bound σ 0⟩

def extendMore : MArm :=
  ⟨"ExtendMore", .con "ErExtend" [.hole, .con "ErValuesCons" [.hole, .hole]],
    [⟨[1, 0, 2], fun xs => extendQ (node "ErEnvironmentCons" [read xs 0, read xs 1]) (read xs 2), .environment, .hole⟩],
    fun σ => bound σ 3⟩

/-- **Extending an environment** by a value vector, the vector's last value first: `extend`. -/
def extendGroup : Group machine String := ⟨"ErExtend", [extendDone, extendMore]⟩

def lengthNil : MArm := ⟨"LengthNil", .con "ErLength" [.con "ErValuesNil" []], [], fun _ => node "ErZero"⟩

def lengthCons : MArm :=
  ⟨"LengthCons", .con "ErLength" [.con "ErValuesCons" [.hole, .hole]],
    [⟨[1], fun xs => lengthQ (read xs 0), .count, .hole⟩], fun σ => node "ErSucc" [bound σ 2]⟩

/-- **The length of a value vector.** -/
def lengthGroup : Group machine String := ⟨"ErLength", [lengthNil, lengthCons]⟩

def countEqZero : MArm :=
  ⟨"CountEqZero", .con "ErCountEq" [.con "ErZero" [], .con "ErZero" []], [], fun _ => decision true⟩

def countEqSucc : MArm :=
  ⟨"CountEqSucc", .con "ErCountEq" [.con "ErSucc" [.hole], .con "ErSucc" [.hole]],
    [⟨[0, 1], fun xs => countEqQ (read xs 0) (read xs 1), .decision, .hole⟩], fun σ => bound σ 2⟩

def countEqDiffer : MArm := ⟨"CountEqDiffer", .con "ErCountEq" [.hole, .hole], [], fun _ => decision false⟩

/-- **Whether two counts are equal**: zero and zero, then successors, and otherwise not. -/
def countEqGroup : Group machine String := ⟨"ErCountEq", [countEqZero, countEqSucc, countEqDiffer]⟩

def reverseDone : MArm :=
  ⟨"ReverseOntoDone", .con "ErReverseOnto" [.con "ErValuesNil" [], .hole], [], fun σ => bound σ 0⟩

def reverseMore : MArm :=
  ⟨"ReverseOntoMore", .con "ErReverseOnto" [.con "ErValuesCons" [.hole, .hole], .hole],
    [⟨[1, 0, 2], fun xs => reverseOntoQ (read xs 0) (node "ErValuesCons" [read xs 1, read xs 2]), .values, .hole⟩],
    fun σ => bound σ 3⟩

/-- **A value vector reversed onto another.** -/
def reverseOntoGroup : Group machine String := ⟨"ErReverseOnto", [reverseDone, reverseMore]⟩

def appendNil : MArm := ⟨"AppendNil", .con "ErAppend" [.con "ErValuesNil" [], .hole], [], fun σ => bound σ 0⟩

def appendCons : MArm :=
  ⟨"AppendCons", .con "ErAppend" [.con "ErValuesCons" [.hole, .hole], .hole],
    [⟨[1, 2], fun xs => appendQ (read xs 0) (read xs 1), .values, .hole⟩],
    fun σ => node "ErValuesCons" [bound σ 0, bound σ 3]⟩

/-- **Two value vectors appended.** -/
def appendGroup : Group machine String := ⟨"ErAppend", [appendNil, appendCons]⟩

theorem extend_dispatches (env bs : List Value) : ∃ label,
    firstMatch answer extendGroup.arms (extendQ (TermEncoding.environment env) (TermEncoding.values bs)) =
      .dispatched label (TermEncoding.environment (extend env bs)) := by
  show ∃ label, firstMatch answer [extendDone, extendMore] _ = _
  cases bs with
  | nil => exact ⟨"ExtendDone", by simp [extend]; rfl⟩
  | cons b bs =>
      refine ⟨"ExtendMore", ?_⟩
      have same : extend env (b :: bs) = extend (b :: env) bs := by simp [extend]
      rw [same]
      fire_arm extendMore [TermEncoding.environment env, value b, TermEncoding.values bs]
        (run_one (answer_extend (b :: env) bs) rfl)

theorem length_dispatches (bs : List Value) : ∃ label,
    firstMatch answer lengthGroup.arms (lengthQ (TermEncoding.values bs)) = .dispatched label (count bs.length) := by
  show ∃ label, firstMatch answer [lengthNil, lengthCons] _ = _
  cases bs with
  | nil => exact ⟨"LengthNil", rfl⟩
  | cons b bs => exact ⟨"LengthCons", by fire_arm lengthCons [value b, TermEncoding.values bs]
      (run_one (answer_length bs) rfl)⟩

theorem countEq_dispatches (i j : Nat) : ∃ label,
    firstMatch answer countEqGroup.arms (countEqQ (count i) (count j)) =
      .dispatched label (decision (decide (i = j))) := by
  show ∃ label, firstMatch answer [countEqZero, countEqSucc, countEqDiffer] _ = _
  cases i with
  | zero => cases j with
    | zero => exact ⟨"CountEqZero", rfl⟩
    | succ j => exact ⟨"CountEqDiffer", rfl⟩
  | succ i => cases j with
    | zero => exact ⟨"CountEqDiffer", rfl⟩
    | succ j =>
        refine ⟨"CountEqSucc", ?_⟩
        have same : decide (i + 1 = j + 1) = decide (i = j) := by simp
        rw [same]
        fire_arm countEqSucc [count i, count j] (run_one (answer_countEq i j) rfl)

theorem reverseOnto_dispatches (bs rest : List Value) : ∃ label,
    firstMatch answer reverseOntoGroup.arms (reverseOntoQ (TermEncoding.values bs) (TermEncoding.values rest)) =
      .dispatched label (TermEncoding.values (bs.reverse ++ rest)) := by
  show ∃ label, firstMatch answer [reverseDone, reverseMore] _ = _
  cases bs with
  | nil => exact ⟨"ReverseOntoDone", rfl⟩
  | cons b bs =>
      refine ⟨"ReverseOntoMore", ?_⟩
      have same : (b :: bs).reverse ++ rest = bs.reverse ++ (b :: rest) := by simp
      rw [same]
      fire_arm reverseMore [value b, TermEncoding.values bs, TermEncoding.values rest]
        (run_one (answer_reverseOnto bs (b :: rest)) rfl)

theorem append_dispatches (bs cs : List Value) : ∃ label,
    firstMatch answer appendGroup.arms (appendQ (TermEncoding.values bs) (TermEncoding.values cs)) =
      .dispatched label (TermEncoding.values (bs ++ cs)) := by
  show ∃ label, firstMatch answer [appendNil, appendCons] _ = _
  cases bs with
  | nil => exact ⟨"AppendNil", rfl⟩
  | cons b bs => exact ⟨"AppendCons", by fire_arm appendCons [value b, TermEncoding.values bs, TermEncoding.values cs]
      (run_one (answer_append bs cs) rfl)⟩

/-! ## OneValue, AcceptsGuard, GuardActive, Nth, RecBindings -/

def oneValueOne : MArm :=
  ⟨"OneValueOne", .con "ErOneValue" [.con "ErValuesCons" [.hole, .con "ErValuesNil" []]], [],
    fun σ => node "ErOne" [bound σ 0]⟩

def oneValueOther : MArm :=
  ⟨"OneValueOther", .con "ErOneValue" [.hole], [⟨[0], fun xs => lengthQ (read xs 0), .count, .hole⟩],
    fun σ => node "ErNotOne" [bound σ 1]⟩

/-- **One value of a vector**, or its length: `oneValue`. -/
def oneValueGroup : Group machine String := ⟨"ErOneValue", [oneValueOne, oneValueOther]⟩

/-- The digits of an atom's name. -/
def atomDigits (name : String) : Digital := ⟨Hex.nibbles name, Hex.nibbles_lt_16 name⟩

def acceptsTrue : MArm :=
  ⟨"AcceptsTrue", .con "ErAcceptsGuard" [.con "ErValuesCons" [.con "ErAtom" [.hole], .con "ErValuesNil" []]],
    [⟨[0], fun xs => node "R16Lex" [read xs 0, trueWord], .orderJ, .con "R16OrderIs" [.con "R16Eq" []]⟩],
    fun _ => decision true⟩

def acceptsOther : MArm := ⟨"AcceptsOther", .con "ErAcceptsGuard" [.hole], [], fun _ => decision false⟩

/-- **Whether a guard's results accept it**: exactly the atom `true`. -/
def acceptsGuardGroup : Group machine String := ⟨"ErAcceptsGuard", [acceptsTrue, acceptsOther]⟩

def guardDone : MArm := ⟨"GuardDone", .con "ErGuardActive" [.con "ErKDone" []], [], fun _ => decision false⟩

def guardHere : MArm :=
  ⟨"GuardHere", .con "ErGuardActive" [.con "ErKGuard" [.hole, .hole, .hole, .hole, .hole, .hole]], [],
    fun _ => decision true⟩

def guardRequiredHere : MArm :=
  ⟨"GuardRequiredHere", .con "ErGuardActive" [.con "ErKGuardRequired" (Shape.holes 5)], [], fun _ => decision true⟩

/-- A frame that is no guard attempt: the answer of the rest, the continuation at position `rest` of its holes. -/
def guardBelow (label frame : String) (holes rest : Nat) : MArm :=
  ⟨label, .con "ErGuardActive" [.con frame (Shape.holes holes)],
    [⟨[rest], fun xs => guardActiveQ (read xs 0), .decision, .hole⟩], fun σ => bound σ holes⟩

/-- **Whether a guard attempt is active in a continuation**: `guardActive`. -/
def guardActiveGroup : Group machine String :=
  ⟨"ErGuardActive", [guardDone, guardHere, guardRequiredHere, guardBelow "GuardApply" "ErKApply" 3 2,
    guardBelow "GuardLet" "ErKLet" 4 3, guardBelow "GuardSequence" "ErKSequence" 3 2,
    guardBelow "GuardGather" "ErKGather" 5 4, guardBelow "GuardCase" "ErKCase" 3 2,
    guardBelow "GuardMatchFail" "ErKMatchFail" 1 0]⟩

def nthHere : MArm :=
  ⟨"NthHere", .con "ErNth" [.con "ErDefinitionsCons" [.hole, .hole, .hole], .con "ErZero" []], [],
    fun σ => node "ErDefinition" [bound σ 0, bound σ 1]⟩

def nthThere : MArm :=
  ⟨"NthThere", .con "ErNth" [.con "ErDefinitionsCons" [.hole, .hole, .hole], .con "ErSucc" [.hole]],
    [⟨[2, 3], fun xs => nthQ (read xs 0) (read xs 1), .definition, .hole⟩], fun σ => bound σ 4⟩

def nthMissing : MArm :=
  ⟨"NthMissing", .con "ErNth" [.con "ErDefinitionsNil" [], .hole], [], fun _ => node "ErNoDefinition"⟩

/-- **A slot of a recursive group.** -/
def nthGroup : Group machine String := ⟨"ErNth", [nthHere, nthThere, nthMissing]⟩

def recBindingsDone : MArm :=
  ⟨"RecBindingsDone", .con "ErRecBindings" [.hole, .con "ErDefinitionsNil" [], .hole, .hole], [],
    fun _ => node "ErValuesNil"⟩

def recBindingsMore : MArm :=
  ⟨"RecBindingsMore", .con "ErRecBindings" [.hole, .con "ErDefinitionsCons" [.hole, .hole, .hole], .hole, .hole],
    [⟨[0, 3, 4, 5], fun xs => recBindingsQ (read xs 0) (read xs 1) (node "ErSucc" [read xs 2]) (read xs 3),
        .values, .hole⟩],
    fun σ => node "ErValuesCons"
      [node "ErClosure" [bound σ 1, node "ErRecursiveFunction" [bound σ 0, bound σ 4], bound σ 5], bound σ 6]⟩

/-- **The closures of a recursive group**, one per definition from a slot. -/
def recBindingsGroup : Group machine String := ⟨"ErRecBindings", [recBindingsDone, recBindingsMore]⟩

theorem oneValue_dispatches (bs : List Value) : ∃ label,
    firstMatch answer oneValueGroup.arms (oneValueQ (TermEncoding.values bs)) = .dispatched label (oneValueA bs) := by
  show ∃ label, firstMatch answer [oneValueOne, oneValueOther] _ = _
  match bs with
  | [b] => exact ⟨"OneValueOne", rfl⟩
  | [] => exact ⟨"OneValueOther", by fire_arm oneValueOther [TermEncoding.values []] (run_one (answer_length []) rfl)⟩
  | b :: c :: rest =>
      exact ⟨"OneValueOther", by fire_arm oneValueOther [TermEncoding.values (b :: c :: rest)]
        (run_one (answer_length (b :: c :: rest)) rfl)⟩

theorem lexD_true (name : String) : Hex.lexD (Hex.nibbles name) (Hex.nibbles "true") = .eq ↔ name = "true" := by
  rw [Hex.lexD_eq_eq_iff, Hex.nibbles_eq_iff]

theorem acceptsGuard_dispatches (bs : List Value) : ∃ label,
    firstMatch answer acceptsGuardGroup.arms (acceptsGuardQ (TermEncoding.values bs)) =
      .dispatched label (decision (acceptsGuard bs)) := by
  show ∃ label, firstMatch answer [acceptsTrue, acceptsOther] _ = _
  match bs with
  | [] => exact ⟨"AcceptsOther", rfl⟩
  | [b] =>
      cases b with
      | literal datum =>
          cases datum with
          | atom name =>
              have compared := answer_lex (atomDigits name) (atomDigits "true")
              by_cases accepted : name = "true"
              · subst accepted
                have eq : orderIs (Hex.lexD (atomDigits "true").1 (atomDigits "true").1) = orderIs .eq :=
                  congrArg orderIs ((lexD_true "true").mpr rfl)
                refine ⟨"AcceptsTrue", ?_⟩
                fire_arm acceptsTrue [word (Hex.nibbles "true")]
                  (Eq.trans (run_fit (V := terms) answer (compared.trans (congrArg some eq)) rfl)
                    (run_nil (V := terms) answer _))
              · refine ⟨"AcceptsOther", ?_⟩
                have order : Hex.lexD (Hex.nibbles name) (Hex.nibbles "true") ≠ .eq := fun same =>
                  accepted ((lexD_true name).mp same)
                have unbound : (Shape.con "R16OrderIs" [Shape.con "R16Eq" []]).binds (V := terms)
                    (orderIs (Hex.lexD (atomDigits name).1 (atomDigits "true").1)) = none := by
                  show (Shape.con "R16OrderIs" [Shape.con "R16Eq" []]).binds (V := terms)
                    (orderIs (Hex.lexD (Hex.nibbles name) (Hex.nibbles "true"))) = none
                  revert order
                  cases Hex.lexD (Hex.nibbles name) (Hex.nibbles "true") <;> intro order <;>
                    first | rfl | exact absurd rfl order
                refine (firstMatch_pass (V := terms) (arm := acceptsTrue) (σ := [word (Hex.nibbles name)]) answer rfl
                  (run_misfit (V := terms) answer compared unbound)).trans ?_
                have : acceptsGuard [.literal (.atom name)] = false := by simp [acceptsGuard, accepted]
                rw [this]
                rfl
          | integer _ => exact ⟨"AcceptsOther", rfl⟩
          | nil => exact ⟨"AcceptsOther", rfl⟩
      | pid _ => exact ⟨"AcceptsOther", rfl⟩
      | tuple _ => exact ⟨"AcceptsOther", rfl⟩
      | cons _ _ => exact ⟨"AcceptsOther", rfl⟩
      | closure _ _ _ => exact ⟨"AcceptsOther", rfl⟩
  | b :: c :: rest =>
      refine ⟨"AcceptsOther", ?_⟩
      have : acceptsGuard (b :: c :: rest) = false := by simp [acceptsGuard]
      rw [this]
      cases b with
      | literal datum => cases datum <;> rfl
      | _ => rfl

theorem guardActive_dispatches (frames : Continuation) : ∃ label,
    firstMatch answer guardActiveGroup.arms (guardActiveQ (continuation frames)) =
      .dispatched label (decision (guardActive frames)) := by
  show ∃ label, firstMatch answer [guardDone, guardHere, guardRequiredHere, guardBelow "GuardApply" "ErKApply" 3 2,
    guardBelow "GuardLet" "ErKLet" 4 3, guardBelow "GuardSequence" "ErKSequence" 3 2,
    guardBelow "GuardGather" "ErKGather" 5 4, guardBelow "GuardCase" "ErKCase" 3 2,
    guardBelow "GuardMatchFail" "ErKMatchFail" 1 0] _ = _
  cases frames with
  | nil => exact ⟨"GuardDone", rfl⟩
  | cons frame rest =>
      have below := answer_guardActive rest
      cases frame with
      | applyFunction arguments env =>
          exact ⟨"GuardApply", by
            fire_arm (guardBelow "GuardApply" "ErKApply" 3 2)
              [codes arguments, TermEncoding.environment env, continuation rest] (run_one below rfl)⟩
      | letValues arity body env =>
          exact ⟨"GuardLet", by
            fire_arm (guardBelow "GuardLet" "ErKLet" 4 3)
              [count arity, TermEncoding.code body, TermEncoding.environment env, continuation rest]
                  (run_one below rfl)⟩
      | sequence second env =>
          exact ⟨"GuardSequence", by
            fire_arm (guardBelow "GuardSequence" "ErKSequence" 3 2)
              [TermEncoding.code second, TermEncoding.environment env, continuation rest] (run_one below rfl)⟩
      | gather kind remaining env collected =>
          exact ⟨"GuardGather", by
            fire_arm (guardBelow "GuardGather" "ErKGather" 5 4)
              [build kind, codes remaining, TermEncoding.environment env, TermEncoding.values collected,
                continuation rest] (run_one below rfl)⟩
      | caseArgument alternatives env =>
          exact ⟨"GuardCase", by
            fire_arm (guardBelow "GuardCase" "ErKCase" 3 2)
              [clauses alternatives, TermEncoding.environment env, continuation rest] (run_one below rfl)⟩
      | guardResult arguments remaining body boundEnv outer => exact ⟨"GuardHere", rfl⟩
      | guardRequired required arguments remaining outer => exact ⟨"GuardRequiredHere", rfl⟩
      | matchFail =>
          exact ⟨"GuardMatchFail", by
            fire_arm (guardBelow "GuardMatchFail" "ErKMatchFail" 1 0) [continuation rest] (run_one below rfl)⟩

theorem nth_dispatches (ds : List FunctionDefinition) (i : Nat) : ∃ label,
    firstMatch answer nthGroup.arms (nthQ (definitions ds) (count i)) = .dispatched label (nthA ds[i]?) := by
  show ∃ label, firstMatch answer [nthHere, nthThere, nthMissing] _ = _
  cases ds with
  | nil => exact ⟨"NthMissing", by cases i <;> rfl⟩
  | cons d rest =>
      cases i with
      | zero => exact ⟨"NthHere", rfl⟩
      | succ j =>
          exact ⟨"NthThere", by
            fire_arm nthThere [count d.arity, TermEncoding.code d.body, definitions rest, count j]
              (run_one (answer_nth rest j) rfl)⟩

theorem recBindings_dispatches (group : Code) (ds : List FunctionDefinition) (start : Nat) (captured : Environment) :
    ∃ label, firstMatch answer recBindingsGroup.arms
        (recBindingsQ (TermEncoding.code group) (definitions ds) (count start) (TermEncoding.environment captured)) =
      .dispatched label (TermEncoding.values (recBindingsFrom group ds start captured)) := by
  show ∃ label, firstMatch answer [recBindingsDone, recBindingsMore] _ = _
  cases ds with
  | nil => exact ⟨"RecBindingsDone", rfl⟩
  | cons d rest =>
      exact ⟨"RecBindingsMore", by
        fire_arm recBindingsMore [TermEncoding.code group, count d.arity, TermEncoding.code d.body, definitions rest,
          count start, TermEncoding.environment captured]
          (run_one (answer_recBindings group rest (start + 1) captured) rfl)⟩

/-! ## The utility groups are sound -/

theorem extend_sound : ∀ arm ∈ extendGroup.arms, arm.Sound machineValues answer "ErExtend" := by
  intro arm member
  simp only [extendGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [extendMore, List.mem_singleton] at premise
    subst premise
    exact ⟨by sorted, fun σ a answered => extend_conforms answered⟩

theorem length_sound : ∀ arm ∈ lengthGroup.arms, arm.Sound machineValues answer "ErLength" := by
  intro arm member
  simp only [lengthGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [lengthCons, List.mem_singleton] at premise
    subst premise
    exact ⟨by sorted, fun σ a answered => length_conforms answered⟩

theorem countEq_sound : ∀ arm ∈ countEqGroup.arms, arm.Sound machineValues answer "ErCountEq" := by
  intro arm member
  simp only [countEqGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [countEqSucc, List.mem_singleton] at premise
    subst premise
    exact ⟨by sorted, fun σ a answered => countEq_conforms answered⟩
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩

theorem reverseOnto_sound : ∀ arm ∈ reverseOntoGroup.arms, arm.Sound machineValues answer "ErReverseOnto" := by
  intro arm member
  simp only [reverseOntoGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [reverseMore, List.mem_singleton] at premise
    subst premise
    exact ⟨by sorted, fun σ a answered => reverseOnto_conforms answered⟩

theorem append_sound : ∀ arm ∈ appendGroup.arms, arm.Sound machineValues answer "ErAppend" := by
  intro arm member
  simp only [appendGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [appendCons, List.mem_singleton] at premise
    subst premise
    exact ⟨by sorted, fun σ a answered => append_conforms answered⟩

theorem oneValue_sound : ∀ arm ∈ oneValueGroup.arms, arm.Sound machineValues answer "ErOneValue" := by
  intro arm member
  simp only [oneValueGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [oneValueOther, List.mem_singleton] at premise
    subst premise
    exact ⟨by sorted, fun σ a answered => length_conforms answered⟩

theorem acceptsGuard_sound : ∀ arm ∈ acceptsGuardGroup.arms, arm.Sound machineValues answer "ErAcceptsGuard" := by
  intro arm member
  simp only [acceptsGuardGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [acceptsTrue, List.mem_singleton] at premise
    subst premise
    exact ⟨by sorted, fun σ a answered => lex_conforms answered⟩
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩

theorem nth_sound : ∀ arm ∈ nthGroup.arms, arm.Sound machineValues answer "ErNth" := by
  intro arm member
  simp only [nthGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [nthThere, List.mem_singleton] at premise
    subst premise
    exact ⟨by sorted, fun σ a answered => nth_conforms answered⟩
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩

theorem recBindings_sound : ∀ arm ∈ recBindingsGroup.arms, arm.Sound machineValues answer "ErRecBindings" := by
  intro arm member
  simp only [recBindingsGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [recBindingsMore, List.mem_singleton] at premise
    subst premise
    exact ⟨by sorted, fun σ a answered => recBindings_conforms answered⟩

theorem guardActive_sound : ∀ arm ∈ guardActiveGroup.arms, arm.Sound machineValues answer "ErGuardActive" := by
  intro arm member
  simp only [guardActiveGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  all_goals
    refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [guardBelow, List.mem_singleton] at premise
    subst premise
    exact ⟨.hole, fun σ a answered => guardActive_conforms answered⟩

/-! ## The utility groups are complete -/

section Complete

variable {step : Pattern → Pattern → Prop}

theorem extend_complete (closed : extendGroup.Closed machineValues step) :
    ∀ (bs : List Value) (env : Environment),
      step (extendQ (TermEncoding.environment env) (TermEncoding.values bs)) (TermEncoding.environment (extend env bs))
  | bs, env => by
      obtain ⟨label, fired⟩ := extend_dispatches env bs
      refine Group.derives (g := extendGroup) closed (ts := [TermEncoding.environment env, TermEncoding.values bs]) rfl
        (.cons (conforms_environment env) (.cons (conforms_values bs) .nil)) extend_sound (P := Agrees step) ?_
        (fun q a agrees answered => agrees a answered) fired
      intro arm member σ bound
      simp only [extendGroup, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact trivial
      · cases bs with
        | nil => cases bound
        | cons b rest =>
            obtain rfl : σ = [TermEncoding.environment env, value b, TermEncoding.values rest] :=
              (Option.some.inj bound).symm
            exact asked_one (agrees_of (answer_extend (b :: env) rest) (extend_complete closed rest (b :: env)))

theorem length_complete (closed : lengthGroup.Closed machineValues step) :
    ∀ bs : List Value, step (lengthQ (TermEncoding.values bs)) (count bs.length) := fun bs => by
      obtain ⟨label, fired⟩ := length_dispatches bs
      refine Group.derives (g := lengthGroup) closed (ts := [TermEncoding.values bs]) rfl
        (.cons (conforms_values bs) .nil) length_sound (P := Agrees step) ?_
        (fun q a agrees answered => agrees a answered) fired
      intro arm member σ bound
      simp only [lengthGroup, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact trivial
      · cases bs with
        | nil => cases bound
        | cons b rest =>
            obtain rfl : σ = [value b, TermEncoding.values rest] := (Option.some.inj bound).symm
            exact asked_one (agrees_of (answer_length rest) (length_complete closed rest))

theorem countEq_complete (closed : countEqGroup.Closed machineValues step) :
    ∀ i j : Nat, step (countEqQ (count i) (count j)) (decision (decide (i = j)))
  | i, j => by
      obtain ⟨label, fired⟩ := countEq_dispatches i j
      refine Group.derives (g := countEqGroup) closed (ts := [count i, count j]) rfl
        (.cons (conforms_count i) (.cons (conforms_count j) .nil)) countEq_sound (P := Agrees step) ?_
        (fun q a agrees answered => agrees a answered) fired
      intro arm member σ bound
      simp only [countEqGroup, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact trivial
      · cases i with
        | zero => cases bound
        | succ i =>
            cases j with
            | zero => cases bound
            | succ j =>
                obtain rfl : σ = [count i, count j] := (Option.some.inj bound).symm
                exact asked_one (agrees_of (answer_countEq i j) (countEq_complete closed i j))
      · exact trivial

theorem reverseOnto_complete (closed : reverseOntoGroup.Closed machineValues step) :
    ∀ (bs rest : List Value),
      step (reverseOntoQ (TermEncoding.values bs) (TermEncoding.values rest)) (TermEncoding.values (bs.reverse ++ rest))
  | bs, rest => by
      obtain ⟨label, fired⟩ := reverseOnto_dispatches bs rest
      refine Group.derives (g := reverseOntoGroup) closed (ts := [TermEncoding.values bs, TermEncoding.values rest]) rfl
        (.cons (conforms_values bs) (.cons (conforms_values rest) .nil)) reverseOnto_sound (P := Agrees step) ?_
        (fun q a agrees answered => agrees a answered) fired
      intro arm member σ bound
      simp only [reverseOntoGroup, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact trivial
      · cases bs with
        | nil => cases bound
        | cons b tail =>
            obtain rfl : σ = [value b, TermEncoding.values tail, TermEncoding.values rest] :=
                (Option.some.inj bound).symm
            exact asked_one (agrees_of (answer_reverseOnto tail (b :: rest))
                (reverseOnto_complete closed tail (b :: rest)))

theorem append_complete (closed : appendGroup.Closed machineValues step) :
    ∀ (bs cs : List Value),
      step (appendQ (TermEncoding.values bs) (TermEncoding.values cs)) (TermEncoding.values (bs ++ cs))
  | bs, cs => by
      obtain ⟨label, fired⟩ := append_dispatches bs cs
      refine Group.derives (g := appendGroup) closed (ts := [TermEncoding.values bs, TermEncoding.values cs]) rfl
        (.cons (conforms_values bs) (.cons (conforms_values cs) .nil)) append_sound (P := Agrees step) ?_
        (fun q a agrees answered => agrees a answered) fired
      intro arm member σ bound
      simp only [appendGroup, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact trivial
      · cases bs with
        | nil => cases bound
        | cons b tail =>
            obtain rfl : σ = [value b, TermEncoding.values tail, TermEncoding.values cs] := (Option.some.inj bound).symm
            exact asked_one (agrees_of (answer_append tail cs) (append_complete closed tail cs))

theorem oneValue_complete (closed : oneValueGroup.Closed machineValues step)
    (closedLength : lengthGroup.Closed machineValues step) (bs : List Value) :
    step (oneValueQ (TermEncoding.values bs)) (oneValueA bs) := by
  obtain ⟨label, fired⟩ := oneValue_dispatches bs
  refine Group.derives (g := oneValueGroup) closed (ts := [TermEncoding.values bs]) rfl
    (.cons (conforms_values bs) .nil) oneValue_sound (P := Agrees step) ?_
    (fun q a agrees answered => agrees a answered) fired
  intro arm member σ bound
  simp only [oneValueGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact trivial
  · obtain rfl : σ = [TermEncoding.values bs] := (Option.some.inj bound).symm
    exact asked_one (agrees_of (answer_length bs) (length_complete closedLength bs))

theorem acceptsGuard_complete (closed : acceptsGuardGroup.Closed machineValues step)
    (lexAnswers : ∀ xs ys : Digital, step (node "R16Lex" [digitWord xs, digitWord ys]) (orderIs (Hex.lexD xs.1 ys.1)))
    (bs : List Value) : step (acceptsGuardQ (TermEncoding.values bs)) (decision (acceptsGuard bs)) := by
  obtain ⟨label, fired⟩ := acceptsGuard_dispatches bs
  refine Group.derives (g := acceptsGuardGroup) closed (ts := [TermEncoding.values bs]) rfl
    (.cons (conforms_values bs) .nil) acceptsGuard_sound (P := Agrees step) ?_
    (fun q a agrees answered => agrees a answered) fired
  intro arm member σ bound
  simp only [acceptsGuardGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · match bs, bound with
    | [.literal (.atom name)], bound =>
        obtain rfl : σ = [word (Hex.nibbles name)] := (Option.some.inj bound).symm
        exact asked_one (agrees_of (answer_lex (atomDigits name) (atomDigits "true"))
          (lexAnswers (atomDigits name) (atomDigits "true")))
    | [], bound => cases bound
    | [.literal (.integer _)], bound => cases bound
    | [.literal .nil], bound => cases bound
    | [.pid _], bound => cases bound
    | [.tuple _], bound => cases bound
    | [.cons _ _], bound => cases bound
    | [.closure _ _ _], bound => cases bound
    | b :: c :: rest, bound =>
        cases b with
        | literal datum => cases datum <;> cases bound
        | _ => cases bound
  · exact trivial

theorem guardActive_complete (closed : guardActiveGroup.Closed machineValues step) :
    ∀ frames : Continuation, step (guardActiveQ (continuation frames)) (decision (guardActive frames)) :=
        fun frames => by
      obtain ⟨label, fired⟩ := guardActive_dispatches frames
      refine Group.derives (g := guardActiveGroup) closed (ts := [continuation frames]) rfl
        (.cons (conforms_continuation frames) .nil) guardActive_sound (P := Agrees step) ?_
        (fun q a agrees answered => agrees a answered) fired
      intro arm member σ bound
      simp only [guardActiveGroup, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact trivial
      · exact trivial
      · exact trivial
      all_goals
        cases frames with
        | nil => cases bound
        | cons frame rest =>
            cases frame <;> first
              | (obtain rfl := (Option.some.inj bound).symm;
                 exact asked_one (agrees_of (answer_guardActive rest) (guardActive_complete closed rest)))
              | cases bound

theorem nth_complete (closed : nthGroup.Closed machineValues step) :
    ∀ (ds : List FunctionDefinition) (i : Nat), step (nthQ (definitions ds) (count i)) (nthA ds[i]?)
  | ds, i => by
      obtain ⟨label, fired⟩ := nth_dispatches ds i
      refine Group.derives (g := nthGroup) closed (ts := [definitions ds, count i]) rfl
        (.cons (conforms_definitions ds) (.cons (conforms_count i) .nil)) nth_sound (P := Agrees step) ?_
        (fun q a agrees answered => agrees a answered) fired
      intro arm member σ bound
      simp only [nthGroup, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact trivial
      · cases ds with
        | nil => cases bound
        | cons d rest =>
            cases i with
            | zero => cases bound
            | succ j =>
                obtain rfl := (Option.some.inj bound).symm
                exact asked_one (agrees_of (answer_nth rest j) (nth_complete closed rest j))
      · exact trivial

theorem recBindings_complete (closed : recBindingsGroup.Closed machineValues step) (group : Code)
    (captured : Environment) :
    ∀ (ds : List FunctionDefinition) (start : Nat),
      step (recBindingsQ (TermEncoding.code group) (definitions ds) (count start) (TermEncoding.environment captured))
        (TermEncoding.values (recBindingsFrom group ds start captured))
  | ds, start => by
      obtain ⟨label, fired⟩ := recBindings_dispatches group ds start captured
      refine Group.derives (g := recBindingsGroup) closed
        (ts := [TermEncoding.code group, definitions ds, count start, TermEncoding.environment captured]) rfl
        (.cons (conforms_code group) (.cons (conforms_definitions ds) (.cons (conforms_count start)
          (.cons (conforms_environment captured) .nil)))) recBindings_sound (P := Agrees step) ?_
        (fun q a agrees answered => agrees a answered) fired
      intro arm member σ bound
      simp only [recBindingsGroup, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact trivial
      · cases ds with
        | nil => cases bound
        | cons d rest =>
            obtain rfl := (Option.some.inj bound).symm
            exact asked_one (agrees_of (answer_recBindings group rest (start + 1) captured)
              (recBindings_complete closed group captured rest (start + 1)))

end Complete

end Mettapedia.Languages.Erlang.MachineJudgments
