module

public import Mettapedia.OSLF.MeTTaIL.Syntax
import all Mettapedia.OSLF.MeTTaIL.Syntax
public import Mettapedia.Languages.Erlang.Machine
import all Mettapedia.Languages.Erlang.Machine
public import Mettapedia.Languages.Erlang.HexArithmetic
import all Mettapedia.Languages.Erlang.HexArithmetic
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16ArithmeticAnswers
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16ArithmeticAnswers
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Init.Data.Repr
import all Init.Data.ByteArray.Basic
import all Init.Data.BitVec.Basic
import all Init.Data.UInt.Basic
/-!
# Core Erlang data as GSLT terms

The terms of `ErlangData.module` that encode the values of the sequential machine. A number is a radix-16 word, the
vector of its digits least significant first (`Nat.digits 16`); an integer is a sign and the word of its absolute value,
zero nonnegative; an atom is the word of the nibbles of its UTF-8 bytes, high nibble first; a code reference, a pid and
a recursive slot are numbers; arities and indices are unary counts. A closure carries its arity, the reference of its
code and its captured environment, as the machine's closures do.

`value` is injective (`value_injective`): distinct values have distinct terms.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang.TermEncoding

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic (node nibble word)

/-- A natural number as the word of its radix-16 digits. -/
abbrev number (n : Nat) : Pattern := word (Nat.digits 16 n)

/-- A unary count of `ErlangData`. -/
def count : Nat → Pattern
  | 0 => node "ErZero"
  | n + 1 => node "ErSucc" [count n]

def sign (negative : Bool) : Pattern := node (if negative then "ErNegative" else "ErNonnegative")

def integer (i : Int) : Pattern := node "ErInteger" [sign (decide (i < 0)), number i.natAbs]

def atom (name : String) : Pattern := node "ErAtom" [word (Hex.nibbles name)]

def literal : Literal → Pattern
  | .atom name => atom name
  | .integer i => integer i
  | .nil => node "ErNil"

def code (reference : Nat) : Pattern := node "ErCodeNumber" [number reference]

def function : FunctionRef → Pattern
  | .lambda reference => node "ErLambdaFunction" [code reference]
  | .recursive group slot => node "ErRecursiveFunction" [code group, count slot]

mutual
  def value : Value → Pattern
    | .literal datum => literal datum
    | .pid identity => node "ErPid" [number identity]
    | .tuple fields => node "ErTuple" [values fields]
    | .cons head tail => node "ErCons" [value head, value tail]
    | .closure arity reference captured => node "ErClosure" [count arity, function reference, environment captured]

  def values : List Value → Pattern
    | [] => node "ErValuesNil"
    | head :: tail => node "ErValuesCons" [value head, values tail]

  def environment : List Value → Pattern
    | [] => node "ErEnvironmentNil"
    | head :: tail => node "ErEnvironmentCons" [value head, environment tail]
end

/-- The operator constants of `ErlangPrimitives.module`. -/
def primitive : Primitive → Pattern
  | .add => node "ErAdd" | .subtract => node "ErSubtract" | .multiply => node "ErMultiply"
  | .divide => node "ErDivide" | .remainder => node "ErRemainder" | .negate => node "ErNegate"
  | .equal => node "ErEqual" | .different => node "ErDifferent" | .less => node "ErLess"
  | .lessEqual => node "ErLessEqual" | .greater => node "ErGreater" | .greaterEqual => node "ErGreaterEqual"
  | .isInteger => node "ErIsInteger" | .isAtom => node "ErIsAtom" | .isTuple => node "ErIsTuple"
  | .isList => node "ErIsList" | .isPid => node "ErIsPid" | .isFunction => node "ErIsFunction"
  | .isFunctionArity => node "ErIsFunctionArity" | .andBool => node "ErAnd" | .orBool => node "ErOr"
  | .xorBool => node "ErXor" | .notBool => node "ErNot"

/-! ## Injectivity -/

theorem nibble_injective : ∀ {d e : Nat}, d < 16 → e < 16 → nibble d = nibble e → d = e := by
  have table : ∀ d < 16, ∀ e < 16, nibble d = nibble e → d = e := by decide
  intro d e dSmall eSmall same
  exact table d dSmall e eSmall same

/-- Words of digits are equal exactly when their digits are. -/
theorem word_injective {xs ys : Hex.Digits} (left : ∀ d ∈ xs, d < 16) (right : ∀ d ∈ ys, d < 16)
    (same : word xs = word ys) : xs = ys := by
  simp only [word, Pattern.collection.injEq, true_and, and_true] at same
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => simp at same
  | cons x xs ih => cases ys with
    | nil => simp at same
    | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at same
        rw [nibble_injective (left x List.mem_cons_self) (right y List.mem_cons_self) same.1,
          ih (fun d member => left d (List.mem_cons_of_mem _ member))
            (fun d member => right d (List.mem_cons_of_mem _ member)) same.2]

theorem number_injective {a b : Nat} (same : number a = number b) : a = b := by
  have digits := word_injective (fun _ member => Nat.digits_lt_base (by norm_num) member)
    (fun _ member => Nat.digits_lt_base (by norm_num) member) same
  rw [← Nat.ofDigits_digits 16 a, ← Nat.ofDigits_digits 16 b, digits]

theorem count_injective : ∀ {a b : Nat}, count a = count b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, same => by simp [count, node] at same
  | _ + 1, 0, same => by simp [count, node] at same
  | _ + 1, _ + 1, same => by
      simp only [count, node, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
      rw [count_injective same]

theorem sign_injective {a b : Bool} (same : sign a = sign b) : a = b := by
  cases a <;> cases b <;> simp_all [sign, node]

theorem integer_injective {i j : Int} (same : integer i = integer j) : i = j := by
  simp only [integer, node, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
  have negative := sign_injective same.1
  have magnitude := number_injective same.2
  simp only [decide_eq_decide] at negative
  omega

theorem atom_injective {s t : String} (same : atom s = atom t) : s = t := by
  simp only [atom, node, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
  exact (Hex.nibbles_eq_iff s t).mp (word_injective (Hex.nibbles_lt_16 s) (Hex.nibbles_lt_16 t) same)

theorem literal_injective {a b : Literal} (same : literal a = literal b) : a = b := by
  cases a with
  | atom s => cases b with
    | atom t => rw [atom_injective same]
    | _ => simp [literal, atom, integer, node] at same
  | integer i => cases b with
    | integer j => rw [integer_injective same]
    | _ => simp [literal, atom, integer, node] at same
  | nil => cases b with
    | nil => rfl
    | _ => simp [literal, atom, integer, node] at same

theorem code_injective {a b : Nat} (same : code a = code b) : a = b := by
  simp only [code, node, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
  exact number_injective same

theorem function_injective {f g : FunctionRef} (same : function f = function g) : f = g := by
  cases f with
  | lambda a => cases g with
    | lambda b =>
        simp only [function, node, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
        rw [code_injective same]
    | recursive => simp [function, node] at same
  | recursive group slot => cases g with
    | lambda => simp [function, node] at same
    | recursive other otherSlot =>
        simp only [function, node, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
        rw [code_injective same.1, count_injective same.2]

/-- **Distinct values have distinct terms.** -/
theorem value_injective (v : Value) : ∀ w, value v = value w → v = w := by
  refine Value.rec
    (motive_1 := fun v => ∀ w, value v = value w → v = w)
    (motive_2 := fun vs => (∀ ws, values vs = values ws → vs = ws) ∧
      (∀ ws, environment vs = environment ws → vs = ws))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro datum w same
    cases w with
    | literal other => exact congrArg Value.literal (literal_injective (by simpa [value] using same))
    | _ => cases datum <;> simp [value, literal, atom, integer, node] at same
  · intro identity w same
    cases w with
    | pid other => simp only [value, node, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
                   rw [number_injective same]
    | literal datum => cases datum <;> simp [value, literal, atom, integer, node] at same
    | _ => simp [value, node] at same
  · intro fields ih w same
    cases w with
    | tuple others => simp only [value, node, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
                      rw [ih.1 _ same]
    | literal datum => cases datum <;> simp [value, literal, atom, integer, node] at same
    | _ => simp [value, node] at same
  · intro head tail headIH tailIH w same
    cases w with
    | cons first rest =>
        simp only [value, node, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
        rw [headIH _ same.1, tailIH _ same.2]
    | literal datum => cases datum <;> simp [value, literal, atom, integer, node] at same
    | _ => simp [value, node] at same
  · intro arity reference captured ih w same
    cases w with
    | closure otherArity other environment =>
        simp only [value, node, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
        rw [count_injective same.1, function_injective same.2.1, ih.2 _ same.2.2]
    | literal datum => cases datum <;> simp [value, literal, atom, integer, node] at same
    | _ => simp [value, node] at same
  · exact ⟨fun ws same => by cases ws with
      | nil => rfl
      | cons => simp [values, node] at same,
      fun ws same => by cases ws with
      | nil => rfl
      | cons => simp [environment, node] at same⟩
  · intro head tail headIH tailIH
    refine ⟨fun ws same => ?_, fun ws same => ?_⟩
    · cases ws with
      | nil => simp [values, node] at same
      | cons first rest =>
          simp only [values, node, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
          rw [headIH _ same.1, tailIH.1 _ same.2]
    · cases ws with
      | nil => simp [environment, node] at same
      | cons first rest =>
          simp only [environment, node, Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
          rw [headIH _ same.1, tailIH.2 _ same.2]


/-! ## Code

The arena's code as data: an instruction names its children by their code references, as `Instruction` does. -/

def codes (references : List Code) : Pattern :=
  references.foldr (fun reference rest => node "ErCodesCons" [code reference, rest]) (node "ErCodesNil")

def actorOperation : ActorOperation → Pattern
  | .self => node "ErSelf" | .spawn => node "ErSpawn" | .send => node "ErSend"
  | .peekMessage => node "ErPeekMessage" | .nextMessage => node "ErNextMessage"
  | .removeMessage => node "ErRemoveMessage" | .waitInfinity => node "ErWaitInfinity"

mutual
  def matchPattern : MatchPattern → Pattern
    | .bind => node "ErPBind"
    | .wildcard => node "ErPWildcard"
    | .literal datum => node "ErPLiteral" [literal datum]
    | .pinned index => node "ErPPinned" [count index]
    | .alias inner => node "ErPAlias" [matchPattern inner]
    | .tuple fields => node "ErPTuple" [matchPatterns fields]
    | .cons head tail => node "ErPCons" [matchPattern head, matchPattern tail]

  def matchPatterns : List MatchPattern → Pattern
    | [] => node "ErPatternsNil"
    | head :: tail => node "ErPatternsCons" [matchPattern head, matchPatterns tail]
end

def clauses : List Clause → Pattern
  | [] => node "ErClausesNil"
  | clause :: rest => node "ErClausesCons" [matchPatterns clause.patterns, code clause.guard,
      code clause.body, clauses rest]

def definitions : List FunctionDefinition → Pattern
  | [] => node "ErDefinitionsNil"
  | definition :: rest => node "ErDefinitionsCons" [count definition.arity, code definition.body, definitions rest]

def instruction : Instruction → Pattern
  | .literal datum => node "ErILiteral" [literal datum]
  | .variable index => node "ErIVariable" [count index]
  | .lambda arity body => node "ErILambda" [count arity, code body]
  | .apply function arguments => node "ErIApply" [code function, codes arguments]
  | .letValues arity argument body => node "ErILet" [count arity, code argument, code body]
  | .letRecursive group body => node "ErILetRec" [definitions group, code body]
  | .sequence first second => node "ErISequence" [code first, code second]
  | .values fields => node "ErIValues" [codes fields]
  | .tuple fields => node "ErITuple" [codes fields]
  | .cons head tail => node "ErICons" [code head, code tail]
  | .caseValues argument alternatives => node "ErICase" [code argument, clauses alternatives]
  | .primitive operator arguments => node "ErIPrimitive" [primitive operator, codes arguments]
  | .actor operation arguments => node "ErIActor" [actorOperation operation, codes arguments]
  | .matchFail reason => node "ErIMatchFail" [code reason]

/-! ## The arena

A program's arena is a radix-16 trie on the digits of the code references, least significant first. The node reached
by the digits of a reference holds that reference's instruction; a reference beyond the arena reaches an empty node or
no node. Lookup follows one digit per level, so it is deterministic and needs no matching modulo a collection's
laws. -/

def slot : Option Instruction → Pattern
  | none => node "ErSlotEmpty"
  | some held => node "ErSlotCode" [instruction held]

/-- The trie of the references below `size` whose digits begin with the digits of `value` at `scale = 16 ^ depth`:
the node holds the instruction of `value` when the digits of `value` are exactly those `depth` digits. -/
def arenaAt (program : Program) : Nat → Nat → Nat → Pattern
  | 0, _, _ => node "ErArenaEmpty"
  | fuel + 1, value, scale =>
      if program.code.size ≤ value then node "ErArenaEmpty"
      else node "ErArenaNode" (slot (if scale ≤ 16 * value ∨ scale = 1 then program.instruction? value else none) ::
        (List.range 16).map fun digit => arenaAt program fuel (value + digit * scale) (16 * scale))

/-- **The arena of a program.** -/
def arena (program : Program) : Pattern := arenaAt program (program.code.size + 1) 0 1

/-- The lookup that the arena's fetch rules perform: one digit per level, the slot at the end, the empty slot off the
trie. -/
def fetch : List Nat → Pattern → Pattern
  | [], .apply "ErArenaNode" (held :: _) => held
  | digit :: rest, .apply "ErArenaNode" (_ :: children) => fetch rest (children.getD digit (node "ErArenaEmpty"))
  | _, _ => node "ErSlotEmpty"


theorem digits_length_le (m : Nat) : (Nat.digits 16 m).length ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | positive
      · simp
      · rw [Hex.digits_of_pos positive, List.length_cons]
        have := ih (m / 16) (Nat.div_lt_self positive (by norm_num))
        omega

theorem fetch_arenaAt (program : Program) :
    ∀ (m fuel value scale : Nat), value < scale → (m = 0 → scale ≤ 16 * value ∨ scale = 1) →
      ((Nat.digits 16 m).length < fuel ∨ program.code.size ≤ value + scale * m) →
      fetch (Nat.digits 16 m) (arenaAt program fuel value scale) = slot (program.instruction? (value + scale * m)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro fuel value scale below canonical enough
      have absent : ∀ {r}, program.code.size ≤ r → program.instruction? r = none := fun h => by
        simp [Program.instruction?, h]
      cases fuel with
      | zero =>
          have beyond : program.code.size ≤ value + scale * m := by simpa using enough
          rw [absent beyond]
          cases m <;> simp [arenaAt, fetch, slot, node]
      | succ fuel =>
          by_cases outside : program.code.size ≤ value
          · rw [absent (le_trans outside (Nat.le_add_right _ _))]
            cases m <;> simp [arenaAt, outside, fetch, slot, node]
          · rcases Nat.eq_zero_or_pos m with rfl | positive
            · simp [arenaAt, outside, fetch, canonical rfl, node]
            · rw [Hex.digits_of_pos positive]
              have digit : m % 16 < 16 := Nat.mod_lt _ (by norm_num)
              simp only [arenaAt, outside, ite_false, fetch, node]
              rw [List.getD_eq_getElem _ _ (by simpa using digit), List.getElem_map, List.getElem_range]
              have split : value + scale * m = value + m % 16 * scale + 16 * scale * (m / 16) := by
                conv_lhs => rw [← Nat.mod_add_div m 16]
                ring
              rw [split]
              apply ih (m / 16) (Nat.div_lt_self positive (by norm_num))
              · have := Nat.mod_lt m (show 0 < 16 by norm_num)
                nlinarith
              · intro zero
                left
                have small : m < 16 := by omega
                rw [Nat.mod_eq_of_lt small]
                nlinarith
              · rcases enough with short | beyond
                · left
                  simp only [Hex.digits_of_pos positive, List.length_cons] at short
                  omega
                · right
                  rw [← split]
                  exact beyond

/-- **The arena's lookup finds each reference's instruction**, and the empty slot beyond the arena. -/
theorem fetch_arena (program : Program) (reference : Nat) :
    fetch (Nat.digits 16 reference) (arena program) = slot (program.instruction? reference) := by
  have found := fetch_arenaAt program reference (program.code.size + 1) 0 1 (by norm_num) (fun _ => .inr rfl) (by
    by_cases inside : reference < program.code.size
    · exact .inl (by have := digits_length_le reference; omega)
    · exact .inr (by omega))
  simpa [arena] using found


/-! ## Machine configurations -/

def build : Build → Pattern
  | .values => node "ErBuildValues"
  | .tuple => node "ErBuildTuple"
  | .cons => node "ErBuildCons"
  | .apply function => node "ErBuildApply" [value function]
  | .primitive operator => node "ErBuildPrimitive" [primitive operator]
  | .actor operation => node "ErBuildActor" [actorOperation operation]

def fault : Fault → Pattern
  | .badarith => node "ErBadarith"
  | .badarg => node "ErBadarg"
  | .badfun actual => node "ErBadfun" [value actual]
  | .badarity function arguments => node "ErBadarity" [value function, values arguments]
  | .caseClause arguments => node "ErCaseClause" [values arguments]
  | .matchFail reason => node "ErMatchFail" [value reason]

def diagnostic : InternalError → Pattern
  | .missingCode reference => node "ErMissingCode" [code reference]
  | .unboundVariable index => node "ErUnboundVariable" [count index]
  | .invalidRecursiveGroup group slot => node "ErInvalidRecursiveGroup" [code group, count slot]
  | .returnArity expected actual => node "ErReturnArity" [count expected, count actual]
  | .comparisonProfileRequired left right => node "ErComparisonProfileRequired" [value left, value right]
  | .effectfulGuard => node "ErEffectfulGuard"

def actorRequest : ActorRequest → Pattern
  | .self => node "ErRSelf"
  | .spawn function => node "ErRSpawn" [value function]
  | .send receiver message => node "ErRSend" [node "ErPid" [number receiver], value message]
  | .peekMessage => node "ErRPeek"
  | .nextMessage => node "ErRNext"
  | .removeMessage => node "ErRRemove"
  | .waitInfinity => node "ErRWait"

/-- A continuation: its frames, innermost first, each holding the rest. -/
def continuation : Continuation → Pattern
  | [] => node "ErKDone"
  | .applyFunction arguments env :: rest => node "ErKApply" [codes arguments, environment env, continuation rest]
  | .letValues arity body env :: rest => node "ErKLet" [count arity, code body, environment env, continuation rest]
  | .sequence second env :: rest => node "ErKSequence" [code second, environment env, continuation rest]
  | .gather kind remaining env collected :: rest =>
      node "ErKGather" [build kind, codes remaining, environment env, values collected, continuation rest]
  | .caseArgument alternatives env :: rest => node "ErKCase" [clauses alternatives, environment env, continuation rest]
  | .guardResult arguments remaining body bound outer :: rest =>
      node "ErKGuard" [values arguments, clauses remaining, code body, environment bound, environment outer,
        continuation rest]
  | .guardRequired required arguments remaining outer :: rest =>
      node "ErKGuardRequired" [diagnostic required, values arguments, clauses remaining, environment outer,
        continuation rest]
  | .matchFail :: rest => node "ErKMatchFail" [continuation rest]

def state : MachineState → Pattern
  | .evaluate reference env k => node "ErEvaluate" [code reference, environment env, continuation k]
  | .returned results k => node "ErReturned" [values results, continuation k]
  | .choose arguments alternatives env k =>
      node "ErChoose" [values arguments, clauses alternatives, environment env, continuation k]
  | .request operation k => node "ErRequest" [actorRequest operation, continuation k]
  | .halted (.ok results) => node "ErDone" [values results]
  | .halted (.error raised) => node "ErFault" [fault raised]

/-- An internal error of the machine, a configuration with no step. -/
def invalid (error : InternalError) : Pattern := node "ErInvalid" [diagnostic error]

/-- **A configuration**: the program's arena with the machine state. -/
def configuration (program : Program) (current : MachineState) : Pattern := node "ErRun" [arena program, state current]

/-- The configuration a step that raises an internal error reaches. -/
def stuck (program : Program) (error : InternalError) : Pattern := node "ErRun" [arena program, invalid error]


/-! ## Distinct configurations have distinct terms -/

@[simp] theorem value_inj {v w : Value} : value v = value w ↔ v = w := ⟨value_injective v w, congrArg value⟩

@[simp] theorem values_inj : ∀ {vs ws : List Value}, values vs = values ws ↔ vs = ws
  | [], [] => by simp
  | [], _ :: _ => by simp [values, node]
  | _ :: _, [] => by simp [values, node]
  | v :: vs, w :: ws => by simp [values, node, values_inj]

@[simp] theorem environment_inj : ∀ {vs ws : List Value}, environment vs = environment ws ↔ vs = ws
  | [], [] => by simp
  | [], _ :: _ => by simp [environment, node]
  | _ :: _, [] => by simp [environment, node]
  | v :: vs, w :: ws => by simp [environment, node, environment_inj]

@[simp] theorem count_inj {a b : Nat} : count a = count b ↔ a = b := ⟨count_injective, congrArg count⟩
@[simp] theorem code_inj {a b : Nat} : code a = code b ↔ a = b := ⟨code_injective, congrArg code⟩
@[simp] theorem number_inj {a b : Nat} : number a = number b ↔ a = b := ⟨number_injective, congrArg number⟩
@[simp] theorem literal_inj {a b : Literal} : literal a = literal b ↔ a = b := ⟨literal_injective, congrArg literal⟩

@[simp] theorem codes_inj : ∀ {as bs : List Code}, codes as = codes bs ↔ as = bs
  | [], [] => by simp
  | [], _ :: _ => by simp [codes, node]
  | _ :: _, [] => by simp [codes, node]
  | a :: as, b :: bs => by
      have ih := codes_inj (as := as) (bs := bs)
      constructor
      · intro same
        simp only [codes, List.foldr_cons, node, Pattern.apply.injEq, List.cons.injEq, true_and, and_true] at same
        rw [code_inj.mp same.1, ih.mp same.2]
      · intro same; rw [same]

@[simp] theorem primitive_inj {a b : Primitive} : primitive a = primitive b ↔ a = b := by
  constructor
  · intro same; cases a <;> cases b <;> simp_all [primitive, node]
  · exact congrArg primitive

@[simp] theorem actorOperation_inj {a b : ActorOperation} : actorOperation a = actorOperation b ↔ a = b := by
  constructor
  · intro same; cases a <;> cases b <;> simp_all [actorOperation, node]
  · exact congrArg actorOperation

theorem matchPattern_injective (p : MatchPattern) : ∀ q, matchPattern p = matchPattern q → p = q := by
  refine MatchPattern.rec
    (motive_1 := fun p => ∀ q, matchPattern p = matchPattern q → p = q)
    (motive_2 := fun ps => ∀ qs, matchPatterns ps = matchPatterns qs → ps = qs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p
  · intro q same; cases q <;> simp [matchPattern, node] at same ⊢
  · intro q same; cases q <;> simp [matchPattern, node] at same ⊢
  · intro datum q same; cases q <;> simp [matchPattern, node] at same ⊢; exact same
  · intro index q same; cases q <;> simp [matchPattern, node] at same ⊢; exact same
  · intro inner ih q same; cases q <;> simp [matchPattern, node] at same ⊢; exact ih _ same
  · intro fields ih q same; cases q <;> simp [matchPattern, node] at same ⊢; exact ih _ same
  · intro head tail headIH tailIH q same; cases q <;> simp [matchPattern, node] at same ⊢
    exact ⟨headIH _ same.1, tailIH _ same.2⟩
  · intro qs same; cases qs <;> simp [matchPatterns, node] at same ⊢
  · intro head tail headIH tailIH qs same; cases qs <;> simp [matchPatterns, node] at same ⊢
    exact ⟨headIH _ same.1, tailIH _ same.2⟩

@[simp] theorem matchPattern_inj {p q : MatchPattern} : matchPattern p = matchPattern q ↔ p = q :=
  ⟨matchPattern_injective p q, congrArg matchPattern⟩

@[simp] theorem matchPatterns_inj : ∀ {ps qs : List MatchPattern}, matchPatterns ps = matchPatterns qs ↔ ps = qs
  | [], [] => by simp
  | [], _ :: _ => by simp [matchPatterns, node]
  | _ :: _, [] => by simp [matchPatterns, node]
  | p :: ps, q :: qs => by simp [matchPatterns, node, matchPatterns_inj]

@[simp] theorem clauses_inj : ∀ {cs ds : List Clause}, clauses cs = clauses ds ↔ cs = ds
  | [], [] => by simp
  | [], _ :: _ => by simp [clauses, node]
  | _ :: _, [] => by simp [clauses, node]
  | ⟨p, g, b⟩ :: cs, ⟨p', g', b'⟩ :: ds => by simp [clauses, node, clauses_inj, and_assoc]

@[simp] theorem definitions_inj : ∀ {cs ds : List FunctionDefinition}, definitions cs = definitions ds ↔ cs = ds
  | [], [] => by simp
  | [], _ :: _ => by simp [definitions, node]
  | _ :: _, [] => by simp [definitions, node]
  | ⟨a, b⟩ :: cs, ⟨a', b'⟩ :: ds => by simp [definitions, node, definitions_inj, and_assoc]

@[simp] theorem instruction_inj {i j : Instruction} : instruction i = instruction j ↔ i = j := by
  constructor
  · intro same; cases i <;> cases j <;> simp_all [instruction, node]
  · exact congrArg instruction

@[simp] theorem build_inj {a b : Build} : build a = build b ↔ a = b := by
  constructor
  · intro same; cases a <;> cases b <;> simp_all [build, node]
  · exact congrArg build

@[simp] theorem fault_inj {a b : Fault} : fault a = fault b ↔ a = b := by
  constructor
  · intro same; cases a <;> cases b <;> simp_all [fault, node]
  · exact congrArg fault

@[simp] theorem diagnostic_inj {a b : InternalError} : diagnostic a = diagnostic b ↔ a = b := by
  constructor
  · intro same; cases a <;> cases b <;> simp_all [diagnostic, node]
  · exact congrArg diagnostic

@[simp] theorem actorRequest_inj {a b : ActorRequest} : actorRequest a = actorRequest b ↔ a = b := by
  constructor
  · intro same; cases a <;> cases b <;> simp_all [actorRequest, node]
  · exact congrArg actorRequest

@[simp] theorem continuation_inj : ∀ {k l : Continuation}, continuation k = continuation l ↔ k = l := by
  intro k
  induction k with
  | nil => intro l; cases l with
    | nil => simp
    | cons frame _ => cases frame <;> simp [continuation, node]
  | cons frame rest ih =>
      intro l
      cases l with
      | nil => cases frame <;> simp [continuation, node]
      | cons other others =>
          cases frame <;> cases other <;> simp [continuation, node, ih, and_assoc]

@[simp] theorem state_inj {s t : MachineState} : state s = state t ↔ s = t := by
  constructor
  · intro same
    cases s with
    | halted result =>
        cases t with
        | halted other => cases result <;> cases other <;> simp_all [state, node]
        | _ => cases result <;> simp_all [state, node]
    | _ =>
        cases t with
        | halted other => cases other <;> simp_all [state, node]
        | _ => simp_all [state, node]
  · exact congrArg state

/-- **Distinct machine states of one program have distinct configurations.** -/
theorem configuration_injective (program : Program) {s t : MachineState}
    (same : configuration program s = configuration program t) : s = t := by
  simpa [configuration, node] using same

/-- A configuration is never the configuration of an internal error. -/
theorem configuration_ne_stuck (program : Program) (s : MachineState) (error : InternalError) :
    configuration program s ≠ stuck program error := by
  cases s with
  | halted result => cases result <;> simp [configuration, stuck, state, invalid, node]
  | _ => simp [configuration, stuck, state, invalid, node]

/-! ## Decoding -/

open Classical in
/-- The datum a term encodes, when it encodes one. -/
noncomputable def decode {α : Type} (encode : α → Pattern) (t : Pattern) : Option α :=
  if h : ∃ x, encode x = t then some (Classical.choose h) else none

theorem decode_encode {α : Type} {encode : α → Pattern} (injective : Function.Injective encode) (x : α) :
    decode encode (encode x) = some x := by
  have h : ∃ y, encode y = encode x := ⟨x, rfl⟩
  unfold decode
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg some (injective (Classical.choose_spec h))

end Mettapedia.Languages.Erlang.TermEncoding
