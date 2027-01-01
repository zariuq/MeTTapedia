module

public import Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop.Rules

/-!
# The six-rule loop, written as a language

`Rules` states the loop as a table of rules. Here its rules are written as one writes them in a language, with
variables and a rest: `{event e, turn m, past h, ...rest} ~> {past (add (user e) h), turn think, ...rest}` (`written`).
The language does with the coded facts of a state what the table says, and nothing else (`written_iff`). So the four
theories are four languages (`coreText`, `lazyText`, `sharedText`, `calmText`), and the answers to "is there a map that
leaves the state alone?" are the same (`verdicts`), here for the language's own reduction of a bag.

The world has no such rules. What the model answers is not a function of what it was asked, and a variable that only the
right side has is no rewrite.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop

open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.GSLT.Compilation
open Mettapedia.GSLT.Compilation.BagRewritesOnTheStep

/-! ## The facts as terms -/

def codeText (t : String) : Pattern := .apply t []

def codeNumber : ℕ → Pattern
  | 0 => .apply "Zero" []
  | n + 1 => .apply "Next" [codeNumber n]

def codeEntry : Entry → Pattern
  | .user t => .apply "User" [codeText t]
  | .did c o => .apply "Did" [codeText c, codeText o]
  | .nagged t => .apply "Nagged" [codeText t]
  | .rested => .apply "Rested" []
  | .refused c => .apply "Refused" [codeText c]

def codeHistory : List Entry → Pattern
  | [] => .apply "Empty" []
  | e :: h => .apply "Add" [codeEntry e, codeHistory h]

def codeReply : Reply → Pattern
  | .wants c => .apply "Wants" [codeText c]
  | .tells t => .apply "Says" [codeText t]
  | .rests => .apply "Rests" []

def codeMode : Mode → Pattern
  | .think => .apply "Think" []
  | .rest => .apply "Rest" []

/-- A fact as a term of the language. -/
def code : Fact → Pattern
  | .event t => .apply "Event" [codeText t]
  | .turn m => .apply "Turn" [codeMode m]
  | .number n => .apply "At" [codeNumber n]
  | .past h => .apply "Past" [codeHistory h]
  | .askModel n h => .apply "AskModel" [codeNumber n, codeHistory h]
  | .answer n r => .apply "Answer" [codeNumber n, codeReply r]
  | .runTool n c => .apply "RunTool" [codeNumber n, codeText c]
  | .result n c o => .apply "Result" [codeNumber n, codeText c, codeText o]

theorem codeText_injective : Function.Injective codeText := fun _ _ same => by simpa [codeText] using same

theorem codeNumber_injective : Function.Injective codeNumber := by
  intro n
  induction n with
  | zero => rintro (_ | m) same <;> simp [codeNumber] at same ⊢
  | succ n ih =>
      rintro (_ | m) same <;> simp [codeNumber] at same ⊢
      exact ih same

theorem codeEntry_injective : Function.Injective codeEntry := by
  rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) same <;> simp [codeEntry, codeText] at same ⊢ <;> exact same

theorem codeHistory_injective : Function.Injective codeHistory := by
  intro h
  induction h with
  | nil => rintro (_ | ⟨_, _⟩) same <;> simp [codeHistory] at same ⊢
  | cons e h ih =>
      rintro (_ | ⟨_, _⟩) same <;> simp [codeHistory] at same ⊢
      exact ⟨codeEntry_injective same.1, ih same.2⟩

theorem codeReply_injective : Function.Injective codeReply := by
  rintro (_ | _ | _) (_ | _ | _) same <;> simp [codeReply, codeText] at same ⊢ <;> exact same

theorem codeMode_injective : Function.Injective codeMode := by
  rintro (_ | _) (_ | _) same <;> simp [codeMode] at same ⊢

theorem code_injective : Function.Injective code := by
  rintro (_ | _ | _ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _ | _ | _) same <;> simp [code] at same ⊢ <;>
    simp [codeText_injective.eq_iff, codeNumber_injective.eq_iff, codeHistory_injective.eq_iff,
      codeReply_injective.eq_iff, codeMode_injective.eq_iff] at same <;> exact same

/-! ## The rules as rewrites -/

/-- A rewrite of bags with a rest. -/
def bagRewrite (name : String) (takes makes : List Pattern) : RewriteRule where
  name := name
  typeContext := []
  premises := []
  left := .collection .hashBag takes (some "rest")
  right := .collection .hashBag makes (some "rest")

/-- **The rules as they are written.** -/
def written : Name → RewriteRule
  | .hear => bagRewrite "Hear" [.apply "Event" [.fvar "e"], .apply "Turn" [.fvar "m"], .apply "Past" [.fvar "h"]]
      [.apply "Past" [.apply "Add" [.apply "User" [.fvar "e"], .fvar "h"]], .apply "Turn" [.apply "Think" []]]
  | .ask => bagRewrite "Ask" [.apply "Turn" [.apply "Think" []], .apply "At" [.fvar "n"], .apply "Past" [.fvar "h"]]
      [.apply "AskModel" [.fvar "n", .fvar "h"], .apply "At" [.apply "Next" [.fvar "n"]], .apply "Past" [.fvar "h"]]
  | .act => bagRewrite "Act" [.apply "Answer" [.fvar "n", .apply "Wants" [.fvar "c"]]]
      [.apply "RunTool" [.fvar "n", .fvar "c"]]
  | .note => bagRewrite "Note" [.apply "Result" [.fvar "n", .fvar "c", .fvar "o"], .apply "Past" [.fvar "h"]]
      [.apply "Past" [.apply "Add" [.apply "Did" [.fvar "c", .fvar "o"], .fvar "h"]], .apply "Turn" [.apply "Think" []]]
  | .nag => bagRewrite "Nag" [.apply "Answer" [.fvar "n", .apply "Says" [.fvar "t"]], .apply "Past" [.fvar "h"]]
      [.apply "Past" [.apply "Add" [.apply "Nagged" [.fvar "t"], .fvar "h"]], .apply "Turn" [.apply "Think" []]]
  | .pause => bagRewrite "Pause" [.apply "Answer" [.fvar "n", .apply "Rests" []], .apply "Past" [.fvar "h"]]
      [.apply "Past" [.apply "Add" [.apply "Rested" [], .fvar "h"]], .apply "Turn" [.apply "Rest" []]]
  | .doze => bagRewrite "Doze" [.apply "Turn" [.apply "Think" []]] [.apply "Turn" [.apply "Rest" []]]
  | .hush => bagRewrite "Hush" [.apply "Answer" [.fvar "n", .apply "Says" [.fvar "t"]], .apply "Past" [.fvar "h"]]
      [.apply "Past" [.apply "Add" [.apply "Rested" [], .fvar "h"]], .apply "Turn" [.apply "Rest" []]]
  | .record => bagRewrite "Record" [.apply "Answer" [.fvar "n", .apply "Rests" []], .apply "Past" [.fvar "h"]]
      [.apply "Past" [.apply "Add" [.apply "Rested" [], .fvar "h"]], .apply "Turn" [.apply "Think" []]]
  | .merge => bagRewrite "Merge" [.apply "Turn" [.fvar "m"], .apply "Turn" [.fvar "k"]] [.apply "Turn" [.apply "Think" []]]
  | .forget => bagRewrite "Forget" [.apply "Past" [.apply "Add" [.fvar "e", .fvar "h"]]] [.apply "Past" [.fvar "h"]]
  | .refuse => bagRewrite "Refuse" [.apply "Answer" [.fvar "n", .apply "Wants" [.fvar "c"]], .apply "Past" [.fvar "h"]]
      [.apply "Past" [.apply "Add" [.apply "Refused" [.fvar "c"], .fvar "h"]], .apply "Turn" [.apply "Think" []]]
  | .answers => bagRewrite "Answers" [.apply "AskModel" [.fvar "n", .fvar "h"]] [.apply "Answer" [.fvar "n", .fvar "r"]]
  | .returns => bagRewrite "Returns" [.apply "RunTool" [.fvar "n", .fvar "c"]]
      [.apply "Result" [.fvar "n", .fvar "c", .fvar "o"]]

/-! ## What is written is what the table says -/

/-- Fill the variables of an application in. -/
theorem fill_apply (b : Bindings) (label : String) (args : List Pattern) :
    applyBindings b (.apply label args) = .apply label (args.map (applyBindings b)) := by
  rw [applyBindings]

theorem bagRewrite_iff {name : String} {takes makes : List Pattern} {s t : Multiset Pattern} :
    authored.book (bagRewrite name takes makes) s t ↔ ∃ (b : Bindings) (rest : Multiset Pattern),
      s = (takes.map (applyBindings b)).foldr Multiset.cons rest ∧
        t = (makes.map (applyBindings b)).foldr Multiset.cons rest := by
  have unfolded : ∀ (list : List Pattern) (rest : Multiset Pattern),
      (list : Multiset Pattern) + rest = list.foldr Multiset.cons rest := by
    intro list rest
    induction list with
    | nil => simp
    | cons p list ih => rw [← Multiset.cons_coe, Multiset.cons_add, ih, List.foldr_cons]
  constructor
  · rintro ⟨_, _, rest, ⟨left, right, restName, b, isLeft, isRight, rfl, rfl⟩, rfl, rfl⟩
    simp only [bagRewrite, Pattern.collection.injEq, true_and, Option.some.injEq] at isLeft isRight
    obtain ⟨rfl, -⟩ := isLeft
    obtain ⟨rfl, -⟩ := isRight
    exact ⟨b, rest, unfolded _ _, unfolded _ _⟩
  · rintro ⟨b, rest, rfl, rfl⟩
    exact ⟨_, _, rest, ⟨takes, makes, "rest", b, rfl, rfl, rfl, rfl⟩, (unfolded _ _).symm, (unfolded _ _).symm⟩

/-- Take one coded fact out of the code of a state. -/
theorem peel {s : Multiset Fact} {p : Pattern} {q : Multiset Pattern} (same : s.map code = p ::ₘ q) :
    ∃ f s', s = f ::ₘ s' ∧ code f = p ∧ s'.map code = q := by
  obtain ⟨f, inS, coded, rest⟩ := (Multiset.map_eq_cons code s q p).mpr same
  exact ⟨f, s.erase f, (Multiset.cons_erase inS).symm, coded, rest⟩

section Read

variable {f : Fact} {p q o : Pattern}

theorem read_event (coded : code f = .apply "Event" [p]) : ∃ t, f = .event t ∧ p = codeText t := by
  cases f <;> simp [code] at coded; exact ⟨_, rfl, coded.symm⟩

theorem read_turn (coded : code f = .apply "Turn" [p]) : ∃ m, f = .turn m ∧ p = codeMode m := by
  cases f <;> simp [code] at coded; exact ⟨_, rfl, coded.symm⟩

theorem read_number (coded : code f = .apply "At" [p]) : ∃ n, f = .number n ∧ p = codeNumber n := by
  cases f <;> simp [code] at coded; exact ⟨_, rfl, coded.symm⟩

theorem read_past (coded : code f = .apply "Past" [p]) : ∃ h, f = .past h ∧ p = codeHistory h := by
  cases f <;> simp [code] at coded; exact ⟨_, rfl, coded.symm⟩

theorem read_history {h : List Entry} (coded : codeHistory h = .apply "Add" [p, q]) :
    ∃ e h', h = e :: h' ∧ p = codeEntry e ∧ q = codeHistory h' := by
  cases h <;> simp [codeHistory] at coded; exact ⟨_, _, rfl, coded.1.symm, coded.2.symm⟩

theorem read_answer (coded : code f = .apply "Answer" [p, q]) :
    ∃ n r, f = .answer n r ∧ p = codeNumber n ∧ q = codeReply r := by
  cases f <;> simp [code] at coded; exact ⟨_, _, rfl, coded.1.symm, coded.2.symm⟩

theorem read_result (coded : code f = .apply "Result" [p, q, o]) :
    ∃ n c t, f = .result n c t ∧ p = codeNumber n ∧ q = codeText c ∧ o = codeText t := by
  cases f <;> simp [code] at coded; exact ⟨_, _, _, rfl, coded.1.symm, coded.2.1.symm, coded.2.2.symm⟩

end Read

/-- **What is written is what the table says**, on the code of a state. -/
theorem written_iff {r : Name} (own : r ∉ world) {s : Multiset Fact} {t' : Multiset Pattern} :
    authored.book (written r) (s.map code) t' ↔ ∃ t, t' = t.map code ∧ loop r s t := by
  cases r <;> simp only [world, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, not_false_eq_true,
    or_true, true_or, not_true] at own <;> rw [written, bagRewrite_iff] <;>
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, fill_apply] <;> constructor
  case hear.mp =>
    rintro ⟨b, rest', same, rfl⟩
    obtain ⟨_, s₁, rfl, first, same₁⟩ := peel same
    obtain ⟨_, s₂, rfl, second, same₂⟩ := peel same₁
    obtain ⟨_, s₃, rfl, third, rfl⟩ := peel same₂
    obtain ⟨e, rfl, isE⟩ := read_event first
    obtain ⟨m, rfl, isM⟩ := read_turn second
    obtain ⟨h, rfl, isH⟩ := read_past third
    refine ⟨_, ?_, _, _, s₃, .hear e m h, by simp, rfl⟩
    simp [code, codeHistory, codeEntry, codeMode, isE, isH]
  case hear.mpr =>
    rintro ⟨_, rfl, _, _, rest, row, rfl, rfl⟩
    cases row with
    | hear e m h =>
      refine ⟨[("e", codeText e), ("m", codeMode m), ("h", codeHistory h)], rest.map code, ?_, ?_⟩ <;>
        simp [applyBindings, code, codeHistory, codeEntry, codeMode]
  case ask.mp =>
    rintro ⟨b, rest', same, rfl⟩
    obtain ⟨_, s₁, rfl, first, same₁⟩ := peel same
    obtain ⟨_, s₂, rfl, second, same₂⟩ := peel same₁
    obtain ⟨_, s₃, rfl, third, rfl⟩ := peel same₂
    obtain ⟨m, rfl, isM⟩ := read_turn first
    obtain ⟨n, rfl, isN⟩ := read_number second
    obtain ⟨h, rfl, isH⟩ := read_past third
    obtain rfl : m = .think := codeMode_injective isM.symm
    refine ⟨_, ?_, _, _, s₃, .ask n h, by simp, rfl⟩
    simp [code, codeNumber, isN, isH]
  case ask.mpr =>
    rintro ⟨_, rfl, _, _, rest, row, rfl, rfl⟩
    cases row with
    | ask n h =>
      refine ⟨[("n", codeNumber n), ("h", codeHistory h)], rest.map code, ?_, ?_⟩ <;>
        simp [applyBindings, code, codeNumber, codeMode]
  case act.mp =>
    rintro ⟨b, rest', same, rfl⟩
    obtain ⟨_, s₁, rfl, first, rfl⟩ := peel same
    obtain ⟨n, r, rfl, isN, isR⟩ := read_answer first
    cases r <;> simp [codeReply] at isR
    case wants c =>
      refine ⟨_, ?_, _, _, s₁, .act n c, by simp, rfl⟩
      simp [code, isN, isR]
  case act.mpr =>
    rintro ⟨_, rfl, _, _, rest, row, rfl, rfl⟩
    cases row with
    | act n c =>
      refine ⟨[("n", codeNumber n), ("c", codeText c)], rest.map code, ?_, ?_⟩ <;>
        simp [applyBindings, code, codeReply]
  case note.mp =>
    rintro ⟨b, rest', same, rfl⟩
    obtain ⟨_, s₁, rfl, first, same₁⟩ := peel same
    obtain ⟨_, s₂, rfl, second, rfl⟩ := peel same₁
    obtain ⟨n, c, o, rfl, isN, isC, isO⟩ := read_result first
    obtain ⟨h, rfl, isH⟩ := read_past second
    refine ⟨_, ?_, _, _, s₂, .note n c o h, by simp, rfl⟩
    simp [code, codeHistory, codeEntry, codeMode, isC, isO, isH]
  case note.mpr =>
    rintro ⟨_, rfl, _, _, rest, row, rfl, rfl⟩
    cases row with
    | note n c o h =>
      refine ⟨[("n", codeNumber n), ("c", codeText c), ("o", codeText o), ("h", codeHistory h)], rest.map code, ?_, ?_⟩ <;>
        simp [applyBindings, code, codeHistory, codeEntry, codeMode]
  case nag.mp =>
    rintro ⟨b, rest', same, rfl⟩
    obtain ⟨_, s₁, rfl, first, same₁⟩ := peel same
    obtain ⟨_, s₂, rfl, second, rfl⟩ := peel same₁
    obtain ⟨n, r, rfl, isN, isR⟩ := read_answer first
    obtain ⟨h, rfl, isH⟩ := read_past second
    cases r <;> simp [codeReply] at isR
    case tells t =>
      refine ⟨_, ?_, _, _, s₂, .nag n t h, by simp, rfl⟩
      simp [code, codeHistory, codeEntry, codeMode, isR, isH]
  case nag.mpr =>
    rintro ⟨_, rfl, _, _, rest, row, rfl, rfl⟩
    cases row with
    | nag n t h =>
      refine ⟨[("n", codeNumber n), ("t", codeText t), ("h", codeHistory h)], rest.map code, ?_, ?_⟩ <;>
        simp [applyBindings, code, codeHistory, codeEntry, codeMode, codeReply]
  case pause.mp =>
    rintro ⟨b, rest', same, rfl⟩
    obtain ⟨_, s₁, rfl, first, same₁⟩ := peel same
    obtain ⟨_, s₂, rfl, second, rfl⟩ := peel same₁
    obtain ⟨n, r, rfl, isN, isR⟩ := read_answer first
    obtain ⟨h, rfl, isH⟩ := read_past second
    obtain rfl : r = .rests := codeReply_injective isR.symm
    refine ⟨_, ?_, _, _, s₂, .pause n h, by simp, rfl⟩
    simp [code, codeHistory, codeEntry, codeMode, isH]
  case pause.mpr =>
    rintro ⟨_, rfl, _, _, rest, row, rfl, rfl⟩
    cases row with
    | pause n h =>
      refine ⟨[("n", codeNumber n), ("h", codeHistory h)], rest.map code, ?_, ?_⟩ <;>
        simp [applyBindings, code, codeHistory, codeEntry, codeMode, codeReply]
  case doze.mp =>
    rintro ⟨b, rest', same, rfl⟩
    obtain ⟨_, s₁, rfl, first, rfl⟩ := peel same
    obtain ⟨m, rfl, isM⟩ := read_turn first
    obtain rfl : m = .think := codeMode_injective isM.symm
    refine ⟨_, ?_, _, _, s₁, .doze, by simp, rfl⟩
    simp [code, codeMode]
  case doze.mpr =>
    rintro ⟨_, rfl, _, _, rest, row, rfl, rfl⟩
    cases row with
    | doze =>
      refine ⟨[], rest.map code, ?_, ?_⟩ <;> simp [code, codeMode]
  case hush.mp =>
    rintro ⟨b, rest', same, rfl⟩
    obtain ⟨_, s₁, rfl, first, same₁⟩ := peel same
    obtain ⟨_, s₂, rfl, second, rfl⟩ := peel same₁
    obtain ⟨n, r, rfl, isN, isR⟩ := read_answer first
    obtain ⟨h, rfl, isH⟩ := read_past second
    cases r <;> simp [codeReply] at isR
    case tells t =>
      refine ⟨_, ?_, _, _, s₂, .hush n t h, by simp, rfl⟩
      simp [code, codeHistory, codeEntry, codeMode, isH]
  case hush.mpr =>
    rintro ⟨_, rfl, _, _, rest, row, rfl, rfl⟩
    cases row with
    | hush n t h =>
      refine ⟨[("n", codeNumber n), ("t", codeText t), ("h", codeHistory h)], rest.map code, ?_, ?_⟩ <;>
        simp [applyBindings, code, codeHistory, codeEntry, codeMode, codeReply]
  case record.mp =>
    rintro ⟨b, rest', same, rfl⟩
    obtain ⟨_, s₁, rfl, first, same₁⟩ := peel same
    obtain ⟨_, s₂, rfl, second, rfl⟩ := peel same₁
    obtain ⟨n, r, rfl, isN, isR⟩ := read_answer first
    obtain ⟨h, rfl, isH⟩ := read_past second
    obtain rfl : r = .rests := codeReply_injective isR.symm
    refine ⟨_, ?_, _, _, s₂, .record n h, by simp, rfl⟩
    simp [code, codeHistory, codeEntry, codeMode, isH]
  case record.mpr =>
    rintro ⟨_, rfl, _, _, rest, row, rfl, rfl⟩
    cases row with
    | record n h =>
      refine ⟨[("n", codeNumber n), ("h", codeHistory h)], rest.map code, ?_, ?_⟩ <;>
        simp [applyBindings, code, codeHistory, codeEntry, codeMode, codeReply]
  case merge.mp =>
    rintro ⟨b, rest', same, rfl⟩
    obtain ⟨_, s₁, rfl, first, same₁⟩ := peel same
    obtain ⟨_, s₂, rfl, second, rfl⟩ := peel same₁
    obtain ⟨m, rfl, -⟩ := read_turn first
    obtain ⟨k, rfl, -⟩ := read_turn second
    refine ⟨_, ?_, _, _, s₂, .merge m k, by simp, rfl⟩
    simp [code, codeMode]
  case merge.mpr =>
    rintro ⟨_, rfl, _, _, rest, row, rfl, rfl⟩
    cases row with
    | merge m k =>
      refine ⟨[("m", codeMode m), ("k", codeMode k)], rest.map code, ?_, ?_⟩ <;>
        simp [applyBindings, code, codeMode]
  case forget.mp =>
    rintro ⟨b, rest', same, rfl⟩
    obtain ⟨_, s₁, rfl, first, rfl⟩ := peel same
    obtain ⟨h, rfl, isH⟩ := read_past first
    obtain ⟨e, h', rfl, -, isH'⟩ := read_history isH.symm
    refine ⟨_, ?_, _, _, s₁, .forget e h', by simp, rfl⟩
    simp [code, isH']
  case forget.mpr =>
    rintro ⟨_, rfl, _, _, rest, row, rfl, rfl⟩
    cases row with
    | forget e h =>
      refine ⟨[("e", codeEntry e), ("h", codeHistory h)], rest.map code, ?_, ?_⟩ <;>
        simp [applyBindings, code, codeHistory]

  case refuse.mp =>
    rintro ⟨b, rest', same, rfl⟩
    obtain ⟨_, s₁, rfl, first, same₁⟩ := peel same
    obtain ⟨_, s₂, rfl, second, rfl⟩ := peel same₁
    obtain ⟨n, r, rfl, isN, isR⟩ := read_answer first
    obtain ⟨h, rfl, isH⟩ := read_past second
    cases r <;> simp [codeReply] at isR
    case wants c =>
      refine ⟨_, ?_, _, _, s₂, .refuse n c h, by simp, rfl⟩
      simp [code, codeHistory, codeEntry, codeMode, isR, isH]
  case refuse.mpr =>
    rintro ⟨_, rfl, _, _, rest, row, rfl, rfl⟩
    cases row with
    | refuse n c h =>
      refine ⟨[("n", codeNumber n), ("c", codeText c), ("h", codeHistory h)], rest.map code, ?_, ?_⟩ <;>
        simp [applyBindings, code, codeHistory, codeEntry, codeMode, codeReply]

/-! ## The four languages -/

/-- A language with some of these rules. -/
def languageOf (names : List Name) : LanguageDef.Source where
  name := "Loop"
  types := ["Text", "Step", "Entry", "History", "Reply", "Mode", "Fact", "State"]
  terms := []
  equations := []
  rewrites := names.map written

def coreText : LanguageDef.Source := languageOf [.hear, .ask, .act, .note, .nag, .pause]
def lazyText : LanguageDef.Source := languageOf [.hear, .ask, .act, .note, .nag, .pause, .doze]
def sharedText : LanguageDef.Source := languageOf [.hear, .ask, .act, .note, .pause]
def calmText : LanguageDef.Source := languageOf [.hear, .ask, .act, .note, .pause, .hush]

/-- **Each rule but those of the world compiles**, and so does each language with such rules. -/
theorem languageOf_compiles {names : List Name} (own : ∀ r ∈ names, r ∉ world) :
    ∃ program, compile (languageOf names) = .ok program := by
  have rules : ∃ program, lowerRules (names.map written) = .ok program := by
    induction names with
    | nil => exact ⟨[], rfl⟩
    | cons r names ih =>
        obtain ⟨others, compiled⟩ := ih fun r' inNames => own r' (List.mem_cons_of_mem _ inNames)
        have one : ∃ lowered, lowerRule (written r) = .ok lowered := by
          have := own r List.mem_cons_self
          cases r
          case answers | returns => simp [world] at this
          all_goals simp [lowerRule, written, bagRewrite, lowerEach?, RootRewritesOnTheStep.lower?,
            RootRewritesOnTheStep.lowerList?, freeVars, ruleDepthAligned, depthAligned, depthAlignedList, captureDepth,
            captureDepthList]
        obtain ⟨lowered, isLowered⟩ := one
        exact ⟨lowered :: others, by simp [lowerRules, isLowered, compiled]⟩
  simpa [compile, languageOf, LanguageDef.Source.hasAlgebraDeclarations] using rules

section Verdicts

variable {relEnv : RelationEnv} {names more : List Name}

/-- **The language reduces the code of a state** exactly as the loop with these rules moves on, and to the code of a
state again. -/
theorem bagStep_code_iff (own : ∀ r ∈ names, r ∉ world) {s : Multiset Fact} {t' : Multiset Pattern} :
    BagStep relEnv (languageOf names) (s.map code) t' ↔
      ∃ t, t' = t.map code ∧ loop.Step {r | r ∈ names} s t := by
  obtain ⟨program, compiled⟩ := languageOf_compiles own
  rw [← step_authored_iff compiled]
  constructor
  · rintro ⟨rule, inRules, fired⟩
    obtain ⟨r, inNames, rfl⟩ := List.mem_map.mp inRules
    obtain ⟨t, isCode, moved⟩ := (written_iff (own r inNames)).mp fired
    exact ⟨t, isCode, r, inNames, moved⟩
  · rintro ⟨t, isCode, r, inNames, moved⟩
    exact ⟨written r, List.mem_map_of_mem inNames, (written_iff (own r inNames)).mpr ⟨t, isCode, moved⟩⟩

/-- The states of the loop inside the bags of the language. -/
def codeMap (own : ∀ r ∈ names, r ∉ world) :
    loop.theory {r | r ∈ names} ⟶ ⟨sourceSystem relEnv (languageOf names)⟩ where
  mapTerm := Multiset.map code
  mapEquiv := congrArg _
  mapStep step := (bagStep_code_iff own).mpr ⟨_, rfl, step⟩

/-- **The coding covers**: so all that is said about the loop, modal statements and runs, holds of the language. -/
theorem codeMap_covers (own : ∀ r ∈ names, r ∉ world) : covers (codeMap (relEnv := relEnv) own) := by
  intro s t' step
  obtain ⟨t, rfl, moved⟩ := (bagStep_code_iff own).mp step
  exact ⟨t, moved, rfl⟩

/-- Is there a map of rewrite theories from one language to the other that leaves the bag alone? -/
def TextMap (relEnv : RelationEnv) (L M : LanguageDef.Source) : Prop :=
  ∃ f : (⟨sourceSystem relEnv L⟩ : OperationalTheory) ⟶ ⟨sourceSystem relEnv M⟩, f.mapTerm = id

/-- The same for maps that may take a step to a run. -/
def TextRunMap (relEnv : RelationEnv) (L M : LanguageDef.Source) : Prop :=
  ∃ f : (⟨sourceSystem relEnv L⟩ : PathTheory) ⟶ ⟨sourceSystem relEnv M⟩, f.mapTerm = id

/-- A language with more rules. -/
theorem textMap_of_subset (own : ∀ r ∈ names, r ∉ world) (own' : ∀ r ∈ more, r ∉ world) (sub : names ⊆ more) :
    TextMap relEnv (languageOf names) (languageOf more) := by
  obtain ⟨_, compiled⟩ := languageOf_compiles own
  obtain ⟨_, compiled'⟩ := languageOf_compiles own'
  exact ⟨⟨id, id, fun step => (step_authored_iff compiled').mp (((step_authored_iff compiled).mpr step).mono
    fun _ inRules => List.map_subset written sub inRules)⟩, rfl⟩

/-- A map between the languages, even one to runs, is a map between the loops. -/
theorem isRunMap_of_textRunMap (own : ∀ r ∈ names, r ∉ world) (own' : ∀ r ∈ more, r ∉ world)
    (map : TextRunMap relEnv (languageOf names) (languageOf more)) : IsRunMap {r | r ∈ names} {r | r ∈ more} := by
  obtain ⟨⟨_, _, mapStep⟩, rfl⟩ := map
  refine Book.exists_runMap_iff.mpr fun s t step => ?_
  obtain ⟨_, run, rfl⟩ := mapStep ((codeMap (relEnv := relEnv) own).mapStep step)
  have back : ∀ x y, (sourceSystem relEnv (languageOf more)).MultiStep x y → ∀ s, x = s.map code →
      ∃ t, y = t.map code ∧ loop.Reach {r | r ∈ more} s t := by
    intro x y run
    induction run with
    | refl => exact fun s same => ⟨s, same, .refl⟩
    | step step _ ih =>
        rintro s rfl
        obtain ⟨m, rfl, moved⟩ := (bagStep_code_iff own').mp step
        obtain ⟨t, isCode, rest⟩ := ih m rfl
        exact ⟨t, isCode, .head moved rest⟩
  obtain ⟨t', same, reached⟩ := back _ _ run s rfl
  exact Multiset.map_injective code_injective same ▸ reached

/-- **The verdicts, for the languages.** Adding `Doze` to `Core` is a map, taking `Nag` out is one from the smaller
language, putting `Hush` in is one again. Putting `Hush` in the place of `Nag` is not, and leaving `Doze` out again is
not, not even if a step may become a run. -/
theorem verdicts :
    TextMap relEnv coreText lazyText ∧ TextMap relEnv sharedText coreText ∧ TextMap relEnv sharedText calmText ∧
      ¬ TextRunMap relEnv coreText calmText ∧ ¬ TextRunMap relEnv lazyText coreText := by
  have core_own : ∀ r ∈ [Name.hear, .ask, .act, .note, .nag, .pause], r ∉ world := by simp [world]
  have lazy_own : ∀ r ∈ [Name.hear, .ask, .act, .note, .nag, .pause, .doze], r ∉ world := by simp [world]
  have shared_own : ∀ r ∈ [Name.hear, .ask, .act, .note, .pause], r ∉ world := by simp [world]
  have calm_own : ∀ r ∈ [Name.hear, .ask, .act, .note, .pause, .hush], r ∉ world := by simp [world]
  have isCore : {r | r ∈ [Name.hear, .ask, .act, .note, .nag, .pause]} = core := by
    ext r; cases r <;> simp [core]
  have isCalm : {r | r ∈ [Name.hear, .ask, .act, .note, .pause, .hush]} = calm := by
    ext r; cases r <;> simp [calm, shared, core]
  have isLazy : {r | r ∈ [Name.hear, .ask, .act, .note, .nag, .pause, .doze]} = lazy := by
    ext r; cases r <;> simp [lazy, core]
  refine ⟨textMap_of_subset core_own lazy_own (by simp), textMap_of_subset shared_own core_own (by simp),
    textMap_of_subset shared_own calm_own (by simp), fun map => not_core_to_calm ?_, fun map => not_lazy_to_core ?_⟩
  · exact isCore ▸ isCalm ▸ isRunMap_of_textRunMap core_own calm_own map
  · exact isLazy ▸ isCore ▸ isRunMap_of_textRunMap lazy_own core_own map

end Verdicts

#print axioms bagStep_code_iff
#print axioms codeMap_covers
#print axioms verdicts

end Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop
