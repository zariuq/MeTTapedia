module

public import Mettapedia.Computability.RegularLanguages.LexicalAgreement

/-!
# Lexical policy, streaming and optimization controls

The earlier one-letter rule loses to a longer keyword but survives
on its own definition. The keyword is deliberately declared twice.
A second decoder emits no payload at the primary acceptance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical.Controls

def i : GeneralizedRegex Char := .letters (· == 'i')
def keyword : GeneralizedRegex Char := .comp i (.letters (· == 'f'))
def expressions := [i,keyword,keyword,.epsilon]
def scan := Family.letters expressions

theorem correct : scan.Recognizes (expressions.map GeneralizedRegex.rule) :=
  Family.letters_correct _

theorem ties :
    scan.choices id ['i','f'] = [⟨1,2⟩,⟨2,2⟩,⟨0,1⟩] ∧
    scan.choices (fun _ => ()) ['i','f'] = [⟨1,2⟩] ∧
    scan.choices id [] = [] ∧ scan.choices id ['x'] = [] := by decide +kernel

/-- Order is part of the selection contract, irrespective of equality
of the accepted languages. -/
theorem reversed_priority :
    select LexerMatch.length [⟨2,2⟩,⟨1,2⟩] ≠ select LexerMatch.length [⟨1,2⟩,⟨2,2⟩] := by
  decide +kernel

def decode (m : LexerMatch) : List (String × ℕ) :=
  match m.ruleIndex with
  | 0 => [("keyword",7),("letter",8)]
  | 1 => [("keyword",11),("keyword",19)]
  | 2 => [("keyword",22),("duplicate",23)]
  | _ => []

theorem payloads :
    (scan.alternatives decode ['i','f']).numbered =
      [(⟨⟨1,2⟩,"keyword",11⟩,0),(⟨⟨2,2⟩,"duplicate",23⟩,1),(⟨⟨0,1⟩,"letter",8⟩,2)] ∧
    (scan.alternatives decode ['i','f']).successors = [(2,true),(1,false)] := by
  decide +kernel

def partialDecode (m : LexerMatch) : List (String × ℕ) :=
  if m.length = 1 then [("letter",17)] else []

theorem no_promotion :
    (scan.alternatives partialDecode ['i','f']).primary = some 2 ∧
    (scan.alternatives partialDecode ['i','f']).numbered = [(⟨⟨0,1⟩,"letter",17⟩,0)] ∧
    (scan.alternatives partialDecode ['i','f']).successors = [(1,false)] := by
  decide +kernel

def classScan := Family.recognize LexerAutomatonControls.expressions
  LexerAutomatonControls.classOf LexerAutomatonControls.one

theorem class_correct :
    classScan.Recognizes (LexerAutomatonControls.expressions.map GeneralizedRegex.rule) :=
  Family.recognize_correct _ _ _ LexerAutomatonControls.alike

theorem distinct_definitions :
    classScan.choices id "if ".toList = [⟨0,2⟩,⟨1,2⟩] ∧
    classScan.choices id "iff".toList = [⟨1,3⟩,⟨0,2⟩] := by decide +kernel

def nullableIteration : GeneralizedRegex Char :=
  .minus (.star (.plus .epsilon i)) (.comp i i)

theorem nullable_iteration :
    let M := FiniteScan.compile nullableIteration
    M.accepts (M.read []) = true ∧ M.accepts (M.read ['i']) = true ∧
    M.accepts (M.read ['i','i']) = false ∧ M.accepts (M.read ['i','i','i']) = true ∧
    M.accepts (M.read ['i','f']) = false := by decide +kernel

def edits : List (Edit String) :=
  [⟨fun _ k => k == "A","X"⟩,
   ⟨fun p k => p == some "A" && k == "B","Y"⟩,
   ⟨fun p k => p == some "X" && k == "B","Z"⟩,
   ⟨fun _ k => k == "B","fallback"⟩]

def C := Edit.context edits ℕ

theorem physical :
    C.render none [("A",7),("B",8)] = [("X",7),("Y",8)] ∧
    C.render none [("A",7),("B",8)] ≠ [("X",7),("Z",8)] ∧
    C.render none [("A",7),("B",8)] ≠
      C.render none [("A",7)] ++ C.render none [("B",8)] ∧
    C.read none (C.join (C.summarize [("A",7)]) (C.summarize [("B",8)])) =
      [("X",7),("Y",8)] := by decide +kernel

def erase : Context String String String :=
  ⟨id,fun p k => if k = "A" then [] else if p = some "A" then ["seen"] else [k]⟩

theorem hidden_predecessor :
    erase.render none ["A","B"] = ["seen"] ∧ erase.render none ["B"] = ["B"] := by
  decide +kernel

end Mettapedia.Computability.RegularLanguages.Lexical.Controls

/-!
## Controls for live, failed and provisional scans

A small machine reads three words: 0, 00 and 11. Prefix 1 still
needs input, 10 can never be repaired, and 0 is accepted but cannot
yet be committed. A boundary between two zeros is unsafe even though
each side separately tokenizes without refusal.
-/

namespace Mettapedia.Computability.RegularLanguages.Lexical.StreamControls

def rules : List (LexerRule Bool) :=
  [.literal [false],.literal [false,false],.literal [true,true]]

abbrev State := Option (Bool × Bool)

def start : State := none

def step : State → Bool → Option State
  | none,a => some (some (a,false))
  | some (b,false),a => if a = b then some (some (a,true)) else none
  | some (_,true),_ => none

def first : State → Option ℕ
  | some (false,false) => some 0
  | some (false,true) => some 1
  | some (true,true) => some 2
  | _ => none

def scanner : Recognizer Bool where
  machine := ⟨State,Bool,id,start,step,first⟩
  count := 3
  marked s i := decide (first s = some i)

def needs : State → ℕ → List Bool → Prop
  | none,i,w => (i=0 ∧ w=[false]) ∨ (i=1 ∧ w=[false,false]) ∨ (i=2 ∧ w=[true,true])
  | some (false,false),i,w => (i=0 ∧ w=[]) ∨ (i=1 ∧ w=[false])
  | some (true,false),i,w => i=2 ∧ w=[true]
  | some (false,true),i,w => i=1 ∧ w=[]
  | some (true,true),i,w => i=2 ∧ w=[]

theorem correct : scanner.Recognizes rules := by
  refine scanner.of_residuals (rules := rules) (by decide) needs ?_ ?_ ?_
  · intro i w
    change needs none i w ↔ _
    match i with
    | 0 | 1 | 2 => simp [needs,Accepted,rules,LexerRule.literal]; rfl
    | i+3 => simp [needs,Accepted,rules]
  · intro s i
    change decide (first s = some i) = true ↔ _
    rcases s with _ | ⟨a,b⟩
    · simp [first,needs]
    cases a <;> cases b <;> simp [first,needs,eq_comm]
  · intro s i c w
    change needs s i (c :: w) ↔ ∃ t, step s c = some t ∧ needs t i w
    rcases s with _ | ⟨a,b⟩
    · cases c <;> simp [step,needs]
    cases a <;> cases b <;> cases c <;> simp [step,needs]

deriving instance DecidableEq for Recognizer.Status

def live := @Recognizer.tabulated Bool scanner
  (inferInstanceAs (Fintype (Option State))) (inferInstanceAs (DecidableEq (Option State))) [false,true] (fun a =>
  ⟨a,by cases a <;> simp,rfl⟩)

theorem states :
    scanner.scanStatus live false [] = .idle ∧
    scanner.scanStatus live true [] = .eof ∧
    scanner.scanStatus live false [true] = .incomplete ∧
    scanner.scanStatus live false [true,false] = .refused ∧
    scanner.scanStatus live false [false] = .provisional ⟨0,1⟩ ∧
    scanner.scanStatus live false [false,false] = .ready ⟨1,2⟩ ∧
    scanner.scanStatus live true [false] = .ready ⟨0,1⟩ ∧
    scanner.scanStatus live true [true] = .refused := by decide +kernel

theorem replay :
    (scanner.drain correct live 7 [false,true]).tokens = [⟨0,[false]⟩] ∧
    (scanner.drain correct live 7 [false,true]).pending = [true] ∧
    Recognizer.finish rules
      (scanner.resume correct live (scanner.drain correct live 7 [false,true]) [true]) =
      ⟨[⟨0,[false]⟩,⟨2,[true,true]⟩],[],none⟩ := by decide +kernel

theorem permanent :
    ∀ ys, lexOne rules ([true,false] ++ ys) = none :=
  (Recognizer.refused_iff correct live (by decide)).mp states.2.2.2.1

theorem unsafe_cut :
    (tokenizeFrom rules 0 [false]).refusedAt = none ∧
      (tokenizeFrom rules 1 [false]).refusedAt = none ∧
      tokenizeFrom rules 0 [false,false] ≠
        attach (tokenizeFrom rules 0 [false]).tokens (tokenizeFrom rules 1 [false]) := by
  decide +kernel

theorem rejects_cut :
    ¬ Compatible rules (fun _ => ()) [false] 0 [false] (tokenizeFrom rules 0 [false]) := by
  rw [← tokenize_cut_iff]
  exact fun h => unsafe_cut.2.2 h.2

theorem later_start :
    ¬ Crosses rules [true,true,false] [false] ∧
      tokenizeFrom rules 0 [true,true,false,false] ≠
        attach (tokenizeFrom rules 0 [true,true,false]).tokens (tokenizeFrom rules 3 [false]) := by
  rw [← decision_iff]
  decide +kernel

theorem independent :
    Compatible rules (fun _ => ()) [true,true] 0 [false] (tokenizeFrom rules 0 [false]) := by
  rw [← tokenize_cut_iff]
  decide +kernel

theorem occurrence_paths :
    scanner.enumerate id 0 [false,false] =
      [⟨[⟨1,[false,false]⟩],[],none⟩,⟨[⟨0,[false]⟩,⟨0,[false]⟩],[],none⟩] ∧
    scanner.enumerate (fun _ => ()) 0 [false,false] =
      [⟨[⟨1,[false,false]⟩],[],none⟩] := by decide +kernel

end Mettapedia.Computability.RegularLanguages.Lexical.StreamControls

/-!
## Controls for lexical shortcuts

A loop looks indefinitely for a terminating symbol. On a run lacking
that symbol, the second scan reuses the nonaccepting suffix of the
first. Appending a terminator invalidates that cache. Further controls
separate protected spans, rollback marks and class representatives.
-/

namespace Mettapedia.Computability.RegularLanguages.Lexical.ShortcutControls

def a : GeneralizedRegex Bool := .letters (!·)
def b : GeneralizedRegex Bool := .letters id
def expressions := [a,.comp (.star a) b]
def loop := Family.letters expressions

theorem correct : loop.Recognizes (expressions.map GeneralizedRegex.rule) :=
  Family.letters_correct _

def scan := @Recognizer.ordered Bool loop
  (inferInstanceAs (DecidableEq (Option (ULift.{0} (Family.compile expressions).State))))

def four := [false,false,false,false]
def cache := (scan ∅ 0 four).memo

theorem suffix :
    (scan ∅ 0 four).answer.choices = [⟨0,1⟩] ∧ cache.card = 3 ∧
    (scan cache 1 (four.drop 1)).answer.choices = [⟨0,1⟩] ∧
    (scan cache 1 (four.drop 1)).expanded = 1 ∧ (scan ∅ 1 (four.drop 1)).expanded = 3 := by
  decide +kernel

theorem cache_valid : loop.Valid four cache := by
  let _ : DecidableEq loop.State :=
    inferInstanceAs (DecidableEq (Option (ULift.{0} (Family.compile expressions).State)))
  exact Recognizer.memoScan_valid (fun _ => ()) Recognizer.singleton (loop.valid_empty four)
    (p := 0) rfl loop.initial 0

theorem changed_tape :
    (scan cache 0 (four ++ [true])).answer.choices = [⟨0,1⟩] ∧
    (scan ∅ 0 (four ++ [true])).answer.choices = [⟨1,5⟩] := by decide +kernel

theorem cache_invalid : ¬ loop.Valid (four ++ [true]) cache := by
  let _ : DecidableEq loop.State :=
    inferInstanceAs (DecidableEq (Option (ULift.{0} (Family.compile expressions).State)))
  intro h
  have same : (scan cache 0 (four ++ [true])).answer =
      (scan ∅ 0 (four ++ [true])).answer :=
    (Recognizer.memoScan_report _ _ h (p := 0) rfl _ 0).trans
      (Recognizer.memoScan_report _ _ (loop.valid_empty _) (p := 0) rfl _ 0).symm
  have e := congrArg Report.choices same
  rw [changed_tape.1,changed_tape.2] at e
  cases e

theorem small_alphabet : Alphabet.compress expressions [true,false,true,false] = [true,false] := by
  decide +kernel

theorem missed_class : ¬ Alphabet.Covers expressions [false] := by
  intro enough
  obtain ⟨d,h,same⟩ := enough true
  obtain rfl := List.mem_singleton.mp h
  have clash := (Alphabet.signature_iff expressions false true).mp same a (.head _)
  exact Bool.noConfusion (show true = false from clash)

open StreamControls

theorem forbidden : scanner.Forbids true false :=
  (@Recognizer.blocked_iff Bool scanner true false
    (inferInstanceAs (Fintype (Option State)))).mp (by decide +kernel)

theorem ordinary_cut :
    SafeCut rules [true,true] [false,false] :=
  SafeCut.of_forbidden (xs := [true]) (ys := [false]) StreamControls.correct forbidden

def protectedWord := [true,false,true]
def guardedRules := rules ++ [LexerRule.literal protectedWord]
def guard : Guard Bool := ⟨[true,false], fun xs => 3 ≤ xs.length⟩

theorem guarded : Covered guardedRules scanner [guard] := by
  apply (StreamControls.correct.covered [guard]).append
  intro rule mem w hit
  obtain rfl := List.mem_singleton.mp mem
  have eq : w = protectedWord := hit
  subst w
  refine ⟨guard,.head _,⟨[true],rfl⟩,?_⟩
  intro s c tail split closed
  have len : 3 = s.length + (tail.length + 1) := by
    simpa [protectedWord] using congrArg List.length split
  change 3 ≤ s.length at closed
  omega

theorem split_opener : guard.AtRisk [true] [false,true] :=
  ⟨[true],List.suffix_rfl,by simp,⟨[true],rfl⟩,by change ¬ 3 ≤ 1; decide⟩

theorem still_open : guard.AtRisk [true,false] [true] :=
  ⟨[true,false],List.suffix_rfl,by simp,⟨[true],rfl⟩,by change ¬ 3 ≤ 2; decide⟩

theorem guard_needed : ¬ SafeCut guardedRules [true] [false,true] := by
  intro assumed
  have stable := decision_iff.mpr (assumed _ List.suffix_rfl (by decide))
  exact absurd stable (by decide +kernel)

def initialMarks := scanner.decorate (fun _ _ => false)
def changedMarks := scanner.decorate (fun _ _ => true)

theorem marks_matter :
    (initialMarks.replay Prod.fst (fun _ _ b => b) (fun u _ i => [(i,u)])
      scanner.machine.start 0 false [false]).2.choices = [(0,false)] ∧
    (changedMarks.replay Prod.fst (fun _ _ b => b) (fun u _ i => [(i,u)])
      scanner.machine.start 0 false [false]).2.choices = [(0,true)] := by
  decide +kernel

end Mettapedia.Computability.RegularLanguages.Lexical.ShortcutControls
