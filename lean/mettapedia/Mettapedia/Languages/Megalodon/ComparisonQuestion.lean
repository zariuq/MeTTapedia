module

public import Mettapedia.Languages.Megalodon.ComparisonTextAdequacy
public import Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics
public import Mettapedia.GSLT.Compilation.ProgramTextStoreOrder

@[expose] public section

/-! # The complete comparison question, including its initial store

A checked question contains the comparison presentation, a representable positive work
budget, the two verdict halts, and precisely the ground facts of the kernel
question. Checking the rules alone would leave the initial store free to
supply an unrelated definition or even an answer.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.Query
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Publication (form)
open EvaluationLocalWords.FiniteRounds
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleBindings (Tm)
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)

def halts : List Atom := [verdict yes,verdict no]
def header : String := "; comparison: a derived machine\n"

structure Load where
  allowance : Nat
  initial : List Atom
  deriving DecidableEq, Repr

def directives (n : Nat) : List Atom := form "budget" [place n] :: halts.map (fun v => form "halt" [v])

/-- Only the four data forms generated for a question may follow its settings. -/
def inputRow : Atom → Bool
  | .expression [.symbol "holds",.grounded (.string "defined"),.grounded (.int (.ofNat i)),_] => i < 2^63
  | .expression [.symbol "entry",_,.symbol "none"] => true
  | .expression [.symbol "question",_,_,_] | .expression [.symbol "compare",_,_,_] => true
  | _ => false

def suffix (expected : Finset Atom) : List Atom → Option Load
  | .expression [.symbol "budget",.grounded (.int (.ofNat n))] :: hy :: hn :: rest =>
    let initial := text.facts ++ rest
    if 0 < n && n < 2^63 && hy == form "halt" [verdict yes] && hn == form "halt" [verdict no] &&
        rest.all inputRow && initial.all isGroundAtom && initial.toFinset == expected then some ⟨n,initial⟩ else none
  | _ => none

def checkRowsFor (pinned : List Atom) (expected : Finset Atom) (forms : List Atom) : Option Load := do
  guard (forms.take pinned.length == pinned)
  suffix expected (forms.drop pinned.length)

abbrev checkRows := checkRowsFor comparisonForms

/-- Read the same payload that the public observer passes on after its header. -/
def readWith (pinned : List Atom) (expected : Finset Atom) (script : String) : Option Load := do
  guard (script.startsWith header)
  let forms ← (Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource ((script.drop header.length).toString)).toOption
  checkRowsFor pinned expected forms

abbrev read := readWith comparisonForms

theorem suffix_iff {expected rows load} : suffix expected rows = some load ↔ ∃ n facts,
    rows = directives n ++ facts ∧ 0 < n ∧ n < 2^63 ∧ facts.all inputRow = true ∧
    (text.facts ++ facts).all isGroundAtom = true ∧ (text.facts ++ facts).toFinset = expected ∧
    load = ⟨n,text.facts ++ facts⟩ := by
  constructor
  · intro seen
    unfold suffix at seen; split at seen <;> try contradiction
    rename_i n a b rest
    dsimp only at seen
    split at seen <;> try contradiction
    rename_i checks
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at checks
    obtain ⟨⟨⟨⟨⟨⟨lo,hi⟩,rfl⟩,rfl⟩,inputs⟩,ground⟩,set⟩ := checks
    cases seen; exact ⟨n,rest,rfl,lo,hi,inputs,ground,set,rfl⟩
  · rintro ⟨n,facts,rfl,lo,hi,inputs,ground,set,rfl⟩
    change (if (decide (0 < n) && decide (n < 2^63) && _ && _ && facts.all inputRow &&
        (text.facts ++ facts).all isGroundAtom && (text.facts ++ facts).toFinset == expected) then _ else _) = _
    simp only [lo,hi,decide_true,beq_self_eq_true,inputs,ground,set,Bool.and_self,ite_true]
    rfl

theorem checkRowsFor_iff {pinned expected rows load} : checkRowsFor pinned expected rows = some load ↔ ∃ tail,
    rows = pinned ++ tail ∧ suffix expected tail = some load := by
  constructor
  · intro ok
    by_cases same : rows.take pinned.length = pinned
    · exact ⟨_,(List.take_append_drop _ _).symm.trans (congrArg (· ++ _) same),by simpa [checkRowsFor,same] using ok⟩
    · simp [checkRowsFor,same] at ok
  · rintro ⟨tail,rfl,h⟩; simpa [checkRowsFor] using h

theorem checkRows_iff {expected rows load} : checkRows expected rows = some load ↔ ∃ tail,
    rows = comparisonForms ++ tail ∧ suffix expected tail = some load := checkRowsFor_iff

theorem loadedWith {pinned expected script q} (ok : readWith pinned expected script = some q) :
    q.initial.toFinset = expected ∧ ∀ x ∈ q.initial, isGroundAtom x = true := by
  unfold readWith at ok
  obtain ⟨_,_,a⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨forms,_,b⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨tail,_,parsed⟩ := checkRowsFor_iff.mp b
  obtain ⟨n,facts,_,_,_,_,ground,set,rfl⟩ := suffix_iff.mp parsed
  exact ⟨set,List.all_eq_true.mp ground⟩

theorem loaded {expected script q} (ok : read expected script = some q) :
    q.initial.toFinset = expected ∧ ∀ x ∈ q.initial, isGroundAtom x = true := loadedWith ok

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option cbv.maxSteps 3000000 in
/-- Each output and each test of every comparison transform is determined by its reads. -/
theorem covered : text.rules.all ProgramText.Execution.covered = true := by
  have cmp : comparison.all ProgramText.Execution.covered = true := by decide_cbv
  have lib : (ProgramText.Scope.clauses id).all (fun c => c.rules.all ProgramText.Execution.covered) = true := by decide_cbv
  apply List.all_eq_true.mpr
  intro r mem
  rcases (text_rules r).mp mem with code | ⟨c,listed,rule⟩
  · exact List.all_eq_true.mp cmp r code
  · exact List.all_eq_true.mp (List.all_eq_true.mp lib c listed) r rule

def run (work : Nat) (initial : List Atom) : Meter :=
  Observer.run (ProgramText.Execution.advance text.rules) halts work (begin_ initial)

def execute (q : Load) := run q.allowance q.initial

/-- Two accepted scripts with the same initial fact set have the same
work, state count and terminal set at every common work allowance. -/
theorem equal_meter {expected scripts script' q q'} (one : read expected scripts = some q)
    (other : read expected script' = some q') (work : Nat) :
    ProgramText.Execution.measured (run work q.initial) = ProgramText.Execution.measured (run work q'.initial) := by
  obtain ⟨eqX,groundX⟩ := loaded one
  obtain ⟨eqY,groundY⟩ := loaded other
  exact ProgramText.Execution.order_invariant covered groundX groundY (eqX.trans eqY.symm) halts work

end Mettapedia.Languages.Megalodon.ComparisonText.Query
