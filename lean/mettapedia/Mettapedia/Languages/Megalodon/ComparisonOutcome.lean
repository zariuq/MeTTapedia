module

public import Mettapedia.Languages.Megalodon.ComparisonQuestion
meta import Mettapedia.Tools.ExposedRepr

@[expose] public section

/-! # A work limit on the public Megalodon comparison

A paid inspection releases an outcome at the first verdict or fixed point.
On a qualified typed question a fixed point cannot precede the verdict.
Thus there is an exact threshold, with "unknown" at every smaller limit.
The reported bit concerns the original typed question and definitions.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.Query
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Publication (form)
open EvaluationLocalWords.SetExecution (rounds finite_round_iff)
open EvaluationLocalWords.FiniteRounds (Scan Meter begin_ stopped)
open EvaluationLocalWords.FiniteRounds
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleBindings (Tm Tp)
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open KernelExactAdmission
open PlainConversion
open ConversionEvidence
open Mettapedia.Logic.TierZero (Node Kid check)
open Mettapedia.Logic.TierZero.ComputedConversion (conversion)

inductive Reply where
  | answer (bit : Bool)
  | unknown | missing | ambiguous
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.ComparisonText.Query.Reply

def mark : Atom → Bool
  | .expression (.symbol "verdict" :: _) => true
  | _ => false

def readout (meter : Meter) : Reply :=
  match meter.outcome with
  | none => .unknown
  | some xs =>
    let published := xs.toFinset.filter (fun t => mark t = true)
    if published = {verdict yes} then .answer true
    else if published = {verdict no} then .answer false
    else if published = ∅ then .missing else .ambiguous

theorem answer_mem {meter : Meter} {rows r} (h : meter.outcome = some rows) (claimed : readout meter = .answer r) :
    verdict (bit r) ∈ rows := by
  simp only [readout,h] at claimed
  split at claimed
  · cases claimed; rename_i yes_
    exact List.mem_toFinset.mp (Finset.mem_filter.mp (yes_ ▸ Finset.mem_singleton_self _)).1
  · split at claimed
    · cases claimed; rename_i no_
      exact List.mem_toFinset.mp (Finset.mem_filter.mp (no_ ▸ Finset.mem_singleton_self _)).1
    · split at claimed <;> contradiction

private theorem published {rows r states work} (present : verdict (bit r) ∈ rows) (sole : ∀ a ∈ rows, mark a = true → a = verdict (bit r)) :
    readout ⟨states,work,some rows⟩ = .answer r := by
  have exactSet : rows.toFinset.filter (fun t => mark t = true) = {verdict (bit r)} := by
    ext a
    simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_singleton]
    constructor
    · rintro ⟨mem,valid⟩; exact sole a mem valid
    · rintro rfl; exact ⟨present,rfl⟩
  cases r <;> simp [readout,exactSet,bit,yes,no,verdict,form]

private theorem marked_fact {L ds left right a}
    (fact : Fact L ds left right a) (marked : mark a = true) :
    ∃ r, a = verdict (bit r) ∧ L.Decides left right r := by
  unfold mark at marked; split at marked <;> try contradiction
  rename_i xs
  generalize eq : Atom.expression (.symbol "verdict" :: xs) = v at fact
  cases fact with
  | verdict told => exact ⟨_,rfl,told⟩
  | library kept =>
    apply False.elim
    apply no_library (h := "verdict") (by decide) xs
    change ProgramText.Kept _ _ _ (Atom.expression (.symbol "verdict" :: xs))
    rwa [eq]
  | _ => simp [state,ended,entry,ComparisonText.compare,compared,wait,waitLeft,waitRight,meet,pairs,spine,along,
    differ,ComparisonText.whole,plain,holds,question,form] at eq

variable {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script : String} {q : Load}
variable (qualified : read (asked s tt w a b) script = some q)

private theorem unique_verdict (closed : ClosedProtDefs tt) (closedA : tmBindClosed a = true)
    (closedB : tmBindClosed b = true) {r x} (answer : Finds s tt w a b r)
    (inside : x ∈ ProgramText.store text.rules (asked s tt w a b)) (tag : mark x = true) :
    x = verdict (bit r) := by
  have reads := AuthoredConversion.authored_reads (AuthoredConversion.definitions s tt)
  have laws := laws_of_reads reads (atoms_declared s tt) (declared_once s tt)
  have fact := store_true laws (stays_apart a b) _ inside
  obtain ⟨z,rfl,result⟩ := marked_fact fact tag
  exact congrArg (fun z => verdict (bit z)) (result.unique ((finds_iff closed w closedA closedB).mp answer))

/-- Verdict rows of an instrumented store suffice for the original
readout when their origins are in the ordinary comparison. -/
theorem readout_from_verdicts (closed : ClosedProtDefs tt) (closedA : tmBindClosed a = true)
    (closedB : tmBindClosed b = true) {r rows states work} (answer : Finds s tt w a b r)
    (hit : ∃ h ∈ halts, h ∈ rows) (origin : ∀ fields, form "verdict" fields ∈ rows →
      form "verdict" fields ∈ ProgramText.store text.rules (asked s tt w a b)) :
    readout ⟨states,work,some rows⟩ = .answer r := by
  have sole (x) (present : x ∈ rows) (marked : mark x = true) : x = verdict (bit r) := by
    unfold mark at marked
    split at marked <;> try contradiction
    exact unique_verdict closed closedA closedB answer (origin _ present) rfl
  obtain ⟨h,admitted,seen⟩ := hit
  have marked : mark h = true := by
    rcases List.mem_cons.mp admitted with rfl | rest
    · rfl
    · obtain rfl := List.mem_singleton.mp rest; rfl
  exact published (sole h seen marked ▸ seen) sole

include qualified in
private theorem atRound (n : Nat) :
    {x | x ∈ (ProgramText.Execution.stage text.rules (begin_ q.initial) n).rows} =
      rounds (ProgramText.consequence (rules := text.rules)) (asked s tt w a b) n := by
  have data := loaded qualified
  rw [←data.1]; exact ProgramText.Execution.stage_exact covered data.2 n

include qualified in
theorem finite_answer (r : Bool) :
    (∃ n, verdict (bit r) ∈ (ProgramText.Execution.stage text.rules (begin_ q.initial) n).rows) ↔ Finds s tt w a b r := by
  apply exists_congr
  intro n
  exact Set.ext_iff.mp (atRound qualified n) _

include qualified in
/-- An outcome cannot be credited to a different seed or to a subquestion. -/
theorem answer_sound {limit r} (claimed : readout (run limit q.initial) = .answer r) : Finds s tt w a b r := by
  cases h : (run limit q.initial).outcome with
  | none => simp [readout,h] at claimed
  | some xs =>
    obtain ⟨n,_,_,_,rfl⟩ := Observer.outcome_iff.mp h
    apply (finite_answer qualified r).mp
    refine ⟨n,?_⟩
    exact answer_mem h claimed

include qualified in
/-- The first paid inspection that releases the answer. All smaller limits
spend their allowance and have no outcome. All larger limits return the
identical store after the same work. Only existence of this particular
source answer is needed. -/
theorem first_verdict (closed : ClosedProtDefs tt) (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    {r} (answers : Finds s tt w a b r) :
    ∃ n xs, (∀ k ≤ n, run k q.initial = ⟨k+1,k,none⟩) ∧
      (∀ extra, run (n+1+extra) q.initial = ⟨n+1,n+1,some xs⟩) ∧ readout ⟨n+1,n+1,some xs⟩ = .answer r := by
  classical
  let step := ProgramText.Execution.advance text.rules
  let curr := fun n => ProgramText.Execution.stage text.rules (begin_ q.initial) n
  have hit : ∃ n, verdict (bit r) ∈ (curr n).rows := (finite_answer qualified r).mpr answers
  let n := Nat.find hit
  have reached : verdict (bit r) ∈ (curr n).rows := Nat.find_spec hit
  have uniqueAt (j x) (live : x ∈ (curr j).rows) (tag : mark x = true) : x = verdict (bit r) := by
    have inRound := (Set.ext_iff.mp (atRound qualified j) x).mp live
    have inside := (finite_round_iff _ _ x).mp ⟨j,inRound⟩
    exact unique_verdict closed closedA closedB answers inside tag
  have earlier (j) (lt : j < n) : Observer.terminalAt step halts (begin_ q.initial) j = false := by
    have notYet := Nat.find_min hit lt
    have noHalt : halts.any (curr j).rows.contains = false := by
      cases h : halts.any (curr j).rows.contains with
      | false => rfl
      | true =>
        obtain ⟨v,member,seen⟩ := List.any_eq_true.mp h
        have m : mark v = true := by
          rcases List.mem_cons.mp member with rfl | last
          · rfl
          · obtain rfl := List.mem_singleton.mp last; rfl
        have present := List.contains_iff_mem.mp seen
        exact False.elim (notYet (uniqueAt j v present m ▸ present))
    have noFix : (curr (j+1)).rows.all (curr j).rows.contains = false := by
      cases h : (curr (j+1)).rows.all (curr j).rows.contains with
      | false => rfl
      | true => exact False.elim (notYet (ProgramText.Execution.fixed_contains covered (loaded qualified).2 h n _ reached))
    change (halts.any (curr j).rows.contains || (curr (j+1)).rows.all (curr j).rows.contains) = false
    simp [noHalt,noFix]
  have final : Observer.terminalAt step halts (begin_ q.initial) n = true := by
    have member : verdict (bit r) ∈ halts := by cases r <;> simp [halts,bit]
    have stop := List.any_eq_true.mpr ⟨_,member,List.contains_iff_mem.mpr reached⟩
    change (halts.any (curr n).rows.contains || _) = true
    simp [stop]
  exact ⟨n,(curr n).rows,fun k le => Observer.exhausted (fun j lt => earlier j (lt_of_lt_of_le lt le)),
    Observer.finishes earlier final,published reached (uniqueAt n)⟩

include qualified in
/-- Every positive bounded public answer has a certificate against the
definitions of the checked query. -/
theorem affirmative_certificate (closed : ClosedProtDefs tt) (closedA : tmBindClosed a = true)
    (closedB : tmBindClosed b = true) {limit} (yes_ : readout (run limit q.initial) = .answer true) :
    ∃ (proof : List (Node (conversion (megalodonComp (defsOfTermTrie tt))))) (root : Kid),
      check [] proof root (erase a,erase b) = true :=
  yes_has_proof closed w closedA closedB (answer_sound qualified yes_)

section Typed
variable {env : TermEnv} {ts : TpList}
variable (public_ : read (asked s env.tt w a b) script = some q)
variable (typed : WellTypedEnv env) (acyclic : DefAcyclic env.tt)
variable (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
include public_ typed acyclic closedA closedB

omit acyclic in
private theorem threshold_for {r : Bool} (can : Finds s env.tt w a b r) :
    ∃ n, (∀ k ≤ n, readout (run k q.initial) = .unknown) ∧
      ∀ extra, readout (run (n+1+extra) q.initial) = .answer r := by
  obtain ⟨n,_,before,after_,bit_⟩ := first_verdict public_ typed.closedProtDefs closedA closedB can
  exact ⟨n,fun k le => by rw [before k le]; rfl,fun extra => by rw [after_ extra]; exact bit_⟩

/-- A typed question has a finite threshold for its semantic yes or no answer. -/
theorem typed_delivery {ty : Tp} (hasA : TmPlainInfer env ts a ty) (hasB : TmPlainInfer env ts b ty) :
    ∃ r n, (r = true ↔ BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b)) ∧
      (∀ k ≤ n, readout (run k q.initial) = .unknown) ∧ ∀ extra, readout (run (n+1+extra) q.initial) = .answer r := by
  by_cases eq : BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b)
  · obtain ⟨n,lo,hi⟩ := threshold_for public_ typed closedA closedB
      ((finds_yes_iff s typed acyclic w closedA closedB hasA hasB).mpr eq)
    exact ⟨true,n,by simp [eq],lo,hi⟩
  · obtain ⟨n,lo,hi⟩ := threshold_for public_ typed closedA closedB
      ((finds_no_iff s typed acyclic w closedA closedB hasA hasB).mpr eq)
    exact ⟨false,n,by simp [eq],lo,hi⟩

theorem proposition_delivery (propA : TmGenProp env ts a) (propB : TmGenProp env ts b) :
    ∃ r n, (r = true ↔ BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b)) ∧
      (∀ k ≤ n, readout (run k q.initial) = .unknown) ∧ ∀ extra, readout (run (n+1+extra) q.initial) = .answer r := by
  by_cases eq : BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b)
  · obtain ⟨n,lo,hi⟩ := threshold_for public_ typed closedA closedB
      ((finds_yes_prop_iff s typed acyclic w closedA closedB propA propB).mpr eq)
    exact ⟨true,n,by simp [eq],lo,hi⟩
  · obtain ⟨n,lo,hi⟩ := threshold_for public_ typed closedA closedB
      ((finds_no_prop_iff s typed acyclic w closedA closedB propA propB).mpr eq)
    exact ⟨false,n,by simp [eq],lo,hi⟩
end Typed

end Mettapedia.Languages.Megalodon.ComparisonText.Query
