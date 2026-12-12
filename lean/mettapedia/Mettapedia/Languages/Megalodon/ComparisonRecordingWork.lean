module

public import Mettapedia.Languages.Megalodon.ComparisonRecording
public import Mettapedia.GSLT.Compilation.ProgramTextFirstHalt
import all Init.Data.ToString.Basic
import all Init.Data.Repr

@[expose] public section

/-! # Recording preserves the first verdict and its native-model work

The extra facts have no read ports in the program. For any qualified
question which reaches a verdict, both executions take the same number
of paid inspections. Below that limit neither releases an outcome. At
and above it their complete ordinary stores agree.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.Recording
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.FiniteRounds
open EvaluationLocalWords.SetExecution (rounds)
open ProgramText (Rule)
open ProgramText.Recording (attach head)
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open RuleModuleBindings (Tm)
open RuleModuleLazyConv KernelExactAdmission

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem covered : rules.all ProgramText.Execution.covered = true := by
  have certificates : observations.all (fun (r,a) => ProgramText.Execution.covered {r with makes := r.makes ++ [a]}) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro recorded inside
  obtain ⟨r,rule,rfl⟩ := List.mem_map.mp inside
  cases h : note r with
  | none => simpa [attach,h] using List.all_eq_true.mp Query.covered r rule
  | some a =>
    obtain ⟨p,found,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s,v⟩ := p; change v = a at eq; subst v
    have same := List.find?_some found
    change (s == r) = true at same
    obtain rfl : s = r := beq_iff_eq.mp same
    simpa [attach,h] using List.all_eq_true.mp certificates _ (List.mem_of_find?_eq_some found)

def hidden (a : Atom) := ProgramText.Recording.head a == some tag

theorem projected (initial : List Atom) (ground : ∀ x ∈ initial, isGroundAtom x = true) (n) :
    ((ProgramText.Execution.stage rules (begin_ initial) n).rows.filter (fun a => !hidden a)).toFinset =
    ((ProgramText.Execution.stage text.rules (begin_ initial) n).rows.filter (fun a => !hidden a)).toFinset := by
  ext a
  simp only [List.mem_toFinset,List.mem_filter]
  apply and_congr_left
  intro visible
  have h : head a ≠ some tag := by simpa [hidden] using visible
  exact ((Set.ext_iff.mp (ProgramText.Execution.stage_exact covered ground n) a)).trans
    ((ordinary_iff _ _ _ h).trans (Set.ext_iff.mp (ProgramText.Execution.stage_exact Query.covered ground n) a).symm)

theorem halt_agreement (initial : List Atom) (ground : ∀ x ∈ initial, isGroundAtom x = true) (n) :
    ProgramText.Execution.hasHalt rules initial Query.halts n = ProgramText.Execution.hasHalt text.rules initial Query.halts n := by
  apply Bool.eq_iff_iff.mpr
  simp only [ProgramText.Execution.hasHalt,List.any_eq_true,List.contains_iff_mem]
  apply exists_congr
  intro h; apply and_congr_right; intro halt
  have ordinary : hidden h = false := by
    rcases List.mem_cons.mp halt with rfl | rest
    · rfl
    · obtain rfl := List.mem_singleton.mp rest; rfl
  have same := Finset.ext_iff.mp (projected initial ground n) h
  simpa [ordinary] using same

set_option maxRecDepth 8192 in
/-- A common exact inspection threshold for the plain and instrumented
machines. The outcome contains the terminal snapshot of its own program. -/
theorem equal_threshold {initial n} (ground : ∀ a ∈ initial, isGroundAtom a = true)
    (earliest : ∀ j < n, ProgramText.Execution.hasHalt text.rules initial Query.halts j = false)
    (last : ProgramText.Execution.hasHalt text.rules initial Query.halts n = true) :
    ∀ code ∈ [rules,text.rules],
      (∀ k ≤ n, Observer.run (ProgramText.Execution.advance code) Query.halts k (begin_ initial) = ⟨k+1,k,none⟩) ∧
      ∀ extra, Observer.run (ProgramText.Execution.advance code) Query.halts (n+1+extra) (begin_ initial) =
        ⟨n+1,n+1,some (ProgramText.Execution.stage code (begin_ initial) n).rows⟩ := by
  intro code which
  rcases List.mem_cons.mp which with eq | more
  · subst code
    exact ProgramText.Execution.first_halt_cost covered ground
      (fun j lt => (halt_agreement initial ground j).trans (earliest j lt)) ((halt_agreement initial ground n).trans last)
  · have eq := List.mem_singleton.mp more
    subst code
    exact ProgramText.Execution.first_halt_cost Query.covered ground earliest last

theorem threshold_of_verdict {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q r}
    (checked : read (asked s tt w a b) script = some q) (found : Finds s tt w a b r) :
    ∃ n, (∀ j < n, ProgramText.Execution.hasHalt text.rules q.initial Query.halts j = false) ∧
      ProgramText.Execution.hasHalt text.rules q.initial Query.halts n = true := by
  classical
  obtain ⟨eq,ground⟩ := loaded checked
  obtain ⟨n,reached⟩ := found
  rw [←eq,←ProgramText.Execution.stage_exact Query.covered ground n] at reached
  have inHalts : verdict (bit r) ∈ Query.halts := by cases r <;> simp [Query.halts,bit]
  have exists_ : ∃ j, ProgramText.Execution.hasHalt text.rules q.initial Query.halts j = true :=
    ⟨n,List.any_eq_true.mpr ⟨_,inHalts,List.contains_iff_mem.mpr reached⟩⟩
  exact ⟨Nat.find exists_,fun j lt => Bool.eq_false_iff.mpr (Nat.find_min exists_ lt),Nat.find_spec exists_⟩

theorem seed_clean (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) :
    ∀ x ∈ asked s tt w a b, head x ≠ some tag := by
  intro x first
  simp only [asked,seed,text_facts,List.mem_toFinset,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,
    or_false] at first
  rcases first with (((rfl | rfl | rfl) | ⟨d,_,rfl⟩) | ⟨y,_,rfl⟩) | rfl | rfl <;> exact of_decide_eq_true rfl

/-- Every payload in a qualified executable snapshot is explained by a
specific enabled ordinary firing. Conversely every such firing puts its
payload in that snapshot, including when several firings share one payload. -/
theorem snapshot_record_iff {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q}
    (checked : read (asked s tt w a b) script = some q) (n) {record} (tagged : head record = some tag) :
    record ∈ (ProgramText.Execution.stage rules (begin_ q.initial) (n+1)).rows ↔
      ∃ r ∈ text.rules, ∃ σ : String → Atom,
        (∀ x ∈ r.reads, EvaluationLocalWords.Frames.substitute σ x ∈
          (ProgramText.Execution.stage text.rules (begin_ q.initial) n).rows) ∧
        (∀ x ∈ r.checks, ProgramText.Holds (EvaluationLocalWords.Frames.substitute σ x)) ∧
        ∃ x ∈ note r, EvaluationLocalWords.Frames.substitute σ x = record := by
  obtain ⟨eq,ground⟩ := loaded checked
  have clean : ∀ x ∈ q.initial.toFinset, head x ≠ some tag := eq ▸ seed_clean s tt w a b
  have raw := event_iff clean n tagged
  rw [←ProgramText.Execution.stage_exact covered ground (n+1),
    ←ProgramText.Execution.stage_exact Query.covered ground n] at raw
  exact raw

def run (budget : Nat) (initial : List Atom) : Meter :=
  Observer.run (ProgramText.Execution.advance rules) Query.halts budget (begin_ initial)

/-- Every qualified source verdict is delivered by the recorded runner.
The exact work limit is shared with the plain runner, and additional
evidence cannot introduce a competing answer. -/
theorem source_delivery {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q r}
    (checked : read (asked s tt w a b) script = some q) (closed : ClosedProtDefs tt)
    (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true) (found : Finds s tt w a b r) :
    ∃ n, (∀ k ≤ n, run k q.initial = ⟨k+1,k,none⟩) ∧
      ∀ extra, (run (n+1+extra) q.initial).work = n+1 ∧ Query.readout (run (n+1+extra) q.initial) = .answer r := by
  obtain ⟨eq,ground⟩ := loaded checked
  obtain ⟨n,early,hit⟩ := threshold_of_verdict checked found
  obtain ⟨lo,hi⟩ := equal_threshold ground early hit rules List.mem_cons_self
  refine ⟨n,lo,fun extra => ?_⟩
  unfold run
  rw [hi extra]
  refine ⟨rfl,Query.readout_from_verdicts closed closedA closedB found ?_ ?_⟩
  · have recorded := (halt_agreement q.initial ground n).trans hit
    obtain ⟨h,admitted,seen⟩ := List.any_eq_true.mp recorded
    exact ⟨h,admitted,List.contains_iff_mem.mp seen⟩
  · intro fields present
    have visible : head (EvaluationLocalWords.Publication.form "verdict" fields) ≠ some tag := of_decide_eq_true rfl
    have raw := (Set.ext_iff.mp (ProgramText.Execution.stage_exact covered ground n) _).mp present
    have ordinary := (ordinary_iff _ _ _ visible).mp raw
    rw [eq] at ordinary
    exact (EvaluationLocalWords.SetExecution.finite_round_iff _ _ _).mp ⟨n,ordinary⟩

/-- On same-typed, binding-closed inputs, the bit of the augmented
runner decides the independent conversion judgment at sufficient work. -/
theorem typed_delivery {s : Spelling} {env : TermEnv} {ts : TpList} {w : Places} {a b : Tm} {script q}
    (checked : read (asked s env.tt w a b) script = some q) (typed : WellTypedEnv env)
    (acyclic : DefAcyclic env.tt) (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    {ty : RuleModuleBindings.Tp} (hasA : TmPlainInfer env ts a ty) (hasB : TmPlainInfer env ts b ty) :
    ∃ r n, (r = true ↔ PlainConversion.BetaEtaDeltaConv (PlainConversion.defsOfTermTrie env.tt)
      (erase a) (erase b)) ∧ (∀ k ≤ n, run k q.initial = ⟨k+1,k,none⟩) ∧
      ∀ extra, (run (n+1+extra) q.initial).work = n+1 ∧ Query.readout (run (n+1+extra) q.initial) = .answer r := by
  by_cases eq : PlainConversion.BetaEtaDeltaConv (PlainConversion.defsOfTermTrie env.tt)
      (erase a) (erase b)
  · obtain ⟨n,lo,hi⟩ := source_delivery checked typed.closedProtDefs closedA closedB
      ((finds_yes_iff s typed acyclic w closedA closedB hasA hasB).mpr eq)
    exact ⟨true,n,by simp [eq],lo,hi⟩
  · obtain ⟨n,lo,hi⟩ := source_delivery checked typed.closedProtDefs closedA closedB
      ((finds_no_iff s typed acyclic w closedA closedB hasA hasB).mpr eq)
    exact ⟨false,n,by simp [eq],lo,hi⟩

end Mettapedia.Languages.Megalodon.ComparisonText.Recording
