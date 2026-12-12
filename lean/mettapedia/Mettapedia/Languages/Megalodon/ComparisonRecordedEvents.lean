module

public import Mettapedia.Languages.Megalodon.ComparisonRecordedFirings

@[expose] public section

/-! # Every emitted firing record passes the evidence reader

The parser rematches the actual ground read tuple and checks all its guards.
Canonical object encodings follow from the independent ordinary comparison
invariant on both the premises and the conclusions of the firing.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.Recording
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Payload (raw)
open EvaluationLocalWords.FiniteRounds (begin_)
open EvaluationLocalWords.SetExecution (rounds finite_round_iff)
open EvaluationLocalWords.Frames (substitute)
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open RuleModuleBindings (Tm)
open RuleModuleLazyConv (TermTrie)

theorem ordinary_mem {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q n x}
    (qualified : read (asked s tt w a b) script = some q)
    (present : x ∈ (ProgramText.Execution.stage text.rules (begin_ q.initial) n).rows) :
    x ∈ ProgramText.store text.rules (asked s tt w a b) := by
  obtain ⟨eq,ground⟩ := loaded qualified
  have stage := ProgramText.Execution.stage_exact Query.covered ground n
  exact (finite_round_iff ..).mp ⟨n,eq ▸ (Set.ext_iff.mp stage _).mp present⟩

/-- The issued rule identifier and exact source and target objects can be
read from every tagged fact, even before a verdict is present. -/
theorem readable_record {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q}
    (qualified : read (asked s tt w a b) script = some q) (n : Nat) {rec_ : Atom}
    (tagged : ProgramText.Recording.head rec_ = some tag)
    (present : rec_ ∈ (ProgramText.Execution.stage rules (begin_ q.initial) n).rows) :
    ∃ e, readEvent (ProgramText.Execution.stage rules (begin_ q.initial) n).rows rec_ = some e ∧
      RecordedMeaning.sides rec_ = some (raw e.source,raw e.target) := by
  obtain ⟨eq,ground⟩ := loaded qualified
  cases n with
  | zero =>
    have first : rec_ ∈ q.initial := by simpa [ProgramText.Execution.stage,begin_] using present
    exact False.elim (seed_clean s tt w a b _ (eq ▸ List.mem_toFinset.mpr first) tagged)
  | succ n =>
    obtain ⟨r,rule,σ,ready,checked,x,selected,rfl⟩ := (snapshot_record_iff qualified n tagged).mp present
    have ordinary := ProgramText.Execution.stage_exact Query.covered ground n
    have recorded := ProgramText.Execution.stage_exact covered ground (n+1)
    have readAt (t) (h : t ∈ r.reads) : substitute σ t ∈ rounds (ProgramText.consequence (rules := text.rules)) q.initial.toFinset n :=
      (Set.ext_iff.mp ordinary _).mp (ready t h)
    have inStore (t) (h : t ∈ r.reads) := ordinary_mem qualified (ready t h)
    have laws := laws_of_reads (AuthoredConversion.authored_reads (AuthoredConversion.definitions s tt))
      (atoms_declared s tt) (declared_once s tt)
    have fact := store_true laws (stays_apart (s := s) (tt := tt) a b) (left := w.write s a) (right := w.write s b)
    obtain ⟨p,z,ends⟩ := RecordedMeaning.firing_objects selected σ (fun t h => fact _ (inStore t h))
      (fun t h => fact _ (ProgramText.store_fires rule σ checked inStore t h))
    have available (t) (h : t ∈ r.reads) : substitute σ t ∈ (ProgramText.Execution.stage rules (begin_ q.initial) (n+1)).rows :=
      (Set.ext_iff.mp recorded _).mpr (.inl (ProgramText.Recording.plain_subset text.rules note q.initial.toFinset n (readAt t h)))
    obtain ⟨k,parsed⟩ := readEvent_of_firing selected available (fun t h =>
      ProgramText.Execution.stage_ground Query.covered ground n _ (ready t h)) checked ends
    exact ⟨⟨k,p,z⟩,parsed,ends⟩

theorem events_total {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q}
    (qualified : read (asked s tt w a b) script = some q) (n : Nat) :
    ∃ es, events (ProgramText.Execution.stage rules (begin_ q.initial) n).rows = some es := by
  let rs := (ProgramText.Execution.stage rules (begin_ q.initial) n).rows
  let sel := rs.filter fun a => ProgramText.Recording.head a == some tag
  have each (a) (mem : a ∈ sel) : ∃ e, readEvent rs a = some e := by
    obtain ⟨inside,tagged⟩ := List.mem_filter.mp mem
    obtain ⟨e,ok,_⟩ := readable_record qualified n (beq_iff_eq.mp tagged) inside
    exact ⟨e,ok⟩
  obtain ⟨es,ok⟩ := Mettapedia.Data.List.option_mapM_exists (readEvent rs) sel each
  exact ⟨es.eraseDups,Option.map_eq_some_iff.mpr ⟨es,ok,rfl⟩⟩

end Mettapedia.Languages.Megalodon.ComparisonText.Recording
