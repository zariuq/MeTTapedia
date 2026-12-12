module

public import Mettapedia.Languages.Megalodon.ComparisonDirectedTrace
public import Mettapedia.Languages.Megalodon.ComparisonSourceDerivation

@[expose] public section

/-! # Source conversion proofs for positive comparison derivations

The finite derivation of an authored comparison has a direction. Interpreting it in the source
places gives a path whose every intermediate can be read by the original
kernel. This supplies a finite sufficient primitive allowance even when a
proposer gives no advice.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.TypedDelivery
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Payload (raw raw_injective)
open EvaluationLocalWords.FiniteRounds (begin_)
open RuleModuleBindings (Tm)
open RuleModuleLazyConv
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open SourceFirings (Ready Globals Interprets Path)
open DirectedTrace (Printed)
open TypedSearch (Hop Lifts withProposal withProposal_iff)
open Explanation (Use)

/-- The semantic law attached to each read port is justified in the
original environment of this exact question. -/
theorem interprets_snapshot {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q}
    (qualified : Recording.read (asked s tt w a b) script = some q) (n) :
    let rows := (ProgramText.Execution.stage Recording.rules (begin_ q.initial) n).rows
    Interprets s tt rows (Printed {x | x ∈ rows}) := by
  intro rows
  constructor
  · rintro k x y ⟨rec_,stored,decoded⟩
    exact Recording.snapshot_law qualified n stored decoded
  · rintro k p z ⟨rec_,stored,decoded⟩
    have head_ : ProgramText.Recording.head rec_ = some Recording.tag := by
      have fields := RecordedMeaning.primitive_sides decoded
      unfold RecordedMeaning.sides at fields; split at fields <;> first | rfl | contradiction
    obtain ⟨e,parsed,_⟩ := Recording.readable_record qualified n head_ stored
    have same := Option.some.inj ((Recording.readEvent_primitive parsed).symm.trans decoded)
    obtain ⟨rule,left,right⟩ := Prod.mk.inj same |>.imp_right Prod.mk.inj
    exact ⟨rec_,stored,by rw [←rule,←raw_injective left,←raw_injective right]; cases e; exact parsed⟩

/-- A suitable source path exists at the finite snapshot that delivered yes.
The conclusion keeps the original signature, dictionary, placements and
records. It applies to any binding-closed inputs over protected closed definitions. -/
theorem source_path {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q limit rows}
    (qualified : Recording.read (asked s tt w a b) script = some q) (closed : ClosedProtDefs tt)
    (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (finished : (Recording.run limit q.initial).outcome = some rows)
    (positive : Query.readout (Recording.run limit q.initial) = .answer true) :
    Path s tt w (TermDecoder.vocabulary tt a b) rows a b := by
  have trace := DirectedTrace.from_delivery qualified finished positive
  obtain ⟨n,_,_,_,snapshot⟩ := EvaluationLocalWords.FiniteRounds.Observer.outcome_iff.mp finished
  obtain ⟨left,right⟩ := TermDecoder.inputs_inScope tt a b
  cases snapshot
  exact SourceFirings.agreement_source (interprets_snapshot qualified n) closed trace w _ (Globals.initial tt a b)
    a b ⟨left,closedA⟩ ⟨right,closedB⟩ rfl rfl

theorem finds_article {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q limit rows}
    (qualified : Recording.read (asked s tt w a b) script = some q) (closed : ClosedProtDefs tt)
    (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (finished : (Recording.run limit q.initial).outcome = some rows)
    (positive : Query.readout (Recording.run limit q.initial) = .answer true) :
    ∃ n, ∀ hints : List Use, (withProposal hints s tt w a b rows n).isSome := by
  obtain ⟨hs,lifts⟩ := source_path qualified closed closedA closedB finished positive
  exact ⟨hs.length,fun _ => withProposal_iff.mpr ⟨hs,le_rfl,lifts⟩⟩

/-- The first allowance large enough for a source-valid article. This is
computed from bounded, terminating searches and an erased existence proof. -/
def leastBudget (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (rows : List Atom)
    (path : Path s tt w (TermDecoder.vocabulary tt a b) rows a b) : Nat :=
  Nat.find (show ∃ n, (withProposal [] s tt w a b rows n).isSome by
    obtain ⟨hs,lifts⟩ := path; exact ⟨_,withProposal_iff.mpr ⟨hs,le_rfl,lifts⟩⟩)

theorem least_spec {s tt w a b rows} (path : Path s tt w (TermDecoder.vocabulary tt a b) rows a b) :
    let least := leastBudget s tt w a b rows path
    ∀ n (hints : List Use), (withProposal hints s tt w a b rows n).isSome ↔ least ≤ n := by
  intro least n hints
  have exists_ : ∃ n, (withProposal [] s tt w a b rows n).isSome := by
    obtain ⟨hs,lifts⟩ := path; exact ⟨_,withProposal_iff.mpr ⟨hs,le_rfl,lifts⟩⟩
  constructor
  · intro yes_; exact Nat.find_min' exists_ (withProposal_iff.mpr (withProposal_iff.mp yes_))
  · intro enough
    obtain ⟨hs,len,lifts⟩ := withProposal_iff.mp (Nat.find_spec exists_)
    exact withProposal_iff.mpr ⟨hs,len.trans enough,lifts⟩

def hintsFor (rows : List Atom) (s : Spelling) (w : Places) (a b : Tm) :=
  ((Recording.events rows).bind fun es => Explanation.derive es (w.write s a) (w.write s b)).getD []

/-- Try the proposed certificate first. If it fails, run an independent
complete search on the recorded source moves. Both branches check the
actual article. The witness of reachability is erased by compilation. -/
def recover (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (rows : List Atom) (hints : List Use)
    (path : Path s tt w (TermDecoder.vocabulary tt a b) rows a b) : Recording.Receipt tt :=
  match withProposal hints s tt w a b rows hints.length with
  | some article => article
  | none =>
    let n := leastBudget s tt w a b rows path
    (withProposal [] s tt w a b rows n).get ((least_spec path n []).mpr le_rfl)

theorem recover_checked {s tt w a b rows hints} (path : Path s tt w (TermDecoder.vocabulary tt a b) rows a b) :
    ∃ proposal n, withProposal proposal s tt w a b rows n = some (recover s tt w a b rows hints path) := by
  unfold recover
  split
  · rename_i r ok; exact ⟨hints,hints.length,ok⟩
  · exact ⟨[],_,(Option.some_get _).symm⟩

/-- Recovery from a qualified positive needs only its actual store. Its
termination certificate is supplied by the comparison theorem itself. -/
def article {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q limit rows}
    (qualified : Recording.read (asked s tt w a b) script = some q) (closed : ClosedProtDefs tt)
    (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (finished : (Recording.run limit q.initial).outcome = some rows)
    (positive : Query.readout (Recording.run limit q.initial) = .answer true) : Recording.Receipt tt :=
  recover s tt w a b rows (hintsFor rows s w a b) (source_path qualified closed closedA closedB finished positive)

/-- Check closure in both namespaces and protection of each definition body. -/
def protectedEntry : TermEntry → Bool
  | .defn _ b => tmFv b == 0 && tmFtv b == 0 && tmProt b
  | _ => true

def protectedTrie : TermTrie → Bool
  | .nil => true
  | .node e _ l r => protectedEntry e && protectedTrie l && protectedTrie r

private theorem protectedEntry_iff (e : TermEntry) : protectedEntry e = true ↔
    ∀ a b, e = .defn a b → tmFv b = 0 ∧ tmFtv b = 0 ∧ tmProt b = true := by
  cases e <;> simp [protectedEntry,and_assoc]

theorem protectedTrie_iff (tt : TermTrie) : protectedTrie tt = true ↔ ClosedProtDefs tt := by
  induction tt with
  | nil =>
    constructor
    · intro _ n a b h; cases n <;> cases h
    · intro _; rfl
  | node e rk l r left right =>
    simp only [protectedTrie,Bool.and_eq_true,protectedEntry_iff,left,right]
    constructor
    · rintro ⟨⟨entry,lo⟩,hi⟩ n a b found
      cases n with
      | nil => exact entry _ _ found
      | o n => exact lo n _ _ found
      | i n => exact hi n _ _ found
    · intro closed
      exact ⟨⟨fun a b h => closed .nil a b h,fun n a b h => closed (.o n) a b h⟩,fun n a b h => closed (.i n) a b h⟩

/-- Use a certified candidate length when available; the least sufficient
allowance is needed only if the independent candidate fails. -/
def suggestedBudget (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (rows : List Atom)
    (path : Path s tt w (TermDecoder.vocabulary tt a b) rows a b) : Nat :=
  let hints := hintsFor rows s w a b
  if (withProposal hints s tt w a b rows hints.length).isSome then hints.length else leastBudget s tt w a b rows path

private theorem suggested_enough {s tt w a b rows} (path : Path s tt w (TermDecoder.vocabulary tt a b) rows a b)
    (hints : List Use) : (withProposal hints s tt w a b rows (suggestedBudget s tt w a b rows path)).isSome := by
  unfold suggestedBudget
  dsimp only
  split
  · rename_i ok; exact withProposal_iff.mpr (withProposal_iff.mp ok)
  · exact (least_spec path _ _).mpr le_rfl

def modelBudget {s tt w a b script q} (qualified : Recording.read (asked s tt w a b) script = some q) : Option Nat :=
  if domain : protectedTrie tt && tmBindClosed a && tmBindClosed b then
    let report := Recording.run q.allowance q.initial
    if positive : Query.readout report = .answer true then
      match ended : report.outcome with
      | some rows =>
        let flags := Bool.and_eq_true_iff.mp domain
        let prior := Bool.and_eq_true_iff.mp flags.1
        some (suggestedBudget s tt w a b rows (source_path qualified ((protectedTrie_iff _).mp prior.1) prior.2 flags.2 ended positive))
      | none => none
    else none
  else none

private theorem modelBudget_yes {s tt w a b script q rows} (qualified : Recording.read (asked s tt w a b) script = some q)
    (closed : ClosedProtDefs tt) (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (ended : (Recording.run q.allowance q.initial).outcome = some rows)
    (yes_ : Query.readout (Recording.run q.allowance q.initial) = .answer true) :
    modelBudget qualified = some (suggestedBudget s tt w a b rows (source_path qualified closed closedA closedB ended yes_)) := by
  have protected_ := (protectedTrie_iff _).mpr closed
  unfold modelBudget
  split
  · dsimp only
    split
    · split
      · rename_i store reported
        obtain rfl := Option.some.inj (reported.symm.trans ended); rfl
      · rename_i absent
        cases absent.symm.trans ended
    · contradiction
  · simp [protected_,closedA,closedB] at *

/-- At a positive outcome of the comparison, its computed allowance is
sufficient for proof search over that outcome's records. -/
theorem modelBudget_covers {s tt w a b script q rows}
    (qualified : Recording.read (asked s tt w a b) script = some q)
    (closed : ClosedProtDefs tt) (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (ended : (Recording.run q.allowance q.initial).outcome = some rows)
    (positive : Query.readout (Recording.run q.allowance q.initial) = .answer true) :
    ∃ n, modelBudget qualified = some n ∧ ∀ hints, (withProposal hints s tt w a b rows n).isSome := by
  exact ⟨_, modelBudget_yes qualified closed closedA closedB ended positive,
    suggested_enough (source_path qualified closed closedA closedB ended positive)⟩

/-- Each primitive of a lifted comparison path reads its record from the given rows. -/
theorem record_of_use {s tt w v rows a hs b u} (path : Lifts s tt w v rows a hs b)
    (used : u ∈ hs.map (·.use_)) : ∃ rec_ ∈ rows, Recording.readEvent rows rec_ = some u.event := by
  induction path with
  | nil => cases used
  | @cons x h y z rest step _ ih =>
    obtain first | later := List.mem_cons.mp used
    · subst u
      obtain ⟨e,decoded,got⟩ := Option.bind_eq_some_iff.mp step.2.2.2.1
      have eq : (⟨e,h.occurrence.backwards,RecordedPaths.position h.occurrence.context⟩ : Use) = h.use_ :=
        Option.some.inj got
      exact ⟨h.occurrence.record,step.2.1,decoded.trans (congrArg (fun k : Use => some k.event) eq)⟩
    · exact ih later

#print axioms modelBudget_covers

end Mettapedia.Languages.Megalodon.ComparisonText.TypedDelivery
