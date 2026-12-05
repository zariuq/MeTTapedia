import Mettapedia.Languages.Megalodon.ComparisonDirectedTrace
import Mettapedia.Languages.Megalodon.ComparisonSourceDerivation

/-! # A source-kernel article for every positive recorded comparison

The finite native derivation has a direction. Interpreting it in the source
places gives a path whose every intermediate can be read by the original
kernel. This supplies a finite sufficient primitive allowance even when a
proposer gives no advice.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.TypedDelivery
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Payload (raw raw_injective)
open EvaluationLocalWords.FiniteRounds (Meter begin_)
open RuleModuleBindings (Tm Tp)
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

private def hintsFor (rows : List Atom) (s : Spelling) (w : Places) (a b : Tm) :=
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

/-- The finite trie check used when an external proposal requires independent
recovery. Every definition body is closed in both namespaces and protected. -/
private def protectedEntry : TermEntry → Bool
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
private def suggestedBudget (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (rows : List Atom)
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

private def modelBudget {s tt w a b script q} (qualified : Recording.read (asked s tt w a b) script = some q) : Option Nat :=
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

/-- The fast path checks the caller's store directly. After a failed proposal,
the executable model can establish a sufficient search bound. The ensuing
search reads the caller's own records and checks its article in the kernel. -/
def certify (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (script : String) (report : Meter)
    (advice : Option (List Use) := none) : Option (Recording.Receipt tt) := do
  match qualified : Recording.read (asked s tt w a b) script with
  | none => none
  | some _ =>
    guard (Query.readout report == .answer true)
    let rows ← report.outcome
    let recorded ← Recording.events rows
    let hints := match advice with
      | some proposed => proposed
      | none => (Explanation.derive recorded (w.write s a) (w.write s b)).getD []
    (withProposal hints s tt w a b rows hints.length).orElse fun _ => do
      let n ← modelBudget qualified
      withProposal hints s tt w a b rows n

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

/-- External provenance is checked in both branches, even if the caller
invents a positive verdict or an unusable proposal. -/
theorem certify_origin {s tt w a b script report advice receipt}
    (accepted : certify s tt w a b script report advice = some receipt) :
    ∃ q rows hints n, Recording.read (asked s tt w a b) script = some q ∧ Query.readout report = .answer true ∧
      report.outcome = some rows ∧ withProposal hints s tt w a b rows n = some receipt := by
  unfold certify at accepted
  split at accepted <;> try contradiction
  rename_i q checked
  by_cases yes_ : Query.readout report = .answer true
  · simp only [yes_,beq_self_eq_true,guard,bind,Option.bind,pure,Pure.pure] at accepted
    obtain ⟨rows,arrived,rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨recorded,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    let hints := match advice with | some h => h | none => (Explanation.derive recorded (w.write s a) (w.write s b)).getD []
    change (withProposal hints s tt w a b rows hints.length).orElse _ = some receipt at rest
    cases first : withProposal hints s tt w a b rows hints.length with
    | some quick =>
      obtain rfl : quick = receipt := by simpa [first] using rest
      exact ⟨q,rows,hints,_,checked,yes_,arrived,first⟩
    | none =>
      simp only [first,Option.orElse_none] at rest
      obtain ⟨n,_,valid⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨q,rows,hints,n,checked,yes_,arrived,valid⟩
  · simp [yes_] at accepted

/-- A compact publication can discard all intermediate control states.
Its records must still decode against their actual supporting reads. -/
theorem certify_retained {s tt w a b script q original report rows events}
    (qualified : Recording.read (asked s tt w a b) script = some q)
    (closed : ClosedProtDefs tt) (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (ended : (Recording.run q.allowance q.initial).outcome = some original)
    (positive : Query.readout (Recording.run q.allowance q.initial) = .answer true)
    (seenVerdict : Query.readout report = .answer true) (seenRows : report.outcome = some rows)
    (decoded : Recording.events rows = some events) (keep : TypedSearch.Retains original rows)
    (advice : Option (List Use)) : (certify s tt w a b script report advice).isSome := by
  let hints := match advice with | some h => h | none => (Explanation.derive events (w.write s a) (w.write s b)).getD []
  have at_ := modelBudget_yes qualified closed closedA closedB ended positive
  have path := source_path qualified closed closedA closedB ended positive
  obtain ⟨hs,size,lifts⟩ := withProposal_iff.mp (suggested_enough path hints)
  have can : (withProposal hints s tt w a b rows (suggestedBudget s tt w a b original path)).isSome :=
    withProposal_iff.mpr ⟨hs,size,lifts.retain keep⟩
  unfold certify
  split
  · rename_i absent; cases absent.symm.trans qualified
  rename_i load seen
  have same : load = q := Option.some.inj (seen.symm.trans qualified)
  subst load
  simp only [seenVerdict,beq_self_eq_true,guard,bind,Option.bind,pure,Pure.pure,seenRows,decoded]
  change ((withProposal hints s tt w a b rows hints.length).orElse _).isSome = true
  cases withProposal hints s tt w a b rows hints.length with
  | some => rfl
  | none => simpa only [Option.orElse_none,at_] using! can

/-- The caller supplies neither a transcript nor a primitive allowance. -/
theorem certify_complete {s tt w a b script q} (qualified : Recording.read (asked s tt w a b) script = some q)
    (closed : ClosedProtDefs tt) (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (positive : Query.readout (Recording.run q.allowance q.initial) = .answer true) (advice : Option (List Use)) :
    (certify s tt w a b script (Recording.run q.allowance q.initial) advice).isSome := by
  cases ended : (Recording.run q.allowance q.initial).outcome with
  | none => simp [Query.readout,ended] at positive
  | some rows =>
    obtain ⟨n,_,_,_,snapshot⟩ := EvaluationLocalWords.FiniteRounds.Observer.outcome_iff.mp ended
    obtain ⟨events,decoded⟩ := Recording.events_total qualified n
    exact certify_retained qualified closed closedA closedB ended positive positive ended
      ((congrArg Recording.events snapshot).trans decoded) (fun _ m _ h => ⟨m,h⟩) advice

/-- The article checked from the external report uses the exact edges it
publishes and witnesses conversion under the original declarations. -/
theorem certify_sound {s tt w a b script report advice receipt}
    (got : certify s tt w a b script report advice = some receipt) :
    PlainConversion.BetaEtaDeltaConv (PlainConversion.defsOfTermTrie tt) (erase a) (erase b) ∧
    Mettapedia.Logic.TierZero.ComputedConversion.checkedChain
      (C := ConversionEvidence.megalodonComp (PlainConversion.defsOfTermTrie tt))
      (erase a) (erase b) receipt.edges = some receipt.article := by
  obtain ⟨_,_,_,_,_,_,_,found⟩ := certify_origin got
  obtain ⟨_,_,path,_,_,checked⟩ := TypedSearch.proposal_emitted found
  exact ⟨path.converts,checked⟩

private theorem record_of_use {s tt w v rows a hs b u} (path : Lifts s tt w v rows a hs b)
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

/-- Each use chosen from a substore of a real snapshot names an emitting
ordinary rule whose guards and reads held at the preceding round. -/
theorem certify_provenance {s tt w a b script q} {report : Meter} {rows advice receipt n} {u : Use}
    (qualified : Recording.read (asked s tt w a b) script = some q)
    (seen : report.outcome = some rows)
    (subset : rows ⊆ (ProgramText.Execution.stage Recording.rules (begin_ q.initial) (n+1)).rows)
    (got : certify s tt w a b script report advice = some receipt) (used : u ∈ receipt.uses) :
    ∃ record ∈ rows, Recording.readEvent rows record = some u.event ∧ ∃ r ∈ text.rules, ∃ σ : String → Atom,
      (∀ x ∈ r.reads, EvaluationLocalWords.Frames.substitute σ x ∈
        (ProgramText.Execution.stage text.rules (begin_ q.initial) n).rows) ∧
      (∀ x ∈ r.checks, ProgramText.Holds (EvaluationLocalWords.Frames.substitute σ x)) ∧
      ∃ x ∈ Recording.note r, EvaluationLocalWords.Frames.substitute σ x = record := by
  obtain ⟨_,actual,_,_,_,_,arrived,ok⟩ := certify_origin got
  obtain rfl : actual = rows := Option.some.inj (arrived.symm.trans seen)
  obtain ⟨_,_,path,_,uses,_⟩ := TypedSearch.proposal_emitted ok
  rw [uses] at used
  obtain ⟨record,mem,decoded⟩ := record_of_use path used
  have sides := RecordedMeaning.primitive_sides (Recording.readEvent_primitive decoded)
  have tagged : ProgramText.Recording.head record = some Recording.tag := by
    unfold RecordedMeaning.sides at sides; split at sides <;> first | rfl | contradiction
  exact ⟨record,mem,decoded,(Recording.snapshot_record_iff qualified n tagged).mp (subset mem)⟩

/-- At the authored work limit, a same-typed comparison either exhausts its
inspections without an answer, or settles the source question. Every settled
positive includes a checked article for arbitrary supplied advice. -/
theorem typed_question {s : Spelling} {env : TermEnv} {ts : TpList} {w : Places} {a b : Tm} {script q ty}
    (qualified : Recording.read (asked s env.tt w a b) script = some q) (typed : WellTypedEnv env)
    (acyclic : KernelExactAdmission.DefAcyclic env.tt) (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (hasA : TmPlainInfer env ts a ty) (hasB : TmPlainInfer env ts b ty) (advice : Option (List Use)) :
    let report := Recording.run q.allowance q.initial
    let proof := certify s env.tt w a b script report advice
    ∃ r n, (r = true ↔ PlainConversion.BetaEtaDeltaConv (PlainConversion.defsOfTermTrie env.tt) (erase a) (erase b)) ∧
      (∀ k ≤ n, Recording.run k q.initial = ⟨k+1,k,none⟩) ∧
      (if q.allowance ≤ n then Query.readout report = .unknown ∧ proof = none
       else report.work = n+1 ∧ Query.readout report = .answer r ∧ (proof.isSome ↔ r = true)) := by
  dsimp only
  obtain ⟨r,n,means,early,settled⟩ := Recording.typed_delivery qualified typed acyclic closedA closedB hasA hasB
  refine ⟨r,n,means,early,?_⟩
  split
  · rename_i low
    have stopped : Query.readout (Recording.run q.allowance q.initial) = .unknown := by rw [early _ low]; rfl
    refine ⟨stopped,?_⟩
    cases got : certify s env.tt w a b script (Recording.run q.allowance q.initial) advice with
    | none => rfl
    | some receipt =>
      obtain ⟨_,_,_,_,_,verdict,_,_⟩ := certify_origin got
      cases verdict.symm.trans stopped
  · rename_i high
    have paid : n+1+(q.allowance-(n+1)) = q.allowance := by omega
    obtain ⟨cost,verdict⟩ := settled (q.allowance-(n+1))
    rw [paid] at cost verdict
    refine ⟨cost,verdict,?_,?_⟩
    · intro ok
      obtain ⟨_,got⟩ := Option.isSome_iff_exists.mp ok
      obtain ⟨_,_,_,_,_,yes_,_,_⟩ := certify_origin got
      exact Query.Reply.answer.inj (verdict.symm.trans yes_)
    · rintro rfl
      exact certify_complete qualified typed.closedProtDefs closedA closedB verdict advice

end Mettapedia.Languages.Megalodon.ComparisonText.TypedDelivery
