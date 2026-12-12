module

public import Mettapedia.Languages.Megalodon.ComparisonRecordedFirings
public import Mettapedia.Languages.Megalodon.ComparisonLivePublication
public import Mettapedia.Languages.Megalodon.ComparisonTypedDelivery

/-! # Validate a reported Megalodon comparison

Use the reported firings to propose a directed conversion proof. Check the
proof between the original terms in the supplied definitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Megalodon.RecordedComparison

open Mettapedia.Languages.Megalodon
open ComparisonText Recording
open TypedDelivery (modelBudget modelBudget_covers record_of_use)
open TypedSearch (withProposal withProposal_iff)
open Explanation (Use)
open Mettapedia.GSLT.Compilation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open EvaluationLocalWords.FiniteRounds (Meter begin_)
open EvaluationLocalWords.Frames (substitute)
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open RuleModuleBindings (Name Tm)
open RuleModuleHoleSoundness (Deps)
open KernelExactAdmission
open RuleModuleLazyConv PlainConversion ConversionEvidence
open Mettapedia.Logic.TierZero (check)
open Mettapedia.Logic.TierZero.ComputedConversion

/-- The positive-outcome part of the recorder, for applications that load
the script once and then check multiple observed stores. -/
def explainOutcome (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm)
    (report : Meter) : Option (Receipt tt) := do
  guard (Query.readout report == .answer true)
  let rows ← report.outcome
  let logged ← events rows
  let uses ← Explanation.derive logged (w.write s a) (w.write s b)
  checkUses s tt w a b uses

/-- Recover, elaborate and check one proof from an externally supplied
positive recorded outcome. -/
def reconstruct (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (script : String)
    (report : Meter) : Option (Receipt tt) := do
  let _ ← read (asked s tt w a b) script
  explainOutcome s tt w a b report

/-- Successful reconstruction certifies conversion against the original
environment and endpoints. All chosen raw firings occur in the report. -/
theorem reconstruct_sound {s tt w a b script report receipt}
    (ok : reconstruct s tt w a b script report = some receipt) :
    (∃ q, read (asked s tt w a b) script = some q) ∧ Query.readout report = .answer true ∧
    (∃ rows logged, report.outcome = some rows ∧ events rows = some logged ∧
      (∀ u ∈ receipt.uses, u.event ∈ logged) ∧ Explanation.follows (w.write s a) receipt.uses = some (w.write s b)) ∧
    check (P := conversion (megalodonComp (defsOfTermTrie tt))) [] receipt.article.1 receipt.article.2 (erase a,erase b) = true ∧
      BetaEtaDeltaConv (defsOfTermTrie tt) (erase a) (erase b) := by
  unfold reconstruct at ok
  obtain ⟨q,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  unfold explainOutcome at ok
  by_cases yes_ : Query.readout report = .answer true
  · simp only [yes_,beq_self_eq_true,guard,bind,Option.bind,pure,Pure.pure] at ok
    obtain ⟨rows,arrived,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨logged,readLog,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨uses,path,ok⟩ := Option.bind_eq_some_iff.mp ok
    have replay := checkUses_sound ok
    have sameUses : receipt.uses = uses := by
      unfold checkUses at ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      rfl
    exact ⟨⟨q,parsed⟩,yes_,⟨rows,logged,arrived,readLog,sameUses.symm ▸ Explanation.derive_valid path⟩,
      replay,(Certified.mk receipt replay).convertible⟩
  · simp [yes_] at ok

/-- Every primitive used by a reconstructed article from an executable
snapshot has an actual emitting ordinary rule with its prior read facts.
Several proof occurrences may have the same emitter. -/
theorem reconstruct_provenance {s tt w a b script q report receipt n}
    (qualified : read (asked s tt w a b) script = some q)
    (snapshot : report.outcome = some (ProgramText.Execution.stage rules
      (EvaluationLocalWords.FiniteRounds.begin_ q.initial) (n+1)).rows)
    (ok : reconstruct s tt w a b script report = some receipt) {u} (used : u ∈ receipt.uses) :
    ∃ record, readEvent (ProgramText.Execution.stage rules (EvaluationLocalWords.FiniteRounds.begin_ q.initial) (n+1)).rows
      record = some u.event ∧ ∃ r ∈ text.rules, ∃ σ : String → Atom,
      (∀ x ∈ r.reads, substitute σ x ∈ (ProgramText.Execution.stage text.rules
        (EvaluationLocalWords.FiniteRounds.begin_ q.initial) n).rows) ∧
      (∀ x ∈ r.checks, ProgramText.Holds (substitute σ x)) ∧ ∃ x ∈ note r, substitute σ x = record := by
  obtain ⟨_,_,⟨rows,logged,reported,parsed,participated,_⟩,_⟩ := reconstruct_sound ok
  rw [snapshot] at reported
  cases reported
  obtain ⟨record,inside,tagged,decoded⟩ := event_origin parsed (participated _ used)
  exact ⟨record,decoded,(snapshot_record_iff qualified n tagged).mp inside⟩

/-- Even replacing the entire native report cannot certify a negative
qualified source judgment as a positive kernel article. -/
theorem negative_has_no_article {s env w a b ts ty} (typed : WellTypedEnv env)
    (acyclic : KernelExactAdmission.DefAcyclic env.tt) (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (hasA : TmPlainInfer env ts a ty) (hasB : TmPlainInfer env ts b ty)
    (negative : Finds s env.tt w a b false) (script : String) (report : Meter) :
    reconstruct s env.tt w a b script report = none := by
  cases h : reconstruct s env.tt w a b script report with
  | none => rfl
  | some article =>
    obtain ⟨_,_,_,_,converted⟩ := reconstruct_sound h
    exact False.elim (((finds_no_iff s typed acyclic w closedA closedB hasA hasB).mp negative) converted)

/-- Check a directed proof against a positive comparison report. -/
def checkPositiveReport (tt : TermTrie) (a b : Tm) (report : Meter)
    (edges : Query.Transcript tt) : Option (Query.Article tt) := do
  guard (Query.readout report == .answer true)
  checkedChain (C := megalodonComp (defsOfTermTrie tt)) (erase a) (erase b) edges

private theorem checkPositiveReport_iff {tt a b report edges proof} :
    checkPositiveReport tt a b report edges = some proof ↔
      Query.readout report = .answer true ∧
      proof = writeChain (C := megalodonComp (defsOfTermTrie tt)) (erase a) edges ∧
      check (P := conversion (megalodonComp (defsOfTermTrie tt))) [] proof.1 proof.2
        (erase a,erase b) = true := by
  by_cases positive : Query.readout report = .answer true
  · simp [checkPositiveReport, positive, checkedChain_iff]
  · simp [checkPositiveReport, positive]

/-- Check the logical claim of an externally reported positive outcome. -/
def replay (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (script : String)
    (report : Meter) (edges : Query.Transcript tt) : Option (Query.Article tt) := do
  let _ ← Query.read (asked s tt w a b) script
  checkPositiveReport tt a b report edges

/-- An accepted report and transcript establish conversion in the supplied environment. -/
theorem replay_sound {s tt w a b script report edges proof} (ok : replay s tt w a b script report edges = some proof) :
    (∃ q, Query.read (asked s tt w a b) script = some q) ∧ Query.readout report = .answer true ∧
    check (P := conversion (megalodonComp (defsOfTermTrie tt))) [] proof.1 proof.2 (erase a,erase b) = true ∧
    BetaEtaDeltaConv (defsOfTermTrie tt) (erase a) (erase b) := by
  unfold replay at ok
  obtain ⟨q, parsed, accepted⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨positive, _, valid⟩ := checkPositiveReport_iff.mp accepted
  exact ⟨⟨q,parsed⟩,positive,valid,(megalodonComp_eqvGen_iff ..).mp
    ((check_iff_eqvGen (C := megalodonComp (defsOfTermTrie tt)) ..).mp ⟨proof.1,proof.2,valid⟩)⟩

/-- Read a comparison script and check a transcript against its computed outcome. -/
def certifyQuery (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (script : String)
    (edges : Query.Transcript tt) : Option (Query.Article tt) := do
  let q ← Query.read (asked s tt w a b) script
  checkPositiveReport tt a b (Query.execute q) edges

theorem certifyQuery_iff {s tt w a b script edges proof} :
    certifyQuery s tt w a b script edges = some proof ↔
      (∃ q, Query.read (asked s tt w a b) script = some q ∧
        Query.readout (Query.execute q) = .answer true) ∧
      proof = writeChain (C := megalodonComp (defsOfTermTrie tt)) (erase a) edges ∧
      check (P := conversion (megalodonComp (defsOfTermTrie tt))) [] proof.1 proof.2
        (erase a,erase b) = true := by
  unfold certifyQuery
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, checkPositiveReport_iff]
  constructor
  · rintro ⟨q, parsed, positive, written, valid⟩
    exact ⟨⟨q, parsed, positive⟩, written, valid⟩
  · rintro ⟨⟨q, parsed, positive⟩, written, valid⟩
    exact ⟨q, parsed, positive, written, valid⟩

/-- Positive computed answers have an accepted transcript with the source
comparison's question bound. -/
theorem certifyQuery_complete {s tt w a b script q} (qualified : Query.read (asked s tt w a b) script = some q)
    (closed : ClosedProtDefs tt) (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (released : Query.readout (Query.execute q) = .answer true) :
    ∃ (n : Nat) (edges : Query.Transcript tt) (proof : Query.Article tt),
      (DerivedComparison.language tt).comparison.Gives n (.goto (.terms a b)) true ∧
      edges.length ≤ 2*n ∧ certifyQuery s tt w a b script edges = some proof ∧ proof.1.length ≤ 3*edges.length+1 := by
  obtain ⟨n,edges,article,gives,count,written,size⟩ :=
    Query.has_transcript (Query.answer_sound qualified released) closed closedA closedB
  exact ⟨n,edges,article,gives,count,
    certifyQuery_iff.mpr ⟨⟨q,qualified,released⟩,
      (checkedChain_iff (C := megalodonComp (defsOfTermTrie tt))).mp written⟩,size⟩

/-- The fast path checks the caller's store directly. After a failed proposal,
the authored comparison can establish a sufficient search bound. The ensuing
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
  obtain ⟨n, at_, covers⟩ := modelBudget_covers qualified closed closedA closedB ended positive
  obtain ⟨hs, size, lifts⟩ := withProposal_iff.mp (covers hints)
  have can : (withProposal hints s tt w a b rows n).isSome :=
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

/-- Use the very article certified from the authored comparison's return. -/
theorem admitFromDelivery {theory : FullIdxThy} {name : Name} {proof : Pf} {source target : Tm}
    {direct resolved : Deps} {spelling : AuthoredTerms.Spelling} {places : AuthoredConversion.Places}
    {script report advice receipt}
    (wellTyped : WellTypedEnv theory.te) (acyclic : DefAcyclic theory.te.tt)
    (sourceProtected : tmProt source = true) (targetProtected : tmProt target = true)
    (proofProtected : pfProt proof = true)
    (sourceTyped : TmIsPropEnv theory.te .z .nil source)
    (targetTyped : TmIsPropEnv theory.te .z .nil target)
    (inferred : PfLazy theory.te theory.kt.erase (.ctx .z .nil .nil) proof source)
    (certified : certify spelling theory.te.tt places source target script report advice =
      some receipt)
    (fresh : FullFreshKnown theory name)
    (dependencies : PfDeps theory.kt proof direct) (resolves : DepsResolve theory.kt direct resolved) :
    FullAdmitStep theory
      { theory with nseq := .s theory.nseq
                    kt := ktPutMetaFn theory.kt name (.known target) .thm resolved } := by
  have chain := (certify_sound certified).2
  have replayed := ((checkedChain_iff (C := megalodonComp (defsOfTermTrie theory.te.tt))).mp chain).2
  exact Publication.admitTheorem wellTyped acyclic sourceProtected targetProtected proofProtected sourceTyped
    targetTyped inferred receipt.article replayed fresh dependencies resolves

/-- Connect an accepted recorded comparison to admission at its checked cut. -/
theorem admitFromRecordedCut {history : Publication.Live.Stamp → Option TermTrie}
    {cut : Publication.Live.Cut} {active : Publication.Live.Stamp}
    {articleRevision : Nat} {captured : TermTrie} {receiving : FullIdxThy} {name : Name} {proof : Pf}
    {source target : Tm} {direct resolved : Deps} {spelling : AuthoredTerms.Spelling}
    {places : AuthoredConversion.Places} {script report advice receipt}
    (capturedAt : history cut.stamp = some captured)
    (receivingAt : history active = some receiving.te.tt)
    (accepted : cut.check active ⟨.ctx .z .nil .nil, source, target⟩ articleRevision = .ok ())
    (certified : certify spelling captured places cut.request.source
      cut.request.target script report advice = some receipt)
    (wellTyped : WellTypedEnv receiving.te) (acyclic : DefAcyclic receiving.te.tt)
    (sourceProtected : tmProt source = true) (targetProtected : tmProt target = true)
    (proofProtected : pfProt proof = true)
    (sourceTyped : TmIsPropEnv receiving.te .z .nil source)
    (targetTyped : TmIsPropEnv receiving.te .z .nil target)
    (inferred : PfLazy receiving.te receiving.kt.erase (.ctx .z .nil .nil) proof source)
    (fresh : FullFreshKnown receiving name)
    (dependencies : PfDeps receiving.kt proof direct)
    (resolves : DepsResolve receiving.kt direct resolved) :
    FullAdmitStep receiving
      { receiving with nseq := .s receiving.nseq
                       kt := ktPutMetaFn receiving.kt name (.known target) .thm resolved } := by
  have equalRequest := (Publication.Live.Cut.check_ok_iff.mp accepted).2.1
  have chain := (certify_sound certified).2
  have checked := ((checkedChain_iff (C := megalodonComp (defsOfTermTrie captured))).mp chain).2
  have checkedAtRequest : check (P := conversion (megalodonComp (defsOfTermTrie captured))) []
      receipt.article.1 receipt.article.2 (erase source, erase target) = true := by
    simpa only [equalRequest] using checked
  exact Publication.Live.admitFromCut capturedAt receivingAt accepted receipt.article checkedAtRequest
    wellTyped acyclic sourceProtected targetProtected proofProtected sourceTyped targetTyped inferred
    fresh dependencies resolves

#print axioms certify_sound
#print axioms certify_provenance
#print axioms typed_question
#print axioms admitFromDelivery
#print axioms admitFromRecordedCut
#print axioms replay_sound
#print axioms certifyQuery_complete

end Mettapedia.Validation.Megalodon.RecordedComparison
