import Mettapedia.GSLT.Compilation.EvaluationLocalWordReplySoundness
import Mettapedia.Data.List.OptionMapM
import Mettapedia.Languages.Megalodon.ComparisonRecordedMeaning
import Mettapedia.Languages.Megalodon.ComparisonExplanation
import Mettapedia.Languages.Megalodon.ComparisonTermDecoder

/-! # Automatic evidence from a recorded native comparison

The caller supplies the recorded question and its final native store.
Ground firings are read from that store and checked against the observed
rule's actual guards and read ports. Congruence explains the original
two terms, then the Tier-0 checker recomputes the primitive firings at
their positions. No primitive hints are an input to this observer.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.Recording
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (matchAtom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.FiniteRounds (Meter)
open EvaluationLocalWords.RawHelper (readObject)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open RuleModuleBindings (Tm)
open RuleModuleLazyConv PlainConversion ConversionEvidence
open Mettapedia.Logic.TierZero (check)
open Mettapedia.Logic.TierZero.ComputedConversion
open Explanation (Event Use)

private def unpack : Atom → Option (List Atom)
  | .symbol "nil" => some []
  | .expression [.symbol "cell",a,rest] => return a :: (← unpack rest)
  | _ => none
termination_by a => sizeOf a
decreasing_by simp_wf

private def licenses (r : ProgramText.Rule) (expected actual : Atom) (inputs : List Atom) : Bool := Id.run do
  let some subst := matchAtom.matchAtomList [] r.reads inputs | return false
  let ground := substitute (GroundJoin.env subst)
  return r.reads.map ground == inputs && r.checks.all (fun c => ProgramText.Execution.holds (ground c)) &&
    ground expected == actual

def readEvent (rows : List Atom) (a : Atom) : Option Event := do
  let (code,src,dst,ports) ← recordFields a
  let rule ← readRule code
  let inputs ← unpack ports
  guard (inputs.all rows.contains && observations.any fun (r,template) => licenses r template a inputs)
  return ⟨rule,← readObject src,← readObject dst⟩

/-- Additional rows preserve a previously validated firing, including its
label and both endpoints. Its guards depend on the cited ground tuple. -/
theorem readEvent_mono {rows more rec_ e} (inc : rows ⊆ more) (ok : readEvent rows rec_ = some e) :
    readEvent more rec_ = some e := by
  obtain ⟨⟨code,src,dst,ports⟩,fields,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rule,law,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨inputs,unpacked,tail⟩ := Option.bind_eq_some_iff.mp tail
  let emit := observations.any fun (r,t) => licenses r t rec_ inputs
  have passed : inputs.all rows.contains && emit := by
    obtain ⟨_,yes_,_⟩ := Option.bind_eq_some_iff.mp tail
    by_contra h; simp [h,emit,guard] at yes_
  simp only [Bool.and_eq_true] at passed
  have retained : inputs.all more.contains = true := List.all_eq_true.mpr (fun x mem => List.contains_iff_mem.mpr
    (inc (List.contains_iff_mem.mp (List.all_eq_true.mp passed.1 x mem))))
  simp [readEvent,fields,law,unpacked,retained,show (observations.any fun (r,t) => licenses r t rec_ inputs) = emit from rfl,passed.2]
  simpa [passed.1,show (observations.any fun (r,t) => licenses r t rec_ inputs) = emit from rfl,passed.2] using tail

private theorem licensed {r expected actual inputs} (h : licenses r expected actual inputs = true) :
    ∃ σ : String → Atom, r.reads.map (substitute σ) = inputs ∧
      (∀ c ∈ r.checks, ProgramText.Holds (substitute σ c)) ∧ substitute σ expected = actual := by
  unfold licenses at h
  split at h
  · rename_i subst matched
    change ((_ && _ && _) = true) at h
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
    exact ⟨GroundJoin.env subst,h.1.1,fun c mem => (ProgramText.Execution.holds_iff _).mp (h.1.2 c mem),h.2⟩
  · contradiction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The accepted wire record names a rule in the original comparison.
Its read ports and guards hold in the supplied store under a single
assignment, and its exact recorded payload is the output for that assignment. -/
theorem readEvent_licensed {rows record event} (ok : readEvent rows record = some event) :
    ∃ r ∈ text.rules, ∃ σ : String → Atom,
      (∀ x ∈ r.reads, substitute σ x ∈ rows) ∧ (∀ c ∈ r.checks, ProgramText.Holds (substitute σ c)) ∧
      ∃ x ∈ note r, substitute σ x = record := by
  have listed : observations.all (fun (r,x) => text.rules.contains r && note r == some x) = true := by decide +kernel
  unfold readEvent at ok
  obtain ⟨⟨code,src,dst,ports⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨inputs,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,passed,_⟩ := Option.bind_eq_some_iff.mp ok
  have accepted : inputs.all rows.contains && observations.any (fun (r,t) => licenses r t record inputs) := by
    by_contra h
    simp [h,guard] at passed
  simp only [Bool.and_eq_true] at accepted
  obtain ⟨reads,found⟩ := accepted
  obtain ⟨⟨r,x⟩,mem,allowed⟩ := List.any_eq_true.mp found
  have pair := List.all_eq_true.mp listed _ mem
  simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at pair
  obtain ⟨σ,ports,checks,made⟩ := licensed allowed
  exact ⟨r,pair.1,σ,fun t used => List.contains_iff_mem.mp
    (List.all_eq_true.mp reads _ (ports ▸ List.mem_map_of_mem used)),checks,x,pair.2,made⟩

private theorem licenses_instance {r template σ}
    (covers : ProgramText.Execution.covered {r with makes := [template]} = true)
    (ground : ∀ a ∈ r.reads, Mettapedia.Languages.ProcessCalculi.MORK.isGroundAtom (substitute σ a) = true)
    (checked : ∀ c ∈ r.checks, ProgramText.Holds (substitute σ c)) :
    licenses r template (substitute σ template) (r.reads.map (substitute σ)) = true := by
  obtain ⟨subst,matched,agrees⟩ := GroundJoin.match_instance r.reads σ (fun x mem => by
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem; exact ground p h)
  have portEq : r.reads.map (substitute (GroundJoin.env subst)) = r.reads.map (substitute σ) := by
    apply List.map_congr_left
    intro x read
    apply GroundJoin.sub_ext
    intro k free
    exact agrees k (by simpa only [Mettapedia.Languages.ProcessCalculi.MORK.atomFreeVars,GroundJoin.listVars] using
      List.mem_flatMap.mpr ⟨x,read,free⟩)
  have onOutput (a) (mem : a ∈ r.checks ++ [template]) : substitute (GroundJoin.env subst) a = substitute σ a := by
    apply GroundJoin.sub_ext
    intro k free
    exact agrees k (List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp covers a mem) k free))
  have guards : r.checks.all (fun c => ProgramText.Execution.holds (substitute (GroundJoin.env subst) c)) = true := by
    apply List.all_eq_true.mpr
    intro c guard_
    rw [onOutput c (List.mem_append_left _ guard_)]
    exact (ProgramText.Execution.holds_iff _).mpr (checked c guard_)
  have out := onOutput template (List.mem_append_right _ List.mem_cons_self)
  simp [licenses,matched,portEq,guards,out]

private theorem grounded_cells (σ : String → Atom) (xs : List Atom) :
    substitute σ (PortRules.cells xs) = PortRules.cells (xs.map (substitute σ)) := by
  induction xs with
  | nil => simp [PortRules.cells]
  | cons x xs ih => simpa [PortRules.cells] using congrArg (fun tail => Publication.form "cell" [substitute σ x,tail]) ih

private theorem unpack_cells (xs : List Atom) : unpack (PortRules.cells xs) = some xs := by
  induction xs with
  | nil => rw [unpack.eq_def]; rfl
  | cons x xs ih =>
    change unpack (Publication.form "cell" [x,PortRules.cells xs]) = _
    rw [unpack.eq_def]
    change (do return x :: (← unpack (PortRules.cells xs))) = _
    rw [ih]; rfl

private def properTemplate (p : ProgramText.Rule × Atom) : Bool :=
  match recordFields p.2 with
  | some (kind,_,_,ports) => (readRule kind).isSome && ports == PortRules.cells p.1.reads &&
      ProgramText.Execution.covered {p.1 with makes := [p.2]}
  | none => false

theorem readEvent_primitive {rows record event} (parsed : readEvent rows record = some event) :
    Schema.primitive record = some (event.rule,Payload.raw event.source,Payload.raw event.target) := by
  obtain ⟨⟨code,src,dst,ports⟩,fields,more⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨k,law,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨x,one,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨y,two,exact_⟩ := Option.bind_eq_some_iff.mp more
  cases exact_
  refine Option.bind_eq_some_iff.mpr ⟨_,fields,Option.bind_eq_some_iff.mpr ⟨_,law,?_⟩⟩
  rw [(RawHelper.readObject_iff ..).mp one,(RawHelper.readObject_iff ..).mp two]; rfl

theorem readEvent_endpoints {rows record event} (parsed : readEvent rows record = some event) :
    RecordedMeaning.sides record = some (Payload.raw event.source,Payload.raw event.target) :=
  RecordedMeaning.primitive_sides (readEvent_primitive parsed)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem note_shape {r template} (selected : note r = some template) :
    ∃ kind a b label k, template = row kind a b label r.reads ∧ readRule kind = some k ∧
      (r,template) ∈ observations ∧ ProgramText.Execution.covered {r with makes := [template]} = true := by
  have all_ : observations.all properTemplate = true := by decide +kernel
  have inside := note_registered selected
  have valid := List.all_eq_true.mp all_ _ inside
  unfold properTemplate at valid
  dsimp only at valid
  cases info : recordFields template with
  | none => simp [info] at valid
  | some fields =>
    obtain ⟨kind,a,b,ports⟩ := fields
    simp only [info,Bool.and_eq_true,beq_iff_eq,Option.isSome_iff_exists] at valid
    obtain ⟨⟨⟨k,parsed⟩,rfl⟩,covered⟩ := valid
    obtain ⟨label,form⟩ := fields_origin info
    exact ⟨kind,a,b,label,k,form,parsed,inside,covered⟩

/-- For an actual firing the read/guard/license stage accepts its record.
The remaining conditions on its two endpoints are exactly their object encodings. -/
theorem readEvent_of_firing {r template σ rows} (selected : note r = some template)
    (ready : ∀ x ∈ r.reads, substitute σ x ∈ rows)
    (ground : ∀ x ∈ r.reads, Mettapedia.Languages.ProcessCalculi.MORK.isGroundAtom (substitute σ x) = true)
    (checked : ∀ c ∈ r.checks, ProgramText.Holds (substitute σ c))
    {p q : Pattern} (ends : RecordedMeaning.sides (substitute σ template) = some (Payload.raw p,Payload.raw q)) :
    ∃ k, readEvent rows (substitute σ template) = some ⟨k,p,q⟩ := by
  obtain ⟨kind,a,b,label,k,rfl,parser,member,covers⟩ := note_shape selected
  have same : substitute σ (row kind a b label r.reads) = row kind (substitute σ a) (substitute σ b) label (r.reads.map (substitute σ)) := by
    simp [row,Frames.substitute_form,substitute_str,grounded_cells]
  rw [same] at ends ⊢
  change some (substitute σ a,substitute σ b) = some (Payload.raw p,Payload.raw q) at ends
  have le := congrArg Prod.fst (Option.some.inj ends)
  have re := congrArg Prod.snd (Option.some.inj ends)
  have present : (r.reads.map (substitute σ)).all rows.contains = true := by
    apply List.all_eq_true.mpr
    intro x mem; obtain ⟨t,h,rfl⟩ := List.mem_map.mp mem
    exact List.contains_iff_mem.mpr (ready _ h)
  have can := licenses_instance covers ground checked
  rw [same] at can
  have allowed : observations.any (fun (d,t) => licenses d t (row kind (substitute σ a) (substitute σ b) label
      (r.reads.map (substitute σ))) (r.reads.map (substitute σ))) = true := List.any_eq_true.mpr ⟨(r,_),member,can⟩
  refine ⟨k,?_⟩
  unfold readEvent
  change (do
    let rule ← readRule kind
    let inputs ← unpack (PortRules.cells (r.reads.map (substitute σ)))
    guard (inputs.all rows.contains && observations.any fun (d,t) => licenses d t _ inputs)
    return (⟨rule,← readObject (substitute σ a),← readObject (substitute σ b)⟩ : Event)) = _
  simp [parser,unpack_cells,present,allowed,(RawHelper.readObject_iff ..).mpr le,(RawHelper.readObject_iff ..).mpr re]

def events (rows : List Atom) :=
  ((rows.filter (fun a => ProgramText.Recording.head a == some tag)).mapM (readEvent rows)).map List.eraseDups

theorem event_origin {rows logged e} (parsed : events rows = some logged) (member : e ∈ logged) :
    ∃ record ∈ rows, ProgramText.Recording.head record = some tag ∧ readEvent rows record = some e := by
  obtain ⟨xs,read_,rfl⟩ := Option.map_eq_some_iff.mp parsed
  obtain ⟨record,inside,ok⟩ := Mettapedia.Data.List.option_mapM_origin _ _ _ read_ e (List.mem_eraseDups.mp member)
  have selected := List.mem_filter.mp inside
  exact ⟨record,selected.1,beq_iff_eq.mp selected.2,ok⟩

def translate (s : Spelling) (w : Places) (v : TermDecoder.Vocabulary) (tt : TermTrie)
    (start : Pattern) : List Use → Option (Query.Transcript tt)
  | [] => some []
  | u :: rest => do
    let next ← u.apply start
    let t ← TermDecoder.read s w v next
    let edge : DirectedFiring (megalodonComp (defsOfTermTrie tt)) := if u.backwards then
      .backward u.event.rule u.position (erase t) else .forward u.event.rule u.position (erase t)
    return edge :: (← translate s w v tt next rest)

structure Receipt (tt : TermTrie) where
  uses : List Use
  edges : Query.Transcript tt
  article : Query.Article tt

/-- Elaborate positional object moves and replay the proof against the
original terms and kernel environment. -/
def checkUses (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (uses : List Use) : Option (Receipt tt) := do
  let edges ← translate s w (TermDecoder.vocabulary tt a b) tt (w.write s a) uses
  let article ← checkedChain (C := megalodonComp (defsOfTermTrie tt)) (erase a) (erase b) edges
  return ⟨uses,edges,article⟩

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
    unfold checkUses at ok
    obtain ⟨edges,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨article,checked,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    have replay := ((checkedChain_iff (C := megalodonComp (defsOfTermTrie tt))).mp checked).2
    exact ⟨⟨q,parsed⟩,yes_,⟨rows,logged,arrived,readLog,Explanation.derive_valid path⟩,replay,
      (megalodonComp_eqvGen_iff ..).mp ((check_iff_eqvGen (C := megalodonComp (defsOfTermTrie tt)) ..).mp
        ⟨article.1,article.2,replay⟩)⟩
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

end Mettapedia.Languages.Megalodon.ComparisonText.Recording
