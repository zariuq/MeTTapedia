module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordReplySoundness
public import Mettapedia.Data.List.OptionMapM
public import Mettapedia.Languages.Megalodon.ComparisonRecordedMeaning
public import Mettapedia.Languages.Megalodon.ComparisonProof
import all Init.Data.ToString.Basic
import all Init.Data.Repr

@[expose] public section

/-! # Firing evidence for annotated Megalodon comparisons

An annotated Transform program emits a ground atom for each recorded firing.
The reader checks the cited source rule and its guards against the abstract
store of the program. These results relate the annotated and ordinary rules.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.Recording
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (matchAtom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.RawHelper (readObject)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open RuleModuleBindings (Tm)
open RuleModuleLazyConv PlainConversion ConversionEvidence
open Explanation (Event)

def unpack : Atom → Option (List Atom)
  | .symbol "nil" => some []
  | .expression [.symbol "cell",a,rest] => return a :: (← unpack rest)
  | _ => none
termination_by a => sizeOf a
decreasing_by simp_wf

def licenses (r : ProgramText.Rule) (expected actual : Atom) (inputs : List Atom) : Bool := Id.run do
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
/-- The accepted recorded atom names a rule in the original comparison.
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

end Mettapedia.Languages.Megalodon.ComparisonText.Recording
