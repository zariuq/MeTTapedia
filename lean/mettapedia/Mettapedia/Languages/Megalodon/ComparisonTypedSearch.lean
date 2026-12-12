module

public import Mettapedia.Languages.Megalodon.ComparisonRecordedElaboration

@[expose] public section

/-! # Searching only paths that lift into the original kernel

At each occurrence the evidence checker rematches the recorded rule, decodes
the entire next term in its two binder namespaces and checks the oriented
kernel firing. A refused alternative is discarded locally. The driver keeps
looking at other recorded alternatives within the same primitive budget.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.TypedSearch
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Payload (raw)
open EvaluationLocalWords.RawHelper (readObject readObject_iff)
open Mettapedia.GSLT.Control.FinitePathSearch (find Walk)
open Mettapedia.Logic.TierZero.ComputedConversion (DirectedFiring checkedChain)
open TermDecoder (Vocabulary coversTerm)
open RecordedPaths (Move equations movesFrom readMove)
open RuleModuleBindings (Tm)
open RuleModuleLazyConv (TermTrie erase)
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open PlainConversion (defsOfTermTrie)
open ConversionEvidence (megalodonComp fireAt)

structure Hop where
  occurrence : Move
  use_ : Explanation.Use
  target : Tm

def Hop.edge (tt : TermTrie) (h : Hop) : DirectedFiring (megalodonComp (defsOfTermTrie tt)) :=
  if h.use_.backwards then .backward h.use_.event.rule h.use_.position (erase h.target)
  else .forward h.use_.event.rule h.use_.position (erase h.target)

/-- The transformation selected by the source kernel in the stated direction. -/
def Fires (tt : TermTrie) (u : Explanation.Use) (a b : Tm) : Prop :=
  let fire := fireAt (defsOfTermTrie tt) u.event.rule u.position
  if u.backwards then fire (erase b) = some (erase a) else fire (erase a) = some (erase b)

instance (tt u a b) : Decidable (Fires tt u a b) := by unfold Fires; dsimp only; split <;> infer_instance

/-- The object relation used to specify one search step. It mentions the
actual occurrence, original definition environment and source indices. -/
def Permitted (s : Spelling) (tt : TermTrie) (w : Places) (v : Vocabulary) (rows : List Atom)
    (a : Tm) (h : Hop) (b : Tm) : Prop :=
  h.target = b ∧ h.occurrence.record ∈ rows ∧ h.occurrence.ends = some (raw (w.write s a),raw (w.write s b)) ∧
  readMove rows h.occurrence = some h.use_ ∧ coversTerm v v.bound b ∧ Fires tt h.use_ a b

def checkHop (s : Spelling) (tt : TermTrie) (w : Places) (v : Vocabulary) (rows : List Atom)
    (a : Tm) (m : Move) (target : Atom) : Option (Hop × Tm) := do
  let u ← readMove rows m
  let p ← readObject target
  let b ← TermDecoder.read s w v p
  guard (Fires tt u a b)
  return (⟨m,u,b⟩,b)

def menu (s : Spelling) (tt : TermTrie) (w : Places) (v : Vocabulary) (rows records : List Atom) (a : Tm) :=
  (movesFrom records (raw (w.write s a))).filterMap fun (m,wire) => checkHop s tt w v rows a m wire

private theorem checkHop_iff {s tt w v rows a m wire h b} : checkHop s tt w v rows a m wire = some (h,b) ↔
    ∃ u, h = ⟨m,u,b⟩ ∧ readMove rows m = some u ∧ wire = raw (w.write s b) ∧ coversTerm v v.bound b ∧ Fires tt u a b := by
  constructor
  · intro hit
    obtain ⟨u,named,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨p,encoded,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨t,parsed,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨shape,covered⟩ := TermDecoder.read_iff.mp parsed
    by_cases valid : Fires tt u a t
    · simp [valid] at more
      obtain ⟨rfl,rfl⟩ := more
      exact ⟨u,rfl,named,shape ▸ (readObject_iff ..).mp encoded,covered,valid⟩
    · simp [valid] at more
  · rintro ⟨u,rfl,named,rfl,covered,valid⟩
    simp [checkHop,named,(readObject_iff ..).mpr rfl,TermDecoder.read_written s w v b covered,valid]

private theorem menu_iff {s tt w v rows a h b} :
    (h,b) ∈ menu s tt w v rows (equations rows) a ↔ Permitted s tt w v rows a h b := by
  constructor
  · intro member
    obtain ⟨⟨m,wire⟩,candidate,admitted⟩ := List.mem_filterMap.mp member
    obtain ⟨u,rfl,named,rfl,covered,valid⟩ := checkHop_iff.mp admitted
    obtain ⟨stored,move_⟩ := RecordedPaths.movesFrom_iff.mp candidate
    exact ⟨rfl,(List.mem_filter.mp stored).1,move_,named,covered,valid⟩
  · rintro ⟨rfl,stored,move_,parsed,covered,valid⟩
    have printed : (RecordedMeaning.sides h.occurrence.record).isSome := by
      cases eq : RecordedMeaning.sides h.occurrence.record with
      | none => simp [Move.ends,eq] at move_
      | some ab => rfl
    apply List.mem_filterMap.mpr
    exact ⟨(h.occurrence,raw (w.write s h.target)),RecordedPaths.movesFrom_iff.mpr ⟨List.mem_filter.mpr ⟨stored,printed⟩,move_⟩,
      checkHop_iff.mpr ⟨h.use_,by cases h; rfl,parsed,rfl,covered,valid⟩⟩

/-- A source trace of exactly the supplied, permitted hops. -/
inductive Lifts (s : Spelling) (tt : TermTrie) (w : Places) (v : Vocabulary) (rows : List Atom) : Tm → List Hop → Tm → Prop
  | nil (x) : Lifts s tt w v rows x [] x
  | cons {x h y z hs} : Permitted s tt w v rows x h y → Lifts s tt w v rows y hs z → Lifts s tt w v rows x (h :: hs) z

private theorem walk_iff {s tt w v rows a hs b} :
    Walk (menu s tt w v rows (equations rows)) a hs b ↔ Lifts s tt w v rows a hs b := by
  constructor <;> intro path
  · induction path with | nil => exact .nil _ | cons step _ ih => exact .cons (menu_iff.mp step) ih
  · induction path with | nil => exact .nil _ | cons step _ ih => exact .cons (menu_iff.mpr step) ih

theorem Lifts.linked {s tt w v rows a hs b} (path : Lifts s tt w v rows a hs b) :
    DirectedFiring.Linked (megalodonComp (defsOfTermTrie tt)) (erase a) (hs.map (Hop.edge tt)) (erase b) := by
  induction path with
  | nil => exact .nil _
  | @cons x h y z es step _ ih =>
    obtain ⟨rfl,_,_,_,_,valid⟩ := step
    cases flag : h.use_.backwards
    · simp [Hop.edge,flag]; exact .forward (by simpa [Fires,flag] using valid) ih
    · simp [Hop.edge,flag]; exact .backward (by simpa [Fires,flag] using valid) ih

-- Check a proposed occurrence at its named position before examining other
-- positions. The ordinary menu remains the specification of admission.
def choose (s : Spelling) (tt : TermTrie) (w : Places) (v : Vocabulary) (rows records : List Atom)
    (a : Tm) (hint : Explanation.Use) : Option (Hop × Tm) :=
  (movesFrom records (raw (w.write s a))).findSome? fun (m,wire) => do
    guard (m.backwards == hint.backwards && RecordedPaths.position m.context == hint.position)
    let (hop,b) ← checkHop s tt w v rows a m wire
    guard (hop.use_ == hint)
    return (hop,b)

private theorem chosen_mem {s tt w v rows records a hint h b}
    (ok : choose s tt w v rows records a hint = some (h,b)) : (h,b) ∈ menu s tt w v rows records a := by
  obtain ⟨⟨m,wire⟩,inside,tried⟩ := List.exists_of_findSome?_eq_some ok
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp tried
  obtain ⟨⟨hop,y⟩,admitted,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp more
  cases same
  exact List.mem_filterMap.mpr ⟨(m,wire),inside,admitted⟩

/-- A checked article for an external positive result. The allowance counts
primitive uses, independently of the machine's paid-inspection limit. -/
def withProposal (hints : List Explanation.Use) (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (rows : List Atom) (limit : Nat) :
    Option (Recording.Receipt tt) := do
  let v := TermDecoder.vocabulary tt a b
  let records := equations rows
  let hops ← Mettapedia.GSLT.Control.FinitePathSearch.guided (menu s tt w v rows records)
    (choose s tt w v rows records) hints b limit a
  let edges := hops.map (Hop.edge tt)
  let article ← checkedChain (C := megalodonComp (defsOfTermTrie tt)) (erase a) (erase b) edges
  return ⟨hops.map (·.use_),edges,article⟩

/-- Both directions of the budget contract. The witness is a path of
locally justified source firings. Its specified edges reach the kernel unchanged. -/
theorem withProposal_iff {hints s tt w a b rows limit} : (withProposal hints s tt w a b rows limit).isSome ↔
    ∃ hs : List Hop, hs.length ≤ limit ∧ Lifts s tt w (TermDecoder.vocabulary tt a b) rows a hs b := by
  constructor
  · intro ok
    obtain ⟨receipt,ok⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨hops,path,_⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨size,walk⟩ := Mettapedia.GSLT.Control.FinitePathSearch.guided_found (fun _ _ _ _ ok => chosen_mem ok) path
    exact ⟨hops,size,walk_iff.mp walk⟩
  · rintro ⟨hs,bound,lifts⟩
    have present := Mettapedia.GSLT.Control.FinitePathSearch.guided_complete (choose s tt w (TermDecoder.vocabulary tt a b) rows (equations rows)) hints (walk_iff.mpr lifts) bound
    obtain ⟨hops,chosen⟩ := Option.isSome_iff_exists.mp present
    have actual := walk_iff.mp (Mettapedia.GSLT.Control.FinitePathSearch.guided_found (fun _ _ _ _ ok => chosen_mem ok) chosen).2
    obtain ⟨article,checked,_⟩ := actual.linked.article
    simp [withProposal,chosen,checked]

def propose (rows : List Atom) (a b : Pattern) :=
  ((Recording.events rows).bind (fun es => Explanation.derive es a b)).getD []

def fromRows (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (rows : List Atom) (limit : Nat) :=
  withProposal (propose rows (w.write s a) (w.write s b)) s tt w a b rows limit

theorem fromRows_iff {s tt w a b rows limit} : (fromRows s tt w a b rows limit).isSome ↔
    ∃ hs : List Hop, hs.length ≤ limit ∧ Lifts s tt w (TermDecoder.vocabulary tt a b) rows a hs b := withProposal_iff

/-- The caller supplies the original exported question and native report.
The extra allowance measures proof search over that report. -/
def reconstructAt (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (script : String)
    (report : EvaluationLocalWords.FiniteRounds.Meter) (primitiveBudget : Nat) : Option (Recording.Receipt tt) := do
  let _ ← Recording.read (asked s tt w a b) script
  guard (Query.readout report == .answer true)
  let rows ← report.outcome
  fromRows s tt w a b rows primitiveBudget

theorem reconstructAt_iff {s tt w a b script report budget} : (reconstructAt s tt w a b script report budget).isSome ↔
    ∃ q rows hs, Recording.read (asked s tt w a b) script = some q ∧ Query.readout report = .answer true ∧
      report.outcome = some rows ∧ hs.length ≤ budget ∧ Lifts s tt w (TermDecoder.vocabulary tt a b) rows a hs b := by
  cases parsed : Recording.read (asked s tt w a b) script with
  | none => simp [reconstructAt,parsed]
  | some q =>
    by_cases yes_ : Query.readout report = .answer true
    · cases seen : report.outcome <;> simp [reconstructAt,parsed,yes_,seen,fromRows_iff]
    · simp [reconstructAt,parsed,yes_]

theorem proposal_emitted {hints s tt w a b rows budget receipt} (got : withProposal hints s tt w a b rows budget = some receipt) :
    ∃ hs, hs.length ≤ budget ∧ Lifts s tt w (TermDecoder.vocabulary tt a b) rows a hs b ∧
      receipt.edges = hs.map (Hop.edge tt) ∧ receipt.uses = hs.map (·.use_) ∧
      checkedChain (C := megalodonComp (defsOfTermTrie tt)) (erase a) (erase b) receipt.edges = some receipt.article := by
  obtain ⟨hs,found,more⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨article,checked,exact_⟩ := Option.bind_eq_some_iff.mp more
  cases exact_
  obtain ⟨size,walk⟩ := Mettapedia.GSLT.Control.FinitePathSearch.guided_found (fun _ _ _ _ h => chosen_mem h) found
  exact ⟨hs,size,walk_iff.mp walk,rfl,rfl,checked⟩

/-- Even an arbitrary untrusted report cannot fabricate a theorem under the
original definitions. Each returned receipt contains exactly the kernel
edges selected by the source search. -/
theorem emitted {s tt w a b script report budget receipt} (got : reconstructAt s tt w a b script report budget = some receipt) :
    ∃ q rows hs, Recording.read (asked s tt w a b) script = some q ∧ report.outcome = some rows ∧
      hs.length ≤ budget ∧ Lifts s tt w (TermDecoder.vocabulary tt a b) rows a hs b ∧
      receipt.edges = hs.map (Hop.edge tt) ∧ receipt.uses = hs.map (·.use_) ∧
      checkedChain (C := megalodonComp (defsOfTermTrie tt)) (erase a) (erase b) receipt.edges = some receipt.article := by
  obtain ⟨q,parsed,more⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨rows,arrived,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨hs,parts⟩ := proposal_emitted more
  exact ⟨q,rows,hs,parsed,arrived,parts⟩

/-- A zero in term position immediately beneath a type binder cannot name
a term variable, regardless of the choices of the two outer placements. -/
private theorem type_scope (s : Spelling) (w : Places) (t : Tm) :
    AuthoredTerms.termOf s (AuthoredTerms.past w.terms) (AuthoredTerms.under w.types) t ≠ .bvar 0 := by
  cases t <;> simp [AuthoredTerms.termOf,AuthoredTerms.past]

private theorem misplaced_argument (s : Spelling) (w : Places) (t : Tm) (f : Pattern) :
    AuthoredTerms.termOf s (AuthoredTerms.past w.terms) (AuthoredTerms.under w.types) t ≠ .apply "App" [f,.bvar 0] := by
  cases t <;> simp [AuthoredTerms.termOf,type_scope]

private theorem misplaced_quantifier (s : Spelling) (w : Places) (t : Tm) (f : Pattern) :
    w.write s t ≠ .apply "TypeAll" [.lambda none (.apply "App" [f,.bvar 0])] := by
  cases t <;> simp [Places.write,AuthoredTerms.termOf,misplaced_argument]

/-- An equation recorded with an unused argument at term index zero can
be reversed at a sibling type-only binder on the wire. The resulting
intermediate is outside the domain of every source dictionary. -/
theorem misplaced_refused (s : Spelling) (w : Places) (v : Vocabulary) (left fn : Pattern) :
    TermDecoder.read s w v (.apply "Imp" [left,.apply "TypeAll" [.lambda none (.apply "App" [fn,.bvar 0])]]) = none := by
  cases h : TermDecoder.read s w v _ with
  | none => rfl
  | some t =>
    have impossible := TermDecoder.read_sound h
    cases t <;> simp [Places.write,AuthoredTerms.termOf,misplaced_quantifier] at impossible

end Mettapedia.Languages.Megalodon.ComparisonText.TypedSearch
