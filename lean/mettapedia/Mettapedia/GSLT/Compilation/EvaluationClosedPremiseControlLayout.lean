module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseControlTable

/-! # Separation of the generated control sites -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable
open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationMachineLowering
open EvaluationMachineLowering.Administration (ControlShape possibleHead whole haltTransfer publishes operationalRow
  transfer transfer_step_iff haltRegister)
open EvaluationStructuralValues
open EvaluationStructuralValues.Physical (Port emitTransfer emitEntry emitResume emitResumes emitFrameRows
  frameInventory FrameDisjoint portIndices)
open Control.LocalStrategy (candidateAt)
open SourceInventory (ret_ne_eval frame_ne_halt)
open RecursiveGuestLowering.Isolation (disjointHead)
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable (activeSorts)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical (emitResumes_cons)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (reduce_ne_eval)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (reduce_ne_ret)
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation (emitRawRow)
open Mettapedia.GSLT.Compilation.ConstructorEquality.Wire (known)

protected abbrev native := NativeTable.layout
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable (native)
protected abbrev Entry := Σ g : GrammarRule, ConstructorPlan g
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable (Entry)

def FreshControlHeads (l : LanguageDef.Source) (plans : List Entry) : Prop :=
  ∀ s ∈ activeSorts l plans,
    native.eval s ∉ l.terms.map GrammarRule.label ∧ native.reduce s ∉ l.terms.map GrammarRule.label ∧
    native.ret s ∉ l.terms.map GrammarRule.label ∧ native.done_ s ∉ l.terms.map GrammarRule.label

theorem root_stage_ne_ret (g : GrammarRule) (ps : List (Port g)) (s : String) :
    terminalStage native g ps ≠ native.ret s := by
  cases ps with
  | nil => exact (ret_ne_eval native s g.category).symm
  | cons => exact reduce_ne_ret native g.category s

protected theorem entry_sort_active {l : LanguageDef.Source} {plans : List Entry} {e : Entry} (inside : e ∈ plans)
    (used : (!e.2.ports.isEmpty || e.2.terminal != .ordinary || l.rewrites.any (candidateAt e.1.label)) = true) :
    e.1.category ∈ activeSorts l plans := by
  apply List.mem_eraseDups.mpr
  apply List.mem_flatMap.mpr
  refine ⟨e,inside,?_⟩
  cases e with
  | mk g plan =>
    change g.category ∈ (if (!plan.ports.isEmpty || plan.terminal != .ordinary ||
      l.rewrites.any (candidateAt g.label)) then [g.category] else []) ++ plan.ports.map Port.sort
    rw [used]
    simp
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable (entry_sort_active)

private theorem port_sort_active {l : LanguageDef.Source} {plans : List Entry} {e : Entry} (inside : e ∈ plans)
    {q : Port e.1} (visited : q ∈ e.2.ports) : q.sort ∈ activeSorts l plans := by
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨e,inside,List.mem_append_right _ (List.mem_map_of_mem visited)⟩

private theorem hit_left {l : LanguageDef.Source} {source : Program l} {stage sort head : String} {r : RewriteRule}
    (hit : r ∈ emitRootHits source stage sort head) : ∃ xs k, r.left = .apply stage [.apply head xs,k] := by
  obtain ⟨a,chosen,rfl⟩ := List.mem_map.mp hit
  obtain ⟨h,xs,left⟩ := a.head
  have seen := (List.mem_filter.mp chosen).2
  obtain rfl : h = head := by simpa [candidateAt,left] using seen
  exact ⟨xs,.fvar (register a),by simp [emitHit,left]⟩

theorem terminal_left {l : LanguageDef.Source} {source : Program l} {g : GrammarRule} {plan : ConstructorPlan g} {r : RewriteRule}
    (inside : r ∈ terminalRows source g plan) : ∃ xs k,
      r.left = .apply (terminalStage native g plan.ports) [.apply g.label xs,k] := by
  cases choice : plan.terminal with
  | ordinary => exact hit_left (by simpa only [terminalRows,choice] using inside)
  | returns =>
    simp only [terminalRows,choice,List.mem_singleton] at inside
    subst r
    exact ⟨_,_,rfl⟩
  | guarded =>
    simp only [terminalRows,choice,emitGuardedBlock,List.mem_append,List.mem_singleton] at inside
    rcases inside with hits | rfl
    · exact hit_left hits
    · exact ⟨_,_,rfl⟩

theorem terminalRows_select {l : LanguageDef.Source} (source : Program l) (g : GrammarRule) (plan : ConstructorPlan g)
    (phase head : String) : (terminalRows source g plan).filter (fun r => (ControlShape.first phase head).admits r.left) =
      if terminalStage native g plan.ports == phase && g.label == head then terminalRows source g plan else [] := by
  have row (r) (seen : r ∈ terminalRows source g plan) : (ControlShape.first phase head).admits r.left =
      (terminalStage native g plan.ports == phase && g.label == head) := by
    obtain ⟨xs,k,left⟩ := terminal_left seen
    simp [left,ControlShape.admits,possibleHead]
  rw [List.filter_congr row]
  cases terminalStage native g plan.ports == phase && g.label == head <;> simp

private theorem raw_left {l : LanguageDef.Source} (source : SourceTyping.Checked l) {r : RewriteRule}
    (inside : r ∈ emitRawRows l) : ∃ h xs, r.left = .apply h xs ∧ h ∈ l.terms.map GrammarRule.label := by
  obtain ⟨⟨rule,i⟩,position,rfl⟩ := List.mem_map.mp inside
  obtain ⟨a,member,rfl⟩ := List.mem_map.mp (source.program.inventory.symm ▸ List.fst_mem_of_mem_zipIdx position)
  obtain ⟨h,xs,left⟩ := a.head
  have typed := source.sorted a member
  cases found : ConstructorEquality.Wire.signature l h with
  | none => simp [SourceTyping.sortedArm,left,found] at typed
  | some shape =>
    obtain ⟨s,fields⟩ := shape
    obtain ⟨g,declared,encoded⟩ := List.mem_filterMap.mp (List.mem_filter.mp (known found)).1
    obtain ⟨parameters,_,same⟩ := Option.bind_eq_some_iff.mp encoded
    have key : g.label = h := congrArg Prod.fst (Option.some.inj same)
    exact ⟨h,xs,left,key ▸ List.mem_map_of_mem declared⟩

private theorem raw_first {l : LanguageDef.Source} (source : SourceTyping.Checked l) {phase : String} (head : String)
    (fresh : phase ∉ l.terms.map GrammarRule.label) :
    (emitRawRows l).filter (fun r => (ControlShape.first phase head).admits r.left) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r inside
  obtain ⟨h,fields,left,declared⟩ := raw_left source inside
  have apart : h ≠ phase := fun eq => fresh (eq ▸ declared)
  cases fields with
  | nil => simp [left,ControlShape.admits]
  | cons a rest => cases rest with
    | nil => simp [left,ControlShape.admits]
    | cons b tail => cases tail <;> simp [left,ControlShape.admits,apart]

private theorem raw_second {l : LanguageDef.Source} (source : SourceTyping.Checked l) {phase : String} (frame : String)
    (fresh : phase ∉ l.terms.map GrammarRule.label) :
    (emitRawRows l).filter (fun r => (ControlShape.second phase frame).admits r.left) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r inside
  obtain ⟨h,fields,left,declared⟩ := raw_left source inside
  have apart : h ≠ phase := fun eq => fresh (eq ▸ declared)
  cases fields with
  | nil => simp [left,ControlShape.admits]
  | cons a rest => cases rest with
    | nil => simp [left,ControlShape.admits]
    | cons b tail => cases tail <;> simp [left,ControlShape.admits,apart]

private theorem resume_left {g : GrammarRule} (ps : List (Port g)) (start : Nat) {r : RewriteRule}
    (seen : r ∈ emitResumes native g start ps) :
    ∃ q ∈ ps, ∃ j args v, r.left = .apply (native.ret q.sort) [v,.apply (native.frame g.label j) args] := by
  induction ps generalizing start with
  | nil => cases seen
  | cons p rest ih =>
    rw [emitResumes_cons] at seen
    rcases List.mem_cons.mp seen with rfl | later
    · exact ⟨p,List.mem_cons_self,start,_,_,rfl⟩
    · obtain ⟨q,mem,j,args,v,left⟩ := ih (start+1) later
      exact ⟨q,List.mem_cons_of_mem _ mem,j,args,v,left⟩

private theorem frame_left {g : GrammarRule} {ps : List (Port g)} {r : RewriteRule}
    (seen : r ∈ emitFrameRows native g ps) :
    (ps ≠ [] ∧ ∃ xs k, r.left = .apply (native.eval g.category) [.apply g.label xs,k]) ∨
    (∃ q ∈ ps, ∃ j args v, r.left = .apply (native.ret q.sort) [v,.apply (native.frame g.label j) args]) := by
  cases ps with
  | nil => cases seen
  | cons p rest =>
    rcases List.mem_cons.mp seen with rfl | later
    · exact .inl ⟨List.cons_ne_nil _ _,_,_,rfl⟩
    · exact .inr (resume_left (p::rest) 0 later)

private theorem terminal_sort_active {l : LanguageDef.Source} {source : Program l} {plans : List Entry}
    {e : Entry} (inside : e ∈ plans) {r : RewriteRule} (hits : r ∈ terminalRows source e.1 e.2) :
    e.1.category ∈ activeSorts l plans := by
  apply entry_sort_active inside
  cases action : e.2.terminal with
  | returns => simp
  | guarded => simp
  | ordinary =>
    have actual : r ∈ emitRootHits source (terminalStage native e.1 e.2.ports) e.1.category e.1.label :=
      by simpa only [terminalRows,action] using hits
    obtain ⟨a,selected,_⟩ := List.mem_map.mp actual
    obtain ⟨arm,head⟩ := List.mem_filter.mp selected
    have declares : a.rule ∈ l.rewrites := source.inventory ▸ List.mem_map_of_mem arm
    simp [List.any_eq_true.mpr ⟨a.rule,declares,head⟩]

/-- Every generated control rule is insulated from the raw proof service by
fresh control heads. No premise about matching the emitted rows is needed. -/
theorem enclosing_isolated {l : LanguageDef.Source} (source : Program l) (plans : List Entry)
    (fresh : FreshControlHeads l plans) :
    (enclosingRows source plans).all (disjointHead (alphabet l)) = true := by
  apply List.all_eq_true.mpr
  intro r occurs
  simp only [enclosingRows,List.mem_append] at occurs
  rcases occurs with (here | here) | here
  · obtain ⟨e,inside,seen⟩ := List.mem_flatMap.mp here
    rcases frame_left seen with ⟨used,_,_,left⟩ | ⟨q,visited,_,_,_,left⟩
    · have active : e.1.category ∈ activeSorts l plans := entry_sort_active inside (by simp [used])
      exact control_head_isolated left (fresh _ active).1
    · exact control_head_isolated left (fresh _ (port_sort_active inside visited)).2.2.1
  · obtain ⟨s,active,rfl⟩ := List.mem_map.mp here
    exact control_head_isolated (r := emitHaltRow native s) rfl (fresh _ active).2.2.1
  · obtain ⟨e,inside,seen⟩ := List.mem_flatMap.mp here
    obtain ⟨xs,k,left⟩ := terminal_left seen
    obtain ⟨eval,reduce,_,_⟩ := fresh _ (terminal_sort_active inside seen)
    apply control_head_isolated left
    cases e.2.ports
    · exact eval
    · exact reduce

private theorem unique_plan {plans : List Entry} (unique : (plans.map (fun e => e.1.label)).Nodup)
    {a b : Entry} (inA : a ∈ plans) (inB : b ∈ plans) (same : a.1.label = b.1.label) : a = b :=
  List.inj_on_of_nodup_map unique inA inB same

private theorem frames_at_terminal {plans : List Entry} (unique : (plans.map (fun e => e.1.label)).Nodup)
    {e : Entry} (inside : e ∈ plans) :
    (frameRows plans).filter (fun r => (ControlShape.first (terminalStage native e.1 e.2.ports) e.1.label).admits r.left) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r here
  obtain ⟨other,member,frame⟩ := List.mem_flatMap.mp here
  rcases frame_left frame with ⟨active,xs,k,left⟩ | ⟨q,_,j,args,v,left⟩
  · by_cases eq : other.1.label = e.1.label
    · obtain rfl : other = e := unique_plan unique member inside eq
      simp [left,ControlShape.admits,terminalStage,active,Ne.symm (reduce_ne_eval native _ _)]
    · simp [left,ControlShape.admits,possibleHead,eq]
  · simp [left,ControlShape.admits,Ne.symm (root_stage_ne_ret e.1 e.2.ports q.sort)]

private theorem halts_at_terminal (sorts : List String) (g : GrammarRule) (ps : List (Port g)) :
    ((sorts.map (emitHaltRow native)).filter (fun r => (ControlShape.first (terminalStage native g ps) g.label).admits r.left)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r seen
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp seen
  simp [emitHaltRow,haltTransfer,controlRule,ControlShape.admits,Ne.symm (root_stage_ne_ret g ps s)]

private theorem terminal_inventory_at_terminal {l : LanguageDef.Source} (source : Program l) {plans : List Entry}
    (unique : (plans.map (fun e => e.1.label)).Nodup) {e : Entry} (inside : e ∈ plans) :
    (plans.flatMap (fun x => terminalRows source x.1 x.2)).filter (fun r =>
      (ControlShape.first (terminalStage native e.1 e.2.ports) e.1.label).admits r.left) = terminalRows source e.1 e.2 := by
  classical
  rw [List.filter_flatMap]
  refine (List.flatMap_congr (fun other mem => ?_)).trans
    (SourceInventory.flat_at e (fun x => terminalRows source x.1 x.2) plans unique.of_map inside)
  rw [terminalRows_select]
  by_cases equal : other = e
  · subst other
    simp
  · have apart : other.1.label ≠ e.1.label := fun eq => equal (unique_plan unique mem inside eq)
    simp [equal,apart]

theorem terminal_candidates {p : EvaluationLocalWords.Program} {mode : String} {plans : List Entry}
    (read : readPlans p mode = .ok plans) (source : SourceTyping.Checked p.presentation)
    (fresh : FreshControlHeads p.presentation plans) {e : Entry} (inside : e ∈ plans)
    (active : e.1.category ∈ activeSorts p.presentation plans) :
    ((emitRawRows p.presentation ++ enclosingRows source.program plans).filter (fun r =>
      (ControlShape.first (terminalStage native e.1 e.2.ports) e.1.label).admits r.left)) =
      terminalRows source.program e.1 e.2 := by
  have keys := (readPlans_declarations read).1
  have unique : (plans.map (fun e => e.1.label)).Nodup := by
    have labels := congrArg (List.map GrammarRule.label) keys
    simp only [List.map_map,Function.comp_def] at labels
    rw [labels]
    exact p.presentation.constructorLabels_nodup_of_validate_eq_nil p.source.1
  have phaseFresh : terminalStage native e.1 e.2.ports ∉ p.presentation.terms.map GrammarRule.label := by
    obtain ⟨eval,reduce,_,_⟩ := fresh _ active
    cases e.2.ports
    · exact eval
    · exact reduce
  simp only [enclosingRows,List.filter_append,raw_first source e.1.label phaseFresh,frames_at_terminal unique inside,
    halts_at_terminal,terminal_inventory_at_terminal source.program unique inside,List.nil_append]

private theorem disjoint_append {g : GrammarRule} {ps : List (Port g)} {before after_ : List RewriteRule}
    (first : FrameDisjoint native g ps before) (second : FrameDisjoint native g ps after_) :
    FrameDisjoint native g ps (before ++ after_) := by
  exact ⟨fun used => by rw [List.filter_append,first.entry used,second.entry used,List.nil_append],
    fun marked => by rw [List.filter_append,first.resume marked,second.resume marked,List.nil_append]⟩

private theorem halts_away_from_frames (sorts : List String) (g : GrammarRule) (ps : List (Port g)) :
    FrameDisjoint native g ps (sorts.map (emitHaltRow native)) := by
  constructor
  · intro _
    apply List.filter_eq_nil_iff.mpr
    intro r seen
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp seen
    simp [emitHaltRow,haltTransfer,controlRule,ControlShape.admits,ret_ne_eval]
  · intro j q _
    apply List.filter_eq_nil_iff.mpr
    intro r seen
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp seen
    simp [emitHaltRow,haltTransfer,controlRule,ControlShape.admits,possibleHead,Ne.symm (frame_ne_halt native g.label j s)]

private theorem terminals_away_from_frames {l : LanguageDef.Source} (source : Program l) {plans : List Entry}
    (unique : (plans.map (fun e => e.1.label)).Nodup) {e : Entry} (inside : e ∈ plans) :
    FrameDisjoint native e.1 e.2.ports (plans.flatMap (fun x => terminalRows source x.1 x.2)) := by
  constructor
  · intro visited
    apply List.filter_eq_nil_iff.mpr
    intro r occurs
    obtain ⟨other,member,rule⟩ := List.mem_flatMap.mp occurs
    obtain ⟨xs,k,left⟩ := terminal_left rule
    by_cases label : other.1.label = e.1.label
    · obtain rfl : other = e := unique_plan unique member inside label
      simp [left,ControlShape.admits,terminalStage,visited,reduce_ne_eval]
    · simp [left,ControlShape.admits,possibleHead,label]
  · intro j q _
    apply List.filter_eq_nil_iff.mpr
    intro r occurs
    obtain ⟨other,_,rule⟩ := List.mem_flatMap.mp occurs
    obtain ⟨xs,k,left⟩ := terminal_left rule
    simp [left,ControlShape.admits,root_stage_ne_ret]

def portsFor (p : EvaluationLocalWords.Program) (mode : String) (g : GrammarRule) : List (Port g) :=
  (Reference.Frames.readPorts p mode g).getD []

theorem authored_ports {p : EvaluationLocalWords.Program} {mode : String} {plans : List Entry}
    (read : readPlans p mode = .ok plans) {e : Entry} (inside : e ∈ plans) :
    Reference.Frames.readPorts p mode e.1 = some e.2.ports := by
  obtain ⟨_,_,values,_,_,meaning⟩ := readPlans_declarations read
  obtain ⟨q,plan,written,fields,mode_⟩ := readConstructor_iff.mp (meaning e inside).2
  exact written

theorem emitted_frames {p : EvaluationLocalWords.Program} {mode : String} {plans : List Entry}
    (read : readPlans p mode = .ok plans) : frameRows plans = frameInventory native p.presentation.terms (portsFor p mode) := by
  rw [frameRows,frameInventory,←(readPlans_declarations read).1,List.flatMap_map]
  apply List.flatMap_congr
  intro e inside
  simp [portsFor,authored_ports read inside]

theorem emitted_frame_checks {p : EvaluationLocalWords.Program} {mode : String} {plans : List Entry}
    (read : readPlans p mode = .ok plans) (source : SourceTyping.Checked p.presentation)
    (fresh : FreshControlHeads p.presentation plans) {e : Entry} (inside : e ∈ plans) {l : LanguageDef.Source}
    (rows : l.rewrites = emitRawRows p.presentation ++ enclosingRows source.program plans) :
    (e.2.ports ≠ [] → Physical.entry native l e.1 e.2.ports = true) ∧
      Physical.resumes native l e.1 0 e.2.ports = true := by
  have keys := (readPlans_declarations read).1
  have unique := p.presentation.constructorLabels_nodup_of_validate_eq_nil p.source.1
  have ordered : (plans.map (fun x => x.1.label)).Nodup := by
    have labels := congrArg (List.map GrammarRule.label) keys
    simp only [List.map_map,Function.comp_def] at labels
    exact labels.symm ▸ unique
  have declared : e.1 ∈ p.presentation.terms := keys ▸ List.mem_map_of_mem inside
  have ports_eq : portsFor p mode e.1 = e.2.ports := by simp [portsFor,authored_ports read inside]
  have before : FrameDisjoint native e.1 e.2.ports (emitRawRows p.presentation) := by
    constructor
    · intro visited
      have active : e.1.category ∈ activeSorts p.presentation plans := entry_sort_active inside (by simp [visited])
      exact raw_first source _ (fresh _ active).1
    · intro j q chosen
      have active : q.sort ∈ activeSorts p.presentation plans := port_sort_active inside (List.mem_iff_getElem?.mpr ⟨j,chosen⟩)
      exact raw_second source _ (fresh _ active).2.2.1
  have after_ := disjoint_append (halts_away_from_frames (activeSorts p.presentation plans) e.1 e.2.ports)
    (terminals_away_from_frames source.program ordered inside)
  have arrangement : l.rewrites = emitRawRows p.presentation ++ frameInventory native p.presentation.terms (portsFor p mode) ++
      ((activeSorts p.presentation plans).map (emitHaltRow native) ++ plans.flatMap (fun x => terminalRows source.program x.1 x.2)) := by
    simpa [enclosingRows,emitted_frames read,List.append_assoc] using rows
  have transfers := Physical.frameInventory_checks (portsFor p mode) unique declared arrangement
    (ports_eq.symm ▸ before) (ports_eq.symm ▸ after_)
  simpa only [ports_eq] using transfers

/-- The public halt frame selects its sole publishing row even in the
presence of the raw service and every other constructor's continuations. -/
theorem emitted_publication {l target : LanguageDef.Source} (source : SourceTyping.Checked l) {plans : List Entry}
    (fresh : FreshControlHeads l plans) {s : String} (active : s ∈ activeSorts l plans)
    (rows : target.rewrites = emitRawRows l ++ enclosingRows source.program plans) :
    publishes native target s = true := by
  let atHalt := fun r : RewriteRule => (ControlShape.second (native.ret s) (native.halt s)).admits r.left
  have noFrames : (frameRows plans).filter atHalt = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r inside
    obtain ⟨e,_,here⟩ := List.mem_flatMap.mp inside
    rcases frame_left here with ⟨_,_,_,left⟩ | ⟨q,j,_,_,_,left⟩
    · simp [atHalt,left,ControlShape.admits,Ne.symm (ret_ne_eval _ _ _)]
    · simp [atHalt,left,ControlShape.admits,possibleHead,frame_ne_halt]
  have noTerminals : (plans.flatMap (fun x => terminalRows source.program x.1 x.2)).filter atHalt = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r inside
    obtain ⟨e,_,here⟩ := List.mem_flatMap.mp inside
    obtain ⟨_,_,left⟩ := terminal_left here
    simp [atHalt,left,ControlShape.admits,root_stage_ne_ret]
  have selected : ((activeSorts l plans).map (emitHaltRow native)).filter atHalt = [emitHaltRow native s] := by
    rw [List.filter_map]
    have key (t : String) : atHalt (emitHaltRow native t) = (t == s) := by
      by_cases same : t = s
      · subst t
        simp [atHalt,emitHaltRow,haltTransfer,controlRule,ControlShape.admits,possibleHead]
      · have different : native.ret t ≠ native.ret s := fun equal =>
          same ((String.append_right_inj (native.stem ++ "Apply_")).mp equal)
        change ((native.ret t == native.ret s) && _) = (t == s)
        rw [beq_eq_false_iff_ne.mpr different,beq_eq_false_iff_ne.mpr same]
        rfl
    simp only [Function.comp_def,key]
    have ordered : (activeSorts l plans).Nodup := List.nodup_eraseDups _
    have chosen : List.Perm ((activeSorts l plans).filter (· == s)) [s] := by
      apply (List.perm_ext_iff_of_nodup (ordered.filter _) (by simp)).mpr
      intro t
      simp only [List.mem_filter,beq_iff_eq,List.mem_singleton]
      exact ⟨And.right,fun eq => ⟨eq.symm ▸ active,eq⟩⟩
    rw [chosen.eq_singleton]
    rfl
  have only : target.rewrites.filter atHalt = [emitHaltRow native s] := by
    rw [rows,enclosingRows,List.filter_append,List.filter_append,List.filter_append,raw_second source _ (fresh _ active).2.2.1,
      noFrames,selected,noTerminals]
    rfl
  have row : (ControlShape.second (native.ret s) (native.halt s)).select? target = some (emitHaltRow native s) := by
    unfold ControlShape.select?
    change (match target.rewrites.filter atHalt with
      | [r] => if r.premises.isEmpty then some r else none
      | _ => none) = _
    rw [only]
    rfl
  simp [publishes,row,emitHaltRow,haltTransfer,controlRule,operationalRow,haltRegister]

/-- A finished visit sequence with a value return offers just the
unchanged constructor under the return continuation. -/
theorem emitted_value_step {p : EvaluationLocalWords.Program} {mode : String} {plans : List Entry}
    (read : readPlans p mode = .ok plans) (source : SourceTyping.Checked p.presentation)
    (fresh : FreshControlHeads p.presentation plans) {e : Entry} (inside : e ∈ plans)
    (returns : e.2.terminal = .returns) {target : LanguageDef.Source}
    (rows : target.rewrites = emitRawRows p.presentation ++ enclosingRows source.program plans)
    (env : Engine.RelationEnv) (args : Fin e.1.params.length → Pattern) (k out : Pattern) :
    ReferenceStep.Step env target (.apply (terminalStage native e.1 e.2.ports) [.apply e.1.label (List.ofFn args),k]) out ↔
      out = .apply (native.ret e.1.category) [.apply e.1.label (List.ofFn args),k] := by
  let enter := whole (terminalStage native e.1 e.2.ports) e.1 native.forbidden
  let leave := whole (native.ret e.1.category) e.1 native.forbidden
  have active := entry_sort_active (l := p.presentation) inside (by simp [returns])
  have selected : target.rewrites.filter (fun r => enter.shape.admits r.left) =
      [emitTransfer native e.1 (e.1.label ++ "/cekVal") enter leave] := by
    rw [rows]
    change ((emitRawRows p.presentation ++ enclosingRows source.program plans).filter (fun r =>
      (ControlShape.first (terminalStage native e.1 e.2.ports) e.1.label).admits r.left)) =
      [emitValueRow native e.1 e.2.ports]
    rw [terminal_candidates read source fresh inside active]
    simp [terminalRows,returns]
  exact transfer_step_iff (Physical.emitTransfer_select _ selected) env args k out

private theorem control_tag_ne_done (n : Layout) (tag t s : String)
    (head : tag.toList.head? ≠ some 'D') (nonempty : tag.toList ≠ []) :
    n.stem ++ tag ++ t ≠ n.done_ s := by
  intro same
  have suffix : tag ++ t = "Done_" ++ s := (String.append_right_inj n.stem).mp
    (by simpa only [Layout.done_,String.append_assoc] using same)
  have first := congrArg (fun word : String => word.toList.head?) suffix
  simp only [String.toList_append] at first
  cases h : tag.toList with
  | nil => exact nonempty h
  | cons c cs => exact head (by simpa [h] using first)

/-- Published values have no outgoing firings in the generated table. -/
theorem emitted_finished {l target : LanguageDef.Source} (source : SourceTyping.Checked l) {plans : List Entry}
    (fresh : FreshControlHeads l plans) {s : String} (active : s ∈ activeSorts l plans)
    (rows : target.rewrites = emitRawRows l ++ enclosingRows source.program plans) :
    RootExecution.finishedChecked native target s = true := by
  have eval (t : String) : native.eval t ≠ native.done_ s :=
    control_tag_ne_done native "Eval_" t s (by decide) (by decide)
  have reduce (t : String) : native.reduce t ≠ native.done_ s :=
    control_tag_ne_done native "Reduce_" t s (by decide) (by decide)
  have ret (t : String) : native.ret t ≠ native.done_ s :=
    control_tag_ne_done native "Apply_" t s (by decide) (by decide)
  apply List.all_eq_true.mpr
  intro r occurs
  simp only [rows,enclosingRows,List.mem_append] at occurs
  rcases occurs with raw | ((frame | halt) | terminal)
  · obtain ⟨h,_,left,declared⟩ := raw_left source raw
    have apart : h ≠ native.done_ s := fun equal => (fresh _ active).2.2.2 (equal ▸ declared)
    simp [left,possibleHead,apart]
  · obtain ⟨_,_,seen⟩ := List.mem_flatMap.mp frame
    rcases frame_left seen with ⟨_,_,_,left⟩ | ⟨_,_,_,_,_,left⟩
    · simp [left,possibleHead,eval]
    · simp [left,possibleHead,ret]
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp halt
    simp [emitHaltRow,haltTransfer,controlRule,possibleHead,ret]
  · obtain ⟨e,_,seen⟩ := List.mem_flatMap.mp terminal
    obtain ⟨_,_,left⟩ := terminal_left seen
    simp only [left,possibleHead]
    cases e.2.ports <;> simp [terminalStage,eval,reduce]

end Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable
