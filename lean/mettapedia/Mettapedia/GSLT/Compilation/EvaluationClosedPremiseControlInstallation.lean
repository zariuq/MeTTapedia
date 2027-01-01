module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseControlLayout

/-! # The authored guard links select generated terminal blocks -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable
open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationMachineLowering
open EvaluationStructuralValues
open EvaluationStructuralValues.Physical (Port portIndices)
open ConstructorEquality.Wire (signature ordinarySort)
open Control.LocalStrategy (Item candidateAt sequence sequence_iff)
open Reference.Frames (wordAt Plan authored_site readPorts readPorts_numeric)
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable (Entry native entry_sort_active)
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable (activeSorts)
open Mettapedia.GSLT.Compilation.ConstructorEquality.Wire (known)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (declaration_inj)
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation (emitRawRow rawNames)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical (emitResumes_cons)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (compile_again)

def headerOf (e : Entry) : Physical.Header := ⟨e.1.label,e.1.category,e.2.fieldSorts.length⟩

private theorem authored_header_decl {p : EvaluationLocalWords.Program} {mode : String} {plans : List Entry}
    (read : readPlans p mode = .ok plans) {e : Entry} (inside : e ∈ plans) :
    (e.1.label,e.1.category,e.2.fieldSorts) ∈ ConstructorEquality.Wire.declarations p.presentation := by
  obtain ⟨keys,_,_,_,_,meaning⟩ := readPlans_declarations read
  obtain ⟨_,_,_,fields,_⟩ := readConstructor_iff.mp (meaning e inside).2
  refine List.mem_filterMap.mpr ⟨e.1,keys ▸ List.mem_map_of_mem inside,?_⟩
  simp [fields]

theorem authored_header {p : EvaluationLocalWords.Program} {mode : String} {plans : List Entry}
    (read : readPlans p mode = .ok plans) {e : Entry} (inside : e ∈ plans) :
    headerOf e ∈ Physical.headers p.presentation ∧
      signature p.presentation e.1.label = some (e.1.category,e.2.fieldSorts) := by
  have declared := authored_header_decl read inside
  have member : headerOf e ∈ Physical.headers p.presentation := List.mem_map_of_mem declared
  have names := p.presentation.constructorLabels_nodup_of_validate_eq_nil p.source.1
  obtain ⟨fs,actual,_⟩ := Wire.header_signature names member
  have chosen := (List.mem_filter.mp (known actual)).1
  have same := declaration_inj names chosen declared rfl
  have ctx : fs = e.2.fieldSorts := congrArg (fun x => x.2.2) same
  exact ⟨member,ctx ▸ actual⟩

private theorem headers_covered {p : EvaluationLocalWords.Program} {mode : String} {plans : List Entry}
    (read : readPlans p mode = .ok plans) {h : Physical.Header} (inside : h ∈ Physical.headers p.presentation) :
    ∃ e ∈ plans, headerOf e = h := by
  obtain ⟨row,declared,rfl⟩ := List.mem_map.mp inside
  obtain ⟨g,member,code⟩ := List.mem_filterMap.mp declared
  obtain ⟨fs,readFields,same⟩ := Option.bind_eq_some_iff.mp code
  obtain rfl : (g.label,g.category,fs) = row := Option.some.inj same
  obtain ⟨keys,_,_,_,_,meaning⟩ := readPlans_declarations read
  obtain ⟨e,hasPlan,key⟩ := List.mem_map.mp (keys.symm ▸ member)
  subst g
  obtain ⟨_,_,_,fields,_⟩ := readConstructor_iff.mp (meaning e hasPlan).2
  obtain rfl : fs = e.2.fieldSorts := Option.some.inj (readFields.symm.trans fields)
  exact ⟨e,hasPlan,rfl⟩

private theorem source_root_word {p : EvaluationLocalWords.Program} {mode head : String}
    {s : NativeRootFallback.Site p mode head} (read : NativeRootFallback.site p mode head = .ok s) :
    Item.root ∈ wordAt p mode head := by
  unfold NativeRootFallback.site at read
  simp only [Option.attach_eq_some _ ⟨s.strategy,s.selected⟩,Option.attach_eq_some _ ⟨s.code,s.values⟩,
    Option.attach_eq_some _ ⟨s.required,s.declared⟩] at read
  cases word : s.strategy.rows.lookup head with
  | none => simp [word,throw] at read
  | some items =>
    cases seq : sequence mode head items with
    | error msg => simp [word,seq,bind,Except.bind] at read
    | ok fields =>
      have sequential := (sequence_iff mode head items fields).mp seq
      have endRoot : Item.root ∈ items := by
        clear read word seq
        induction sequential with
        | root => exact List.mem_cons_self
        | field _ ih => exact List.mem_cons_of_mem _ ih
      simpa [wordAt,EvaluationLocalWords.Program.interface,EvaluationLocalWords.Program.strategies,EvaluationLocalWords.Strategies.interface,
        EvaluationLocalWords.Strategies.word,s.selected,word] using endRoot

theorem guarded_plan_site {p : EvaluationLocalWords.Program} {mode : String} {plans : List Entry}
    (read : readPlans p mode = .ok plans) {e : Entry} (inside : e ∈ plans) (guarded : e.2.terminal = .guarded) :
    ∃ s, NativeRootFallback.site p mode e.1.label = .ok s ∧ s.constructor = e.1 ∧
      s.fields = portIndices e.2.ports := by
  obtain ⟨keys,r,values,selected,hasValues,meaning⟩ := readPlans_declarations read
  obtain ⟨resolved,readHead⟩ := meaning e inside
  obtain ⟨plan,_,ports,_,kind⟩ := readConstructor_iff.mp readHead
  cases marked : values.fields e.1.label with
  | none => simp [TerminalMeaning,marked,guarded] at kind
  | some required =>
    have ⟨order,root,_⟩ : (portIndices e.2.ports).Perm required ∧ plan.ending = [.root] ∧
        (p.presentation.rewrites.filter (candidateAt e.1.label)).any (fun r => !r.premises.isEmpty) = true := by
      simpa only [TerminalMeaning,marked,guarded] using kind
    obtain ⟨word,found⟩ := Option.isSome_iff_exists.mp resolved
    have original : r.rows.lookup e.1.label = some (wordAt p mode e.1.label) := by
      simp [wordAt,EvaluationLocalWords.Program.interface,EvaluationLocalWords.Program.strategies,EvaluationLocalWords.Strategies.interface,
        EvaluationLocalWords.Strategies.word,selected,found]
    exact authored_site (keys ▸ List.mem_map_of_mem inside) plan root selected original hasValues marked ports order

private theorem plan_at_link_is_guarded {p : EvaluationLocalWords.Program} {mode : String} {plans : List Entry}
    (read : readPlans p mode = .ok plans) {e : Entry} (inside : e ∈ plans)
    {s : NativeRootFallback.Site p mode e.1.label} (site : NativeRootFallback.site p mode e.1.label = .ok s)
    (requests : p.presentation.rewrites.any (fun r => candidateAt e.1.label r && !r.premises.isEmpty) = true) :
    e.2.terminal = .guarded := by
  obtain ⟨_,d,values,selected,hasValues,meaning⟩ := readPlans_declarations read
  obtain ⟨plan,_,_,_,kind⟩ := readConstructor_iff.mp (meaning e inside).2
  have root : plan.ending = [.root] := by
    rcases plan.terminal with empty | root
    · have mentioned := source_root_word site
      rw [plan.authored,empty,List.append_nil] at mentioned
      obtain ⟨f,_,clash⟩ := List.mem_map.mp mentioned
      contradiction
    · exact root
  have strategy_eq : d = s.strategy := Option.some.inj (selected.symm.trans s.selected)
  have values_eq : values = s.code := Option.some.inj ((strategy_eq ▸ hasValues).symm.trans s.values)
  have nonempty : p.presentation.rewrites.filter (candidateAt e.1.label) ≠ [] := by
    obtain ⟨r,member,marked⟩ := List.any_eq_true.mp requests
    have found := List.mem_filter.mpr ⟨member,(Bool.and_eq_true_iff.mp marked).1⟩
    intro empty
    rw [empty] at found
    cases found
  rw [values_eq] at kind
  cases branch : e.2.terminal <;> simp [TerminalMeaning,s.declared,branch,root,nonempty] at kind ⊢

theorem linked_plan {p : EvaluationLocalWords.Program} {mode : String} {plans : List Entry}
    (read : readPlans p mode = .ok plans) {h : Physical.Header} (linked : h ∈ Wire.linkedHeaders p mode) :
    ∃ e ∈ plans, headerOf e = h ∧ e.2.terminal = .guarded := by
  obtain ⟨declared,tests⟩ := List.mem_filter.mp linked
  obtain ⟨e,inside,rfl⟩ := headers_covered read declared
  obtain ⟨hasSite,requests⟩ := Bool.and_eq_true_iff.mp tests
  change (NativeRootFallback.site p mode e.1.label).isOk = true at hasSite
  change p.presentation.rewrites.any (fun r => candidateAt e.1.label r && !r.premises.isEmpty) = true at requests
  cases site : NativeRootFallback.site p mode e.1.label with
  | error msg => simp [site,Except.isOk,Except.toBool] at hasSite
  | ok s => exact ⟨e,inside,rfl,plan_at_link_is_guarded read inside site requests⟩

theorem guarded_plan_linked {p : EvaluationLocalWords.Program} {mode : String} {plans : List Entry}
    (read : readPlans p mode = .ok plans) {e : Entry} (inside : e ∈ plans) (guarded : e.2.terminal = .guarded) :
    headerOf e ∈ Wire.linkedHeaders p mode := by
  obtain ⟨s,site,_,_⟩ := guarded_plan_site read inside guarded
  obtain ⟨_,_,values,_,_,meaning⟩ := readPlans_declarations read
  obtain ⟨plan,_,_,_,kind⟩ := readConstructor_iff.mp (meaning e inside).2
  have premise : p.presentation.rewrites.any (fun r => candidateAt e.1.label r && !r.premises.isEmpty) = true := by
    cases mark : values.fields e.1.label with
    | none => simp [TerminalMeaning,mark,guarded] at kind
    | some fs =>
      simp only [TerminalMeaning,mark,guarded] at kind
      obtain ⟨r,member,used⟩ := List.any_eq_true.mp kind.2.2
      obtain ⟨included,hit⟩ := List.mem_filter.mp member
      exact List.any_eq_true.mpr ⟨r,included,Bool.and_eq_true_iff.mpr ⟨hit,used⟩⟩
  exact List.mem_filter.mpr ⟨(authored_header read inside).1,by simp [headerOf,site,Except.isOk,Except.toBool,premise]⟩

theorem emitted_root_checks {p : EvaluationLocalWords.Program} {mode : String} {plans : List Entry}
    (read : readPlans p mode = .ok plans) (source : SourceTyping.Checked p.presentation)
    (fresh : FreshControlHeads p.presentation plans) {packet : Wire.Packet}
    (rows : packet.table.rows = emitRawRows p.presentation ++ enclosingRows source.program plans)
    {h : Physical.Header} (linked : h ∈ Wire.linkedHeaders p mode) : rootRows p mode packet h = true := by
  obtain ⟨e,inside,rfl,guarded⟩ := linked_plan read linked
  obtain ⟨s,site,owner,visits⟩ := guarded_plan_site read inside guarded
  have stage_eq : s.stage = terminalStage native e.1 e.2.ports := by
    simp [NativeRootFallback.Site.stage,owner,visits,terminalStage,portIndices]
  have active : e.1.category ∈ activeSorts p.presentation plans := entry_sort_active inside (by simp [guarded])
  have frame_check := emitted_frame_checks read source fresh inside (l := combined p.presentation packet) rows
  have frames : s.frames (combined p.presentation packet) = true := by
    have numerical := readPorts_numeric (authored_ports read inside)
    unfold NativeRootFallback.Site.frames
    rw [owner,visits,numerical]
    by_cases empty : e.2.ports = []
    · simp [portIndices,empty]
    · simp [portIndices,empty,frame_check.1 empty,frame_check.2]
  have category : s.constructor.category = (headerOf e).sort := congrArg GrammarRule.category owner
  apply rootRows_of_selected source.program (headerOf e) s site e.2.fieldSorts (authored_header read inside).2 rfl category frames
  simp only [headerOf]
  rw [rows,stage_eq]
  simpa only [terminalRows,guarded] using terminal_candidates read source fresh inside active

protected def resumeNames (head : String) (index : Nat) : Nat → List String
  | 0 => []
  | visits + 1 => (head ++ (if visits = 0 then "/cekFinish" else "/cekStep") ++ toString index) ::
      ControlTable.resumeNames head (index + 1) visits

open ControlTable (resumeNames)

protected def frameNames (e : Entry) : List String :=
  if e.2.ports.isEmpty then [] else (e.1.label ++ "/cekFocus") :: resumeNames e.1.label 0 e.2.ports.length

protected def terminalNames (l : LanguageDef.Source) (e : Entry) : List String :=
  let rules := (l.rewrites.filter (candidateAt e.1.label)).map RewriteRule.name
  match e.2.terminal with
  | .ordinary => rules
  | .returns => [e.1.label ++ "/cekVal"]
  | .guarded => rules ++ [Wire.missName e.1.label]

open ControlTable (frameNames terminalNames)

/-- The source name inventory depends on rule ordinals, constructor words
and visible source labels. It can be checked without generating clauses. -/
def plannedNames (l : LanguageDef.Source) (plans : List Entry) : List String :=
  (rawNames l).map (GeneratedVariableNames.choose (l.rewrites.map RewriteRule.name) (rawNames l)) ++
  plans.flatMap frameNames ++ (activeSorts l plans).map (· ++ "/cekHalt") ++
  plans.flatMap (terminalNames l)

private theorem emitted_resume_names (g : GrammarRule) (ps : List (Port g)) (j : Nat) :
    (Physical.emitResumes native g j ps).map RewriteRule.name = resumeNames g.label j ps.length := by
  induction ps generalizing j with
  | nil => rfl
  | cons p rest ih =>
    rw [emitResumes_cons,List.map_cons,ih]
    simp [Physical.emitResume,Physical.emitTransfer,controlRule,resumeNames]

private theorem emitted_frame_names (e : Entry) :
    (Physical.emitFrameRows native e.1 e.2.ports).map RewriteRule.name = frameNames e := by
  unfold frameNames
  cases e.2.ports with
  | nil => rfl
  | cons p rest =>
    simp [Physical.emitFrameRows,Physical.emitEntry,Physical.emitTransfer,controlRule,emitted_resume_names]

private theorem emitted_terminal_names {l : LanguageDef.Source} (source : Program l) (e : Entry) :
    (terminalRows source e.1 e.2).map RewriteRule.name = terminalNames l e := by
  have hitNames : ∀ stage, (emitRootHits source stage e.1.category e.1.label).map RewriteRule.name =
      (l.rewrites.filter (candidateAt e.1.label)).map RewriteRule.name := by
    intro stage
    rw [←source.inventory,List.filter_map]
    simp only [emitRootHits,List.map_map,Function.comp_def,emitHit]
  cases h : e.2.terminal <;>
    simp [terminalRows,terminalNames,h,hitNames,emitGuardedBlock,guardRow,emitValueRow,Physical.emitTransfer,controlRule]

theorem emitted_names {l : LanguageDef.Source} (source : Program l) (plans : List Entry) :
    ((emitRawRows l ++ enclosingRows source plans).map RewriteRule.name) = plannedNames l plans := by
  have ordinals : (l.rewrites.zipIdx.map (fun entry => "CekGuest/" ++ toString entry.2)) = rawNames l := by
    rw [rawNames,ConstructorEquality.numbered,List.range_eq_range',←List.zipIdx_map_snd 0 l.rewrites,List.map_map]
    rfl
  have raw : (emitRawRows l).map RewriteRule.name =
      (rawNames l).map (GeneratedVariableNames.choose (l.rewrites.map RewriteRule.name) (rawNames l)) := by
    let choose := GeneratedVariableNames.choose (l.rewrites.map RewriteRule.name) (rawNames l)
    calc
      _ = (l.rewrites.zipIdx.map (fun entry => "CekGuest/" ++ toString entry.2)).map choose := by
        simp only [emitRawRows,emitRawRow,List.map_map,Function.comp_def,choose]
      _ = _ := congrArg (List.map choose) ordinals
  simp only [enclosingRows,frameRows,plannedNames,List.map_append,List.map_flatMap,List.map_map,Function.comp_def]
  rw [raw]
  have frames := List.flatMap_congr (l := plans) (fun e _ => emitted_frame_names e)
  have terminals := List.flatMap_congr (l := plans) (fun e _ => emitted_terminal_names source e)
  simp [frames,terminals,emitHaltRow,EvaluationMachineLowering.Administration.haltTransfer,controlRule,List.append_assoc]

/-- A source with a sorted arm for every original rule in order passes the
source reader. These arm laws are independent of target emission. -/
theorem source_check_complete {l : LanguageDef.Source} (source : SourceTyping.Checked l) :
    SourceTyping.check l = .ok source := by
  obtain ⟨program,sorted⟩ := source
  have accepted : program.arms.find? (fun a => !SourceTyping.sortedArm l a) = none :=
    List.find?_eq_none.mpr (fun rule member => by simp [sorted rule member])
  simp only [SourceTyping.check,compile_again program,bind,Except.bind,pure,Except.pure]
  split
  · rename_i arm found
    rw [accepted] at found
    contradiction
  · rfl

/-- For a sorted source with ordinary fields, terminal value guards and
fresh names, source emission produces a packet accepted by the independent
installation checker. The checker receives just the result of emission. -/
theorem emitted_packet_installs {p : EvaluationLocalWords.Program} {mode theory : String}
    (source : SourceTyping.Checked p.presentation)
    {plans : List Entry} (read : readPlans p mode = .ok plans)
    (fresh : FreshControlHeads p.presentation plans)
    (usesService : Wire.linkedHeaders p mode ≠ [])
    (names : (plannedNames p.presentation plans).Nodup)
    (missFresh : ∀ e ∈ plans, e.2.terminal = .guarded →
      Wire.missName e.1.label ∉ p.presentation.rewrites.map RewriteRule.name) :
    ∃ packet, emitPacket p mode theory = .ok packet ∧
      ∃ cert, qualify p mode theory packet = .ok cert := by
  let table : NativeTable.Table := ⟨theory,emitRawRows p.presentation ++ enclosingRows source.program plans⟩
  have guards : ∀ n ∈ (Wire.linkedHeaders p mode).map (fun h => Wire.missName h.label),
      n ∉ p.presentation.rewrites.map RewriteRule.name := by
    intro n within
    obtain ⟨h,linked,rfl⟩ := List.mem_map.mp within
    obtain ⟨e,inside,rfl,guarded⟩ := linked_plan read linked
    exact missFresh e inside guarded
  obtain ⟨packet,generated,cert,accepted⟩ := withClosedService_installs p mode source table usesService rfl
    (enclosing_isolated source.program plans fresh)
    (fun _ linked => emitted_root_checks read source fresh rfl linked)
    ((emitted_names source.program plans).symm ▸ names) guards
  have built : emitTable p mode theory source.program = .ok table := by
    simp [emitTable,read,bind,Except.bind,pure,Except.pure,table]
  refine ⟨packet,?_,cert,accepted⟩
  simp only [emitPacket,source_check_complete source,built,bind,Except.bind,generated,pure,Except.pure]

end Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable
