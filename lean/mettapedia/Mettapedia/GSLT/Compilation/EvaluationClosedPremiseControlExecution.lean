module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseControlInstallation
public import Mettapedia.GSLT.Compilation.EvaluationGuardedReference

/-! # The generated controller has finite exact successor menus -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable
open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationMachineLowering
open EvaluationStructuralValues
open EvaluationPremiseMachine (requests?)
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable (Entry native)
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation (emitRawRow)
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation (wrappedArm)
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable (activeSorts)

private theorem base_row {row : RewriteRule} (empty : row.premises = []) :
    Reference.readable row = true := by
  simp [Reference.readable,empty]

private theorem readable_frame {g : GrammarRule} (ps : List (Physical.Port g)) {row : RewriteRule}
    (seen : row ∈ Physical.emitFrameRows native g ps) : Reference.readable row = true := by
  cases ps with
  | nil => cases seen
  | cons p rest =>
    rcases List.mem_cons.mp seen with rfl | resume
    · exact base_row rfl
    · unfold Physical.emitResumes at resume
      obtain ⟨⟨ports,index⟩,_,at_⟩ := List.mem_filterMap.mp resume
      cases ports with
      | nil => cases at_
      | cons q next =>
        obtain rfl : Physical.emitResume native g index q next = row := Option.some.inj at_
        exact base_row rfl

private theorem readable_hit {l : LanguageDef.Source} {source : Program l} {stage sort head : String} {row : RewriteRule}
    (hit : row ∈ emitRootHits source stage sort head) : Reference.readable row = true := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hit
  have requests : requests? (emitHit stage sort a) = some a.qs := (wrappedArm stage sort a).requests
  have plain : (emitHit stage sort a).bindings = none := (wrappedArm stage sort a).plain
  simp [Reference.readable,requests,plain]

private theorem readable_terminal {l : LanguageDef.Source} {source : Program l} {g : GrammarRule}
    {plan : ConstructorPlan g} {row : RewriteRule} (seen : row ∈ terminalRows source g plan) :
    Reference.readable row = true := by
  cases action : plan.terminal with
  | ordinary => exact readable_hit (by simpa only [terminalRows,action] using seen)
  | returns =>
    simp only [terminalRows,action,List.mem_singleton] at seen
    subst row
    exact base_row rfl
  | guarded =>
    simp only [terminalRows,action,emitGuardedBlock,List.mem_append,List.mem_singleton] at seen
    rcases seen with hit | rfl
    · exact readable_hit hit
    · have onlyBase : (guardRow (terminalStage native g plan.ports) g.category g.label plan.fieldSorts).premises.all
          Mettapedia.OSLF.MeTTaIL.ReferenceStep.isBase = true := rfl
      simp [Reference.readable,onlyBase]

theorem emitted_reference_admitted {l target : LanguageDef.Source} (source : Program l) (plans : List Entry)
    (rows : target.rewrites = emitRawRows l ++ enclosingRows source plans) : Reference.admitted target = true := by
  unfold Reference.admitted
  apply List.all_eq_true.mpr
  intro r occurs
  simp only [rows,enclosingRows,List.mem_append] at occurs
  rcases occurs with raw | ((frame | halt) | terminal)
  · obtain ⟨⟨rule,i⟩,position,rfl⟩ := List.mem_map.mp raw
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (source.inventory.symm ▸ List.fst_mem_of_mem_zipIdx position)
    have requests : (requests? (emitRawRow l a.rule i)).isSome = true := by
      change (requests? a.rule).isSome = true
      simp [a.requests]
    have plain : (emitRawRow l a.rule i).bindings = none := a.plain
    simp [Reference.readable,requests,plain]
  · obtain ⟨_,_,seen⟩ := List.mem_flatMap.mp frame
    exact readable_frame _ seen
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp halt
    exact base_row rfl
  · obtain ⟨_,_,seen⟩ := List.mem_flatMap.mp terminal
    exact readable_terminal seen

theorem emitted_packet_rows {p : EvaluationLocalWords.Program} {mode theory : String}
    {source : SourceTyping.Checked p.presentation} (checked : SourceTyping.check p.presentation = .ok source)
    {plans : List Entry} (read : readPlans p mode = .ok plans) {packet : Wire.Packet}
    (built : emitPacket p mode theory = .ok packet) :
    packet.table.rows = emitRawRows p.presentation ++ enclosingRows source.program plans := by
  let table : NativeTable.Table := ⟨theory,emitRawRows p.presentation ++ enclosingRows source.program plans⟩
  have model : emitTable p mode theory source.program = .ok table := by
    simp [emitTable,read,bind,Except.bind,pure,Except.pure,table]
  cases installed : Wire.withClosedService p mode source.program table with
  | none => simp [emitPacket,checked,model,bind,Except.bind,installed,throw] at built
  | some generated =>
    have same : generated = packet := by
      simpa [emitPacket,checked,model,bind,Except.bind,installed,pure,Except.pure] using built
    subst packet
    exact congrArg NativeTable.Table.rows (Wire.withClosedService_layout installed).1

/-- Every state of an installed source-generated table has a finite menu
that realizes and reflects its reference firings. No completed graph or
chosen run is a premise of this result. -/
theorem emitted_successors_exact {p : EvaluationLocalWords.Program} {mode theory : String}
    {source : SourceTyping.Checked p.presentation} (checked : SourceTyping.check p.presentation = .ok source)
    {plans : List Entry} (read : readPlans p mode = .ok plans) {packet : Wire.Packet}
    (built : emitPacket p mode theory = .ok packet) (installed : Installed p mode packet) (state next : Pattern) :
    next ∈ Reference.successors p packet installed.service.links state ↔
      ReferenceStep.Step (Reference.provider p.presentation installed.service.links) (combined p.presentation packet) state next :=
  Reference.successors_exact installed
    (emitted_reference_admitted source.program plans (emitted_packet_rows checked read built)) state next

end Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable
