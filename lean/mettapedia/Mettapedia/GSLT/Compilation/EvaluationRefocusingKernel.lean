module

public import Mettapedia.GSLT.Compilation.EvaluationStrictTransitions

/-! # Common path induction for checked evaluator realizations

A verified evaluator profile supplies a reachable-state invariant and proves
its local control, contraction and progress laws. This path construction is
shared by profiles with different object formation and binding disciplines.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep)
open Mettapedia.Machines.Refocusing (State Context Configuration Decomposition BranchingStrategy)

/-- Physical presentation of a semantic node, including how the root
publishes a value. A multi-sorted machine can read its focus sort from the
actual suspended frame while the initial and final wires keep the root sort. -/
structure Rendering (m : Machine) (n : Layout) (sort : String) where
  wire : Node m → Pattern
  loaded : ∀ t, wire (initial m t) = load n sort t
  finished : ∀ v, wire (.done v) = value n sort v.1
  terminal : ∀ q t, value n sort t = wire q → ∃ v, q = .done v ∧ t = v.1

def Rendering.uniform (m : Machine) (n : Layout) (sort : String) : Rendering m n sort where
  wire := Node.wire m n sort
  loaded := fun _ => rfl
  finished := fun _ => rfl
  terminal := by
    intro q t eq
    cases q with
    | scanning s =>
      cases s <;>
        have impossible := congrArg (fun p : Pattern => match p with | .apply _ xs => xs.length | _ => 0) eq <;>
        (change (1 : Nat) = 2 at impossible; omega)
    | ready ctx r =>
      have impossible := congrArg (fun p : Pattern => match p with | .apply _ xs => xs.length | _ => 0) eq
      change (1 : Nat) = 2 at impossible
      omega
    | done v => exact ⟨v,rfl,by simpa [value,Node.wire] using eq⟩

/-- Local interface for the common path induction. Concrete modules prove
these fields from finite schema and sort checks. -/
structure Realization (m : Machine) (n : Layout) (target : LanguageDef.Source) (sort : String)
    (env targetEnv : RelationEnv) (view : Rendering m n sort := .uniform m n sort) where
  Invariant : Node m → Prop
  scans : ∀ s, Invariant (.scanning s) → ∃ q, Local m env (.scanning s) q
  preserves : ∀ {p q}, Invariant p → Local m env p q → Invariant q
  steps : ∀ p, Invariant p → ∀ w, Step targetEnv target (view.wire p) w ↔
    ∃ q, Local m env p q ∧ w = view.wire q

namespace Realization
private def settled (m : Machine) : Decomposition (Sig m) () → Option (Node m)
  | .value v => some (.scanning (.ret v .nil))
  | .redex ctx r => some (.ready ctx r)
  | .blocked .. => none

section
variable {m : Machine} {layout : Layout} {l : LanguageDef.Source} {sort : String} {env targetEnv : RelationEnv}
variable {view : Rendering m layout sort} (run : Realization m layout l sort env targetEnv view)
include run

private theorem search_walk {cfg : Configuration (Sig m) Nat ()} {term : Decomposition (Sig m) ()}
    (search : (m.strategy env).Searches cfg term) {p : Node m} (rep : fromConfig m cfg = some p)
    (ok : run.Invariant p) :
    ∃ q, settled m term = some q ∧ Relation.ReflTransGen (Local m env) p q ∧ run.Invariant q := by
  induction search generalizing p with
  | answer v => cases rep; exact ⟨_,rfl,.refl,ok⟩
  | focus ctx red => cases rep; exact ⟨_,rfl,.refl,ok⟩
  | blocked ctx t => cases rep
  | @step s c d move rest ih =>
    cases rep
    obtain ⟨q,transition⟩ := run.scans s ok
    have g := run.preserves ok transition
    cases transition with
    | search chosen wire =>
      cases move.symm.trans chosen
      obtain ⟨z,stable,follow,valid⟩ := ih wire g
      exact ⟨_,stable,follow.head (.search move wire),valid⟩
    | halt => cases move

private theorem preserves_path {start q : Node m} (good : run.Invariant start)
    (path : Relation.ReflTransGen (Local m env) start q) : run.Invariant q := by
  induction path with
  | refl => exact good
  | tail _ step ih => exact run.preserves ih step

/-- Every intermediate physical endpoint of any finite run is the wire of
one independently reachable well-formed semantic configuration. Conversely
every semantic configuration reached from the source can be executed. -/
theorem reaches_iff {start : Pattern} (ground : run.Invariant (initial m start)) (w : Pattern) :
    Relation.ReflTransGen (Step targetEnv l) (load layout sort start) w ↔
      ∃ node, Relation.ReflTransGen (Local m env) (initial m start) node ∧
        run.Invariant node ∧ w = view.wire node := by
  have init : run.Invariant (initial m start) := ground
  constructor
  · intro path
    induction path with
    | refl => exact ⟨_,.refl,init,(view.loaded start).symm⟩
    | tail _ moved ih =>
      obtain ⟨p,semantic,good,rfl⟩ := ih
      obtain ⟨q,next,wire⟩ := (run.steps p good _).mp moved
      exact ⟨q,semantic.tail next,run.preserves good next,wire⟩
  · rintro ⟨q,path,alreadyGood,rfl⟩
    clear alreadyGood
    induction path with
    | refl => rw [view.loaded]
    | tail prior move ih =>
      have good := preserves_path run init prior
      exact ih.tail ((run.steps _ good _).mpr ⟨_,move,rfl⟩)

private theorem located {start s : Pattern} (ground : run.Invariant (initial m start))
    (path : Relation.ReflTransGen (SourceStep env m.language m.spec) start s) :
    ∃ (i : (Sig m).Kind) (ctx : Frames m i) (t : Pattern), ctx.plug t = s ∧
      run.Invariant (.scanning (.eval t ctx)) ∧
      Relation.ReflTransGen (Local m env) (initial m start) (.scanning (.eval t ctx)) := by
  induction path with
  | refl => exact ⟨(),.nil,start,rfl,ground,.refl⟩
  | @tail s u path step ih =>
    obtain ⟨i,ctx,term,atSource,good,reached⟩ := ih
    have search := BranchingStrategy.refocusingComplete (strategy := m.strategy env)
      (m.spec.declaration.credits m.admitted.strategy.wellFormed) (m.spec.declaration.unique m.admitted.strategy.wellFormed ())
      ctx term
    rw [atSource] at search
    have member := (Mettapedia.GSLT.Control.AuthoredEvaluation.machine_source_step m env s u).mpr step
    change u ∈ ((m.strategy env).source (m.spec.declaration.decompose ())).step s at member
    cases d : m.spec.declaration.decompose () s with
    | value v => simp only [BranchingStrategy.source,d] at member; cases member
    | blocked ctx t => simp only [BranchingStrategy.source,d] at member; cases member
    | @redex inner ctx' redex =>
      simp only [BranchingStrategy.source,d] at member
      obtain ⟨v,takes,rfl⟩ := List.mem_map.mp member
      rw [d] at search
      obtain ⟨ready,atRedex,steps,valid⟩ := search_walk run search (p := .scanning (.eval term ctx)) rfl good
      cases atRedex
      have fire : Local m env (.ready ctx' redex) (.scanning (.eval v ctx')) := .contract takes
      exact ⟨inner,ctx',v,rfl,run.preserves valid fire,(reached.trans steps).tail fire⟩

omit run in
private theorem read_path {p q : Node m} (h : Relation.ReflTransGen (Local m env) p q) :
    Relation.ReflTransGen (SourceStep env m.language m.spec) (Node.readback m p) (Node.readback m q) := by
  induction h with
  | refl => exact .refl
  | tail _ move ih =>
    rcases local_reads move with eq | source
    · exact eq ▸ ih
    · exact ih.tail source

/-- A physical run has both a path in the original refocusing machine and
a source reduction path to the plugged term read from its endpoint.
Candidate attempts internal to a contraction can occur on the machine
path even though they have no separately emitted physical control state. -/
theorem reflected_endpoint {start w : Pattern} (ground : run.Invariant (initial m start))
    (physical : Relation.ReflTransGen (Step targetEnv l) (load layout sort start) w) :
    ∃ node, w = view.wire node ∧ run.Invariant node ∧
      Relation.ReflTransGen (SourceStep env m.language m.spec) start (Node.readback m node) ∧
      Relation.ReflTransGen (fun a b => b ∈ ((m.strategy env).machine ()).step a)
        (Configuration.search (.eval start .nil)) (Node.configuration m node) := by
  obtain ⟨node,path,ok,wire⟩ := (reaches_iff run ground w).mp physical
  refine ⟨node,wire,ok,read_path (env := env) path,?_⟩
  clear physical wire ok
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (local_machine_path step)

/-- Terminal value observations coincide at unbounded finite reach, with
no strictness-depth bound or source/target fuel identification. -/
theorem value_iff {start : Pattern} (ground : run.Invariant (initial m start)) (v : Pattern) :
    Relation.ReflTransGen (Step targetEnv l) (load layout sort start) (value layout sort v) ↔
      Relation.ReflTransGen (SourceStep env m.language m.spec) start v ∧ m.spec.declaration.isValue v = true := by
  rw [reaches_iff run ground]
  constructor
  · rintro ⟨q,walk,_,end_⟩
    have read := read_path (env := env) walk
    obtain ⟨val,rfl,equal⟩ := view.terminal q v end_
    exact equal ▸ ⟨read,val.2⟩
  · rintro ⟨source,isVal⟩
    obtain ⟨i,ctx,term,physical,good,reached⟩ := located run ground source
    have search := BranchingStrategy.refocusingComplete (strategy := m.strategy env)
      (m.spec.declaration.credits m.admitted.strategy.wellFormed) (m.spec.declaration.unique m.admitted.strategy.wellFormed ())
      ctx term
    rw [physical] at search
    have decomp : m.spec.declaration.decompose () v = .value ⟨v,isVal⟩ := by simp [Declaration.decompose,isVal]
    rw [decomp] at search
    obtain ⟨p,atReturn,admin,valid⟩ := search_walk run search (p := .scanning (.eval term ctx)) rfl good
    cases atReturn
    exact ⟨.done ⟨v,isVal⟩,(reached.trans admin).tail (.halt _),run.preserves valid (.halt _),(view.finished ⟨v,isVal⟩).symm⟩
end

end Realization
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
