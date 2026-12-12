module

public import Mettapedia.GSLT.Compilation.EvaluationWireCommit
public import Mettapedia.GSLT.Compilation.EvaluationWireHeapAllocation

@[expose] public section

/-! # Installing the declaration occurrences and executing from the resulting heap

A single allocation of a forest containing the declarations and the
initial term supplies a world with one live occurrence per list position.
Identical declaration values still have different occurrence coordinates.
Every committed step rechecks its receipt and preserves the installed table.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RewriteRule)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Control.AuthoredEvaluation (Machine SourceStep Root)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open EvaluationStoredEquation (Snapshot Receipt Use)
open PositionedEvaluation (sourceAt erase_path)

theorem load_roots (rows : List Tree) : ∃ w : World Nat, ∀ i, w.sees i = rows[i]? :=
  ⟨ForestAllocation.load rows,ForestAllocation.sees_load rows⟩

def directory (m : Machine) : Snapshot Nat m.language := ⟨Fin.val,Fin.val_injective⟩
def declarations (m : Machine) : List Tree := m.language.rewrites.map (fun r => equation r.left r.right)

def loadProgram (m : Machine) (objects : List Pattern) : World Nat :=
  ForestAllocation.load (declarations m ++ objects.map wire)

theorem loadProgram_sees (m : Machine) (objects : List Pattern) (i : Nat) :
    (loadProgram m objects).sees i = (declarations m ++ objects.map wire)[i]? :=
  ForestAllocation.sees_load _ i

theorem loadProgram_holds (m : Machine) (objects : List Pattern) : Holds (directory m) (loadProgram m objects) := by
  intro i
  change (loadProgram m objects).sees i.val = _
  rw [loadProgram_sees,List.getElem?_append_left (by simp [declarations])]
  simp [declarations]

theorem loadProgram_object (m : Machine) (objects : List Pattern) (i : Nat) :
    (loadProgram m objects).sees (m.language.rewrites.length+i) = objects[i]?.map wire := by
  rw [loadProgram_sees,List.getElem?_append_right (by simp [declarations])]
  simp [declarations,List.getElem?_map]

theorem initial_reads (m : Machine) (s : Pattern) :
    Holds (directory m) (loadProgram m [s]) ∧ (loadProgram m [s]).sees m.language.rewrites.length = some (wire s) := by
  refine ⟨loadProgram_holds m [s],?_⟩
  simpa using loadProgram_object m [s] 0

theorem load_program (m : Machine) (s : Pattern) :
    ∃ w : World Nat, Holds (directory m) w ∧ w.sees m.language.rewrites.length = some (wire s) :=
  ⟨loadProgram m [s],initial_reads m s⟩

variable {O : Type} [DecidableEq O] (m : Machine) (env : RelationEnv) (snap : Snapshot O m.language) (o : O)

def Committed (w out : World O) : Prop :=
  ∃ (r : Receipt O) (dest : Tree), publishAt? m snap w o r (fun _ => true) = some dest ∧
    Changes w o (route r.path) (wire r.answer) out ∧ out.sees o = some dest

theorem commit_realizes (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    {w : World O} (held : Holds snap w) (apart : ∀ i, snap.occurrence i ≠ o)
    {s t : Pattern} (read : w.sees o = some (wire s)) (step : SourceStep env m.language m.spec s t) :
    ∃ out, Committed m snap o w out ∧ Holds snap out ∧ out.sees o = some (wire t) := by
  obtain ⟨p,at_⟩ := (erase_path m.spec.declaration m.admitted.strategy.wellFormed _ s t).mpr step
  obtain ⟨i,r,used,_,rfl⟩ := (EvaluationStoredEquation.source_iff_use m ordinary fo env snap o s t p).mp at_
  have ready := (publish_iff m ordinary fo env snap w o s r (fun _ => true) _ held read apart).mpr ⟨⟨i,used⟩,rfl,rfl⟩
  obtain ⟨out,change,view,_,kept⟩ := publish_world m ordinary fo env snap w o s r _ held read apart ready
  exact ⟨out,⟨r,_,ready,change,view⟩,kept,view⟩

theorem commit_readback (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    {w out : World O} (held : Holds snap w) (apart : ∀ i, snap.occurrence i ≠ o)
    {s : Pattern} (read : w.sees o = some (wire s)) (step : Committed m snap o w out) :
    ∃ t, SourceStep env m.language m.spec s t ∧ Holds snap out ∧ out.sees o = some (wire t) := by
  obtain ⟨r,dest,ready,change,view⟩ := step
  obtain ⟨⟨_,used⟩,_,rfl⟩ := (publish_iff m ordinary fo env snap w o s r _ dest held read apart).mp ready
  obtain ⟨_,_,_,_,_,views⟩ := reflect_edit change
  exact ⟨r.result,(erase_path m.spec.declaration m.admitted.strategy.wellFormed _ _ _).mp ⟨_,used.source_step⟩,
    fun j => by simpa [views,apart j] using held j,view⟩

theorem registered_runs (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    {w : World O} (held : Holds snap w) (apart : ∀ i, snap.occurrence i ≠ o)
    {s : Pattern} (read : w.sees o = some (wire s)) (t : Pattern) :
    (∃ out, Relation.ReflTransGen (Committed m snap o) w out ∧ out.sees o = some (wire t)) ↔
      Relation.ReflTransGen (SourceStep env m.language m.spec) s t := by
  constructor
  · rintro ⟨out,run,final_⟩
    have invariant {v} (h : Relation.ReflTransGen (Committed m snap o) w v) :
        ∃ x, Relation.ReflTransGen (SourceStep env m.language m.spec) s x ∧ Holds snap v ∧ v.sees o = some (wire x) := by
      induction h with
      | refl => exact ⟨s,.refl,held,read⟩
      | tail _ step ih =>
        obtain ⟨x,path,kept,view⟩ := ih
        obtain ⟨y,edge,kept',view'⟩ := commit_readback m env snap o ordinary fo kept apart view step
        exact ⟨y,path.tail edge,kept',view'⟩
    obtain ⟨x,path,_,view⟩ := invariant run
    exact wire_injective (Option.some.inj (view.symm.trans final_)) ▸ path
  · intro run
    suffices ∃ out, Relation.ReflTransGen (Committed m snap o) w out ∧ Holds snap out ∧ out.sees o = some (wire t) by
      obtain ⟨out,h,_,v⟩ := this; exact ⟨out,h,v⟩
    induction run with
    | refl => exact ⟨w,.refl,held,read⟩
    | tail _ step ih =>
      obtain ⟨mid,path,kept,view⟩ := ih
      obtain ⟨out,edge,kept',last⟩ := commit_realizes m env snap o ordinary fo kept apart view step
      exact ⟨out,path.tail edge,kept',last⟩

end Mettapedia.GSLT.Compilation.EvaluationWirePaths

end
