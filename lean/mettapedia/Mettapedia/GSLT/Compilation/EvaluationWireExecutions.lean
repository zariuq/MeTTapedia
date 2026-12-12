module

public import Mettapedia.GSLT.Compilation.EvaluationWirePhysical
public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationRuns

import all Mettapedia.GSLT.Compilation.EvaluationWirePhysical
import all Mettapedia.GSLT.Compilation.EvaluationStoredEquationRuns
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Runs on encoded objects using the addressed Transform step

The engine chooses the next world and carries its equation knowledge between
firings. The guest term is recovered from the live root after each firing.
Only rule issuance and write authority constrain the engine's choice.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Control.AuthoredEvaluation (Machine SourceStep)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open RulePositions (anywhere)
open EvaluationStoredEquation (Snapshot writeAt)
open PositionedEvaluation (erase_path)

variable {O : Type} [DecidableEq O] (m : Machine) (snap : Snapshot O m.language) (o : O)

abbrev PhysicalState (O : Type) := World O × EquationStore Tree

def FiresAt (x y : PhysicalState O) : Prop :=
  ∃ r ∈ issueAt m snap x.1 o,
    Fires (E := Extensions.identity.{0,0,0,0} ground)
      (.parts anywhere (ScopedTransferFiring.code (equation r.lhs r.rhs) (wire r.redex) (wire r.answer))) ground
      (worldState x.1 x.2) (worldState y.1 y.2) (writeAt (r.subject,route r.path))

private theorem reads_live (w : World O) (q : O) (v : Tree) :
    w.sees q = some v ↔ q ∈ (physicalStore w).live ∧ (physicalStore w).label q = v := by
  by_cases present : q ∈ w.roots.live
  · have atRoot := List.getElem?_eq_getElem (l := w.values) (w.valid q present)
    simp [World.sees,Roots.read,physicalStore,present,atRoot]
  · simp [World.sees,Roots.read,physicalStore,present]

variable {m snap o} {env : RelationEnv} (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)

/-- The selected occurrence contains the source term and has a live declaration table and consistent knowledge. -/
def Represents (x : PhysicalState O) (s : Pattern) : Prop :=
  Holds snap x.1 ∧ x.1.sees o = some (wire s) ∧ ground.Models (a := ()) (b := ()) () x.2

include ordinary fo

theorem FiresAt.readback (apart : ∀ i, snap.occurrence i ≠ o)
    {x y : PhysicalState O} {s : Pattern} (rep : Represents (snap := snap) (o := o) x s)
    (step : FiresAt m snap o x y) :
    ∃ t, SourceStep env m.language m.spec s t ∧ Represents (snap := snap) (o := o) y t := by
  obtain ⟨held,data,valid⟩ := rep
  obtain ⟨r,issued,fire⟩ := step
  obtain ⟨i,u⟩ := (issue_iff m ordinary fo env snap x.1 o s r held data apart).mp issued
  have eq := (physical_outputs m ordinary fo env snap x.1 o s r held data apart issued x.2 valid
    (physicalStore y.1)).mp ⟨y.2,fire⟩
  rw [u.geometry.2.1] at eq
  have kept : Holds snap y.1 := by
    intro j
    rw [reads_live,eq]
    simpa [Function.update,apart j] using (reads_live ..).mp (held j)
  have read : y.1.sees o = some (wire r.result) := by
    rw [reads_live,eq]
    exact ⟨((reads_live ..).mp data).1,Function.update_self ..⟩
  exact ⟨r.result,(erase_path m.spec.declaration m.admitted.strategy.wellFormed _ _ _).mp ⟨_,u.source_step⟩,
    kept,read,EvaluationStoredEquation.firing_consistent (st := physicalStore x.1) (out := physicalStore y.1) fire⟩

theorem FiresAt.realize (apart : ∀ i, snap.occurrence i ≠ o)
    {x : PhysicalState O} {s t : Pattern} (rep : Represents (snap := snap) (o := o) x s)
    (step : SourceStep env m.language m.spec s t) :
    ∃ y, FiresAt m snap o x y ∧ Represents (snap := snap) (o := o) y t := by
  obtain ⟨held,data,valid⟩ := rep
  obtain ⟨p,at_⟩ := (erase_path m.spec.declaration m.admitted.strategy.wellFormed _ _ _).mpr step
  obtain ⟨i,r,used,_,rfl⟩ := (EvaluationStoredEquation.source_iff_use m ordinary fo env snap o s t p).mp at_
  have issued := (issue_iff m ordinary fo env snap x.1 o s r held data apart).mpr ⟨i,used⟩
  have ready := (publish_iff m ordinary fo env snap x.1 o s r (writeAt (r.subject,route r.path)) _
    held data apart).mpr ⟨⟨i,used⟩,decide_eq_true rfl,rfl⟩
  obtain ⟨_,_,w,_,view,kept,fire⟩ := physical_publication m ordinary fo env snap x.1 o s r _ held data apart ready x.2 valid
  refine ⟨(w,_),⟨r,issued,fire⟩,kept,view,?_⟩
  exact EvaluationStoredEquation.firing_consistent (st := physicalStore x.1) (out := physicalStore w) fire

/-- Finite source reachability is exact for actual addressed firings at
the chosen root. The physical state contains no copy of the source term. -/
theorem physical_reach (apart : ∀ i, snap.occurrence i ≠ o) (x : PhysicalState O) (s t : Pattern)
    (held : Holds snap x.1) (data : x.1.sees o = some (wire s)) (valid : ground.Models (a := ()) (b := ()) () x.2) :
    Relation.ReflTransGen (SourceStep env m.language m.spec) s t ↔
      ∃ y, Relation.ReflTransGen (FiresAt m snap o) x y ∧ y.1.sees o = some (wire t) := by
  have init : Represents (snap := snap) (o := o) x s := ⟨held,data,valid⟩
  constructor
  · intro run
    suffices ∃ y, Relation.ReflTransGen (FiresAt m snap o) x y ∧ Represents (snap := snap) (o := o) y t by
      obtain ⟨y,h,_,v,_⟩ := this
      exact ⟨y,h,v⟩
    induction run with
    | refl => exact ⟨x,.refl,init⟩
    | tail _ step ih =>
      obtain ⟨y,path,rep⟩ := ih
      obtain ⟨z,fire,rep'⟩ := FiresAt.realize ordinary fo apart rep step
      exact ⟨z,path.tail fire,rep'⟩
  · rintro ⟨y,run,final_⟩
    have lift {z} (path : Relation.ReflTransGen (FiresAt m snap o) x z) : ∃ v, Relation.ReflTransGen (SourceStep env m.language m.spec) s v ∧ Represents (snap := snap) (o := o) z v := by
      induction path with
      | refl => exact ⟨s,.refl,init⟩
      | tail _ edge ih =>
        obtain ⟨v,path,rep⟩ := ih
        obtain ⟨t',step,r⟩ := FiresAt.readback (env := env) ordinary fo apart rep edge
        exact ⟨t',path.tail step,r⟩
    obtain ⟨v,path,_,located,_⟩ := lift run
    exact wire_injective (Option.some.inj (located.symm.trans final_)) ▸ path

open InevitableObservation (Inevitable)

/-- On every maximal run at this root, the observation made by reading a
physical value agrees with the independent source observation. -/
theorem physical_must (apart : ∀ i, snap.occurrence i ≠ o) (x : PhysicalState O) (s : Pattern)
    (held : Holds snap x.1) (data : x.1.sees o = some (wire s))
    (valid : ground.Models (a := ()) (b := ()) () x.2) (P : Pattern → Prop) :
    Inevitable (FiresAt m snap o) (fun y => seesWhere o P y.1) x ↔ Inevitable (SourceStep env m.language m.spec) P s := by
  let rel := Represents (snap := snap) (o := o)
  have visible (z : PhysicalState O) (t : Pattern) (h : rel z t) : seesWhere o P z.1 ↔ P t := by
    refine ⟨?_,fun yes => ⟨t,h.2.1,yes⟩⟩
    rintro ⟨v,other,yes⟩
    exact wire_injective (Option.some.inj (other.symm.trans h.2.1)) ▸ yes
  have forth := @FiresAt.readback O _ m snap o env ordinary fo apart
  have back := @FiresAt.realize O _ m snap o env ordinary fo apart
  constructor
  · intro yes
    exact Control.AuthoredEvaluation.Must.carry (rel := rel) (fun t v h => (visible t v h).mp)
      (fun _ _ h _ edge => forth h edge) (fun _ _ h _ edge => back h edge) yes s ⟨held,data,valid⟩
  · intro yes
    exact Control.AuthoredEvaluation.Must.carry (rel := fun v t => rel t v) (fun v t h => (visible t v h).mpr)
      (fun _ _ h _ edge => back h edge) (fun _ _ h _ edge => forth h edge) yes x ⟨held,data,valid⟩

open EvaluationMachineLowering (load value)
open EvaluationMachineLowering.SortedExecution (Prepared prepare? guestChecks)
open EvaluationMachineLowering.SourceInventory (source_value_iff)
open LanguageDef.ModuleSource (Module ApplicationPolicy)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)

omit ordinary fo in
/-- The public preparer supplies the frame program, and the installer
supplies a concrete encoded world. Its physical firing executions yield
exactly the successful value queries of that public program. A completed
negative excludes such executions at every finite length. -/
theorem installed_physical_queries {lib : ModuleProgram.Library} {src : Module} {text sort : String}
    {policy : ApplicationPolicy} {guest : ModuleProgram.Entry} (supply : List String)
    (derived : Control.AuthoredEvaluation.deriveModule lib src text policy = .ok m) (read : ModuleProgram.read lib src policy = .ok guest)
    (admission : guestChecks m guest supply = true) (ordinary : OrdinarySource m.language)
    (fo : FirstOrderRows m.language) (decl : sort ∈ m.language.typeNames) :
    ∃ (p : Prepared lib src text sort supply policy), prepare? lib src text sort supply policy = some p ∧ p.machine = m ∧
      ∀ s, OpenPatternWellSorted m.language FreeTypeContext.empty [] (.base sort) s →
        ∃ w, Holds (directory m) w ∧ w.sees m.language.rewrites.length = some (wire s) ∧
          ∀ v, OpenPatternWellSorted m.language FreeTypeContext.empty [] (.base sort) v →
            let ask := p.out.target.reach RelationEnv.empty [] (load p.out.code.layout sort s) (value p.out.code.layout sort v)
            let publishes := (∃ (y : PhysicalState Nat), Relation.ReflTransGen (FiresAt m (directory m) m.language.rewrites.length)
              (w,[]) y ∧ y.1.sees m.language.rewrites.length = some (wire v)) ∧ m.spec.declaration.isValue v = true
            ((∃ depth fuel, ask fuel depth = .yes) ↔ publishes) ∧ (∀ fuel depth, ask fuel depth = .no → ¬publishes) := by
  obtain ⟨p,found,rfl,initial⟩ := installed_queries supply derived read admission ordinary fo decl
  refine ⟨p,found,rfl,?_⟩
  intro s typed
  obtain ⟨w,table,data,queries⟩ := initial s typed
  refine ⟨w,table,data,?_⟩
  intro v target
  have apart (i : Fin p.machine.language.rewrites.length) :
      (directory p.machine).occurrence i ≠ p.machine.language.rewrites.length := Nat.ne_of_lt i.isLt
  have valid : ground.Models (a := ()) (b := ()) () ([] : EquationStore Tree) := by
    intro eq h
    cases h
  have raw := physical_reach (env := RelationEnv.empty) ordinary fo apart (w,[]) s v table data valid
  have old := registered_runs p.machine RelationEnv.empty (directory p.machine) _ ordinary fo table apart data v
  simpa only [←raw,old] using queries v target

end Mettapedia.GSLT.Compilation.EvaluationWirePaths

end
