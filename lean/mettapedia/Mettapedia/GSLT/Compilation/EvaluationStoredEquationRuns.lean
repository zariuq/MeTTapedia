module

public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationPublic

/-! # Finite paths of actual addressed Transform firings

Each edge issues from the current subject and rule table. The physical
firing may choose any allowed witnesses, and the next edge inherits the
previous edge's equation knowledge. The allowed write fixes an occurrence
and a path, leaving the value to the rule.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredEquation
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine SourceStep)
open EvaluationMachineLowering
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open EvaluationMetagraphValues (tree)
open Hosting.EvaluationContexts (licence)
open LanguageDef.WellSorted

structure Configuration (O : Type) [DecidableEq O] where
  data : Pattern
  store : Store O
  knowledge : EquationStore Tree

variable {O : Type} [DecidableEq O] (m : Machine) (snap : Snapshot O m.language) (subject : O)

/-- One actual firing of a residual issued from this particular entry
state. Issuance checks readiness and stored-rule identity; the target
relation supplies the complete next state and its knowledge. -/
def Physical (before after_ : Configuration O) : Prop :=
  ∃ r ∈ issue m snap before.store subject before.data, after_.data = r.result ∧
    Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts (licence m.spec.declaration) r.code) ground
      (Interchange.state () before.knowledge before.store) (Interchange.state () after_.knowledge after_.store)
      (writeAt r.destination)

theorem firing_consistent {k k' : EquationStore Tree} {st out : Store O} {policy : RulePositions.Policy}
    {code : Rules Unit} {can : Write O → Bool}
    (h : Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts policy code) ground
        (Interchange.state () k st) (Interchange.state () k' out) can) :
    ground.Models (a := ()) (b := ()) () k' := by
  obtain ⟨f,_,_,_,_,_,_,_,_,_,admission,_,_,_,result⟩ := h
  have consistent := ((admits_iff (X := ground) (s := expose policy (Interchange.state () k st)) f).mp admission).2.2.2.1
  obtain ⟨obj,arrow,solves⟩ := consistent
  let facts : State (fun _ : Unit => Tree) O → EquationStore Tree := fun s => s.knowledge
  have eq := congrArg facts result
  change k' = _ at eq
  rw [eq]
  exact solves

private theorem next_store (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language) (env : Engine.RelationEnv)
    {before next : Configuration O} (edge : Physical m snap subject before next)
    (held : snap.Held before.store) (live : subject ∈ before.store.live) (input : before.store.label subject = tree before.data)
    (apart : ∀ i, snap.occurrence i ≠ subject) :
    Publishes m snap subject (before.data,before.store) (next.data,next.store) := by
  obtain ⟨r,issued,dest,fire⟩ := edge
  obtain ⟨finished,_,_⟩ := fires_reflect ordinary fo env held live input apart issued fire
  exact ⟨r,issued,(commit_iff_use m ordinary fo env snap before.store subject before.data r _ next.store held live input apart).mpr
    ⟨(issued_all_iff m ordinary fo env snap before.store subject before.data r held live input apart).mp issued,rfl,finished⟩,dest.symm⟩

theorem physical_runs (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language) (env : Engine.RelationEnv)
    (start : Configuration O) (goal : Pattern) (held : snap.Held start.store) (live : subject ∈ start.store.live)
    (input : start.store.label subject = tree start.data) (apart : ∀ i, snap.occurrence i ≠ subject)
    (ok : ground.Models (a := ()) (b := ()) () start.knowledge) :
    Relation.ReflTransGen (SourceStep env m.language m.spec) start.data goal ↔
      ∃ last, Relation.ReflTransGen (Physical m snap subject) start last ∧ last.data = goal := by
  constructor
  · intro run
    have result : ∃ last, Relation.ReflTransGen (Physical m snap subject) start last ∧ last.data = goal ∧
        snap.Held last.store ∧ subject ∈ last.store.live ∧ last.store.label subject = tree last.data ∧
        ground.Models (a := ()) (b := ()) () last.knowledge := by
      induction run with
      | refl => exact ⟨start,.refl,rfl,held,live,input,ok⟩
      | tail _ source ih =>
        obtain ⟨before,previous,rfl,table,active,value,knowledge⟩ := ih
        obtain ⟨out,next⟩ := (publish_agreement m snap subject ordinary fo env before.store before.data _ table active value apart).mp source
        obtain ⟨r,issued,commit,result⟩ := next
        obtain ⟨u,_,finished⟩ := (commit_iff_use m ordinary fo env snap before.store subject before.data r _ out table active value apart).mp commit
        have checked := (commit_iff_use m ordinary fo env snap before.store subject before.data r (writeAt r.destination) out table active value apart).mpr
          ⟨u,decide_eq_true rfl,finished⟩
        obtain ⟨k',fire⟩ := (commit_iff_fires ordinary fo env table active value apart issued before.knowledge knowledge).mp checked
        have update := fixed_store m snap subject ordinary fo env (show Publishes m snap subject (before.data,before.store) (_,out) from ⟨r,issued,commit,result⟩) table active value apart
        let last : Configuration O := ⟨r.result,out,k'⟩
        have edge : Physical m snap subject before last := ⟨r,issued,rfl,fire⟩
        refine ⟨last,previous.tail edge,result,update.1,update.2.1 ▸ active,?_,firing_consistent fire⟩
        exact update.2.2.1.trans (congrArg tree result.symm)
    obtain ⟨last,path,end_,_⟩ := result; exact ⟨last,path,end_⟩
  · rintro ⟨last,path,rfl⟩
    have result : Relation.ReflTransGen (SourceStep env m.language m.spec) start.data last.data ∧
        snap.Held last.store ∧ subject ∈ last.store.live ∧ last.store.label subject = tree last.data := by
      induction path with
      | refl => exact ⟨.refl,held,live,input⟩
      | @tail before last _ edge ih =>
        obtain ⟨earlier,table,mem,term⟩ := ih
        have lifted := next_store m snap subject ordinary fo env edge table mem term apart
        have step := (publish_agreement m snap subject ordinary fo env before.store before.data last.data table mem term apart).mpr ⟨last.store,lifted⟩
        have update := fixed_store m snap subject ordinary fo env lifted table mem term apart
        exact ⟨earlier.tail step,update.1,update.2.1 ▸ mem,update.2.2.1⟩
    exact result.1

theorem public_physical_value {lib src text sort supply pol} (p : SortedExecution.Prepared lib src text sort supply pol)
    (ordinary : OrdinarySource p.machine.language) (fo : FirstOrderRows p.machine.language) (decl : sort ∈ p.machine.language.typeNames)
    (activeTable : Snapshot O p.machine.language) (start : Configuration O) (o : O) (goal : Pattern)
    (initial : OpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) start.data)
    (typed : OpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) goal)
    (held : activeTable.Held start.store) (mem : o ∈ start.store.live) (entry : start.store.label o = tree start.data)
    (separate : ∀ i, activeTable.occurrence i ≠ o) (ok : ground.Models (a := ()) (b := ()) () start.knowledge) :
    let observable := (∃ last, Relation.ReflTransGen (Physical p.machine activeTable o) start last ∧ last.data = goal) ∧
      p.machine.spec.declaration.isValue goal = true
    let ask := p.out.target.reach Engine.RelationEnv.empty [] (load p.out.code.layout sort start.data) (value p.out.code.layout sort goal)
    ((∃ depth fuel, ask fuel depth = .yes) ↔ observable) ∧ (∀ fuel depth, ask fuel depth = .no → ¬ observable) := by
  have agree := physical_runs p.machine activeTable o ordinary fo Engine.RelationEnv.empty start goal held mem entry separate ok
  simpa only [←agree] using SourceInventory.source_value_iff p ordinary decl initial typed

#print axioms physical_runs
#print axioms public_physical_value
end Mettapedia.GSLT.Compilation.EvaluationStoredEquation
