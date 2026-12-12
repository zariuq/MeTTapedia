module

public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationIssue
public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.Licence
import all Mettapedia.GSLT.Compilation.PositionedEvaluation

/-! # Exact addressed observations of an issued first-order contraction -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredEquation
open Mettapedia.OSLF.MeTTaIL
open Syntax
open ReferenceStep (Witness)
open Control.AuthoredEvaluation (Machine attempt Root targets candidates)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open RulePositions (probe)
open Mettapedia.Machines.Refocusing (Context)
open Control (Declaration TermView)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open EvaluationMetagraphValues (tree trees tag)
open Hosting.EvaluationContexts (licence licence_tree reaches_iff)
open PositionedEvaluation (shell fill_shell)
open Mettapedia.GSLT.Compilation.PositionedEvaluation (surround)

private theorem slot_probe (d : Declaration TermView.ofPattern) (f : Declaration.Slot TermView.ofPattern)
    (allowed : Declaration.Licensed (d := d) f) (r : Pattern) (p : Path) :
    probe (licence d) (tree (f.plug r)) (f.before.length :: p) = probe (licence d) (tree r) p := by
  let args := f.before ++ r :: f.after
  have law : licence d (tag f.con) (args.map tree) f.before.length = true := by
    rw [licence_tree]
    apply (reaches_iff ..).mpr
    refine ⟨f.index,allowed.1,?_⟩
    intro j prior q pos
    obtain ⟨v,found,val⟩ := allowed.2 j prior q pos
    have away : q ≠ f.before.length := by
      rintro rfl; simp [Declaration.Slot.argument] at found
    exact ⟨v,(f.argument_eq away r).symm.trans found,val⟩
  have child : (args.map tree)[f.before.length]? = some (tree r) := by simp [args]
  change probe _ (.node (tag f.con) (trees args)) _ = _
  rw [EvaluationMetagraphValues.trees_eq,probe,ite_eq_left law,child]
  rfl

private theorem through_context (d : Declaration TermView.ofPattern) {kind : d.signature.Kind} (ctx : Context d.signature () kind) :
    ∀ (inner : Shell) (r : Pattern) (out : Tree), probe (licence d) (tree r) inner.path = some out →
      probe (licence d) (tree (ctx.plug r)) (surround d ctx inner).path = some out := by
  induction ctx with
  | nil => exact fun _ _ _ h => h
  | cons ctx f ih =>
    intro inner r out ok
    apply ih (.underLink (tag f.1.con) (trees f.1.before) inner (trees f.1.after)) (f.1.plug r) out
    change probe _ _ ((trees f.1.before).length :: inner.path) = _
    rw [EvaluationMetagraphValues.trees_eq,List.length_map,slot_probe d f.1 f.2]
    exact ok

theorem probe_context (m : Machine) {k : m.spec.declaration.signature.Kind} (ctx : Context m.spec.declaration.signature () k) (r : Pattern) :
    probe (licence m.spec.declaration) (tree (ctx.plug r)) (shell m.spec.declaration ctx).path = some (tree r) :=
  through_context _ ctx .hole r (tree r) rfl

theorem Use.geometry {O : Type} {m : Machine} {env : Engine.RelationEnv} {snap : Snapshot O m.language}
    {subject whole i offer} (use : Use m env snap subject whole i offer) :
    offer.declaration = snap.occurrence i ∧ offer.subject = subject ∧ offer.ordinal = i ∧
    offer.lhs = m.language.rewrites[i].left ∧ offer.rhs = m.language.rewrites[i].right ∧
    probe (licence m.spec.declaration) (tree whole) offer.path = some (tree offer.redex) ∧
    Edit (tree whole) offer.path (tree offer.answer) (tree offer.result) := by
  obtain ⟨k,ctx,r,b,t,rfl,_,rfl⟩ := use
  have change_ := (shell m.spec.declaration ctx).put (tree r.1) (tree t)
  rw [fill_shell,fill_shell] at change_
  exact ⟨rfl,rfl,rfl,rfl,rfl,probe_context m ctx r.1,change_⟩

theorem Use.source_step {O : Type} {m : Machine} {env : Engine.RelationEnv} {snap : Snapshot O m.language}
    {subject whole i offer} (use : Use m env snap subject whole i offer) :
    PositionedEvaluation.sourceAt m.spec.declaration (Root env m.language m.spec) whole offer.path offer.result := by
  obtain ⟨k,ctx,red,b,t,rfl,hit,rfl⟩ := use
  refine ⟨k,ctx,red.1,t,rfl,rfl,red.2.1,(Control.AuthoredEvaluation.contract_iff env m red.1 t).mp ?_,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
  simp only [targets,red.2.2,Bool.false_eq_true,↓reduceIte]
  exact List.mem_map.mpr ⟨_,hit,rfl⟩

/-- Erasing the receipt retains precisely the source step at the indicated
port. Reconstruction fetches the actual rule ordinal and matching bindings. -/
theorem source_iff_use {O : Type} (m : Machine)
    (ordinary : EvaluationMachineLowering.SourceInventory.OrdinarySource m.language)
    (fo : EvaluationMachineLowering.SourceInventory.FirstOrderRows m.language)
    (env : Engine.RelationEnv) (snap : Snapshot O m.language) (subject : O) (whole result : Pattern) (p : Path) :
    PositionedEvaluation.sourceAt m.spec.declaration (Root env m.language m.spec) whole p result ↔
      ∃ i offer, Use m env snap subject whole i offer ∧ offer.path = p ∧ offer.result = result := by
  constructor
  · rintro ⟨k,ctx,r,u,rfl,rfl,ready,root,rfl⟩
    obtain ⟨j,index,one⟩ := List.mem_flatMap.mp ((Control.AuthoredEvaluation.contract_iff env m r u).mpr root)
    have idx := List.mem_range.mp index
    let i : Fin m.language.rewrites.length := ⟨j,idx⟩
    change u ∈ (if m.spec.declaration.isValue r then [] else (attempt env m.language r i).map Prod.snd) at one
    rw [root.1] at one
    obtain ⟨⟨w,v⟩,at_,rfl⟩ := List.mem_map.mp one
    rw [attempts_exact ordinary fo env i r] at at_
    obtain ⟨⟨bs,ans⟩,hit,e⟩ := List.mem_map.mp at_
    cases e
    have proof : (Witness.rule i bs [],ans) ∈ attempt env m.language r i := by
      rw [attempts_exact ordinary fo env i r]
      exact List.mem_map.mpr ⟨(bs,ans),hit,rfl⟩
    exact ⟨i,_,⟨k,ctx,⟨r,ready,root.1⟩,bs,ans,rfl,proof,rfl⟩,rfl,rfl⟩
  · rintro ⟨i,offer,h,rfl,rfl⟩; exact h.source_step

#print axioms Use.geometry
end Mettapedia.GSLT.Compilation.EvaluationStoredEquation
