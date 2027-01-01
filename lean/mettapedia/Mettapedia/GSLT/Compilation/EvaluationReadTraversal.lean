module

public import Mettapedia.GSLT.Compilation.EvaluationReaderInventory
public import Mettapedia.GSLT.Compilation.EvaluationSourceContractions

/-! # Transporting a source-derived evaluator directory through the ordinary reader

All checker observations of the target depend solely on the ordered
operational rows. On an already-specified represented syntax, the remaining
comparison before sort inference is between represented rows and the raw
emitter. Once that representation comparison holds, the whole directory
passes without retesting any selected target row.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Machine Spec)
open LanguageDef.ModuleSource
open Administration (operationalRow ControlShape OperandView selectsLayout rawRows)

private theorem projected_filter (rs : List RewriteRule) (q : ControlShape) :
    (rs.map operationalRow).filter (fun r => q.admits r.left) = (rs.filter (fun r => q.admits r.left)).map operationalRow := by
  rw [List.filter_map]; rfl

private theorem projected_selection (q : ControlShape) (l : LanguageDef.Source) :
    (q.select? l).map operationalRow = q.select? {l with «rewrites» := l.rewrites.map operationalRow} := by
  unfold ControlShape.select?
  change (match l.rewrites.filter _ with | [r] => if r.premises.isEmpty then some r else none | _ => none).map operationalRow =
    (match (l.rewrites.map operationalRow).filter _ with | [r] => if r.premises.isEmpty then some r else none | _ => none)
  rw [projected_filter]
  cases h : l.rewrites.filter (fun r => q.admits r.left) with
  | nil => rfl
  | cons r rs => cases rs with
    | nil => cases emp : r.premises.isEmpty <;> simp [emp,operationalRow]
    | cons hd tail => rfl

private theorem any_selected {a b : LanguageDef.Source} (same : a.rewrites.map operationalRow = b.rewrites.map operationalRow)
    (q : ControlShape) (f : RewriteRule → Bool) (respects : ∀ r, f (operationalRow r) = f r) :
    (q.select? a).any f = (q.select? b).any f := by
  have eq : (q.select? a).map operationalRow = (q.select? b).map operationalRow := by
    rw [projected_selection,projected_selection]
    simp only [ControlShape.select?,same]
  have keep (o : Option RewriteRule) : (o.map operationalRow).any f = o.any f := by
    cases o with
    | none => rfl
    | some r => exact respects r
  exact (keep _).symm.trans ((congrArg (fun o : Option RewriteRule => o.any f) eq).trans (keep _))


private theorem layouts {a b : LanguageDef.Source} (same : a.rewrites.map operationalRow = b.rewrites.map operationalRow)
    {arity : Nat} {avoid : List String} (name : String) (s t : OperandView arity avoid) : selectsLayout a name s t = selectsLayout b name s t :=
  any_selected same _ _ (fun _ => rfl)

private theorem traversal_eq {a b : LanguageDef.Source} (same : a.rewrites.map operationalRow = b.rewrites.map operationalRow)
    (m : Machine) (n : Layout) (g : GrammarRule) : SortedExecution.traversalChecks m n a g g.category =
      SortedExecution.traversalChecks m n b g g.category := by
  simp only [SortedExecution.traversalChecks,StrictExecution.traversalFor,StrictExecution.enterFor,StrictExecution.resumeFor,layouts same]

private theorem table_eq {a b : LanguageDef.Source} (same : a.rewrites.map operationalRow = b.rewrites.map operationalRow)
    (l : LanguageDef.Source) (n : Layout) (sort head : String) :
    ScopedContraction.table n l a sort head = ScopedContraction.table n l b sort head := by
  let src := l.rewrites.zipIdx.filter (fun ri => Administration.possibleHead head ri.1.left)
  let elig := src.all (fun e => ScopedContraction.reads n e.1 e.2 sort)
  let goal := src.map (fun p => operationalRow (contractionRule n p.1 p.2 sort (n.wrapperName p.1)))
  let q := ControlShape.first (n.reduce sort) head
  let choose := fun r : RewriteRule => q.admits r.left
  change (elig && (a.rewrites.filter choose).map operationalRow == goal) =
    (elig && (b.rewrites.filter choose).map operationalRow == goal)
  rw [←projected_filter a.rewrites q,←projected_filter b.rewrites q,same]

theorem check_respects_operational_rows {a b : LanguageDef.Source} (same : a.rewrites.map operationalRow = b.rewrites.map operationalRow)
    (m : Machine) (n : Layout) (root : String) :
    SortedExecution.check m n a root = SortedExecution.check m n b root := by
  have arrow (sort head) : BindingExecution.arrowCheck n a sort head = BindingExecution.arrowCheck n b sort head :=
    any_selected same _ _ (fun _ => rfl)
  have halt : RootExecution.haltChecked n a root = RootExecution.haltChecked n b root :=
    any_selected same _ _ (fun _ => rfl)
  have finished : RootExecution.finishedChecked n a root = RootExecution.finishedChecked n b root := by
    have eq := congrArg (fun rs : List RewriteRule => rs.all (fun r => !(Administration.possibleHead (n.done_ root) r.left))) same
    simpa only [List.all_map,Function.comp_def,operationalRow,RootExecution.finishedChecked] using eq
  have checker : SortedExecution.rowCheck m n a = SortedExecution.rowCheck m n b := by
    funext g
    simp only [SortedExecution.rowCheck,traversal_eq same,arrow,table_eq same]
  simp only [SortedExecution.check,checker,halt,finished]

/-- At the public entry, all directory checks follow from source syntax
and equality of represented and raw operational rows at the representation
stage. Sort inference, binding installation, ordering and uniqueness are
discharged by the preceding theorems. -/
theorem read_checks {m : Machine} (ordinary : OrdinarySource m.language) {c : Code} (em : emit m = .ok c)
    {root : String} (rootDeclared : root ∈ m.language.typeNames) {represented : LanguageDef.Source} {entry : ModuleProgram.Entry}
    (staged : (withEntry [] c.module_ CheckedViews.rows).toOption = some represented)
    (resolved : ContextualApplications.language represented = .ok represented)
    (specified : represented.rewrites.all CheckedBindingRead.alreadySpecified = true)
    (representation : represented.rewrites.map operationalRow = (rawRows c).map operationalRow)
    (read : ModuleProgram.read [] c.module_ = .ok entry) :
    SortedExecution.check m c.layout entry.language.eraseBinderMetadata root = true := by
  have equal := (module_reader_preserves staged resolved specified read).trans representation
  exact (check_respects_operational_rows (b := {m.language with «rewrites» := rawRows c}) equal m c.layout root).trans
    (raw_checks ordinary em root rootDeclared)

#print axioms emits_checked
#print axioms traversal_checked
#print axioms read_checks
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
