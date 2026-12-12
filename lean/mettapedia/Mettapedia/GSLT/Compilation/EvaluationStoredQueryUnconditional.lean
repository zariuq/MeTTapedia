module

public import Mettapedia.GSLT.Compilation.EvaluationStoredQuerySource
public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationCommit

/-! # The existing unconditional program as the zero-premise case

Query receipts keep the fact identities used for premise evaluation.
An unconditional receipt already keeps the left-matching binding. The
comparison projects the latter onto the common address and result fields.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredQuery
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine)
open Uniform.OrderedMatching (isData isDataList isDataList_iff)
open EvaluationMetagraphValues (tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication (Store)

def fromUnconditional {O : Type} (r : EvaluationStoredEquation.Receipt O) : Receipt O :=
  ⟨r.ordinal,r.declaration,r.subject,r.path,⟨r.lhs,r.rhs,[]⟩,r.redex,[],[],r.answer,r.result⟩

theorem same_residual {O : Type} [DecidableEq O] (r : EvaluationStoredEquation.Receipt O) :
    let q := fromUnconditional r
    q.plan.event.selection = r.prepared.event.selection ∧
      code (q.inputs.map Prod.snd) (tree q.redex) (tree q.answer) = r.code := ⟨rfl,rfl⟩

private theorem data_inside (m : Machine) {k : m.spec.declaration.signature.Kind}
    (ctx : Mettapedia.Machines.Refocusing.Context m.spec.declaration.signature () k) :
    ∀ r : Pattern, isData (ctx.plug r) = true → isData r = true := by
  induction ctx with
  | nil => exact fun _ h => h
  | cons ctx frame ih =>
    intro r outside
    have whole := ih (frame.1.plug r) outside
    change isDataList (frame.1.before ++ r :: frame.1.after) = true at whole
    exact isDataList_iff.mp whole r (by simp)

theorem no_premises {O : Type} [DecidableEq O] (m : Machine) (tables : Tables O m.language) (st : Store O) (o : O)
    (s : Pattern) (i : Fin m.language.rewrites.length) (quiet : m.language.rewrites[i].premises = []) (data : isData s = true)
    (active : eligible tables st o s = true) (held : tables.equations.Held st) :
    issueOne m tables st o s i = (EvaluationStoredEquation.issueOne m tables.equations st o s i).map fromUnconditional := by
  let row := m.language.rewrites[i]
  let schema := body row []
  have q : calls? row = some [] := by unfold calls?; change List.mapM _ m.language.rewrites[i].premises = _; rw [quiet]; rfl
  have atHere := held i
  have source := (EvaluationStoredEquation.designated_iff tables.equations st i _ _).mpr ⟨atHere.1,atHere.2,rfl⟩
  have admission := (eligible_iff ..).mp active
  have new_ : readSchema? tables st i = some schema := (readSchema_iff tables st i [] q schema).mpr
    ⟨rfl,(liveRead_iff ..).mpr ⟨atHere.1,atHere.2⟩⟩
  have older := EvaluationStoredEquation.data_guard admission.1 admission.2.1 admission.2.2.1
  unfold issueOne EvaluationStoredEquation.issueOne
  rw [ite_eq_left active,ite_eq_left older,new_,source]
  have recovery := Mettapedia.Machines.Refocusing.BranchingStrategy.decompose_plug (strategy := m.strategy Engine.RelationEnv.empty)
    (Mettapedia.Machines.Refocusing.BranchingStrategy.refocusingComplete (m.spec.declaration.credits m.admitted.strategy.wellFormed)
      (m.spec.declaration.unique m.admitted.strategy.wellFormed ())) s
  cases dec : m.spec.declaration.decompose () s with
  | value _ | blocked _ => rfl
  | @redex k ctx red =>
    rw [dec] at recovery
    change ctx.plug red.1 = s at recovery
    have value : isData red.1 = true := data_inside m ctx red.1 (recovery ▸ data)
    change offered (m := m) tables st i o ctx red.1 schema = _
    unfold offered
    rw [ite_eq_left value,show surviving tables.facts st schema red.1 = _ from zero_survivors tables.facts st row.left row.right red.1]
    simp only [List.filterMap_map,List.map_map,Function.comp_def,FactTable.atIndices,List.mapM_nil,pure,Option.map_some,List.filterMap_eq_map']
    rfl

#print axioms no_premises
end Mettapedia.GSLT.Compilation.EvaluationStoredQuery
