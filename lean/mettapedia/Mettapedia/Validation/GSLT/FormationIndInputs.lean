module

public import Mettapedia.GSLT.Compilation.Correctness.FormationIndDetection
public import Mettapedia.Validation.GSLT.FormationActions

/-!
# Two parallel maps on actual scoped formation proofs
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationInd.Parallel

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Transport
open _root_.CategoryTheory hiding Arrow
open _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)

open Mettapedia.Validation.GSLT.FormationActions.Identification
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap)
open Mettapedia.GSLT.LanguageDef.SchematicTransport (PresentationMap)
open AuthoredStages.Structural (Names)
open AuthoredCompilation (Family)
open Judgments.Meaning (declIndex)
open Patterns.Closed (Proposal issue_checked)
open Transport.Limit (comparisons)

/-- One leg identifies B with A immediately. The other keeps X and Y
separate. Both use the same reordered declarations. -/
def early : Plan :=
  {renameFirst with symbols.constructors := ("B","X") :: renameFirst.symbols.constructors}

private theorem lookup {P Q : Stage} {f : Arrow P Q} (d : Plan)
    (ok : d.read P Q = some f) :
    (∀ i, (f.head i).val = Plan.atIndex d.heads i.val) ∧
      f.base.syntaxMap.rules.index = d.symbols.position := by
  unfold Plan.read at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨fun _ => rfl,rfl⟩

private theorem names :
    renameFirst.symbols.symbols.comp mergeNext.symbols.symbols =
      early.symbols.symbols.comp mergeNext.symbols.symbols := by
  refine LanguageDefSymbolMap.ext rfl ?_ rfl rfl rfl
  funext x
  by_cases fixed : x = "B"
  · subst x
    rfl
  · have skip : early.symbols.symbols.constructor x =
        renameFirst.symbols.symbols.constructor x := by
      change ((("B","X") :: Names.codes renameFirst.symbols.constructors).lookup x).getD x = _
      rw [List.lookup,beq_eq_false_iff_ne.mpr fixed]
      rfl
    exact congrArg mergeNext.symbols.symbols.constructor skip.symm

theorem equalized {P M Q : Stage} {first second : Arrow P M} {last : Arrow M Q}
    (left : renameFirst.read P M = some first)
    (right : early.read P M = some second)
    (end_ : mergeNext.read M Q = some last)
    (empty : Q.base.family.signature.rewrites = []) :
    first.comp last = second.comp last := by
  obtain ⟨_,lf,li,la⟩ := renameFirst.legal P M left
  obtain ⟨_,rf,ri,ra⟩ := early.legal P M right
  have final := (mergeNext.legal M Q end_).2.1
  obtain ⟨lh,lp⟩ := lookup _ left
  obtain ⟨rh,rp⟩ := lookup _ right
  apply Transport.Arrow.ext
  · apply Family.Arrow.ext
    · apply PresentationMap.ext
      · change first.symbols.comp last.symbols = second.symbols.comp last.symbols
        rw [lf,rf,final,names]
      · change last.base.syntaxMap.rules.index ∘ first.base.syntaxMap.rules.index =
          last.base.syntaxMap.rules.index ∘ second.base.syntaxMap.rules.index
        rw [lp,rp]
        rfl
    · have only (xs : List Q.base.family.Use) : xs = [] := by
        cases xs with
        | nil => rfl
        | cons v _ =>
          have bound := v.offer.position.isLt
          exact (Nat.not_lt_zero _ (bound.trans_eq (congrArg List.length empty))).elim
      exact funext fun _ => (only _).trans (only _).symm
  · exact funext fun i => congrArg last.head (Fin.ext ((lh i).trans (rh i).symm))
  · exact congrArg (last.index ∘ ·) (li.trans ri.symm)
  · exact congrArg (last.address ∘ ·) (la.trans ra.symm)

def certify (P : Stage) (q : P.goal) (plan : Proposal) :
    Option {x : Certified P // x.goal = q} :=
  if width : (show Nat from q.vars) = 0 then
    match made : Patterns.Closed.issue P.program .empty 1 [] plan with
    | none => none
    | some c =>
      if ok : P.replay c q then some ⟨Certified.ofReceipt [] q c width (issue_checked made) ok,rfl⟩
      else none
  else none

/-- Two supplied proofs of exactly the same goal. One uses apartness,
the other uses the separate grant rule. A third receipt tests A and C. -/
structure Data where
  P : Stage
  M : Stage
  Q : Stage
  first : Arrow P M
  second : Arrow P M
  last : Arrow M Q
  left : renameFirst.read P M = some first
  right : early.read P M = some second
  finish : mergeNext.read M Q = some last
  empty : Q.base.family.signature.rewrites = []
  tested : Certified P
  alternative : Certified P
  retained : Certified P
  common : tested.goal = alternative.goal
  ab : comparisons P tested.proof = [(lit "A",lit "B")]
  ac : comparisons P retained.proof = [(lit "A",lit "C")]
  clear : comparisons P alternative.proof = []

def inputs : Except String Data := do
  let P ← stage original false false
  let M ← stage middle true false
  let Q ← stage receiving true false
  let some i := declIndex P.heads "conv" | throw "no comparison"
  let goal := fun y => (⟨(0:Nat),[],(i,args original (lit "A") y)⟩ : P.goal)
  let build := fun y label => certify P (goal (lit y))
    (proof original P.program (lit "A") (lit y) label)
  let some x := build "B" "Apart" | throw "invalid first proof"
  let some y := build "B" "AnyPermit" | throw "invalid second proof"
  let some z := build "C" "Apart" | throw "invalid third proof"
  match lf : renameFirst.read P M, rg : early.read P M, fh : mergeNext.read M Q with
  | some f,some g,some h =>
    if valid : Q.base.family.signature.rewrites = [] ∧
        comparisons P x.val.proof = [(lit "A",lit "B")] ∧
        comparisons P z.val.proof = [(lit "A",lit "C")] ∧ comparisons P y.val.proof = [] then
      return ⟨P,M,Q,f,g,h,lf,rg,fh,valid.1,x,y,z,
        x.property.trans y.property.symm,valid.2.1,valid.2.2.1,valid.2.2.2⟩
    else throw "unexpected comparison list"
  | _,_,_ => throw "invalid declaration maps"

#print axioms equalized

end Mettapedia.Validation.GSLT.FormationInd.Parallel
