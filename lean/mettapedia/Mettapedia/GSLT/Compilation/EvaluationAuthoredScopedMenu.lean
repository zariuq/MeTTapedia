module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedTrace
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedInventory
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedInstantiation

/-! # The whole ordered menu of authorized guest evaluation results

Each source row and possible result sort occupies its original position.
A row produces an answer precisely when a single fresh assignment to the
original input and output schemas has the observed effect at the selected
port, and the live store and write grant permit it.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open ScopedElaboration.SchemaElaboration
open ScopedEncoding (fillContext)
open ContextualFamily (support instantiate)
open EvaluationScopedSchemaTerms (toFamily toListSchema)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open ScopedHeapTransfer (coded)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {l : LanguageDef.Source} {O : Type} [DecidableEq O]

def Row.Answer (row : Row l) (table : List Nat) (outer : TypeExpr) (s : Pattern) (path : Path)
    (focus : Pattern) (store : Store O) (o : O) (k : EquationStore Tree) (can : Write O → Bool) (v : Pattern) : Prop :=
  let c := row.code
  let hc := c.headsAt table
  ∃ obj, WorldObjects.object? l outer s = some obj ∧
    o ∈ store.live ∧ store.label o = WorldObjects.tree table obj ∧ ground.Models (a := ()) (b := ()) () k ∧
    ∃ context redex B,
      PartTransfer.atAs? (toFamily (embed obj)) path ([],row.sort) = some (context,redex) ∧ readback (toListSchema redex) = focus ∧
      c.generated.identity ∉ support B ∧
      instantiate (ContextualBinding.answer c.generated.identity B) (toFamily c.input.compiled.term) = redex ∧
      let target := instantiate (ContextualBinding.answer c.generated.identity B) (toFamily (outputTerm c.input c.output))
      can (.put (o,EvaluationScopedRootRule.physicalPath hc context) (coded hc target)) = true ∧
      readback (toListSchema (fillContext context target)) = v

theorem Row.answer_iff (row : Row l) (table : List Nat) (outer : TypeExpr) (s : Pattern) (path : Path)
    (focus : Pattern) (store : Store O) (o : O) (k : EquationStore Tree) (can : Write O → Bool) (v : Pattern) :
    ((row.tryAt table outer s path focus store o k can).map (fun h => h.event.answer)) = some v ↔
      row.Answer table outer s path focus store o k can v := by
  let c := row.code
  cases parsed : WorldObjects.object? l outer s with
  | none => simp [Row.tryAt,Row.Answer,parsed]
  | some obj =>
    have word : ((row.tryAt table outer s path focus store o k can).map (fun h => h.event.answer)) = some v ↔
        ∃ e, c.fireAt? table (toFamily (embed obj)) path focus store o k can = some e ∧ e.answer = v := by
      unfold Row.tryAt Row.atObject
      rw [parsed]
      cases h : c.fireAt? table (toFamily (embed obj)) path focus store o k can with
      | none => simp [c] at h; simp [h]
      | some e => simp [c] at h; simp [h]
    rw [word,c.fireAt_exact]
    simp only [Row.Answer,parsed,Option.some.injEq,exists_eq_left']
    have shared : coded (c.headsAt table) (toFamily (embed obj)) = WorldObjects.tree table obj := WorldObjects.shared_tree table _ obj
    rw [shared]
    apply and_congr_right ; intro _
    apply and_congr_right ; intro _
    apply and_congr_right ; intro _
    constructor
    · rintro ⟨ctx,red,u,at_,selected,step,grant,end_⟩
      obtain ⟨B,absent,input,output⟩ := (EvaluationScopedSchemaInstantiation.contracts_iff c.extraction red u).mp step
      exact ⟨ctx,red,B,at_,selected,absent,input,output ▸ grant,output ▸ end_⟩
    · rintro ⟨ctx,red,B,at_,selected,absent,input,grant,end_⟩
      exact ⟨ctx,red,_,at_,selected,(EvaluationScopedSchemaInstantiation.contracts_iff c.extraction red _).mpr
        ⟨B,absent,input,rfl⟩,grant,end_⟩

/-- A missing result and two equal results occupy distinct positions in
this relation. The only erasure is at final observation. -/
def Menu {α β : Type} (answer : α → β → Prop) (rows : List α) (word : List β) : Prop :=
  ∃ bits : List (Option β), List.Forall₂ (fun row opt => ∀ v, opt = some v ↔ answer row v) rows bits ∧ bits.filterMap id = word

private theorem menu_exact {α β : Type} (answer : α → β → Prop) (read : α → Option β)
    (exact_ : ∀ a v, read a = some v ↔ answer a v) (xs : List α) (word : List β) :
    Menu answer xs word ↔ xs.filterMap read = word := by
  constructor
  · rintro ⟨ys,rel,rfl⟩
    induction rel with
    | nil => rfl
    | @cons a opt xs ys prop rest ih =>
      have same : read a = opt := Option.ext (fun v => (exact_ a v).trans (prop v).symm)
      simp only [List.filterMap_cons,same,id_eq,ih]
  · rintro rfl
    refine ⟨xs.map read,?_,by simp⟩
    induction xs with
    | nil => exact .nil
    | cons a xs ih => exact .cons (exact_ a) ih

theorem Compiled.ordered_answers (p : Compiled) (table : List Nat) (outer : TypeExpr) (s : Pattern) (store : Store O)
    (o : O) (k : EquationStore Tree) (can : Write O → Bool) {path : Path} {focus : Pattern}
    (selected : select p.machine s = .redex path focus) (word : List Pattern) :
    Menu (fun row : Row (effective p.machine.language) => row.Answer table outer s path focus store o k can) p.rows word ↔
      (p.events table outer s store o k can).map (fun h => h.event.answer) = word := by
  rw [menu_exact _ _ (fun row => row.answer_iff table outer s path focus store o k can)]
  simp [Compiled.event_rows,selected,List.map_filterMap]

#print axioms Compiled.ordered_answers
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
