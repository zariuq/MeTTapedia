module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedMachine

/-! # A persistent Transform store for the generated evaluation machine

Every initial object is checked at its submitted sort. The loader chooses
one symbol table for all initial objects and all source clauses. Subsequent
firings retain that table and carry forward the actual physical knowledge.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

abbrev Inputs := List (TypeExpr × Pattern)
structure Session (p : Compiled) where
  table : List Nat
  objects : Inputs
  store : Store Nat
  knowledge : EquationStore Tree

/-- Reify the initial objects, intern rule and object symbols together, and
allocate one store occurrence per input, including equal inputs. -/
def WorldObjects.loadStore? (l : LanguageDef.Source) (ruleSymbols : List Nat) (inputs : Inputs) :
    Option (List Nat × Store Nat) := do
  let terms ← inputs.mapM fun pair => (WorldObjects.object? l pair.1 pair.2).map
    (fun t => (⟨pair.1,t⟩ : (s : TypeExpr) × Mettapedia.OSLF.Binding.Term (signatureOf l) [] s))
  let table := (ruleSymbols ++ terms.flatMap (fun x => WorldObjects.symbols x.2)).eraseDups
  let labels := terms.map (fun x => WorldObjects.tree table x.2)
  return (table,⟨Finset.range labels.length,fun o => labels[o]?.getD (.leaf [])⟩)

def Compiled.load? (p : Compiled) (inputs : Inputs) : Option (Session p) := do
  let (table,store) ← WorldObjects.loadStore? (effective p.machine.language) (p.rows.flatMap Row.symbols) inputs
  return ⟨table,inputs,store,[]⟩

/-- The selected data occurrence is passed to the dispatcher. Filtering
by source ordinal or deduplicating equal reducts is up to the query. -/
def Session.offers {p : Compiled} (w : Session p) (o : Nat) (can : Write Nat → Bool) : List (Occurrence Nat) :=
  match w.objects[o]? with
  | none => []
  | some (sort,s) => p.events w.table sort s w.store o w.knowledge can

def Session.advance {p : Compiled} (w : Session p) (o : Nat) (can : Write Nat → Bool) : List (Occurrence Nat × Session p) :=
  match w.objects[o]? with
  | none => []
  | some (sort,_) => (w.offers o can).map fun hit =>
    (hit,⟨w.table,w.objects.set o (sort,hit.event.answer),⟨hit.event.state.present,hit.event.state.label⟩,hit.event.state.knowledge⟩)

theorem Session.advance_iff {p : Compiled} (w : Session p) (o : Nat) (can : Write Nat → Bool) (hit : Occurrence Nat)
    (next : Session p) : (hit,next) ∈ w.advance o can ↔
      ∃ sort term, w.objects[o]? = some (sort,term) ∧ hit ∈ w.offers o can ∧
        next = ⟨w.table,w.objects.set o (sort,hit.event.answer),⟨hit.event.state.present,hit.event.state.label⟩,hit.event.state.knowledge⟩ := by
  cases h : w.objects[o]? with
  | none => simp [Session.advance,h]
  | some pair =>
    rcases pair with ⟨sort,term⟩
    simp [Session.advance,h,Prod.ext_iff,eq_comm]

end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
