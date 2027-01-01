module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedSession
public import Mettapedia.GSLT.Compilation.EvaluationScopedSchemaInstantiation

/-! # Exact event provenance in the compiled evaluation loop

A successful machine event identifies its source ordinal, the strategy's
guest port, both physical addresses and one actual firing in the returned
store. Installation and execution preserve a fixed symbol vocabulary.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open ScopedElaboration.SchemaElaboration
open ScopedEncoding (fillContext)
open EvaluationScopedSchemaTerms (toFamily toListSchema)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open ScopedHeapTransfer (coded)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {l : LanguageDef.Source} {n : Fin l.rewrites.length} {ty outer : TypeExpr} (c : Program l n ty)
variable {O : Type} [DecidableEq O]

theorem Program.physical_event (table : List Nat) (s : Object c outer) (at_ : Path) (selected : Pattern)
    (store : Store O) (o : O) (k : EquationStore Tree) (can : Write O → Bool) {e : Event O}
    (hit : c.fireAt? table s at_ selected store o k can = some e) :
    let hc := c.headsAt table
    ∃ ctx redex q, PartTransfer.atAs? s at_ ([],ty) = some (ctx,redex) ∧ readback (toListSchema redex) = selected ∧
      EvaluationScopedRootRule.issue? hc c.generated.rule redex = some q ∧
      e.writePort = EvaluationScopedRootRule.physicalPath hc ctx ∧
      e.readPort = e.writePort ++ EvaluationScopedRootRule.physicalPath hc q.context ∧
      e.answer = readback (toListSchema (fillContext ctx q.result)) ∧
      can (.put (o,e.writePort) (coded hc q.result)) = true ∧
      e.state = Interchange.state () (k ++ [(coded hc redex,coded hc redex),(coded hc q.read,coded hc q.read)])
          {store with label := Function.update store.label o (coded hc (fillContext ctx q.result))} ∧
      Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts RulePositions.anywhere {clauses := {q.clause hc redex}})
        ground (Interchange.state () k store) e.state can := by
  intro hc
  by_cases gate : o ∈ store.live ∧ store.label o = coded hc s ∧ consistent? k = true
  · have guard' : o ∈ store.live ∧ store.label o = coded (c.headsAt table) s ∧ consistent? k = true := gate
    simp only [Program.fireAt?,guard,ite_eq_left guard',Option.pure_def,Option.bind_eq_bind,Option.bind_some] at hit
    obtain ⟨⟨ctx,redex⟩,atCut,next⟩ := Option.bind_eq_some_iff.mp hit
    by_cases good : readback (toListSchema redex) = selected
    · simp only [good,ite_true,Option.bind_some] at next
      obtain ⟨q,issued,last⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨after_,physical,final⟩ := Option.bind_eq_some_iff.mp last
      obtain rfl := Option.some.inj final
      have src : store.label o = coded hc (fillContext ctx redex) := (PartTransfer.checked_readback _ _ _ atCut).symm ▸ gate.2.1
      have ok := (consistent_iff k).mp gate.2.2
      have cmd := (EvaluationScopedRootRule.dispatch_at hc c.generated.rule ctx issued store o gate.1 src k ok).2 can
      rw [cmd] at physical
      split at physical
      · rename_i grant
        obtain rfl := Option.some.inj physical
        exact ⟨ctx,redex,q,atCut,good,issued,rfl,rfl,rfl,grant,rfl,
          EvaluationScopedRootRule.publish_at hc c.generated.rule ctx issued store o gate.1 src k ok can grant⟩
      · contradiction
    · simp [good] at next
  · have denied : ¬(o ∈ store.live ∧ store.label o = coded (c.headsAt table) s ∧ consistent? k = true) := gate
    simp [Program.fireAt?,guard,denied] at hit

theorem Compiled.event_origin (p : Compiled) (table : List Nat) (outer : TypeExpr) (s : Pattern) (store : Store O)
    (o : O) (k : EquationStore Tree) (can : Write O → Bool) (hit : Occurrence O) :
    hit ∈ p.events table outer s store o k can ↔
      ∃ path focus, select p.machine s = .redex path focus ∧
        ∃ row ∈ p.rows, ∃ t, WorldObjects.object? (effective p.machine.language) outer s = some t ∧
          row.code.fireAt? table (toFamily (embed t)) path focus store o k can = some hit.event ∧
          hit.ordinal = row.ordinal.val ∧ hit.sort = row.sort := by
  cases h : select p.machine s with
  | value | blocked => simp [Compiled.event_rows,h]
  | redex path focus =>
    rw [Compiled.event_rows,h,List.mem_filterMap]
    constructor
    · rintro ⟨row,present,ok⟩
      obtain ⟨t,reified,next⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨event,fired,last⟩ := Option.bind_eq_some_iff.mp next
      obtain rfl := Option.some.inj last
      exact ⟨path,focus,rfl,row,present,t,reified,fired,rfl,rfl⟩
    · rintro ⟨q,f,chosen,row,present,t,reified,fired,ordinal,sort⟩
      cases chosen
      refine ⟨row,present,Option.bind_eq_some_iff.mpr ⟨t,reified,Option.bind_eq_some_iff.mpr ⟨hit.event,fired,?_⟩⟩⟩
      cases hit with
      | mk j ty e => simp_all

#print axioms Program.physical_event
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
