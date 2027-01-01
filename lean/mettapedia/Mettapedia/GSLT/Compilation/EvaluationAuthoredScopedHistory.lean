module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRunLaws

/-! # Replaying scoped firings from consistent observation histories

Each admitted ticket appends the two reads. The same candidate chosen with
another consistent prior history has the same ports, permission, reduct and
store edit. Its resulting history retains the new prefix. No permutation
or deduplication of observation equations is performed.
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

def Event.withPrefix (prior replacement : EquationStore Tree) (e : Event O) : Event O :=
  {e with state := {e.state with knowledge := replacement ++ e.state.knowledge.drop prior.length}}

theorem Program.history (table : List Nat) (s : Object c outer) (path : Path) (focus : Pattern)
    (store : Store O) (o : O) (k k' : EquationStore Tree) (ok : consistent? k = true) (ok' : consistent? k' = true)
    (can : Write O → Bool) :
    c.fireAt? table s path focus store o k' can =
      (c.fireAt? table s path focus store o k can).map (Event.withPrefix k k') := by
  let hc := c.headsAt table
  by_cases live : o ∈ store.live ∧ store.label o = coded (c.headsAt table) s
  · have g1 : o ∈ store.live ∧ store.label o = coded (c.headsAt table) s ∧ consistent? k = true := ⟨live.1,live.2,ok⟩
    have g2 : o ∈ store.live ∧ store.label o = coded (c.headsAt table) s ∧ consistent? k' = true := ⟨live.1,live.2,ok'⟩
    simp only [Program.fireAt?,guard,ite_eq_left g1,ite_eq_left g2,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
    cases at_ : PartTransfer.atAs? s path ([],ty) with
    | none => rfl
    | some cut =>
      obtain ⟨ctx,redex⟩ := cut
      by_cases good : readback (toListSchema redex) = focus
      · simp only [good,ite_true,Option.bind_some]
        cases offered : EvaluationScopedRootRule.issue? (c.headsAt table) c.generated.rule redex with
        | none => rfl
        | some q =>
          have src : store.label o = coded hc (fillContext ctx redex) := (PartTransfer.checked_readback _ _ _ at_).symm ▸ live.2
          have a := (EvaluationScopedRootRule.dispatch_at (c.headsAt table) c.generated.rule ctx offered store o live.1 src k ((consistent_iff _).mp ok)).2 can
          have b := (EvaluationScopedRootRule.dispatch_at (c.headsAt table) c.generated.rule ctx offered store o live.1 src k' ((consistent_iff _).mp ok')).2 can
          simp only [Option.bind_some,a,b]
          split <;> simp [Event.withPrefix,Interchange.state]
      · simp [good]
  · have bad (prior : EquationStore Tree) : ¬(o ∈ store.live ∧ store.label o = coded (c.headsAt table) s ∧ consistent? prior = true) :=
      fun h => live ⟨h.1,h.2.1⟩
    simp [Program.fireAt?,guard,bad]

def Occurrence.withPrefix (k k' : EquationStore Tree) (hit : Occurrence O) : Occurrence O :=
  {hit with event := hit.event.withPrefix k k'}

theorem Compiled.history (p : Compiled) (table : List Nat) (outer : TypeExpr) (s : Pattern) (store : Store O)
    (o : O) (k k' : EquationStore Tree) (ok : consistent? k = true) (ok' : consistent? k' = true) (can : Write O → Bool) :
    p.events table outer s store o k' can = (p.events table outer s store o k can).map (Occurrence.withPrefix k k') := by
  cases h : select p.machine s with
  | value | blocked => simp [Compiled.event_rows,h]
  | redex path focus =>
    simp only [Compiled.event_rows,h,List.map_filterMap]
    apply List.filterMap_congr
    intro row _
    unfold Row.tryAt Row.atObject
    cases t : WorldObjects.object? (effective p.machine.language) outer s with
    | none => rfl
    | some obj =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Function.comp_apply]
      rw [row.code.history table (toFamily (embed obj)) path focus store o k k' ok ok' can]
      cases row.code.fireAt? table (toFamily (embed obj)) path focus store o k can <;> rfl

#print axioms Compiled.history
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
