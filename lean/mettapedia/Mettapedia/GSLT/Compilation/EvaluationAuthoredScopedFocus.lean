module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedCommit
public import Mettapedia.GSLT.Compilation.EvaluationScopedFocusedCommit

/-! # Exact addressed observations at a live evaluation port

A call identifies the redex selected in the guest evaluation. Its typed
cut must agree with the selection. The resulting proposal reads the body
inside that redex and rewrites just the redex at its physical address.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open ScopedElaboration.SchemaElaboration
open ScopedElaboration.TargetReification (reifyTarget?)
open EvaluationScopedSchemaTerms (toFamily toListSchema)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open ScopedHeapTransfer (coded)
open ScopedEncoding (BindingContext fillContext)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
local instance : DecidableEq Tree := Interchange.Ground.structuralEq

variable {l : LanguageDef.Source} {n : Fin l.rewrites.length} {ty outer : TypeExpr} (c : Program l n ty)
abbrev FamilySignature (c : Program l n ty) := EvaluationScopedSchemaTerms.Family (signatureOf l)
  (ScopedElaboration.metaArities (l.rewrites.get n) c.input.spec)
abbrev Object (c : Program l n ty) (t : TypeExpr) := Term (FamilySignature c) [] t

structure Event (O : Type) where
  readPort : Path
  writePort : Path
  answer : Pattern
  state : State ClosedValues.T O

variable {O : Type} [DecidableEq O]

def Program.fireAt? (table : List Nat) (s : Object c outer) (at_ : Path) (selected : Pattern)
    (store : Store O) (o : O) (k : EquationStore Tree) (can : Write O → Bool) : Option (Event O) := do
  let hc := c.headsAt table
  guard (o ∈ store.live ∧ store.label o = coded hc s ∧ consistent? k = true)
  let (ctx,redex) ← PartTransfer.atAs? s at_ ([],ty)
  guard (readback (toListSchema redex) = selected)
  let q ← EvaluationScopedRootRule.issue? hc c.generated.rule redex
  let next ← RuleDispatch.issue? ground RulePositions.anywhere can (Interchange.state () k store)
    (q.clause hc redex) (q.atPort hc ctx o)
  let path := EvaluationScopedRootRule.physicalPath hc ctx
  return ⟨path ++ EvaluationScopedRootRule.physicalPath hc q.context,path,
    readback (toListSchema (fillContext ctx q.result)),next⟩

/-- All candidate outputs at this selected port are exactly its permitted
source contractions with the enclosing context restored. -/
theorem Program.fireAt_exact (table : List Nat) (s : Object c outer) (at_ : Path) (selected : Pattern)
    (store : Store O) (o : O) (k : EquationStore Tree) (can : Write O → Bool) (v : Pattern) :
    (∃ e, c.fireAt? table s at_ selected store o k can = some e ∧ e.answer = v) ↔
      o ∈ store.live ∧ store.label o = coded (c.headsAt table) s ∧ ground.Models (a := ()) (b := ()) () k ∧
        ∃ ctx redex t, PartTransfer.atAs? s at_ ([],ty) = some (ctx,redex) ∧ readback (toListSchema redex) = selected ∧
          EvaluationScopedRootRule.Contracts c.generated.rule redex t ∧
          can (.put (o,EvaluationScopedRootRule.physicalPath (c.headsAt table) ctx) (coded (c.headsAt table) t)) = true ∧
          readback (toListSchema (fillContext ctx t)) = v := by
  let hc := c.headsAt table
  by_cases admitted : o ∈ store.live ∧ store.label o = coded hc s ∧ consistent? k = true
  · obtain ⟨live,sees,valid⟩ := admitted
    have ok := (consistent_iff k).mp valid
    have seen : store.label o = coded (c.headsAt table) s := sees
    have gate : o ∈ store.live ∧ store.label o = coded (c.headsAt table) s ∧ consistent? k = true := ⟨live,seen,valid⟩
    simp only [Program.fireAt?,guard,ite_eq_left gate,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
    simp only [live,seen,ok,eq_self,true_and]
    constructor
    · rintro ⟨e,hit,rfl⟩
      obtain ⟨⟨ctx,redex⟩,atCut,next⟩ := Option.bind_eq_some_iff.mp hit
      by_cases good : readback (toListSchema redex) = selected
      · simp only [good,ite_true,Option.bind_some] at next
        obtain ⟨q,issued,last⟩ := Option.bind_eq_some_iff.mp next
        obtain ⟨w,physical,end_⟩ := Option.bind_eq_some_iff.mp last
        have src : store.label o = coded hc (fillContext ctx redex) :=
          (PartTransfer.checked_readback _ _ _ atCut).symm ▸ sees
        have cmd := (EvaluationScopedRootRule.dispatch_at hc c.generated.rule ctx issued store o live src k ok).2 can
        rw [cmd] at physical
        split at physical
        · exact ⟨ctx,redex,q.result,atCut,good,(EvaluationScopedRootRule.results_exact hc c.generated.rule _ _).mp
            ⟨q,issued,rfl⟩,by assumption,congrArg Event.answer (Option.some.inj end_)⟩
        · contradiction
      · simp [good] at next
    · rintro ⟨ctx,redex,t,atCut,good,step,grant,rfl⟩
      obtain ⟨q,issued,rfl⟩ := (EvaluationScopedRootRule.results_exact hc c.generated.rule _ _).mpr step
      have src : store.label o = coded hc (fillContext ctx redex) :=
        (PartTransfer.checked_readback _ _ _ atCut).symm ▸ sees
      have allowed : can (.put (o,EvaluationScopedRootRule.physicalPath hc ctx) (coded hc q.result)) = true := grant
      have cmd := (EvaluationScopedRootRule.dispatch_at hc c.generated.rule ctx issued store o live src k ok).2 can
      rw [ite_eq_left allowed] at cmd
      let path := EvaluationScopedRootRule.physicalPath hc ctx
      let final := Interchange.state () (k ++ [(coded hc redex,coded hc redex),(coded hc q.read,coded hc q.read)])
        {store with label := Function.update store.label o (coded hc (fillContext ctx q.result))}
      let e : Event O := ⟨path ++ EvaluationScopedRootRule.physicalPath hc q.context,path,
        readback (toListSchema (fillContext ctx q.result)),final⟩
      refine ⟨e,Option.bind_eq_some_iff.mpr ⟨(ctx,redex),atCut,?_⟩,rfl⟩
      simp only [good,ite_true,Option.bind_some]
      exact Option.bind_eq_some_iff.mpr ⟨q,issued,Option.bind_eq_some_iff.mpr ⟨final,cmd,rfl⟩⟩
  · constructor
    · rintro ⟨e,h,_⟩; simp [Program.fireAt?,guard,hc] at admitted h; grind
    · rintro ⟨live,sees,ok,_⟩; exact False.elim (admitted ⟨live,sees,(consistent_iff k).mpr ok⟩)

#print axioms Program.fireAt_exact
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
