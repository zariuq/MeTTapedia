module

public import Mettapedia.GSLT.Compilation.EvaluationScopedFocusReadback
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedTrace

/-! # Physical result readback in the original evaluation context

A successful sort check at the port selects the same typed context as the
source traversal. Filling that context with the contracted body therefore
restores the very source frames that chose the operand.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open ScopedElaboration.SchemaElaboration ScopedElaboration.TargetReification
open ScopedEncoding (Scope BindingContext fillContext)
open EvaluationScopedSchemaTerms (object toListSchema)
open EvaluationScopedSchemaInstantiation (address locate_fill)
open Control.AuthoredEvaluation (Spec)
open Mettapedia.Machines.Refocusing (Context)

private theorem checked_frame {S : Signature} [DecidableEq S.Srt] {a b wanted : Scope S}
    (c : BindingContext S a b) (v : Term S a.1 a.2) (f : BindingContext S wanted b) (u : Term S wanted.1 wanted.2)
    (test : PartTransfer.atAs? (fillContext c v) (address c) wanted = some (f,u))
    (property : ∀ {hole}, BindingContext S hole b → Prop) (original : property c) : property f := by
  simp only [PartTransfer.atAs?,locate_fill,Option.bind_eq_bind,Option.bind_some] at test
  split at test
  · rename_i same
    cases same
    cases Option.some.inj test
    exact original
  · contradiction

variable {l : LanguageDef.Source} {n : Fin l.rewrites.length} {ty : TypeExpr} (c : Program l n ty)
variable {s : Spec} {k} (ctx : Context s.declaration.signature () k) {root : String}
variable (obj : Term (signatureOf l) [] (.base root)) (typed : CanonicalObject obj) (focus : Pattern)
    (source : erase obj = ctx.plug focus)

include typed source

/-- The check which dispatches the generated row also identifies its
return continuation, for all replacements of the selected sort. -/
theorem checked_plug (base : EvaluationMachineLowering.BaseSlotsFor l s)
    {f : BindingContext (FamilySignature c) ([],ty) ([],.base root)} {u : Object c ty}
    (found : PartTransfer.atAs? (object obj) (PositionedEvaluation.shell s.declaration ctx).path ([],ty) = some (f,u)) :
    ∀ v, readback (toListSchema (fillContext f v)) = ctx.plug (readback (toListSchema v)) := by
  obtain ⟨cut⟩ := EvaluationScopedFocusReadback.context_cut (r := l.rewrites.get n) (d := c.input.spec)
    base ctx obj typed focus source
  rw [←cut.path,←cut.rebuilt] at found
  exact checked_frame cut.context (object cut.child) f u found
    (fun {_} context => ∀ v, readback (toListSchema (fillContext context v)) = ctx.plug (readback (toListSchema v))) cut.replace

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

/-- Each successful, authorized addressed firing restores the independent
guest evaluation context around its readback, even across mixed sorts. -/
theorem Program.restores_context (base : EvaluationMachineLowering.BaseSlotsFor l s)
    {O : Type} [DecidableEq O] (table : List Nat) (store : Store O) (o : O) (history : EquationStore Tree)
    (can : Write O → Bool) {e : Event O}
    (fired : c.fireAt? table (object obj) (PositionedEvaluation.shell s.declaration ctx).path focus
      store o history can = some e) :
    ∃ redex q, readback (toListSchema redex) = focus ∧
      EvaluationScopedRootRule.issue? (c.headsAt table) c.generated.rule redex = some q ∧
      e.answer = ctx.plug (readback (toListSchema q.result)) := by
  obtain ⟨f,u,q,atPort,view,issued,_,_,returned,_⟩ :=
    c.physical_event table (object obj) _ focus store o history can fired
  exact ⟨u,q,view,issued,returned.trans (checked_plug c ctx obj typed focus source base atPort q.result)⟩

#print axioms Program.restores_context
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
