module

public import Mettapedia.GSLT.Compilation.EvaluationScopedRootCommit

/-! # Publishing a scoped contraction at a selected enclosing machine port

The take/make belongs to the selected redex. The body's retained read
is strictly inside that redex. The surrounding binding context and every
other occurrence survive. A write permission for the root of the object
does not by itself authorize a different inner address.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedRootRule
open Mettapedia.OSLF.Binding
open ScopedEncoding (BindingContext fillContext)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open RulePositions (anywhere anywhere_exact)
open ScopedHeapTransfer (coded lowerContext lower_fill)
open ClosedValues (ground)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {S : Signature} {V : Type} {d : V → MetaArity S} {x : V} {A Γ Θ : Ctx S} {i : S.Srt}
variable [DecidableEq S.Srt] [DecidableEq V]
variable (hc : Presentation.Intrinsic.HeadPresentation (ScopedRuleUse.Ext S d))
variable (r : Rule d x A Γ Θ i) {z : ScopedEncoding.Scope (ScopedRuleUse.Ext S d)}
variable (c : BindingContext (ScopedRuleUse.Ext S d) (A,i) z)

private theorem appended (tree : Tree) (outer inner : Path) :
    part? tree (outer ++ inner) = (part? tree outer).bind (fun t => part? t inner) := by
  induction outer generalizing tree with
  | nil => rfl
  | cons p ps ih =>
    cases tree with
    | leaf => rfl
    | node tag fields =>
      simp only [List.cons_append,part?]
      cases fields[p]? <;> simp [ih]

omit [DecidableEq V] [DecidableEq S.Srt] in
theorem see_fill (s : Term (ScopedRuleUse.Ext S d) A i) :
    part? (coded hc (fillContext c s)) (physicalPath hc c) = some (coded hc s) := by
  unfold coded
  rw [←lower_fill]
  exact BinderHeap.focus_exact ..

def Ticket.atPort {O : Type} (q : Ticket d x A Γ i) (o : O) :=
  EvaluationScopedPortDispatch.proposal (o,physicalPath hc c ++ physicalPath hc q.context) (o,physicalPath hc c)

/-- A scoped rule can publish deep within a typed term. The two
observations still contribute their own data equations. -/
theorem dispatch_at {s : Term (ScopedRuleUse.Ext S d) A i} {q : Ticket d x A Γ i}
    (issued : issue? hc r s = some q) {O : Type} [DecidableEq O] (store : Store O) (o : O)
    (live : o ∈ store.live) (original : store.label o = coded hc (fillContext c s))
    (k : EquationStore Tree) (ok : ground.Models (a := ()) (b := ()) () k)
    :
    let before := Interchange.state () k store
    let final := Interchange.state () (k ++ [(coded hc s,coded hc s),(coded hc q.read,coded hc q.read)])
      {store with label := Function.update store.label o (coded hc (fillContext c q.result))}
    RuleDispatch.Admitted ground anywhere none before (q.clause hc s) (q.atPort hc c o) ∧
      ∀ can : Write O → Bool, RuleDispatch.issue? ground anywhere can before (q.clause hc s) (q.atPort hc c o) =
        if can (.put (o,physicalPath hc c) (coded hc q.result)) then some final else none := by
  intro before final
  let src : Address O := (o,physicalPath hc c ++ physicalPath hc q.context)
  let dst : Address O := (o,physicalPath hc c)
  apply EvaluationScopedPortDispatch.dispatch_exact store src dst (coded hc q.read) (coded hc s) (coded hc q.result)
    (coded hc (fillContext c q.result)) k ok live live
  · intro equality
    have same := congrArg Prod.snd equality
    have inner : physicalPath hc q.context = [] := List.append_right_eq_self.mp same
    have proper := (issue_iff hc r).mp issued
    obtain ⟨_,_,_,_,_,_,present,_,_⟩ := proper
    exact (proper_iff hc q.context).mp present inner
  · change RulePositions.probe anywhere (store.label o) _ = _
    rw [original,anywhere_exact,appended,see_fill,Option.bind_some]
    exact (anywhere_exact ..) ▸ observed_body hc r issued
  · change RulePositions.probe anywhere (store.label o) _ = _
    rw [original,anywhere_exact,see_fill]
  · change Edit (store.label o) _ _ _
    rw [original]; unfold coded; rw [←lower_fill,←lower_fill]
    exact BinderHeap.edit_exact ..

theorem publish_at {s : Term (ScopedRuleUse.Ext S d) A i} {q : Ticket d x A Γ i}
    (issued : issue? hc r s = some q) {O : Type} [DecidableEq O] (store : Store O) (o : O)
    (live : o ∈ store.live) (original : store.label o = coded hc (fillContext c s))
    (k : EquationStore Tree) (ok : ground.Models (a := ()) (b := ()) () k)
    (can : Write O → Bool) (grant : can (.put (o,physicalPath hc c) (coded hc q.result)) = true) :
    Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts anywhere {clauses := {q.clause hc s}}) ground
      (Interchange.state () k store)
      (Interchange.state () (k ++ [(coded hc s,coded hc s),(coded hc q.read,coded hc q.read)])
        {store with label := Function.update store.label o (coded hc (fillContext c q.result))}) can := by
  obtain ⟨adm,executes⟩ := dispatch_at hc r c issued store o live original k ok
  have firing := executes can
  rw [ite_eq_left grant] at firing
  apply (RuleDispatch.clause_step_iff ground RulePositions.anywhere _ can _ _).mpr
  exact ⟨q.clause hc s,rfl,q.atPort hc c o,adm,firing⟩

#print axioms dispatch_at

#print axioms publish_at
end Mettapedia.GSLT.Compilation.EvaluationScopedRootRule
