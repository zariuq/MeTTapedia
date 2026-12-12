module

public import Mettapedia.GSLT.Compilation.EvaluationScopedRootRule
public import Mettapedia.GSLT.Compilation.EvaluationScopedPortDispatch

/-! # Exact publication of a scoped root proposal with a live write grant

The dispatcher receives an occurrence and the inner port read by the
scoped rule. Its actual issue operation returns a unique updated store on
a grant and refuses on a denial. The admission proof checks both live reads.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedRootRule
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open RuleDomains.ClosedValues (ground)
open ScopedHeapTransfer (coded)
open RulePositions (anywhere anywhere_exact)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
abbrev E := Extensions.identity.{0,0,0,0} ground
variable {S : Signature} {V : Type} {d : V → MetaArity S} {x : V} {A Γ Θ : Ctx S} {i : S.Srt}
variable {O : Type} (hc : Presentation.Intrinsic.HeadPresentation (ScopedRuleUse.Ext S d))

def Ticket.proposal (q : Ticket d x A Γ i) (o : O) : RuleDispatch.Proposal E O () () :=
  EvaluationScopedPortDispatch.proposal (o,physicalPath hc q.context) (o,[])

variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O] (r : Rule d x A Γ Θ i)

theorem commit_exact {s : Term (ScopedRuleUse.Ext S d) A i} {q : Ticket d x A Γ i} (accepted : issue? hc r s = some q)
    (st : Store O) (o : O) (live : o ∈ st.live) (original : st.label o = coded hc s)
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k) :
    let before := Interchange.state () k st
    let es := [(coded hc s,coded hc s),(coded hc q.read,coded hc q.read)]
    let after_ := Interchange.state () (k ++ es) {st with label := Function.update st.label o (coded hc q.result)}
    RuleDispatch.Admitted ground anywhere none before (q.clause hc s) (q.proposal hc o) ∧
      ∀ can : Write O → Bool, RuleDispatch.issue? ground anywhere can before (q.clause hc s) (q.proposal hc o) =
        if can (.put (o,[]) (coded hc q.result)) then some after_ else none := by
  intro before es after_
  let src : Address O := (o,physicalPath hc q.context)
  let dst : Address O := (o,[])
  obtain ⟨_,_,_,_,_,_,proper,_,_⟩ := (issue_iff hc r).mp accepted
  have separate : src ≠ dst := fun eq => (proper_iff hc q.context).mp proper (congrArg Prod.snd eq)
  have read : RulePositions.probe anywhere (st.label src.1) src.2 = some (coded hc q.read) := by
    change RulePositions.probe anywhere (st.label o) _ = _
    rw [original]; exact observed_body hc r accepted
  have old : RulePositions.probe anywhere (st.label dst.1) dst.2 = some (coded hc s) := by
    change RulePositions.probe anywhere (st.label o) [] = _
    rw [original,anywhere_exact]; rfl
  exact EvaluationScopedPortDispatch.dispatch_exact st src dst (coded hc q.read) (coded hc s) (coded hc q.result)
    (coded hc q.result) k valid live live separate read old (.root _ _)

#print axioms commit_exact
end Mettapedia.GSLT.Compilation.EvaluationScopedRootRule
