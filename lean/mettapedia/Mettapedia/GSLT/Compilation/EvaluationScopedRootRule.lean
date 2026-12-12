module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiring
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckInterchange

/-! # Lowering a single contextual body occurrence to an addressed root firing

A declaration gives the rigid shape around its source port, the binding
arguments of its one metavariable, and its use beneath a destination context.
The destination is built in private. Only the original root must be live.
The issued clause reads its proper inner body and remakes the enclosing root.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedRootRule
open Mettapedia.OSLF.Binding
open ContextualFamily (Assignment)
open ScopedEncoding (BindingContext fillContext)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open RulePositions (anywhere probe anywhere_exact)
open ScopedHeapTransfer (coded lowerContext lower_fill)
open RuleDomains.ClosedValues (ground)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

variable {S : Signature} {V : Type} {d : V → MetaArity S} {x : V} {A Γ Θ : Ctx S} {i : S.Srt}

/-- All the displayed binders are taken from the signature. The left
template supplies only the surrounding constructors and rigid siblings;
its content at the specified hole is ignored. -/
structure Rule {S : Signature} {V : Type} (d : V → MetaArity S) (x : V)
    (A Γ Θ : Ctx S) (i : S.Srt) where
  left : Term (ScopedRuleUse.Ext S d) A i
  site : List Nat
  right : BindingContext (ScopedRuleUse.Ext S d) (Θ,(d x).2) (A,i)
  capture : PartTransfer.Spine (ScopedRuleUse.Ext S d) (d x).1 Γ
  use : PartTransfer.Spine (ScopedRuleUse.Ext S d) (d x).1 Θ

structure Ticket {S : Signature} {V : Type} (d : V → MetaArity S) (x : V) (A Γ : Ctx S) (i : S.Srt) where
  context : BindingContext (ScopedRuleUse.Ext S d) (Γ,(d x).2) (A,i)
  read : Term (ScopedRuleUse.Ext S d) Γ (d x).2
  result : Term (ScopedRuleUse.Ext S d) A i

variable [DecidableEq S.Srt] [DecidableEq V]
variable (hc : Presentation.Intrinsic.HeadPresentation (ScopedRuleUse.Ext S d)) (r : Rule d x A Γ Θ i)

def physicalPath {z w : ScopedEncoding.Scope (ScopedRuleUse.Ext S d)} (ctx : BindingContext (ScopedRuleUse.Ext S d) z w) : List Nat :=
  (BinderHeap.shell (lowerContext hc ctx)).path

/-- A proper hole is reached through at least one source constructor. -/
def proper {J : Signature} {a b : ScopedEncoding.Scope J} (ctx : BindingContext J a b) : Bool := by
  cases ctx with
  | nil => exact false
  | cons => exact true

omit [DecidableEq S.Srt] [DecidableEq V] in
theorem proper_iff {a b : ScopedEncoding.Scope (ScopedRuleUse.Ext S d)}
    (ctx : BindingContext (ScopedRuleUse.Ext S d) a b) : proper ctx = true ↔ physicalPath hc ctx ≠ [] := by
  cases ctx with
  | nil => exact iff_of_false Bool.false_ne_true (fun h => h rfl)
  | cons prev frame => cases frame; exact iff_of_true rfl (by intro eq; cases eq)

/-- Independent source meaning. The body must match its declared capture
in the source context; its instantiated use is placed in the right context. -/
def Contracts (s t : Term (ScopedRuleUse.Ext S d) A i) : Prop :=
  ∃ lhs dummy ctx body, ∃ (sel : VariableArguments r.capture), ∃ abstractBody,
    PartTransfer.atAs? r.left r.site (Γ,(d x).2) = some (lhs,dummy) ∧
    PartTransfer.atAs? s r.site (Γ,(d x).2) = some (ctx,body) ∧
    fillContext lhs body = s ∧ proper ctx = true ∧
    recognizeVariableArguments r.capture = some sel ∧ rename sel.rho abstractBody = body ∧
    x ∉ ContextualFamily.support abstractBody ∧
    t = fillContext r.right (ContextualFamily.instantiate (ContextualBinding.answer x abstractBody) (.op (.inr (.mk x)) r.use))


/-- The gate checks the complete enclosing source shape as well as the
selected body's scope. A shape mismatch can occur at an untouched sibling. -/
def issue? (s : Term (ScopedRuleUse.Ext S d) A i) : Option (Ticket d x A Γ i) := do
  let (lhs,_) ← PartTransfer.atAs? r.left r.site (Γ,(d x).2)
  let (ctx,body) ← PartTransfer.atAs? s r.site (Γ,(d x).2)
  guard (coded hc (fillContext lhs body) = coded hc s)
  guard (proper ctx)
  let answer ← ScopedRuleUse.match? x r.capture body
  return ⟨ctx,body,fillContext r.right (ContextualFamily.instantiate answer (.op (.inr (.mk x)) r.use))⟩

omit [DecidableEq S.Srt] [DecidableEq V] in
private theorem coded_injective {Γ : Ctx S} {i : S.Srt} :
    Function.Injective (fun t : Term (ScopedRuleUse.Ext S d) Γ i => coded hc t) :=
  BinderHeap.faithful.comp (Presentation.Intrinsic.lower_injective hc)

/-- The effective test is equivalent to source matching and contextual
application, with no supplied admission proof for the residual clause. -/
theorem issue_iff {s : Term (ScopedRuleUse.Ext S d) A i} {t : Ticket d x A Γ i} :
    issue? hc r s = some t ↔
      ∃ lhs dummy answer,
        PartTransfer.atAs? r.left r.site (Γ,(d x).2) = some (lhs,dummy) ∧
        PartTransfer.atAs? s r.site (Γ,(d x).2) = some (t.context,t.read) ∧
        fillContext lhs t.read = s ∧ proper t.context = true ∧
        ScopedRuleUse.match? x r.capture t.read = some answer ∧
        t.result = fillContext r.right (ContextualFamily.instantiate answer (.op (.inr (.mk x)) r.use)) := by
  cases t with
  | mk ctx body result =>
    simp [issue?,Option.bind_eq_some_iff,guard,Option.pure_def,(coded_injective hc).eq_iff]
    grind

theorem results_exact (s t : Term (ScopedRuleUse.Ext S d) A i) :
    (∃ q, issue? hc r s = some q ∧ q.result = t) ↔ Contracts r s t := by
  constructor
  · rintro ⟨q,issued,rfl⟩
    obtain ⟨lhs,dummy,answer,h1,h2,shape,proper,matches_,computed⟩ := (issue_iff hc r).mp issued
    obtain ⟨sel,b,recognized,recovered,absent,rfl⟩ := (ScopedRuleUse.match_exact ..).mp matches_
    exact ⟨lhs,dummy,q.context,q.read,sel,b,h1,h2,shape,proper,recognized,recovered,absent,computed⟩
  · rintro ⟨lhs,dummy,ctx,body,sel,b,h1,h2,shape,proper,recognized,recovered,absent,computed⟩
    have matched := (ScopedRuleUse.match_exact x r.capture body (ContextualBinding.answer x b)).mpr
      ⟨sel,b,recognized,recovered,absent,rfl⟩
    exact ⟨⟨ctx,body,t⟩,(issue_iff hc r).mpr ⟨lhs,dummy,_,h1,h2,shape,proper,matched,computed⟩,rfl⟩


/-- The actual code read at the checked port, the original enclosing
take and its single replacement. -/
def Ticket.clause (s : Term (ScopedRuleUse.Ext S d) A i) (q : Ticket d x A Γ i) : Clause Unit :=
  ScopedTransferFiring.clause (coded hc q.read) (coded hc s) (coded hc q.result)

theorem observed_body {s : Term (ScopedRuleUse.Ext S d) A i} {q : Ticket d x A Γ i}
    (accepted : issue? hc r s = some q) :
    probe anywhere (coded hc s) (physicalPath hc q.context) = some (coded hc q.read) := by
  obtain ⟨_,_,_,_,at_,_,_,_,_⟩ := (issue_iff hc r).mp accepted
  rw [anywhere_exact,←PartTransfer.checked_readback _ _ _ at_]
  unfold coded
  rw [←lower_fill]
  exact BinderHeap.focus_exact ..

theorem publish {s : Term (ScopedRuleUse.Ext S d) A i} {q : Ticket d x A Γ i} (accepted : issue? hc r s = some q)
    {O : Type} [DecidableEq O] (st : Store O) (o : O) (live : o ∈ st.live) (original : st.label o = coded hc s)
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k)
    (can : Write O → Bool) (grant : can (.put (o,[]) (coded hc q.result)) = true) :
    Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts anywhere {clauses := {q.clause hc s}}) ground
      ⟨(),k,st.live,st.label⟩
      ⟨(),k ++ [(coded hc s,coded hc s),(coded hc q.read,coded hc q.read)],st.live,
        Function.update st.label o (coded hc q.result)⟩ can := by
  obtain ⟨_,_,_,_,_,_,proper,_,_⟩ := (issue_iff hc r).mp accepted
  let src : Address O := (o,physicalPath hc q.context)
  apply ScopedTransferFiring.publish st src (o,[]) (coded hc q.read) (coded hc s) (coded hc q.result) (coded hc q.result)
    anywhere k can valid live live _ _ _ (.root _ _) grant
  · exact fun same => (proper_iff hc q.context).mp proper (congrArg Prod.snd same)
  · change probe anywhere (st.label o) (physicalPath hc q.context) = _
    rw [original]
    exact observed_body hc r accepted
  · rw [original,anywhere_exact]; rfl

#print axioms results_exact
#print axioms publish
end Mettapedia.GSLT.Compilation.EvaluationScopedRootRule
