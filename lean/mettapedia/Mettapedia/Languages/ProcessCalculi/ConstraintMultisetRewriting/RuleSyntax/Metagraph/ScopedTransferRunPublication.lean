module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferSchedules

/-! # Physical read/take/make witnesses for a whole admitted scoped run
Each selected transfer contributes an actual ordinary firing on the
existing storage presentation. The emitted order, assignment and read
observations are those of the source execution. This realization uses a
writer restricted to the selected destination after the original writer
has authorized the operation; it is not permission to bypass host seals. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Physical
open Mettapedia.OSLF.Binding
open ScopedEncoding (Scope)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RulePositions Publication RuleDomains RuleDomains.Interchange
open RuleDomains.ClosedValues (ground)
open ScopedHeapTransfer (coded)
variable {S : Signature} {O V I : Type} {d : V → MetaArity S} {outer : O → Scope (ScopedRuleUse.Ext S d)}
variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O]

abbrev Knowledge := EquationStore Tree
def Model (k : Knowledge) := ground.Models (a:=()) (b:=()) () k

def Literal (hc : Presentation.Intrinsic.HeadPresentation (ScopedRuleUse.Ext S d))
    (q : Request S d O) (e : Live.Entry S d O) (s next : Store O) (k k' : Knowledge) : Prop :=
  let src := ScopedPorts.address q.source
  let dst := ScopedPorts.address q.dest
  let val := coded hc (instanceAt q e.answer)
  ∃ read old, s.read src = some read ∧ s.read dst = some old ∧
    apply? s (.put dst val) = some next ∧
    let rs := extra src dst read
    let event := CataloguePublication.issue rs dst old val
    event.Admits ground (entered anywhere () k s) ∧
    k'=event.information ground (entered anywhere () k s) ∧
    Fires (E:=Extensions.identity.{0,0,0,0} ground) (.parts anywhere (CataloguePublication.code (rs.map Prod.snd) old val))
      ground (state () k s) (state () k' next) (CataloguePublication.writeAt dst)

theorem one (hc : Presentation.Intrinsic.HeadPresentation (ScopedRuleUse.Ext S d))
    (q : Live.Rule S d O) {r next : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer} {s : Store O} {e : Live.Entry S d O}
    {k : Knowledge} (rep : Represents hc r s) (valid : Model k) (authorized : Live.Admitted r next q e) :
    ∃ updated k', Literal hc q.request e s updated k k' ∧ Represents hc next updated ∧ Model k' := by
  let src := ScopedPorts.address q.request.source
  let dst := ScopedPorts.address q.request.dest
  let v := coded hc (instanceAt q.request e.answer)
  obtain ⟨rd,old,t,readAt,oldAt,copy,rep',issue⟩ := realize hc r next s q.request e.answer rep authorized.original
  have allowed (a : Address O) (value : Tree) (hit : s.read a=some value) :
      (probe anywhere (s.label a.1) a.2).isSome := by
    unfold Store.read at hit; split at hit
    · simp [anywhere_exact,hit]
    · cases hit
  let rs := extra src dst rd
  let plan := CataloguePublication.prepared rs dst old v
  let can := CataloguePublication.writeAt dst
  obtain ⟨ready,batch,_⟩ := issue anywhere k can valid (allowed _ _ readAt) (allowed _ _ oldAt)
  have grant : can (.put dst v)=true := by simp [can,CataloguePublication.writeAt]
  have physical := fires_of_ready ground anywhere k s t plan can ready ((batch t).mpr ⟨grant,rfl⟩)
  let info := plan.event.information ground (entered anywhere () k s)
  have add := information_eq ground anywhere k s plan.event
  obtain ⟨_,_,model⟩ := ready.2.2.2.1
  refine ⟨t,info,⟨rd,old,readAt,oldAt,copy,ready.2,rfl,?_⟩,rep',model⟩
  simpa only [info,add] using physical

variable (hc : Presentation.Intrinsic.HeadPresentation (ScopedRuleUse.Ext S d)) (rules : I → Live.Rule S d O)

inductive Steps : Store O → Knowledge → List (I × Live.Entry S d O) → Store O → Knowledge → Prop where
  | nil (s : Store O) (k : Knowledge) : Steps s k [] s k
  | cons {s t u k l n i e rest} : Literal hc (rules i).request e s t k l →
      Steps t l rest u n → Steps s k ((i,e)::rest) u n

theorem whole (s final : Schedules.World S d outer I) (word : List I) (st : Store O) (k : Knowledge)
    (rep : Represents hc s.roots st) (model : Model k)
    (actual : JointRound.run (Schedules.step rules) s word = some final) :
    ∃ events out k', Steps hc rules st k events out k' ∧ events.map Prod.fst = word ∧
      final.history = events.reverse ++ s.history ∧ Represents hc final.roots out ∧ Model k' := by
  induction word generalizing s st k with
  | nil =>
    cases actual; exact ⟨[],st,k,.nil _ _,rfl,rfl,rep,model⟩
  | cons i rest ih =>
    cases src : Live.attempt s.roots (rules i) with
    | none => simp [JointRound.run,Schedules.step,src] at actual
    | some pair =>
      rcases pair with ⟨e,r⟩
      let mid : Schedules.World S d outer I := ⟨r,(i,e)::s.history⟩
      have tail : JointRound.run (Schedules.step rules) mid rest = some final := by simpa [mid,JointRound.run,Schedules.step,src] using actual
      obtain ⟨st',next,transfer,rep',safe⟩ := one hc (rules i) rep model ((Live.attempt_exact ..).mp src)
      obtain ⟨events,out,k',moves,labels,history,presents,valid⟩ := ih mid st' next rep' safe tail
      exact ⟨(i,e)::events,out,k',.cons transfer moves,by simp [labels],
        by simpa [mid,List.append_assoc] using history,presents,valid⟩

/-- Both sides of a certified source exchange have concrete firing chains
in the same initial physical store. The final physical observations here
are readable occurrence roots and ground consistency, not stale labels
of absent occurrences, knowledge insertion order, or chronological effects. -/
theorem exchanged (s final : Schedules.World S d outer I) (source target : List I) (swaps : List Nat)
    (st : Store O) (k : Knowledge) (rep : Represents hc s.roots st) (model : Model k)
    (issued : JointRound.run (Schedules.step rules) s source = some final)
    (cert : PrefixExchange.liveCertificate (Schedules.step rules) (Schedules.certify rules) s source swaps = some target) :
    ∃ left right l r kl kr,
      Steps hc rules st k left l kl ∧ Steps hc rules st k right r kr ∧
      left.map Prod.fst = source ∧ right.map Prod.fst = target ∧ left.Perm right ∧
      (∀ o, l.read (o,[]) = r.read (o,[])) ∧ Model kl ∧ Model kr := by
  obtain ⟨to_,run_,roots,history⟩ := Schedules.carries rules issued cert
  obtain ⟨left,l,kl,lp,ls,lh,rl,ml⟩ := whole hc rules s final source st k rep model issued
  obtain ⟨right,r,kr,rp,rs,rh,rr,mr⟩ := whole hc rules s to_ target st k rep model run_
  rw [lh,rh] at history
  have words : left.Perm right := by
    have rev := (List.perm_append_right_iff s.history).mp history
    exact (List.reverse_perm left).symm.trans (rev.trans (List.reverse_perm right))
  exact ⟨left,right,l,r,kl,kr,lp,rp,ls,rs,words,fun o => (rl o).trans (roots ▸ (rr o).symm),ml,mr⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Physical
