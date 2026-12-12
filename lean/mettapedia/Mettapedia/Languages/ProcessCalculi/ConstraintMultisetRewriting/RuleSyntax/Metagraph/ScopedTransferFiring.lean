module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedHeapTransfer
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundDomain
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringInterchange

/-! # Publishing a checked scoped transfer as an addressed Transform firing
Scope checking precedes the literal residual. Its read and take remain
different occurrence/path selections; the residual writes one port and
its only make is paired to that take. A raw term ID is *not* a certificate
that an arbitrary site has the checked scope. This is a lowering of a
particular licensed contraction, not a converse for unrestricted placements. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiring
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

def clause (read old value : Tree) : Clause Unit :=
  {core := ⟨(),⟨[old],[read],[],[],[value]⟩,[]⟩, outputs := [.atTake 0]}

def code (read old value : Tree) : Rules Unit := {clauses := {clause read old value}}

abbrev E := Extensions.identity.{0,0,0,0} ground

def receipt {O : Type} (src dst : Address O) (read old value : Tree) :
    Firing (Slot O) E (rulesOf (code read old value)) () :=
  ⟨(clause read old value).core,⟨⟨(clause read old value,[]),rfl⟩,rfl⟩,PUnit.unit,(),
    ⟨[.site dst],[.site src],[.output dst]⟩,[]⟩

/-- The selected read, take and make together with their concrete write plan. -/
def prepared {O : Type} [DecidableEq O] (src dst : Address O) (read old value : Tree) :
    Interchange.Prepared ground (code read old value) O () where
  event := receipt src dst read old value
  clause := clause read old value
  captures := []
  edits := [.put dst value]
  member := rfl
  specialized := rfl
  literals := by simp
  placement := by simp [receipt,clause,placed]
  plan := by simp [receipt,clause,Firing.opened,RuleInstance.map,ground,writes?,takeWrite,makeWrite]

/-- Admission and the information contributed by the particular selected
declaration read and addressed take. No read is recovered from the output
value or from existence of an unlabelled firing. -/
theorem receipt_admitted {O : Type} [DecidableEq O] (s : Store O) (src dst : Address O) (read old v : Tree)
    (m : Policy) (k : EquationStore Tree) (consistent : ground.Models (a := ()) (b := ()) () k)
    (source : src.1 ∈ s.live) (target : dst.1 ∈ s.live) (different : src ≠ dst)
    (readAt : probe m (s.label src.1) src.2 = some read) (oldAt : probe m (s.label dst.1) dst.2 = some old) :
    let state : State ClosedValues.T O := ⟨(),k,s.live,s.label⟩
    let before := expose m state
    let f := receipt src dst read old v
    f.Admits ground before ∧ f.information ground before = k ++ [(old,old),(read,read)] := by
  intro state before f
  have sm : Slot.site src ∈ before.present := (site_iff m state src.1 src.2).mpr ⟨source,by simp [readAt,state]⟩
  have tm : Slot.site dst ∈ before.present := (site_iff m state dst.1 dst.2).mpr ⟨target,by simp [oldAt,state]⟩
  have om : Slot.output dst ∉ before.present := output_not_present m state dst
  have valid : RootCommit.validate before.present f.selection = true := by
    simp [RootCommit.validate,f,receipt,sm,tm,om,different]
  have rv : before.label (.site src) = read := by
    change (probe m (s.label src.1) src.2).getD _ = _; simp [readAt]
  have ov : before.label (.site dst) = old := by
    change (probe m (s.label dst.1) dst.2).getD _ = _; simp [oldAt]
  have info : f.information ground before = k ++ [(old,old),(read,read)] := by
    change k.map (fun p => (p.1,p.2)) ++ [(old,before.label (.site dst))] ++ [(read,before.label (.site src))] ++ [] = _
    simp [ov,rv,List.append_assoc]
  have adm : f.Admits ground before := by
    apply (admits_iff (X := ground) (s := before) f).mpr
    refine ⟨fun _ _ _ => ⟨(),fun _ _ => rfl,fun _ _ => rfl⟩,?_,(RootCommit.validate_iff ..).mp valid,?_,?_,?_⟩
    · simp [f,receipt,clause]
    · rw [info]
      refine ⟨(),(),(Interface.Frames.models_append (X := ground) () _ _).mpr ⟨consistent,?_⟩⟩
      intro eq mem; simp at mem; rcases mem with rfl|rfl <;> rfl
    · intro test member; cases member
    · intro test member; cases member
  exact ⟨adm,info⟩

theorem publish {O : Type} [DecidableEq O] (s : Store O) (src dst : Address O) (read old v updated : Tree)
    (m : Policy) (k : EquationStore Tree) (can : Write O → Bool)
    (consistent : ground.Models (a := ()) (b := ()) () k)
    (source : src.1 ∈ s.live) (target : dst.1 ∈ s.live) (different : src ≠ dst)
    (readAt : probe m (s.label src.1) src.2 = some read) (oldAt : probe m (s.label dst.1) dst.2 = some old)
    (edit : Edit (s.label dst.1) dst.2 v updated) (right : can (.put dst v) = true) :
    let state : State ClosedValues.T O := ⟨(),k,s.live,s.label⟩
    let final : State ClosedValues.T O := ⟨(),k ++ [(old,old),(read,read)],s.live,Function.update s.label dst.1 updated⟩
    Fires (E := E) (.parts m (code read old v)) ground state final can := by
  intro state final
  let f := receipt src dst read old v
  let before := expose m state
  obtain ⟨adm,info⟩ := receipt_admitted s src dst read old v m k consistent source target different readAt oldAt
  have stays : stableSelection ground state m f := Interchange.stable_of_admitted ground m k s f adm
  let out : Store O := {s with label := Function.update s.label dst.1 updated}
  refine ⟨f,clause read old v,[],[.put dst v],out,rfl,rfl,⟨by simp [clause],.nil⟩,by simp,?_,adm,stays,?_,?_,?_⟩
  · simp [f,receipt,clause,placed]
  · simp [f,receipt,clause,Firing.opened,RuleInstance.map,ground,writes?,takeWrite,makeWrite]
  · apply (batch_exact ..).mpr
    exact .cons right (.put target edit) .nil
  · change final = {frame := (),knowledge := f.information ground before,present := out.live,label := out.label}
    rw [info]

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ScopedEncoding (BindingContext fillContext)
open Presentation (Intrinsic.HeadPresentation)
open ScopedHeapTransfer (coded lowerContext lower_fill)

def port {S : Signature} {O : Type} (hc : Presentation.Intrinsic.HeadPresentation S) (o : O)
    {i j : ScopedEncoding.Scope S} (ctx : BindingContext S i j) : Address O :=
  (o,(BinderHeap.shell (lowerContext hc ctx)).path)

/-- Once the typed matcher has licensed the transfer, compile just its
read/take/make to the existing rule relation. No new case of Fires.
The redex policy in this corollary permits all concrete ports; this is not
a CBV strategy or permission to fire the naked residual on other stacks. -/
theorem issue_scoped {S : Signature} {V O : Type} [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O]
    {d : V → MetaArity S} (hc : Presentation.Intrinsic.HeadPresentation (ScopedRuleUse.Ext S d))
    (x : V) {Γ Θ A B : Ctx S} {i j : S.Srt} (s : Store O) (f t : O)
    (source : Term (ScopedRuleUse.Ext S d) A i) (p : List Nat)
    (target : Term (ScopedRuleUse.Ext S d) B j) (q : List Nat)
    (cs : PartTransfer.Spine (ScopedRuleUse.Ext S d) (d x).1 Γ)
    (us : PartTransfer.Spine (ScopedRuleUse.Ext S d) (d x).1 Θ)
    {r wr value old} (rd : PartTransfer.atAs? source p (Γ,(d x).2) = some (r,value))
    (wt : PartTransfer.atAs? target q (Θ,(d x).2) = some (wr,old))
    {answer : ContextualFamily.Assignment d d} (ok : ScopedRuleUse.match? x cs value = some answer)
    (fromLive : f ∈ s.live) (toLive : t ∈ s.live)
    (fromValue : s.label f = coded hc source) (toValue : s.label t = coded hc target)
    (apart : port hc f r ≠ port hc t wr) (can : Write O → Bool)
    (right : can (.put (port hc t wr) (coded hc (ContextualFamily.instantiate answer (.op (.inr (.mk x)) us)))) = true) :
    let b := ContextualFamily.instantiate answer (.op (.inr (.mk x)) us)
    let out := fillContext wr b
    ScopedRuleUse.run? x source p target q cs us = some (answer,out) ∧
      ∀ k : EquationStore Tree, ground.Models (a := ()) (b := ()) () k →
      Fires (E := E) (.parts anywhere (code (coded hc value) (coded hc old) (coded hc b))) ground
        ⟨(),k,s.live,s.label⟩
        ⟨(),k ++ [(coded hc old,coded hc old),(coded hc value,coded hc value)],s.live,
          Function.update s.label t (coded hc out)⟩ can := by
  intro b out
  refine ⟨by simp [ScopedRuleUse.run?,rd,wt,ok,out,b],?_⟩
  intro k consistent
  have src := PartTransfer.checked_readback _ _ _ rd
  have dst := PartTransfer.checked_readback _ _ _ wt
  apply publish s (port hc f r) (port hc t wr) (coded hc value) (coded hc old) (coded hc b) (coded hc out)
    anywhere k can consistent fromLive toLive apart _ _ _ right
  · rw [anywhere_exact]; change part? (s.label f) _ = _
    rw [fromValue,← src]; unfold coded; rw [← lower_fill]
    exact BinderHeap.focus_exact ..
  · rw [anywhere_exact]; change part? (s.label t) _ = _
    rw [toValue,← dst]; unfold coded; rw [← lower_fill]
    exact BinderHeap.focus_exact ..
  · change Edit (s.label t) _ _ _
    rw [toValue,← dst]; dsimp only [out,coded]; rw [← lower_fill,← lower_fill]
    exact BinderHeap.edit_exact ..

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiring
