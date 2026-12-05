import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedAddressPorts
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferInterchange
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CataloguePublication

/-! # Realize a sorted open transfer by a selected ordinary Transform firing
An in-place contraction may capture and replace precisely the same part.
Its take already witnesses that original value: a second read of the same
site would violate the read/take separation. Other addresses remain explicit
reads, even when both hold the same interned term. -/
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Physical
open Mettapedia.OSLF.Binding
open ContextualFamily (Assignment)
open ScopedEncoding (Scope)
open ScopedHeapTransfer (coded)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RulePositions Publication RuleDomains RuleDomains.Interchange
open RuleDomains.ClosedValues (ground)
variable {S : Signature} {O V : Type} {d : V → MetaArity S} {outer : O → Scope (ScopedRuleUse.Ext S d)}
variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O]
local instance : DecidableEq (ScopedRuleUse.Ext S d).Srt := inferInstanceAs (DecidableEq S.Srt)

def Represents (hc : Presentation.Intrinsic.HeadPresentation (ScopedRuleUse.Ext S d))
    (r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (st : Store O) :=
  ∀ o, st.read (o,[]) = (r o).map (coded hc)

def extra (src dst : Address O) (read : Tree) : List (CataloguePublication.Read O) :=
  if src=dst then [] else [(src,read)]

private theorem probe_raw (m : Policy) (t : Tree) (p : Path) {v : Tree}
    (found : probe m t p = some v) : part? t p = some v := by
  induction p generalizing t with
  | nil => exact found
  | cons i ps ih =>
    cases t with
    | leaf => cases found
    | node tag xs =>
      cases allow : m tag xs i <;> cases at_ : xs[i]? <;> simp [probe,allow,at_] at found
      simpa [part?,at_] using ih _ found

private theorem from_gate (m : Policy) (t : Tree) (p : Path) (v : Tree)
    (allowed : (probe m t p).isSome) (actual : part? t p = some v) : probe m t p = some v := by
  obtain ⟨w,ok⟩ := Option.isSome_iff_exists.mp allowed
  exact ok.trans ((probe_raw m t p ok).symm.trans actual)

omit [DecidableEq S.Srt] [DecidableEq V] in
private theorem located {hc : Presentation.Intrinsic.HeadPresentation (ScopedRuleUse.Ext S d)}
    {r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer} {st : Store O} {a : Address O} {t}
    (rep : Represents hc r st) (present : r a.1 = some t) :
    a.1 ∈ st.live ∧ st.label a.1 = coded hc t := by
  have observed := rep a.1
  by_cases live : a.1 ∈ st.live
  · exact ⟨live,by simpa [Store.read,part?,live,present] using observed⟩
  · simp [Store.read,live,present] at observed

/-- No owner may publish an unlicensed write. The equivalence refers to this
particular physically selected edit. Anonymous Firings could select a
different equal occurrence. -/
theorem stage_one (can : Write O → Bool) (st : Store O) (dst : Address O) (v : Tree) (out other : Store O)
    (done_ : apply? st (.put dst v) = some out) :
    Batch can st [.put dst v] other ↔ can (.put dst v) = true ∧ other=out := by
  rw [← batch_exact]
  cases h : can (.put dst v) <;> simp [stage,h,done_,eq_comm (a:=other)]

/-- The actual transfer supplies both scoped values and the update; they
are not assumed to be the original guest's values by a heap comparator. -/
theorem realize (hc : Presentation.Intrinsic.HeadPresentation (ScopedRuleUse.Ext S d))
    (r next : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (st : Store O) (q : Request S d O)
    (a : Assignment d d) (rep : Represents hc r st) (success : fire r q = some (a,next)) :
    let src := ScopedPorts.address q.source
    let dst := ScopedPorts.address q.dest
    let v := coded hc (instanceAt q a)
    ∃ read old out, st.read src = some read ∧ st.read dst = some old ∧
      apply? st (.put dst v) = some out ∧ Represents hc next out ∧
      ∀ (mode : Policy) (k : EquationStore Tree) (can : Write O → Bool),
        ground.Models (a:=()) (b:=()) () k →
        (probe mode (st.label src.1) src.2).isSome → (probe mode (st.label dst.1) dst.2).isSome →
        let rs := extra src dst read
        Ready ground mode k st (CataloguePublication.prepared rs dst old v) ∧
        (∀ other, Batch can st [.put dst v] other ↔ can (.put dst v)=true ∧ other=out) ∧
        (can (.put dst v)=true → ∃ k', Fires (E:=Extensions.identity.{0,0,0,0} ground)
          (.parts mode (CataloguePublication.code (rs.map Prod.snd) old v)) ground
          (state () k st) (state () k' out) can) := by
  intro src dst v
  obtain ⟨ca,wrote⟩ := (fire_iff ..).mp success
  obtain ⟨sourceVal,rd,_⟩ := Option.bind_eq_some_iff.mp ca
  obtain ⟨host,from_,selected⟩ := Option.bind_eq_some_iff.mp rd
  obtain ⟨⟨readCtx,value⟩,atRead,rfl⟩ := Option.map_eq_some_iff.mp selected
  obtain ⟨target,updated,to_,edit,rfl⟩ := ScopedOccurrences.write_iff.mp wrote
  obtain ⟨⟨writeCtx,old⟩,atWrite,_⟩ := Option.map_eq_some_iff.mp edit
  obtain ⟨liveR,labelR⟩ := located (a:=q.source) rep from_
  obtain ⟨liveW,labelW⟩ := located (a:=q.dest) rep to_
  let out : Store O := {st with label:=Function.update st.label q.dest.1 (coded hc updated)}
  have actualR : part? (st.label src.1) src.2 = some (coded hc value) := by
    change part? (st.label q.source.1) _ = _; rw [labelR]; exact ScopedPorts.read_exact hc _ _ _ _ _ atRead
  have actualW : part? (st.label dst.1) dst.2 = some (coded hc old) := by
    change part? (st.label q.dest.1) _ = _; rw [labelW]; exact ScopedPorts.read_exact hc _ _ _ _ _ atWrite
  have replacement : replace? (st.label dst.1) dst.2 v = some (coded hc updated) := by
    change replace? (st.label q.dest.1) _ _ = _; rw [labelW]; exact ScopedPorts.put_exact hc _ _ _ _ edit
  have physical : apply? st (.put dst v) = some out := by
    have live : dst.1 ∈ st.live := liveW
    change (if dst.1 ∈ st.live then (replace? (st.label dst.1) dst.2 v).map _ else none) = some out
    rw [ite_eq_left live,replacement]; rfl
  refine ⟨coded hc value,coded hc old,out,by simpa [Store.read,liveR,src,ScopedPorts.address] using actualR,
    by simpa [Store.read,liveW,dst,ScopedPorts.address] using actualW,physical,?_,?_⟩
  · intro o; by_cases eq : o=q.dest.1
    · subst o; simp [out,Store.read,liveW,part?]
    · simpa [out,Store.read,Function.update_of_ne eq] using rep o
  · intro m k can consistent activeR activeW rs
    have readAt := from_gate m _ _ _ activeR actualR
    have oldAt := from_gate m _ _ _ activeW actualW
    have pins : CataloguePublication.Pinned m st rs dst := by
      intro entry mem
      by_cases same : src=dst
      · simp [rs,extra,same] at mem
      · obtain rfl : entry=(src,coded hc value) := by simpa [rs,extra,same] using mem
        exact ⟨same,liveR,readAt⟩
    exact ⟨CataloguePublication.ready m k st rs dst _ v consistent pins liveW oldAt,
      fun other => stage_one can st dst v out other physical,
      CataloguePublication.publish m k st rs dst _ v _ consistent pins liveW oldAt ((replace_exact ..).mp replacement) can⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Physical
