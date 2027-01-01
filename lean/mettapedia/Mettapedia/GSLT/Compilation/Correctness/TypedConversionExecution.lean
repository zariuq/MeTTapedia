module

public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionMachine

/-! # The trace of a checked typed conversion

The guard sequence is executed with an arbitrary continuation. This
retains the chosen child witnesses and intermediate bindings. The
ordinary rule response and the assignment-only response of a
conditional equation are the two relevant continuations.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open TypedOccurrences (Sites Typing)
open TypedFirings (compile)
open ScopedPremiseCorrespondence
open Hosting.Premises.CallReturn.Enumeration (traverse)
open ConversionReads (Ports)
open EquationClosure (Theory)

variable {l : LanguageDef.Source} {S : Sites l} {env : RelationEnv} {T : Theory}
  {policy : Columns} {judge : Typing}

mutual
theorem runStep (direct : S.direct) {Γ a b s t} (w : Tree S.Site)
    (ok : Step (source env S) policy judge T Γ a b s t w) :
    Recorded env l T (.call (.inl s)) (answer (Tree.witness (index (compile env S)) w,t)) w.ports := by
  cases w with
  | rule i initial gs =>
    obtain ⟨_,_,_,hit,_,checked,out,_⟩ := ok
    apply Recorded.rule (S.index i) (initial := initial)
    · rw [← direct i]
      exact hit
    · rw [← direct i,RequestInputs.enter,Tree.ports,← Tree.join_empty (Tree.obligations gs)]
      apply runSequence direct gs checked
      change ruleReduct? (S.rule i) (Tree.finish initial gs) .schematic = some t at out
      rw [out]
      exact Recorded.done _
  | _ => contradiction
termination_by structural w

theorem runAction (direct : S.direct) {v : Response} {rest : Ports}
    {Γ Ω before site port d} (w : Tree S.Site)
    (ok : Action (source env S) policy judge T Γ Ω before (premise env l site port) d w)
    (next : Witness → Bindings → Continuation)
    (tail : Resumes env l T (next (Tree.witness (index (compile env S)) w)
      (Tree.returned before w)) v rest) :
    Resumes env l T (RequestInputs.readPort .schematic site before port next)
      v (Tree.join w.ports rest) := by
  cases port with
  | freshness c =>
    cases d <;> cases w <;> try contradiction
    exact Recorded.fresh next ok tail
  | relationQuery j args =>
    cases d <;> cases w <;> try contradiction
    rename_i ts q final
    exact Recorded.query (policy := policy) (judge := judge) (Γ := Ω ++ Γ) (ts := ts) q ok next tail
  | congruence s t | scopedStep _ =>
    cases d <;> cases w <;> try contradiction
    rename_i p child matched final
    obtain ⟨_,sent,⟨_,left,right,_,chosen,_⟩,sub,found,merged⟩ := ok
    exact Recorded.ask rfl p sent left right chosen (runStep direct child sub) found merged next tail
  | forAll c x body =>
    cases d <;> cases w <;> try contradiction
    rename_i children
    obtain ⟨_,_,lookup,_,members⟩ := ok
    rw [RequestInputs.readPort,lookup]
    exact runMembers direct children members _ tail
termination_by structural w

theorem runMembers (direct : S.direct) {v : Response} {rest : Ports}
    {Γ Ω Λ before x a site body d elements} (ws : List (Tree S.Site))
    (ok : Members (source env S) policy judge T Γ Ω Λ before x a
      (premise env l site body) d elements ws)
    (next : List Witness → Continuation)
    (tail : Resumes env l T (next (Tree.witnesses (index (compile env S)) ws)) v rest) :
    Resumes env l T
      (traverse (fun item more =>
        RequestInputs.readPort .schematic site (bindParameter before x item) body fun w _ => more w)
        elements next) v (Tree.join (Tree.obligations ws) rest) := by
  cases ws with
  | nil => cases List.isEmpty_iff.mp ok; exact tail
  | cons w ws =>
    cases elements with
    | nil => contradiction
    | cons u us =>
      obtain ⟨_,first,later⟩ := ok
      rw [Hosting.Premises.CallReturn.Enumeration.traverse,Tree.obligations,Tree.join_assoc]
      apply runAction direct w first
      exact runMembers direct ws later _ tail
termination_by structural ws

theorem runSequence (direct : S.direct) {v : Response} {rest : Ports}
    {Γ locals before site ps ds} (ws : List (Tree S.Site))
    (ok : Sequence (source env S) policy judge T Γ locals before (premises env l site ps) ds ws)
    (next : List Witness → Bindings → Continuation)
    (tail : Resumes env l T
      (next (Tree.witnesses (index (compile env S)) ws) (Tree.finish before ws)) v rest) :
    Resumes env l T (RequestInputs.readPorts .schematic site ps before next)
      v (Tree.join (Tree.obligations ws) rest) := by
  cases ws with
  | nil =>
    cases ps <;> cases ds <;> simp [Sequence,premises] at ok
    exact tail
  | cons w ws =>
    cases ps <;> cases ds <;> try contradiction
    obtain ⟨first,_,later⟩ := ok
    rw [RequestInputs.readPorts,Tree.obligations,Tree.join_assoc]
    apply runAction direct w first
    exact runSequence direct ws later _ tail
termination_by structural ws
end

/-- The selected rewrite positions, queries and equalities all come
from one execution by Transform firings, in the indicated order. -/
theorem firings (direct : S.direct) {Γ a b s t} (w : Tree S.Site)
    (ok : Step (source env S) policy judge T Γ a b s t w) :
    ∃ log : List (RelationReads.EventAt T env l),
      Relation.ReflTransGen (CallFirings.Move (CallConversion.compile T (RelationReads.image env l)))
        (⟨.call (.inl s),[]⟩,[])
        (⟨.returned (answer (Tree.witness (index (compile env S)) w,t)),[]⟩,log.reverse) ∧
      RelationReads.reads log = w.ports.queries ∧ ConversionReads.changes log = w.ports.equalities := by
  obtain ⟨log,run,q,e⟩ := runStep direct w ok
  exact ⟨log,(RelationReads.firings_iff log).mpr run,q,e⟩

theorem bodyTrace (direct : S.direct) {Γ locals before site ps ds} (ws : List (Tree S.Site))
    (ok : Sequence (source env S) policy judge T Γ locals before (premises env l site ps) ds ws) :
    Nonempty (ConversionReads.BodyTrace l (RequestInputs.tests .schematic site ps)
      before (Tree.finish before ws) (Tree.obligations ws)) ∧
      (Tree.obligations ws).available env l T := by
  apply Recorded.trace_iff.mp
  rw [RequestInputs.perform_ports]
  have run := runSequence direct ws ok (fun _ result => .yield (.inr result))
    (rest := .nil) (v := .inr (Tree.finish before ws)) (Recorded.done _)
  rw [Tree.join_empty] at run
  exact run

open Hosting.Premises.CallReturn (Body Program)

/-- A continuation can insist on the submitted witness list. Soundness
of the ordinary call machine therefore recovers these exact witnesses
and the recorded assignment, including inside a condition of a law. -/
theorem projection (direct : S.direct) {Γ locals before site ps ds} (ws : List (Tree S.Site))
    (ok : Sequence (source env S) policy judge T Γ locals before (premises env l site ps) ds ws) :
    Inputs.PremisesValid .schematic env l site before ps
      (Tree.witnesses (index (compile env S)) ws) (Tree.finish before ws) (.equational T) := by
  classical
  let expected := Tree.witnesses (index (compile env S)) ws
  let keep : List Witness → Bindings → Continuation := fun proofs result =>
    if proofs = expected then .yield (.inr result) else .refuse
  have semantics : CallFirings.Returns (CallConversion.compile T (RelationReads.image env l)) =
      CallConversion.Model T env l .schematic := by
    funext q answer
    exact propext (by
      rw [CallConversion.compile,CallFirings.Entry.returns_iff,← Program.leastModel_iff_derivable]
      rfl)
  obtain ⟨log,run,_⟩ := runSequence direct ws ok keep (v := .inr (Tree.finish before ws))
    (rest := .nil) (by simp only [keep,expected,ite_true]; exact Recorded.done _)
  have execution := (ConversionReads.body_iff ..).mpr ⟨log,run⟩
  rw [semantics] at execution
  obtain ⟨proofs,bs,valid,returned⟩ := CallConversion.premises_sound site before ps keep
    (v := .inr (Tree.finish before ws)) (T := T) (env := env) (lang := l) (mode := .schematic)
    (Body.holdsIn_mono (CallConversion.sound T env l .schematic) _ _ execution)
  unfold keep at returned
  split at returned
  · rename_i same
    change Sum.inr bs = (Sum.inr (Tree.finish before ws) : Response) at returned
    cases returned
    rw [same] at valid
    exact valid
  · exact False.elim returned

#print axioms projection
#print axioms firings
#print axioms bodyTrace

end Mettapedia.GSLT.Compilation.Correctness.TypedConversion
