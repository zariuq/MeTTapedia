module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.Controller
import Mettapedia.GSLT.Compilation.EvaluationGuardedFrameCoverage

@[expose] public section

/-! # Readback of the private evaluation controller

The ordered visible history consists of the rewrite receipts returned by
root calls. A field return changes the parent's saved operand. An empty
root service can justify a fallback only with a completion receipt.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.Controller
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Hosting.Premises.CallReturn
open Control.LocalStrategy (Evaluates Offers Item Place Word namedSlot)
open ClosedPremises.Reference.Frames (readVisit readPorts Plan wordAt)
open EvaluationAuthoredPrivateCalls (Operands bodyWith)
open EvaluationStructuralValues.Physical (Port replaced)
open PrivateCalls.Source.RootCalls (completedAt completedAt_iff)
open ClosedPremises.Reference.Frames (parameters_of)

protected def yielded : Reply → List Witness
  | .reduct (proof,_) => [proof]
  | _ => []

open PrivateCalls.Source.Controller (yielded)

def history (events : Events) : List Witness :=
  events.flatMap fun event => match event with
  | .yield reply => yielded reply
  | _ => []

theorem history_invoke (request : Request) (reply : Reply) (child rest : Events) :
    history (.push request :: child ++ .pop reply :: rest) = history child ++ history rest := by
  simp [history,List.flatMap_append]

def SourceReply (p : EvaluationLocalWords.Program) : Request → Reply → List Witness → Prop
  | .evaluate mode _ t,.value v,word => Evaluates p.interface mode t (p.interface.word mode t) word v
  | .root t,.reduct receipt,word => receipt ∈ p.interface.roots t ∧ word = [receipt.1]
  | .root t,.closedMiss,word => p.interface.roots t = [] ∧ word = []
  | _,_,_ => False

protected def BodyReturns (p : EvaluationLocalWords.Program) (code : Code) (r : Reply)
    (word : List Witness) : Prop :=
  match code with
  | .refuse | .fresh _ _ => False
  | .yield reply => r = reply ∧ word = yielded reply
  | .check impossible _ => impossible.elim
  | .invoke q next => ∃ reply child rest, SourceReply p q reply child ∧
      Controller.BodyReturns p (next reply) r rest ∧ word = child ++ rest

open PrivateCalls.Source.Controller (BodyReturns)

private theorem root_sound {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Nat} {t : Pattern} {id : RuleId} {r : Reply} (found : (id,r) ∈ rootReplies qualified depth t) :
    SourceReply p (.root t) r (yielded r) := by
  unfold rootReplies at found
  cases done_ : completedAt qualified depth t with
  | none => simp [done_] at found
  | some answers =>
    have same : answers = p.interface.roots t :=
      ((completedAt_iff qualified).mp done_).2.trans
        (p.source.roots.run_eq_ordinary qualified.admitted t).symm
    cases answers with
    | nil =>
      have equal : (id,r) = (.miss,.closedMiss) := by simpa only [done_,List.mem_singleton] using found
      cases equal
      exact ⟨same.symm,rfl⟩
    | cons a rest =>
      simp only [done_] at found
      obtain ⟨⟨answer,i⟩,member,equal⟩ := List.mem_map.mp found
      cases equal
      exact ⟨same ▸ List.fst_mem_of_mem_zipIdx member,by cases answer; rfl⟩

protected theorem accept_sound {p : EvaluationLocalWords.Program} {mode : String} {t : Pattern}
    {r : Reply} {w : List Witness} (run : BodyReturns p (accept p mode t) r w) :
    p.interface.accepts mode t = true ∧ r = .value t ∧ w = [] := by
  by_cases ready : p.interface.accepts mode t = true
  · exact ⟨ready,by simpa [accept,ready,BodyReturns,yielded] using run⟩
  · simp [accept,ready,BodyReturns] at run

protected theorem rootHit_sound {p : EvaluationLocalWords.Program} {mode sort : String}
    {t changed : Pattern} {proof : Witness} {continuation : Word} {r : Reply} {w : List Witness}
    (member : (proof,changed) ∈ p.interface.roots t)
    (continued : BodyReturns p (continueAt mode sort changed) r w) :
    ∃ value, r = .value value ∧ Evaluates p.interface mode t (.root :: continuation) (proof :: w) value := by
  obtain ⟨first,more,found⟩ : ∃ first more, p.interface.roots t = first :: more := by
    cases h : p.interface.roots t with
    | nil => simp [h] at member
    | cons a rest => exact ⟨a,rest,rfl⟩
  obtain ⟨result,firstRun,rest,stepped,yielded_,rfl⟩ := continued
  cases result with
  | closedMiss | reduct _ => cases stepped
  | value v =>
    obtain ⟨rfl,rfl⟩ := yielded_
    refine ⟨v,rfl,?_⟩
    change Evaluates p.interface mode t (.root :: continuation) (proof :: (firstRun ++ [])) v
    rw [List.append_nil]
    exact .contract (.fire found) (found ▸ member) stepped

open PrivateCalls.Source.Controller (accept_sound rootHit_sound)

private theorem terminal_sound {p : EvaluationLocalWords.Program} {mode sort : String}
    {t : Pattern} {ending : Word} (terminal : ending = [] ∨ ending = [.root]) {r : Reply} {w : List Witness}
    (run : BodyReturns p (terminalCode p mode sort (!ending.isEmpty) t) r w) :
    ∃ value, r = .value value ∧ Evaluates p.interface mode t ending w value := by
  rcases terminal with rfl | rfl
  · obtain ⟨ready,rfl,rfl⟩ := accept_sound run
    exact ⟨t,rfl,.value (.value ready)⟩
  · obtain ⟨reply,word,tail,meaning,continued,rfl⟩ := run
    cases reply with
    | value v => cases meaning
    | closedMiss =>
      obtain ⟨closed,rfl⟩ := meaning
      obtain ⟨ready,rfl,rfl⟩ := accept_sound continued
      exact ⟨t,rfl,.value (.pass closed rfl (.value ready))⟩
    | reduct receipt =>
      obtain ⟨proof,changed⟩ := receipt
      obtain ⟨member,rfl⟩ := meaning
      exact rootHit_sound (continuation := []) member continued

theorem visit_parameter {g : GrammarRule} {field : String} {port : Port g}
    (read : readVisit g field = some port) :
    namedSlot g.params field = some port.index ∧ ∃ name,
      g.params.get port.index = .simple name (.base port.sort) := by
  cases chosen : namedSlot g.params field with
  | none => simp [readVisit,chosen] at read
  | some i =>
    have found : EvaluationStructuralValues.Physical.readPort g i.val = some port := by
      simpa [readVisit,chosen] using read
    obtain ⟨index,label,plain⟩ := EvaluationStructuralValues.Physical.port_read found
    obtain rfl : port.index = i := Fin.ext index
    have ordinary : g.params.get port.index = .simple label (.base port.sort) :=
      Option.some.inj ((List.getElem?_eq_getElem port.index.isLt).symm.trans plain)
    exact ⟨rfl,label,ordinary⟩

theorem port_located {p : EvaluationLocalWords.Program} {g : GrammarRule}
    (member : g ∈ p.presentation.terms) {field : String} {port : Port g}
    (read : readVisit g field = some port) (args : Operands g) :
    p.interface.locate (termOf args) field =
      some (⟨args port.index,fun v => termOf (replaced args port v)⟩ : Place Pattern) := by
  obtain ⟨chosen,label,ordinary⟩ := visit_parameter read
  have within : port.index.val < (List.ofFn args).length := by simp
  have replace : (fun v => Pattern.apply g.label ((List.ofFn args).set port.index.val v)) =
      fun v => termOf (replaced args port v) := by
    funext v
    rw [termOf,EvaluationStructuralValues.Physical.replaced_args]
  change (EvaluationLocalWords.place p.presentation (termOf args) field).map Subtype.val = _
  simp only [termOf,EvaluationLocalWords.place,parameters_of member,
    Except.toOption,bind,Option.bind,chosen,dite_eq_left within,ordinary,pure,Option.map_some,
    List.getElem_ofFn]
  exact congrArg (fun put => some (⟨args port.index,put⟩ : Place Pattern)) replace

private theorem visits_sound {p : EvaluationLocalWords.Program} {mode : String} {g : GrammarRule}
    (member : g ∈ p.presentation.terms) (plan : Plan p mode g.label) {names : List String} {ports : List (Port g)}
    (read : List.Forall₂ (fun name port => readVisit g name = some port) names ports)
    {args : Operands g} {r : Reply} {w : List Witness}
    (run : BodyReturns p (constructorBody plan ports args) r w) :
    ∃ value, r = .value value ∧
      Evaluates p.interface mode (termOf args) (names.map (fun field => Item.field field none) ++ plan.ending) w value := by
  induction read generalizing args w with
  | nil => exact terminal_sound plan.terminal run
  | @cons f port names ports located _ ih =>
    obtain ⟨child,first,rest,arrived,later,rfl⟩ := run
    cases child with
    | closedMiss | reduct _ => cases arrived
    | value v =>
      have child : Evaluates p.interface mode (args port.index) (p.interface.word mode (args port.index)) first v := arrived
      obtain ⟨value,rfl,remaining⟩ := ih later
      exact ⟨value,rfl,.field (.child (port_located member located args)) child remaining⟩

protected theorem root_entry_sound {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {t : Pattern} {id : RuleId} {code : Code} {r : Reply} {w : List Witness}
    (entry : (controller p qualified depth).entry (.root t) id code) (run : BodyReturns p code r w) :
    SourceReply p (.root t) r w := by
  obtain ⟨⟨origin,reply⟩,found,equal⟩ := List.mem_map.mp entry
  cases equal
  obtain ⟨rfl,rfl⟩ := run
  exact root_sound found

open PrivateCalls.Source.Controller (root_entry_sound)

private theorem entry_sound {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {q : Request} {id : RuleId} {code : Code} {r : Reply} {w : List Witness}
    (entry : (controller p qualified depth).entry q id code) (run : BodyReturns p code r w) :
    SourceReply p q r w := by
  cases q with
  | root _ => exact root_entry_sound entry run
  | evaluate mode sort t =>
    change (id,code) ∈ ((compile p mode sort t).toOption.map (fun b => (RuleId.start,b))).toList at entry
    cases built : compile p mode sort t with
    | error err => simp [built,Except.toOption] at entry
    | ok b =>
      have choose : (id,code) = (.start,b) := by simpa [built,Except.toOption] using entry
      cases choose
      obtain ⟨input,rfl⟩ := compile_spec built
      have mapped : input.plan.visits.mapM (readVisit input.constructor) = some input.ports := by
        simpa [readPorts,input.plan.read,Except.toOption] using input.visits
      have displayed := Mettapedia.Data.List.option_mapM_forall₂ (readVisit input.constructor) _ _ mapped
      obtain ⟨v,rfl,observed⟩ := visits_sound input.member input.plan displayed run
      change Evaluates p.interface mode t (p.interface.word mode t) w v
      rw [←input.subject]
      change Evaluates p.interface mode (termOf input.args) (wordAt p mode input.constructor.label) w v
      rw [input.plan.authored]
      exact observed

protected def ControlReturns (p : EvaluationLocalWords.Program) :
    Hosting.Premises.CallReturn.Control Request Reply Empty → Reply → List Witness → Prop
  | .call q,r,w => SourceReply p q r w
  | .run code,r,w => BodyReturns p code r w
  | .returned r,v,w => r = v ∧ w = []

open Controller (ControlReturns)

protected theorem evaluation_sound {p : EvaluationLocalWords.Program} {program : ControllerProgram}
    (namesDisabled : program.opensNames = false)
    (entrySound : ∀ {q id code r w}, program.entry q id code → BodyReturns p code r w → SourceReply p q r w)
    {f : Hosting.Premises.CallReturn.Control Request Reply Empty} {r : Reply} {trace : Events}
    (ran : Evaluation program f r trace) : ControlReturns p f r (history trace) := by
  induction ran with
  | enter chosen _ ih => exact entrySound chosen ih
  | @check impossible _ _ _ _ _ _ => cases impossible
  | invoke _ _ first last =>
    exact ⟨_,_,_,first,last,history_invoke ..⟩
  | yield reply => exact ⟨rfl,by simp [history]⟩
  | returned => exact ⟨rfl,rfl⟩
  | fresh enabled _ _ _ _ _ => simp [namesDisabled] at enabled

open PrivateCalls.Source.Controller (evaluation_sound)

/-- Every complete run of the compiled controller reads back to an
independent source derivation, with the same chronological rewrite
receipts. Incomplete root services cannot justify a fallback value. -/
theorem walk_sound {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {mode sort : String} {t v : Pattern} {trace : Events}
    (ran : Walk (controller p qualified depth) ⟨.call (.evaluate mode sort t),[]⟩ trace ⟨.returned (.value v),[]⟩) :
    Evaluates p.interface mode t (p.interface.word mode t) (history trace) v :=
  evaluation_sound rfl (fun entry run => entry_sound entry run) ((walk_iff _).mp ran)

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.Controller
