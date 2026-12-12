module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.ControllerReadback
public import Mettapedia.GSLT.Compilation.PrivateCalls.Instructions

@[expose] public section

/-! # Local words as dependent private calls

A root hit begins the caller's strategy on the reduct. A closed miss
runs the remaining word on the current subject. A child return replaces
the selected operand before a later guard or root attempt inspects it.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.EvaluationWord
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.LocalStrategy (Item HeadTest Word test inspect inspect_iff Evaluates Offers)
open ClosedPremises.Reference.Frames (readVisit)
open EvaluationStructuralValues.Physical (Port replaced)
open EvaluationAuthoredPrivateCalls (Operands)
open Hosting.Premises.CallReturn (Walk walk_iff)
open PrivateCalls.Source.Controller (Code Reply Request SourceReply ControllerProgram Subject Events
  readValue fieldRequest termOf accept continueAt port_located readSubject subject_coverage history)
open PrivateCalls.Source.Controller (BodyReturns yielded accept_sound rootHit_sound root_entry_sound evaluation_sound)

theorem test_port {p : EvaluationLocalWords.Program} {g : GrammarRule} (member : g ∈ p.presentation.terms)
    {guard : HeadTest String} {probe : Port g} (named : readVisit g guard.field = some probe) (args : Operands g) :
    test p.interface (termOf args) guard = some (p.interface.hasHead (args probe.index) guard.head == guard.positive) := by
  simp [test,port_located member named args]

protected def childBody {g : GrammarRule} (port : Port g) (mode : String) (args : Operands g)
    (rest : Operands g → Code) : Code :=
  .invoke (fieldRequest mode port args) fun answer =>
    match readValue answer with
    | some value => rest (replaced args port value)
    | none => .refuse

open PrivateCalls.Source.EvaluationWord (childBody)

def body (p : EvaluationLocalWords.Program) (mode : String) {g : GrammarRule} :
    List (Instruction g) → Operands g → Code
  | [],args => accept p mode (termOf args)
  | .visit port sub :: rest,args => childBody port sub args (body p mode rest)
  | .guard probe head positive port sub :: rest,args =>
    if p.interface.hasHead (args probe.index) head == positive then
      childBody port sub args (body p mode rest)
    else body p mode rest args
  | .root :: rest,args =>
    .invoke (.root (termOf args)) fun reply =>
      match reply with
      | .reduct (_,changed) => continueAt mode g.category changed
      | .closedMiss => body p mode rest args
      | .value _ => .refuse

private theorem liftOffer {p : EvaluationLocalWords.Program} {mode : String} {t v : Pattern}
    {word longer : Word} {w : List Witness}
    (lift : ∀ {offer}, Offers p.interface mode t word offer → Offers p.interface mode t longer offer)
    (run : Evaluates p.interface mode t word w v) : Evaluates p.interface mode t longer w v := by
  cases run with
  | value available => exact .value (lift available)
  | contract available selected next => exact .contract (lift available) selected next
  | field available child rest => exact .field (lift available) child rest

private theorem child_sound {p : EvaluationLocalWords.Program} {g : GrammarRule} {mode sub : String}
    {word rest : Word} {steps : List (Instruction g)} {port : Port g} {args : Operands g}
    {reply : Reply} {w : List Witness}
    (offer : Offers p.interface mode (termOf args) word
      (.child sub ⟨args port.index,fun v => termOf (replaced args port v)⟩ rest))
    (later : ∀ {args reply w}, BodyReturns p (body p mode steps args) reply w →
      ∃ v, reply = .value v ∧ Evaluates p.interface mode (termOf args) rest w v)
    (run : BodyReturns p (childBody port sub args (body p mode steps)) reply w) :
    ∃ v, reply = .value v ∧ Evaluates p.interface mode (termOf args) word w v := by
  obtain ⟨child,first,tail,arrived,continued,rfl⟩ := run
  cases child with
  | closedMiss | reduct _ => cases arrived
  | value v =>
    obtain ⟨answer,rfl,result⟩ := later continued
    exact ⟨answer,rfl,.field offer arrived result⟩

/-- Soundness of the continuation emitted for a complete local word. The
call interpretation tracks each chosen rewrite receipt, including those
of subsidiary evaluations. The return through a closed miss preserves
the subject and runs the suffix in the original strategy. -/
theorem body_sound {p : EvaluationLocalWords.Program} {g : GrammarRule} {mode : String}
    (member : g ∈ p.presentation.terms) {word : Word} {steps : List (Instruction g)}
    (read : List.Forall₂ (Reads mode) word steps) {args : Operands g} {reply : Reply} {w : List Witness}
    (run : BodyReturns p (body p mode steps args) reply w) :
    ∃ v, reply = .value v ∧ Evaluates p.interface mode (termOf args) word w v := by
  induction read generalizing args reply w with
  | nil =>
    obtain ⟨ready,rfl,rfl⟩ := accept_sound run
    exact ⟨_,rfl,.value (.value ready)⟩
  | cons chosen _ ih =>
    cases chosen with
    | visit located => exact child_sound (.child (port_located member located args)) ih run
    | @guard guard field sub probe port tested located =>
      by_cases yes : (p.interface.hasHead (args probe.index) guard.head == guard.positive) = true
      · have holds : test p.interface (termOf args) guard = some true := by
          rw [test_port member tested args,yes]
        exact child_sound (.guardHit holds (port_located member located args)) ih
          (by simpa only [body,yes,ite_true] using run)
      · have holds : test p.interface (termOf args) guard = some false := by
          rw [test_port member tested args,Bool.eq_false_of_not_eq_true yes]
        obtain ⟨v,rfl,resumes⟩ := ih (by simpa only [body,yes,Bool.false_eq_true,ite_false] using run)
        exact ⟨v,rfl,liftOffer (.guardSkip holds) resumes⟩
    | root =>
      obtain ⟨result,first,tail,arrived,continued,rfl⟩ := run
      cases result with
      | value v => cases arrived
      | closedMiss =>
        obtain ⟨empty,rfl⟩ := arrived
        obtain ⟨v,rfl,resumes⟩ := ih continued
        exact ⟨v,rfl,liftOffer (.pass empty rfl) resumes⟩
      | reduct receipt =>
        obtain ⟨proof,changed⟩ := receipt
        obtain ⟨offered,rfl⟩ := arrived
        exact rootHit_sound offered continued

protected theorem uniqueOffer {p : EvaluationLocalWords.Program} {mode : String} {t : Pattern} {word : Word}
    {a b : Control.LocalStrategy.Offer Pattern String String Witness}
    (first : Offers p.interface mode t word a) (second : Offers p.interface mode t word b) : a = b :=
  ((inspect_iff ..).mpr first).symm.trans ((inspect_iff ..).mpr second)

open PrivateCalls.Source.EvaluationWord (uniqueOffer)

private theorem child_complete {p : EvaluationLocalWords.Program} {g : GrammarRule} {mode sub : String}
    {word rest : Word} {steps : List (Instruction g)} {port : Port g} {args : Operands g}
    {value : Pattern} {w : List Witness}
    (offer : Offers p.interface mode (termOf args) word
      (.child sub ⟨args port.index,fun v => termOf (replaced args port v)⟩ rest))
    (later : ∀ {args value w}, Evaluates p.interface mode (termOf args) rest w value →
      BodyReturns p (body p mode steps args) (.value value) w)
    (run : Evaluates p.interface mode (termOf args) word w value) :
    BodyReturns p (childBody port sub args (body p mode steps)) (.value value) w := by
  cases run with
  | value selected => cases uniqueOffer offer selected
  | contract selected _ _ => cases uniqueOffer offer selected
  | field selected child rest =>
    obtain ⟨rfl,rfl,rfl⟩ := Control.LocalStrategy.Offer.child.inj (uniqueOffer offer selected)
    exact ⟨.value _,_,_,child,later rest,rfl⟩

protected theorem suffixOffer {p : EvaluationLocalWords.Program} {mode : String} {t : Pattern} {a b : Word}
    (same : inspect p.interface mode t a = inspect p.interface mode t b)
    {out : Control.LocalStrategy.Offer Pattern String String Witness} :
    Offers p.interface mode t a out → Offers p.interface mode t b out := by
  intro selected
  exact (inspect_iff ..).mp (same.symm.trans ((inspect_iff ..).mpr selected))

open PrivateCalls.Source.EvaluationWord (suffixOffer)

/-- Conversely, each independent derivation provides valid evidence for
the body of the corresponding word. The root service interpretation
requires the complete empty menu before admitting a miss. -/
theorem body_complete {p : EvaluationLocalWords.Program} {g : GrammarRule} {mode : String}
    (member : g ∈ p.presentation.terms) {word : Word} {steps : List (Instruction g)}
    (read : List.Forall₂ (Reads mode) word steps) {args : Operands g} {value : Pattern} {w : List Witness}
    (run : Evaluates p.interface mode (termOf args) word w value) :
    BodyReturns p (body p mode steps args) (.value value) w := by
  induction read generalizing args w value with
  | nil =>
    cases run with
    | value selected =>
      cases selected with
      | value ready => simp [body,accept,ready,BodyReturns,yielded]
    | contract selected _ _ | field selected _ _ => cases selected
  | @cons item instruction word steps chosen _ ih =>
    cases chosen with
    | visit located => exact child_complete (.child (port_located member located args)) ih run
    | @guard guard field sub probe port tested located =>
      by_cases yes : (p.interface.hasHead (args probe.index) guard.head == guard.positive) = true
      · have holds : test p.interface (termOf args) guard = some true := by
          rw [test_port member tested args,yes]
        simpa only [body,yes,ite_true] using child_complete (.guardHit holds (port_located member located args)) ih run
      · have holds : test p.interface (termOf args) guard = some false := by
          rw [test_port member tested args,Bool.eq_false_of_not_eq_true yes]
        have same : inspect p.interface mode (termOf args) (.guarded guard field sub :: word) =
            inspect p.interface mode (termOf args) word := by simp [inspect,holds]
        simpa only [body,yes,Bool.false_eq_true,ite_false] using ih (liftOffer (suffixOffer same) run)
    | root =>
      cases menu : p.interface.roots (termOf args) with
      | nil =>
        have closed : p.interface.closed (termOf args) = true := rfl
        have same : inspect p.interface mode (termOf args) (.root :: word) = inspect p.interface mode (termOf args) word := by
          simp [inspect,menu,closed]
        exact ⟨.closedMiss,[],w,⟨menu,rfl⟩,ih (liftOffer (suffixOffer same) run),rfl⟩
      | cons first more =>
        have selected := Offers.fire (rest := word) menu (mode := mode)
        cases run with
        | value offered => cases uniqueOffer selected offered
        | field offered _ _ => cases uniqueOffer selected offered
        | @contract _ _ _ e reduced a z later _ offered legal next =>
          obtain ⟨rfl,rfl⟩ := Control.LocalStrategy.Offer.root.inj (uniqueOffer selected offered)
          refine ⟨.reduct (e,reduced),[e],later,⟨menu.symm ▸ legal,rfl⟩,?_,rfl⟩
          exact ⟨.value _,later,[],next,⟨rfl,rfl⟩,(List.append_nil later).symm⟩

theorem body_iff {p : EvaluationLocalWords.Program} {g : GrammarRule} {mode : String}
    (member : g ∈ p.presentation.terms) {word : Word} {steps : List (Instruction g)}
    (read : List.Forall₂ (Reads mode) word steps) (args : Operands g) (value : Pattern) (w : List Witness) :
    BodyReturns p (body p mode steps args) (.value value) w ↔
      Evaluates p.interface mode (termOf args) word w value := by
  constructor
  · intro run
    obtain ⟨v,equal,meaning⟩ := body_sound member read run
    cases equal
    exact meaning
  · exact body_complete member read

def compile (p : EvaluationLocalWords.Program) (mode sort : String) (term : Pattern) : Except String Code :=
  if (p.catalogue.lookup mode).isSome then do
    let subject ← readSubject p sort term
    let steps ← readWord subject.constructor mode (p.interface.word mode term)
    return body p mode steps subject.args
  else .error s!"unknown strategy {mode}"

theorem compile_coverage {p : EvaluationLocalWords.Program} {mode sort : String} {term : Pattern}
    (known : (p.catalogue.lookup mode).isSome = true)
    (typed : ConstructorEquality.Object (ConstructorEquality.Wire.signature p.presentation) sort term)
    (word : ∀ subject : Subject p sort term, ∃ steps : List (Instruction subject.constructor),
      List.Forall₂ (Reads mode) (p.interface.word mode term) steps) :
    ∃ code, compile p mode sort term = .ok code := by
  obtain ⟨subject,read⟩ := subject_coverage typed
  obtain ⟨steps,qualified⟩ := word subject
  exact ⟨body p mode steps subject.args,by
    simp [compile,known,read,readWord_iff.mpr qualified,bind,Except.bind,pure,Except.pure]⟩

theorem checked_compile_coverage {p : EvaluationLocalWords.Program} {mode sort : String} {term : Pattern}
    (checked : checkCoverage p = true) (known : Known p mode)
    (typed : ConstructorEquality.Object (ConstructorEquality.Wire.signature p.presentation) sort term) :
    ∃ code, compile p mode sort term = .ok code := by
  apply compile_coverage known typed
  intro subject
  obtain ⟨steps,read,_⟩ := (checkCoverage_iff p).mp checked known subject.member
  have localWord : p.interface.word mode (.apply subject.constructor.label []) = p.interface.word mode term :=
    (show p.interface.word mode (.apply subject.constructor.label []) = p.interface.word mode (termOf subject.args) from rfl).trans
      (congrArg (p.interface.word mode) subject.subject)
  exact ⟨steps,localWord ▸ read⟩

def controller (p : EvaluationLocalWords.Program) (qualified : ClosedPremises.Program p.presentation)
    (depth : Pattern → Nat) : ControllerProgram where
  entry request id code := match request with
  | .evaluate mode sort term => id = .start ∧ compile p mode sort term = .ok code
  | .root term => (PrivateCalls.Source.Controller.controller p qualified depth).entry (.root term) id code
  holds := Empty.elim

private theorem entry_sound {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {request : Request} {id : PrivateCalls.Source.Controller.RuleId} {code : Code}
    {reply : Reply} {w : List Witness}
    (entry : (controller p qualified depth).entry request id code) (run : BodyReturns p code reply w) :
    SourceReply p request reply w := by
  cases request with
  | root _ => exact root_entry_sound entry run
  | evaluate mode sort term =>
    obtain ⟨_,built⟩ := entry
    cases known : p.catalogue.lookup mode with
    | none => simp [compile,known] at built
    | some strategy =>
      cases read : readSubject p sort term with
      | error err => simp [compile,known,read,bind,Except.bind] at built
      | ok subject =>
        cases word : readWord subject.constructor mode (p.interface.word mode term) with
        | error err => simp [compile,known,read,word,bind,Except.bind] at built
        | ok steps =>
          have codeEq : body p mode steps subject.args = code := by
            simpa [compile,known,read,word,bind,Except.bind,pure,Except.pure] using built
          subst code
          obtain ⟨v,rfl,result⟩ := body_sound subject.member (readWord_iff.mp word) run
          change Evaluates p.interface mode term (p.interface.word mode term) w v
          exact (congrArg (fun t => Evaluates p.interface mode t (p.interface.word mode term) w v) subject.subject).mp result

/-- Every completed private-call execution of a whole local word reads
back to an independent evaluation derivation with the same rewrite
history. A subsidiary changes only that child's strategy. -/
theorem walk_sound {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {mode sort : String} {t v : Pattern} {trace : Events}
    (run : Walk (controller p qualified depth) ⟨.call (.evaluate mode sort t),[]⟩ trace ⟨.returned (.value v),[]⟩) :
    Evaluates p.interface mode t (p.interface.word mode t) (history trace) v := by
  exact evaluation_sound rfl (fun entry returned => entry_sound entry returned) ((walk_iff _).mp run)

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.EvaluationWord
