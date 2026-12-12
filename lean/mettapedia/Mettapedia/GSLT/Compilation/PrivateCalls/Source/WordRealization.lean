module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.EvaluationWord
public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.ControllerRealization
public import Mettapedia.GSLT.Compilation.Hosting.Premises.SharedCalls

@[expose] public section

/-! # Realization of finite constructor-word evaluations

Private returns implement the active offer of a resolved word. A
skipped guard leaves its body alone. A completed root miss prefixes a
private call to the suffix, with no guest contraction in its history.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.EvaluationWord
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Hosting.Premises.CallReturn (Evaluation Walk)
open Control.LocalStrategy (Evaluates Offer Offers Place Word inspect test)
open ClosedPremises.Reference.Frames (RootsPreserve readVisit)
open EvaluationAuthoredPrivateCalls (Operands)
open EvaluationStructuralValues.Physical (Port replaced)
open PrivateCalls.Source.Controller (Request Reply Code ControllerProgram
  accept continueAt fieldRequest history history_invoke port_located readSubject subject_coverage termOf)
open ConstructorEquality (Object)
open ConstructorEquality.Wire (signature)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)
open PrivateCalls.Source.EvaluationWord (childBody uniqueOffer suffixOffer)
open PrivateCalls.Source.Controller (root_closed root_hit port_types)

private abbrev Focus := Hosting.Premises.CallReturn.Control Request Reply Empty

private def Reports (Q : ControllerProgram) (focus : Focus) (reply : Reply) (w : List Witness) : Prop :=
  ∃ trace, Evaluation Q focus reply trace ∧ history trace = w

private theorem Reports.invoke {Q : ControllerProgram} {q : Request} {resume : Reply → Code}
    {child answer : Reply} {w z : List Witness}
    (first : Reports Q (.call q) child w) (rest : Reports Q (.run (resume child)) answer z) :
    Reports Q (.run (.invoke q resume)) answer (w ++ z) := by
  obtain ⟨trace,ran,head⟩ := first
  obtain ⟨tail,returned,last⟩ := rest
  exact ⟨_,.invoke ran returned,by rw [history_invoke,head,last]⟩

private theorem Reports.yieldValue (Q : ControllerProgram) (value : Pattern) :
    Reports Q (.run (.yield (.value value))) (.value value) [] :=
  ⟨_,.yield _,rfl⟩

private theorem root_call {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {t : Pattern} {id : PrivateCalls.Source.Controller.RuleId} {reply : Reply}
    (run : Evaluation (PrivateCalls.Source.Controller.controller p qualified depth) (.call (.root t)) reply
      [.enter id,.yield reply]) :
    Evaluation (controller p qualified depth) (.call (.root t)) reply [.enter id,.yield reply] := by
  cases run with
  | enter chosen rest =>
    cases rest with
    | yield => exact .enter chosen (.yield _)

private inductive Active : Offer Pattern String String Witness → Prop where
  | value : Active .value
  | root {first more} : Active (.root first more)
  | child {sub place tail} : Active (.child sub place tail)

/-- An active offer exposes the evidence needed to execute it. Earlier
closed misses are accounted for in the continuation's reports. -/
private inductive Exposes (p : EvaluationLocalWords.Program) (Q : ControllerProgram) (mode : String)
    {g : GrammarRule} (args : Operands g) : Offer Pattern String String Witness → Code → Prop where
  | value {b} (returned : Reports Q (.run b) (.value (termOf args)) []) : Exposes p Q mode args .value b
  | root {b first more} (menu : p.interface.roots (termOf args) = first :: more)
      (fire : ∀ {e u v w}, (e,u) ∈ first :: more →
        Reports Q (.call (.evaluate mode g.category u)) (.value v) w →
        Reports Q (.run b) (.value v) (e :: w)) :
      Exposes p Q mode args (.root first more) b
  | child {b rest sub} {field : String} (port : Port g) (steps : List (Instruction g))
      (named : readVisit g field = some port) (known : Known p sub)
      (read : List.Forall₂ (Reads mode) rest steps) (targets : CallsKnown p steps)
      (invoke : ∀ {first last v out}, Reports Q (.call (fieldRequest sub port args)) (.value v) first →
        Reports Q (.run (body p mode steps (replaced args port v))) (.value out) last →
        Reports Q (.run b) (.value out) (first ++ last)) :
      Exposes p Q mode args (.child sub ⟨args port.index,fun v => termOf (replaced args port v)⟩ rest) b

private theorem Exposes.prepend {p : EvaluationLocalWords.Program} {Q : ControllerProgram} {mode : String} {g : GrammarRule}
    {args : Operands g} {out : Offer Pattern String String Witness} {b c : Code}
    (carry : ∀ {v w}, Reports Q (.run b) (.value v) w → Reports Q (.run c) (.value v) w)
    (view : Exposes p Q mode args out b) : Exposes p Q mode args out c := by
  cases view with
  | value returned => exact .value (carry returned)
  | root menu launch => exact .root menu (fun legal next => carry (launch legal next))
  | child port steps named known read targets launch =>
    exact .child port steps named known read targets (fun child rest => carry (launch child rest))

private theorem Exposes.visit {p : EvaluationLocalWords.Program} {Q : ControllerProgram} {mode sub : String}
    {g : GrammarRule} {args : Operands g} {field : String} {rest : Word} {steps : List (Instruction g)}
    {port : Port g} (named : readVisit g field = some port) (known : Known p sub)
    (read : List.Forall₂ (Reads mode) rest steps) (targets : CallsKnown p steps) :
    Exposes p Q mode args (.child sub ⟨args port.index,fun v => termOf (replaced args port v)⟩ rest)
      (childBody port sub args (body p mode steps)) :=
  .child port steps named known read targets (fun child rest => Reports.invoke child rest)

private theorem exposes {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {mode : String} {g : GrammarRule} {args : Operands g}
    (enough : sourceHeight (termOf args) ≤ depth (termOf args)) (member : g ∈ p.presentation.terms)
    {word : Word} {steps : List (Instruction g)} (read : List.Forall₂ (Reads mode) word steps)
    (known : CallsKnown p steps) {out : Offer Pattern String String Witness}
    (offered : Offers p.interface mode (termOf args) word out) (active : Active out) :
    Exposes p (controller p qualified depth) mode args out (body p mode steps args) := by
  induction read generalizing out with
  | nil =>
    cases offered with
    | value ready =>
      exact .value (by simpa only [body,accept,ready,ite_true] using
        Reports.yieldValue (controller p qualified depth) (termOf args))
    | stuck _ => cases active
  | @cons item instruction word steps chosen read ih =>
    have calls : CallsKnown p steps := fun step member => known step (List.mem_cons_of_mem _ member)
    cases chosen with
    | @visit field sub port located =>
      have ours := Offers.child (mode := mode) (m := sub) (rest := word) (port_located member located args)
      rw [← uniqueOffer ours offered]
      have called := known (.visit port (sub.getD mode)) (by simp) rfl
      exact Exposes.visit located called read calls
    | @guard guard field sub probe port tested located =>
      by_cases yes : (p.interface.hasHead (args probe.index) guard.head == guard.positive) = true
      · have holds : test p.interface (termOf args) guard = some true := by rw [test_port member tested args,yes]
        have ours := Offers.guardHit (mode := mode) (m := sub) (rest := word) holds (port_located member located args)
        rw [← uniqueOffer ours offered]
        have called := known (.guard probe guard.head guard.positive port (sub.getD mode)) (by simp) rfl
        simpa only [body,yes,ite_true] using Exposes.visit located called read calls
      · have holds : test p.interface (termOf args) guard = some false := by
          rw [test_port member tested args,Bool.eq_false_of_not_eq_true yes]
        have same : inspect p.interface mode (termOf args) (.guarded guard field sub :: word) =
            inspect p.interface mode (termOf args) word := by simp [inspect,holds]
        simpa only [body,yes,Bool.false_eq_true,ite_false] using ih calls (suffixOffer same offered) active
    | root =>
      cases menu : p.interface.roots (termOf args) with
      | nil =>
        have closed : p.interface.closed (termOf args) = true := rfl
        have same : inspect p.interface mode (termOf args) (.root :: word) =
            inspect p.interface mode (termOf args) word := by simp [inspect,menu,closed]
        have view := ih calls (suffixOffer same offered) active
        apply Exposes.prepend (c := body p mode (.root :: steps) args) ?_ view
        intro v w rest
        exact Reports.invoke ⟨_,root_call (root_closed enough menu),rfl⟩ rest
      | cons first more =>
        rw [← uniqueOffer (Offers.fire (rest := word) menu) offered]
        refine .root menu (fun {e u v w} legal next => ?_)
        obtain ⟨i,root⟩ := root_hit (qualified := qualified) enough (menu.symm ▸ legal)
        have hit : Reports (controller p qualified depth) (.call (.root (termOf args))) (.reduct (e,u)) [e] :=
          ⟨_,root_call root,rfl⟩
        have continued : Reports (controller p qualified depth) (.run (continueAt mode g.category u)) (.value v) w := by
          obtain ⟨trace,ran,events⟩ := next
          refine ⟨_, .invoke ran (.yield _), ?_⟩
          rw [history_invoke,events]
          exact List.append_nil _
        exact Reports.invoke hit continued

private theorem enter {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {mode sort : String} {t v : Pattern} {w : List Witness}
    (coverage : WordCoverage p) (known : Known p mode) (typed : Object (signature p.presentation) sort t)
    (ready : ∀ {g : GrammarRule}, g ∈ p.presentation.terms → ∀ {args : Operands g}, termOf args = t →
      ∀ {steps}, List.Forall₂ (Reads mode) (p.interface.word mode t) steps → CallsKnown p steps →
      Object (signature p.presentation) g.category (termOf args) →
      Reports (controller p qualified depth) (.run (body p mode steps args)) (.value v) w ∧ Object (signature p.presentation) g.category v) :
    Reports (controller p qualified depth) (.call (.evaluate mode sort t)) (.value v) w ∧ Object (signature p.presentation) sort v := by
  obtain ⟨subject,read⟩ := subject_coverage typed
  obtain ⟨steps,word,targets⟩ := coverage known subject.member
  have namedWord : p.interface.word mode t = p.interface.word mode (.apply subject.constructor.label []) :=
    (congrArg (p.interface.word mode) subject.subject).symm.trans rfl
  have localWord : List.Forall₂ (Reads mode) (p.interface.word mode t) steps := namedWord.symm ▸ word
  have initial : Object (signature p.presentation) subject.constructor.category (termOf subject.args) := by
    rwa [subject.subject,subject.category]
  obtain ⟨⟨trace,ran,events⟩,done_⟩ := ready subject.member subject.subject localWord targets initial
  have built : compile p mode sort t = .ok (body p mode steps subject.args) := by
    change (p.catalogue.lookup mode).isSome = true at known
    simp [compile,known,read,readWord_iff.mpr localWord,bind,Except.bind,pure,Except.pure]
  exact ⟨⟨_,.enter ⟨rfl,built⟩ ran,events⟩,subject.category ▸ done_⟩

private theorem realizes {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} (enough : ∀ t, sourceHeight t ≤ depth t) (roots : RootsPreserve p) (coverage : WordCoverage p)
    {mode : String} {t v : Pattern} {word : Word} {w : List Witness} (run : Evaluates p.interface mode t word w v) :
    Known p mode → ∀ {g : GrammarRule}, g ∈ p.presentation.terms → ∀ {args : Operands g}, termOf args = t →
      ∀ {steps}, List.Forall₂ (Reads mode) word steps → CallsKnown p steps → Object (signature p.presentation) g.category (termOf args) →
      Reports (controller p qualified depth) (.run (body p mode steps args)) (.value v) w ∧ Object (signature p.presentation) g.category v := by
  induction run with
  | value offered =>
    rintro known g member args rfl steps read targets typed
    cases exposes (qualified := qualified) (enough _) member read targets offered .value with
    | value reported => exact ⟨reported,typed⟩
  | contract offered legal _ ih =>
    rintro known g member args rfl steps read targets typed
    cases exposes (qualified := qualified) (enough _) member read targets offered .root with
    | root menu select =>
      obtain ⟨returned,typed⟩ := enter (qualified := qualified) coverage known (roots typed (menu.symm ▸ legal)) (ih known)
      exact ⟨select legal returned,typed⟩
  | field offered _ _ child rest =>
    rintro known g member args rfl steps read targets typed
    cases exposes (qualified := qualified) (enough _) member read targets offered .child with
    | child port steps named called read targets applyReturn =>
      obtain ⟨childSort,replaceSort⟩ := port_types member named typed
      obtain ⟨returned,valueSort⟩ := enter (qualified := qualified) coverage called childSort (child called)
      obtain ⟨remaining,resultSort⟩ := rest known member rfl read targets (replaceSort _ valueSort)
      exact ⟨applyReturn returned remaining,resultSort⟩

/-- Completed private calls realize and reflect independent evaluations
of constructor words, retaining the ordered guest history. -/
theorem walk_iff_source {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} (enough : ∀ t, sourceHeight t ≤ depth t) (roots : RootsPreserve p)
    (coverage : WordCoverage p) {mode sort : String} (known : (p.catalogue.lookup mode).isSome = true)
    {t v : Pattern} (typed : Object (signature p.presentation) sort t) (w : List Witness) :
    (∃ trace, Walk (controller p qualified depth) ⟨.call (.evaluate mode sort t),[]⟩ trace
        ⟨.returned (.value v),[]⟩ ∧ history trace = w) ↔
      Evaluates p.interface mode t (p.interface.word mode t) w v := by
  constructor
  · rintro ⟨trace,run,rfl⟩
    exact walk_sound run
  · intro run
    obtain ⟨⟨trace,returned,events⟩,_⟩ := enter (qualified := qualified) coverage known typed
      (realizes enough roots coverage run known)
    exact ⟨trace,returned.walk _ [],events⟩

theorem walk_iff_machine {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} (enough : ∀ t, sourceHeight t ≤ depth t) (roots : RootsPreserve p)
    (coverage : WordCoverage p) {mode sort : String} (known : (p.catalogue.lookup mode).isSome = true)
    {t v : Pattern} (typed : Object (signature p.presentation) sort t) (w : List Witness) :
    (∃ trace, Walk (controller p qualified depth) ⟨.call (.evaluate mode sort t),[]⟩ trace
        ⟨.returned (.value v),[]⟩ ∧ history trace = w) ↔
      Control.LocalStrategy.Path p.interface (.search (.eval (kind := mode) t .nil)) w (.search (.ret v .nil)) :=
  (walk_iff_source enough roots coverage known typed w).trans (Control.LocalStrategy.machine_iff ..).symm

/-- Supply the arena with the executable constructor and root menus.
Root entries retain the service's original producer order. -/
def effective (p : EvaluationLocalWords.Program) (qualified : ClosedPremises.Program p.presentation)
    (depth : Pattern → Nat) : Hosting.Premises.SharedCalls.Effective (controller p qualified depth) where
  entries
    | .evaluate mode sort term => ((compile p mode sort term).toOption.map (fun b => (.start,b))).toList
    | .root term => PrivateCalls.Source.Controller.entries p qualified depth (.root term)
  entry_iff := by
    intro request id code
    cases request with
    | evaluate mode sort term =>
      change (id,code) ∈ ((compile p mode sort term).toOption.map (fun b => (.start,b))).toList ↔
        id = .start ∧ compile p mode sort term = .ok code
      cases compile p mode sort term with
      | error _ => simp [Except.toOption]
      | ok _ => simp [Except.toOption,eq_comm]
    | root _ => rfl
  test := Empty.elim
  test_iff := fun {condition} => condition.elim

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.EvaluationWord
