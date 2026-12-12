module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.ControllerReadback
public import Mettapedia.GSLT.Compilation.EvaluationGuardedRouteCoverage
import Mettapedia.GSLT.Compilation.EvaluationGuardedFrameCoverage

@[expose] public section

/-! # Realization of finite authored derivations by private returns

The realization uses the declared child sort and the root scanner's
subject-reduction theorem. The descent bound closes each root request.
It places no bound on the number of such requests in an evaluation.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.Controller
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Hosting.Premises.CallReturn
open Control.LocalStrategy (Evaluates Offers Offer Item Place Word inspect_iff)
open ClosedPremises.Reference.Frames (LocalVisits RootsPreserve readPorts readVisit wordAt Plan)
open EvaluationAuthoredPrivateCalls (Operands bodyWith)
open EvaluationStructuralValues.Physical (Port replaced replaced_args)
open PrivateCalls.Source.RootCalls (Answer completedAt completedAt_iff)
open ConstructorEquality (Object Objects)
open ConstructorEquality.Wire (signature)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)
open ClosedPremises.Reference.Frames (parameters_of port_in_signature)

private abbrev Control := Hosting.Premises.CallReturn.Control Request Reply Empty

private def visits (names : List String) : Word := names.map fun field => Item.field field none

private structure Phase (p : EvaluationLocalWords.Program) (mode sort : String) (term : Pattern) (word : Word) where
  g : GrammarRule
  member : g ∈ p.presentation.terms
  category : g.category = sort
  args : Operands g
  subject : termOf args = term
  plan : Plan p mode g.label
  names : List String
  ports : List (Port g)
  resolved : List.Forall₂ (fun name port => readVisit g name = some port) names ports
  remaining : visits names ++ plan.ending = word

private def Phase.body {p mode sort t word} (phase : Phase p mode sort t word) : Code :=
  constructorBody phase.plan phase.ports phase.args

private theorem Phase.fromInput {p mode sort t} (input : Input p mode sort t) :
    ∃ phase : Phase p mode sort t (p.interface.word mode t), phase.body = input.body := by
  have mapped : input.plan.visits.mapM (readVisit input.constructor) = some input.ports := by
    simpa [readPorts,input.plan.read,Except.toOption] using input.visits
  have resolved := Mettapedia.Data.List.option_mapM_forall₂ (readVisit input.constructor) _ _ mapped
  have wordAtSubject : wordAt p mode input.constructor.label = p.interface.word mode t := calc
    _ = p.interface.word mode (termOf input.args) := rfl
    _ = _ := congrArg (p.interface.word mode) input.subject
  have remaining := input.plan.authored.symm.trans wordAtSubject
  exact ⟨⟨input.constructor,input.member,input.category,input.args,input.subject,input.plan,
    input.plan.visits,input.ports,resolved,remaining⟩,rfl⟩

private def Returns {p : EvaluationLocalWords.Program} (qualified : ClosedPremises.Program p.presentation)
    (depth : Pattern → Nat) (sort : String) (focus : Control) (word : List Witness) (value : Pattern) : Prop :=
  ∃ trace, Evaluation (controller p qualified depth) focus (.value value) trace ∧
    history trace = word ∧ Object (signature p.presentation) sort value

private theorem enter {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {mode sort : String} {t v : Pattern} {word : List Witness}
    (source : LocalVisits p mode) (typed : Object (signature p.presentation) sort t)
    (phase : ∀ phase : Phase p mode sort t (p.interface.word mode t),
      Returns qualified depth sort (.run phase.body) word v) :
    Returns qualified depth sort (.call (.evaluate mode sort t)) word v := by
  obtain ⟨code,built⟩ := typed_coverage source typed
  obtain ⟨input,body⟩ := compile_spec built
  obtain ⟨layout,actual⟩ := Phase.fromInput input
  obtain ⟨trace,run,history_,sort_⟩ := phase layout
  rw [actual,body] at run
  have entry : (controller p qualified depth).entry (.evaluate mode sort t) .start code := by
    simp [controller,entries,built,Except.toOption]
  exact ⟨_,.enter entry run,history_,sort_⟩

private theorem objects_set {sig : ConstructorEquality.Signature} {sorts : List String} {xs : List Pattern}
    (args : Objects sig sorts xs) {index : Nat} {sort : String} (slot : sorts[index]? = some sort) :
    (∀ inRange : index < xs.length, Object sig sort xs[index]) ∧
      ∀ value, Object sig sort value → Objects sig sorts (xs.set index value) := by
  induction index generalizing sorts xs with
  | zero =>
    cases args with
    | nil => simp at slot
    | cons head more =>
      obtain rfl : _ = sort := Option.some.inj slot
      exact ⟨fun _ => head,fun _ value => .cons value more⟩
  | succ index ih =>
    cases args with
    | nil => simp at slot
    | cons head more =>
      obtain ⟨child,set⟩ := ih more slot
      exact ⟨fun inRange => child (Nat.lt_of_succ_lt_succ inRange),fun value typed => .cons head (set value typed)⟩

protected theorem port_types {p : EvaluationLocalWords.Program} {g : GrammarRule}
    (member : g ∈ p.presentation.terms) {args : Operands g} {field : String} {port : Port g}
    (resolved : readVisit g field = some port) (typed : Object (signature p.presentation) g.category (termOf args)) :
    Object (signature p.presentation) port.sort (args port.index) ∧
      ∀ v, Object (signature p.presentation) port.sort v → Object (signature p.presentation) g.category (termOf (replaced args port v)) := by
  obtain ⟨selected,name,sort⟩ := visit_parameter resolved
  let declared : ClosedPremises.Reference.Frames.Port p g.label field :=
    ⟨g.params,parameters_of member,port.index,selected,port.sort,name,sort⟩
  cases typed with
  | @app _ _ fields _ signature_ operands =>
    have chosen : fields[port.index.val]? = some port.sort := (port_in_signature member declared signature_).1
    obtain ⟨child,set⟩ := objects_set operands chosen
    refine ⟨?_,fun v value => ?_⟩
    · have width : port.index.val < (List.ofFn args).length := by simp
      simpa only [List.getElem_ofFn] using child width
    · rw [termOf,replaced_args]
      exact .app signature_ (set v value)

private theorem root_returns {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {t : Pattern} {id : RuleId} {reply : Reply}
    (member : (id,reply) ∈ rootReplies qualified (depth t) t) :
    Evaluation (controller p qualified depth) (.call (.root t)) reply [.enter id,.yield reply] :=
  .enter (List.mem_map_of_mem member) (.yield _)

protected theorem root_closed {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {t : Pattern} (enough : sourceHeight t ≤ depth t) (empty : p.interface.roots t = []) :
    Evaluation (controller p qualified depth) (.call (.root t)) .closedMiss [.enter .miss,.yield .closedMiss] := by
  have menu : p.interface.roots t = EvaluationPremiseMachine.run (EvaluationPremiseMachine.table p.presentation) t :=
    p.source.roots.run_eq_ordinary qualified.admitted t
  have done_ : completedAt qualified (depth t) t = some [] :=
    (completedAt_iff qualified).mpr ⟨enough,empty.symm.trans menu⟩
  exact root_returns (by simp [rootReplies,done_])

protected theorem root_hit {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {t : Pattern} (enough : sourceHeight t ≤ depth t) {answer : Answer}
    (found : answer ∈ p.interface.roots t) :
    ∃ i, Evaluation (controller p qualified depth) (.call (.root t)) (.reduct answer)
      [.enter (.hit i),.yield (.reduct answer)] := by
  have closed : completedAt qualified (depth t) t = some (p.interface.roots t) :=
    (completedAt_iff qualified).mpr ⟨enough,p.source.roots.run_eq_ordinary qualified.admitted t⟩
  obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp found
  have member : (answer,i) ∈ (p.interface.roots t).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr index
  refine ⟨i,root_returns ?_⟩
  unfold rootReplies
  rw [closed]
  cases menu : p.interface.roots t with
  | nil => simp [menu] at found
  | cons first more => exact List.mem_map_of_mem (menu ▸ member)

open PrivateCalls.Source.Controller (port_types root_closed root_hit)

private theorem terminal_value {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {mode sort : String} {t : Pattern} {ending : Word}
    (endingWell : ending = [] ∨ ending = [.root]) (enough : sourceHeight t ≤ depth t)
    (available : Offers p.interface mode t ending .value) (typed : Object (signature p.presentation) sort t) :
    Returns qualified depth sort (.run (terminalCode p mode sort (!ending.isEmpty) t)) [] t := by
  rcases endingWell with rfl | rfl
  · cases available with
    | value ready =>
      refine ⟨[.yield (.value t)],?_,rfl,typed⟩
      change Evaluation (controller p qualified depth) (.run (accept p mode t)) (.value t) [.yield (.value t)]
      rw [accept,ite_eq_left ready]
      exact .yield _
  · cases available with
    | pass empty _ result =>
      cases result with
      | value ready =>
        have root := root_closed (qualified := qualified) enough empty
        have value : Evaluation (controller p qualified depth) (.run (accept p mode t)) (.value t)
            [.yield (.value t)] := by
          rw [accept,ite_eq_left ready]
          exact .yield _
        exact ⟨_,.invoke root value,rfl,typed⟩

private theorem contracted {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} {mode sort : String} {t u v : Pattern} {ending : Word} {w : List Witness}
    (endingWell : ending = [] ∨ ending = [.root]) (enough : sourceHeight t ≤ depth t)
    {first : Answer} {more : List Answer} {proof : Witness}
    (offered : Offers p.interface mode t ending (.root first more)) (member : (proof,u) ∈ first :: more)
    (later : Returns qualified depth sort (.call (.evaluate mode sort u)) w v) :
    Returns qualified depth sort (.run (terminalCode p mode sort (!ending.isEmpty) t)) (proof :: w) v := by
  rcases endingWell with rfl | rfl
  · cases offered
  · cases offered with
    | pass _ _ follow => cases follow
    | fire menu =>
      obtain ⟨i,root⟩ := root_hit (qualified := qualified) enough (menu.symm ▸ member)
      obtain ⟨trace,run,other,typed⟩ := later
      have resume : Evaluation (controller p qualified depth) (.run (continueAt mode sort u))
          (.value v) (.push (.evaluate mode sort u) :: trace ++ [.pop (.value v),.yield (.value v)]) :=
        .invoke run (.yield _)
      refine ⟨_,.invoke root resume,?_,typed⟩
      rw [history_invoke,history_invoke,other]
      change [proof] ++ (w ++ []) = proof :: w
      rw [List.append_nil]
      rfl

private theorem selected_child {p : EvaluationLocalWords.Program} {mode : String} {g : GrammarRule}
    (member : g ∈ p.presentation.terms) {field : String} {port : Port g}
    (resolved : readVisit g field = some port) (args : Operands g) (rest : Word) :
    Offers p.interface mode (termOf args) (.field field none :: rest)
      (.child mode ⟨args port.index,fun v => termOf (replaced args port v)⟩ rest) :=
  .child (port_located member resolved args)

private theorem realizes {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} (enough : ∀ t, sourceHeight t ≤ depth t) (roots : RootsPreserve p)
    {mode : String} {term value : Pattern} {word : Word} {w : List Witness}
    (ev : Evaluates p.interface mode term word w value) :
    LocalVisits p mode → ∀ {sort : String}, Object (signature p.presentation) sort term → (phase : Phase p mode sort term word) →
      Returns qualified depth sort (.run phase.body) w value := by
  induction ev with
  | value selected =>
    rintro _ _ typed ⟨g,member,rfl,args,rfl,plan,names,ports,resolved,rfl⟩
    cases resolved with
    | nil => exact terminal_value plan.terminal (enough _) selected typed
    | cons hd _ => cases selected
  | @contract mode term word proof changed first more w value selected member _ ih =>
    rintro source _ typed ⟨g,declared,rfl,args,rfl,plan,names,ports,resolved,rfl⟩
    cases resolved with
    | nil =>
      have menu : p.interface.roots (termOf args) = first :: more := by
        rcases plan.terminal with h | h <;> simp only [visits,List.map_nil,List.nil_append,h] at selected
        · cases selected
        · cases selected with
          | pass _ _ impossible => cases impossible
          | fire found => exact found
      have available := roots typed (menu.symm ▸ member)
      exact contracted plan.terminal (enough _) selected member (enter source available (ih source available))
    | cons hd _ => cases selected
  | @field mode term word sub at_ rest w value z result selected _ _ child rest_ih =>
    rintro source _ typed ⟨g,declared,rfl,args,rfl,plan,names,ports,resolved,rfl⟩
    cases resolved with
    | nil =>
      rcases plan.terminal with h | h <;> simp only [visits,List.map_nil,List.nil_append,h] at selected
      · cases selected
      · cases selected with
        | pass _ _ impossible => cases impossible
    | @cons f port names ports hd tl =>
      let word := visits names ++ plan.ending
      let place : Place Pattern := ⟨args port.index,fun v => termOf (replaced args port v)⟩
      have ours : Offers p.interface mode (termOf args) (.field f none :: word) (.child mode place word) :=
        selected_child declared hd args word
      have unique := (inspect_iff ..).mpr selected |>.symm.trans ((inspect_iff ..).mpr ours)
      obtain ⟨modeEq,placeEq,wordEq⟩ := Offer.child.inj unique
      subst sub at_ rest
      obtain ⟨childTyped,rebuild⟩ := port_types declared hd typed
      obtain ⟨a,ran,read,done_⟩ := enter (qualified := qualified) (depth := depth) source childTyped (child source childTyped)
      let next : Phase p mode g.category (place.put value) word :=
        ⟨g,declared,rfl,replaced args port value,rfl,plan,names,ports,tl,rfl⟩
      obtain ⟨b,rest,tail,result⟩ := rest_ih source (rebuild value done_) next
      exact ⟨_,.invoke ran rest,by rw [history_invoke,read,tail],result⟩

/-- At a sufficient root service depth, finite complete controller runs
are exactly the source derivations with the stated ordered rewrite
history. The source qualification derives every called port and sort. -/
theorem walk_iff_source {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} (enough : ∀ t, sourceHeight t ≤ depth t) (roots : RootsPreserve p)
    {mode sort : String} (source : LocalVisits p mode) {t v : Pattern} (typed : Object (signature p.presentation) sort t)
    (w : List Witness) :
    (∃ trace, Walk (controller p qualified depth) ⟨.call (.evaluate mode sort t),[]⟩ trace
        ⟨.returned (.value v),[]⟩ ∧ history trace = w) ↔
      Evaluates p.interface mode t (p.interface.word mode t) w v := by
  constructor
  · rintro ⟨trace,ran,rfl⟩
    exact walk_sound ran
  · intro derivation
    obtain ⟨trace,ran,exact_,_⟩ := enter (qualified := qualified) (depth := depth) source typed
      (realizes enough roots derivation source typed)
    exact ⟨trace,ran.walk _ [],exact_⟩

/-- The private calls and the derived refocusing machine realize the
same finite observations on qualified inputs. -/
theorem walk_iff_machine {p : EvaluationLocalWords.Program} {qualified : ClosedPremises.Program p.presentation}
    {depth : Pattern → Nat} (enough : ∀ t, sourceHeight t ≤ depth t) (roots : RootsPreserve p)
    {mode sort : String} (source : LocalVisits p mode) {t v : Pattern} (typed : Object (signature p.presentation) sort t)
    (w : List Witness) :
    (∃ trace, Walk (controller p qualified depth) ⟨.call (.evaluate mode sort t),[]⟩ trace
        ⟨.returned (.value v),[]⟩ ∧ history trace = w) ↔
      Control.LocalStrategy.Path p.interface (.search (.eval (kind := mode) t .nil)) w (.search (.ret v .nil)) :=
  (walk_iff_source enough roots source typed w).trans (Control.LocalStrategy.machine_iff ..).symm

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.Controller
