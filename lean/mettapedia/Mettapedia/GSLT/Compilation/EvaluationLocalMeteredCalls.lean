module

public import Batteries.Tactic.OpenPrivate
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSourceDelivery
public import Mettapedia.GSLT.Compilation.Hosting.Premises.SharedCalls
public import Mettapedia.GSLT.Control.LocalStrategyBudgetDelivery
import all Mettapedia.GSLT.Control.LocalStrategyBudgetDelivery
public import Mettapedia.GSLT.Control.LocalStrategyBudgetDeterminacy

/-! # Guest budgets in constructor-local premise calls

A guarded root consumes a unit before the caller evaluates its reduct.
An unpaid candidate publishes its redex. When an operand reports a cut,
the caller publishes that cut with its earlier history. A returned operand
resumes the caller with the remaining allowance.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalMeteredCalls

abbrev Outcome (T E : Type) := List E × Control.LocalStrategy.Budget.Result T E
open Control.LocalStrategy (Language Item Offer Path Config Stack inspect inspect_iff signature)
open Control.LocalStrategy.Budget (Result Run)
open Control.LocalStrategy.Progress (Ready Total)
open Mettapedia.Machines.Refocusing (Configuration)
open private child_of_offer from Mettapedia.GSLT.Control.LocalStrategyBudgetDelivery

variable {T M F E : Type}

inductive Delivers (language : Language T M F E) :
    Nat → M → T → List (Item M F) → List E → Result T E → Prop where
  | value {fuel m t word} (ready : inspect language m t word = .value) :
      Delivers language fuel m t word [] (.answer t)
  | cut {m t word first more e u} (ready : inspect language m t word = .root first more)
      (chosen : (e,u) ∈ first :: more) : Delivers language 0 m t word [] (.pending t e)
  | root {fuel m t word first more e u history result} (ready : inspect language m t word = .root first more)
      (chosen : (e,u) ∈ first :: more) (next : Delivers language fuel m u (language.word m u) history result) :
      Delivers language (fuel + 1) m t word (e :: history) result
  | resume {fuel m t word sub x rest earlier v later result}
      (ready : inspect language m t word = .child sub x rest)
      (child : Delivers language fuel sub x.child (language.word sub x.child) earlier (.answer v))
      (next : Delivers language (fuel - earlier.length) m (x.put v) rest later result) :
      Delivers language fuel m t word (earlier ++ later) result
  | childCut {fuel m t word sub x rest history redex event}
      (ready : inspect language m t word = .child sub x rest)
      (child : Delivers language fuel sub x.child (language.word sub x.child) history (.pending redex event)) :
      Delivers language fuel m t word history (.pending redex event)

private def place (language : Language T M F E) {m root : M} (stack : Stack T M F E root m)
    (term : T) (word : List (Item M F)) : Config T M F E root :=
  Configuration.dispatch stack ((inspect language m term word).decision m term)

variable {language : Language T M F E}

private theorem realizes {fuel m t word history result} (h : Delivers language fuel m t word history result) :
    ∀ {root : M} (stack : Stack T M F E root m),
      match result with
      | .answer v => Path language (place language stack t word) history (.search (.ret v stack)) ∧ history.length ≤ fuel
      | .pending red e => Run language fuel (place language stack t word) history (.pending red e) := by
  induction h with
  | value ready =>
    intro root stack
    rw [place,ready]
    exact ⟨.nil,Nat.zero_le _⟩
  | cut ready chosen =>
    intro root stack
    rw [place,ready]
    exact .step (List.mem_map_of_mem chosen) (Nat.zero_le _) (.stop (.pending ..))
  | @root fuel m t word first more e u history result ready chosen _ ih =>
    intro root stack
    let atRoot : Config T M F E root := .focus stack (t,first,more)
    let attempted : Config T M F E root := .attempt stack (t,first,more) (e,u)
    have head : place language stack t word = atRoot := by rw [place,ready]; rfl
    have prefixPath : Path language atRoot [e] (place language stack u (language.word m u)) :=
      .cons (r := attempted) (List.mem_map_of_mem chosen)
        (.cons (r := .search (.eval u stack)) List.mem_cons_self (.cons List.mem_cons_self .nil))
    rw [head]
    cases result with
    | answer v =>
      obtain ⟨rest,within⟩ := ih stack
      exact ⟨prefixPath.append rest,by rw [List.length_cons]; omega⟩
    | pending red event =>
      exact Run.prepend (fuel := fuel + 1) prefixPath (by simp) (by simpa using ih stack)
  | @resume fuel m t word sub x rest earlier v later result ready _ _ childIH restIH =>
    intro root stack
    let frame : (signature T M F E).Frame m sub := ⟨x.put,rest⟩
    have enter : Path language (place language stack t word) []
        (place language (stack.cons frame) x.child (language.word sub x.child)) := by
      rw [place,ready]
      exact .cons List.mem_cons_self .nil
    obtain ⟨child,enough⟩ := childIH (stack.cons frame)
    have returned : Path language (.search (.ret v (stack.cons frame))) [] (place language stack (x.put v) rest) :=
      .cons List.mem_cons_self .nil
    have earlierPath : Path language (place language stack t word) earlier (place language stack (x.put v) rest) := by
      simpa only [List.nil_append,List.append_nil] using (enter.append child).append returned
    cases result with
    | answer v =>
      obtain ⟨tail,within⟩ := restIH stack
      exact ⟨earlierPath.append tail,by rw [List.length_append]; omega⟩
    | pending red event => exact Run.prepend earlierPath enough (restIH stack)
  | @childCut fuel m t word sub x rest history red event ready _ childIH =>
    intro root stack
    let frame : (signature T M F E).Frame m sub := ⟨x.put,rest⟩
    have enter : Path language (place language stack t word) []
        (place language (stack.cons frame) x.child (language.word sub x.child)) := by
      rw [place,ready]
      exact .cons List.mem_cons_self .nil
    simpa only [List.nil_append] using Run.prepend (fuel := fuel) enter (by simp) (by simpa using childIH (stack.cons frame))

private theorem delivered {allowed : M → Prop} {domain : T → Prop} (total : Total language allowed domain)
    (rank : T → Nat) (smaller : ∀ t f x, language.locate t f = some x → rank x.child < rank t)
    (fuel : Nat) (mode : M) (term : T) (word : List (Item M F)) (active : allowed mode)
    (ready : Ready language allowed domain mode term (inspect language mode term word)) :
    ∃ history result, Delivers language fuel mode term word history result ∧ history.length ≤ fuel ∧
      ∀ {v}, result = .answer v → domain v ∧ (history = [] → v = term) := by
  generalize eq : inspect language mode term word = selected at ready
  cases ready with
  | value typed =>
    refine ⟨[],_,.value eq,by simp,?_⟩
    intro _ same
    cases same
    exact ⟨typed,fun _ => rfl⟩
  | @root _ candidate typed =>
    obtain ⟨event,reduct⟩ := candidate
    cases fuel with
    | zero =>
      refine ⟨[],_,.cut eq List.mem_cons_self,by simp,?_⟩
      intro _ same
      cases same
    | succ left =>
      obtain ⟨history,result,ran,within,returns⟩ := delivered total rank smaller left mode reduct
        (language.word mode reduct) active (total mode reduct active typed)
      exact ⟨_,result,.root eq List.mem_cons_self ran,by simp; omega,
        fun answered => ⟨(returns answered).1,fun impossible => by cases impossible⟩⟩
  | @child _ sub x rest childMode childOK resume =>
    obtain ⟨⟨field,found⟩,shorter⟩ := child_of_offer ((inspect_iff ..).mp eq)
    have below := smaller term field x found
    obtain ⟨earlier,result,child,enough,returned⟩ := delivered total rank smaller fuel sub x.child
      (language.word sub x.child) childMode (total _ _ childMode childOK)
    cases result with
    | pending redex event =>
      exact ⟨_,_,.childCut eq child,enough,fun impossible => by cases impossible⟩
    | answer replacement =>
      have restores (empty : earlier = []) : x.put replacement = term := by
        rw [(returned rfl).2 empty,language.readback found]
      have decreases : fuel - earlier.length < fuel ∨ (fuel - earlier.length = fuel ∧ x.put replacement = term) := by
        cases earlier with
        | nil => exact .inr ⟨rfl,restores rfl⟩
        | cons e es => exact .inl (by simp only [List.length_cons] at enough ⊢; omega)
      obtain ⟨later,result,ran,within,returns⟩ := delivered total rank smaller (fuel - earlier.length) mode
        (x.put replacement) rest active (resume _ (returned rfl).1)
      refine ⟨_,result,.resume eq child ran,by rw [List.length_append]; omega,?_⟩
      intro v same
      obtain ⟨typed,final⟩ := returns same
      refine ⟨typed,fun empty => ?_⟩
      obtain ⟨first,last⟩ := List.append_eq_nil_iff.mp empty
      exact (final last).trans (restores first)
termination_by (fuel,rank term,word.length)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ below)
  · rcases decreases with paid | ⟨sameFuel,restored⟩
    · exact Prod.Lex.left _ _ paid
    · rw [sameFuel,restored]
      exact Prod.Lex.right _ (Prod.Lex.right _ shorter)

theorem refocused {mode : M} {term : T} {fuel history result}
    (delivery : Delivers language fuel mode term (language.word mode term) history result) :
    Run language fuel (.search (.eval (kind := mode) term .nil)) history result := by
  have enter : Path language (.search (.eval (kind := mode) term .nil)) []
    (place language .nil term (language.word mode term)) := .cons List.mem_cons_self .nil
  cases result with
  | answer value =>
    obtain ⟨path,within⟩ := realizes delivery .nil
    exact (Control.LocalStrategy.Budget.answer_iff ..).mpr ⟨by simpa using enter.append path,within⟩
  | pending redex event =>
    simpa only [List.nil_append] using Run.prepend (fuel := fuel) enter (by simp) (by simpa using realizes delivery .nil)

/-- On the total single-root class the metered premises produce precisely
the source observation, even when the unrestricted run never returns. -/
theorem refocused_iff {allowed : M → Prop} {domain : T → Prop} (total : Total language allowed domain)
    (rank : T → Nat) (smaller : ∀ t f x, language.locate t f = some x → rank x.child < rank t)
    (single : ∀ t, (language.roots t).length ≤ 1) {mode : M} {term : T} (active : allowed mode)
    (valid : domain term) (fuel : Nat) (history : List E) (result : Result T E) :
    Delivers language fuel mode term (language.word mode term) history result ↔
      Run language fuel (.search (.eval (kind := mode) term .nil)) history result := by
  constructor
  · exact refocused
  · intro source
    obtain ⟨actualHistory,actual,derived,_,_⟩ := delivered total rank smaller fuel mode term
      (language.word mode term) active (total mode term active valid)
    obtain ⟨rfl,rfl⟩ := Control.LocalStrategy.Budget.unique_loaded single source (refocused derived)
    exact derived

open Hosting.Premises.CallReturn

structure Request (T M F : Type) where
  fuel : Nat
  mode : M
  term : T
  word : List (Item M F)
  deriving DecidableEq

structure Reply (T E : Type) where
  result : Result T E
  history : List E
  remaining : Nat

abbrev Code (T M F E : Type) := Body (Request T M F) (Reply T E) Empty

def request (language : Language T M F E) (fuel : Nat) (mode : M) (term : T) : Request T M F :=
  ⟨fuel,mode,term,language.word mode term⟩

def afterRoot (language : Language T M F E) (q : Request T M F) (chosen : E × T) : Code T M F E :=
  match q.fuel with
  | 0 => .yield ⟨.pending q.term chosen.1,[],0⟩
  | left + 1 => .invoke (request language left q.mode chosen.2) fun next =>
      .yield { next with history := chosen.1 :: next.history }

def visit (language : Language T M F E) (q : Request T M F) (sub : M)
    (x : Control.LocalStrategy.Place T) (rest : List (Item M F)) : Code T M F E :=
  .invoke (request language q.fuel sub x.child) fun child =>
    match child.result with
    | .pending .. => .yield child
    | .answer v => .invoke ⟨child.remaining,q.mode,x.put v,rest⟩ fun next =>
        .yield { next with history := child.history ++ next.history }

def entries (language : Language T M F E) (q : Request T M F) : List (Nat × Code T M F E) :=
  match inspect language q.mode q.term q.word with
  | .value => [(0,.yield ⟨.answer q.term,[],q.fuel⟩)]
  | .root a as => (a :: as).zipIdx.map fun (chosen,ordinal) => (ordinal,afterRoot language q chosen)
  | .child sub x rest => [(0,visit language q sub x rest)]
  | .pending | .stuck => []

def controller (language : Language T M F E) : Program (Request T M F) (Reply T E) Empty Nat where
  entry q ordinal body := (ordinal,body) ∈ entries language q
  holds := Empty.elim

def effective (language : Language T M F E) : Hosting.Premises.SharedCalls.Effective (controller language) where
  entries := entries language
  entry_iff := Iff.rfl
  test := Empty.elim
  test_iff := fun {guard} => guard.elim

/-- Source delivery together with the residue of the initial guest allowance. -/
def Meaning (language : Language T M F E) (q : Request T M F) (reply : Reply T E) : Prop :=
  Delivers language q.fuel q.mode q.term q.word reply.history reply.result ∧
    reply.remaining = q.fuel - reply.history.length

private theorem entered {q : Request T M F} {id : Nat} {body : Code T M F E} {reply : Reply T E}
    (selected : (controller language).entry q id body)
    (returned : body.holdsIn (controller language).holds (Meaning language) reply) : Meaning language q reply := by
  change (id,body) ∈ entries language q at selected
  cases next : inspect language q.mode q.term q.word with
  | pending | stuck => simp [entries,next] at selected
  | value =>
    simp only [entries,next,List.mem_singleton,Prod.mk.injEq] at selected
    obtain ⟨_,rfl⟩ := selected
    obtain rfl : Reply.mk (.answer q.term) [] q.fuel = reply := returned
    exact ⟨.value next,rfl⟩
  | root first more =>
    simp only [entries,next] at selected
    obtain ⟨⟨⟨e,u⟩,ordinal⟩,member,equal⟩ := List.mem_map.mp selected
    cases equal
    have chosen := List.fst_mem_of_mem_zipIdx member
    rcases q with ⟨fuel,mode,term,word⟩
    cases fuel with
    | zero =>
      obtain rfl : Reply.mk (.pending term e) [] 0 = reply := returned
      exact ⟨.cut next chosen,rfl⟩
    | succ left =>
      obtain ⟨⟨result,history,remaining⟩,⟨evaluated,balance⟩,rfl⟩ := returned
      exact ⟨.root next chosen evaluated,by simpa [request] using balance⟩
  | child which x rest =>
    simp only [entries,next,List.mem_singleton,Prod.mk.injEq] at selected
    obtain ⟨_,rfl⟩ := selected
    obtain ⟨⟨result,earlier,left⟩,⟨child,balance⟩,returned⟩ := returned
    change left = q.fuel - earlier.length at balance
    subst left
    cases result with
    | pending red e =>
      obtain rfl : Reply.mk (.pending red e) earlier (q.fuel - earlier.length) = reply := returned
      exact ⟨.childCut next child,rfl⟩
    | answer v =>
      obtain ⟨⟨out,later,remaining⟩,⟨evaluated,tailBalance⟩,rfl⟩ := returned
      exact ⟨.resume next child evaluated,by simpa only [List.length_append,Nat.sub_add_eq] using tailBalance⟩

private theorem callRealizes {fuel m t word history result} (source : Delivers language fuel m t word history result) :
    ∃ trace, Evaluation (controller language) (.call ⟨fuel,m,t,word⟩)
      ⟨result,history,fuel - history.length⟩ trace := by
  induction source with
  | value ready => exact ⟨_,.enter (r := 0) (by simp [controller,entries,ready]) (.yield _)⟩
  | @cut m t word first more e u ready chosen =>
    obtain ⟨ordinal,atIndex⟩ := List.mem_iff_getElem?.mp chosen
    have indexed := List.mk_mem_zipIdx_iff_getElem?.mpr atIndex
    refine ⟨_,.enter (r := ordinal) (b := afterRoot language ⟨0,m,t,word⟩ (e,u)) ?_ (.yield _)⟩
    simp only [controller,entries,ready]
    exact List.mem_map.mpr ⟨((e,u),ordinal),indexed,rfl⟩
  | @root fuel m t word first more e u history result ready chosen _ ih =>
    obtain ⟨ordinal,atIndex⟩ := List.mem_iff_getElem?.mp chosen
    have indexed := List.mk_mem_zipIdx_iff_getElem?.mpr atIndex
    obtain ⟨_,ran⟩ := ih
    have sameFuel : fuel + 1 - (e :: history).length = fuel - history.length := by
      simp only [List.length_cons]
      omega
    rw [sameFuel]
    refine ⟨_,.enter (r := ordinal) (b := afterRoot language ⟨fuel+1,m,t,word⟩ (e,u)) ?_ (.invoke ran (.yield _))⟩
    simp only [controller,entries,ready]
    exact List.mem_map.mpr ⟨((e,u),ordinal),indexed,rfl⟩
  | @resume fuel m t word sub x rest earlier v later result ready _ _ childIH tailIH =>
    obtain ⟨_,child⟩ := childIH
    obtain ⟨_,restRun⟩ := tailIH
    have chosen : (controller language).entry ⟨fuel,m,t,word⟩ 0 (visit language ⟨fuel,m,t,word⟩ sub x rest) := by
      simp [controller,entries,ready]
    have sameFuel : fuel - (earlier ++ later).length = fuel - earlier.length - later.length := by
      simp only [List.length_append,Nat.sub_add_eq]
    rw [sameFuel]
    exact ⟨_,.enter chosen (.invoke child (.invoke restRun (.yield _)))⟩
  | @childCut fuel m t word sub x rest history red event ready _ ih =>
    obtain ⟨_,child⟩ := ih
    have chosen : (controller language).entry ⟨fuel,m,t,word⟩ 0 (visit language ⟨fuel,m,t,word⟩ sub x rest) := by
      simp [controller,entries,ready]
    exact ⟨_,.enter chosen (.invoke child (.yield _))⟩

/-- Every completed private call supplies a source derivation and the
exact residue of its initial guest allowance. -/
theorem walk_iff_delivers (language : Language T M F E) (q : Request T M F) (reply : Reply T E) :
    (∃ trace, Walk (controller language) ⟨.call q,[]⟩ trace ⟨.returned reply,[]⟩) ↔
      Delivers language q.fuel q.mode q.term q.word reply.history reply.result ∧
      reply.remaining = q.fuel - reply.history.length := by
  constructor
  · rintro ⟨trace,walk⟩
    exact ((walk_iff _).mp walk).sound _ (fun _ _ _ _ => entered)
  · rintro ⟨derived,balance⟩
    rcases q with ⟨fuel,mode,term,word⟩
    rcases reply with ⟨result,history,left⟩
    obtain rfl : left = fuel - history.length := balance
    obtain ⟨trace,ran⟩ := callRealizes derived
    exact ⟨trace,ran.walk _ []⟩

/-- Every finite guest allowance settles on the qualified total domain,
including subjects whose unrestricted evaluation runs forever. -/
theorem all_allowances {allowed : M → Prop} {domain : T → Prop} (total : Total language allowed domain)
    (rank : T → Nat) (smaller : ∀ t f x, language.locate t f = some x → rank x.child < rank t)
    {mode : M} {term : T} (active : allowed mode) (valid : domain term) (fuel : Nat) :
    ∃ reply trace, Walk (controller language)
      ⟨.call (request language fuel mode term),[]⟩ trace ⟨.returned reply,[]⟩ := by
  obtain ⟨history,result,source,_,_⟩ := delivered total rank smaller fuel mode term (language.word mode term)
    active (total mode term active valid)
  obtain ⟨trace,ran⟩ := callRealizes source
  exact ⟨_,trace,ran.walk _ []⟩

theorem settled_charge {mode : M} {term : T} (fuel : Nat) (reply : Reply T E)
    (ran : ∃ trace, Walk (controller language)
      ⟨.call (request language fuel mode term),[]⟩ trace ⟨.returned reply,[]⟩) :
    reply.history.length + reply.remaining = fuel ∧
      ∀ {redex event}, reply.result = .pending redex event → reply.remaining = 0 := by
  obtain ⟨derived,balance⟩ := (walk_iff_delivers language (request language fuel mode term) reply).mp ran
  have source : Run language fuel (.search (.eval (kind := mode) term .nil)) reply.history reply.result :=
    refocused derived
  change reply.remaining = fuel - reply.history.length at balance
  obtain ⟨_,_,within,_⟩ := (Control.LocalStrategy.Budget.path_iff ..).mp source
  refine ⟨by omega,?_⟩
  intro redex event cut
  rw [cut] at source
  have spent := ((Control.LocalStrategy.Budget.pending_iff ..).mp source).1
  omega

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.Sestoft (Reading Term)
open EvaluationLocalWords.SestoftAgreement (Verified Active total)
open EvaluationLocalWords.Readback (field_smaller)

theorem walk_iff_sestoft {reading : Reading} {swapped : Bool} (checked : Verified reading swapped)
    {subject : Pattern} (well : Term swapped subject) (fuel : Nat) (reply : Reply Pattern Witness) :
    (∃ trace, Walk (controller checked.program.interface)
        ⟨.call (request checked.program.interface fuel reading.key subject),[]⟩ trace ⟨.returned reply,[]⟩) ↔
      Run checked.program.interface fuel (.search (.eval (kind := reading.key) subject .nil)) reply.history reply.result ∧
      reply.remaining = fuel - reply.history.length := by
  rw [walk_iff_delivers]
  change Delivers checked.program.interface fuel reading.key subject (checked.program.interface.word reading.key subject)
      reply.history reply.result ∧ _ ↔ _
  have single t : (checked.program.interface.roots t).length ≤ 1 := by
    rw [checked.laws.scan,EvaluationLocalWords.Beta.contractum]
    split <;> simp
  rw [refocused_iff (total checked.laws) sizeOf (field_smaller checked.program) single
    (show Active checked.program reading.key from ⟨reading,rfl,checked.availableKey⟩) well]
  simp [request]

end Mettapedia.GSLT.Compilation.EvaluationLocalMeteredCalls
