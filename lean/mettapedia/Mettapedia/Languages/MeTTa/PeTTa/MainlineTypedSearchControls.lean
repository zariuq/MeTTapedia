module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSearch
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationRead
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineBoundMetatype
-- Kernel decide reduction needs List.mergeSort and Int.repr/ToString bodies from Init.
import all Init.Data.List.Sort.Basic
import all Init.Data.Int.Repr
import all Init.Data.ToString.Extra
import all Init.Data.Repr

/-! A later operand changes the earlier producer's retry world. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSearchControls

open Mettapedia.Logic.LP (Term Subst)
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Machines.OrderedProtocol.Offers (yieldOne readWorld bind pureTrace)
open IntrinsicTypeFacts (signature TypeTerm named)
open IndependentTypeOutput (row elements)
open MainlineOpenApplication (Plan Answer Exit)
open MainlineCaptureEvidence (Carrier)
open MainlineBodyPlanning (Clause)
open MainlineTypedSearch (Services Flow run)

abbrev World := Bool
abbrev Fault := MainlineRecursiveTypeQuery.Issue
abbrev Effect := String
abbrev Result := Trace (Answer World) (Exit World Fault) Effect

def number (n : Int) : TypeTerm := .const (.number (toString n))

/-- The numeric inputs of this control are already parsed literals. Keep
their finite denotation table separate from the search being exercised. -/
def numeric (value : TypeTerm) : Option Int :=
  (([2, 10, 20] : List Int).find? fun n => decide (value = number n))

inductive Goal where
  | readMarker
  | second (result : Nat)
  | sum (a b result : Nat)
  | commit

def pack (carrier : Carrier) : TypeTerm := row [named "partial", carrier.base, row carrier.bound]

def engine {R : Type} (emit : Effect → R → R) : MainlineClauseExecution.ProtocolServices Goal Goal World Fault R where
  packPartial := pack
  goal := fun opening goal state success pending saved _ _ session =>
    let assign := fun name value => Subst.comp (Subst.single (σ := signature) (opening name) value) state
    match goal with
    | .readMarker => if session.world then success state pending session else pending session
    | .second result =>
      if session.world then success (assign result (number 2)) pending session
      else emit "insert-marker" (success (assign result (named "bad")) pending {session with world := true})
    | .sum a b result =>
      match numeric (state.applyTerm (.var (opening a))), numeric (state.applyTerm (.var (opening b))) with
      | some first, some second => emit "sum" (success (assign result (number (first + second))) pending session)
      | _, _ => pending session
    | .commit => emit "cut" (success state saved session)
  eta := fun _ _ => Mettapedia.Machines.OrderedProtocol.done

def clause (name : String) (formals : List TypeTerm) (goals : List Goal) (value : TypeTerm) : Clause Goal Goal :=
  ⟨⟨name, formals, [], []⟩, .evaluated, [], ⟨goals, .value value, [value]⟩, .keep (.value value)⟩

def program : List (Clause Goal Goal) :=
  [clause "first" [] [] (number 10), clause "first" [] [.readMarker] (number 20),
   clause "second" [] [.second 0] (.var 0),
   clause "sum" [.var 0, .var 1] [.sum 0 1 2] (.var 2),
   clause "seed" [] [] (number 10), clause "seed" [] [] (number 20),
   clause "commits" [.var 0] [.commit] (.var 0), clause "commits" [.var 0] [] (number 999)]

def numArrow (inputs : Nat) : TypeTerm := row (named "->" :: List.replicate (inputs + 1) (named "Number"))

def types : List MainlineOpenTypeGuard.Annotation :=
  [⟨0, named "sum", numArrow 2⟩, ⟨1, named "commits", numArrow 1⟩]

inductive Code where
  | invoke (head : TypeTerm) (actuals : List TypeTerm)
  | held (term : TypeTerm)

def compile (world : World) (live : List TypeTerm) (expression : TypeTerm) : Trace (Plan Code) (Exit World Fault) Empty :=
  match elements expression with
  | some (head :: actuals) =>
    let call : MainlineDeclarationPlanning.Call :=
      ⟨.written head, actuals, MainlineClauseExecution.equationArities head program⟩
    MainlineDeclarationRead.compile 128 .source (.openDeclaration world) 5 call live types none (.invoke head actuals)
  | _ => .answer (.ordinary (.held expression)) .done

def fromPublication (value : MainlineClauseExecution.Publication World) : Answer World :=
  ⟨value.value, value.world, value.bindings, none⟩

def ordinary : MainlineTypedSearch.Evaluate World Fault Result → List TypeTerm → Code → Flow (Answer World) World Fault Result :=
  fun _ live code => match code with
    | .invoke head actuals =>
      bind (MainlineClauseExecution.offer 128 (engine Trace.effect) (fun _ => program) live head actuals none)
        (fun occurrence => yieldOne (fromPublication occurrence))
    | .held term => readWorld fun session => yieldOne ⟨term, session.world, Subst.id signature, none⟩

def liveServices : Services Code World Fault Result where
  type := MainlineRecursiveTypeQuery.guard 128 7 (fun _ => []) .source
  metatype := MainlineBoundMetatype.query (fun _ _ => false)
  translate := compile
  ordinary := ordinary
  body := MainlineTypedSearch.clauseBody 128 (engine Trace.effect) (fun _ => program)
  packPartial := pack

def sumCall : TypeTerm := row [named "sum", row [named "first"], row [named "second"]]

theorem a_failed_later_operand_reopens_an_earlier_producer_in_the_reached_world :
    let trace := run liveServices 8 false [] sumCall
    trace.answers.map Answer.value = [number 22] ∧ trace.effects = ["insert-marker", "sum"] ∧
      trace.answers.map Answer.world = [true] ∧ trace.terminalFault.isNone = true := by decide +kernel

def flattenedFirst : Services Code World Fault Result := {liveServices with
  ordinary := fun reenter live code => match code with
    | .invoke head actuals =>
      if head = named "first" then readWorld fun session =>
        let alreadyRead : MainlineClauseExecution.Values World Fault Effect := MainlineClauseExecution.run 128 (engine Trace.effect)
          program session.world live head actuals none
        pureTrace (Trace.ofAnswers (alreadyRead.answers.map fromPublication))
      else ordinary reenter live code
    | .held _ => ordinary reenter live code }

theorem flattening_the_read_only_producer_loses_the_reached_answer :
    let eager := run flattenedFirst 8 false [] sumCall
    eager.answers.isEmpty = true ∧ eager.effects = ["insert-marker"] ∧ eager.terminalFault.isNone = true := by decide +kernel

theorem a_predicate_cut_does_not_prune_its_callers_operand_retry :
    let trace := run liveServices 8 false [] (row [named "commits", row [named "seed"]])
    trace.answers.map Answer.value = [number 10, number 20] ∧ trace.effects = ["cut", "cut"] ∧
      trace.terminalFault.isNone = true := by decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSearchControls
