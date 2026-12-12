module

public import Mettapedia.Languages.MeTTa.HE.CheckedCastBatch
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEControlOnTransform
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortQueries

/-!
# A checked cast at the typed condition port

The gate tests the read value, not the syntax that entered the frame. The cast uses the reached
space and the source's own lookup policy. No other typed entry, including held structural
delivery, is treated as a cast. The finite reply drives the existing typed-entry rule.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedCastPort

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval
open Spec.Eval.Completed (Policy WorldEnvironment Result)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Continuation)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer portPoints realizes_listed_step)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open HENativeOnTransform (Presentation)
open HEAtomEntry (Request Licensed)
open HEFocused (Parent)
open CheckedCastBatch (TypeView)

variable {Context World : Type}

private theorem error_exact (value : Atom) : isErrorAtom value = true ↔ IsErrorRel value := by
  cases value with
  | expression atoms =>
    cases atoms with
    | nil => simp [isErrorAtom, IsErrorRel]
    | cons head tail =>
      cases head with
      | symbol name =>
        by_cases caught : name = "Error"
        · subst name; simp [isErrorAtom, IsErrorRel]
        · simp [isErrorAtom, IsErrorRel, caught]
      | var | grounded | expression => simp [isErrorAtom, IsErrorRel]
  | symbol | var | grounded => simp [isErrorAtom, IsErrorRel]

private theorem stopped_exact (value : Atom) : isEmptyOrError value = true ↔ IsEmptyOrErrorRel value := by
  simp only [isEmptyOrError, isEmptyAtom, IsEmptyOrErrorRel, Bool.or_eq_true, beq_iff_eq, error_exact]

def castShape (reentry : Entry.ReentryPolicy) (status : Entry.Status) : Atom → Bool
  | .symbol _ | .grounded _ => true
  | .expression [] => decide (reentry = .reinterpret ∨ status = .active)
  | _ => false

theorem shape_exact (reentry : Entry.ReentryPolicy) (status : Entry.Status) (value : Atom) :
    castShape reentry status value = true ↔
      ((∃ name, value = .symbol name) ∨ (∃ ground, value = .grounded ground) ∨ value = Atom.unit) ∧
      (value = Atom.unit → reentry = .reinterpret ∨ status = .active) := by
  cases value with
  | expression atoms => cases atoms <;> simp [castShape, Atom.unit]
  | grounded | symbol | var => simp [castShape, Atom.unit]

abbrev RawDemand (value expected : Atom) :=
  expected = Atom.atomType ∨ expected = getMetaType value ∨ getMetaType value = Atom.variableType

def canCast (reentry : Entry.ReentryPolicy) (status : Entry.Status) (value expected : Atom) : Bool :=
  !isEmptyOrError value && !(decide (RawDemand value expected)) && castShape reentry status value

theorem canCast_exact (reentry : Entry.ReentryPolicy) (status : Entry.Status) (value expected : Atom) :
    canCast reentry status value expected = true ↔ Entry.Rel reentry status value expected .cast := by
  have notStopped : (!isEmptyOrError value) = true ↔ ¬IsEmptyOrErrorRel value := by
    simpa only [Bool.not_eq_true', Bool.eq_false_iff] using not_congr (stopped_exact value)
  simp only [canCast, Bool.and_eq_true, notStopped, Bool.not_eq_true', decide_eq_false_iff_not, shape_exact]
  constructor
  · rintro ⟨⟨normal, notRaw⟩, leaf, reenter⟩
    exact .cast normal ((metaTypeRel_iff).mpr rfl) notRaw leaf reenter
  · intro selected
    cases selected with
    | cast normal kind notRaw leaf reenter =>
      rw [← metaTypeRel_iff.mp kind] at notRaw
      exact ⟨⟨normal, notRaw⟩, leaf, reenter⟩

def lookupScope (p : Policy) (request : Request) : List String :=
  invocationTypeScope request.scope request.live (request.read p).erase request.expected request.frame.bindings

structure Compiled (env : WorldEnvironment Context World) (world : World) (scope : Context)
    (p : Policy) (request : Request) where
  values : List Result
  allowed : Licensed env.arguments (env.view world scope) env.lookup p request (.cast values)

def compile (env : WorldEnvironment Context World) (world : World) (scope : Context) (p : Policy)
    (request : Request) (view : TypeView) (chosen : env.lookup = view.lookup) (fuel : Nat) :
    Option (Compiled env world scope p request) :=
  let original := request.read p
  if gate : canCast p.reentry original.status original.erase request.expected then do
    let ready ← CheckedCastBatch.check view (lookupScope p request) p (env.view world scope) request.frame original request.expected fuel
    return ⟨ready.values, ⟨(canCast_exact ..).mp gate, by
      change ∃ raw,
        Spec.Type.TypeCastBatchRel (env.view world scope) original.erase request.expected request.frame.bindings raw
          (lookup := env.lookup (lookupScope p request) (env.view world scope)) (matching := p.matching.Rel) ∧ _
      rw [chosen]
      exact ⟨ready.raw, ready.selected, ready.delivered⟩⟩⟩
  else none

def Compiled.offer {env : WorldEnvironment Context World} {world : World} {scope : Context} {p : Policy}
    {request : Request} (compiled : Compiled env world scope p request) (code : Presentation Context World) :
    Offer (HEControlOnTransform.operations code env p) :=
  ⟨4, HEAtomOnTransform.arguments code .cast request world scope,
    HEAtomOnTransform.replyData p request (.cast compiled.values),
    (HEAtomOnTransform.operation_exact code env p .cast request world scope _).mpr
      ⟨.cast compiled.values, rfl, compiled.allowed, rfl⟩⟩

/-- A successful literal cast covers every legal reply at this entry. The
result is exact even when the source uses unification to retain a frame. -/
theorem compile_literal_exact (env : WorldEnvironment Context World) (world : World) (scope : Context)
    (p : Policy) (request : Request) (chosen : env.lookup = TypeView.literal.lookup) (fuel : Nat)
    {compiled : Compiled env world scope p request}
    (found : compile env world scope p request .literal chosen fuel = some compiled)
    (reply : HEAtomEntry.Reply) :
    Licensed env.arguments (env.view world scope) env.lookup p request reply ↔ reply = .cast compiled.values := by
  constructor
  · intro allowed
    have family := Entry.functional compiled.allowed.1 allowed.1
    cases reply with
    | cast values =>
      simp only [compile] at found
      split at found
      · obtain ⟨ready, returned, equal⟩ := Option.bind_eq_some_iff.mp found
        have same : ready.values = compiled.values := congrArg Compiled.values (Option.some.inj equal)
        obtain ⟨raw, source, emitted⟩ := allowed.2
        rw [chosen] at source emitted
        have exactAnswer := CheckedCastBatch.literal_values_exact (lookupScope p request) p (env.view world scope)
          request.frame (request.read p) request.expected fuel returned source emitted
        exact congrArg HEAtomEntry.Reply.cast (exactAnswer.trans same)
      · cases found
    | deliver => cases family
    | tuple _ _ => cases family
    | selected _ _ _ _ => cases family
    | fallback _ _ _ => cases family
    | failed _ _ _ => cases family
  · intro same
    simpa only [same] using compiled.allowed

theorem Compiled.fires {env : WorldEnvironment Context World} {world : World} {scope : Context}
    {p : Policy} {request : Request} (compiled : Compiled env world scope p request)
    (code : Presentation Context World) (stack : List Continuation) (parents : List (Parent Context))
    (emitted : List Result) {entered : Store Expr} (wellFormed : entered.WellFormed)
    (shown : Rows.bagOf entered = {HEAtomOnTransform.requestAtom code request world scope stack parents emitted}) :
    ∃ next, Fires Rows.matcher (Rows.answers (portPoints [compiled.offer code])) HEControlOnTransform.rules entered next ∧
      Rows.bagOf next = {HEAtomOnTransform.outcomeAtom code p request (.cast compiled.values) world scope stack parents emitted} := by
  have fragment : Rows.Fragment HEControlOnTransform.rules :=
    ⟨fun _ member => (HEControlOnTransform.ordinary_rule_shape member).1,
      fun _ member => (HEControlOnTransform.ordinary_rule_shape member).2.1,
      fun _ member => (HEControlOnTransform.ordinary_rule_shape member).2.2⟩
  have member : HEAtomOnTransform.rule .cast ∈ HEControlOnTransform.rules := by
    simp [HEControlOnTransform.rules, HEAtomOnTransform.rules, HEAtomOnTransform.branches]
  apply realizes_listed_step [compiled.offer code] fragment wellFormed member
  rw [shown]
  exact HEAtomOnTransform.rule_of_point _ code p request (.cast compiled.values) world scope stack parents emitted
    ⟨compiled.offer code, List.mem_singleton_self _, rfl, rfl, rfl⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedCastPort
