module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval

/-! Ordered applicability checks under exact singleton lookups. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE (Space Bindings mkError)
open Mettapedia.Languages.MeTTa.HE.Spec.Type (FunctionTypeRel StorageTypesRel TypeLookupRel TypeMatchRel)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation (TypeSubst)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation.Exact (ArgumentAlphaVariantsRel)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement (renameTypeVars)

theorem rename_closed (rename : String → String) (atom : Atom) (closed : TypeSubst.typeVars atom = []) :
    renameTypeVars rename atom = atom := by
  induction atom using Atom.rec (motive_2 := fun atoms =>
      TypeSubst.typeVarsList atoms = [] → atoms.map (renameTypeVars rename) = atoms) with
  | symbol name => simp [renameTypeVars]
  | var name => simp [TypeSubst.typeVars] at closed
  | grounded value => simp [renameTypeVars]
  | expression atoms ih =>
      simp only [TypeSubst.typeVars] at closed
      simp [renameTypeVars, ih closed]
  | nil => rfl
  | cons head tail headIH tailIH =>
      rename_i closedList
      simp only [TypeSubst.typeVarsList, List.append_eq_nil_iff] at closedList
      simp [headIH closedList.1, tailIH closedList.2]

theorem variants_closed_iff {avoid : List String} {sources targets : List Atom}
    (closed : ∀ T ∈ sources, TypeSubst.typeVars T = []) :
    ArgumentAlphaVariantsRel avoid sources targets ↔ targets = sources := by
  constructor
  · intro variants
    induction variants with
    | nil => rfl
    | cons variant _ ih =>
        obtain ⟨rename, _, renamed, _⟩ := variant
        rw [ih (fun T member => closed T (List.mem_cons_of_mem _ member)), renamed,
          rename_closed rename _ (closed _ List.mem_cons_self)]
  · intro same
    rw [same]
    clear same
    induction sources generalizing avoid with
    | nil => exact .nil avoid
    | cons source rest ih =>
        have sourceClosed := closed source List.mem_cons_self
        refine .cons ⟨id, Function.injective_id, (rename_closed id source sourceClosed).symm, ?_⟩
          (ih (fun T member => closed T (List.mem_cons_of_mem _ member)))
        intro name member
        rw [sourceClosed] at member
        cases member

theorem scoped_closed_answer {protectedScope : List String} {space : Space} {bindings : Bindings}
    {a expected T : Atom} {candidates : List Atom} (stored : StorageTypesRel space a [T])
    (closed : TypeSubst.typeVars T = [])
    (queried : scopedLookup protectedScope space bindings a expected candidates) :
    candidates = [T] := by
  obtain ⟨raw, storedRaw, variants⟩ := queried
  have same := StorageTypesRel.unique storedRaw stored
  subst same
  exact (variants_closed_iff (fun T' member => by
    rw [List.mem_singleton.mp member]; exact closed)).mp variants

theorem scoped_closed_answers {protectedScope : List String} {space : Space} {bindings : Bindings}
    {a expected T : Atom} (stored : StorageTypesRel space a [T]) (closed : TypeSubst.typeVars T = []) :
    scopedLookup protectedScope space bindings a expected [T] :=
  ⟨[T], stored, (variants_closed_iff (fun T' member => by
    rw [List.mem_singleton.mp member]; exact closed)).mpr rfl⟩

/-- The checked occurrence itself determines both the frames and the errors. -/
theorem ArgumentChecksRel.exact_type {space : Space} {lookup : TypeLookupRel} {policy : Policy}
    {expression argument expected actual : Atom} {position : Nat} {before : Frame}
    {frames : List Frame} {errors : List Atom}
    (answers : ∀ {types}, lookup before.bindings argument expected types → types = [actual])
    (checked : ArgumentChecksRel space lookup policy expression argument expected position
      [before] frames errors) :
    ∃ occurrence, TypeCheckRel policy expected before actual occurrence ∧
      frames = checkedFrames [occurrence] ∧
      errors = (checkedFailures [occurrence]).map (fun ty => mkError expression (.badArgType position expected ty)) := by
  cases checked with
  | cons queried paired rest =>
      cases rest
      obtain rfl := answers queried
      obtain ⟨occurrence, tail, one, empty, rfl⟩ := List.forall₂_cons_left_iff.mp paired
      obtain rfl := List.forall₂_nil_left_iff.mp empty
      exact ⟨occurrence, one, List.append_nil _, List.append_nil _⟩

theorem argument_step {space : Space} {lookup : TypeLookupRel} {expression : Atom} {position : Nat}
    {policy : Policy} {a T A : Atom} {frame : Frame} {rest restT : List Atom} {after : List Frame} {errors : List Atom}
    (answers : ∀ {candidates}, lookup frame.bindings a T candidates → candidates = [A])
    (accepts : ∃ output, policy.matching.Rel T A frame.bindings output)
    (checked : ApplicabilityArgumentsRel space lookup policy
      expression position (a :: rest) (T :: restT) [frame] after errors) :
    ∃ frame', Frame.TypeRenewRel policy T A frame frame' ∧
      ApplicabilityArgumentsRel space lookup policy expression
        (position + 1) rest restT [frame'] after errors := by
  cases checked with
  | cons head later =>
      obtain ⟨occurrence, one, rfl, rfl⟩ := head.exact_type answers
      cases one with
      | accepted renewed => exact ⟨_, renewed, later⟩
      | rejected rejectedAll =>
          obtain ⟨output, matched⟩ := accepts
          exact (rejectedAll output matched).elim

theorem scoped_lookup_singleton {space : Space} {a expected storedType : Atom}
    (stored : StorageTypesRel space a [storedType]) (closed : TypeSubst.typeVars storedType = [])
    (scope : List String) (bindings : Bindings) (candidates : List Atom) :
    scopedLookup scope space bindings a expected candidates ↔ candidates = [storedType] := by
  refine ⟨scoped_closed_answer stored closed, ?_⟩
  rintro rfl
  exact scoped_closed_answers stored closed

theorem raw_lookup_singleton {space : Space} {a expected storedType : Atom}
    (stored : StorageTypesRel space a [storedType])
    (scope : List String) (bindings : Bindings) (candidates : List Atom) :
    rawLookup scope space bindings a expected candidates ↔ candidates = [storedType] := by
  refine ⟨fun queried => StorageTypesRel.unique queried stored, ?_⟩
  rintro rfl
  exact stored

/-- One exact lookup result satisfies a demand without changing the frame bindings. -/
structure NeutralArgument (lookup : CastLookup) (space : Space) (value demand storedType : Atom) : Prop where
  answers : ∀ scope bindings candidates, lookup scope space bindings value demand candidates ↔
    candidates = [storedType]
  acceptsSame : ∀ before, TypeMatchRel demand storedType before before
  preserves : ∀ {before after}, TypeMatchRel demand storedType before after → after = before

/-- Argument checks compose in evaluation order, with one guarded premise per argument. -/
inductive NeutralArguments (lookup : CastLookup) (space : Space) : List Atom → List Atom → Prop where
  | nil : NeutralArguments lookup space [] []
  | cons {value demand storedType : Atom} {values demands : List Atom} :
      NeutralArgument lookup space value demand storedType → NeutralArguments lookup space values demands →
      NeutralArguments lookup space (value :: values) (demand :: demands)

theorem match_self_of_wildcard {expected actual : Atom}
    (wild : expected = Atom.undefinedType ∨ expected = Atom.atomType ∨
      actual = Atom.undefinedType ∨ actual = Atom.atomType) (bindings : Bindings) :
    TypeMatchRel expected actual bindings bindings := by
  rcases wild with rfl | rfl | rfl | rfl
  · exact .undefinedLeft _ bindings
  · exact .atomLeft _ bindings
  · exact .undefinedRight _ bindings
  · exact .atomRight _ bindings

theorem NeutralArgument.wildcard {lookup : CastLookup} {space : Space} {value demand storedType : Atom}
    (answers : ∀ scope bindings candidates, lookup scope space bindings value demand candidates ↔
      candidates = [storedType])
    (wild : demand = Atom.undefinedType ∨ demand = Atom.atomType) :
    NeutralArgument lookup space value demand storedType := by
  have keeps : demand = Atom.undefinedType ∨ demand = Atom.atomType ∨
      storedType = Atom.undefinedType ∨ storedType = Atom.atomType :=
    wild.elim Or.inl (fun atom => Or.inr (Or.inl atom))
  exact ⟨answers, match_self_of_wildcard keeps, fun checked => checked.wildcard_output keeps⟩

section

variable {lookup : CastLookup} {space : Space} {scope : List String} {policy : Policy} {expression : Atom}
  {position : Nat} {values demands : List Atom} {frame : Frame}

theorem NeutralArguments.checks (plan : NeutralArguments lookup space values demands) :
    ApplicabilityArgumentsRel space (lookup scope space) policy
      expression position values demands [frame] [frame] [] := by
  induction plan generalizing position with
  | nil => exact .nil
  | cons row _ ih =>
      exact .cons (.cons ((row.answers scope frame.bindings _).mpr rfl)
        (.cons (.accepted (.unchanged (Frame.preserved_type_match policy frame
          (row.acceptsSame frame.bindings)))) .nil) .nil) ih

/-- A frame observation is transported by every primitive type renewal. -/
def PreservedByTypeRenewal (policy : Policy) (observe : Frame → Prop) : Prop :=
  ∀ {expected actual : Atom} {before after : Frame},
    Frame.TypeRenewRel policy expected actual before after → observe before → observe after

/-- Read the actual ordered checks. The same final frame supplies both the
binding result and transport for any observation preserved by each renewal. -/
theorem NeutralArguments.readout {frames : List Frame} {errors : List Atom}
    (plan : NeutralArguments lookup space values demands)
    (run : ApplicabilityArgumentsRel space (lookup scope space) policy
      expression position values demands [frame] frames errors) :
    ∃ after, frames = [after] ∧ after.bindings = frame.bindings ∧ errors = [] ∧
      ∀ {observe}, PreservedByTypeRenewal policy observe → observe frame → observe after := by
  induction plan generalizing position frame with
  | nil =>
      cases run
      exact ⟨frame, rfl, rfl, rfl, fun _ proof => proof⟩
  | cons row _ ih =>
      obtain ⟨later, renewed, remaining⟩ := argument_step ((row.answers scope frame.bindings _).mp)
        ⟨_, Frame.preserved_type_match policy frame (row.acceptsSame frame.bindings)⟩ run
      obtain ⟨after, shape, kept, noErrors, observed⟩ := ih remaining
      exact ⟨after, shape, kept.trans (row.preserves renewed.source), noErrors,
        fun invariant proof => observed invariant (invariant renewed proof)⟩

theorem NeutralArguments.length_eq (plan : NeutralArguments lookup space values demands) :
    values.length = demands.length := by
  induction plan with
  | nil => rfl
  | cons _ _ later => simpa only [List.length_cons] using congrArg Nat.succ later

/-- Complete the argument and return checks at the original frame. -/
theorem NeutralArguments.application {operator expected : Atom} {signature : SelectedTypePolicy}
    (plan : NeutralArguments lookup space values signature.argumentTypes)
    (wild : expected = Atom.undefinedType ∨ expected = Atom.atomType ∨
      signature.returnType = Atom.undefinedType ∨ signature.returnType = Atom.atomType) :
    ApplicationChecksRel space (lookup scope space) policy
      (.expression (operator :: values)) expected signature frame [frame] [] :=
  .checked rfl plan.checks (.cons (.accepted (.unchanged
    (Frame.preserved_type_match policy frame (match_self_of_wildcard wild frame.bindings)))) .nil)

/-- Every admitted check transports the same observations through its return
renewal as through its argument renewals. -/
theorem NeutralArguments.application_readout {operator expected : Atom} {signature : SelectedTypePolicy}
    {frames : List Frame} {errors : List Atom}
    (plan : NeutralArguments lookup space values signature.argumentTypes)
    (wild : expected = Atom.undefinedType ∨ expected = Atom.atomType ∨
      signature.returnType = Atom.undefinedType ∨ signature.returnType = Atom.atomType)
    (checks : ApplicationChecksRel space (lookup scope space) policy
      (.expression (operator :: values)) expected signature frame frames errors) :
    ∃ after, frames = [after] ∧ after.bindings = frame.bindings ∧ errors = [] ∧
      ∀ {observe}, PreservedByTypeRenewal policy observe → observe frame → observe after := by
  cases checks with
  | wrongArity shaped arity =>
      simp only [Atom.expression.injEq, List.cons.injEq] at shaped
      obtain ⟨_, rfl⟩ := shaped
      exact (arity plan.length_eq).elim
  | checked shaped arguments returned =>
      simp only [Atom.expression.injEq, List.cons.injEq] at shaped
      obtain ⟨_, rfl⟩ := shaped
      obtain ⟨middle, rfl, same, rfl, kept⟩ := plan.readout arguments
      obtain ⟨check, rest, one, empty, rfl⟩ := List.forall₂_cons_left_iff.mp returned
      obtain rfl := List.forall₂_nil_left_iff.mp empty
      cases one with
      | rejected rejected =>
          exact (rejected _ (Frame.preserved_type_match policy middle
            (match_self_of_wildcard wild middle.bindings))).elim
      | accepted renewed =>
          exact ⟨_, rfl, (renewed.source.wildcard_output wild).trans same, rfl,
            fun invariant proof => invariant renewed (kept invariant proof)⟩

end

end Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed

/-! Diagnostics from one exact type occurrence and an accepted argument prefix. -/

namespace Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE (Space Bindings mkError)
open Mettapedia.Languages.MeTTa.HE.Spec.Type (TypeLookupRel)



/-- An argument list with an empty input frame list keeps it empty. -/
theorem ApplicabilityArgumentsRel.empty_input {space : Space} {lookup : TypeLookupRel} {policy : Policy}
    {expression : Atom} {position : Nat} {args demands : List Atom} {frames after : List Frame}
    {errors : List Atom}
    (checked : ApplicabilityArgumentsRel space lookup policy expression position args demands frames after errors)
    (empty : frames = []) : after = [] ∧ errors = [] := by
  induction checked with
  | nil => exact ⟨empty, rfl⟩
  | cons head _ next =>
      subst empty
      cases head
      obtain ⟨rfl, rfl⟩ := next rfl
      exact ⟨rfl, rfl⟩

/-- Each argument in the prefix has one known answer and admits a renewal. -/
inductive AcceptedArgumentPrefix (lookup : TypeLookupRel) (policy : Policy) :
    List Atom → List Atom → Prop where
  | nil : AcceptedArgumentPrefix lookup policy [] []
  | cons {value demand actual : Atom} {values demands : List Atom} :
      (∀ (bindings : Bindings) {types}, lookup bindings value demand types → types = [actual]) →
      (∀ frame : Frame, ∃ output, policy.matching.Rel demand actual frame.bindings output) →
      AcceptedArgumentPrefix lookup policy values demands →
      AcceptedArgumentPrefix lookup policy (value :: values) (demand :: demands)

theorem AcceptedArgumentPrefix.length_eq {lookup : TypeLookupRel} {policy : Policy}
    {args demands : List Atom} (plan : AcceptedArgumentPrefix lookup policy args demands) :
    args.length = demands.length := by
  induction plan with
  | nil => rfl
  | cons _ _ _ next => simpa only [List.length_cons] using congrArg Nat.succ next

/-- Continue the same checks after the accepted prefix, with its reached frame. -/
theorem AcceptedArgumentPrefix.advance {space : Space} {lookup : TypeLookupRel} {policy : Policy}
    {expression : Atom} {position : Nat} {pre preT args demands : List Atom}
    {before : Frame} {after : List Frame} {errors : List Atom}
    (plan : AcceptedArgumentPrefix lookup policy pre preT)
    (checked : ApplicabilityArgumentsRel space lookup policy expression position
      (pre ++ args) (preT ++ demands) [before] after errors) :
    ∃ later, ApplicabilityArgumentsRel space lookup policy expression (position + pre.length)
      args demands [later] after errors := by
  induction plan generalizing position before with
  | nil => exact ⟨before, checked⟩
  | cons answers accepts _ tail =>
      obtain ⟨next, _, rest⟩ := argument_step (answers before.bindings) (accepts before) checked
      obtain ⟨later, remaining⟩ := tail rest
      refine ⟨later, ?_⟩
      simpa only [List.length_cons, Nat.succ_eq_add_one, Nat.add_assoc, add_comm 1] using remaining

/-- A refused type renewal occupies one diagnostic position. The remaining
argument checks use the empty frame list. -/
theorem ApplicabilityArgumentsRel.reject_here {space : Space} {lookup : TypeLookupRel} {policy : Policy}
    {expression bad demand actual : Atom} {position : Nat} {before : Frame}
    {post postT : List Atom} {after : List Frame} {errors : List Atom}
    (answers : ∀ {types}, lookup before.bindings bad demand types → types = [actual])
    (refuses : ∀ after, ¬ Frame.TypeRenewRel policy demand actual before after)
    (checked : ApplicabilityArgumentsRel space lookup policy expression position
      (bad :: post) (demand :: postT) [before] after errors) :
    after = [] ∧ errors = [mkError expression (.badArgType position demand actual)] := by
  cases checked with
  | cons head later =>
      obtain ⟨occurrence, one, rfl, rfl⟩ := head.exact_type answers
      cases one with
      | accepted renewed => exact (refuses _ renewed).elim
      | rejected _ =>
          obtain ⟨rfl, rfl⟩ := later.empty_input rfl
          exact ⟨rfl, rfl⟩

/-- The first refused argument determines the application error and its exact position. -/
theorem ApplicationChecksRel.first_rejected_argument {space : Space} {lookup : TypeLookupRel}
    {policy : Policy} {operator expected bad demand actual : Atom} {pre preT post postT : List Atom}
    {before : Frame} {signature : SelectedTypePolicy} {frames : List Frame} {errors : List Atom}
    (types : signature.argumentTypes = preT ++ demand :: postT)
    (lengths : post.length = postT.length) (plan : AcceptedArgumentPrefix lookup policy pre preT)
    (answers : ∀ (bindings : Bindings) {types}, lookup bindings bad demand types → types = [actual])
    (refuses : ∀ before after, ¬ Frame.TypeRenewRel policy demand actual before after)
    (checked : ApplicationChecksRel space lookup policy (.expression (operator :: (pre ++ bad :: post)))
      expected signature before frames errors) :
    frames = [] ∧ errors = [mkError (.expression (operator :: (pre ++ bad :: post)))
      (.badArgType (1 + pre.length) demand actual)] := by
  cases checked with
  | wrongArity shaped arity =>
      simp only [Atom.expression.injEq, List.cons.injEq] at shaped
      obtain ⟨_, rfl⟩ := shaped
      rw [types] at arity
      exact (arity (by simp only [List.length_append, List.length_cons, plan.length_eq, lengths])).elim
  | checked shaped arguments returned =>
      simp only [Atom.expression.injEq, List.cons.injEq] at shaped
      obtain ⟨_, rfl⟩ := shaped
      rw [types] at arguments
      obtain ⟨later, rest⟩ := plan.advance arguments
      obtain ⟨rfl, rfl⟩ := rest.reject_here (answers later.bindings) (refuses later)
      cases returned
      exact ⟨rfl, rfl⟩

end Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed


/-! Exact checks and observations for a singleton callable answer. -/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE (Space)
open Mettapedia.Languages.MeTTa.HE.Spec.Type (FunctionTypeRel TypeLookupRel)

/-- Recover the actual checked signature, frames and diagnostics of a singleton
callable scan, and reconstruct a scan from those same checks. -/
theorem InvocationScanRel.singleton_callable_iff {space : Space} {lookup : TypeLookupRel} {policy : Policy}
    {expression expected candidate : Atom} {before : Frame} {outcome : InvocationSelection}
    (callable : ∃ domains returned, FunctionTypeRel candidate domains returned) :
    InvocationScanRel space lookup policy expression expected before [candidate] outcome ↔
      ∃ signature frames diagnostics, signature.functionType = candidate ∧
        ApplicationChecksRel space lookup policy expression expected signature before frames diagnostics ∧
        outcome = (match frames with
          | [] => .exhausted diagnostics false
          | _ :: _ => .selected signature frames) := by
  constructor
  · intro scan
    cases scan with
    | nonFunction rejected _ => exact (rejected callable).elim
    | @selected signature _ frames errors checked nonempty =>
        refine ⟨signature, frames, errors, rfl, checked, ?_⟩
        cases frames with
        | nil => exact (nonempty rfl).elim
        | cons => rfl
    | @rejected signature _ errors _ checked later =>
        cases later
        exact ⟨signature, [], errors, rfl, checked, by simp only [List.append_nil]⟩
  · rintro ⟨signature, frames, diagnostics, rfl, checked, rfl⟩
    cases frames with
    | nil => simpa only [List.append_nil] using InvocationScanRel.rejected checked .nil
    | cons => exact .selected checked (List.cons_ne_nil _ _)

/-- The activation and the observation come from the same check. -/
theorem InvocationScanRel.singleton_selected {lookup : TypeLookupRel} {space : Space} {policy : Policy}
    {expression expected candidate : Atom} {before : Frame} {outcome : InvocationSelection}
    {observe : Frame → Prop}
    (callable : ∃ domains returned, FunctionTypeRel candidate domains returned)
    (admitted : ∀ {signature frames errors}, signature.functionType = candidate →
      ApplicationChecksRel space lookup policy expression expected signature before frames errors →
      ∃ after, frames = [after] ∧ observe after)
    (scan : InvocationScanRel space lookup policy expression expected before [candidate] outcome) :
    ∃ signature after, signature.functionType = candidate ∧ observe after ∧
      outcome = .selected signature [after] := by
  obtain ⟨signature, frames, diagnostics, shape, checked, readout⟩ := (singleton_callable_iff callable).mp scan
  obtain ⟨after, rfl, observed⟩ := admitted shape checked
  exact ⟨signature, after, shape, observed, readout⟩

/-- Rejection retains the checks' diagnostic list in order and sets the
 tuple-fallback flag to false. -/
theorem InvocationScanRel.singleton_rejected {space : Space} {lookup : TypeLookupRel} {policy : Policy}
    {expression expected candidate : Atom} {before : Frame} {outcome : InvocationSelection}
    {diagnostics : List Atom}
    (callable : ∃ domains returned, FunctionTypeRel candidate domains returned)
    (diagnosed : ∀ {signature frames errors}, signature.functionType = candidate →
      ApplicationChecksRel space lookup policy expression expected signature before frames errors →
      frames = [] ∧ errors = diagnostics)
    (scan : InvocationScanRel space lookup policy expression expected before [candidate] outcome) :
    outcome = .exhausted diagnostics false := by
  obtain ⟨signature, frames, errors, shape, checked, readout⟩ := (singleton_callable_iff callable).mp scan
  obtain ⟨rfl, rfl⟩ := diagnosed shape checked
  exact readout

end Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed
