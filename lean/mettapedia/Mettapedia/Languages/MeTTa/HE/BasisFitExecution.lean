module

public import Mettapedia.Languages.MeTTa.HE.BasisFit
public import Mettapedia.Languages.MeTTa.HE.TypeCheck
public import Mettapedia.Languages.MeTTa.HE.MatchSizeTheory

/-!
# From the three comparison clauses to HE argument checking

The two compared operands are the visible types, after the caller
substitution. HE's executable matcher takes the expected type first.
The theorem compares all *finite solutions* on the shared inputs, rather
than requiring a particular choice of representatives for equal variables.

Depth coverage is an explicit premise for completeness only. A raw binding
with no finite model supplies no evidence. The list of actual types is
chosen by the supplied lookup. Its ordering and the later choice of a
particular function are outside this comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.BasisFit

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type Spec.Type.MatchModels Spec.Type.RuntimeRefinement
open Spec.Type.Presentation Spec.Type.Presentation.Theory
open Spec.Match.SolutionTheory
open Spec.Bindings.ScopeObservation.ModelTransport
open BindingComposition

variable {b out : Bindings} {expected actual : Atom} {v : String → Atom} {depth : Nat}

private theorem symmetric (v : String → Atom) (a e : Atom) :
    Fits v e a ↔ Fits v a e := by
  simp only [Fits,widens_iff]
  tauto

private theorem guard (no : ¬ Widens expected actual) :
    (expected == Atom.undefinedType || expected == Atom.atomType ||
     actual == Atom.undefinedType || actual == Atom.atomType) = false := by
  simpa only [Widens,not_or,Bool.or_eq_false_iff,beq_eq_false_iff_ne,and_assoc,ne_eq] using no

theorem member_models (hit : out ∈ matchTypes expected actual b depth) (v : String → Atom) :
    TypeBindingSatisfied v out ↔ TypeBindingSatisfied v b ∧ Fits v actual expected := by
  rw [← symmetric v actual expected]
  by_cases wide : Widens expected actual
  · have same : out = b := by
      rcases wide with rfl | rfl | rfl | rfl <;> simpa [matchTypes] using hit
    simp [same,Fits,wide]
  · unfold matchTypes at hit
    rw [ite_eq_right (by simp [guard wide])] at hit
    obtain ⟨mb,matching,merged⟩ := List.mem_flatMap.mp hit
    simp only [Fits,wide,false_or]
    rw [specTypeBindingSatisfied_iff_heBindingSatisfied_translated,
      mergeBindings_solution_iff merged,matchAtoms_solution_iff matching,
      ← specTypeBindingSatisfied_iff_heBindingSatisfied_translated]
    refine and_congr_right (fun _ => ?_)
    change HEAtomEquationSatisfied (fun x => encodeModelAtom (v x)) expected actual ↔ _
    unfold HEAtomEquationSatisfied
    rw [← encodeModelAtom_applyTypeValuation,← encodeModelAtom_applyTypeValuation]
    exact ⟨fun h => encodeModelAtom_injective h,congrArg encodeModelAtom⟩

theorem has_member (shape : HEAssignmentsNonVariable b)
    (prior : TypeBindingSatisfied v b) (fits : Fits v actual expected)
    (covered : matchTypesCovered expected actual b depth = true) :
    ∃ out, out ∈ matchTypes expected actual b depth := by
  rw [← symmetric v actual expected] at fits
  by_cases wide : Widens expected actual
  · refine ⟨b,?_⟩
    rcases wide with rfl | rfl | rfl | rfl <;> simp [matchTypes]
  · let valuation := fun name => encodeModelAtom (v name)
    have equation : HEAtomEquationSatisfied valuation expected actual := by
      unfold HEAtomEquationSatisfied valuation
      rw [← encodeModelAtom_applyTypeValuation,← encodeModelAtom_applyTypeValuation]
      exact congrArg encodeModelAtom (fits.resolve_left wide)
    obtain ⟨mb,m,matched⟩ := MatchSizeTheory.exists_matchAtoms_of_solution_solutionSize equation
    have model : HEBindingSatisfied valuation mb :=
      (matchAtoms_solution_iff matched valuation).mpr equation
    have base : HEBindingSatisfied valuation b :=
      heBindingSatisfied_of_specTypeBindingSatisfied prior
    obtain ⟨z,k,merge⟩ := MatchSizeTheory.exists_mergeBindings_of_common_model base shape model
      (MatchSizeTheory.heAssignmentsNonVariable_of_matchAtoms matched)
    refine ⟨z,?_⟩
    rw [← matchTypesCovered_stable _ _ _ _ (m+k) covered]
    unfold matchTypes
    rw [ite_eq_right (by simp [guard wide])]
    refine List.mem_flatMap.mpr ⟨mb,?_,?_⟩
    · rw [show depth+(m+k) = m+(depth+k) by omega]
      exact DeclMatchSpec.matchAtoms_mono _ _ m (depth+k) matched
    · rw [show depth+(m+k) = k+(depth+m) by omega]
      exact DeclMatchSpec.mergeBindings_mono _ _ k (depth+m) merge

theorem solution_iff (shape : HEAssignmentsNonVariable b)
    (covered : matchTypesCovered expected actual b depth = true) :
    (∃ o ∈ matchTypes expected actual b depth, TypeBindingSatisfied v o) ↔
      TypeBindingSatisfied v b ∧ Fits v actual expected := by
  constructor
  · rintro ⟨_,mem,model⟩
    exact (member_models mem v).mp model
  · rintro ⟨prior,fits⟩
    obtain ⟨o,mem⟩ := has_member shape prior fits covered
    exact ⟨o,mem,(member_models mem v).mpr ⟨prior,fits⟩⟩

theorem argument_success (space : Space) (arg : Atom) (lookup : TypeLookup) :
    Sum.inr out ∈ checkArgumentType space arg expected b depth lookup ↔
      ∃ a ∈ lookup b arg expected, out ∈ matchTypes expected a b depth := by
  rw [checkArgumentType,List.mem_flatMap]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  cases matchTypes expected a b depth <;> simp

theorem argument_error (space : Space) (arg : Atom) (lookup : TypeLookup) :
    Sum.inl actual ∈ checkArgumentType space arg expected b depth lookup ↔
      actual ∈ lookup b arg expected ∧ matchTypes expected actual b depth = [] := by
  rw [checkArgumentType,List.mem_flatMap]
  constructor
  · rintro ⟨a,found,err⟩
    cases h : matchTypes expected a b depth with
    | nil =>
      simp [h] at err
      subst a
      exact ⟨found,h⟩
    | cons => simp [h] at err
  · rintro ⟨found,e⟩
    exact ⟨actual,found,by simp [e]⟩

/-- Types returned by the lookup are already the types at the reached
substitution. Before comparing inferred solutions, ensure this is true
even when an argument mentions a variable shared with an earlier one. -/
theorem check_argument_iff {s : TypeSubst} (hs : s.Normal)
    (shape : HEAssignmentsNonVariable b) (ps : TypeSubstSatisfied v s)
    (pb : TypeBindingSatisfied v b) (space : Space) (arg e : Atom) (lookup : TypeLookup)
    (resolved : ∀ a ∈ lookup b arg (s.apply e), s.apply a = a)
    (covered : ∀ a ∈ lookup b arg (s.apply e), matchTypesCovered (s.apply e) a b depth = true) :
    (∃ o ∈ checkArgumentType space arg (s.apply e) b depth lookup, ∃ bs,
        o = .inr bs ∧ TypeBindingSatisfied v bs) ↔
      ∃ a ∈ lookup b arg (s.apply e), ∃ t, Check s a e t ∧ TypeSubstSatisfied v t := by
  constructor
  · rintro ⟨_,mem,bs,rfl,solved⟩
    obtain ⟨a,found,hit⟩ := (argument_success ..).mp mem
    refine ⟨a,found,(check_model_iff hs).mpr ⟨ps,?_⟩⟩
    rw [resolved a found]
    exact ((member_models hit v).mp solved).2
  · rintro ⟨a,found,t,check,sat⟩
    have fit := ((Check.solutions check hs v).mp sat).2
    rw [resolved a found] at fit
    obtain ⟨bs,hit,solved⟩ := (solution_iff shape (covered a found)).mpr ⟨pb,fit⟩
    exact ⟨_,(argument_success ..).mpr ⟨a,found,hit⟩,bs,rfl,solved⟩

namespace ExecutionControls

def number : Atom := .symbol "Number"

theorem premature_miss :
    matchTypes number number Bindings.empty 0 = [] ∧
    matchTypes number number Bindings.empty 2 = [Bindings.empty] ∧
    matchTypesCovered number number Bindings.empty 0 ≠ true := by
  have early : matchTypes number number Bindings.empty 0 = [] := by decide +kernel
  have later : matchTypes number number Bindings.empty 2 = [Bindings.empty] := by decide +kernel
  refine ⟨early,later,fun h => ?_⟩
  have bad := matchTypesCovered_stable _ _ _ _ 2 h
  rw [early] at bad
  exact List.cons_ne_nil _ _ (later.symm.trans bad)

theorem duplicate_positions (space : Space) (arg : Atom) :
    checkArgumentType space arg number Bindings.empty 2 (fun _ _ _ => [number,number]) =
      [.inr Bindings.empty,.inr Bindings.empty] := by
  simp [checkArgumentType,premature_miss.2.1]

end ExecutionControls
end Mettapedia.Languages.MeTTa.HE.BasisFit
