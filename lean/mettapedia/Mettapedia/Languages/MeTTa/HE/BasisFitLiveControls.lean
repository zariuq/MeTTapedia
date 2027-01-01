module

public import Mettapedia.Languages.MeTTa.HE.BasisFitLiveStatic
public import Mettapedia.Languages.MeTTa.HE.BasisFitControls

/-!
# Repeated type parameters and open metatype evidence

For a repeated parameter under a constructor, the first ordinary
closed child determines the parameter. Every later child is compared
against that *visible type*. Raw consistency instead compares all
children with the original variable. The two criteria agree on rigid
data and can differ on a compound containing an unknown.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.BasisFit.Live

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type.RuntimeRefinement
open Spec.Type.Presentation Spec.Type.Presentation.Theory
open Spec.Type.Presentation.MatchSolutionTheory

variable {v : String → Atom} {s t : TypeSubst} {a b : Atom} {policy : TopPolicy}

def binary (head : String) (a b : Atom) : Atom := .expression [.symbol head, a, b]

private theorem prior_empty (v : String → Atom) : TypeSubstSatisfied v [] := by
  simp [TypeSubstSatisfied]

theorem same_head_iff (head : String) (as es : List Atom) :
    Compare [] (.expression (.symbol head :: as)) (.expression (.symbol head :: es)) t ↔
      Siblings [] as es t := by
  have kept : Compare [] (.symbol head) (.symbol head) [] :=
    (ground_iff TypeSubst.normal_empty (prior_empty (fun x => .var x))
      (by simp [TypeSubst.typeVars]) (by simp [TypeSubst.typeVars])).mpr
      ⟨rfl, consistent_of_eq _ _ _ rfl⟩
  have first : Compare [] (TypeSubst.apply [] (.symbol head))
      (TypeSubst.apply [] (.symbol head)) [] := by simpa
  constructor
  · intro step
    cases step with
    | leaf _ _ bad => exact False.elim bad
    | expr list =>
      cases list with
      | cons h tail =>
        cases h.unique first
        exact tail
  · exact fun rest => .expr (.cons first rest)

private theorem raw_variable (x : String) (ha : TypeSubst.typeVars a = [])
    (ordinary : a ≠ Atom.undefinedType) :
    ReducedTypeConsistent v a (.var x) ↔ v x = a := by
  have leaf : ReducedTypeLeafShape a (.var x) := by cases a <;> trivial
  rw [reducedTypeConsistent_iff_applied_eq_of_leaf v a (.var x) leaf ordinary
    (by simp [Atom.undefinedType]), applyTypeValuation_of_typeVars_eq_nil _ _ ha,
    applyTypeValuation, eq_comm]

private theorem learn (x : String) (ha : TypeSubst.typeVars a = [])
    (ordinary : a ≠ Atom.undefinedType) (first : Compare [] a (.var x) s) :
    s.apply (.var x) = a ∧ ∀ v, TypeSubstSatisfied v s ↔ v x = a := by
  have normal := (first.invariant TypeSubst.normal_empty).1
  have law : ∀ v, TypeSubstSatisfied v s ↔ v x = a := by
    intro w
    cases first with
    | left => exact (ordinary rfl).elim
    | leaf _ _ _ run =>
      rw [AppliedTypePresentationMatchRel.solutions run TypeSubst.normal_empty w,
        and_iff_right (prior_empty w), applyTypeValuation_of_typeVars_eq_nil _ _ ha,
        applyTypeValuation, eq_comm]
  exact ⟨(law _).mp (normal_presentedValuation_satisfied normal), law⟩

private theorem later_iff (x : String) (hs : s.Normal) (prior : TypeSubstSatisfied v s)
    (learned : s.apply (.var x) = a) (ha : TypeSubst.typeVars a = [])
    (bs : List Atom) (closed : ∀ b ∈ bs, TypeSubst.typeVars b = []) :
    Siblings s bs (List.replicate bs.length (.var x)) t ↔
      t = s ∧ ∀ b ∈ bs, ReducedTypeConsistent v b a := by
  induction bs generalizing t with
  | nil =>
    constructor
    · intro step; cases step; simp
    · rintro ⟨rfl, _⟩; exact .nil _
  | cons b bs ih =>
    have hb := closed b List.mem_cons_self
    have tail : ∀ c ∈ bs, TypeSubst.typeVars c = [] := fun c h => closed c (List.mem_cons_of_mem _ h)
    rw [List.length_cons, List.replicate_succ, List.forall_mem_cons]
    constructor
    · intro run
      cases run with
      | cons head more =>
        rw [apply_ground s hb, learned] at head
        obtain ⟨rfl, hit⟩ := head.ground hs hb ha v
        obtain ⟨same, rest⟩ := (ih tail).mp more
        exact ⟨same, hit, rest⟩
    · rintro ⟨same, hit, rest⟩
      refine .cons ?_ ((ih tail).mpr ⟨same, rest⟩)
      rw [apply_ground s hb, learned]
      exact (ground_iff hs prior hb ha).mpr ⟨rfl, hit⟩

/-- Every closed operand after the first compares against the learned
type. Arbitrary nesting and repeated operands are allowed. The tail may
be reordered without changing the result, unlike the first position. -/
theorem repeated_many_iff (head x : String) (ha : TypeSubst.typeVars a = [])
    (ordinary : a ≠ Atom.undefinedType) (bs : List Atom)
    (closed : ∀ b ∈ bs, TypeSubst.typeVars b = []) :
    (∃ t, Candidate policy [] (.expression (.symbol head :: a :: bs))
      (.expression (.symbol head :: .var x :: List.replicate bs.length (.var x))) t ∧
      TypeSubstSatisfied v t) ↔ v x = a ∧ ∀ b ∈ bs, ReducedTypeConsistent v b a := by
  have strict : ¬Skip policy (TypeSubst.apply [] (.expression (.symbol head :: a :: bs)))
      (TypeSubst.apply [] (.expression (.symbol head :: .var x :: List.replicate bs.length (.var x)))) := by
    simp [Skip, Atom.atomType]
  constructor
  · rintro ⟨_, step, out⟩
    cases step with
    | skip top => exact (strict top).elim
    | compare _ run =>
      rw [TypeSubst.apply_empty, TypeSubst.apply_empty, same_head_iff] at run
      cases run with
      | cons first tail =>
        simp only [TypeSubst.apply_empty] at first
        obtain ⟨learned, rule⟩ := learn x ha ordinary first
        have valid := (first.invariant TypeSubst.normal_empty).1
        have prior := (tail.invariant valid).2 v out
        exact ⟨(rule v).mp prior, ((later_iff x valid prior learned ha _ closed).mp tail).2⟩
  · rintro ⟨value, consistent⟩
    obtain ⟨s, first, model⟩ := realize v TypeSubst.normal_empty (prior_empty v) a (.var x)
      ((raw_variable x ha ordinary).mpr value)
    have learned := (learn x ha ordinary first).1
    have valid := (first.invariant TypeSubst.normal_empty).1
    refine ⟨s, .compare strict ?_, model⟩
    rw [TypeSubst.apply_empty, TypeSubst.apply_empty, same_head_iff]
    exact .cons (by simpa only [TypeSubst.apply_empty] using first)
      ((later_iff x valid model learned ha bs closed).mpr ⟨rfl, consistent⟩)

theorem repeated_iff (head x : String) (ha : TypeSubst.typeVars a = [])
    (hb : TypeSubst.typeVars b = []) (ordinary : a ≠ Atom.undefinedType) :
    (∃ t, Candidate policy [] (binary head a b) (binary head (.var x) (.var x)) t ∧
      TypeSubstSatisfied v t) ↔ v x = a ∧ ReducedTypeConsistent v b a := by
  simpa [binary] using
    (repeated_many_iff (policy := policy) (v := v) head x ha ordinary [b] (by simpa))

/-- Under the original policy both occurrences are still variables
when the structural cases are chosen. They must be equal in the model. -/
theorem repeated_raw_iff (head x : String) (ha : TypeSubst.typeVars a = [])
    (hb : TypeSubst.typeVars b = []) (oa : a ≠ Atom.undefinedType)
    (ob : b ≠ Atom.undefinedType) :
    (∃ t, BasisFit.Candidate policy [] (binary head a b) (binary head (.var x) (.var x)) t ∧
      TypeSubstSatisfied v t) ↔ v x = a ∧ v x = b := by
  rw [candidate_iff TypeSubst.normal_empty, and_iff_right (prior_empty _)]
  have same := consistent_of_eq v (.symbol head) (.symbol head) rfl
  have strict : ¬Skip policy (binary head a b) (binary head (.var x) (.var x)) := by
    simp [Skip, binary, Atom.atomType]
  rw [Meets, TypeSubst.apply_empty, TypeSubst.apply_empty, or_iff_right strict]
  unfold binary
  rw [ReducedTypeConsistent]
  simp only [ReducedTypeListConsistent, same, true_and, and_true, raw_variable x ha oa,
    raw_variable x hb ob]

namespace Controls

open BasisFit.Controls (box)

/-- The two children are distinct, yet one contains an unknown.
Either order succeeds. The first child's type wins, and the raw
policy has no possible value for the repeated variable. -/
theorem repeated_compounds (policy : TopPolicy) (v : String → Atom) (tag x : String) :
    let left := box Atom.undefinedType
    let right := box (.symbol "N")
    let formal := binary tag (.var x) (.var x)
    ((∃ t, Candidate policy [] (binary tag left right) formal t ∧ TypeSubstSatisfied v t) ↔
      v x = left) ∧
    ((∃ t, Candidate policy [] (binary tag right left) formal t ∧ TypeSubstSatisfied v t) ↔
      v x = right) ∧
    ¬∃ t, BasisFit.Candidate policy [] (binary tag left right) formal t ∧
      TypeSubstSatisfied v t := by
  intro left right formal
  have hl : TypeSubst.typeVars left = [] := by
    simp [left, box, TypeSubst.typeVars, TypeSubst.typeVarsList, Atom.undefinedType]
  have hr : TypeSubst.typeVars right = [] := by
    simp [right, box, TypeSubst.typeVars, TypeSubst.typeVarsList]
  have ol : left ≠ Atom.undefinedType := by simp [left, box, Atom.undefinedType]
  have or' : right ≠ Atom.undefinedType := by simp [right, box, Atom.undefinedType]
  unfold formal
  rw [repeated_iff tag x hl hr ol, repeated_iff tag x hr hl or',
    repeated_raw_iff tag x hl hr ol or']
  simp [left, right, box, Atom.undefinedType, ReducedTypeConsistent, ReducedTypeListConsistent]
  intro eq
  rw [eq]
  simp

/-- A mismatched written kind with an open declaration learns the
proper kind. Pure equality would yield no answer. -/
theorem open_declaration (policy : TopPolicy) (how : KindPolicy) (x : String) (v : String → Atom) :
    let declares : Atom → Atom → Prop := fun _ a => a = .var x
    ((∃ t, Argument policy how declares [] (.symbol "argument") Atom.groundedType t ∧
      TypeSubstSatisfied v t) ↔ v x = Atom.groundedType) ∧
    ¬∃ t, BasisFit.Argument policy how declares [] (.symbol "argument") Atom.groundedType t := by
  intro declares
  have kind : Kind (TypeSubst.apply [] Atom.groundedType) :=
    (kind_iff _).mpr (.inr (.inr (.inl (by simp))))
  rw [argument_kind_models TypeSubst.normal_empty kind]
  constructor
  · simp [declares, TypeSubstSatisfied, getMetaType, Atom.groundedType, Atom.symbolType,
      KindPolicy.accepts, Atom.undefinedType]
  · rintro ⟨t, check⟩
    rw [argument_kind_iff kind] at check
    simp [declares, getMetaType, Atom.groundedType, Atom.symbolType, KindPolicy.accepts,
      Atom.undefinedType] at check

end Controls
end Mettapedia.Languages.MeTTa.HE.BasisFit.Live
