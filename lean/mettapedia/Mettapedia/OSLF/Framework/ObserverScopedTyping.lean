module

public import Mettapedia.OSLF.Framework.ObserverScopedOpening
public import Mettapedia.OSLF.Framework.ObserverBagBisimulation
public import Mettapedia.GSLT.LanguageDef.Continued.ContinuationDecorationBinding

/-!
# Sorted responses of the scoped administrative instruments

The typing premises use the actual argument declarations and the existing
typing of the supplied value. The resulting body is typed by the general
capture-avoiding substitution law. The bag selector is a wrapped operation,
so adding it cannot turn an ordinary hash bag into its response type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Mettapedia.GSLT.LanguageDef.WellSorted

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {opened bags : List String} {free : FreeTypeContext} {Γ : List TypeExpr}

theorem terms_included : lang.terms ⊆ (extend lang cut opened bags).terms :=
  fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem argument_at {args : List Pattern} {params : List TermParam}
    (typed : ArgumentsHaveTypes lang free Γ args params)
    {i : ℕ} {param : TermParam} (decl : params[i]? = some param) :
    ∃ p ty, args[i]? = some p ∧ MatchesParameterRepresentation param p ∧
      parameterType? param = some ty ∧ HasType lang free Γ p ty := by
  induction args generalizing params i with
  | nil => cases typed; simp at decl
  | cons a rest ih =>
    cases typed with
    | cons shape ty head tail =>
      cases i with
      | zero =>
        cases decl
        exact ⟨_,_,rfl,shape,ty,head⟩
      | succ i => exact ih tail decl

namespace Site

variable {s : Site} {args : List Pattern} {value : Pattern}

theorem declaration {d : GrammarRule} (member : s ∈ sites lang opened)
    (part : d ∈ s.declarations) : d ∈ (extend lang cut opened bags).terms :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,member,part⟩))

theorem argument_typed {r : GrammarRule} {i : Fin r.params.length}
    (selected : siteAt r i = some s)
    (typed : ArgumentsHaveTypes lang free Γ args r.params) :
    r.label = s.constructor ∧ args.length = s.arity ∧
      ∃ name body, args[s.index]? = some (.lambda name body) ∧
        HasType lang free (.base s.domain :: Γ) body (.base s.codomain) := by
  unfold siteAt at selected
  split at selected
  · rename_i name body source target read
    cases selected
    obtain ⟨p,t,hp,shape,ty,h⟩ := argument_at typed
      ((List.getElem?_eq_getElem i.isLt).trans (congrArg some read))
    change MatchesParameterRepresentation
      (.abstractionNamed name body (.arrow (.base source) (.base target))) p at shape
    rcases (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp shape with
      ⟨label,b,rfl⟩
    cases ty
    cases h with
    | lambda h => exact ⟨rfl,typed.length_eq,_,_,hp,h⟩
  · rename_i name body sort read
    cases selected
    obtain ⟨p,t,hp,shape,ty,h⟩ := argument_at typed
      ((List.getElem?_eq_getElem i.isLt).trans (congrArg some read))
    rcases (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp shape with
      ⟨label,b,rfl⟩
    cases ty
    cases h with
    | lambda h => exact ⟨rfl,typed.length_eq,_,_,hp,h⟩
  · cases selected

theorem packed_typed (member : s ∈ sites lang opened)
    {name : Option String} {body : Pattern}
    (typed : HasType lang free (.base s.domain :: Γ) body (.base s.codomain)) :
    HasType (extend lang cut opened bags) free Γ (s.store (.lambda name body)) (.base s.sort) := by
  refine HasType.constructor (rule := s.packaging) (declaration member (.tail _ (.head _))) ?_
    (.cons trivial rfl (.lambda (typed.of_terms_subset terms_included)) .nil)
  simp [UsesBareCollection, GrammarRule.bareParams, packaging]

theorem invocation_typed (member : s ∈ sites lang opened)
    {name : Option String} {body : Pattern}
    (typed : HasType lang free (.base s.domain :: Γ) body (.base s.codomain))
    (input : HasType lang free Γ value (.base s.domain)) :
    HasType (extend lang cut opened bags) free Γ
      (s.invoke (s.store (.lambda name body)) value) (.base s.codomain) := by
  refine HasType.constructor (rule := s.applicator)
    (declaration member (.tail _ (.tail _ (.head _)))) ?_
    (.cons trivial rfl (packed_typed member typed)
      (.cons trivial rfl (input.of_terms_subset terms_included) .nil))
  simp [UsesBareCollection,GrammarRule.bareParams,applicator]

/-- Every actual response to the three-request experiment has the original
codomain in the original language, including after a shadowing binder. -/
theorem answer_typed {r : GrammarRule} {i : Fin r.params.length}
    (ok : Available (extend lang cut opened bags) cut s)
    (selected : siteAt r i = some s)
    (typed : ArgumentsHaveTypes lang free Γ args r.params)
    (input : HasType lang free Γ value (.base s.domain)) {result : Pattern}
    (h : Applied base (extend lang cut opened bags) cut s (.apply r.label args) value result) :
    HasType lang free Γ result (.base s.codomain) := by
  obtain ⟨label, length, name, body, slot, hb⟩ := argument_typed selected typed
  rw [label, apply_iff ok length slot] at h
  subst result
  exact hb.instantiateBVar input

end Site

namespace Bag

variable {sort : String} {xs : List Pattern}

theorem declaration {d : GrammarRule} (member : sort ∈ bags)
    (part : d ∈ declarations sort) : d ∈ (extend lang cut opened bags).terms :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨sort,member,part⟩)

theorem request_typed (member : sort ∈ bags)
    (typed : ElementsHaveType lang free Γ xs (.base sort)) :
    HasType (extend lang cut opened bags) free Γ (request sort xs) (.base (pairSort sort)) := by
  refine HasType.constructor (rule := selector sort) (declaration member (.head _)) ?_
    (.cons trivial rfl (.collection (typed.of_terms_subset terms_included)) .nil)
  simp [UsesBareCollection,GrammarRule.bareParams,selector]

theorem picked {ty : TypeExpr} (typed : ElementsHaveType lang free Γ xs ty)
    {i : ℕ} (h : i < xs.length) :
    HasType lang free Γ xs[i] ty ∧ ElementsHaveType lang free Γ (xs.eraseIdx i) ty := by
  induction xs generalizing i with
  | nil => cases h
  | cons p ps ih =>
    cases typed with
    | cons head tail =>
      cases i with
      | zero => exact ⟨head,tail⟩
      | succ i =>
        obtain ⟨elem,rest⟩ := ih tail (Nat.lt_of_succ_lt_succ h)
        exact ⟨elem,.cons head rest⟩

theorem answer_typed (member : sort ∈ bags)
    (clear : Isolated (extend lang cut opened bags) (select sort) (rule sort))
    (typed : ElementsHaveType lang free Γ xs (.base sort)) {y : Pattern}
    (step : Step base (extend lang cut opened bags) (request sort xs) y) :
    HasType (extend lang cut opened bags) free Γ y (.base (pairSort sort)) := by
  obtain ⟨i,h,rfl⟩ := (step_iff clear _ _).mp step
  obtain ⟨item,rest⟩ := picked typed h
  refine HasType.constructor (rule := pairing sort)
    (declaration member (.tail _ (.head _))) ?_
    (.cons trivial rfl (item.of_terms_subset terms_included)
      (.cons trivial rfl (.collection (rest.of_terms_subset terms_included)) .nil))
  simp [UsesBareCollection,GrammarRule.bareParams,pairing]

end Bag

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

