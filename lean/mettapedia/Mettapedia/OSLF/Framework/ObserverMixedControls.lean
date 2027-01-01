module

public import Mettapedia.OSLF.Framework.ObserverMixedRho

/-!
# A closed mixed term and two strict tests

An ordinary input binds the channel used by an output two binders below
it. Its body is a bag containing both the multiple receiver and a separate
output. Reordering and changing every display name preserve the class.
A capture by a nearer binder or a duplicate occurrence changes it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

open Mettapedia.GSLT.LanguageDef.WellSorted

namespace Witness

open Many.Controls (declaration field language)

abbrev subject := Sorted.At language FreeTypeContext.empty
abbrev context : Sorted.Context := ([],TypeExpr.proc)
abbrev channel := Many.Controls.channel

def send (i j : ℕ) : Pattern := .apply "POutput" [.bvar i,.apply "PDrop" [.bvar j]]
def nested (ns : List String) (i : ℕ) :=
  Many.Controls.input 2 ns (send i 0)
def outer (x : String) (xs : List Pattern) := Rho.input channel (some x) (bag xs)

def source := outer "x" [nested ["x","z"] 2,send 0 0]
def renamed := outer "a" [send 0 0,nested ["b","c"] 2]
def captured := outer "x" [nested ["x","z"] 1,send 0 0]
def repeated := outer "x" [nested ["x","z"] 2,send 0 0,send 0 0]

theorem member {r : GrammarRule} (h : r ∈ rhoCalc.terms) : r ∈ language.terms := .tail _ h

theorem typed_send {Γ : List TypeExpr} {i j : ℕ}
    (h : Γ[i]? = some TypeExpr.name) (k : Γ[j]? = some TypeExpr.name) :
    HasType language FreeTypeContext.empty Γ (send i j) TypeExpr.proc := by
  refine HasType.constructor (rule := rhoCalc.terms[4]) (member (List.getElem_mem (by decide)))
    ?_ (.cons trivial rfl (.bvar h) (.cons trivial rfl ?_ .nil))
  · rintro ⟨_,_,_,e⟩; cases e
  · refine HasType.constructor (rule := rhoCalc.terms[1]) (member (List.getElem_mem (by decide)))
      ?_ (.cons trivial rfl (.bvar k) .nil)
    rintro ⟨_,_,_,e⟩; cases e

theorem typed_nested {i : ℕ} {ns : List String}
    (h : [TypeExpr.name,TypeExpr.name,TypeExpr.name][i]? = some TypeExpr.name) :
    HasType language FreeTypeContext.empty [TypeExpr.name] (nested ns i) TypeExpr.proc := by
  refine HasType.constructor (rule := declaration) (.head _) ?_
    (.cons trivial rfl (.multiLambda (typed_send h (i := i) (j := 0) rfl)) .nil)
  rintro ⟨_,_,_,e⟩; cases e

theorem typed_channel : HasType language FreeTypeContext.empty [] channel TypeExpr.name := by
  refine HasType.constructor (rule := rhoCalc.terms[2]) (member (List.getElem_mem (by decide)))
    ?_ (.cons trivial rfl ?_ .nil)
  · rintro ⟨_,_,_,e⟩; cases e
  · refine HasType.constructor (rule := rhoCalc.terms[0]) (member (List.getElem_mem (by decide))) ?_ .nil
    rintro ⟨_,_,_,e⟩; cases e

theorem typed_outer {x : String}
    (members : ElementsHaveType language FreeTypeContext.empty [TypeExpr.name] xs TypeExpr.proc) :
    subject context (outer x xs) := by
  have b : HasType language FreeTypeContext.empty [TypeExpr.name] (bag xs) TypeExpr.proc :=
    .collectionConstructor (rule := rhoCalc.terms[3]) (member (List.getElem_mem (by decide)))
      (parameterName := "ps") rfl members
  refine HasType.constructor (rule := rhoCalc.terms[5]) (member (List.getElem_mem (by decide))) ?_
    (.cons trivial rfl typed_channel (.cons trivial rfl (.lambda b) .nil))
  rintro ⟨_,_,_,e⟩; cases e

def initial : State subject context := ⟨source,
  typed_outer (.cons (typed_nested (i := 2) rfl)
    (.cons (typed_send (i := 0) (j := 0) rfl rfl) (.nil _ _)))⟩
def permuted : State subject context := ⟨renamed,
  typed_outer (.cons (typed_send (i := 0) (j := 0) rfl rfl)
    (.cons (typed_nested (i := 2) rfl) (.nil _ _)))⟩
def wrong : State subject context := ⟨captured,
  typed_outer (.cons (typed_nested (i := 1) rfl)
    (.cons (typed_send (i := 0) (j := 0) rfl rfl) (.nil _ _)))⟩
def extra : State subject context := ⟨repeated,
  typed_outer (.cons (typed_nested (i := 2) rfl)
    (.cons (typed_send (i := 0) (j := 0) rfl rfl)
      (.cons (typed_send (i := 0) (j := 0) rfl rfl) (.nil _ _))))⟩

theorem fragment : Fragment [0,2] source := by
  have sent (i j : ℕ) : Fragment [0,2] (send i j) := by
    refine .constructor ?_
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.bound _,.constructor (by simp [Fragment.bound])⟩
  have many : Fragment [0,2] (nested ["x","z"] 2) :=
    .constructor (by
      rw [List.forall_mem_singleton]
      exact .multiple (by decide) (sent _ _))
  have chan : Fragment [0,2] channel :=
    .constructor (by
      rw [List.forall_mem_singleton]
      exact .constructor (by simp))
  refine .constructor ?_
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨chan,.abstraction (.collection (by
    rw [List.forall_mem_cons,List.forall_mem_singleton]; exact ⟨many,sent _ _⟩))⟩

theorem visible : Visible extensions .hashBag source :=
  covers.visible fragment initial.property

def observer (base : BasePremiseEvaluator) :=
  system base extensions .hashBag structural subject (Sorted.access language FreeTypeContext.empty)

theorem outer_iff {a b : String} : structural.r (outer a xs) (outer b ys) ↔
    structural.r (bag xs) (bag ys) := by
  simp only [structural_normal,normal,outer,Rho.input,Pattern.eraseBinderMetadata,
    Pattern.eraseBinderMetadataList_eq_map,CanonicalBags.canon_apply,List.map_cons,List.map_nil,
    Pattern.apply.injEq,List.cons.injEq,true_and,and_true]
  simp only [CanonicalBags.canon,Pattern.lambda.injEq,true_and]

theorem equivalent : structural.r source renamed := by
  apply outer_iff.mpr
  rw [structural_bag]
  exact List.Perm.swap _ _ _

theorem binder_changed : ¬ structural.r source captured := by
  intro h
  have pair := structural_bag.mp (outer_iff.mp h)
  have mem := pair.mem_iff.mp (List.mem_cons_self ..)
  simp [normal,nested,Many.Controls.input,send,Pattern.eraseBinderMetadata,
    CanonicalBags.canon] at mem

theorem multiplicity_changed : ¬ structural.r source repeated := by
  intro h
  have len := (structural_bag.mp (outer_iff.mp h)).length_eq
  simp at len

theorem exactly_one_class (base : BasePremiseEvaluator) :
    (observer base).Bisimilar context initial permuted ∧
    ¬ (observer base).Bisimilar context initial wrong ∧
    ¬ (observer base).Bisimilar context initial extra := by
  have exactMatch (y : State subject context) :
      (observer base).Bisimilar context initial y ↔ structural.r source y.val :=
    Sorted.reconstruction (x := initial) visible
  exact ⟨(exactMatch _).mpr equivalent, fun h => binder_changed ((exactMatch _).mp h),
    fun h => multiplicity_changed ((exactMatch _).mp h)⟩

/-- A *single* finite test recognizes every equivalent presentation
and rejects both negative controls. -/
theorem one_test (base : BasePremiseEvaluator) :
    ∃ φ, GSLT.HigherOrderModal.Holds (observer base) φ initial ∧
      GSLT.HigherOrderModal.Holds (observer base) φ permuted ∧
      ¬ GSLT.HigherOrderModal.Holds (observer base) φ wrong ∧
      ¬ GSLT.HigherOrderModal.Holds (observer base) φ extra := by
  obtain ⟨φ,test⟩ := covers.characteristic (base := base) (x := initial) fragment
  exact ⟨φ,(test _).mpr (.refl _),(test _).mpr (structural_iff.mp equivalent),
    fun h => binder_changed (structural_iff.mpr ((test _).mp h)),
    fun h => multiplicity_changed (structural_iff.mpr ((test _).mp h))⟩

end Witness

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

