module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentEvidence

/-!
# Interpreting a selected reduction judgment

A map must carry the declared sorts and contexts, establish the images
of the hypotheses and send the designated binary queries to designated
queries. None of these requirements asserts operational preservation.
Preservation follows by transporting the underlying open derivations.

The action on reduction systems is functorial. Thus the comparison with
Transform also applies to the whole ind-category of these presentations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.Binding (Ctx mapSorts_comp mapSorts_id)
open IndexedOperational (OperationalTheory OperationalTranslation)
open ContextualPresentation (Interpretation)

variable {R S T U : JudgmentReduction}

section Images

variable (f : R.language ⟶ S.language)
  (scope : R.scope.map f.objectMap.sortMap = S.scope)
  (sort : f.objectMap.sortMap R.sort = S.sort)

def image (x : R.State) : S.State :=
  cast (congrArg₂ S.language.TermAt scope sort) (f.term x)

theorem image_term (x : R.State) : HEq (image f scope sort x) (f.term x) :=
  cast_heq _ _

def respects (roles : List R.Query) (images : List S.Query) : Prop :=
  ∀ c ∈ roles, ∃ d ∈ images, ∀ x y : R.State,
    f.judgment (c.claim x y) = d.claim (image f scope sort x) (image f scope sort y)

private theorem term_eq {Γ Δ : Ctx R.language.binding} {s t : R.language.binding.Srt}
    (ctx : Γ = Δ) (ty : s = t) {x : R.language.TermAt Γ s} {y : R.language.TermAt Δ t}
    (same : HEq x y) : HEq (f.term x) (f.term y) := by
  subst Δ t
  rw [eq_of_heq same]

end Images

structure Translation (R S : JudgmentReduction) where
  hom : R.language ⟶ S.language
  context : R.scope.map hom.objectMap.sortMap = S.scope
  sort : hom.objectMap.sortMap R.sort = S.sort
  assumptions : ∀ j ∈ R.assumptions, S.sourceProof (hom.judgment j)
  laws : respects hom context sort R.equations S.equations
  transitions : respects hom context sort R.steps S.steps

namespace Translation

variable (f : Translation R S) (g : Translation S T) (h : Translation T U)

abbrev value := image f.hom f.context f.sort

@[ext] theorem ext {f g : Translation R S} (same : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases same
  rfl

theorem carry {j : R.language.Fact} (h : R.sourceProof j) :
    S.sourceProof (f.hom.judgment j) := by
  refine (ContextualPresentation.source.map f.hom).derives ?_ h
  intro p mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  exact f.assumptions q hq

theorem identity_term (R : JudgmentReduction) (x : R.State) :
    image (R := R) (S := R) (𝟙 R.language) (mapSorts_id R.scope) rfl x = x :=
  eq_of_heq ((image_term _ _ _ x).trans (Interpretation.term_ident x))

theorem identity_roles (R : JudgmentReduction) (roles : List R.Query) :
    respects (R := R) (S := R) (𝟙 R.language) (mapSorts_id R.scope) rfl roles roles := by
  intro c mem
  refine ⟨c,mem,fun x y => ?_⟩
  rw [identity_term R x,identity_term R y]
  exact Interpretation.judgment_ident _

def id (R : JudgmentReduction) : Translation R R where
  hom := 𝟙 _
  context := mapSorts_id _
  sort := rfl
  assumptions j mem := by
    change R.sourceProof ((Interpretation.ident R.language).judgment j)
    rw [Interpretation.judgment_ident]
    exact .hyp (List.mem_map_of_mem mem)
  laws := identity_roles R _
  transitions := identity_roles R _

theorem composite_scope :
    R.scope.map (f.hom ≫ g.hom).objectMap.sortMap = T.scope :=
  (mapSorts_comp f.hom.objectMap.sortMap g.hom.objectMap.sortMap R.scope).symm.trans
    ((congrArg (List.map g.hom.objectMap.sortMap) f.context).trans g.context)

theorem composite_sort : (f.hom ≫ g.hom).objectMap.sortMap R.sort = T.sort :=
  (congrArg g.hom.objectMap.sortMap f.sort).trans g.sort

theorem composite_term (x : R.State) :
    image (f.hom ≫ g.hom) (f.composite_scope g) (f.composite_sort g) x = g.value (f.value x) := by
  refine eq_of_heq ((image_term _ _ _ _).trans ?_)
  refine (f.hom.term_comp g.hom x).symm.trans ?_
  refine HEq.trans ?_ (image_term g.hom g.context g.sort (f.value x)).symm
  exact term_eq g.hom f.context f.sort (image_term f.hom f.context f.sort x).symm

theorem composite_roles {left : List R.Query} {middle : List S.Query} {right : List T.Query}
    (first : respects f.hom f.context f.sort left middle)
    (second : respects g.hom g.context g.sort middle right) :
    respects (f.hom ≫ g.hom) (f.composite_scope g) (f.composite_sort g) left right := by
  intro q hq
  obtain ⟨p,hp,r⟩ := first q hq
  obtain ⟨k,hk,s⟩ := second p hp
  refine ⟨k,hk,fun x y => ?_⟩
  rw [composite_term,composite_term]
  exact (f.hom.judgment_comp g.hom (q.claim x y)).symm.trans
    ((congrArg g.hom.judgment (r x y)).trans (s _ _))

def comp : Translation R T where
  hom := f.hom ≫ g.hom
  context := f.composite_scope g
  sort := f.composite_sort g
  assumptions j hj :=
    (f.hom.judgment_comp g.hom j) ▸ g.carry (f.assumptions j hj)
  laws := f.composite_roles g f.laws g.laws
  transitions := f.composite_roles g f.transitions g.transitions

theorem selected_image {roles : List R.Query} {images : List S.Query}
    (heads : respects f.hom f.context f.sort roles images) {x y : R.State}
    (proof : R.selected R.sourceProof roles x y) :
    S.selected S.sourceProof images (f.value x) (f.value y) := by
  obtain ⟨i,p⟩ := proof
  obtain ⟨d,hd,eq⟩ := heads (roles.get i) (List.get_mem _ _)
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hd
  exact ⟨j,(eq x y) ▸ f.carry p⟩

theorem conversion {x y : R.State} (eq : R.converts R.sourceProof x y) :
    S.converts S.sourceProof (f.value x) (f.value y) := by
  induction eq with
  | rel x y proof => exact .rel _ _ (f.selected_image f.laws proof)
  | refl x => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

def action : OperationalTranslation R.source S.source where
  mapTerm := f.value
  mapEquiv := f.conversion
  mapStep := by
    rintro x y ⟨a,b,pre,root,post⟩
    exact ⟨f.value a,f.value b,f.conversion pre,f.selected_image f.transitions root,f.conversion post⟩

end Translation

instance : Category.{0} JudgmentReduction where
  Hom := Translation
  id := Translation.id
  comp := Translation.comp
  id_comp f := Translation.ext (Category.id_comp f.hom)
  comp_id f := Translation.ext (Category.comp_id f.hom)
  assoc f g h := Translation.ext (Category.assoc f.hom g.hom h.hom)

def forgetReduction : JudgmentReduction ⥤ ContextualPresentation where
  obj := language
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

def operational : JudgmentReduction ⥤ OperationalTheory where
  obj R := ⟨R.source⟩
  map f := f.action
  map_id R := OperationalTranslation.ext (funext fun x => Translation.identity_term R x)
  map_comp f g := OperationalTranslation.ext (funext fun x => f.composite_term g x)

def compiled : JudgmentReduction ⥤ OperationalTheory where
  obj R := ⟨R.program⟩
  map {R S} f := R.comparison.inv ≫ operational.map f ≫ S.comparison.hom
  map_id R := by
    rw [operational.map_id]
    exact OperationalTranslation.ext rfl
  map_comp f g := by
    rw [operational.map_comp]
    exact OperationalTranslation.ext rfl

def natural : operational ≅ compiled :=
  NatIso.ofComponents comparison (fun _ => OperationalTranslation.ext rfl)

noncomputable def naturalInd : IndDiagram.lift operational ≅ IndDiagram.lift compiled :=
  IndDiagram.liftFunctor.mapIso natural

#print axioms Translation.action
#print axioms natural
#print axioms naturalInd

end Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction
