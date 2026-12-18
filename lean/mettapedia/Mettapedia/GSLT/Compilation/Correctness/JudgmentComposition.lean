module

public import Mettapedia.GSLT.Compilation.Correctness.TheoryMaps
public import Mettapedia.OSLF.Syntax.TemplateComposition

/-!
# Derived interpretations of judgment forms

Interpret an operation by a binding template and a judgment by a head
applied to a tuple of such templates. Substitution composes the tuples.
The map on an inference preserves the order of its premises and their
common contextual frame.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.JudgmentMap

open Mettapedia.OSLF.Binding (Signature Ctx MetaArity Args DerivedSigMor mapVar mapSorts_comp
  mapSorts_id)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment signature)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Hosting.Premises (ContextualInference)

variable {S T U Z : Signature} {X Y R L : Type} {a : X → List (MetaArity S)}
  {b : Y → List (MetaArity T)} {c : R → List (MetaArity U)} {d : L → List (MetaArity Z)}

def ident (a : X → List (MetaArity S)) : JudgmentMap a a :=
  ⟨DerivedSigMor.ident S, id, fun h => DerivedSigMor.identityArgs S (a h)⟩

variable (f : JudgmentMap a b) (g : JudgmentMap b c) (h : JudgmentMap c d)

def comp : JudgmentMap a c where
  morphism := f.morphism.comp g.morphism
  head i := g.head (f.head i)
  arguments i := f.morphism.composeArgs g.morphism (f.arguments i) (g.arguments (f.head i))

theorem frame_ident (A : Frame S) : (ident a).frame A = A :=
  congrArg (Frame.mk A.Names) (DerivedSigMor.declaration_id A.arity)

theorem frame_comp (A : Frame S) : g.frame (f.frame A) = (f.comp g).frame A :=
  congrArg (Frame.mk A.Names) (f.morphism.declaration_comp g.morphism A.arity)

private theorem judgment_congr {A B : Frame S} (base : A = B) (i : X)
    {Γ Δ : Ctx S} (ctx : Γ = Δ) {x : Args (signature S A.arity) (a i) Γ}
    {y : Args (signature S B.arity) (a i) Δ} (same : HEq x y) :
    HEq (Judgment.mk (arity := a) (F := A) i Γ x) (Judgment.mk (arity := a) (F := B) i Δ y) := by
  subst B Δ
  rw [eq_of_heq same]

theorem judgment_ident {A : Frame S} (j : Judgment a A) :
    HEq ((ident a).judgment j) j := by
  obtain ⟨i,Γ,x⟩ := j
  refine judgment_congr (a := a) (frame_ident A) i (mapSorts_id Γ) ?_
  unfold ident
  rw [funext fun s => funext fun v => DerivedSigMor.mapVar_ident (Γ := Γ) s v]
  exact ((DerivedSigMor.ident S).applyArgs_cast (fun _ x => x) (mapSorts_id Γ)
    x (DerivedSigMor.identityArgs S (a i))).trans (DerivedSigMor.applyArgs_ident x)

theorem judgment_comp {A : Frame S} (j : Judgment a A) :
    HEq (g.judgment (f.judgment j)) ((f.comp g).judgment j) := by
  obtain ⟨i,Γ,x⟩ := j
  let F := f.morphism
  let G := g.morphism
  refine judgment_congr (a := c) (f.frame_comp g A) (g.head (f.head i))
    (mapSorts_comp F.sortMap G.sortMap Γ) ?_
  refine (F.applyArgs_comp G (mapVar F.sortMap) (mapVar G.sortMap) x
    (f.arguments i) (g.arguments (f.head i))).trans ?_
  rw [funext fun s => funext fun v => DerivedSigMor.mapVar_twice F.sortMap G.sortMap (Γ := Γ) s v]
  exact (F.comp G).applyArgs_cast (mapVar (F.comp G).sortMap)
    (mapSorts_comp F.sortMap G.sortMap Γ) x ((f.comp g).arguments i)

private theorem inference_congr {A : Frame S} {B C : Frame T}
    (base : B = C) (left : Judgment a A → Judgment b B) (right : Judgment a A → Judgment b C)
    (same : ∀ j, HEq (left j) (right j)) (ps : List (Judgment a A)) (j : Judgment a A) :
    ContextualInference.mk B (ps.map left) (left j) =
      ContextualInference.mk C (ps.map right) (right j) := by
  subst C
  rw [show left = right from funext fun x => eq_of_heq (same x)]

theorem inference_ident (r : ContextualInference a) : (ident a).inference r = r := by
  obtain ⟨A,ps,j⟩ := r
  simpa only [inference,List.map_id,id_eq] using
    inference_congr (a := a) (b := a) (frame_ident A) (ident a).judgment id
      judgment_ident ps j

theorem inference_comp (r : ContextualInference a) :
    g.inference (f.inference r) = (f.comp g).inference r := by
  obtain ⟨A,ps,j⟩ := r
  simp only [inference,List.map_map]
  exact inference_congr (f.frame_comp g A) (g.judgment ∘ f.judgment)
    (f.comp g).judgment (f.judgment_comp g) ps j

/-- Agreement on operation syntax, headings and open judgments recovers
the tuple of templates, including parameter order. -/
theorem ext_action {f g : JudgmentMap a b}
    (objects : f.morphism = g.morphism) (heads : f.head = g.head)
    (run : ∀ (A : Frame S) (j : Judgment a A), HEq (f.judgment j) (g.judgment j)) : f = g := by
  obtain ⟨F,u,p⟩ := f
  obtain ⟨G,v,q⟩ := g
  change F = G at objects
  change u = v at heads
  subst G v
  have eq : p = q := by
    funext i
    let A : Frame S := ⟨Fin (a i).length,(a i).get⟩
    let x := DerivedSigMor.tuple (DerivedSigMor.genericValues S (a i))
    have same := eq_of_heq (run A ⟨i,[],x⟩)
    have args := (Judgment.mk.inj same).2.2
    exact (F.recover_arguments (p i)).symm.trans
      ((congrArg (F.mapped (a i)).abstractArgs (eq_of_heq args)).trans (F.recover_arguments (q i)))
  cases eq
  rfl

theorem congr_judgment {A B : Frame S} (base : A = B)
    {x : Judgment a A} {y : Judgment a B} (same : HEq x y) :
    HEq (f.judgment x) (f.judgment y) := by
  subst B
  rw [eq_of_heq same]

theorem ident_comp : (ident a).comp f = f := by
  refine ext_action (f := (ident a).comp f) (g := f) f.morphism.ident_comp rfl ?_
  intro A j
  exact ((ident a).judgment_comp f j).symm.trans
    (f.congr_judgment (frame_ident A) (judgment_ident j))

theorem comp_ident : f.comp (ident b) = f := by
  refine ext_action (f := f.comp (ident b)) (g := f) f.morphism.comp_ident rfl ?_
  intro A j
  exact (f.judgment_comp (ident b) j).symm.trans (judgment_ident (f.judgment j))

theorem comp_assoc : (f.comp g).comp h = f.comp (g.comp h) := by
  refine ext_action (f := (f.comp g).comp h) (g := f.comp (g.comp h))
    (f.morphism.comp_assoc g.morphism h.morphism) rfl ?_
  intro A j
  exact ((f.comp g).judgment_comp h j).symm.trans <|
    (h.congr_judgment (f.frame_comp g A) (f.judgment_comp g j)).symm.trans <|
      (g.judgment_comp h (f.judgment j)).trans (f.judgment_comp (g.comp h) j)

#print axioms inference_comp
#print axioms comp_assoc

end Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.JudgmentMap
