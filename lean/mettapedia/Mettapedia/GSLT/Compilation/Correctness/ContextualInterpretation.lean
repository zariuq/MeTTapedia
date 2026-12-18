module

public import Mettapedia.GSLT.Compilation.Correctness.OpenInferences
public import Mettapedia.OSLF.Syntax.TemplateAssignments

/-!
# Presentations in a caller context

An interpretation changes operators, maps judgment forms, realizes
the source rules by open derivations and supplies an assignment between
the two caller frames. In particular it may assign several unknowns to
the same term, or introduce a target family of fresh parameters.

Composition substitutes operation templates, judgment templates and
caller variables. The evidence that a rule is realized can change
without changing the interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open _root_.CategoryTheory
open Mettapedia.OSLF.Binding (Signature Ctx MetaArity Term DerivedSigMor mapSorts_comp mapSorts_id)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment signature generator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open TheoryMaps (JudgmentMap)
open IndCompilation (OpenProof open_iff at_site comp_proof Stage onRules)

structure ContextualPresentation where
  binding : Signature
  Head : Type
  arity : Head → List (MetaArity binding)
  rules : Presentation arity
  frame : Frame binding

namespace ContextualPresentation

abbrev ofTheory {S : Signature} {X : Type} {a : X → List (MetaArity S)}
    (G : Presentation a) (A : Frame S) : ContextualPresentation := ⟨S,X,a,G,A⟩

abbrev TermAt (G : ContextualPresentation) :=
  Term (signature G.binding G.frame.arity)

abbrev Fact (G : ContextualPresentation) := Judgment G.arity G.frame

structure Interpretation (G H : ContextualPresentation) where
  forms : JudgmentMap G.arity H.arity
  proof : ∀ i, OpenProof H.rules (forms.inference (G.rules.rule i))
  assign : Assignment (forms.frame G.frame).arity H.frame.arity

namespace Interpretation

variable {G H K L : ContextualPresentation}
  (f : Interpretation G H) (g : Interpretation H K) (h : Interpretation K L)

abbrev objectMap := f.forms.morphism

def ident (G : ContextualPresentation) : Interpretation G G where
  forms := JudgmentMap.ident G.arity
  proof i := by rw [JudgmentMap.inference_ident]; exact at_site G.rules i
  assign := DerivedSigMor.identityAssignment G.frame.arity

def comp : Interpretation G K where
  forms := f.forms.comp g.forms
  proof := comp_proof f.forms g.forms f.proof g.proof
  assign := f.objectMap.composeAssignment g.objectMap f.assign g.assign

def term {Γ : Ctx G.binding} {s : G.binding.Srt} (x : G.TermAt Γ s) :
    H.TermAt (Γ.map f.objectMap.sortMap) (f.objectMap.sortMap s) :=
  f.objectMap.image f.assign x

def judgment (j : G.Fact) : H.Fact := (f.forms.judgment j).instantiate f.assign

/-- Extensionality of the additional assignment uses one open generator
for each of the designated caller variables. -/
theorem ext {f g : Interpretation G H} (forms : f.forms = g.forms)
    (test : ∀ i, HEq (f.term (generator G.frame.arity i)) (g.term (generator G.frame.arity i))) :
    f = g := by
  obtain ⟨f,fp,p⟩ := f
  obtain ⟨g,gp,q⟩ := g
  change f = g at forms
  subst g
  have eq : p = q := by
    funext i
    exact (f.morphism.image_generator (d := G.frame.arity) p i).symm.trans
      ((eq_of_heq (test i)).trans (f.morphism.image_generator (d := G.frame.arity) q i))
  subst q
  rfl

theorem term_ident {Γ : Ctx G.binding} {s : G.binding.Srt} (x : G.TermAt Γ s) :
    HEq ((ident G).term x) x :=
  DerivedSigMor.image_identity x

theorem term_comp {Γ : Ctx G.binding} {s : G.binding.Srt} (x : G.TermAt Γ s) :
    HEq (g.term (f.term x)) ((f.comp g).term x) :=
  f.objectMap.image_comp g.objectMap f.assign g.assign x

theorem term_congr {Γ Δ : Ctx G.binding} {s : G.binding.Srt} (ctx : Γ = Δ)
    {x : G.TermAt Γ s} {y : G.TermAt Δ s} (same : HEq x y) :
    HEq (f.term x) (f.term y) := by
  subst Δ
  rw [eq_of_heq same]

theorem ident_comp : (ident G).comp f = f := by
  refine ext (f := (ident G).comp f) (g := f) f.forms.ident_comp ?_
  intro i
  exact ((ident G).term_comp f (generator G.frame.arity i)).symm.trans
    (f.term_congr (mapSorts_id _) (term_ident _))

theorem comp_ident : f.comp (ident H) = f := by
  refine ext (f := f.comp (ident H)) (g := f) f.forms.comp_ident ?_
  intro i
  exact (f.term_comp (ident H) (generator G.frame.arity i)).symm.trans (term_ident _)

theorem comp_assoc : (f.comp g).comp h = f.comp (g.comp h) := by
  refine ext (f := (f.comp g).comp h) (g := f.comp (g.comp h))
    (f.forms.comp_assoc g.forms h.forms) ?_
  intro i
  let x := generator G.frame.arity i
  exact ((f.comp g).term_comp h x).symm.trans <|
    (h.term_congr (mapSorts_comp f.objectMap.sortMap g.objectMap.sortMap _)
      (f.term_comp g x)).symm.trans <|
      (g.term_comp h (f.term x)).trans (f.term_comp (g.comp h) x)

private theorem substitute {S : Signature} {X : Type} {a : X → List (MetaArity S)}
    {A B C : Frame S} (same : A = B)
    {σ : Assignment A.arity C.arity} {τ : Assignment B.arity C.arity} (align : HEq σ τ)
    {x : Judgment a A} {y : Judgment a B} (eq : HEq x y) :
    x.instantiate (G := C) σ = y.instantiate (G := C) τ := by
  subst B
  rw [eq_of_heq eq,eq_of_heq align]

theorem judgment_ident (x : G.Fact) : (ident G).judgment x = x := by
  have eq := substitute (C := G.frame) (JudgmentMap.frame_ident (a := G.arity) G.frame).symm
    (DerivedSigMor.transfer_heq (DerivedSigMor.declaration_id G.frame.arity).symm
      (generator G.frame.arity)) (JudgmentMap.judgment_ident x).symm
  rw [ContextualBaseChange.identity] at eq
  exact eq.symm

theorem judgment_comp (x : G.Fact) :
    g.judgment (f.judgment x) = (f.comp g).judgment x := by
  unfold judgment
  rw [g.forms.judgment_instantiate,ContextualBaseChange.composite]
  exact substitute (C := K.frame) (f.forms.frame_comp g.forms G.frame)
    (DerivedSigMor.transfer_heq (f.objectMap.declaration_comp g.objectMap G.frame.arity)
      (Assignment.compose g.assign (g.forms.assignment f.assign))) (f.forms.judgment_comp g.forms x)

end Interpretation

instance : Category.{0} ContextualPresentation where
  Hom := Interpretation
  id := Interpretation.ident
  comp := Interpretation.comp
  id_comp := Interpretation.ident_comp
  comp_id := Interpretation.comp_ident
  assoc := Interpretation.comp_assoc

#print axioms Interpretation.comp_assoc
#print axioms Interpretation.judgment_comp

end ContextualPresentation
end Mettapedia.GSLT.Compilation.Correctness
