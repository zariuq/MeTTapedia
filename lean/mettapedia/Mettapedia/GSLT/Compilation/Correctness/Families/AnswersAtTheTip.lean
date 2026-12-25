module

public import Mettapedia.GSLT.Compilation.Correctness.Families.FixedQuestions

/-!
# The colimit of a finite cone is read at its tip

A written finite cone places every question at its tip, and every stage has a
leg to the tip. So the filtered colimit adds only the endomorphisms of the tip.
A batch holds in the colimit exactly when each question, moved by some
endomorphism of the tip, is answered by the program at the tip
(`Problem.colimit_at_tip`). If the tip has no arrow to itself but the empty path,
the colimit says what this one program says (`Problem.colimit_is_one_program`).
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Problem

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open PresentedRoutes IndCompiler IndCompiler.Contextual

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {q : Inquiry}
  (p : Problem r lookup q)

theorem colimit_at_tip {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat} (yes : p.verified k) :
    let d := p.plan.square
    let P := d.shape.index
    let free := d.shape.graph.free
    let s := p.diagram.positiveFamily (p.accepted ok).1 (p.images yes)
    let F := (P.diagram free (d.supported p.diagram.source.cone) (s.stages free) (s.respects free)).F
    (∀ i : Fin qs.length, (InferenceTheory.ambient F).Holds
      (InferenceTheory.inject F (P.project.obj p.site.val) (qs.get i).val)) ↔
    ∀ i : Fin qs.length, ∃ u : p.site.val ⟶ p.site.val,
      Positive.Family.answers (p.diagram.stage p.site.val)
        ((p.diagram.path u).claim (qs.get i).val) := by
  intro d P free s F
  refine forall_congr' fun i => ?_
  refine (InferenceTheory.holds_iff F (i := P.project.obj p.site.val) (qs.get i).val).trans ?_
  constructor
  · rintro ⟨⟨j⟩,f,h⟩
    obtain ⟨g,rfl⟩ := P.project.map_surjective (X := p.site.val) (Y := j) f
    obtain ⟨leg,_⟩ := d.certified p.diagram.source.cone
    have here : Positive.Family.answers (p.diagram.stage j)
        ((p.diagram.path g).claim (qs.get i).val) :=
      (Positive.statements_iff _ _).mp h
    obtain ⟨back⟩ : Nonempty (j ⟶ p.site.val) := ⟨leg j (d.shape.member j)⟩
    have there : Positive.Family.answers (p.diagram.stage p.site.val)
        ((p.diagram.path back).claim ((p.diagram.path g).claim (qs.get i).val)) :=
      s.carry free back _ here
    exact ⟨g ≫ back,(p.diagram.path_comp g back _).symm ▸ there⟩
  · rintro ⟨u,h⟩
    exact ⟨P.project.obj p.site.val,P.project.map u,(Positive.statements_iff _ _).mpr h⟩

/-- When the tip has no arrow to itself except the empty path, the
colimit says what one program says. -/
theorem colimit_is_one_program {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat}
    (yes : p.verified k) (still : ∀ u : p.site.val ⟶ p.site.val, u = 𝟙 _) :
    let d := p.plan.square
    let P := d.shape.index
    let free := d.shape.graph.free
    let s := p.diagram.positiveFamily (p.accepted ok).1 (p.images yes)
    let F := (P.diagram free (d.supported p.diagram.source.cone) (s.stages free) (s.respects free)).F
    (∀ i : Fin qs.length, (InferenceTheory.ambient F).Holds
      (InferenceTheory.inject F (P.project.obj p.site.val) (qs.get i).val)) ↔
    ∀ i : Fin qs.length, Program.Reads (.any (p.diagram.stage p.site.val)) (qs.get i).val := by
  intro d P free s F
  refine (colimit_at_tip p ok yes).trans (forall_congr' fun i => ?_)
  have same : (p.diagram.path (𝟙 p.site.val)).claim (qs.get i).val = (qs.get i).val :=
    Subtype.ext (p.diagram.unit _ _)
  constructor
  · rintro ⟨u,h⟩
    rw [still u,same] at h
    exact h.2
  · intro h
    exact ⟨𝟙 _,by rw [same]; exact ⟨(qs.get i).property,h⟩⟩

end Mettapedia.GSLT.FamilyInterpretation.Problem
