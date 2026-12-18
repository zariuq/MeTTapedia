module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofFragments

/-!
# Maps between filtered families of typed proof fragments

An ind-morphism is exactly a function on the original occurrences
realized on each finite selection by a common interpretation of
operators, sorts and rule positions. The interpretation may vary from
one selection to the next. Neither injectivity nor a fixed common
vocabulary is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Display

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

noncomputable section

open scoped Classical

variable {A B C : Family} (D : Display A) (E : Display B) (F : Display C)

def act (f : D.diagram.value ⟶ E.diagram.value) (p : A.Original) : B.Original :=
  E.occurrences.symm (Table.events.carry f (D.issue p))

theorem act_issued (f : D.diagram.value ⟶ E.diagram.value) (p : A.Original) :
    E.issue (D.act E f p) = Table.events.carry f (D.issue p) :=
  E.occurrences.apply_symm_apply _

theorem act_id : D.act D (𝟙 D.diagram.value) = id := by
  funext p
  apply D.issue_bijective.injective
  rw [D.act_issued,Table.events.carry_id]
  rfl

theorem act_comp (f : D.diagram.value ⟶ E.diagram.value)
    (g : E.diagram.value ⟶ F.diagram.value) :
    D.act F (f ≫ g) = E.act F g ∘ D.act E f := by
  funext p
  apply F.issue_bijective.injective
  rw [Function.comp_apply,D.act_issued,E.act_issued,D.act_issued,Table.events.carry_comp]

theorem act_injective : Function.Injective (D.act E) := by
  intro f g same
  apply Table.carry_injective
  funext p
  obtain ⟨i,rfl⟩ := D.issue_bijective.surjective p
  rw [← D.act_issued,← D.act_issued,same]

theorem act_family (f : Compatible A B) : D.act E (D.family E f).hom = f.val := by
  funext p
  apply E.issue_bijective.injective
  rw [D.act_issued,D.transfer]

theorem act_at {f : D.diagram.value ⟶ E.diagram.value}
    {s : Index A} {t : Index B} {a : D.table s ⟶ E.table t}
    (used : IndDiagram.Represents f s t a) (p : (D.table s).family.Original) :
    D.act E f (D.name s p) = E.name t (a.hom.pick p) := by
  apply E.issue_bijective.injective
  rw [D.act_issued,D.issue_name,E.issue_name]
  exact Table.events.carry_at used ((D.table s).family.issued p)

theorem uniform (f : D.diagram.value ⟶ E.diagram.value) (s : Index A) :
    UniformOn (D.act E f) s := by
  obtain ⟨t,a,used⟩ := IndDiagram.exists_rep f s
  obtain ⟨m,acts⟩ := a.hom.valid
  refine ⟨m,fun p present => ?_⟩
  let i := D.position s p present
  have mapped : m.carries (A.entry (D.name s i).val)
      (B.entry (E.name t (a.hom.pick i)).val) := acts i
  rw [← D.act_at E used i,D.at_name] at mapped
  exact mapped

def maps : (D.diagram.value ⟶ E.diagram.value) ≃ Compatible A B where
  toFun f := ⟨D.act E f,D.uniform E f⟩
  invFun p := (D.family E p).hom
  left_inv _ := D.act_injective E (D.act_family E _)
  right_inv p := Subtype.ext (D.act_family E p)

theorem represents_iff (pick : A.Original → B.Original) :
    (∃! f : D.diagram.value ⟶ E.diagram.value, D.act E f = pick) ↔
      ∀ s, UniformOn pick s := by
  constructor
  · rintro ⟨f,rfl,_⟩
    exact D.uniform E f
  · intro valid
    exact ⟨_,D.act_family E ⟨pick,valid⟩,
      fun _ h => D.act_injective E (h.trans (D.act_family E ⟨pick,valid⟩).symm)⟩

theorem global_iff (f : D.diagram.value ⟶ E.diagram.value) :
    (∃! g : A ⟶ B, (D.legs E g).hom = f) ↔ ∃ m, Acts m (D.act E f) := by
  constructor
  · rintro ⟨g,rfl,_⟩
    rw [legs,D.act_family]
    exact g.valid
  · intro valid
    let g : A ⟶ B := ⟨D.act E f,valid⟩
    have same : (D.legs E g).hom = f := D.act_injective E (D.act_family E (restrict g))
    exact ⟨g,same,fun h eq => D.faithful E h g (eq.trans same.symm)⟩

theorem finite_source [Finite A.Original] (f : D.diagram.value ⟶ E.diagram.value) :
    ∃! g : A ⟶ B, (D.legs E g).hom = f := by
  let _ := Fintype.ofFinite A.Original
  obtain ⟨m,law⟩ := D.uniform E f Finset.univ
  exact (D.global_iff E f).mpr ⟨m,fun p => law p (Finset.mem_univ _)⟩

/-- All occurrences over a fixed finite set of possible interpretations
can be carried by a single one if every finite batch can. -/
theorem finite_choices (f : D.diagram.value ⟶ E.diagram.value)
    (menu : Finset Interpretation)
    (each : ∀ s : Index A, ∃ m ∈ menu, ∀ p ∈ s,
      m.carries (A.entry p.val) (B.entry (D.act E f p).val)) :
    ∃ m ∈ menu, Acts m (D.act E f) := by
  by_contra no
  have bad (m : {x // x ∈ menu}) : ∃ p : A.Original,
      ¬ m.val.carries (A.entry p.val) (B.entry (D.act E f p).val) :=
    Classical.not_forall.mp (fun h => no ⟨m.val,m.property,h⟩)
  choose counter refutes using bad
  obtain ⟨m,member,h⟩ := each (menu.attach.image counter)
  let choice : {x // x ∈ menu} := ⟨m,member⟩
  exact refutes choice (h (counter choice)
    (Finset.mem_image_of_mem counter (Finset.mem_attach menu choice)))

#print axioms act_id
#print axioms act_comp
#print axioms maps
#print axioms represents_iff
#print axioms global_iff
#print axioms finite_source
#print axioms finite_choices

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Display
