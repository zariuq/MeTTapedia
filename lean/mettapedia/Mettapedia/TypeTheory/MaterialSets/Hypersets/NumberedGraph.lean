module

public import Mettapedia.TypeTheory.MaterialSets.Hypersets.Streams

/-!
# Numbered tables in the hyperset model

A table is an actual functional graph. Its values need not be well-founded.
The lemmas do not depend on which graph presentations name the pairs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.MaterialSets.Hypersets.NumberedGraph

open HSet

universe u

variable (p : HSet.Presentation.{u}) (f : ℕ → HSet.{u})

/-- Index by the finite von Neumann ordinals. -/
def table : HSet.{u} :=
  HSet.range fun i : ULift.{u} ℕ => p.graph (kpair (numeralLabel i.down) (f i.down))

theorem mem {y : HSet.{u}} :
    y ∈ table p f ↔ ∃ i, kpair (numeralLabel i) (f i) = y := by
  rw [table,mem_range]
  simp only [p.mk_graph]
  exact ⟨fun ⟨i,h⟩ => ⟨i.down,h⟩,fun ⟨i,h⟩ => ⟨⟨i⟩,h⟩⟩

theorem lookup (i : ℕ) {y : HSet.{u}} :
    kpair (numeralLabel i) y ∈ table p f ↔ f i = y := by
  simp only [mem, kpair_inj, numeralLabel_injective.eq_iff, exists_eq_left]

theorem same {q : HSet.Presentation.{u}} {g : ℕ → HSet.{u}} :
    table p f = table q g ↔ f = g := by
  constructor
  · intro e
    ext1 i
    apply (lookup p f i).mp
    rw [e,lookup]
  rintro rfl
  exact HSet.ext fun _ => by rw [mem,mem]

theorem well_founded : (table p f).WF ↔ ∀ i, (f i).WF := by
  constructor
  · intro wf i
    have pair := wf.mem ((lookup p f i).mpr rfl)
    simpa only [snd_kpair] using pair.snd
  intro h
  apply wf_of_forall_mem
  intro y belongs
  obtain ⟨i,rfl⟩ := (mem p f).mp belongs
  exact (wf_ofZFSet _).kpair (h i)

theorem material : (∃ x : ZFSet.{u}, ofZFSet x = table p f) ↔ ∀ i, (f i).WF := by
  rw [← well_founded p]
  constructor
  · rintro ⟨x,eq⟩
    rw [← eq]
    exact wf_ofZFSet x
  exact fun h => ⟨_,ofZFSet_toZFSet_of_wf h⟩

/-- Even two well-founded values are indistinguishable as unlabelled
ranges under a swap. The tables are different. -/
theorem forget_names :
    ∃ f g : ℕ → HSet.{u}, Set.range f = Set.range g ∧
      (table p f).WF ∧ (table p g).WF ∧ table p f ≠ table p g := by
  let e := Equiv.swap (0:ℕ) 1
  refine ⟨numeralLabel,numeralLabel ∘ e,?_,?_,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e.symm i,congrArg numeralLabel (e.apply_symm_apply i)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e i,rfl⟩
  · exact (well_founded ..).mpr fun _ => wf_ofZFSet _
  · apply (well_founded ..).mpr
    intro i
    change (numeralLabel.{u} (e i)).WF
    exact wf_ofZFSet _
  rw [Ne,same]
  intro eq
  have bad := numeralLabel_injective (congrFun eq 0)
  simp [e] at bad

theorem loop_at_zero :
    ¬ (table p (fun n => if n = 0 then quineAtom else numeralLabel n)).WF :=
  fun hw => not_wf_quineAtom.{u} (by simpa using (well_founded ..).mp hw 0)

end Mettapedia.TypeTheory.MaterialSets.Hypersets.NumberedGraph
