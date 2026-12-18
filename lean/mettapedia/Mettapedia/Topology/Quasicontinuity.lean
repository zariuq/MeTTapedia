module

public import Mathlib.Topology.Separation.Regular

/-!
# Quasicontinuity and the joint observation of one argument

The local open-patch definition of quasicontinuity has an observation
reading (compare Cazacu and Lawson, Lemma 2.2):
the graph over any dense sample is dense in the graph over the
whole domain. On a second countable space, countable samples suffice.

For a regular target, the maps which can be paired with every
quasicontinuous Boolean test of the same input without losing
quasicontinuity are precisely the continuous maps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Topology.Quasicontinuity

open Set TopologicalSpace

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Every input neighbourhood and output neighbourhood around a graph
point contain a nonempty open patch mapped inside the output test.
The patch need not contain the given input. -/
def Quasicontinuous (f : X → Y) : Prop :=
  ∀ x, ∀ U : Set X, IsOpen U → x ∈ U →
    ∀ V : Set Y, IsOpen V → f x ∈ V → (interior (U ∩ f ⁻¹' V)).Nonempty

/-- A sample misses no possible conjunction of an open condition on
the input and an open condition on the reply. -/
def captures (f : X → Y) (D : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ V : Set Y, IsOpen V →
    (U ∩ f ⁻¹' V).Nonempty → (D ∩ (U ∩ f ⁻¹' V)).Nonempty

variable {f : X → Y} {g : X → Z}

theorem Quasicontinuous.sample (hf : Quasicontinuous f) {D : Set X} (hd : Dense D) :
    captures f D := by
  rintro U hu V hv ⟨x,hx,hit⟩
  obtain ⟨y,mem,good⟩ := hd.exists_mem_open isOpen_interior (hf x U hu hx V hv hit)
  exact ⟨y,mem,interior_subset good⟩

theorem all_samples :
    (∀ D : Set X, Dense D → captures f D) ↔ Quasicontinuous f := by
  refine ⟨?_,fun h _ => h.sample⟩
  intro all x U hu hx V hv hit
  by_contra empty
  have dense := interior_eq_empty_iff_dense_compl.mp (not_nonempty_iff_eq_empty.mp empty)
  obtain ⟨_,no,yes⟩ := all _ dense U hu V hv ⟨x,hx,hit⟩
  exact no yes

theorem countable_samples [SecondCountableTopology X] :
    (∀ D : Set X, D.Countable → Dense D → captures f D) ↔ Quasicontinuous f := by
  refine ⟨?_,fun h _ _ => h.sample⟩
  intro all
  apply all_samples.mp
  intro D hd U hu V hv h
  obtain ⟨T,small,part,full⟩ := exists_countable_dense_subset D
  have dense : Dense T := Dense.of_closure (hd.mono full)
  obtain ⟨x,xt,ok⟩ := all _ small dense U hu V hv h
  exact ⟨x,part xt,ok⟩

theorem graph_iff {D : Set X} :
    captures f D ↔ ∀ x, (x,f x) ∈ closure ((fun t => (t,f t)) '' D) := by
  constructor
  · intro test x
    apply mem_closure_iff.mpr
    intro W hw mem
    obtain ⟨U,V,hu,hv,hx,hfx,sub⟩ := isOpen_prod_iff.mp hw x (f x) mem
    obtain ⟨t,td,inU,inV⟩ := test U hu V hv ⟨x,hx,hfx⟩
    exact ⟨(t,f t),sub ⟨inU,inV⟩,t,td,rfl⟩
  rintro graph U hu V hv ⟨x,hx,hfx⟩
  obtain ⟨_,ok,t,td,rfl⟩ := mem_closure_iff.mp (graph x) _ (hu.prod hv) ⟨hx,hfx⟩
  exact ⟨t,td,ok⟩

theorem continuous (hf : Continuous f) : Quasicontinuous f := by
  intro x U hu hx V hv hit
  rw [(hu.inter (hv.preimage hf)).interior_eq]
  exact ⟨x,hx,hit⟩

theorem pair_left (hf : Continuous f) (hg : Quasicontinuous g) :
    Quasicontinuous (fun x => (f x,g x)) := by
  intro x U hu hx W hw hit
  obtain ⟨V,Z',hv,hz,hfx,hgx,sub⟩ := isOpen_prod_iff.mp hw (f x) (g x) hit
  apply Set.Nonempty.mono _ (hg x _ (hu.inter (hv.preimage hf)) ⟨hx,hfx⟩ Z' hz hgx)
  exact interior_mono fun t h => ⟨h.1.1,sub ⟨h.1.2,h.2⟩⟩

theorem postcompose {k : Y → Z} (hf : Quasicontinuous f) (hk : Continuous k) :
    Quasicontinuous (fun x => k (f x)) :=
  fun x U hu hx _ hv hit => hf x U hu hx _ (hv.preimage hk) hit

open scoped Classical in
/-- The Boolean test for the closure of an open set. -/
noncomputable def boundaryTest (A : Set X) (x : X) := decide (x ∈ closure A)

theorem boundaryTest_iff {A : Set X} {x : X} :
    boundaryTest A x = true ↔ x ∈ closure A := by simp [boundaryTest]

theorem boundary_quasi {A : Set X} (ha : IsOpen A) : Quasicontinuous (boundaryTest A) := by
  intro x U hu hx V _ hv
  by_cases atX : x ∈ closure A
  · rw [boundaryTest_iff.mpr atX] at hv
    have sub : A ⊆ boundaryTest A ⁻¹' V := fun y hy => by
      change boundaryTest A y ∈ V
      rwa [boundaryTest_iff.mpr (subset_closure hy)]
    exact (mem_closure_iff.mp atX U hu hx).mono
      (interior_maximal (inter_subset_inter_right U sub) (hu.inter ha))
  · have off (y : X) (h : y ∉ closure A) : boundaryTest A y = false :=
      Bool.eq_false_iff.mpr (fun bad => h (boundaryTest_iff.mp bad))
    have sub : (closure A)ᶜ ⊆ boundaryTest A ⁻¹' V := fun y hy => by
      change boundaryTest A y ∈ V
      rwa [off _ hy,← off _ atX]
    exact ⟨x,interior_maximal (inter_subset_inter_right U sub)
      (hu.inter isClosed_closure.isOpen_compl) ⟨hx,atX⟩⟩

/-- A single Boolean partner is enough to detect loss of continuity.
If a value can approach an open test from outside, take the boundary
test of the open patches separated from a smaller target neighbourhood.
A joint open patch cannot both meet and avoid those patches. -/
theorem pairs_iff [RegularSpace Y] :
    (∀ g : X → Bool, Quasicontinuous g → Quasicontinuous (fun x => (f x,g x))) ↔
      Continuous f := by
  refine ⟨?_,fun hf _ hg => pair_left hf hg⟩
  intro joint
  have hf : Quasicontinuous f :=
    postcompose (f := fun x => (f x,false)) (k := Prod.fst) (joint (fun _ => false) (continuous continuous_const)) continuous_fst
  rw [continuous_def]
  intro V hv
  rw [← interior_eq_iff_isOpen]
  apply Set.Subset.antisymm interior_subset
  intro x hit
  obtain ⟨W,hw,inside,small⟩ :=
    (isCompact_singleton (x := f x)).exists_isOpen_closure_subset
      (hv.mem_nhdsSet.mpr (singleton_subset_iff.mpr hit))
  let A := interior (f ⁻¹' (closure W)ᶜ)
  have not_limit : x ∉ closure A := by
    intro lim
    have possible : (f x,boundaryTest A x) ∈ W ×ˢ ({true} : Set Bool) :=
      ⟨inside (mem_singleton _),boundaryTest_iff.mpr lim⟩
    let P := (fun t => (f t,boundaryTest A t)) ⁻¹' (W ×ˢ ({true} : Set Bool))
    obtain ⟨y,hy⟩ := joint _ (boundary_quasi (A := A) isOpen_interior) x
      univ isOpen_univ (mem_univ _) _ (hw.prod (isOpen_discrete _)) possible
    have py : y ∈ interior P := interior_mono inter_subset_right hy
    have yes : boundaryTest A y = true := (interior_subset py).2
    obtain ⟨z,hz,other⟩ := mem_closure_iff.mp (boundaryTest_iff.mp yes) _
      isOpen_interior py
    have no : f z ∉ closure W := interior_subset other
    exact no (subset_closure (interior_subset hz).1)
  have near : (closure A)ᶜ ⊆ f ⁻¹' V := by
    intro y out
    apply small
    by_contra no
    obtain ⟨z,hz⟩ := hf y _ isClosed_closure.isOpen_compl out _
      isClosed_closure.isOpen_compl no
    have apart : z ∉ closure A := (interior_subset hz).1
    exact apart (subset_closure (interior_mono inter_subset_right hz))
  exact interior_maximal near isClosed_closure.isOpen_compl not_limit

/-- Across all countable dense enumerations, a guarantee about every
individually adequate Boolean partner is equivalent to continuity. -/
theorem every_partner [SecondCountableTopology X] [RegularSpace Y] :
    (∀ g : X → Bool, (∀ D : Set X, D.Countable → Dense D → captures g D) →
      ∀ D : Set X, D.Countable → Dense D → captures (fun x => (f x,g x)) D) ↔
      Continuous f := by
  simp only [countable_samples,pairs_iff]

theorem constant (y : Y) : Quasicontinuous (fun _ : X => y) :=
  continuous continuous_const

theorem bad_singleton {x : X} (notOpen : ¬ IsOpen ({x} : Set X)) :
    ¬ Quasicontinuous (fun y => @decide (y = x) (Classical.propDecidable _)) := by
  classical
  intro h
  have dense : Dense ({x} : Set X)ᶜ := dense_compl_singleton_iff_not_open.mpr notOpen
  obtain ⟨z,other,_,yes⟩ := h.sample dense univ isOpen_univ {true} (isOpen_discrete _)
    ⟨x,mem_univ _,decide_eq_true rfl⟩
  exact other (of_decide_eq_true yes)

open scoped Classical in
/-- Mark a subset of a given sample. Off the sample extend the
mark to all its limit points. No extra sample point is marked. -/
noncomputable def mark (D A : Set X) (x : X) :=
  decide (x ∈ A ∨ (x ∉ D ∧ x ∈ closure A))

theorem mark_iff {D A : Set X} {x : X} :
    mark D A x = true ↔ x ∈ A ∨ (x ∉ D ∧ x ∈ closure A) := by simp [mark]

theorem mark_captured {D A : Set X} (hd : Dense D) (sub : A ⊆ D) :
    captures (mark D A) D := by
  rintro U hu V _ ⟨x,hx,hit⟩
  by_cases seen : x ∈ D
  · exact ⟨x,seen,hx,hit⟩
  change mark D A x ∈ V at hit
  by_cases limit : x ∈ closure A
  · obtain ⟨y,inU,yes⟩ := mem_closure_iff.mp limit U hu hx
    refine ⟨y,sub yes,inU,?_⟩
    change mark D A y ∈ V
    rwa [mark_iff.mpr (.inl yes),← mark_iff.mpr (.inr ⟨seen,limit⟩)]
  have no (z : X) (hz : z ∉ closure A) : mark D A z = false := by
    rw [Bool.eq_false_iff,Ne,mark_iff]
    exact fun h => hz (h.elim (fun h => subset_closure h) And.right)
  obtain ⟨y,mem,iny,out⟩ :=
    hd.exists_mem_open (hu.inter isClosed_closure.isOpen_compl) ⟨x,hx,limit⟩
  exact ⟨y,mem,iny,show mark D A y ∈ V by rwa [no y out,← no x limit]⟩

theorem sample_pair {D : Set X} (hf : ∀ x ∉ D, ContinuousAt f x) (hg : captures g D) :
    captures (fun x => (f x,g x)) D := by
  rintro U hu W hw ⟨x,hx,hit⟩
  by_cases seen : x ∈ D
  · exact ⟨x,seen,hx,hit⟩
  obtain ⟨P,Q,hp,hq,fp,gq,small⟩ := isOpen_prod_iff.mp hw _ _ hit
  obtain ⟨V,inside,hv,xV⟩ :=
    mem_nhds_iff.mp ((hf x seen).preimage_mem_nhds (hp.mem_nhds fp))
  obtain ⟨z,mem,⟨zu,zv⟩,ok⟩ := hg _ (hu.inter hv) Q hq ⟨x,⟨hx,xV⟩,gq⟩
  exact ⟨z,mem,zu,small ⟨inside zv,ok⟩⟩

/-- If one enumeration is fixed, discontinuities at points already
sampled are harmless. At an omitted point they can all be detected. -/
theorem fixed_partner [RegularSpace Y] {D : Set X} (hd : Dense D) :
    (∀ g : X → Bool, captures g D → captures (fun x => (f x,g x)) D) ↔
      ∀ x ∉ D, ContinuousAt f x := by
  refine ⟨?_,fun h _ => sample_pair h⟩
  intro joint
  have hf : captures f D := by
    rintro U hu V hv ⟨x,hx,fx⟩
    obtain ⟨y,mem,yu,ok⟩ := joint _ ((constant false).sample hd)
      U hu _ (hv.prod isOpen_univ) ⟨x,hx,fx,mem_univ _⟩
    exact ⟨y,mem,yu,ok.1⟩
  intro x absent
  rw [continuousAt_def]
  intro V hv
  obtain ⟨W,hw,inside,small⟩ :=
    (isCompact_singleton (x := f x)).exists_isOpen_closure_subset (by rwa [nhdsSet_singleton])
  let A := D ∩ f ⁻¹' Wᶜ
  have limit : x ∉ closure A := by
    intro lim
    have marked : mark D A x = true := mark_iff.mpr (.inr ⟨absent,lim⟩)
    obtain ⟨t,mem,_,ok⟩ := joint _ (mark_captured (A := A) hd inter_subset_left) univ
      isOpen_univ _ (hw.prod (isOpen_discrete {true}))
      ⟨x,mem_univ _,inside (mem_singleton _),marked⟩
    have inA := (mark_iff.mp ok.2).resolve_right (fun p => p.1 mem)
    exact inA.2 ok.1
  refine mem_nhds_iff.mpr ⟨(closure A)ᶜ,?_,isClosed_closure.isOpen_compl,limit⟩
  intro y yn
  apply small
  by_contra outside
  obtain ⟨z,mem,out,notW⟩ := hf _ isClosed_closure.isOpen_compl _
    isClosed_closure.isOpen_compl ⟨y,yn,outside⟩
  exact out (subset_closure ⟨mem,fun h => notW (subset_closure h)⟩)

variable {I : Type*} {R : I → Type*} [∀ i, TopologicalSpace (R i)] [∀ i, RegularSpace (R i)]

/-- Points of discontinuity of at least one of the proposed reports. -/
def exceptions (report : (i : I) → X → R i) : Set X :=
  {x | ∃ i, ¬ ContinuousAt (report i) x}

theorem family_iff (report : (i : I) → X → R i) {D : Set X} (hd : Dense D) :
    (∀ i, ∀ g : X → Bool, captures g D → captures (fun x => (report i x,g x)) D) ↔
      exceptions report ⊆ D := by
  simp only [fixed_partner hd]
  refine ⟨?_,?_⟩
  · rintro h x ⟨i,no⟩
    exact of_not_not fun out => no (h i x out)
  exact fun h i x out => of_not_not fun no => out (h ⟨i,no⟩)

/-- Exact size obstruction to a single countable sample. The index
set of reports need not itself be countable. -/
theorem countable_family [SeparableSpace X] (report : (i : I) → X → R i) :
    (∃ D : Set X, D.Countable ∧ Dense D ∧
      ∀ i, ∀ g : X → Bool, captures g D → captures (fun x => (report i x,g x)) D) ↔
    (exceptions report).Countable := by
  constructor
  · rintro ⟨D,few,dense,all⟩
    exact few.mono ((family_iff _ dense).mp all)
  intro h
  obtain ⟨D,few,dense⟩ := exists_countable_dense X
  have full : Dense (D ∪ exceptions report) := dense.mono subset_union_left
  exact ⟨_,few.union h,full,(family_iff _ full).mpr subset_union_right⟩

end Mettapedia.Topology.Quasicontinuity
