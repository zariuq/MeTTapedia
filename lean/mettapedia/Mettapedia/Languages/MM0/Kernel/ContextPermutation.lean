module

public import Mettapedia.Languages.MM0.Kernel.SubstitutionStability
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Permuting variable positions in a fixed MM0 context

An automorphism must respect sorts and declared dependencies. It acts on
all occurrences, including bound argument slots. The admissible substitution
theorems transport both derivations and actual proof witnesses. In particular
one can swap independent temporary variables without renaming any hypothesis
that uses only the preceding context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Kernel

open Preterm

/-- An automorphism of the context as a family of typed positions with
a dependency relation. List positions outside the context are irrelevant. -/
structure ContextPermutation (c : Context) (π : Equiv.Perm Nat) : Prop where
  binder : ∀ i, c[π i]? = c[i]?
  deps : ∀ s ds, Binder.regular s ds ∈ c → ∀ i, π i ∈ ds ↔ i ∈ ds

namespace ContextPermutation

variable {c : Context} {π : Equiv.Perm Nat} {sig : TermSignature}
  {defs : Definition.Signature} {thms : TheoremSignature}
  {hs : List Preterm} {e : Preterm}

theorem symm (p : ContextPermutation c π) : ContextPermutation c π.symm where
  binder i := by simpa using (p.binder (π.symm i)).symm
  deps s ds h i := by simpa using (p.deps s ds h (π.symm i)).symm

/-- Equal-sort bound slots can be exchanged if each regular variable
depends on both slots or on neither of them. -/
theorem swap {i j s : Nat} (hi : c[i]? = some (.bound s)) (hj : c[j]? = some (.bound s))
    (h : ∀ t ds, Binder.regular t ds ∈ c → (i ∈ ds ↔ j ∈ ds)) :
    ContextPermutation c (Equiv.swap i j) where
  binder k := by
    by_cases hki : k = i
    · simp [hki, hi, hj]
    by_cases hkj : k = j
    · simp [hkj, hi, hj]
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  deps t ds mem k := by
    by_cases hki : k = i
    · simpa [hki] using (h t ds mem).symm
    by_cases hkj : k = j
    · simpa [hkj] using h t ds mem
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

def act (π : Equiv.Perm Nat) : Preterm → Preterm
  | .var i => .var (π i)
  | .term t => .term t
  | .app f a => .app (act π f) (act π a)

theorem undo (π : Equiv.Perm Nat) (a : Preterm) : act π.symm (act π a) = a := by
  induction a <;> simp [act, *]

theorem below (p : ContextPermutation c π) (h : VarsBelow c.length e) :
    VarsBelow c.length (act π e) := by
  induction e with
  | var i =>
      change π i < c.length
      exact List.getElem?_eq_some_iff.mp
        ((p.binder i).trans (List.getElem?_eq_getElem (show i < c.length from h))) |>.choose
  | term => trivial
  | app _ _ ih ik => exact ⟨ih h.1, ik h.2⟩

/-- Supply the image of each variable to the kernel substitution API. -/
def images (c : Context) (π : Equiv.Perm Nat) :=
  (List.range c.length).map (fun i => Preterm.var (π i))

theorem lookup (c : Context) (π : Equiv.Perm Nat) (i : Nat) :
    (images c π)[i]? = if i < c.length then some (.var (π i)) else none := by
  split
  · rename_i h
    simp [images, List.getElem?_eq_getElem (by simpa using h :
      i < (List.range c.length).length)]
  · rename_i h
    exact List.getElem?_eq_none (by simpa [images] using Nat.le_of_not_gt h)

/-- A permutation supported on the original positions still acts after
allocating any number of bound variables. -/
theorem append_dummies (p : ContextPermutation c π)
    (fix : ∀ i, c.length ≤ i → π i = i) (ds : List Nat) :
    ContextPermutation (c ++ ds.map Binder.bound) π where
  binder i := by
    by_cases h : i < c.length
    · have h' : π i < c.length :=
        p.below (e := .var i) h
      rw [List.getElem?_append_left h', List.getElem?_append_left h, p.binder]
    · rw [fix i (Nat.le_of_not_gt h)]
  deps t deps mem i := by
    rcases List.mem_append.mp mem with hm | hm
    · exact p.deps t deps hm i
    · simp at hm

/-- A swap need not preserve admissibility even at two positions of the
same sort. The regular variable here depends on position zero only. -/
theorem one_sided_dependency :
    ¬ ContextPermutation [.bound 0, .bound 0, .regular 0 {0}] (Equiv.swap 0 1) := by
  intro p
  have d := p.deps 0 {0} (by simp) 0
  simp at d

theorem admissible (p : ContextPermutation c π) :
    Substitution.Admissible sig c c (images c π) := by
  constructor
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [images], fun i _ hi => ?_⟩
    simp only [images, List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have at_i := (p.binder i).trans (List.getElem?_eq_getElem hi)
    cases hb : c[i] with
    | bound => exact .bound (hb ▸ at_i)
    | regular =>
        exact .regular (by simpa [Binder.sort] using
          (HasType.var (signature := sig) (hb ▸ at_i)))
  · rintro ⟨⟨b, a⟩, i⟩ m s x eq ⟨⟨d, t⟩, j⟩ n indep occurs
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    simp only [Substitution.entries, List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some,
      lookup] at m n
    obtain ⟨_, hx⟩ := m
    obtain ⟨hd, ht⟩ := n
    split at hx <;> simp only [Option.some.injEq, Preterm.var.injEq, reduceCtorEq] at hx
    subst x
    split at ht <;> simp only [Option.some.injEq, reduceCtorEq] at ht
    subst t
    have dep := (Binder.dependsOn_iff_hasVar ((p.binder j).trans hd)).mpr occurs
    apply indep
    cases d with
    | bound => exact π.injective dep
    | regular s ds => exact (p.deps s ds (List.mem_of_getElem? hd) i).mp dep

/-- A swap beyond the variables of a term leaves every occurrence intact. -/
theorem act_fixed {n : Nat} (fix : ∀ i, i < n → π i = i) (h : VarsBelow n e) :
    act π e = e := by
  induction e with
  | var i => exact congrArg Preterm.var (fix i h)
  | term => rfl
  | app _ _ ih ik => exact congrArg₂ Preterm.app (ih h.1) (ik h.2)

theorem substitutes (π : Equiv.Perm Nat) (h : VarsBelow c.length e) :
    Substitutes (Substitution.ofList (images c π)) e (act π e) := by
  induction e with
  | var i => exact .var (by simp [Substitution.ofList, lookup, act, show i < c.length from h])
  | term => exact .term _
  | app _ _ ih ik => exact .app (ih h.1) (ik h.2)

theorem hypotheses (π : Equiv.Perm Nat) (h : ∀ a ∈ hs, VarsBelow c.length a) :
    List.Forall₂ (Substitutes (Substitution.ofList (images c π))) hs (hs.map (act π)) := by
  induction hs with
  | nil => exact .nil
  | cons a hs ih =>
      exact .cons (substitutes π (h a List.mem_cons_self))
        (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem derives_iff (p : ContextPermutation c π)
    (hh : ∀ a ∈ hs, VarsBelow c.length a) (he : VarsBelow c.length e) :
    Derives sig defs thms c (hs.map (act π)) (act π e) ↔ Derives sig defs thms c hs e := by
  refine ⟨fun d => ?_, fun d =>
    p.admissible.derives (hypotheses π hh) d (substitutes π he)⟩
  have hh' : ∀ a ∈ hs.map (act π), VarsBelow c.length a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact p.below (hh x hx)
  have d' := p.symm.admissible.derives (hypotheses π.symm hh') d
    (substitutes π.symm (p.below he))
  simpa [List.map_map, Function.comp_def, undo] using d'

/-- Change bound positions while keeping every hypothesis whose variables
are confined to a fixed prefix. -/
theorem derives_fixed_hypotheses (p : ContextPermutation c π)
    {n : Nat} (len : n ≤ c.length) (fix : ∀ i, i < n → π i = i)
    (hh : ∀ a ∈ hs, VarsBelow n a) (he : VarsBelow c.length e) :
    Derives sig defs thms c hs (act π e) ↔ Derives sig defs thms c hs e := by
  have same : hs.map (act π) = hs :=
    (List.map_congr_left (g := id) (fun a ha => act_fixed fix (hh a ha))).trans (List.map_id _)
  have hh' : ∀ a ∈ hs, VarsBelow c.length a := by
    intro a ha
    rw [varsBelow_iff_occurs]
    exact fun i hi => Nat.lt_of_lt_of_le ((varsBelow_iff_occurs _ _).mp (hh a ha) i hi) len
  simpa only [same] using (p.derives_iff (sig := sig) (defs := defs) (thms := thms) hh' he)

/-- The witness itself can be moved by the existing substitution operation. -/
theorem checks (p : ContextPermutation c π)
    (hh : ∀ a ∈ hs, VarsBelow c.length a) (he : VarsBelow c.length e)
    {w : ProofWitness} (hw : ProofWitness.Checks sig defs thms c hs w e) :
    ProofWitness.Checks sig defs thms c (hs.map (act π))
      (Contextual.moveProof (images c π) w) (act π e) :=
  p.admissible.checks (hypotheses π hh) hw (substitutes π he)

end ContextPermutation

end Mettapedia.Languages.MM0.Kernel
