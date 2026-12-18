module

public import Mettapedia.Languages.Lean.KernelModule.Read
public import Mathlib.Logic.Equiv.Fintype

/-!
# Reading a comparison in two environments

A finite number of lookups determines the reading of a local context,
two endpoints and a result type. A permutation of a receiving host's
indices can arrange agreement on every name they use, preserving
its own declarations and equations. The receiver separately checks
the proof in that environment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec

namespace Host

/-- A finite family of names can have the same codes in both readings
precisely when each requested name is present in the receiver. The empty
code remains reserved for the anonymous name. -/
theorem align_iff (h j : Host) {used : Set (List Bool)} (finite : used.Finite) :
    (∃ σ : Equiv.Perm (List Bool), σ [] = [] ∧ ∀ i ∈ used, j.name (σ i) = h.name i) ↔
      ∀ i ∈ used, ∃ d, j.name d = h.name i := by
  classical
  constructor
  · rintro ⟨σ, _, same⟩ i hi
    exact ⟨σ i, same i hi⟩
  intro present
  let S := insert ([] : List Bool) used
  have : Finite S := (finite.insert _).to_subtype
  have choice : ∀ i : S, ∃ d, j.name d = h.name i.val := by
    rintro ⟨i, hi⟩
    rcases Set.mem_insert_iff.mp hi with rfl | actual
    · exact ⟨[], j.name_nil.trans h.name_nil.symm⟩
    exact present i actual
  choose send means using choice
  have one : Function.Injective send := by
    intro a b same
    apply Subtype.ext
    apply h.name_inj
    rw [← means a, ← means b, same]
  obtain ⟨σ, agree⟩ := Equiv.Perm.exists_extending_pair
    (fun x : S => x.val) send Subtype.val_injective one
  have atCode (i : List Bool) (hi : i ∈ S) : j.name (σ i) = h.name i :=
    (congrArg j.name (agree ⟨i, hi⟩)).trans (means ⟨i, hi⟩)
  refine ⟨σ, j.name_inj ?_, fun i hi => atCode i (Set.mem_insert_of_mem _ hi)⟩
  exact (atCode [] (Set.mem_insert _ _)).trans (h.name_nil.trans j.name_nil.symm)

/-- Read the same dictionary at new indices. -/
def relabel (j : Host) (σ : Equiv.Perm (List Bool)) (fixed : σ [] = []) : Host :=
  { j with
    name := j.name ∘ σ
    name_inj := j.name_inj.comp σ.injective
    name_nil := by simp [fixed, j.name_nil] }

/-- Align all occurrences in one reading, including repeated names. -/
theorem ordered_names_iff (h j : Host) {vs : KVal} {indices : List (List Bool)}
    (parsed : Read.codes vs = some indices) :
    (∃ (σ : Equiv.Perm (List Bool)) (fixed : σ [] = []),
      Read.names (relabel j σ fixed) vs = Read.names h vs) ↔
      ∀ i ∈ indices, ∃ d, j.name d = h.name i := by
  simpa only [Read.names, parsed, Option.map_some, Option.some.injEq, relabel,
    List.map_inj_left, Function.comp_apply, exists_prop, Set.mem_ofPred] using
    align_iff h j (List.finite_toSet indices)

/-- Reversing the change of indices restores the entire host. -/
theorem relabel_inverse (j : Host) (σ : Equiv.Perm (List Bool)) (fixed : σ [] = []) :
    relabel (relabel j σ fixed) σ.symm (σ.symm_apply_eq.mpr fixed.symm) = j := by
  cases j
  simp [relabel, Function.comp_def]

/-- Dependence on finite portions of both lookup tables. -/
def FiniteRead {α : Type} (f : Host → α) : Prop :=
  ∃ (names : Finset (List Bool)) (texts : Finset String), ∀ h j : Host,
    (∀ i ∈ names, h.name i = j.name i) → (∀ i ∈ texts, h.text i = j.text i) → f h = f j

namespace FiniteRead

theorem map {α β : Type} {f : Host → α} (a : FiniteRead f) (op : α → β) :
    FiniteRead (fun h => op (f h)) := by
  obtain ⟨N, S, agree⟩ := a
  exact ⟨N, S, fun h j hn hs => congrArg op (agree h j hn hs)⟩

theorem combine {α β : Type} {f : Host → α} {g : Host → β}
    (a : FiniteRead f) (b : FiniteRead g) : FiniteRead (fun h => (f h, g h)) := by
  obtain ⟨s,t,first⟩ := a
  obtain ⟨u,v,second⟩ := b
  refine ⟨s ∪ u, t ∪ v, ?_⟩
  intro h j symbols strings
  exact Prod.ext
    (first h j (fun i hi => symbols i (Finset.mem_union_left _ hi))
      (fun i hi => strings i (Finset.mem_union_left _ hi)))
    (second h j (fun i hi => symbols i (Finset.mem_union_right _ hi))
      (fun i hi => strings i (Finset.mem_union_right _ hi)))

/-- One permutation suffices for all parts of a finite reading. -/
theorem align {α : Type} {f : Host → α} (a : FiniteRead f) :
    ∃ (N : Finset (List Bool)) (S : Finset String), ∀ h j : Host,
      (∀ i ∈ N, ∃ d, j.name d = h.name i) →
      (∀ i ∈ S, h.text i = j.text i) →
      ∃ (σ : Equiv.Perm (List Bool)) (fixed : σ [] = []), f h = f (relabel j σ fixed) := by
  obtain ⟨N, S, agree⟩ := a
  refine ⟨N, S, ?_⟩
  intro h j names texts
  obtain ⟨σ, fixed, same⟩ := (align_iff h j N.finite_toSet).mpr names
  exact ⟨σ, fixed, agree h (relabel j σ fixed) (fun i hi => (same i hi).symm) texts⟩

end FiniteRead

open FiniteRead

theorem name_read (a : KVal) : FiniteRead (fun h => Read.name h a) := by
  cases eq : Read.code a with
  | none => exact ⟨∅, ∅, by simp [Read.name, eq]⟩
  | some i =>
    refine ⟨{i}, ∅, ?_⟩
    intro h j agreed _
    simp [Read.name, eq, agreed i (Finset.mem_singleton_self _)]

theorem expr_read (v : KVal) : FiniteRead (fun h => Read.expr h v) := by
  induction v using Read.expr.induct with
  | case1 _ | case2 _ | case8 _ => exact ⟨∅, ∅, by simp [Read.expr]⟩
  | case3 c _ =>
    obtain ⟨s, t, agree⟩ := name_read c
    refine ⟨s, t, ?_⟩
    intro h j a b
    simp only [Read.expr, agree h j a b]
  | case4 _ _ first second | case5 _ _ first second | case6 _ _ first second =>
    obtain ⟨s, t, agree⟩ := combine first second
    refine ⟨s, t, ?_⟩
    intro h j a b
    obtain ⟨p, q⟩ := Prod.mk.inj (agree h j a b)
    simp only [Read.expr, p, q]
  | case7 _ _ _ dom value body =>
    obtain ⟨s, t, agree⟩ := combine dom (combine value body)
    refine ⟨s, t, ?_⟩
    intro h j a b
    obtain ⟨p, r⟩ := Prod.mk.inj (agree h j a b)
    obtain ⟨q, m⟩ := Prod.mk.inj r
    simp only [Read.expr, p, q, m]
  | case9 t =>
    cases t with
    | atom s =>
      refine ⟨∅, {s}, ?_⟩
      intro h j _ same
      simp [Read.expr, Read.text, same s (Finset.mem_singleton_self _)]
    | app => exact ⟨∅, ∅, by simp [Read.expr, Read.text]⟩
  | case10 n _ _ subject =>
    obtain ⟨s, t, agree⟩ := combine (name_read n) subject
    refine ⟨s, t, ?_⟩
    intro h j a b
    obtain ⟨p, q⟩ := Prod.mk.inj (agree h j a b)
    simp only [Read.expr, p, q]
  | case11 v a b c d e f g i k l =>
    exact ⟨∅, ∅, fun h j _ _ =>
      (Read.expr.eq_11 h v a b c d e f g i k l).trans (Read.expr.eq_11 j v a b c d e f g i k l).symm⟩

private theorem decl_read (v : KVal) : FiniteRead (fun h => Read.ld h v) := by
  by_cases param : ∃ t, v = .app (.atom "ld.c") t
  · obtain ⟨t, rfl⟩ := param
    obtain ⟨r, s, agree⟩ := expr_read t
    refine ⟨r, s, ?_⟩
    intro h j a b
    simp only [Read.ld, agree h j a b]
  by_cases localDef : ∃ t x, v = .app (.app (.atom "ld.l") t) x
  · obtain ⟨t, x, rfl⟩ := localDef
    obtain ⟨r, s, agree⟩ := combine (expr_read t) (expr_read x)
    refine ⟨r, s, ?_⟩
    intro h j a b
    obtain ⟨p, q⟩ := Prod.mk.inj (agree h j a b)
    simp only [Read.ld, p, q]
  push Not at param localDef
  exact ⟨∅, ∅, fun h j _ _ => (Read.ld.eq_3 h v param localDef).trans
    (Read.ld.eq_3 j v param localDef).symm⟩

theorem ctx_read (v : KVal) : FiniteRead (fun h => Read.ctx h v) := by
  induction v using Read.list.induct "lds.nil" "lds.cons" with
  | case1 | case2 => exact ⟨∅, ∅, by simp [Read.ctx, Read.list]⟩
  | case3 x xs tail =>
    obtain ⟨s, t, agree⟩ := combine (decl_read x) tail
    refine ⟨s, t, ?_⟩
    intro h j a b
    obtain ⟨p, q⟩ := Prod.mk.inj (agree h j a b)
    unfold Read.ctx at q
    simp only [Read.ctx, Read.list, ite_true, p, q]
  | case4 _ _ _ h => exact ⟨∅, ∅, by simp [Read.ctx, Read.list, h]⟩
  | case5 t a b =>
    exact ⟨∅, ∅, fun h j _ _ =>
      (Read.list.eq_3 _ _ (Read.ld h) t a b).trans (Read.list.eq_3 _ _ (Read.ld j) t a b).symm⟩

/-- All four operands of a typed comparison share one change of names.
The finite support also identifies which text entries must agree. -/
theorem comparison_alignment (g a b t : KVal) :
    ∃ (N : Finset (List Bool)) (S : Finset String), ∀ h j : Host,
      (∀ i ∈ N, ∃ d, j.name d = h.name i) →
      (∀ i ∈ S, h.text i = j.text i) →
      ∃ (σ : Equiv.Perm (List Bool)) (fixed : σ [] = []),
        let r := relabel j σ fixed
        Read.ctx h g = Read.ctx r g ∧ Read.expr h a = Read.expr r a ∧
        Read.expr h b = Read.expr r b ∧ Read.expr h t = Read.expr r t := by
  have all := combine (ctx_read g) (combine (expr_read a) (combine (expr_read b) (expr_read t)))
  simpa only [Prod.mk.injEq] using all.align

#print axioms comparison_alignment

#print axioms align_iff
#print axioms ordered_names_iff
#print axioms relabel_inverse
end Host

end Mettapedia.Languages.Lean.KernelModule
