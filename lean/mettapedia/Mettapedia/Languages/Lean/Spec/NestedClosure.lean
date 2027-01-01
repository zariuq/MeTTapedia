module

public import Mettapedia.Languages.Lean.Spec.NestedManifest

/-!
# Why a discovered copy forces recursion in the declared rows
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean Expr

private theorem mentions_tel {ns : List Name} {bs : List Expr} {b : Expr}
    (binders : ∀ A ∈ bs, A.mentions ns = false) (body : b.mentions ns = false) :
    (forallTel bs b).mentions ns = false := by
  induction bs with
  | nil => exact body
  | cons A bs ih =>
    rw [forallTel, mentions, Bool.or_eq_false_iff]
    exact ⟨binders _ (List.mem_cons_self ..), ih fun _ h => binders _ (List.mem_cons_of_mem _ h)⟩

private theorem mentions_vars (names : List Name) (k n : Nat) :
    ∀ x ∈ bvarsFrom k n, x.mentions names = false := by
  induction n with
  | zero => simp
  | succ n ih => simpa [bvarsFrom, mentions] using ih

private theorem no_kind {fs : List Field} {i : Nat} {f : Field}
    (empty : InductDecl.recFields fs = []) (pos : fs[i]? = some f) :
    f.kind = .nonrecursive := by
  cases kind : f.kind with
  | nonrecursive => rfl
  | recursive xs j is =>
    have mem : (i,xs,j,is) ∈ InductDecl.recFields fs := by
      exact List.mem_filterMap.mpr ⟨(f,i), List.mk_mem_zipIdx_iff_getElem?.mpr pos,
        by simp [kind]⟩
    rw [empty] at mem
    contradiction

variable {E : Env} {src : InductDecl} {fuel : Nat} {ext : Bool}
    {safety : Lean.DefinitionSafety} {eqL : List Equation} {pg : ProjGuardPolicy}
    {p : Expansion} {rs : List Request} {ds : List Loaded}

/-- A constructor without recursive fields can contain no temporary
type in any field, and the result indices cannot contain one either. -/
theorem WrittenCtor.inert {row : Row} {c : Constructor} {t : Telescope}
    {names : List Name} {so : Block.SortOracle}
    {whnf : List Expr → Expr → Check.Res Expr} {marked : Bool} {depth : Nat}
    (written : WrittenCtor E src rs names so whnf marked depth row t c)
    (included : ∀ n ∈ rs.map Request.temporary, n ∈ names.drop src.ntypes)
    (original : row.name ∉ rs.map Request.temporary)
    (empty : InductDecl.recFields c.fields = []) :
    (ctorBody src row.name c).mentions (rs.map Request.temporary) = false := by
  apply mentions_tel
  · intro A hA
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hA
    obtain ⟨i, pos⟩ := List.mem_iff_getElem?.mp hf
    have read := (written.fields i f pos).2.1
    rw [no_kind empty pos] at read
    exact mentions_mono included (no_temporary_occurrence read)
  · apply (mentions_appN ..).mpr
    constructor
    · rw [mentions, List.any_eq_false]
      intro n hn eq
      exact original (nameEqB_iff.mp eq ▸ hn)
    · intro x hx
      rcases List.mem_append.mp hx with bound | index
      · exact mentions_vars _ _ _ _ bound
      · exact mentions_mono (fun n mem => List.mem_of_mem_drop (included n mem))
          (written.independent _ index)

namespace Trace

variable (h : Trace E fuel src ext safety eqL pg p rs ds)
include h

theorem reserved_requests : ∀ n ∈ rs.map Request.temporary, reservedName n = true := by
  intro n hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
  obtain ⟨d, _, _, label, installed⟩ := h.generated.forall_exists_l r hr
  rw [← label]
  exact installed.temporary

theorem reserved_ctors : ∀ t ∈ p.auxiliary.types.drop src.ntypes,
    ∀ c ∈ t.ctors, reservedName c.name = true := by
  intro t ht c hc
  obtain ⟨d, hd, w⟩ := h.split.2.forall_exists_r t ht
  obtain ⟨u, hu, wc⟩ := w.constructors.forall_exists_r c hc
  obtain ⟨_, _, _, _, _, _, _, _, _, reserved⟩ :=
    (h.installed _ hd).constructors.forall_exists_r u hu
  rw [wc.name]
  exact reserved

theorem included : ∀ n ∈ rs.map Request.temporary,
    n ∈ ((inputs src ds).map Row.name).drop src.ntypes := by
  intro n hn
  have eq : (inputs src ds).map Row.name = p.auxiliary.types.map InductiveType.name :=
    aligned_maps h.written fun _ _ w => w.name.symm
  rw [eq, h.names, InductDecl.ntypes, ← List.length_map (f := InductiveType.name),
    List.drop_left]
  exact hn

/-- Discovery starts with the declared types. If their rewritten fields
are all nonrecursive, the scan stays empty, so no queue can be seeded by
an unrelated installed declaration. -/
theorem no_original_recursion
    (empty : ∀ dc ∈ p.auxiliary.ctors, dc.1 < src.ntypes →
      InductDecl.recFields dc.2.fields = []) : p.copies = [] := by
  have inert : gather E src fuel = .ok [] := by
    apply gather_inert (rs := rs)
    intro t ht c hc
    obtain ⟨u, hu, w⟩ := h.split.1.forall_exists_l t ht
    obtain ⟨ctor, hctor, wc⟩ := w.constructors.forall_exists_l c hc
    obtain ⟨j, pos⟩ := List.mem_iff_getElem?.mp hu
    rw [List.getElem?_take] at pos
    split at pos
    · next before =>
      have used : (j,ctor) ∈ p.auxiliary.ctors := InductDecl.mem_ctors.mpr ⟨u, pos, hctor⟩
      refine ⟨_, wc.body, wc.inert h.included ?_ (empty _ used before)⟩
      intro member
      exact Bool.false_ne_true ((h.source.2.2.1 _ ht).1.symm.trans (h.reserved_requests _ member))
    · contradiction
  have nil : rs = [] := Except.ok.inj (h.discovered.symm.trans inert)
  have noEntries := h.generated.length_eq
  rw [nil, List.length_nil] at noEntries
  rw [h.copies, List.length_eq_zero_iff.mp noEntries.symm]
  rfl

end Trace

/-- A nonempty expansion has a recursive field **already in the
original rows**. This follows from discovery and classification, without
a separate recursion check on the generated block. -/
theorem expand_original_recursive (ok : expand E fuel src ext safety eqL pg = .ok p)
    (nested : 0 < p.copies.length) :
    ∃ dc ∈ p.auxiliary.ctors, dc.1 < src.ntypes ∧ InductDecl.recFields dc.2.fields ≠ [] := by
  obtain ⟨_, _, h⟩ := expand_trace ok
  apply Classical.byContradiction
  intro no
  have empty := h.no_original_recursion fun dc used before =>
    Classical.byContradiction fun nonempty => no ⟨dc, used, before, nonempty⟩
  rw [empty, List.length_nil] at nested
  exact Nat.lt_irrefl _ nested

theorem expand_recursive (ok : expand E fuel src ext safety eqL pg = .ok p)
    (nested : 0 < p.copies.length) :
    ∃ dc ∈ p.auxiliary.ctors, InductDecl.recFields dc.2.fields ≠ [] := by
  obtain ⟨dc, used, _, recursive⟩ := expand_original_recursive ok nested
  exact ⟨dc, used, recursive⟩

end Mettapedia.Languages.Lean.Spec.Nested
