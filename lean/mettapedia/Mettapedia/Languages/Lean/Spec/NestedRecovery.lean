module

public import Mettapedia.Languages.Lean.Spec.NestedClosure
public import Mettapedia.Languages.Lean.Spec.NestedApplications

/-!
# Recovery of source expressions

The forward traversal recognizes applications from the outside in.
Restoration consumes the complete spine. An accumulator of trailing
arguments relates these different traversals. Freshness makes the
restoration inert on heads that were already present in the source.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean Expr

theorem clean_appN {f : Expr} {xs : List Expr} :
    reserved (appN f xs) = false ↔ reserved f = false ∧ ∀ x ∈ xs, reserved x = false := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih => simp [ih,reserved,and_assoc]

theorem clean_forallTel {xs : List Expr} {body : Expr} :
    reserved (forallTel xs body) = false ↔
      (∀ x ∈ xs, reserved x = false) ∧ reserved body = false := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [forallTel,reserved,ih,and_assoc]

namespace Trace

variable {E : Env} {fuel : Nat} {src : InductDecl} {ext : Bool}
    {safety : Lean.DefinitionSafety} {eqL : List Equation} {pg : ProjGuardPolicy}
    {p : Expansion} {rs : List Request} {ds : List Loaded}
    (h : Trace E fuel src ext safety eqL pg p rs ds)
include h

theorem originals : p.originals = src.ntypes := by
  rw [Expansion.originals,h.count,Nat.add_sub_cancel]

theorem copied_names :
    (p.auxiliary.types.drop src.ntypes).map InductiveType.name = rs.map Request.temporary := by
  rw [List.map_drop,h.names]
  exact List.drop_left' (List.length_map _)

/-- A request and its saved application have the same ordinal in
the generated type list and in the restoration table. -/
theorem request {n : Name} {C : Container} (member : Request.mk C n ∈ rs) :
    ∃ j, j < p.auxiliary.ntypes ∧ p.auxiliary.typeName j = n ∧ p.containerAt j = some C := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp member
  have containers : p.copies.map Copy.container = rs.map Request.container := by
    rw [h.copies,List.map_map]
    exact (aligned_maps h.generated fun _ _ g => g.1.symm).symm
  have row : (p.auxiliary.types.map InductiveType.name)[src.ntypes+i]? = some n := by
    rw [← List.getElem?_drop,← List.map_drop,h.copied_names,List.getElem?_map,hi]
    rfl
  refine ⟨src.ntypes+i,?_,?_,?_⟩
  · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp row
    rwa [List.length_map] at lt
  · rw [InductDecl.typeName,← List.getElem?_map,row]
    rfl
  · simp only [Expansion.containerAt,Expansion.copyAt,h.originals,
      Nat.not_lt_of_ge (Nat.le_add_right _ _),ite_false,Nat.add_sub_cancel_left,
      ← List.getElem?_map,containers]
    rw [List.getElem?_map,hi]
    rfl

theorem later {i : Nat} {t : InductiveType} (atRow : p.auxiliary.types[i]? = some t)
    (beyond : ¬ i < p.originals) : t ∈ p.auxiliary.types.drop src.ntypes := by
  rw [h.originals] at beyond
  exact List.mem_of_getElem? (i := i - src.ntypes) (by
    rw [List.getElem?_drop,Nat.add_sub_of_le (Nat.le_of_not_lt beyond),atRow])

theorem before {i : Nat} {t : InductiveType} (atRow : p.auxiliary.types[i]? = some t)
    (clean : reservedName t.name = false) : i < p.originals := by
  apply Decidable.byContradiction; intro later
  have mem := List.mem_map_of_mem (f := InductiveType.name) (h.later atRow later)
  rw [h.copied_names] at mem
  exact Bool.false_ne_true (clean.symm.trans (h.reserved_requests _ mem))

theorem image_original {n : Name} {r : Expansion.Image}
    (clean : reservedName n = false) (hit : p.image n = some r) : r = ⟨n,none⟩ := by
  obtain ⟨⟨m,y⟩,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have eq : nameEqB m n = true := List.find?_some
    (p := fun pair : Name × Expansion.Image => nameEqB pair.1 n) found
  obtain rfl := nameEqB_iff.mp eq
  have listed := List.mem_of_find?_eq_some found
  simp only [Expansion.images,List.mem_append,List.mem_map] at listed
  rcases listed with (⟨⟨t,i⟩,ht,eq⟩|⟨⟨i,c⟩,hc,eq⟩)|⟨i,hi,eq⟩
  · cases eq
    have old := h.before (List.mk_mem_zipIdx_iff_getElem?.mp ht) clean
    simp [Expansion.typeImage,Expansion.containerAt,Expansion.copyAt,old]
  · cases eq
    obtain ⟨t,atRow,mem⟩ := InductDecl.mem_ctors.mp hc
    have old : i < p.originals := by
      apply Decidable.byContradiction; intro later
      exact Bool.false_ne_true
        (clean.symm.trans (h.reserved_ctors t (h.later atRow later) c mem))
    simp [Expansion.constructorImage,Expansion.constructorName,Expansion.containerAt,
      Expansion.copyAt,old]
  · cases eq
    have inside := List.mem_range.mp hi
    have fresh : reservedName (p.auxiliary.typeName i) = false := by
      rw [InductDecl.recNameOf,h.ordinary,ite_eq_left inside,recName,reservedName,
        Bool.or_eq_false_iff] at clean
      exact clean.2
    have old : i < p.originals := by
      apply h.before (List.getElem?_eq_getElem inside)
      simpa [InductDecl.typeName,List.getElem?_eq_getElem inside] using fresh
    simp [Expansion.recursorName,InductDecl.recNameOf,old,h.ordinary,inside]

theorem unchanged {n : Name} (clean : reservedName n = false)
    (k : Nat) (us : List VLevel) (xs : List Expr) :
    p.replace k n us xs = appN (.const n us) xs := by
  unfold Expansion.replace
  cases hit : p.image n with
  | none => rfl
  | some r => rw [h.image_original clean hit]

theorem spine_clean {e : Expr} (clean : reserved e = false) (k : Nat) (xs : List Expr) :
    p.spine k e xs = appN e xs := by
  induction e generalizing k xs with
  | const => exact h.unchanged clean _ _ _
  | app _ _ ihf iha | lam _ _ ihf iha | forallE _ _ ihf iha =>
    rw [reserved,Bool.or_eq_false_iff] at clean
    simp only [Expansion.spine,ihf clean.1,iha clean.2,appN_nil,appN_cons]
  | letE _ _ _ iha ihv ihb =>
    simp only [reserved,Bool.or_eq_false_iff] at clean
    simp only [Expansion.spine,iha clean.1.1,ihv clean.1.2,ihb clean.2,appN_nil]
  | proj _ _ _ ih =>
    rw [reserved,Bool.or_eq_false_iff] at clean
    simp only [Expansion.spine,ih clean.2,appN_nil]
  | bvar | lit | sort => rfl

variable (layout : Layout p)
include layout

/-- At a recognized occurrence the complete original spine is recovered,
including all its indices and any additional arguments. -/
theorem recover_image {n : Name} {o : Occurrence} {k : Nat}
    (member : Request.mk o.container n ∈ rs)
    (clean : reserved (o.original k) = false) (xs : List Expr) :
    p.spine k (o.image src k n) xs = appN (o.original k) xs := by
  have same : o.indices.map (restoreExpr p k) = o.indices := by
    apply List.map_id'''
    intro x hx
    exact h.spine_clean ((clean_appN.mp clean).2 _ (List.mem_append_right _ hx)) k []
  obtain ⟨j,inside,rfl,saved⟩ := h.request member
  have img := layout.type_head inside
  rw [Expansion.typeImage,saved] at img
  have count : src.nparams = p.auxiliary.nparams := by rw [InductDecl.nparams,InductDecl.nparams,h.params]
  rw [Occurrence.image,restore_spine,List.map_append,restore_bvars,same,Expansion.spine,
    count,← h.uvars,List.append_assoc,layout.specialized saved img,
    Occurrence.original,← appN_append,List.append_assoc]

theorem recover_spine {e e' : Expr} {k : Nat} (clean : reserved e = false)
    (processed : walk E src (resolve rs) k e = .ok e') (xs : List Expr) :
    p.spine k e' xs = appN e xs := by
  induction e generalizing k e' xs with
  | app f a ihf iha =>
    cases occ : occurrence E src k (.app f a) with
    | error err => rw [walk,occ] at processed; cases processed
    | ok found =>
      cases found with
      | some o =>
        obtain ⟨original,n,req,rfl⟩ := walk_hit occ processed
        rw [original] at clean ⊢
        exact h.recover_image layout req clean xs
      | none =>
        rw [walk,occ] at processed
        simp only [bind_ok,pure_ok] at processed
        obtain ⟨x,hx,y,hy,rfl⟩ := processed
        rw [reserved,Bool.or_eq_false_iff] at clean
        rw [Expansion.spine,iha clean.2 hy,ihf clean.1 hx]
        rfl
  | lam _ _ ihA ihb | forallE _ _ ihA ihb =>
    rw [walk] at processed
    simp only [bind_ok,pure_ok] at processed
    obtain ⟨x,hx,y,hy,rfl⟩ := processed
    rw [reserved,Bool.or_eq_false_iff] at clean
    rw [Expansion.spine,ihA clean.1 hx,ihb clean.2 hy]
    rfl
  | letE _ _ _ ihA ihv ihb =>
    rw [walk] at processed
    simp only [bind_ok,pure_ok] at processed
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := processed
    simp only [reserved,Bool.or_eq_false_iff] at clean
    rw [Expansion.spine,ihA clean.1.1 hx,ihv clean.1.2 hy,ihb clean.2 hz]
    rfl
  | proj _ _ _ ih =>
    rw [walk] at processed
    simp only [bind_ok,pure_ok] at processed
    obtain ⟨x,hx,rfl⟩ := processed
    rw [reserved,Bool.or_eq_false_iff] at clean
    rw [Expansion.spine,ih clean.2 hx]
    rfl
  | const =>
    cases pure_ok.mp processed
    exact h.unchanged clean _ _ _
  | bvar | sort | lit => cases pure_ok.mp processed; rfl

theorem recover {e e' : Expr} {k : Nat} (clean : reserved e = false)
    (processed : walk E src (resolve rs) k e = .ok e') : restoreExpr p k e' = e :=
  h.recover_spine layout clean processed []

end Trace

#print axioms Trace.recover

end Mettapedia.Languages.Lean.Spec.Nested
