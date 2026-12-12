module

public import Mettapedia.GSLT.Control.NamedStrategyFieldTransport
public import Mathlib.Data.List.NodupEquivFin

/-! # Reordering a constructor's fields across two binding signatures

A field correspondence preserves the full parameter. It acts on every
vector indexed by those parameters, including terms, recursive value
marks and the holes and guards of a visual evaluation context.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Named
open Mettapedia.OSLF.MeTTaIL.Syntax

structure FieldIso (ps qs : List TermParam) where
  slots : Fin ps.length ≃ Fin qs.length
  parameter : ∀ i, qs.get (slots i) = ps.get i

def FieldIso.id (ps : List TermParam) : FieldIso ps ps := ⟨Equiv.refl _,fun _ => rfl⟩

def FieldIso.trans {ps qs rs : List TermParam} (f : FieldIso ps qs) (g : FieldIso qs rs) : FieldIso ps rs :=
  ⟨f.slots.trans g.slots,fun i => (g.parameter _).trans (f.parameter i)⟩

def FieldIso.inverse {ps qs : List TermParam} (f : FieldIso ps qs) : FieldIso qs ps :=
  ⟨f.slots.symm,fun j => by simpa using (f.parameter (f.slots.symm j)).symm⟩

/-- Equal signatures use the identity. Otherwise infer the correspondence
when each full parameter occurs once and the destination is a permutation.
A caller can supply a specific FieldIso for repeated parameters. -/
def inferFields (ps qs : List TermParam) : Option (FieldIso ps qs) :=
  if same : ps = qs then some (same ▸ FieldIso.id ps)
  else if h : ps.Nodup ∧ ps.Perm qs then
    let across : {x // x ∈ ps} ≃ {x // x ∈ qs} :=
      ⟨fun x => ⟨x.1,h.2.mem_iff.mp x.2⟩,fun x => ⟨x.1,h.2.mem_iff.mpr x.2⟩,fun _ => rfl,fun _ => rfl⟩
    let target := (h.2.nodup_iff.mp h.1).getEquiv qs
    let e := (h.1.getEquiv ps).trans (across.trans target.symm)
    some ⟨e,fun i => congrArg Subtype.val (target.apply_symm_apply (across (h.1.getEquiv ps i)))⟩
  else none

theorem inferFields_coverage (ps qs : List TermParam) :
    (inferFields ps qs).isSome = true ↔ ps = qs ∨ ps.Nodup ∧ ps.Perm qs := by
  by_cases same : ps = qs
  · simp [inferFields,same]
  · by_cases perm : ps.Nodup ∧ ps.Perm qs <;> simp [inferFields,same,perm]

theorem FieldIso.unique {ps qs : List TermParam} (unique : qs.Nodup) (f g : FieldIso ps qs) :
    f.slots = g.slots := by
  apply Equiv.ext
  intro i
  exact unique.get_inj_iff.mp ((f.parameter i).trans (g.parameter i).symm)

theorem inferFields_id (ps : List TermParam) : inferFields ps ps = some (FieldIso.id ps) := by
  simp [inferFields]

theorem inferFields_comp {ps qs rs : List TermParam} {f : FieldIso ps qs} {g : FieldIso qs rs}
    (one : inferFields ps qs = some f) (two : inferFields qs rs = some g) :
    ∃ k, inferFields ps rs = some k ∧ k.slots = f.slots.trans g.slots := by
  by_cases same : ps = qs
  · subst qs
    rw [inferFields_id] at one
    obtain rfl := Option.some.inj one
    exact ⟨g,two,rfl⟩
  · have coverage := (inferFields_coverage ps qs).mp (by simp [one])
    obtain ⟨uniq,perm⟩ := coverage.resolve_left same
    have later := (inferFields_coverage qs rs).mp (by simp [two])
    have across : qs.Perm rs := later.elim (fun h => h ▸ List.Perm.refl _) And.right
    have exists_ := (inferFields_coverage ps rs).mpr (.inr ⟨uniq,perm.trans across⟩)
    obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp exists_
    exact ⟨k,found,FieldIso.unique ((perm.trans across).nodup_iff.mp uniq) k (f.trans g)⟩

def reorder {α : Type*} {n m : Nat} (e : Fin n ≃ Fin m) (xs : List α) : Option (List α) :=
  if h : xs.length = n then some (List.ofFn (fun j => xs[(e.symm j).val]'(h.symm ▸ (e.symm j).isLt)))
  else none

theorem reorder_iff {α : Type*} {n m : Nat} (e : Fin n ≃ Fin m) (xs ys : List α) :
    reorder e xs = some ys ↔ xs.length = n ∧ ys.length = m ∧ ∀ i : Fin n, ys[(e i).val]? = xs[i.val]? := by
  constructor
  · intro read
    unfold reorder at read
    split at read
    next size =>
      obtain rfl := Option.some.inj read
      refine ⟨size,by simp,fun i => ?_⟩
      have left : (e i).val < (List.ofFn (fun j => xs[(e.symm j).val]'(size.symm ▸ (e.symm j).isLt))).length := by simp
      have right : i.val < xs.length := size.symm ▸ i.isLt
      rw [List.getElem?_eq_getElem left,List.getElem?_eq_getElem right]
      simp
    next => contradiction
  · rintro ⟨size,length,atSlot⟩
    simp only [reorder, size, ↓reduceDIte]
    apply congrArg some
    apply List.ext_getElem (by simp [length])
    intro j hl hr
    let dst : Fin m := ⟨j,length ▸ hr⟩
    have read := atSlot (e.symm dst)
    rw [e.apply_symm_apply] at read
    have hsrc : (e.symm dst).val < xs.length := size.symm ▸ (e.symm dst).isLt
    rw [List.getElem?_eq_getElem hr,List.getElem?_eq_getElem hsrc] at read
    simpa [dst] using (Option.some.inj read).symm

theorem reorder_id {α : Type*} (xs : List α) : reorder (Equiv.refl (Fin xs.length)) xs = some xs :=
  (reorder_iff ..).mpr ⟨rfl,rfl,fun _ => rfl⟩

theorem reorder_comp {α : Type*} {n m k : Nat} (f : Fin n ≃ Fin m) (g : Fin m ≃ Fin k) (xs : List α) :
    (reorder f xs).bind (reorder g) = reorder (f.trans g) xs := by
  by_cases size : xs.length = n
  · obtain ⟨ys,one⟩ : ∃ ys, reorder f xs = some ys := by simp [reorder,size]
    obtain ⟨_,len,first⟩ := (reorder_iff ..).mp one
    obtain ⟨zs,two⟩ : ∃ zs, reorder g ys = some zs := by simp [reorder,len]
    obtain ⟨_,end_,second⟩ := (reorder_iff ..).mp two
    rw [one,Option.bind_some,two]
    exact ((reorder_iff ..).mpr ⟨size,end_,fun i => (second (f i)).trans (first i)⟩).symm
  · simp [reorder,size]

end Mettapedia.GSLT.Control.AuthoredEvaluation.Named
