module

public import Mettapedia.Machines.BindingTreeEntry

/-!
# When delayed opening and abstraction cancel

An opened slot may be shadowed by a nearer slot, and a free symbol
already in the body may be captured. The criterion checks absence
of capture and checks shadowing only for slots actually read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Abstraction

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open ScopedApplication
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.GraftSemantics

variable {H K : Type} [DecidableEq K]

def Visible (xs : List K) (i : Nat) : Prop :=
  ∀ k, xs[i]? = some k → find k xs = some i

def Restores (xs : List K) (d : Nat) (keys : K → Bool) (slots : Nat → Bool) : Prop :=
  (∀ k ∈ xs, keys k = false) ∧ ∀ i, slots (d+i) → Visible xs i

theorem absent (k : K) (xs : List K) :
    find k xs = none ↔ k ∉ xs := by
  induction xs with
  | nil => simp [find]
  | cons key more ih =>
    by_cases h : k = key <;> simp [h,find,ih]

theorem visible_of_distinct {xs : List K} (distinct : xs.Nodup) (i : Nat) :
    Visible xs i := by
  intro k hit
  induction xs generalizing i with
  | nil => simp at hit
  | cons key more ih =>
    cases i with
    | zero =>
      cases hit
      simp [find]
    | succ i =>
      have d := List.nodup_cons.mp distinct
      have neq : k ≠ key := fun eq => d.1 (eq ▸ List.mem_of_getElem? (show more[i]? = some k from hit))
      simp [find,neq,ih d.2 i hit]

theorem index_visible (xs : List K) (i d : Nat) :
    close xs d (fill (xs.map (free (H := H))) d (.idx i)) = .idx i ↔
      (d ≤ i → Visible xs (i-d)) := by
  rw [fill,Term.substituteMany_idx,underBinders_eq]
  by_cases small : i < d
  · simp [small,close,Nat.not_le.mpr small]
  rw [ite_eq_right small,slots,List.getElem?_map]
  have ge := Nat.le_of_not_gt small
  rw [imp_iff_right ge,Visible]
  cases hit : xs[i-d]? with
  | none =>
    have beyond := List.getElem?_eq_none_iff.mp hit
    simp [Term.lift,close,show ¬i-d-xs.length+d<d by omega,
      show i-d-xs.length+d+xs.length=i by omega]
  | some k =>
    simp [free,Term.lift,Term.Fields.lift,close,resolve]
    cases find k xs with
    | none => simp
    | some j => simp; omega

theorem restore_pair (xs : List K) (d n : Nat)
    (a b : K → Bool) (p q : Nat → Bool) :
    Restores xs (d+n) a p ∧ Restores xs d b q ↔
      Restores xs d (fun k => a k || b k) (fun i => p (i+n) || q i) := by
  simp only [Restores,Bool.or_eq_false_iff,Bool.or_eq_true,
    show ∀ i, d+i+n = d+n+i by intro; omega]
  constructor
  · rintro ⟨⟨ma,va⟩,⟨mb,vb⟩⟩
    exact ⟨fun k m => ⟨ma k m,mb k m⟩,fun i h => h.elim (va i) (vb i)⟩
  · rintro ⟨miss,h⟩
    exact ⟨⟨fun k m => (miss k m).1,fun i hi => h i (.inl hi)⟩,
      ⟨fun k m => (miss k m).2,fun i hi => h i (.inr hi)⟩⟩

mutual
theorem reclose_iff (xs : List K) (d : Nat) : ∀ t : Syntax H K,
    close xs d (fill (xs.map free) d t) = t ↔
      Restores xs d (fun k => mentions k t) (fun i => uses i t)
  | .idx i => by
    rw [index_visible]
    simp only [Restores,mentions,uses,beq_iff_eq,implies_true,true_and]
    exact ⟨fun h j eq => by rw [show j=i-d by omega];exact h (by omega),
      fun h ge => h (i-d) (by omega)⟩
  | .node (.inr key) .nil => by
    simp [fill,substitute_node,substitute_fields_nil,close,resolve,Restores,uses,
      usesFields,mentions]
    cases hit : find key xs with
    | none =>
      simp [free]
      exact fun _ h eq => (absent key xs).mp hit (eq ▸ h)
    | some i =>
      simp
      exact List.mem_of_getElem? (find_slot hit)
  | .node (.inl op) fs => by
    rw [fill,substitute_node,close,Term.node.injEq,and_iff_right rfl]
    exact recloseFields_iff xs d fs
  | .node (.inr key) (.cons n b rest) => by
    rw [fill,substitute_node,substitute_fields_cons,under_add,← fill,close,
      Term.node.injEq,and_iff_right rfl,Fields.cons.injEq,and_iff_right rfl,
      reclose_iff xs (d+n) b,recloseFields_iff xs d rest]
    exact restore_pair xs d n _ _ _ _

theorem recloseFields_iff (xs : List K) (d : Nat) : ∀ fs : Children H K,
    closeFields xs d (substituteFields (underBinders d (slots (xs.map free))) fs) = fs ↔
      Restores xs d (fun k => mentionsFields k fs) (fun i => usesFields i fs)
  | .nil => by simp [substitute_fields_nil,closeFields,Restores,mentionsFields,usesFields]
  | .cons n body rest => by
    rw [substitute_fields_cons,under_add,← fill,closeFields,Fields.cons.injEq,and_iff_right rfl,
      reclose_iff xs (d+n) body,recloseFields_iff xs d rest]
    exact restore_pair xs d n _ _ _ _
end

theorem reclose {xs : List K} {t : Syntax H K} (distinct : xs.Nodup)
    (fresh : ∀ k ∈ xs, mentions k t = false) (d : Nat) :
    close xs d (fill (xs.map free) d t) = t :=
  (reclose_iff _ _ _).mpr ⟨fresh,fun i _ => visible_of_distinct distinct i⟩


/-- A freshness summary may avoid the whole round trip. A collision
in the summary is inconclusive, so the exact criterion remains useful. -/
theorem reuse_opened (lane : Mettapedia.Machines.SupportWord.Lane K)
    {xs : List K} {t : Syntax H K} (distinct : xs.Nodup)
    (miss : SupportWord.separated (names lane t) (SupportWord.summarize lane xs)) (d : Nat) :
    close xs d (fill (xs.map free) d t) = t := by
  apply reclose distinct
  intro k member
  apply Bool.eq_false_iff.mpr
  intro read
  exact SupportWord.disjoint (covers_names lane t) (SupportWord.covers lane xs) miss k read member

theorem unused_shadow (k : K) :
    close [k,k] 0 (fill [free k,free k] 0 (.idx 0 : Syntax H K)) = .idx 0 := by
  apply (index_visible (H := H) [k,k] 0 0).mpr
  rintro _ a h
  cases h
  simp [find]

theorem accidental_capture (k : K) :
    close [k] 0 (fill [free k] 0 (free (H := H) k)) ≠ free k := by
  intro h
  have bad := ((reclose_iff [k] 0 _).mp h).1 k (by simp)
  simp [free,mentions] at bad

end Mettapedia.Machines.Delayed.BindingTrees.Abstraction

