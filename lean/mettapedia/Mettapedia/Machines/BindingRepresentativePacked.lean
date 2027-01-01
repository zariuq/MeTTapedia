module

public import Mettapedia.Machines.BindingRepresentativeShape

/-!
# An exact support and a dense body

The lists are strictly increasing. Every numbered slot occurs in the
body, and local binders are independent of these slots. These conditions
characterize the pairs obtainable by packing a binding tree. They do
not constrain the head type or require closed argument values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Representative
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open Thinnings.ContextualPatterns
open SharedTerms (freeAt fieldsFreeAt)
open Mettapedia.Machines.Places

variable {H : Type}

structure Packed (H : Type) where
  live : List Nat
  body : Term H

def pack (d : Nat) (t : Term H) : Packed H :=
  let xs := supportAt d t
  ⟨xs,compress xs d t⟩

namespace Packed

def Canonical (d : Nat) (p : Packed H) :=
  p.live.Pairwise (· < ·) ∧ Exact d p.body (List.range p.live.length)

def decode (d : Nat) (p : Packed H) :=
  fill (p.live.map Term.idx) d p.body

def image (d : Nat) (p : Packed H) (σ : Nat → Term H) :=
  fill (p.live.map σ) d p.body

variable {d n : Nat} {t u : Term H} {p q : Packed H}

theorem canonical (d : Nat) (t : Term H) : Canonical d (pack d t) :=
  ⟨(exact_at d t).1,(exact_at d t).dense⟩

theorem decoded (d : Nat) (t : Term H) : decode d (pack d t) = t :=
  restore (exact_at d t)

theorem read_packed (d : Nat) (t : Term H) (σ : Nat → Term H) :
    image d (pack d t) σ = read d σ t := compact (exact_at d t) σ

theorem decode_rename (d : Nat) (p : Packed H) :
    decode d p = Term.renameMany (fun i => if i < d then i else d + select p.live (i-d)) p.body := by
  rw [decode,fill,← Term.substituteMany_renaming]
  congr 1
  funext i
  rw [underBinders_eq]
  split
  · rfl
  · simp only [slots,select,List.getElem?_map,List.length_map]
    cases p.live[i-d]? <;> simp [Term.lift,Nat.add_comm]

/-- Every stored position and no other one is recovered as a loose
variable. Canonicality here is a property of the two supplied pieces. -/
theorem Canonical.exact (good : Canonical d p) : Exact d (decode d p) p.live := by
  refine ⟨good.1,fun i => ?_⟩
  rw [decode_rename,renamed]
  constructor
  · intro used
    have hit := (good.2.2 (p.live.idxOf i)).mp
      (List.mem_range.mpr (List.idxOf_lt_length_iff.mpr used))
    refine ⟨_,hit,?_⟩
    rw [ite_eq_right (by omega),Nat.add_sub_cancel,select_rank used,Nat.add_comm]
  · rintro ⟨k,used,same⟩
    split at same
    · omega
    · next outer =>
      have within := List.mem_range.mp ((good.2.2 (k-d)).mpr
        (by rwa [Nat.sub_add_cancel (by omega)]))
      rw [select_live _ _ within] at same
      rw [show i = p.live[k-d] by omega]
      exact List.getElem_mem within

theorem Canonical.repack (good : Canonical d p) : pack d (decode d p) = p := by
  have act := good.exact
  have sorted : p.live.Nodup := act.nodup
  have fits := (dense_scope good.2 _).mpr (Nat.le_refl _)
  rw [pack,← exact_iff.mp act]
  exact congrArg (Packed.mk p.live) (retraction sorted fits)

theorem canonical_iff : Canonical d p ↔ ∃ t, pack d t = p :=
  ⟨fun h => ⟨decode d p,h.repack⟩,by rintro ⟨x,rfl⟩; exact canonical _ _⟩

theorem injective (d : Nat) : pack d t = pack d u ↔ t = u :=
  ⟨fun h => by rw [← decoded d t,h,decoded],congrArg (pack d)⟩

theorem Canonical.readback (good : Canonical d p) (σ : Nat → Term H) :
    image d p σ = read d σ (decode d p) := by
  rw [← read_packed,good.repack]

theorem same_body (left : Canonical d p) (right : Canonical d q) (same : p.body = q.body)
    (σ τ : Nat → Term H) :
    read d σ (decode d p) = read d τ (decode d q) ↔ p.live.map σ = q.live.map τ := by
  apply same_read_iff left.exact right.exact
  have l := congrArg Packed.body left.repack
  have r := congrArg Packed.body right.repack
  simp only [pack,← exact_iff.mp left.exact,← exact_iff.mp right.exact] at l r
  exact l.trans (same.trans r.symm)

end Packed
end Mettapedia.Machines.Delayed.BindingTrees.Representative
