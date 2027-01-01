module

public import Mettapedia.Machines.BindingRepresentativeFields

/-!
# Agreement with co-de-Bruijn shapes

At depth zero the dense representative is the existing relevant
body, decoded without its outer placement. Its address on a field
agrees with the edge thinning on exactly the slots the child uses.
A total extension of either map outside this range is immaterial.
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

open SupportShape (shape scope width support)
open Thinnings.Thin (sel bit ones back keepN Sub)

variable {d i : Nat} {xs ys : List Nat} {t u : Term H}

theorem size (t : Term H) : (support t).length = width t := by
  simp [support]

theorem compressed_shape (live : Exact 0 t xs) :
    compress xs 0 t = (shape t).toTree := by
  rw [live.unique (exact_support t)]
  symm
  apply (representative_iff (exact_support t)).mpr
  constructor
  · rw [SharedTerms.supportedAt_iff,Nat.zero_add,size]
    intro i used
    rw [SupportShape.plan_free] at used
    exact (SupportShape.relevant t i).mp used
  · rw [fill,underBinders_zero]
    simpa only [SupportShape.images,Term.substituteMany_ids] using
      SupportShape.compact_read t Term.idx

theorem same_shape_iff (left : Exact 0 t xs) (right : Exact 0 u ys) :
    compress xs 0 t = compress ys 0 u ↔ shape t = shape u := by
  rw [compressed_shape left,compressed_shape right]
  exact ⟨Thinnings.CTerm.toTree_inj _ _ _ _
    (Thinnings.encode_spec t).1.2 (Thinnings.encode_spec u).1.2,congrArg Thinnings.CTerm.toTree⟩

/-- Different actions on two terms with one common representative can
be compared by reading each environment in the support's order. -/
theorem views {a b : ImageAgreement.Binders.View (Term H)}
    (left : Exact 0 a.term xs) (right : Exact 0 b.term ys)
    (same : compress xs 0 a.term = compress ys 0 b.term) :
    Images.read a = Images.read b ↔
      xs.map (SupportShape.assignment a) = ys.map (SupportShape.assignment b) := by
  rw [left.unique (exact_support a.term),right.unique (exact_support b.term)]
  exact SupportShape.reuse_iff a b ((same_shape_iff left right).mp same)

theorem selection (live : Exact 0 t xs) (within : i < width t) :
    select xs i = sel (scope t) i := by
  rw [live.unique (exact_support t)]
  simp [select,support,within]

theorem live_bit (live : Exact 0 t xs) (i : Nat) :
    i ∈ xs ↔ bit (scope t) i = true := by
  rw [live.2,Nat.add_zero,SupportShape.plan_free,Thinnings.freeAt_iff_bit_encode]
  rfl

theorem covers_iff (parent : Exact 0 t xs) (child : Exact 0 u ys) :
    Covers xs d ys ↔ Sub (back d (scope u)) (scope t) := by
  constructor
  · intro inside i hit
    rw [Thinnings.Thin.bit_back,← live_bit child] at hit
    exact (live_bit parent i).mp (by simpa using inside _ hit (Nat.le_add_right _ _))
  · intro inside i hit past
    rw [live_bit parent]
    apply inside
    rw [Thinnings.Thin.bit_back,Nat.add_sub_cancel' past,← live_bit child]
    exact hit

/-- An edge in the thinning calculus and a child placed by list rank
have the same action on every live position. In particular their images
can contain indices larger than an individual support word. -/
theorem edge_thinning (parent : Exact 0 t xs) (child : Exact 0 u ys)
    (inside : Covers xs d ys) (within : i < width u) :
    edge xs ys d i = sel (Thinnings.Thin.edge d (scope t) (scope u)) i := by
  have sub := (covers_iff parent child).mp inside
  let e := Thinnings.Thin.edge d (scope t) (scope u)
  have size_bound : sel e i < d + width t := by
    have hits : i < ones e := by rw [Thinnings.Thin.ones_edge sub]; exact within
    have pos := (Thinnings.Thin.bit_sel hits).2
    rw [Thinnings.Thin.length_edge] at pos
    exact pos
  have here : sel (keepN d (scope t)) (sel e i) = sel (scope u) i :=
    Thinnings.Thin.sel_edge sub within
  rw [edge,selection child within,← here,Thinnings.Thin.sel_keepN]
  change index xs d _ = sel e i
  split
  · next bound => rw [index,ite_eq_left bound]
  · next past =>
    have below : sel e i - d < width t := by omega
    have len : xs.length = width t := by rw [parent.unique (exact_support t),size]
    have active : sel e i - d < xs.length := by rwa [len]
    rw [index,ite_eq_right (by omega),Nat.add_sub_cancel_left,← selection parent below,
      rank_select parent.nodup active]
    omega

/-- The selected edge of an actual occurrence can be used without
a separate claim about inclusion of the two bit vectors. -/
theorem field_thinning {h : H} {fs : Fields H} (hit : (d,u) ∈ Images.fields fs)
    (within : i < width u) :
    edge (support (.node h fs)) (support u) d i =
      sel (Thinnings.Thin.edge d (scope (.node h fs)) (scope u)) i :=
  edge_thinning (exact_support _) (exact_support _)
    (by simpa only [Nat.zero_add] using
      child_covered (exact_support (.node h fs)) hit (exact_support u)) within

end Mettapedia.Machines.Delayed.BindingTrees.Representative
