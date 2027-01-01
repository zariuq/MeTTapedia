module

public import Mettapedia.Machines.Places.SupportShape
public import Init.Data.List.Nat.Pairwise

/-!
# Binding representatives on an exact ordered support

A live variable is named by its position in the increasing list of
loose indices. The cutoff counts local binders and is applied before
looking up that position. The result is a binding tree in the same
signature. All substitutions here are total and can supply open terms.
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

def Exact (d : Nat) (t : Term H) (xs : List Nat) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ i, i ∈ xs ↔ freeAt t (i+d) = true

variable {d i j : Nat} {t u : Term H} {xs ys : List Nat}

theorem Exact.nodup (live : Exact d t xs) : xs.Nodup :=
  live.1.imp (fun lt => ne_of_lt lt)

theorem Exact.requested (live : Exact d t xs) (i : Nat) :
    i ∈ Plans.requests (Plans.prepare d t) ↔ i ∈ xs :=
  (Plans.support d i t).trans (live.2 i).symm

theorem Exact.unique (left : Exact d t xs) (right : Exact d t ys) : xs = ys := by
  apply List.Perm.eq_of_pairwise _ left.1 right.1
  · exact (List.perm_ext_iff_of_nodup left.nodup right.nodup).mpr
      (fun i => (left.2 i).trans (right.2 i).symm)
  · intro a b _ _ h g
    omega

theorem exact_support (t : Term H) : Exact 0 t (SupportShape.support t) :=
  ⟨SupportShape.increasing t,fun i => by
    rw [SupportShape.mem_support,Nat.add_zero,SupportShape.plan_free]⟩

/-- Drop the bound prefix of the known free positions and express
each remaining index relative to the cutoff. -/
def supportAt (d : Nat) (t : Term H) :=
  ((SupportShape.support t).filter (fun i => d ≤ i)).map (· - d)

theorem exact_at (d : Nat) (t : Term H) : Exact d t (supportAt d t) := by
  constructor
  · rw [supportAt,List.pairwise_map]
    apply (List.Pairwise.filter _ (SupportShape.increasing t)).imp_of_mem
    intro i j first second lt
    have low := of_decide_eq_true (List.mem_filter.mp first).2
    omega
  · intro i
    rw [supportAt,List.mem_map,SupportShape.plan_free,← SupportShape.mem_support]
    simp only [List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨j,⟨used,ge⟩,equal⟩
      rw [show i+d = j by omega]
      exact used
    · exact fun h => ⟨i+d,⟨h,by omega⟩,by omega⟩

theorem exact_iff : Exact d t xs ↔ xs = supportAt d t :=
  ⟨fun h => h.unique (exact_at d t),fun h => h.symm ▸ exact_at d t⟩

theorem support_zero (t : Term H) : supportAt 0 t = SupportShape.support t :=
  (exact_at 0 t).unique (exact_support t)

/-- The ordered position of an index at a binder boundary. The
subtraction happens before the search, also for very deep binders. -/
def index (xs : List Nat) (d i : Nat) :=
  if i < d then i else d + xs.idxOf (i-d)

def read (d : Nat) (σ : Nat → Term H) (t : Term H) :=
  Term.substituteMany (underBinders d σ) t

def compress (xs : List Nat) (d : Nat) (t : Term H) :=
  Plans.run (fun i => .idx (xs.idxOf i)) (Plans.prepare d t)

def compressFields (xs : List Nat) (d : Nat) (fs : Fields H) :=
  Plans.runFields (fun i => .idx (xs.idxOf i)) (Plans.prepareFields d fs)

theorem as_rename (xs : List Nat) (d : Nat) (t : Term H) :
    compress xs d t = Term.renameMany (index xs d) t := by
  rw [compress,Plans.correct,← Term.substituteMany_renaming]
  congr 1
  funext i
  simp only [underBinders_eq,index,Term.lift,ite_eq_right (Nat.not_lt_zero _)]
  split <;> first | rfl | rw [Nat.add_comm]

theorem at_index (xs : List Nat) (d i : Nat) :
    compress xs d (.idx i : Term H) = .idx (if i < d then i else d + xs.idxOf (i-d)) := by
  rw [as_rename,Term.renameMany_idx,index]

theorem at_node (xs : List Nat) (d : Nat) (h : H) (fs : Fields H) :
    compress xs d (.node h fs) = .node h (compressFields xs d fs) := by
  rw [compress,compressFields,Plans.correct,Plans.fields_correct,substitute_node]

theorem at_field (xs : List Nat) (d n : Nat) (body : Term H) (rest : Fields H) :
    compressFields xs d (.cons n body rest) =
      .cons n (compress xs (d+n) body) (compressFields xs d rest) := by
  rw [compressFields,Plans.prepareFields,Plans.runFields]
  rfl

mutual
  theorem conforms (sig : H → List Nat) (xs : List Nat) (d : Nat) : ∀ t : Term H,
      Term.conforms sig (compress xs d t) = Term.conforms sig t
    | .idx i => by rw [at_index]; rfl
    | .node h fs => by
      rw [at_node,Term.conforms,Term.conforms,conforms_fields sig xs d (sig h) fs]

  theorem conforms_fields (sig : H → List Nat) (xs : List Nat) (d : Nat) :
      ∀ (ns : List Nat) (fs : Fields H),
        Term.Fields.conforms sig ns (compressFields xs d fs) = Term.Fields.conforms sig ns fs
    | [],.nil | _::_,.nil => rfl
    | [],.cons _ _ _ => by rw [at_field]; rfl
    | n::ns,.cons k body rest => by
      rw [at_field,Term.Fields.conforms,Term.Fields.conforms,conforms sig xs (d+k) body,
        conforms_fields sig xs d ns rest]
end

theorem read_equal (d : Nat) (t : Term H) (σ τ : Nat → Term H) :
    read d σ t = read d τ t ↔ ∀ i, freeAt t (i+d) = true → σ i = τ i := by
  have eq := Plans.equal σ τ (Plans.prepare d t)
  simpa only [read,Plans.correct,Plans.support] using eq

theorem read_compress (xs : List Nat) (d : Nat) (t : Term H) (τ : Nat → Term H) :
    read d τ (compress xs d t) = read d (fun i => τ (xs.idxOf i)) t := by
  rw [read,read,as_rename,Term.substituteMany_rename]
  congr 1
  funext i
  by_cases bound : i < d
  · simp [index,underBinders_eq,bound]
  · simp [index,underBinders_eq,bound]

/-- Every live slot is necessary, even if a different slot happens
to have the same term in the current environment. No unused entry
is constrained. -/
theorem readback_iff (live : Exact d t xs) (σ τ : Nat → Term H) :
    read d σ t = read d τ (compress xs d t) ↔ ∀ i ∈ xs, σ i = τ (xs.idxOf i) := by
  rw [read_compress,read_equal]
  simp only [live.2]

theorem fill_iff (live : Exact d t xs) (ρ τ : List (Term H)) :
    fill ρ d t = fill τ d (compress xs d t) ↔
      ∀ i ∈ xs, slots ρ i = slots τ (xs.idxOf i) :=
  readback_iff live (slots ρ) (slots τ)

theorem compact (live : Exact d t xs) (σ : Nat → Term H) :
    fill (xs.map σ) d (compress xs d t) = read d σ t := by
  symm
  apply (readback_iff live σ (slots (xs.map σ))).mpr
  intro i used
  simp [slots,List.getElem?_idxOf used]

theorem identity (d : Nat) (t : Term H) : read d Term.idx t = t := by
  have ids : underBinders (Head := H) d Term.idx = Term.idx := by
    funext i
    rw [underBinders_eq]
    split
    · rfl
    · simp [Term.lift]
      omega
  rw [read,ids,Term.substituteMany_ids]

theorem restore (live : Exact d t xs) :
    fill (xs.map Term.idx) d (compress xs d t) = t :=
  (compact live _).trans (identity _ _)

theorem injective (left : Exact d t xs) (right : Exact d u xs) :
    compress xs d t = compress xs d u ↔ t = u := by
  constructor
  · intro h
    rw [← restore left,h,restore right]
  · rintro rfl
    rfl

end Mettapedia.Machines.Delayed.BindingTrees.Representative
