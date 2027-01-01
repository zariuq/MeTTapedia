module

public import Mettapedia.Languages.Lean.Spec.ClosureStorage

/-!
# Canonical text with captures in ascending order

A text keeps its operators, constants, bound indices and numerical
order of distinct free slots. Only the gaps in those slots disappear.
An arbitrary permutation is possible with a different layout, in which
the values follow the same permutation as their occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Closures.Sorted

open NatWeakHead OpenTerms

variable {xs : List Nat} {ρ : Nat → Nat} {e f : Expr} {i j : Nat}

def Increasing (xs : List Nat) (ρ : Nat → Nat) :=
  ∀ i ∈ xs, ∀ j ∈ xs, i < j → ρ i < ρ j

theorem Increasing.separates (h : Increasing xs ρ) : Separates xs ρ := by
  intro i hi j hj eq
  rcases Nat.lt_trichotomy i j with l|same|l
  · exact (Nat.ne_of_lt (h i hi j hj l) eq).elim
  · exact same
  · exact (Nat.ne_of_lt (h j hj i hi l) eq.symm).elim

theorem Increasing.map (h : Increasing xs ρ) (ord : xs.Pairwise (· < ·)) :
    (xs.map ρ).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact ord.imp_of_mem fun a b => h _ a _ b

theorem lt_position (ord : xs.Pairwise (· < ·)) (a : i ∈ xs) (b : j ∈ xs) :
    position xs i < position xs j ↔ i < j := by
  have ai := List.idxOf_lt_length_of_mem a
  have bj := List.idxOf_lt_length_of_mem b
  constructor
  · intro l
    simpa only [List.getElem_idxOf] using ord.rel_getElem_of_lt ai bj l
  · intro l
    rcases Nat.lt_trichotomy (position xs i) (position xs j) with lt|eq|gt
    · exact lt
    · exact (Nat.ne_of_lt l (position_separates xs i a j b eq)).elim
    · have h := ord.rel_getElem_of_lt bj ai gt
      simp only [List.getElem_idxOf] at h
      omega

theorem ranks (ord : xs.Pairwise (· < ·)) : Increasing xs (position xs) :=
  fun _ a _ b => (lt_position ord a b).mpr

theorem renamed (h : Increasing (ascending e) ρ) :
    ascending (ren ρ e) = (ascending e).map ρ := by
  have one : Separates (slots e) ρ := by
    intro i hi j hj
    exact h.separates _ ((permutation e).symm.subset hi) _ ((permutation e).symm.subset hj)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ l g => (Nat.lt_asymm l g).elim)
    (ordered _) (h.map (ordered _))
  apply (permutation _).trans
  rw [separate_keys one]
  exact ((permutation e).map ρ).symm

def code (e : Expr) := ren (position (ascending e)) e

theorem invariant (h : Increasing (ascending e) ρ) : code (ren ρ e) = code e := by
  rw [code,code,renamed h,compose]
  apply (read_iff ..).mpr
  intro i used
  exact congrArg Expr.bvar (position_map h.separates ((ascending_iff ..).mpr used))

theorem dense (e : Expr) : ascending (code e) = List.range (ascending e).length := by
  rw [code,renamed (ranks (ordered e))]
  have distinct := (ordered e).imp (fun {_ _} h => Nat.ne_of_lt h)
  apply List.ext_getElem
  · simp
  · intro j h _
    rw [List.getElem_map,List.getElem_range]
    exact List.Nodup.idxOf_getElem distinct _ _

def original (xs : List Nat) (i : Nat) := xs[i]?.getD 0

theorem unpack (e : Expr) : ren (original (ascending e)) (code e) = e := by
  refine Eq.trans ?_ (esubst_id _)
  apply (retarget e (position (ascending e)) Subst.id
    (fun i => .bvar (original (ascending e) i))).mpr
  intro i used
  simp only [original,position,List.getElem?_idxOf ((ascending_iff ..).mpr used),
      Option.getD_some,Subst.id]

def transfer (e f : Expr) := original (ascending f) ∘ position (ascending e)

theorem width (same : code e = code f) : (ascending e).length = (ascending f).length := by
  have sizes := congrArg (fun t => (ascending t).length) same
  simpa only [dense,List.length_range] using sizes

theorem transfer_increasing (same : code e = code f) :
    Increasing (ascending e) (transfer e f) := by
  intro i a j b lt
  have ai := Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem a) (Nat.le_of_eq (width same))
  have bj := Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem b) (Nat.le_of_eq (width same))
  simp only [transfer,Function.comp_apply,position,original,
    List.getElem?_eq_getElem ai,List.getElem?_eq_getElem bj,Option.getD_some]
  exact (ordered f).rel_getElem_of_lt ai bj ((lt_position (ordered e) a b).mpr lt)

theorem recover (same : code e = code f) : ren (transfer e f) e = f := by
  rw [transfer,← compose]
  change ren (original (ascending f)) (code e) = f
  rw [same,unpack]

theorem orbit : code e = code f ↔ ∃ ρ, Increasing (ascending e) ρ ∧ ren ρ e = f := by
  refine ⟨fun h => ⟨_,transfer_increasing h,recover h⟩,?_⟩
  rintro ⟨ρ,h,rfl⟩
  exact (invariant h).symm

theorem unique (h : Increasing (ascending e) ρ) (target : ren ρ e = f)
    (live : i ∈ ascending e) : ρ i = transfer e f i := by
  subst f
  simp only [transfer,Function.comp_apply,renamed h,original,position,List.getElem?_map,
    List.getElem?_idxOf live,Option.map_some,Option.getD_some]

end Mettapedia.Languages.Lean.Spec.Closures.Sorted
