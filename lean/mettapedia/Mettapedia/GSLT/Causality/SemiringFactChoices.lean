module

public import Mettapedia.GSLT.Causality.SemiringFactDeltas
public import Mathlib.Data.List.Sections
public import Mathlib.Data.List.Perm.Basic

/-! # The actual premise choices in one differential join
Give old and fresh occurrences separately, even if their printed values
are equal. The disjoint union of the old choices and the first-fresh
choices is precisely the full Cartesian product, as a bag. This counts
multiple ways to read the same value independently. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Choices

variable {R A K : Type*}
def joins (offers : R → List A) (args : List R) := (args.map offers).sections

def prefixWith (head : List A) (tail : List (List A)) :=
  tail.flatMap (fun t => head.map (fun x => x::t))

theorem joins_cons (offers : R → List A) (a : R) (rest : List R) :
    joins offers (a::rest)=prefixWith (offers a) (joins offers rest) := rfl

def delta (old fresh : R → List A) : List R → List (List A)
  | [] => []
  | r::rs => prefixWith (old r) (delta old fresh rs) ++
      prefixWith (fresh r) (joins (fun x => old x++fresh x) rs)

theorem partition (old fresh : R → List A) (rs : List R) :
    (joins old rs ++ delta old fresh rs).Perm (joins (fun x => old x++fresh x) rs) := by
  induction rs with
  | nil => exact List.Perm.refl _
  | cons r rs ih =>
    let all_ := joins (fun x => old x++fresh x) rs
    rw [joins_cons,joins_cons,delta,← List.append_assoc]
    have first : (prefixWith (old r) (joins old rs) ++ prefixWith (old r) (delta old fresh rs)).Perm (prefixWith (old r) all_) := by
      unfold prefixWith; rw [← List.flatMap_append]; exact ih.flatMap_right _
    apply (first.append_right (prefixWith (fresh r) all_)).trans
    simpa [prefixWith,all_] using List.flatMap_append_perm all_ (fun t => (old r).map (·::t)) (fun t => (fresh r).map (·::t))

theorem congr_joins (as_ bs : R → List A) (rs : List R) (same : ∀ r ∈ rs, (as_ r).Perm (bs r)) :
    (joins as_ rs).Perm (joins bs rs) := by
  induction rs with
  | nil => exact .refl _
  | cons r rs ih =>
    exact (ih (fun x m => same x (List.mem_cons_of_mem _ m))).flatMap
      (fun t _ => (same r (List.mem_cons_self ..)).map (·::t))

theorem congr_delta (a b c d : R → List A) (rs : List R)
    (left : ∀ r ∈ rs, (a r).Perm (c r)) (right : ∀ r ∈ rs, (b r).Perm (d r)) :
    (delta a b rs).Perm (delta c d rs) := by
  induction rs with
  | nil => exact .refl _
  | cons r rs ih =>
    apply List.Perm.append
    · exact (ih (fun x m => left x (List.mem_cons_of_mem _ m)) (fun x m => right x (List.mem_cons_of_mem _ m))).flatMap
        (fun t _ => (left r (List.mem_cons_self ..)).map (·::t))
    · exact (congr_joins _ _ rs (fun x m => (left x (List.mem_cons_of_mem _ m)).append (right x (List.mem_cons_of_mem _ m)))).flatMap
        (fun t _ => (right r (List.mem_cons_self ..)).map (·::t))

section Algebra
variable [Semiring K] (w : A → K)
def mass (xs : List A) := (xs.map w).sum
def tariff (xs : List A) := (xs.map w).prod

private theorem prefix_mass (xs : List A) (ts : List (List A)) :
    mass (tariff w) (prefixWith xs ts)=mass w xs * mass (tariff w) ts := by
  induction ts with
  | nil => simp [prefixWith,mass]
  | cons t ts ih =>
    change mass (tariff w) ((xs.map (·::t))++prefixWith xs ts)=_
    simp only [mass,List.map_append,List.sum_append,List.map_map,Function.comp_def,tariff,List.map_cons,List.prod_cons,
      List.sum_map_mul_right,List.sum_cons,mul_add] at ih ⊢
    rw [ih]

theorem full_mass (xs : R → List A) (rs : List R) :
    mass (tariff w) (joins xs rs)=(rs.map (mass w ∘ xs)).prod := by
  induction rs with
  | nil => simp [joins,mass,tariff]
  | cons a rs ih => rw [joins_cons,prefix_mass,ih]; rfl

/-- Count or weigh the fresh choices directly, rather than subtracting
the old total (which need not be cancellable). -/
theorem delta_mass (old fresh : R → List A) (rs : List R) :
    mass (tariff w) (delta old fresh rs)=(sweep (mass w ∘ old) (mass w ∘ fresh) rs).2 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have add (a : R) : mass w (old a ++ fresh a)=mass w (old a)+mass w (fresh a) := by simp [mass]
    rw [delta]
    change (List.map (tariff w) (_++_)).sum=_
    rw [List.map_append,List.sum_append]
    change mass (tariff w) (prefixWith _ _) + mass (tariff w) (prefixWith _ _)=_
    rw [prefix_mass,prefix_mass,ih,full_mass]
    simp only [sweep,Function.comp_def,add]
    rw [(product (fun x => mass w (old x)) (fun x => mass w (fresh x)) rs).1,add_comm]
end Algebra
end Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Choices

