module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEditAlgebra
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedMemberSelection

/-! # Weighted positive firings before and after an occurrence edit

Takes select without replacement. Reads select with replacement from
what remains. An annotation is not itself a resource count. Here the
comparison really filters the input occurrences and repeats the search. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEdits
open CollectionMembers WeightedMembers
variable {I A K : Type} [DecidableEq I] [DecidableEq A] [CommSemiring K]

private theorem sum_scale {J : Type} (s : Multiset J) (f : J → K) (u : K) :
    (s.map (fun j => u*f j)).sum = u*(s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih => simp [ih,mul_add]

private theorem sum_filter {J : Type} (s : Multiset J) (p : J → Prop) [DecidablePred p] (f : J → K) :
    ((s.filter p).map f).sum = (s.map (fun i => if p i then f i else 0)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih => by_cases h : p j <;> simp [h,ih]

/-- Multiply by a selected occurrence's weight, then continue on its
residue. This form does not materialize the list of selected witnesses. -/
def takeFold (label : I → A) (w : I → K) (finish : Multiset I → K) :
    List A → Multiset I → K
  | [],s => finish s
  | a::as,s => (s.map (fun i => if label i = a then w i * takeFold label w finish as (s.erase i) else 0)).sum

theorem takeFold_exact (label : I → A) (w : I → K) (finish : Multiset I → K)
    (as : List A) (s : Multiset I) :
    takeFold label w finish as s =
      ((selections as.length s).map (fun x =>
        if x.1.map label = as then wordWeight w x.1 * finish x.2 else 0)).sum := by
  induction as generalizing s with
  | nil => simp [takeFold,selections,wordWeight]
  | cons a as ih =>
    simp only [takeFold,List.length_cons,selections,choose,Multiset.bind_map,Multiset.map_bind,
      Multiset.sum_bind,Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i _
    by_cases h : label i = a
    · rw [ite_eq_left h,ih,← sum_scale]
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      rintro ⟨xs,r⟩ _
      by_cases ok : xs.map label = as <;> simp [h,ok,wordWeight,mul_assoc]
    · simp [h]

private theorem contribution_fold (label : I → A) (w : I → K) (s : Multiset I) (ts rs : List A) :
    contribution label w s ts rs =
      takeFold label w (fun r => (rs.map (supply label w r)).prod) ts s := by
  rw [take_read_factor,takeFold_exact,sum_filter]

private theorem erase_live (live : I → Bool) (s : Multiset I) (i : I) (h : live i = true) :
    (s.erase i).filter (fun j => live j = true) = (s.filter (fun j => live j = true)).erase i := by
  simp [← Multiset.sub_singleton,Multiset.filter_sub,Multiset.filter_singleton,h]

/-- The masked run on a joint inventory equals a new read of the physically
filtered bag. This includes duplicate takes, repeated reads and the empty selection. -/
theorem mask_exact (label : I → A) (w : I → K) (live : I → Bool)
    (s : Multiset I) (ts rs : List A) :
    contribution label (fun i => if live i then w i else 0) s ts rs =
      contribution label w (s.filter (fun i => live i = true)) ts rs := by
  have supplies (b : Multiset I) (a : A) :
      supply label (fun i => if live i then w i else 0) b a =
        supply label w (b.filter (fun i => live i = true)) a := by
    unfold supply
    rw [Multiset.filter_comm]
    exact (sum_filter _ (fun i => live i = true) w).symm
  simp only [contribution_fold]
  induction ts generalizing s with
  | nil => simp only [takeFold,funext (supplies s)]
  | cons a as ih =>
    rw [takeFold,takeFold,sum_filter]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i _
    cases h : live i <;> by_cases yes : label i = a <;> simp [h,yes,ih,erase_live]

omit [DecidableEq I] in
theorem word_tag (w : I → K) (old new : I → Bool) (xs : List I) :
    wordWeight (fun i => tag (old i) (new i) (w i)) xs =
      tag (xs.all old) (xs.all new) (wordWeight w xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change tag _ _ _ * wordWeight _ xs = tag _ _ (w i * wordWeight w xs)
    rw [ih,tag_mul]; rfl

private def exclusive (after : Bool) : Change K →+ K where
  toFun x := if after then x.gained else x.lost
  map_zero' := by cases after <;> rfl
  map_add' x y := by cases after <;> rfl

/-- In semirings without cancellation the marginals do not determine the
lost/gained components. Each is independently the sum of *just* the
concrete selections valid on the specified side and invalid on the other. -/
theorem exclusive_witnesses (after : Bool) (label : I → A) (w : I → K) (old new : I → Bool)
    (s : Multiset I) (ts rs : List A) :
    let c := contribution label (fun i => tag (old i) (new i) (w i)) s ts rs
    (if after then c.gained else c.lost) =
      (((witnesses label s ts rs).filter (fun xs =>
        if after then xs.all new && !xs.all old else xs.all old && !xs.all new)).map (wordWeight w)).sum := by
  change exclusive after _ = _
  rw [contribution,map_multiset_sum,Multiset.map_map,sum_filter]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro xs _
  simp only [Function.comp_apply,word_tag]
  cases after <;> cases xs.all old <;> cases xs.all new <;> simp [exclusive,tag]

/-- All three views are checked against fresh occurrence selection, not against
an aggregate computed by the same edit operation. -/
theorem replacement (label : I → A) (w : I → K) (old new : I → Bool)
    (s : Multiset I) (ts rs : List A) :
    let c := contribution label (fun i => tag (old i) (new i) (w i)) s ts rs
    Change.total false c = contribution label w (s.filter (fun i => old i = true)) ts rs ∧
    Change.total true c = contribution label w (s.filter (fun i => new i = true)) ts rs ∧
    c.kept = contribution label w (s.filter (fun i => (old i && new i) = true)) ts rs := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [map_contribution,← mask_exact]
    congr 1; funext i; cases h : old i <;> cases j : new i <;> simp [tag,h,j]
  · rw [map_contribution,← mask_exact]
    congr 1; funext i; cases h : old i <;> cases j : new i <;> simp [tag,h,j]
  · change Change.common _ = _
    rw [map_contribution,← mask_exact]
    congr 1; funext i; cases h : old i <;> cases j : new i <;> simp [tag,h,j]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEdits
