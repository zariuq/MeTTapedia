module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagMemberSearch
public import Mettapedia.GSLT.Causality.SemiringFactStores

/-! # Weights of concrete bag selections
The resource store remains a bag of occurrences. Repeated reads may share;
a take spends one occurrence. Weights annotate decisions; nothing here
invents subtraction in an arbitrary semiring or interprets a sum of
overlapping proofs as a probability. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedMembers
open CollectionMembers
variable {I A K L : Type} [DecidableEq I] [DecidableEq A] [CommSemiring K] [CommSemiring L]

def supply (label : I → A) (w : I → K) (s : Multiset I) (a : A) :=
  ((s.filter (fun i => label i = a)).map w).sum

/-- All assignments to read ports, without consumption. -/
def readWords (label : I → A) (s : Multiset I) : List A → Multiset (List I)
  | [] => {[]}
  | a::as => (s.filter (fun i => label i = a)).bind fun i => (readWords label s as).map (i::·)

def wordWeight (w : I → K) (xs : List I) := (xs.map w).prod

private theorem sum_scale {J : Type} (s : Multiset J) (w : J → K) (a : K) :
    (s.map (fun x => a * w x)).sum = a * (s.map w).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [ih,mul_add]

omit [DecidableEq I] in
theorem read_factor (label : I → A) (w : I → K) (s : Multiset I) (ports : List A) :
    ((readWords label s ports).map (wordWeight w)).sum = (ports.map (supply label w s)).prod := by
  induction ports with
  | nil => simp [readWords,wordWeight]
  | cons a as ih =>
    rw [readWords,Multiset.map_bind,Multiset.sum_bind,List.map_cons,List.prod_cons]
    have leg (i : I) : (((readWords label s as).map (i::·)).map (wordWeight w)).sum =
        w i * (as.map (supply label w s)).prod := by
      rw [← ih,Multiset.map_map]
      exact sum_scale _ (wordWeight w) (w i)
    simp_rw [leg]
    rw [supply,mul_comm,← sum_scale]
    congr 1; apply Multiset.map_congr rfl
    intro _ _; exact mul_comm ..

/-- Search first takes the requested members, then issues read ports against
the residual. Equal reads have different factors; taken occurrences cannot
silently be selected again. -/
def witnesses (label : I → A) (s : Multiset I) (takes reads : List A) : Multiset (List I) :=
  ((selections takes.length s).filter fun x => x.1.map label = takes).bind fun (taken,rest) =>
    (readWords label rest reads).map (taken++·)

def contribution (label : I → A) (w : I → K) (s : Multiset I) (takes reads : List A) : K :=
  ((witnesses label s takes reads).map (wordWeight w)).sum

theorem take_read_factor (label : I → A) (w : I → K) (s : Multiset I) (takes reads : List A) :
    contribution label w s takes reads =
      (((selections takes.length s).filter fun x => x.1.map label = takes).map fun (t,r) =>
        wordWeight w t * (reads.map (supply label w r)).prod).sum := by
  unfold contribution witnesses
  rw [Multiset.map_bind,Multiset.sum_bind]
  congr 1; apply Multiset.map_congr rfl
  rintro ⟨taken,rest⟩ _
  dsimp only
  rw [Multiset.map_map,← read_factor,← sum_scale]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro xs _; simp [wordWeight]

theorem map_contribution (φ : K →+* L) (label : I → A) (w : I → K) (s : Multiset I) (takes reads : List A) :
    φ (contribution label w s takes reads) = contribution label (φ ∘ w) s takes reads := by
  simp only [contribution,map_multiset_sum,Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl
  intro xs _; simp [wordWeight,map_list_prod,List.map_map,Function.comp_def]

omit [DecidableEq I] in
/-- The non-consuming case agrees with the existing annotated fact-store
firing, with each resource annotation obtained by summing its occurrences. -/
theorem fact_store_reads (sys : Mettapedia.GSLT.Causality.ResourceInteraction.System A)
    (entry : sys.Entry) (coeff : sys.Entry → K) (label : I → A) (w : I → K) (s : Multiset I)
    (ports : List A) (present : (ports : Multiset A) = sys.read entry.2) :
    coeff entry * ((readWords label s ports).map (wordWeight w)).sum =
      sys.firingValue coeff (supply label w s) entry := by
  rw [read_factor]
  unfold Mettapedia.GSLT.Causality.ResourceInteraction.System.firingValue
  rw [← present]; rfl

theorem counted_choices (s : Multiset I) (label : I → A) (takes reads : List A) :
    contribution label (fun _ => (1 : Nat)) s takes reads = (witnesses label s takes reads).card := by
  have one : wordWeight (fun _ : I => (1 : Nat)) = fun _ => 1 := by
    funext xs; simp [wordWeight]
  simp [contribution,one]

theorem read_and_take_are_different :
    let s : Multiset Bool := {true,false}
    let w : Bool → Nat := fun b => if b then 2 else 3
    contribution (fun _ => ()) w s [] [(),()] = 25 ∧
    contribution (fun _ => ()) w s [(),()] [] = 12 ∧
    contribution (fun _ => ()) w s [(),(),()] [] = 0 := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedMembers
