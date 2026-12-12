module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixGuards

/-! # Counting candidates is sound only after exact occurrence matching
When original IDs are distinct, origin and make-number tags are unique
on a prefix. A count is settled precisely when its possible and certain
occurrence populations agree and it equals the requested cardinality. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixCardinality
open Mettapedia.Logic.LP
open RoundPrefixView RoundPrefixUnification RoundPrefixGuards
variable {I A : Type} [DecidableEq I]

private theorem tags_unique {L R : Type} (ls : List L) (rs : List R)
    (dl : ls.Nodup) (dr : rs.Nodup) :
    ((ls.map (Sum.inl : L → L ⊕ R)) ++ rs.map Sum.inr).Nodup := by
  refine List.nodup_append.mpr ⟨dl.map Sum.inl_injective,dr.map Sum.inr_injective,?_⟩
  intro t hl u hu; obtain ⟨l,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu; exact Sum.inl_ne_inr

omit [DecidableEq I] in
theorem selected_unique (q : A → Bool) (s : Live I A) (nd : (s.original.map Prod.fst).Nodup) :
    ((scan q s).map Prod.fst).Nodup := by
  let l := s.original.filter fun x => q x.2
  let r := s.born.zipIdx.filter fun x => q x.1
  have dl : (l.map Prod.fst).Nodup := nd.sublist (List.filter_sublist.map Prod.fst)
  have both : (s.born.zipIdx.map Prod.snd).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range' _
  have dr : (r.map Prod.snd).Nodup := both.sublist (List.filter_sublist.map Prod.snd)
  simpa only [scan,List.map_append,List.map_map,l,r,Function.comp_def] using tags_unique _ _ dl dr

variable {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem cardinality (hash : Head σ → Fin n) (base : Entries I (Term σ)) (nd : (base.map Prod.fst).Nodup)
    (d : Delta I (Term σ)) (θ : Subst σ) (q : Which × Term σ) :
    (ask hash base d θ q).length = (found hash base d θ q.1 q.2).card := by
  have du := selected_unique (matchesNow θ q) (materialize base d) (keeps_ids _ _ nd)
  have exact_ := (ask_exact hash base d θ q).map Prod.fst
  simp only [found,List.toFinset_card_of_nodup (exact_.nodup_iff.mpr du),List.length_map]

theorem settled_count (hash : Head σ → Fin n) (base : Entries I (Term σ)) (nd : (base.map Prod.fst).Nodup)
    (d : Delta I (Term σ)) (θ : Subst σ) (p : Term σ) (k : Nat) (problem : EquationStore (Term σ))
    (ok : unifyTotal problem = some θ) :
    ((ask hash base d θ (.certain,p)).length = k ∧ (ask hash base d θ (.possible,p)).length = k) ↔
      (FirstOrder.action σ).Entails problem (fun a => (Check.count p k).Holds (FirstOrder.action σ) a
        (value (materialize base d) p) (ids (materialize base d))) := by
  rw [← check_entailed hash base nd d θ (.count p k) p problem ok]
  rw [cardinality hash base nd,cardinality hash base nd]
  simp only [RoundPrefixGuards.check,decide_eq_true_eq]
  let c := found hash base d θ .certain p
  let m := found hash base d θ .possible p
  have lower : c ⊆ m := by
    unfold c m
    rw [certain_exact hash base nd d θ p p,potential_exact hash base nd d θ p p]
    exact ConstraintMultisetRewriting.FirstOrderLicence.certain_subset_potential ok _ _ _
  change (c.card = k ∧ m.card = k) ↔ c.card = k ∧ m ⊆ c
  constructor
  · rintro ⟨hc,hm⟩
    exact ⟨hc,(Finset.eq_of_subset_of_card_le lower (by omega)).symm.le⟩
  · rintro ⟨hc,sub⟩; rw [Finset.Subset.antisymm sub lower]; exact ⟨hc,hc⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixCardinality
