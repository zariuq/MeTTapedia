module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOpening

@[expose] public section

/-!
# Search for selected ambient openings on an unordered parent

The public observation records the two selected occurrences and the
result up to bag equations. There is no license to ignore a change in
a grant that observes physical order.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOpening

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same canon canon_collection arrange_perm)
open Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients (toProcess)
open AmbientMobility (bag ambient parts parts_exact)
open BagOccurrencePairs (rest enabled)

theorem contents_exact (op box k : Pattern) (body : List Pattern) :
    contents op box = some (k,body) ↔
      ∃ n, op = .apply "AOpen" [n,k] ∧ box = ambient n (bag body) := by
  constructor
  · intro h
    unfold contents at h
    split at h
    · rename_i wanted cont
      obtain ⟨⟨name,xs⟩,atBox,opened⟩ := Option.bind_eq_some_iff.mp h
      by_cases named : wanted = name
      · subst name
        have eq : some (cont,xs) = some (k,body) := by simpa using opened
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        exact ⟨wanted,rfl,(parts_exact ..).mp atBox⟩
      · simp [named] at opened
    · cases h
  · rintro ⟨_,rfl,rfl⟩
    simp [contents,parts,ambient,bag]

/-- Exact before publication: both names are read from the selected
live occurrences; the result gives the literal residue, not just its
value after sorting. -/
theorem release_selected (allow : Grant) (xs : List Pattern) (i j : Nat) (u : Pattern) :
    release allow i j (bag xs) = some u ↔ i ≠ j ∧
      ∃ n k body, xs[i]? = some (.apply "AOpen" [n,k]) ∧ xs[j]? = some (ambient n (bag body)) ∧
        allow (bag xs) (.apply "AOpen" [n,k]) (ambient n (bag body)) = true ∧
        u = bag (k :: (body ++ rest xs i j)) := by
  by_cases apart : i = j
  · simp [release,bag,admitPair,apart]
  · change (admitPair allow xs i j).map (keep (rest xs i j)) = some u ↔ _
    constructor
    · intro success
      obtain ⟨⟨k,body⟩,admitted,result⟩ := Option.map_eq_some_iff.mp success
      simp only [admitPair,ite_eq_right apart] at admitted
      obtain ⟨op,read₁,stage₁⟩ := Option.bind_eq_some_iff.mp admitted
      obtain ⟨box,read₂,stage₂⟩ := Option.bind_eq_some_iff.mp stage₁
      obtain ⟨ready,yes⟩ := Option.filter_eq_some_iff.mp stage₂
      obtain ⟨n,rfl,rfl⟩ := (contents_exact ..).mp ready
      exact ⟨apart,n,k,body,read₁,read₂,yes,result.symm⟩
    · rintro ⟨_,n,k,body,read₁,read₂,yes,rfl⟩
      apply Option.map_eq_some_iff.mpr
      refine ⟨(k,body),?_,rfl⟩
      simp only [admitPair,ite_eq_right apart]
      exact Option.bind_eq_some_iff.mpr ⟨_,read₁,Option.bind_eq_some_iff.mpr
        ⟨_,read₂,Option.filter_eq_some_iff.mpr ⟨(contents_exact ..).mpr ⟨n,rfl,rfl⟩,yes⟩⟩⟩

/-- An order-sensitive owner can still use the raw search. Transport
under a bag permutation is licensed only for a grant that respects it. -/
def Reorderable (allow : Grant) : Prop :=
  ∀ {xs ys : List Pattern}, xs.Perm ys → ∀ op box, allow (bag xs) op box = allow (bag ys) op box

private theorem kept_perm {xs ys : List Pattern} (perm : xs.Perm ys) (payload : Pattern × List Pattern) :
    Same (keep xs payload) (keep ys payload) := by
  unfold Same keep bag
  rw [canon_collection,canon_collection,arrange_perm (by rfl)
    (((perm.append_left payload.2).cons payload.1).map canon)]

theorem release_relocated (allow : Grant) (respects : Reorderable allow) {xs ys : List Pattern}
    (perm : xs.Perm ys) (e : Equiv.Perm Nat) (reads : ∀ i, ys[e i]? = xs[i]?) (i j : Nat) :
    (release allow (e i) (e j) (bag ys)).map canon = (release allow i j (bag xs)).map canon := by
  by_cases same : i = j
  · subst same
    simp [release,bag,admitPair]
  · have moved : e i ≠ e j := fun eq => same (e.injective eq)
    have tails := BagOccurrencePairs.rest_perm perm (reads i).symm (reads j).symm same moved
    simp only [release,bag,admitPair,ite_eq_right moved,ite_eq_right same,reads]
    cases hi : xs[i]? with
    | none => rfl
    | some op =>
      cases hj : xs[j]? with
      | none => rfl
      | some box =>
        simp only [Option.bind_some]
        cases opened : contents op box with
        | none => rfl
        | some payload =>
          simp only [Option.filter_some]
          have permit := respects perm op box
          unfold bag at permit
          rw [← permit]
          by_cases yes : allow (.collection .hashBag xs none) op box = true
          · simpa only [ite_eq_left yes,Option.map_some] using congrArg some (kept_perm tails payload).symm
          · simp only [ite_eq_right yes,Option.map_none]

def search (allow : Grant) (xs : List Pattern) : Finset (Nat × Nat) :=
  enabled xs.length (admitPair allow xs)

/-- Counting proposals or finding their slots need not allocate any
of the result bags. The same eligible indices are found either way. -/
theorem search_without_building (allow : Grant) (xs : List Pattern) :
    search allow xs = enabled xs.length (fun i j => release allow i j (bag xs)) := by
  ext key
  simp only [search,enabled,Finset.mem_filter,release,bag,Option.isSome_map]

theorem search_exact (allow : Grant) (xs : List Pattern) (i j : Nat) :
    (i,j) ∈ search allow xs ↔ i ≠ j ∧ ∃ n k body,
      xs[i]? = some (.apply "AOpen" [n,k]) ∧ xs[j]? = some (ambient n (bag body)) ∧
      allow (bag xs) (.apply "AOpen" [n,k]) (ambient n (bag body)) = true := by
  rw [search_without_building,BagOccurrencePairs.enabled_exact]
  constructor
  · rintro ⟨_,_,_,u,found⟩
    obtain ⟨different,n,k,body,read₁,read₂,yes,_⟩ := (release_selected ..).mp found
    exact ⟨different,n,k,body,read₁,read₂,yes⟩
  · rintro ⟨different,n,k,body,read₁,read₂,yes⟩
    exact ⟨(List.getElem?_eq_some_iff.mp read₁).1,(List.getElem?_eq_some_iff.mp read₂).1,
      different,_,(release_selected ..).mpr ⟨different,n,k,body,read₁,read₂,yes,rfl⟩⟩

theorem search_relocated (allow : Grant) (respects : Reorderable allow) {xs ys : List Pattern}
    (perm : xs.Perm ys) (e : Equiv.Perm Nat) (reads : ∀ i, ys[e i]? = xs[i]?) :
    (search allow xs).map (BagOccurrencePairs.relabel e).toEmbedding = search allow ys := by
  rw [search_without_building,search_without_building]
  apply BagOccurrencePairs.enabled_relocated e reads
  intro i j
  have seen := congrArg Option.isSome (release_relocated allow respects perm e reads i j)
  simpa only [Option.isSome_map] using seen

/-- Transport the exact choice space and its results, not just the set
of distinct result values. No equality on labels chooses the transport. -/
theorem representative_exact (allow : Grant) (respects : Reorderable allow) {xs ys : List Pattern}
    (perm : xs.Perm ys) :
    ∃ e : Equiv.Perm Nat, (search allow xs).map (BagOccurrencePairs.relabel e).toEmbedding = search allow ys ∧
      ∀ i j, (release allow (e i) (e j) (bag ys)).map canon = (release allow i j (bag xs)).map canon := by
  obtain ⟨e,reads,_⟩ := BagOccurrences.relocation perm
  exact ⟨e,search_relocated allow respects perm e reads,release_relocated allow respects perm e reads⟩

theorem count_exact (allow : Grant) (respects : Reorderable allow) {xs ys : List Pattern} (p : xs.Perm ys) :
    (search allow xs).card = (search allow ys).card := by
  obtain ⟨e,h,_⟩ := representative_exact allow respects p
  rw [← h,Finset.card_map]

/-- Project the results after finding the occurrences, with one
copy per choice. This is a bag of results, not a set of values. -/
def observations (allow : Grant) (xs : List Pattern) : Multiset Pattern :=
  (search allow xs).val.filterMap fun k => (release allow k.1 k.2 (bag xs)).map canon

theorem observations_exact (allow : Grant) (respects : Reorderable allow) {xs ys : List Pattern}
    (p : xs.Perm ys) : observations allow xs = observations allow ys := by
  obtain ⟨e,transported,seen⟩ := representative_exact allow respects p
  unfold observations
  rw [← transported,Finset.map_val,Multiset.filterMap_map]
  congr 1
  funext k
  exact (seen k.1 k.2).symm

/-- A source-selected opening is found in every permutation of the
parent bag, with both chosen occurrences transported and a source
contractum after readback. -/
theorem finds_source (allow : Grant) (respects : Reorderable allow) (p : Opening) {xs ys : List Pattern}
    (represented : toProcess p.before = bag xs) (perm : xs.Perm ys) (yes : p.allowed allow = true) :
    ∃ (e : Equiv.Perm Nat) (u : Pattern), (∀ i, ys[e i]? = xs[i]?) ∧
      (e p.openerSlot,e p.boxSlot) ∈ search allow ys ∧
      release allow (e p.openerSlot) (e p.boxSlot) (bag ys) = some u ∧ Same u (toProcess p.after) := by
  have picked : release allow p.openerSlot p.boxSlot (bag xs) = some p.result := by
    rw [← represented,release_exact,ite_eq_left yes]
  obtain ⟨e,reads,_⟩ := BagOccurrences.relocation perm
  have seen := release_relocated allow respects perm e reads p.openerSlot p.boxSlot
  rw [picked] at seen
  cases out : release allow (e p.openerSlot) (e p.boxSlot) (bag ys) with
  | none => rw [out] at seen; cases seen
  | some u =>
    have selected := (release_selected ..).mp out
    obtain ⟨apart,n,k,body,readOp,readBox,admitted,_⟩ := selected
    rw [out] at seen
    exact ⟨e,u,reads,(search_exact ..).mpr ⟨apart,n,k,body,readOp,readBox,admitted⟩,out,
      (Option.some.inj seen).trans (local_readback p)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOpening

end
