module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagJoinWitnesses

/-! # Generate joining certificates by bounded exploration
The search carries the chosen rule at each edge. Erasing this extra
information gives the existing full exploration in the same order,
including repeated endpoints and the empty path. A failure to find a
witness is complete only with the separate decreasing-rank hypothesis. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagJoinWitnesses
open GroundBagConfluence Relation
variable {A : Type} [DecidableEq A]

def edges (rs : List (Rule A)) (s : Bag A) :=
  rs.filterMap fun r => (fire? r s).map (r,·)

theorem edges_erase (rs : List (Rule A)) (s : Bag A) : (edges rs s).map Prod.snd=next rs s := by
  simp only [edges,next,List.map_filterMap]
  apply List.filterMap_congr; intro r _
  by_cases h : (r.1 : Bag A) ≤ s <;> simp [fire?,h]

/-- Endpoints paired with words, not just an endpoint set. -/
def paths (rs : List (Rule A)) : Nat → Bag A → List (Bag A × List (Rule A))
  | 0,s => [(s,[])]
  | k+1,s => (s,[]) :: (edges rs s).flatMap (fun (r,t) =>
      (paths rs k t).map fun (v,tail) => (v,r::tail))

theorem paths_erase (rs : List (Rule A)) (k : Nat) (s : Bag A) :
    (paths rs k s).map Prod.fst=reach rs k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [paths,reach,List.map_cons,List.map_flatMap,← edges_erase,List.flatMap_map]
    congr 1
    apply List.flatMap_congr; rintro ⟨r,t⟩ _
    simpa [List.map_map,Function.comp_def] using ih t

theorem paths_valid (rs : List (Rule A)) (k : Nat) (s : Bag A) {v : Bag A} {word : List (Rule A)}
    (found : (v,word) ∈ paths rs k s) : word ⊆ rs ∧ walk s word=some v := by
  induction k generalizing s v word with
  | zero => obtain ⟨rfl,rfl⟩ : v=s ∧ word=[] := by simpa [paths] using found
            exact ⟨by simp,rfl⟩
  | succ k ih =>
    rcases List.mem_cons.mp found with eq|hit
    · cases eq; exact ⟨by simp,rfl⟩
    · obtain ⟨⟨r,t⟩,at_,later⟩ := List.mem_flatMap.mp hit
      obtain ⟨⟨z,tail⟩,mem,e⟩ := List.mem_map.mp later
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨r',inside,marked⟩ := List.mem_filterMap.mp at_
      obtain ⟨t',ran,pair⟩ := Option.map_eq_some_iff.mp marked
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      obtain ⟨sub,ok⟩ := ih _ mem
      exact ⟨List.cons_subset.mpr ⟨inside,sub⟩,Option.bind_eq_some_iff.mpr ⟨_,ran,ok⟩⟩

/-- Look up a shared endpoint in two enumerations. Do not equate tags or
proof words: different reductions are supposed to be able to join. -/
def firstMeet (xs ys : List (Bag A × List (Rule A))) :=
  xs.findSome? fun x => (ys.find? fun y => y.1==x.1).map (fun y => (x,y))

theorem meeting (xs ys : List (Bag A × List (Rule A))) :
    (firstMeet xs ys).isSome=true ↔ ∃ z, z∈xs.map Prod.fst ∧ z∈ys.map Prod.fst := by
  simp only [firstMeet,List.findSome?_isSome_iff,Option.isSome_map,
    List.find?_isSome,List.mem_map,beq_iff_eq]
  constructor
  · rintro ⟨x,hx,y,hy,eq⟩
    exact ⟨x.1,⟨x,hx,rfl⟩,⟨y,hy,eq⟩⟩
  · rintro ⟨z,⟨x,hx,rfl⟩,⟨y,hy,eq⟩⟩
    exact ⟨x,hx,y,hy,eq⟩

theorem picked {xs ys : List (Bag A × List (Rule A))} {x y}
    (h : firstMeet xs ys=some (x,y)) : x∈xs ∧ y∈ys ∧ y.1=x.1 := by
  obtain ⟨a,ma,chosen⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨b,found,eq⟩ := Option.map_eq_some_iff.mp chosen
  cases eq
  exact ⟨ma,List.mem_of_find?_eq_some found,beq_iff_eq.mp (List.find?_some (p:=fun b : Bag A × List (Rule A) => b.1 == x.1) found)⟩

def search (w : A → Nat) (rs : List (Rule A)) (x y : Bag A) : Option (Proof x y) :=
  match h : firstMeet (paths rs (score w x) x) (paths rs (score w y) y) with
  | none => none
  | some (l,r) =>
    let ok := picked h
    let a := (paths_valid rs _ x ok.1).2
    let b := (paths_valid rs _ y ok.2.1).2
    some ⟨l.2,r.2,l.1,a,ok.2.2 ▸ b⟩

theorem search_exact (w : A → Nat) (rs : List (Rule A)) (x y : Bag A) :
    (search w rs x y).isSome=joinableBy w rs x y := by
  have erased := meeting (paths rs (score w x) x) (paths rs (score w y) y)
  rw [paths_erase,paths_erase] at erased
  apply Bool.eq_iff_iff.mpr
  simpa only [search,joinableBy,List.any_eq_true,decide_eq_true_eq] using
    (show (search w rs x y).isSome=true ↔ ∃ z,z∈reach rs (score w x) x ∧ z∈reach rs (score w y) y from by
      rw [← erased]; unfold search
      split <;> rename_i eq <;> simp only [eq,Option.isSome_none,Option.isSome_some])

theorem search_available {w : A → Nat} {rs : List (Rule A)} {x y : Bag A} {p : Proof x y}
    (found : search w rs x y=some p) : p.available rs=true := by
  unfold search at found; split at found
  · contradiction
  · rename_i l r meet
    cases found
    exact (available_iff ..).mpr ⟨(paths_valid rs _ x (picked meet).1).1,(paths_valid rs _ y (picked meet).2.1).1⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagJoinWitnesses
