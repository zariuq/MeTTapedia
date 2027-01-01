module

public import Mettapedia.OSLF.PathMap.Trie.RestrictSupportBridge
public import Mettapedia.OSLF.PathMap.Trie.SortedPreservation
public import Mettapedia.OSLF.PathMap.PathAlgebra.PathSpaceOps
public import Mathlib.Data.List.Sort

/-!
# Ordered path observations of finite tries

The enumeration of a sorted trie is strictly lexicographic on keys.
Thus equality of key support determines the enumeration for unit
values. Restriction retains the full filtered order and every payload.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.PathMap.Trie

open FTrie
universe u
variable {V : Type u}

theorem paths_asymm {p q : List UInt8} (lt : p < q) (gt : q < p) : False := by
  let : Std.Asymm (fun a b : UInt8 => a < b) :=
    ⟨fun _ _ h g => Nat.lt_asymm (UInt8.lt_iff_toNat_lt.mp h) (UInt8.lt_iff_toNat_lt.mp g)⟩
  exact (List.Lex.asymm (fun a b : UInt8 => a < b)).asymm _ _ lt gt

mutual
  /-- DFS emits each internal value before visiting children. -/
  theorem FTrie.entries_increasing (t : FTrie V) (sorted : t.Sorted) :
      t.entries.Pairwise (fun a b => a.1 < b.1) := by
    match t with
    | .empty => exact List.Pairwise.nil
    | .node value cs =>
      have tail := children_increasing cs sorted.1 sorted.2
      cases value with
      | none => exact tail
      | some v =>
        refine List.pairwise_cons.mpr ⟨?_,tail⟩
        rintro ⟨_|⟨b,bs⟩,w⟩ h
        · exact (entriesChildren_nil_path_absurd cs h).elim
        · exact List.Lex.nil

  theorem children_increasing (cs : List (UInt8 × FTrie V))
      (keys : cs.Pairwise (fun a b => a.1 < b.1)) (sorted : childrenSorted cs) :
      (entriesChildren cs).Pairwise (fun a b => a.1 < b.1) := by
    match cs with
    | [] => exact List.Pairwise.nil
    | (key,t) :: rest =>
      obtain ⟨larger,ordered⟩ := List.pairwise_cons.mp keys
      rw [entriesChildren,List.pairwise_append]
      refine ⟨List.pairwise_map.mpr ?_,children_increasing rest ordered sorted.2,?_⟩
      · exact (t.entries_increasing sorted.1).imp fun {_ _} h => List.Lex.cons h
      · intro _ h
        obtain ⟨⟨path,v⟩,_,rfl⟩ := List.mem_map.mp h
        rintro ⟨_|⟨b,bs⟩,w⟩ later
        · exact (entriesChildren_nil_path_absurd rest later).elim
        · exact List.Lex.rel (entriesChildren_first_byte_gt key rest b bs w larger later)
end

theorem FTrie.entries_keys_sorted (t : FTrie V) (sorted : t.Sorted) :
    (t.entries.map Prod.fst).Pairwise (· < ·) :=
  List.pairwise_map.mpr (t.entries_increasing sorted)

theorem FTrie.entries_keys_nodup (t : FTrie V) (sorted : t.Sorted) :
    (t.entries.map Prod.fst).Nodup :=
  (t.entries_keys_sorted sorted).imp (S := Ne) fun {_ _} h => by
    rintro rfl
    exact paths_asymm h h

theorem FTrie.pathList_nodup (t : FTrie Unit) (sorted : t.Sorted) :
    t.pathList.Nodup := t.entries_keys_nodup sorted

private theorem row_distinct {xs : List (List UInt8 × V)}
    (sorted : xs.Pairwise (fun a b => a.1 < b.1)) : xs.Nodup := by
  apply sorted.imp (S := Ne)
  intro a b h e
  subst b
  exact paths_asymm h h

private theorem row_iff (t : FTrie V) (hs : t.Sorted) (q : List UInt8) (v : V) :
    (q,v) ∈ t.entries ↔ t.lookup q = some v :=
  ⟨FTrie.entries_mem_lookup t q v hs,FTrie.lookup_mem_entries t q v⟩

/-- This is list equality, including which answer will be first. -/
theorem FTrie.entries_restrict (source selector : FTrie V)
    (left : source.Sorted) (right : selector.Sorted) :
    (source.restrict selector).entries =
      source.entries.filter (fun r => selector.hasValuedPrefix r.1) := by
  have well := FTrie.restrict_sorted source selector left right
  have a := (source.restrict selector).entries_increasing well
  have b := (source.entries_increasing left).filter (fun r => selector.hasValuedPrefix r.1)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ l r => (paths_asymm l r).elim) a b
  apply (List.perm_ext_iff_of_nodup (row_distinct a) (row_distinct b)).mpr
  rintro ⟨q,v⟩
  rw [row_iff _ well,List.mem_filter,row_iff _ left,FTrie.restrict_lookup _ _ _ left right]
  cases selector.hasValuedPrefix q <;> simp

theorem FTrie.fromPathList_exact (paths : List (List UInt8)) (q : List UInt8) :
    (fromPathList paths).lookup q = some () ↔ q ∈ paths := by
  refine ⟨?_,FTrie.fromPathList_mem paths q⟩
  induction paths with
  | nil => intro h; cases h
  | cons p rest ih =>
    intro h
    by_cases same : q = p
    · exact List.mem_cons.mpr (.inl same)
    rw [fromPathList,join_lookup _ _ _ (singleton_sorted _ _) (fromPathList_sorted _),
      singleton_lookup_ne _ _ _ (Ne.symm same)] at h
    exact List.mem_cons.mpr (.inr (ih h))

theorem FTrie.fromPathList_support (paths : List (List UInt8)) :
    (fromPathList paths).pathSupport = paths.toFinset := by
  ext q
  rw [List.mem_toFinset,← fromPathList_exact]
  exact ⟨lookup_of_pathSupport_mem _ q (fromPathList_sorted _),pathSupport_mem_of_lookup _ q⟩

theorem FTrie.same_order_iff {t u : FTrie Unit} (a : t.Sorted) (b : u.Sorted) :
    t.pathList = u.pathList ↔ t.pathSupport = u.pathSupport := by
  constructor
  · intro h
    exact congrArg List.toFinset h
  · intro h
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ l r => (paths_asymm l r).elim)
      (t.entries_keys_sorted a) (u.entries_keys_sorted b)
    apply (List.perm_ext_iff_of_nodup (t.pathList_nodup a) (u.pathList_nodup b)).mpr
    intro q
    exact List.mem_toFinset.symm.trans ((iff_of_eq (congrArg (q ∈ ·) h)).trans List.mem_toFinset)

end Mettapedia.OSLF.PathMap.Trie
