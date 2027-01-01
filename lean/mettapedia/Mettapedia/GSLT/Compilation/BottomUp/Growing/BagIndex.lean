module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.SwapRevisions
public import Mettapedia.GSLT.Compilation.BottomUp.Growing.BagPrograms

/-!
# An erase for a bag observer

Moving the last occurrence to a new slot changes no payload. Only
the removed posting can lose a member. We can let a bag client use
an old physical layout, even if a different client needs the new one.
The old address itself carries no authority to read a later store.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace BagIndex

variable {R P K X : Type*}

def content (db : Index K P) (loc : Option K) : Multiset P :=
  (db loc).map Prod.snd

theorem candidate_bag (db : Index K P) (q : K) :
    ((candidates db q).map Prod.snd : Multiset P) = content db none + content db (some q) := by
  rw [content,content,Multiset.coe_add,← List.map_append,Multiset.coe_eq_coe]
  exact ((List.reverse_perm _).trans (List.merge_perm_append newest)).map _

variable [DecidableEq K] (key : R → Option K) (build : R → P)

/-- The only information used here is the multiset of row bodies.
Different serializations and different slot numbers are allowed. -/
theorem forget_slots (xs ys : Book R) (perm : (xs.map Prod.snd).Perm (ys.map Prod.snd)) :
    content (index key build xs) = content (index key build ys) := by
  funext loc
  have asList (rs : Book R) :
      (index key build rs loc).map Prod.snd =
        (rs.map Prod.snd).filterMap fun r => if key r = loc then some (build r) else none := by
    induction rs with
    | nil => rfl
    | cons h t ih =>
      by_cases yes : key h.2 = loc <;> simp [index,yes,prepare] at ih ⊢ <;> exact ih
  rw [content,content,Multiset.coe_eq_coe,asList,asList]
  exact perm.filterMap _

variable {a b : Book R} {e m : Row R}

/-- The whole abstract index after filling a gap is the same as
one plain erasure. No check for the moved tail is needed. -/
theorem erase (ord : Ordered (m::(a ++ e::b))) :
    content (Swap.close key e m (index key build (m::(a ++ e::b)))) =
      content (retire e.1 (key e.2) (index key build (m::(a ++ e::b)))) := by
  have split := List.pairwise_cons.mp ord
  have older := split.1 e (List.mem_append.mpr (.inr (List.mem_cons_self ..)))
  have diff := (Nat.ne_of_lt older).symm
  have remove : dropAt e.1 (m::(a ++ e::b)) = m::(a ++ b) := by
    have skip : dropAt e.1 (m::(a ++ e::b)) = m::dropAt e.1 (a ++ e::b) := by
      simp [dropAt,diff]
    rw [skip,Swap.dropped split.2]
  have hit : e ∈ m::(a ++ e::b) :=
    List.mem_cons_of_mem _ (List.mem_append.mpr (.inr (List.mem_cons_self ..)))
  rw [Swap.closed key build ord,retired key build (ord.owns key hit),remove]
  apply forget_slots
  simp only [List.map_append,List.map_cons]
  exact List.perm_middle

theorem unchanged (ord : Ordered (m::(a ++ e::b))) {loc : Option K}
    (other : key e.2 ≠ loc) :
    content (Swap.close key e m (index key build (m::(a ++ e::b)))) loc =
      content (index key build (m::(a ++ e::b))) loc := by
  rw [erase key build ord,content,content,retire,Function.update_of_ne (Ne.symm other)]

/-- Check only the removed occurrence's bucket against the two
observations of this call. Preserve duplicate results of each row. -/
theorem keep (ord : Ordered (m::(a ++ e::b))) (clock : Clock K) {q : K}
    (safe : stamp (tick key clock (.erase e)) q = stamp clock q)
    (observe : P → List X) :
    let db := index key build (m::(a ++ e::b))
    ((candidates (Swap.close key e m db) q).flatMap (fun x => observe x.2) : Multiset X) =
      (candidates db q).flatMap (fun x => observe x.2) := by
  have check := (stamp_iff key [.erase e] clock q).mp safe _ (List.mem_cons_self ..)
  have both : key e.2 ≠ none ∧ key e.2 ≠ some q := not_or.mp check
  let db := index key build (m::(a ++ e::b))
  have same : ((candidates (Swap.close key e m db) q).map Prod.snd).Perm
      ((candidates db q).map Prod.snd) := by
    rw [← Multiset.coe_eq_coe,candidate_bag,candidate_bag]
    unfold db
    rw [unchanged key build ord both.1,unchanged key build ord both.2]
  dsimp only
  rw [Multiset.coe_eq_coe]
  simpa only [List.flatMap_map] using
    (same.flatMap (f := observe) (g := observe) fun _ _ => List.Perm.refl _)

end BagIndex

end Mettapedia.GSLT.Compilation.BottomUp.Growing
