module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.BagIndex

/-!
# Executing an equation index at bag demand

The store can enumerate the two postings in any order. It may keep
a body's old position after a deletion elsewhere. The comparison
is with the equations of the current definition, under unrestricted
recursion with completed-bag observations at calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace BagPrograms

open AnswerSearch Programs BagIndex

variable {H K X Q V : Type*}
    (matchHead : H → Q → List (X → Q)) (route : H → Option K) (asked : Q → K)

abbrev Storage (K H X V : Type*) := Index K (Plan H X V)

def branches (db : Storage K H X V) (q : Q) :=
  (candidates db (asked q)).flatMap (fun e => emitted matchHead q e.2)

/-- A traversal may produce payloads in any order, with exactly
the occurrences at this key. It need not use the same serials. -/
def Delivers (db : Storage K H X V) (walk : K → List (Plan H X V)) :=
  ∀ k, (walk k : Multiset (Plan H X V)) = content db none + content db (some k)

def bodies (walk : K → List (Plan H X V)) (q : Q) :=
  (walk (asked q)).flatMap (emitted matchHead q)

variable {walk : K → List (Plan H X V)} {db : Storage K H X V}

theorem correct_order (provides : Delivers db walk) (q : Q) :
    (branches matchHead asked db q).Perm (bodies matchHead asked walk q) := by
  have same := (Multiset.coe_eq_coe.mp
    ((candidate_bag db (asked q)).trans (provides (asked q)).symm))
  rw [bodies,branches,← List.flatMap_map Prod.snd (emitted matchHead q)]
  exact same.flatMap fun _ _ => List.Perm.refl _

variable [DecidableEq K] {rs : Book (Rule H X V)}

theorem implements (ord : Ordered rs) (cover : Covers matchHead route asked)
    (provides : Delivers (index (key route) build rs) walk)
    (safe : ∀ i c, c ∈ bodies matchHead asked walk i → Bags.UsesBags c)
    (o o' : Order) (q : Q) (b : Multiset V) :
    (assemble (bodies matchHead asked walk)).Returns o q b ↔
      Definition.Ends (definition matchHead rs) o' q b := by
  have perm := correct_order matchHead asked provides
  rw [returns_iff safe (fun i => (perm i).symm) o o' q b]
  change (machine matchHead asked (index (key route) build rs)).Returns o' q b ↔ _
  rw [compiled matchHead route asked ord cover,compile_iff]

/-- If another argument lost an occurrence, continue to use the old
payloads at this argument even when filling a gap moved one of them.
Recompute the affected postings. No address of the pre-edit store is
needed. -/
def reuse (gone : Option K) (old current : Storage K H X V) (k : K) :=
  let use := if gone = none ∨ gone = some k then current else old
  (use (some k)).map Prod.snd ++ (use none).map Prod.snd

theorem reuse_valid {a b : Book (Rule H X V)} {e m : Row (Rule H X V)}
    (ord : Ordered (m::(a ++ e::b))) :
    let old := index (key route) build (m::(a ++ e::b))
    let now := Swap.close (key route) e m old
    Delivers now (reuse (key route e.2) old now) := by
  intro old now k
  unfold reuse
  split
  · rw [← Multiset.coe_add,add_comm]
    rfl
  · rename_i h
    obtain ⟨dead,other⟩ := not_or.mp h
    have wild : content now none = content old none := unchanged _ _ ord dead
    have exactKey : content now (some k) = content old (some k) := unchanged _ _ ord other
    rw [wild,exactKey,← Multiset.coe_add,add_comm]
    rfl

theorem after_swap {a b : Book (Rule H X V)} {e m : Row (Rule H X V)}
    (ord : Ordered (m::(a ++ e::b))) (cover : Covers matchHead route asked)
    (o o' : Order) (q : Q) (values : Multiset V) :
    let old := index (key route) build (m::(a ++ e::b))
    let now := Swap.close (key route) e m old
    let walk := reuse (key route e.2) old now
    (∀ i c, c ∈ bodies matchHead asked walk i → Bags.UsesBags c) →
      ((assemble (bodies matchHead asked walk)).Returns o q values ↔
        Definition.Ends (definition matchHead (a ++ (e.1,m.2)::b)) o' q values) := by
  intro old now walk safe
  have available : Delivers now walk := reuse_valid route ord
  have full : now = index (key route) build (a ++ (e.1,m.2)::b) := Swap.closed _ _ ord
  rw [full] at available
  exact implements matchHead route asked (Swap.moved_order (List.pairwise_cons.mp ord).2 m.2)
    cover available safe o o' q values

end BagPrograms

end Mettapedia.GSLT.Compilation.BottomUp.Growing
