module

public import Mettapedia.Languages.MeTTa.SpacePlanBasis
import all Mathlib.Data.List.Sort

/-!
# Which space operations survive a change of engine?

The same two obligations distinguish a queue from a priority read.
They also justify switching from a set test to erase-and-append, and
from an ordered map replacement to an unordered one when only the
bag of rows and its matches are observed. A map switch is possible
exactly when the two policies agree on every possible key collision.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpacePlanBasis

open SpaceKindEngine
open SpaceKindRefinement
open SpaceKindTheories

universe u v w i
variable {α : Type u} {O : Type i} {K : Type*}

theorem reads_bag (P R : Plan α) {xs ys : List α} (same : bag xs = bag ys) :
    bag (P.read xs) = bag (R.read ys) :=
  (P.read_perm xs).trans (same.trans (R.read_perm ys).symm)

variable [DecidableEq α]

/-- Every space plan survives an ordered move retaining the raw rows.
An ordered map, a queue and a stack can all use this move. -/
theorem ordered (P : Plan α) (read : List α → O) : StepLaw P P id Set.univ read := by
  constructor
  · intro xs ys _ same
    exact congrArg (read ∘ P.read) (show xs = ys from same)
  · intro xs ys _ same cmd
    obtain rfl : xs = ys := same
    exact ⟨Set.mem_univ _,rfl⟩

omit [DecidableEq α] in
private theorem append_same {xs ys : List α} (same : bag xs = bag ys) (x : α) :
    bag (xs ++ [x]) = bag (ys ++ [x]) := by
  unfold bag at *
  rw [coe_append_singleton,coe_append_singleton,same]

private theorem erase_same {xs ys : List α} (same : bag xs = bag ys) (x : α) :
    bag (xs.erase x) = bag (ys.erase x) := by
  unfold bag at *
  rw [← Multiset.coe_erase,← Multiset.coe_erase,same]

/-- Once the read is insensitive to the ordering of the rows, an
ordinary occurrence space needs only the engine's bag laws. -/
theorem occurrence_iff (read : List α → O) :
    StepLaw bagPlan bagPlan bag Set.univ read ↔
      ∀ xs ys, xs.Perm ys → read xs = read ys := by
  constructor
  · exact fun h xs ys p => h.reads xs ys (Set.mem_univ _) (Multiset.coe_eq_coe.mpr p)
  · intro invariant
    constructor
    · exact fun xs ys _ same => invariant xs ys (Multiset.coe_eq_coe.mp same)
    · intro xs ys _ same cmd
      refine ⟨Set.mem_univ _,?_⟩
      cases cmd with
      | add x => exact append_same same x
      | remove x => exact erase_same same x

/-- At every future edit, an explicit membership check and a
blind erase followed by append give the same occurrence counts. -/
theorem set_switch :
    StepLaw (setPlan (α := α)) obliviousSetPlan bag Set.univ bag := by
  constructor
  · exact fun _ _ _ same => reads_bag _ _ same
  · intro xs ys _ same cmd
    refine ⟨Set.mem_univ _,?_⟩
    cases cmd with
    | remove x => exact erase_same same x
    | add x =>
      change bag ((if x ∈ xs then [] else [Delta.append x]).foldl Delta.onList xs) =
        bag (ys.erase x ++ [x])
      by_cases mem : x ∈ xs
      · rw [ite_eq_left mem]
        change bag xs = bag (ys.erase x ++ [x])
        have there := (Multiset.coe_eq_coe.mp same).mem_iff.mp mem
        unfold bag at *
        rw [coe_append_singleton,← Multiset.coe_erase,
          Multiset.cons_erase (Multiset.mem_coe.mpr there),same]
      · have absent : x ∉ ys := fun h => mem ((Multiset.coe_eq_coe.mp same).mem_iff.mpr h)
        rw [ite_eq_right mem,List.erase_of_not_mem absent]
        exact append_same same x

/-- A deterministic priority read over arbitrary stores with the same
bag tolerates no unresolved ties between different rows. -/
theorem priority_iff (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r] :
    StepLaw (priorityPlan r) (priorityPlan r) bag Set.univ id ↔
      ∀ a b, r a b → r b a → a = b := by
  constructor
  · intro h a b ab ba
    have same := h.reads [a,b] [b,a] (Set.mem_univ _)
      (Multiset.coe_eq_coe.mpr (List.Perm.swap b a []))
    change List.insertionSort r [a,b] = List.insertionSort r [b,a] at same
    simp [List.insertionSort,ab,ba] at same
    exact same.1
  · intro antisymm
    constructor
    · intro xs ys _ same
      exact List.Perm.eq_of_pairwise (fun a b _ _ => antisymm a b)
        (List.pairwise_insertionSort r xs) (List.pairwise_insertionSort r ys)
        (Multiset.coe_eq_coe.mp (reads_bag (priorityPlan r) (priorityPlan r) same))
    · intro xs ys _ same cmd
      refine ⟨Set.mem_univ _,?_⟩
      cases cmd with
      | add x => exact append_same same x
      | remove x => exact erase_same same x

/-! ## Map policies on a populated space -/

def uniqueKeys (key : α → K) : Set (Multiset α) := {m | (m.map key).Nodup}

omit [DecidableEq α] in
theorem unique_iff (key : α → K) (xs : List α) :
    bag xs ∈ uniqueKeys key ↔ (xs.map key).Nodup := by
  simp [uniqueKeys,bag]

variable [DecidableEq K] {key : α → K} {ρ σ : Resolution key}

private theorem map_add {xs : List α} (keys : (xs.map key).Nodup)
    (ρ : Resolution key) (x : α) :
    edit (mapPlan key ρ) xs (.add x) = mapAdd key ρ.resolve xs x :=
  foldl_mapDeltas ρ.resolve (keys.of_map key) x

private theorem map_held (ρ : Resolution key) {xs : List α} (keys : (xs.map key).Nodup)
    {x y : α} (held : y ∈ xs) (same : key y = key x) :
    bag (edit (mapPlan key ρ) xs (.add x)) = ρ.resolve y x ::ₘ (bag xs).erase y := by
  rw [map_add keys,mapAdd_of_held ρ.resolve keys held same]
  exact coe_replace held _

private theorem unordered_held (ρ : Resolution key) {xs : List α} (keys : (xs.map key).Nodup)
    {x y : α} (held : y ∈ xs) (same : key y = key x) :
    bag (edit (unorderedMapPlan key ρ) xs (.add x)) = ρ.resolve y x ::ₘ (bag xs).erase y :=
  ((bag_carries (listEngine_logLaws.bagLaws (α := α))).one
    (unorderedMapPlan key ρ) xs (.add x)).symm.trans
      (unorderedMap_view_add_of_held listEngine_logLaws.bagLaws key ρ
        (state := xs) keys held same)

/-- The different physical updates have identical logical effects
precisely when their policies agree on collisions. The order of keys
is deliberately absent from the conclusion. -/
theorem map_switch_iff :
    StepLaw (mapPlan key ρ) (unorderedMapPlan key σ) bag (uniqueKeys key) bag ↔
      ∀ y x, key y = key x → ρ.resolve y x = σ.resolve y x := by
  constructor
  · intro valid y x hit
    have keys : ([y].map key).Nodup := by simp
    have same := (valid.edits [y] [y] ((unique_iff key _).mpr keys) rfl (.add x)).2
    rw [map_held ρ keys List.mem_cons_self hit,unordered_held σ keys List.mem_cons_self hit] at same
    exact (Multiset.cons_inj_left _).mp same
  · intro resolve
    constructor
    · exact fun _ _ _ same => reads_bag _ _ same
    · intro xs ys valid same cmd
      have keys := (unique_iff key xs).mp valid
      have keys' := (unique_iff key ys).mp (same ▸ valid)
      have perm := Multiset.coe_eq_coe.mp same
      cases cmd with
      | remove x =>
        refine ⟨?_,erase_same same x⟩
        exact (unique_iff key _).mpr (keys.sublist ((List.erase_sublist (a := x)).map key))
      | add x =>
        refine ⟨(unique_iff key _).mpr ?_,?_⟩
        · rw [map_add keys]
          exact mapAdd_keys_nodup ρ keys x
        · by_cases fresh : ∀ y ∈ xs, key y ≠ key x
          · have other : ∀ y ∈ ys, key y ≠ key x :=
              fun y hy => fresh y (perm.mem_iff.mpr hy)
            rw [map_add keys,mapAdd_of_fresh ρ.resolve fresh]
            unfold edit deltas unorderedMapPlan
            simp only [find?_key_eq_none.mpr other]
            exact append_same same x
          · obtain ⟨y,held,hit⟩ : ∃ y ∈ xs, key y = key x := by simpa using fresh
            rw [map_held ρ keys held hit,unordered_held σ keys' (perm.mem_iff.mp held) hit,
              resolve _ _ hit,same]

/-- Starting with the *current* rows of a map, every future query
bag is preserved even if the second engine keeps no insertion order. -/
theorem map_matches {E : Engine.{u, v} α} {F : Engine.{u, w} α}
    (ordered : E.LogLaws) (unordered : F.BagLaws) (ρ : Resolution key)
    {s : E.State} {t : F.State} (keys : ((E.rows s).map key).Nodup)
    (same : (E.rows s).Perm (F.rows t)) (commands : List (Command α))
    {β : Type*} (ask : α → List β) :
    matchView ask (bag (((mapPlan key ρ).over E).behaviourFrom s commands)) =
      matchView ask (bag (((unorderedMapPlan key ρ).over F).behaviourFrom t commands)) :=
  (map_switch_iff.mpr (fun _ _ _ => rfl)).matches ordered.bagLaws unordered (s := s) (t := t)
    ((unique_iff key _).mpr keys) (Multiset.coe_eq_coe.mpr same) commands ask

/-- Insertion-order observations impose a stronger requirement.
The erase-and-append implementation can replace a held row in place
only when there can be no following row with a different key. -/
theorem ordered_map_switch_iff :
    StepLaw (mapPlan key ρ) (unorderedMapPlan key σ) id
      {xs | (xs.map key).Nodup} id ↔
      ∀ y x, key y = key x → ρ.resolve y x = σ.resolve y x ∧
        (σ.resolve y x = y ∨ ∀ z, key z = key y) := by
  constructor
  · intro valid y x hit
    have keys : ([y].map key).Nodup := by simp
    have eq := (valid.edits [y] [y] keys rfl (.add x)).2
    have same := congrArg bag eq
    simp only [id_eq,map_held ρ keys List.mem_cons_self hit,
      unordered_held σ keys List.mem_cons_self hit] at same
    refine ⟨(Multiset.cons_inj_left _).mp same,?_⟩
    by_cases unchanged : σ.resolve y x = y
    · exact Or.inl unchanged
    · refine Or.inr fun z => ?_
      by_contra another
      have two : ([y,z].map key).Nodup := by simp [Ne.symm another]
      have ordered := (valid.edits [y,z] [y,z] two rfl (.add x)).2
      simp only [id_eq,map_add two,mapAdd_of_held ρ.resolve two List.mem_cons_self hit,
        List.replace_cons_self] at ordered
      change [ρ.resolve y x,z] = (resolveDeltas σ.resolve
        ([y,z].find? fun a => decide (key a = key x)) x).foldl Delta.onList [y,z] at ordered
      simp [hit,resolveDeltas,unchanged,Delta.onList] at ordered
      exact another ((congrArg key ordered.1.symm).trans
        ((ρ.key_resolve y x hit).trans hit.symm))
  · intro collide
    constructor
    · exact fun _ _ _ same => same
    · intro xs ys valid same cmd
      obtain rfl : xs = ys := same
      have keys : (xs.map key).Nodup := valid
      cases cmd with
      | remove x => exact ⟨keys.sublist (List.erase_sublist.map key),rfl⟩
      | add x =>
        simp only [id_eq,map_add keys,Set.mem_ofPred_eq]
        refine ⟨mapAdd_keys_nodup ρ keys x,?_⟩
        change mapAdd key ρ.resolve xs x =
          (resolveDeltas σ.resolve (xs.find? fun a => decide (key a = key x)) x).foldl
            Delta.onList xs
        unfold mapAdd
        cases found : xs.find? (fun a => decide (key a = key x)) with
        | none => rfl
        | some y =>
          obtain ⟨mem,hit⟩ := find?_key_eq_some found
          obtain ⟨agree,simple⟩ := collide y x hit
          by_cases held : σ.resolve y x = y
          · simp [resolveDeltas,agree,held,replace_self]
          · have all := simple.resolve_left held
            have single : xs = [y] := by
              obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
              have only (z : α) (h : z ∈ pre ++ y :: post) : z = y :=
                List.inj_on_of_nodup_map keys h mem (all z)
              have uniq := keys.of_map key
              cases pre with
              | cons z zs =>
                have eq : z = y := only z List.mem_cons_self
                subst z
                simp at uniq
              | nil =>
                cases post with
                | nil => rfl
                | cons z zs =>
                  have eq : z = y := only z (by simp)
                  subst z
                  simp at uniq
            rw [single]
            simp [resolveDeltas,agree,held,Delta.onList]

/-- In particular, replacing instead of retaining a held value is
compatible with insertion order only at the two extreme key maps. -/
theorem ordered_replace_iff (key : α → K) :
    StepLaw (mapPlan key (.replace key)) (unorderedMapPlan key (.replace key)) id
      {xs | (xs.map key).Nodup} id ↔
      Function.Injective key ∨ ∀ a b, key a = key b := by
  rw [ordered_map_switch_iff]
  constructor
  · intro h
    by_cases singles : Function.Injective key
    · exact Or.inl singles
    · unfold Function.Injective at singles
      push Not at singles
      obtain ⟨y,x,same,diff⟩ := singles
      have all := (h y x same).2.resolve_left (Ne.symm diff)
      exact Or.inr fun a b => (all a).trans (all b).symm
  · rintro (singles|all) y x same
    · exact ⟨rfl,.inl (singles same).symm⟩
    · exact ⟨rfl,.inr fun z => all z y⟩

end Mettapedia.Languages.MeTTa.SpacePlanBasis
