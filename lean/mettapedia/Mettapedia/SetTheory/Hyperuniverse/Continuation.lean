module

public import Mettapedia.SetTheory.Hyperuniverse.Observation
public import Mettapedia.SetTheory.Hyperuniverse.Continuum

/-!
# Continuations of a finite membership observation

Filling every unresolved leaf with the same hyperset is uniform
substitution in a finite powerset tree. Distinct siblings cannot
collapse during substitution: projecting back recovers the old child.
This observation applies even when the children form sets, not lists.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.Continuation

open Set TopologicalSpace TopologicalSpace.Compacts
open Mettapedia.TypeTheory.MaterialSets.Hypersets

universe u

/-- A path reaches the unresolved frontier. -/
def live : (n : ℕ) → Stage n → Prop
  | 0, _ => True
  | n+1, s => ∃ a ∈ (s : Set (Stage n)), live n a

/-- Interpret the frontier by any one material set. -/
noncomputable def fill (x : HSet.{u}) : (n : ℕ) → Stage n → HSet.{u}
  | 0, _ => x
  | n+1, s => HSet.range fun i : ULift.{u} ↥(s : Set (Stage n)) =>
      HSet.Presentation.choice.graph (fill x n i.down.val)

theorem mem_fill {x y : HSet.{u}} {n : ℕ} {s : Stage (n+1)} :
    y ∈ fill x (n+1) s ↔ ∃ a ∈ (s : Set (Stage n)), fill x n a = y := by
  simp only [fill, HSet.mem_range, HSet.Presentation.choice.mk_graph]
  exact ⟨fun ⟨i,e⟩ => ⟨i.down.val,i.down.property,e⟩,
    fun ⟨a,h,e⟩ => ⟨⟨⟨a,h⟩⟩,e⟩⟩

theorem recover (x : HSet.{u}) (n : ℕ) (s : Stage n) :
    shadowAt (fill x n s) n = s := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    apply Compacts.ext
    ext a
    rw [mem_shadowAt]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨b,hb,rfl⟩ := mem_fill.mp hy
      rwa [ih]
    · exact fun h => ⟨_,mem_fill.mpr ⟨a,h,rfl⟩,ih a⟩

theorem identified_iff (n : ℕ) (x : HSet.{u}) :
    IdentifiedAt n x ↔ ¬ live n (shadowAt x n) := by
  induction n generalizing x with
  | zero => exact iff_of_false (not_identifiedAt_zero _) (by simp [live])
  | succ n ih =>
    rw [identifiedAt_succ, live]
    constructor
    · rintro closed ⟨a,ha,openA⟩
      obtain ⟨y,hy,rfl⟩ := mem_shadowAt.mp ha
      exact (ih y).mp (closed y hy) openA
    · exact fun h y hy => (ih y).mpr fun openY => h ⟨_,mem_shadowAt.mpr ⟨y,hy,rfl⟩,openY⟩

theorem recover_child {n : ℕ} {a b : Stage n} {x y : HSet.{u}}
    (e : fill x n a = fill y n b) : a = b := by
  rw [← recover x n a, e, recover]

/-- Distinct old children are still distinct at every finer resolution. -/
theorem recover_child_at {n k : ℕ} {a b : Stage n} {x y : HSet.{u}}
    (e : shadowAt (fill x n a) (k+n) = shadowAt (fill y n b) (k+n)) :
    a = b := by
  have le : n ≤ k+n := Nat.le_add_left _ _
  have small := congrArg (fun t => below (k+n) t n le) e
  change below _ (proj _ (shadow _)) _ _ = below _ (proj _ (shadow _)) _ _ at small
  rw [proj_below, proj_below] at small
  exact (recover x n a).symm.trans (small.trans (recover y n b))

/-- The extra observation depth is exact. One live tip suffices to
distinguish the two fillings precisely as far as the added budget allows. -/
theorem test (x y : HSet.{u}) (k n : ℕ) (s : Stage n) :
    shadowAt (fill x n s) (k+n) = shadowAt (fill y n s) (k+n) ↔
      (live n s → shadowAt x k = shadowAt y k) := by
  induction n with
  | zero => simp [fill, live]
  | succ n ih =>
    rw [← Nat.add_assoc, live]
    constructor
    · rintro same ⟨a,ha,go⟩
      have inside : shadowAt (fill x n a) (k+n) ∈
          (shadowAt (fill x (n+1) s) (k+n+1) : Set (Stage (k+n))) :=
        mem_shadowAt.mpr ⟨_,mem_fill.mpr ⟨a,ha,rfl⟩,rfl⟩
      rw [same] at inside
      obtain ⟨w,hw,e⟩ := mem_shadowAt.mp inside
      obtain ⟨b,_,rfl⟩ := mem_fill.mp hw
      obtain rfl := recover_child_at e
      exact (ih _).mp e.symm go
    · intro agree
      apply Compacts.ext
      ext t
      rw [mem_shadowAt, mem_shadowAt]
      constructor
      · rintro ⟨w,hw,rfl⟩
        obtain ⟨a,ha,rfl⟩ := mem_fill.mp hw
        exact ⟨_,mem_fill.mpr ⟨a,ha,rfl⟩,((ih a).mpr fun l => agree ⟨a,ha,l⟩).symm⟩
      · rintro ⟨w,hw,rfl⟩
        obtain ⟨a,ha,rfl⟩ := mem_fill.mp hw
        exact ⟨_,mem_fill.mpr ⟨a,ha,rfl⟩,(ih a).mpr fun l => agree ⟨a,ha,l⟩⟩

/-- Extensional equality of sets does not destroy this information,
even for two fillings that agree at every finite stage. -/
theorem fill_eq_iff (x y : HSet.{u}) (n : ℕ) (s : Stage n) :
    fill x n s = fill y n s ↔ (live n s → x = y) := by
  constructor
  · induction n with
    | zero => exact fun h _ => h
    | succ n ih =>
      rintro same ⟨a,ha,go⟩
      have inside : fill x n a ∈ fill x (n+1) s := mem_fill.mpr ⟨a,ha,rfl⟩
      rw [same] at inside
      obtain ⟨b,_,e⟩ := mem_fill.mp inside
      obtain rfl := recover_child e
      exact ih _ e.symm go
  · intro h
    by_cases closed : live n s
    · rw [h closed]
    · have unique : IdentifiedAt n (fill y n s) := by
        rw [identified_iff, recover]; exact closed
      exact unique _ ((recover x n s).trans (recover y n s).symm)

/-- The same substitution on coherent observers, not just material sets. -/
noncomputable def act (n : ℕ) (s : Stage n) (p : N) : N :=
  shadow (fill (decorateN p) n s)

theorem at_origin (n : ℕ) (s : Stage n) (p : N) : proj n (act n s p) = s :=
  recover _ _ _

theorem at_extra (n : ℕ) (s : Stage n) (k : ℕ) (p q : N) :
    proj (k+n) (act n s p) = proj (k+n) (act n s q) ↔
      (live n s → proj k p = proj k q) := by
  have e := test (decorateN p) (decorateN q) k n s
  change _ ↔ (live n s → proj k (shadow (decorateN p)) = proj k (shadow (decorateN q))) at e
  rwa [shadow_decorateN,shadow_decorateN] at e

theorem act_injective {n : ℕ} {s : Stage n} (hs : live n s) :
    Function.Injective (act n s) := by
  intro p q eq
  exact N.ext (funext fun k => (at_extra n s k p q).mp (congrArg (proj (k+n)) eq) hs)

theorem act_continuous (n : ℕ) (s : Stage n) : Continuous (act n s) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro k
  change Continuous (proj k ∘ act n s)
  let _ : DiscreteTopology (Stage k) := Finite.instDiscreteTopology
  refine (continuous_iff_finite_observation _).mpr ⟨k,proj k ∘ act n s ∘ stagePoint k,?_⟩
  funext p
  have eq := (at_extra n s k p (stagePoint k (proj k p))).mpr
    (fun _ => (stagePoint_proj _ _).symm)
  have le : k ≤ k+n := Nat.le_add_right _ _
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      ← proj_below _ (k+n) _ le, eq, proj_below]

theorem act_embedding {n : ℕ} {s : Stage n} (hs : live n s) :
    Topology.IsClosedEmbedding (act n s) :=
  (act_continuous n s).isClosedEmbedding (act_injective hs)

/-- The possible complete threads of a given finite report. -/
def fibre (n : ℕ) (s : Stage n) := {q : N | proj n q = s}

theorem unique {n : ℕ} {s : Stage n} (hs : ¬ live n s) :
    fibre n s = {act n s emptyThread} := by
  let x := fill (decorateN emptyThread) n s
  have terminal : IdentifiedAt n x := by rw [identified_iff, show shadowAt x n = s from recover ..]; exact hs
  ext q
  exact ⟨fun h => (isolated_at_iff n x).mpr terminal q
    (Eq.trans h (at_origin n s emptyThread).symm),
    fun e => (mem_singleton_iff.mp e).symm ▸ at_origin n s emptyThread⟩

theorem continuum {n : ℕ} {s : Stage n} (hs : live n s) :
    Cardinal.mk ↥(fibre n s) = Cardinal.continuum := by
  let f : N → ↥(fibre n s) := fun p => ⟨act n s p,at_origin n s p⟩
  have inj : Function.Injective f :=
    fun _ _ h => act_injective hs (congrArg Subtype.val h)
  rw [← mk_carrier]
  exact le_antisymm (Cardinal.mk_le_of_injective Subtype.val_injective)
    (Cardinal.mk_le_of_injective inj)

/-- A nontrivial fibre branches already at the *very next* question.
The two witnesses are independent of the particular shape of the view. -/
theorem one_more (n : ℕ) (s : Stage n) :
    live n s ↔ ∃ p ∈ fibre n s, ∃ q ∈ fibre n s, proj (n+1) p ≠ proj (n+1) q := by
  constructor
  · intro hs
    refine ⟨_,at_origin n s emptyThread,_,at_origin n s fullThread,?_⟩
    rw [Nat.add_comm n 1]
    exact fun e => stage_one_bot_ne_top ((at_extra n s 1 _ _).mp e hs)
  · rintro ⟨p,hp,q,hq,ne⟩
    by_contra absent
    rw [unique absent] at hp hq
    exact ne (congrArg (proj (n+1)) ((mem_singleton_iff.mp hp).trans (mem_singleton_iff.mp hq).symm))

/-- Uniform substitution is not enumeration. A nonempty root can hide
two children that first look different after the next observation. -/
theorem misses_split {z a b : HSet.{u}} (ha : a ∈ z) (hb : b ∈ z)
    (diff : shadowAt a 1 ≠ shadowAt b 1) (x : HSet.{u}) :
    shadowAt z 2 ≠ shadowAt (fill x 1 (shadowAt z 1)) 2 := by
  intro same
  have one (w : HSet.{u}) (hw : w ∈ z) : shadowAt w 1 = shadowAt x 1 := by
    have mem : shadowAt w 1 ∈ (shadowAt z 2 : Set (Stage 1)) :=
      mem_shadowAt.mpr ⟨w,hw,rfl⟩
    rw [same] at mem
    obtain ⟨y,hy,e⟩ := mem_shadowAt.mp mem
    obtain ⟨c,_,rfl⟩ := mem_fill.mp hy
    exact e.symm
  exact diff ((one a ha).trans (one b hb).symm)

theorem split_example (x : HSet.{u}) :
    let z : HSet.{u} := insert ∅ {HSet.quineAtom}
    shadowAt z 2 ≠ shadowAt (fill x 1 (shadowAt z 1)) 2 := by
  intro z
  have ha : (∅ : HSet.{u}) ∈ z := HSet.mem_insert_iff.mpr (Or.inl rfl)
  have hb : HSet.quineAtom ∈ z :=
    HSet.mem_insert_iff.mpr (Or.inr (HSet.mem_singleton_self _))
  apply misses_split ha hb _ x
  intro same
  have h : shadowAt (HSet.quineAtom.{u}) 0 ∈
      (shadowAt (HSet.quineAtom.{u}) 1 : Set (Stage 0)) :=
    mem_shadowAt.mpr ⟨_,HSet.mem_quineAtom.mpr rfl,rfl⟩
  rw [← same] at h
  obtain ⟨w,hw,_⟩ := mem_shadowAt.mp h
  exact HSet.notMem_empty w hw

end Mettapedia.SetTheory.Hyperuniverse.Continuation

