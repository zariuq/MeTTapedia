module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StableCountRuns

/-! # Finite observable count modes without a bound on the space
For an exact equality at n, n+1 is the first indistinguishable large
count. For a lower bound at n, n itself suffices. Input multiplicities
also contribute thresholds. Only keys actually observed by guards are
enumerated; all other populations remain arbitrary. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardModes
open StableCountGuards (Guard watched eligible residual balanced)
open StableCountRuns (Law Bag Bare Full ConfluentAt)
open Mettapedia.Logic.Relation (Confluent)
variable {A : Type} [DecidableEq A]

def cutoff (a : A) : Guard A → Nat
  | .yes => 0
  | .exactly b n => if b = a then n+1 else 0
  | .atLeast b n => if b = a then n else 0
  | .not g => cutoff a g
  | .both g h | .either g h => max (cutoff a g) (cutoff a h)

def clip (cap env : A → Nat) (a : A) := min (env a) (cap a)

theorem guard_clip (g : Guard A) (env cap : A → Nat) (high : ∀ a, cutoff a g ≤ cap a) :
    g.eval (clip cap env) = g.eval env := by
  induction g with
  | yes => rfl
  | exactly a n =>
    have enough : n+1 ≤ cap a := by simpa [cutoff] using high a
    apply Bool.eq_iff_iff.mpr; simp only [Guard.eval,clip,decide_eq_true_eq]
    exact ⟨fun h => by have := of_decide_eq_true h; omega,fun h => by apply decide_eq_true; omega⟩
  | atLeast a n =>
    have enough : n ≤ cap a := by simpa [cutoff] using high a
    apply Bool.eq_iff_iff.mpr; simp only [Guard.eval,clip,decide_eq_true_eq]
    exact ⟨fun h => by have := of_decide_eq_true h; omega,fun h => by apply decide_eq_true; omega⟩
  | not g ih => exact congrArg Bool.not (ih high)
  | both g h l r =>
    exact congrArg₂ Bool.and (l (fun a => (Nat.le_max_left ..).trans (high a))) (r (fun a => (Nat.le_max_right ..).trans (high a)))
  | either g h l r =>
    exact congrArg₂ Bool.or (l (fun a => (Nat.le_max_left ..).trans (high a))) (r (fun a => (Nat.le_max_right ..).trans (high a)))

def limit (rs : List (Law A)) (a : A) :=
  ((rs.map (fun r => max (cutoff a r.guard) ((PositiveBagOverlaps.lower r.body).1.count a))).max?).getD 0

theorem limits (rs : List (Law A)) (r : Law A) (hr : r ∈ rs) (a : A) :
    cutoff a r.guard ≤ limit rs a ∧ (PositiveBagOverlaps.lower r.body).1.count a ≤ limit rs a := by
  have above : max (cutoff a r.guard) ((PositiveBagOverlaps.lower r.body).1.count a) ≤ limit rs a :=
    List.le_max?_getD_of_mem (List.mem_map.mpr ⟨r,hr,rfl⟩)
  exact ⟨(Nat.le_max_left ..).trans above,(Nat.le_max_right ..).trans above⟩

theorem eligible_clip (rs : List (Law A)) (r : Law A) (hr : r ∈ rs) (env : A → Nat) :
    eligible (watched rs) (clip (limit rs) env) r = eligible (watched rs) env r := by
  unfold eligible
  rw [guard_clip _ _ _ (fun a => (limits rs r hr a).1)]
  congr 1
  apply List.all_congr rfl
  intro a
  have bound := (limits rs r hr a).2
  apply Bool.eq_iff_iff.mpr; simp only [clip,decide_eq_true_eq]
  exact ⟨fun h => by have := of_decide_eq_true h; omega,fun h => by apply decide_eq_true; omega⟩

theorem same_program (rs : List (Law A)) (env obs : A → Nat)
    (mode : ∀ a ∈ watched rs, obs a = clip (limit rs) env a) : residual rs obs = residual rs env := by
  unfold residual; congr 1; apply List.filter_congr
  intro r hr
  rw [← eligible_clip rs r hr env]; unfold eligible
  rw [r.guard.eval_congr (fun a h => mode a (StableCountGuards.covered rs r hr a h))]
  congr 1; apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq]
  exact forall₂_congr fun a ha => by rw [mode a ha]

def banks (cap : A → Nat) : List A → List (Bag A)
  | [] => [0]
  | a::xs => (List.range (cap a+1)).flatMap fun n => (banks cap xs).map fun rest => Multiset.replicate n a + rest

def representative (env cap : A → Nat) : List A → Bag A
  | [] => 0
  | a::xs => Multiset.replicate (clip cap env a) a + representative env cap xs

omit [DecidableEq A] in
theorem represented (env cap : A → Nat) (xs : List A) : representative env cap xs ∈ banks cap xs := by
  induction xs with
  | nil => simp [banks,representative]
  | cons a xs ih =>
    exact List.mem_flatMap.mpr ⟨clip cap env a,List.mem_range.mpr (by unfold clip; omega),List.mem_map.mpr ⟨_,ih,rfl⟩⟩

private theorem outside (env cap : A → Nat) (xs : List A) (a : A) (absent : a ∉ xs) :
    (representative env cap xs).count a = 0 := by
  induction xs with
  | nil => simp [representative]
  | cons b xs ih =>
    have ne : b ≠ a := by rintro rfl; exact absent (.head _)
    simp [representative,Multiset.count_add,Multiset.count_replicate,ne,ih (fun h => absent (.tail _ h))]

theorem representative_count (env cap : A → Nat) (xs : List A) (nd : xs.Nodup) (a : A) (mem : a ∈ xs) :
    (representative env cap xs).count a = clip cap env a := by
  induction xs with
  | nil => cases mem
  | cons b xs ih =>
    obtain ⟨no,unique⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl|inside
    · simp [representative,Multiset.count_add,outside env cap xs a no]
    · have ne : b ≠ a := fun e => no (e ▸ inside)
      simp [representative,Multiset.count_add,Multiset.count_replicate,ne,ih unique inside]

/-- A representative of an actual inventory only removes members. -/
theorem representative_le (s : Bag A) (cap : A → Nat) (xs : List A) (nd : xs.Nodup) :
    representative s.count cap xs ≤ s := by
  apply Multiset.le_iff_count.mpr
  intro a
  by_cases mem : a ∈ xs
  · rw [representative_count _ _ _ nd a mem]
    exact Nat.min_le_left ..
  · rw [outside _ _ _ a mem]
    exact Nat.zero_le _

omit [DecidableEq A] in
/-- The finite guard agenda is a product of the per-key ranges. -/
theorem banks_length (cap : A → Nat) (keys : List A) :
    (banks cap keys).length = (keys.map (fun k => cap k + 1)).prod := by
  induction keys with
  | nil => rfl
  | cons a rest ih =>
    rw [banks,List.length_flatMap,List.map_cons,List.prod_cons]
    simp [ih]

def modes (rs : List (Law A)) := banks (limit rs) (watched rs)

theorem covers (rs : List (Law A)) (env : A → Nat) :
    ∃ b ∈ modes rs, residual rs b.count = residual rs env :=
  ⟨_,represented env _ _,same_program rs _ _ (representative_count env _ _ (List.nodup_dedup _) )⟩

theorem all_modes (rs : List (Law A)) (ok : balanced rs = true) :
    (∀ m ∈ modes rs, Confluent (Bare rs m.count)) ↔ Confluent (Full rs) := by
  constructor
  · intro all s l r left right
    obtain ⟨m,mem,eq⟩ := covers rs s.count
    have conf := all m mem
    change Confluent (GroundBagConfluence.Step (residual rs m.count)) at conf
    rw [eq] at conf
    exact (StableCountRuns.mode_exact rs ok s).mp conf s l r (fun _ _ => rfl) left right
  · intro conf m _; apply (StableCountRuns.mode_exact rs ok m).mpr
    exact fun s l r _ => conf s l r

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardModes
