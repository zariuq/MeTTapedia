module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardModes

/-! # One symbolic count for each interval visible to the program
The reference cutoff is finite but may be unnecessarily large. The
boundary method does not enumerate every integer below a threshold or
expand a count into duplicate occurrences. It partitions only by the
observations made by the rules, not by the storage representation. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardBoundaries
open StableCountGuards (Guard watched eligible residual balanced)
open StableCountRuns (Law Bare Full)
open Mettapedia.Logic.Relation (Confluent)
variable {A : Type} [DecidableEq A]

def marks (a : A) : Guard A → List Nat
  | .yes => []
  | .exactly b n => if b = a then [n,n+1] else []
  | .atLeast b n => if b = a then [n] else []
  | .not g => marks a g
  | .both g h | .either g h => marks a g ++ marks a h

def boundaries (rs : List (Law A)) (a : A) :=
  (0 :: rs.flatMap (fun r => (PositiveBagOverlaps.lower r.body).1.count a :: marks a r.guard)).dedup

def floor : List Nat → Nat → Nat
  | [],_ => 0
  | x::xs,n => if x ≤ n then max x (floor xs n) else floor xs n

theorem floor_le (xs : List Nat) (n : Nat) : floor xs n ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih => unfold floor; split <;> omega

theorem sees (xs : List Nat) (n t : Nat) (mem : t ∈ xs) : t ≤ floor xs n ↔ t ≤ n := by
  refine ⟨fun h => h.trans (floor_le xs n),?_⟩
  intro le; induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|inside
    · simp [floor,le]
    · have h := ih inside; unfold floor; split <;> omega

theorem floor_mem (xs : List Nat) (n : Nat) : floor xs n = 0 ∨ floor xs n ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    unfold floor; split
    · by_cases h : floor xs n ≤ x
      · rw [Nat.max_eq_left h]; exact Or.inr (.head _)
      · rw [Nat.max_eq_right (by omega)]; exact ih.imp_right (List.mem_cons_of_mem x)
    · exact ih.imp_right (List.mem_cons_of_mem x)

/-- The representative is the coarsest key for these primitive threshold
observations. Composite rules may observe strictly less. -/
theorem floor_exact (xs : List Nat) (x y : Nat) :
    floor xs x = floor xs y ↔ ∀ n ∈ xs, (n ≤ x ↔ n ≤ y) := by
  constructor
  · intro eq n h; rw [← sees xs x n h,← sees xs y n h,eq]
  · intro same
    have le (u v : Nat) (imp : ∀ n ∈ xs, n ≤ u → n ≤ v) : floor xs u ≤ floor xs v := by
      rcases floor_mem xs u with eq|hit
      · rw [eq]; exact Nat.zero_le _
      · exact (sees xs v _ hit).mpr (imp _ hit (floor_le ..))
    exact Nat.le_antisymm (le x y (fun n h => (same n h).mp)) (le y x (fun n h => (same n h).mpr))

theorem guard_exact (g : Guard A) {x y : A → Nat} (same : ∀ a n, n ∈ marks a g → (n ≤ x a ↔ n ≤ y a)) :
    g.eval x = g.eval y := by
  induction g with
  | yes => rfl
  | exactly a n =>
    have l := same a n (by simp [marks]); have h := same a (n+1) (by simp [marks])
    apply Bool.eq_iff_iff.mpr; simp only [Guard.eval,decide_eq_true_eq]; omega
  | atLeast a n =>
    apply Bool.eq_iff_iff.mpr; simpa [Guard.eval] using same a n (by simp [marks])
  | not g ih => exact congrArg Bool.not (ih same)
  | both g h l r =>
    exact congrArg₂ Bool.and (l (fun _ _ m => same _ _ (List.mem_append_left _ m))) (r (fun _ _ m => same _ _ (List.mem_append_right _ m)))
  | either g h l r =>
    exact congrArg₂ Bool.or (l (fun _ _ m => same _ _ (List.mem_append_left _ m))) (r (fun _ _ m => same _ _ (List.mem_append_right _ m)))

private theorem key_of_mark (g : Guard A) {a n} (mem : n ∈ marks a g) : a ∈ g.keys := by
  induction g with
  | yes => cases mem
  | exactly b n => by_cases h : b = a <;> simp_all [marks,Guard.keys]
  | atLeast b n => by_cases h : b = a <;> simp_all [marks,Guard.keys]
  | not g ih => exact ih mem
  | both g h l r => exact List.mem_append.mpr ((List.mem_append.mp mem).imp l r)
  | either g h l r => exact List.mem_append.mpr ((List.mem_append.mp mem).imp l r)

theorem same_program (rs : List (Law A)) {x y : A → Nat}
    (same : ∀ a ∈ watched rs, ∀ n ∈ boundaries rs a, n ≤ x a ↔ n ≤ y a) : residual rs x = residual rs y := by
  unfold residual; congr 1; apply List.filter_congr; intro r hr
  have member (a n) (h : n ∈ (PositiveBagOverlaps.lower r.body).1.count a :: marks a r.guard) :
      n ∈ boundaries rs a := by
    unfold boundaries; rw [List.mem_dedup]; exact .tail _ (List.mem_flatMap.mpr ⟨r,hr,h⟩)
  have eg := guard_exact r.guard (fun a n h => same a (StableCountGuards.covered _ _ hr a (key_of_mark _ h)) n (member _ _ (.tail _ h)))
  unfold eligible; rw [eg]; congr 1; apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq]
  exact forall₂_congr fun a ha => same a ha _ (member _ _ (.head _))

abbrev Mode (A : Type) := List (A × Nat)
def value (m : Mode A) (a : A) := (m.lookup a).getD 0

def choices (rs : List (Law A)) : List A → List (Mode A)
  | [] => [[]]
  | a::xs => (boundaries rs a).flatMap fun n => (choices rs xs).map ((a,n)::·)

def modes (rs : List (Law A)) := choices rs (watched rs)

theorem cost (rs : List (Law A)) (xs : List A) :
    (choices rs xs).length = (xs.map (fun a => (boundaries rs a).length)).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [choices,List.length_flatMap,ih]

private theorem represents (rs : List (Law A)) (env : A → Nat) (xs : List A) :
    xs.map (fun a => (a,floor (boundaries rs a) (env a))) ∈ choices rs xs := by
  induction xs with
  | nil => simp [choices]
  | cons a xs ih =>
    have belongs : floor (boundaries rs a) (env a) ∈ boundaries rs a := by
      rcases floor_mem (boundaries rs a) (env a) with eq|hit
      · rw [eq]; simp [boundaries]
      · exact hit
    exact List.mem_flatMap.mpr ⟨_,belongs,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

private theorem lookup_assignment (f : A → Nat) (xs : List A) (a : A) (h : a ∈ xs) :
    value (xs.map (fun x => (x,f x))) a = f a := by
  induction xs with
  | nil => cases h
  | cons b xs ih =>
    by_cases same : a = b
    · subst b; simp [value]
    · have diff : (a == b) = false := by simpa using same
      simpa only [value,List.map_cons,List.lookup_cons,diff] using ih ((List.mem_cons.mp h).resolve_left same)

theorem covers (rs : List (Law A)) (env : A → Nat) :
    ∃ m ∈ modes rs, residual rs (value m) = residual rs env := by
  refine ⟨_,represents rs env _,same_program rs ?_⟩
  intro a ha n hn; rw [lookup_assignment _ _ a ha]; exact sees _ _ _ hn

/-- Expanding a symbolic component into occurrences is only needed to
display or run a concrete counterexample, never for a successful check. -/
def materialize (rs : List (Law A)) (m : Mode A) : Multiset A :=
  CountGuardModes.representative (value m) (value m) (watched rs)

theorem materialize_counts (rs : List (Law A)) (m : Mode A) :
    StableCountGuards.Agrees (watched rs) (value m) (materialize rs m) := by
  intro a ha
  have nd : (watched rs).Nodup := List.nodup_dedup _
  have eq := CountGuardModes.representative_count (value m) (value m) (watched rs) nd a ha
  simpa only [materialize,CountGuardModes.clip,Nat.min_self] using eq.symm

theorem all_modes (rs : List (Law A)) (ok : balanced rs = true) :
    (∀ m ∈ modes rs, Confluent (Bare rs (value m))) ↔ Confluent (Full rs) := by
  rw [← CountGuardModes.all_modes rs ok]
  constructor
  · intro sparse bank hb; obtain ⟨m,hm,eq⟩ := covers rs bank.count
    change Confluent (GroundBagConfluence.Step _); rw [← eq]; exact sparse _ hm
  · intro dense m hm; obtain ⟨bank,hb,eq⟩ := CountGuardModes.covers rs (value m)
    change Confluent (GroundBagConfluence.Step _); rw [← eq]; exact dense _ hb

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardBoundaries
