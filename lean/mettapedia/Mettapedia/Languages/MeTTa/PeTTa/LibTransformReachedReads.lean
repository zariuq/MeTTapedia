module

public import Mettapedia.Languages.MeTTa.PeTTa.LibTransformJointQueries

/-!
# The lookups reached by a PeTTa conjunction

Reading all rows for each pattern suffices to reconstruct the joint matches
(`jointIn_observed`). Here the next pattern is asked only under substitutions
actually returned by the preceding ones. A lookup with no answer still counts.

Two stores agree on these lookups from the first store exactly when every
prefix of the conjunction gives the same ordered answers, with repetitions.
The final answers alone do not characterize this agreement.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.LibTransform

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom)
open LibTransformStep (meets jointIn_observed)

/-- Each visit to a pattern, with its incoming bindings. -/
def jointReads (s : Store) : Subst → List Atom → List (Subst × Atom)
  | _, [] => []
  | σ, p :: ps =>
      (σ, p) :: (matchesIn s σ p).flatMap fun r => jointReads s r.1 ps

/-- A check of only the earlier run is enough, even for the order and
multiplicities of the lookups in the later run. -/
theorem jointReads_stable (s t : Store) (σ : Subst) (ps : List Atom)
    (same : ∀ k ∈ jointReads s σ ps, matchesIn t k.1 k.2 = matchesIn s k.1 k.2) :
    jointReads t σ ps = jointReads s σ ps ∧ jointIn t σ ps = jointIn s σ ps := by
  induction ps generalizing σ with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    rw [jointReads] at same
    have head : matchesIn t σ p = matchesIn s σ p := same _ (List.mem_cons_self ..)
    have tail (r) (hr : r ∈ matchesIn s σ p) :=
      ih r.1 fun k hk => same k (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hk⟩))
    simp only [jointReads, jointIn, head]
    exact ⟨congrArg (List.cons _) (List.flatMap_congr fun r hr => (tail r hr).1),
      List.flatMap_congr fun r hr => by rw [(tail r hr).2]⟩

private theorem copies_injective {α : Type} {n : ℕ} (hn : 0 < n) {a b : List α}
    (eq : (List.replicate n a).flatten = (List.replicate n b).flatten) : a = b := by
  have length (xs : List α) (k : ℕ) :
      (List.replicate k xs).flatten.length = k * xs.length := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
  have sizes := congrArg List.length eq
  rw [length, length] at sizes
  have same := Nat.eq_of_mul_eq_mul_left hn sizes
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ k =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons] at eq
    exact List.append_inj_left eq same

private def afterRow (a : Atom) : Subst × List Atom → Option (Subst × List Atom)
  | (_, []) => none
  | (σ, b :: bs) => if b = a then some (σ, bs) else none

/-- Each occurrence of the first row contributes the very same list of
continuations. Its atom determines the extended substitution. -/
private theorem afterRow_jointIn {s : Store} {σ : Subst} {p : Atom} {r : Subst × Atom}
    (hr : r ∈ matchesIn s σ p) (ps : List Atom) :
    (jointIn s σ (p :: ps)).filterMap (afterRow r.2) =
      (List.replicate ((matchesIn s σ p).countP fun v => decide (v.2 = r.2))
        (jointIn s r.1 ps)).flatten := by
  have fixed (v) (hv : v ∈ matchesIn s σ p) (same : v.2 = r.2) : v.1 = r.1 := by
    have h := (mem_matchesIn.mp hv).2
    rw [same, (mem_matchesIn.mp hr).2] at h
    exact (Option.some.inj h).symm
  rw [jointIn, List.filterMap_flatMap]
  generalize matchesIn s σ p = rows at fixed ⊢
  induction rows with
  | nil => simp
  | cons v vs ih =>
    have tail := ih fun u hu => fixed u (List.mem_cons_of_mem _ hu)
    rw [List.flatMap_cons, tail, List.countP_cons, List.filterMap_map]
    by_cases h : v.2 = r.2
    · have hσ := fixed v (List.mem_cons_self ..) h
      simp [afterRow, h, hσ, List.replicate_succ]
    · simp [Function.comp_def, afterRow, h]

private theorem joint_one (s : Store) (σ : Subst) (p : Atom) :
    ((jointIn s σ [p]).filterMap fun r =>
      r.2.head?.map fun a => (r.1, a)) = matchesIn s σ p := by
  rw [jointIn, List.filterMap_flatMap]
  induction matchesIn s σ p with
  | nil => rfl
  | cons r rs ih => rw [List.flatMap_cons, ih]; rfl

/-- The order and multiplicity of the joint answers at every prefix
determine exactly what the reached lookups asked for and received. -/
theorem jointReads_iff_prefixes (s t : Store) (σ : Subst) (ps : List Atom) :
    (∀ k ∈ jointReads s σ ps, matchesIn t k.1 k.2 = matchesIn s k.1 k.2) ↔
      ∀ qs, qs <+: ps → jointIn t σ qs = jointIn s σ qs := by
  induction ps generalizing σ with
  | nil => simp [jointReads, List.prefix_nil, jointIn]
  | cons p ps ih =>
    constructor
    · intro same qs hq
      rcases List.prefix_cons_iff.mp hq with rfl | ⟨tail, rfl, ht⟩
      · rfl
      rw [jointReads] at same
      have head : matchesIn t σ p = matchesIn s σ p := same _ (List.mem_cons_self ..)
      rw [jointIn, jointIn, head]
      refine List.flatMap_congr fun r hr => ?_
      have rest := (ih r.1).mp (fun k hk =>
        same k (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hk⟩))) tail ht
      rw [rest]
    · intro prefixes
      have head : matchesIn t σ p = matchesIn s σ p := by
        rw [← joint_one, ← joint_one, prefixes [p] (by simp)]
      rw [jointReads]
      intro k hk
      rcases List.mem_cons.mp hk with rfl | tail
      · exact head
      obtain ⟨r, hr, hk⟩ := List.mem_flatMap.mp tail
      refine (ih r.1).mpr ?_ k hk
      intro qs hq
      have eq := congrArg (List.filterMap (afterRow r.2))
        (prefixes (p :: qs) (List.cons_prefix_cons.mpr ⟨rfl, hq⟩))
      have ht : r ∈ matchesIn t σ p := head.symm ▸ hr
      rw [afterRow_jointIn ht, afterRow_jointIn hr, head] at eq
      exact copies_injective (List.countP_pos_iff.mpr ⟨r, hr, by simp⟩) eq

/-- Reading each pattern in isolation is sufficient even for the more
detailed observation of all reached lookups. -/
theorem jointReads_of_pattern_reads (s t : Store) (σ : Subst) (ps : List Atom)
    (same : ∀ p ∈ ps, t.filter (meets p) = s.filter (meets p)) :
    ∀ k ∈ jointReads s σ ps, matchesIn t k.1 k.2 = matchesIn s k.1 k.2 := by
  apply (jointReads_iff_prefixes s t σ ps).mpr
  intro qs hq
  rw [jointIn_observed, jointIn_observed]
  exact congrArg (LibTransformStep.jointOf σ)
    (List.map_congr_left fun p hp => congrArg (Prod.mk p) (same p (hq.subset hp)))

/-- Insertion anywhere in the store leaves every prefix unchanged exactly
when none of the new rows answers a lookup reached in the original store.
This includes extra copies of existing rows. The reverse direction covers
deletion of the same block. -/
theorem joint_prefixes_insert_iff (before added after : Store) (σ : Subst) (ps : List Atom) :
    (∀ qs, qs <+: ps →
      jointIn (before ++ added ++ after) σ qs = jointIn (before ++ after) σ qs) ↔
      ∀ k ∈ jointReads (before ++ after) σ ps, ∀ b ∈ added, matchAtom k.1 k.2 b = none := by
  rw [← jointReads_iff_prefixes]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  simp [matchesIn, List.filterMap_append, List.append_assoc, List.filterMap_eq_nil_iff]

namespace JointReadExamples

def who (x : Atom) : Atom := .expression [.symbol "who", x]
def grant (x : Atom) : Atom := .expression [.symbol "grant", x]
def rows : Store := [who (.symbol "a"), who (.symbol "b"), grant (.symbol "a")]
def query := [who (.var "x"), grant (.var "x")]

/-- A grant for a third name cannot help the second leg. A missing grant
for an earlier name matters. The independent third leg asks for all grants. -/
theorem shared_and_independent :
    jointIn (rows ++ [grant (.symbol "c")]) [] query = jointIn rows [] query ∧
    (jointIn rows [] query).length = 1 ∧
    (jointIn (rows ++ [grant (.symbol "b")]) [] query).length = 2 ∧
    (jointIn (rows ++ [grant (.symbol "c")]) [] (query ++ [grant (.var "y")])).length = 2 := by
  decide

/-- The converse of `jointReads_of_pattern_reads` fails. The later
pattern read in isolation can see an irrelevant grant. -/
theorem isolated_reads_stronger :
    (∀ k ∈ jointReads rows [] query,
      matchesIn (rows ++ [grant (.symbol "c")]) k.1 k.2 = matchesIn rows k.1 k.2) ∧
    (rows ++ [grant (.symbol "c")]).filter (meets (grant (.var "x"))) ≠
      rows.filter (meets (grant (.var "x"))) := by
  decide

/-- A new first row with no grant changes an intermediate answer,
although it leaves the final answers alone. -/
theorem final_alone_insufficient :
    jointIn (rows ++ [who (.symbol "c")]) [] query = jointIn rows [] query ∧
    jointIn (rows ++ [who (.symbol "c")]) [] [who (.var "x")] ≠
      jointIn rows [] [who (.var "x")] := by
  decide

end JointReadExamples

end Mettapedia.Languages.MeTTa.PeTTa.LibTransform
