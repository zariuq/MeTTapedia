module

public import Mettapedia.Languages.MeTTa.Relay.Forecast

/-!
# Exactly which predictions does a certified experiment need?

Collect the questions actually reached in one world, on both sides
of every choice. The question list counts repeats. Its support is
the least set of table entries which guarantees identification if
an edit may also make an instrument unavailable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.StudySupport

open Handler Journal Diagnosis Forecast

variable {Q A : Type} {R : Q → Type}

def reads (w : World R) : Program Q R A → List Q
  | .ret _ | .fail => []
  | .choose p r => reads w p ++ reads w r
  | .ask q k => q :: match w q with
    | none => []
    | some x => reads w (k x)

def Agrees (p : Program Q R A) (w v : World R) : Prop :=
  ∀ q ∈ reads w p, w q = v q

variable {w v : World R} {p : Program Q R A}

theorem keep (same : Agrees p w v) :
    reads w p = reads v p ∧ paths (predicted w) p = paths (predicted v) p := by
  induction p with
  | ret | fail => simp [reads,paths]
  | choose p r ip ir =>
    obtain ⟨hl,pl⟩ := ip fun q h => same q (by simp [reads,h])
    obtain ⟨hr,pr⟩ := ir fun q h => same q (by simp [reads,h])
    simp [reads, paths, hl, hr, pl, pr]
  | ask q k ih =>
    have head := same q (by simp [reads])
    cases eq : w q with
    | none =>
      simp [missing w k eq, missing v k (head.symm.trans eq),reads, ← head, eq]
    | some x =>
      obtain ⟨rs,ps⟩ := ih x fun a h => same a (by simp [reads,eq,h])
      simp [answered w k eq,answered v k (head.symm.trans eq),reads,← head,eq,rs,ps]

theorem reached (w : World R) (p : Program Q R A) (q : Q) (used : q ∈ reads w p) :
    ∃ (route : Path R A) (ans : Verdict (R q)),
      route ∈ paths (predicted w) p ∧ Event.saw q ans ∈ route.1 := by
  induction p with
  | ret | fail => simp [reads] at used
  | choose p r ip ir =>
    rw [reads,List.mem_append] at used
    rw [paths]
    rcases used with h | h
    · obtain ⟨row,a,there,saw⟩ := ip h
      exact ⟨mark .left row,a,Multiset.mem_add.mpr (.inl
        (Multiset.mem_map.mpr ⟨row,there,rfl⟩)),List.mem_cons_of_mem _ saw⟩
    · obtain ⟨row,a,there,saw⟩ := ir h
      exact ⟨mark .right row,a,Multiset.mem_add.mpr (.inr
        (Multiset.mem_map.mpr ⟨row,there,rfl⟩)),List.mem_cons_of_mem _ saw⟩
  | ask a k ih =>
    cases h : w a with
    | none =>
      simp [reads,h] at used
      subst a
      rw [missing w k h]
      exact ⟨_,.waiting,Multiset.mem_singleton_self _,List.mem_cons_self⟩
    | some x =>
      rw [answered w k h]
      simp only [reads,h,List.mem_cons] at used
      rcases used with rfl | further
      · obtain ⟨row,there⟩ := terminal w (k x)
        exact ⟨mark _ row,.ok x,Multiset.mem_map.mpr ⟨row,there,rfl⟩,List.mem_cons_self⟩
      · obtain ⟨row,b,there,saw⟩ := ih x further
        exact ⟨mark _ row,b,Multiset.mem_map.mpr ⟨row,there,rfl⟩,List.mem_cons_of_mem _ saw⟩

/-- Even one-way preservation of path membership recovers agreement
and hence the whole multiset. The path includes every chosen side. -/
theorem subset_iff :
    (∀ row ∈ paths (predicted w) p, row ∈ paths (predicted v) p) ↔ Agrees p w v := by
  classical
  constructor
  · intro incl q used
    obtain ⟨⟨t,a⟩,x,there,seen⟩ := reached w p q used
    have old := ((exact_replay ..).mp there).2 _ seen
    have new := ((exact_replay ..).mp (incl _ there)).2 _ seen
    cases hw : w q <;> cases hv : v q <;> simp [predicted,supported,hw,hv] at old new ⊢ <;>
      simp_all
  · intro same
    rw [(keep same).2]
    exact fun _ h => h

theorem paths_iff :
    paths (predicted w) p = paths (predicted v) p ↔ Agrees p w v :=
  ⟨fun h => subset_iff.mp (by rw [h]; exact fun _ h => h),fun same => (keep same).2⟩

/-- Transport the actual dependent tuple. An agreement of final
answers alone would not justify equality of these evidence types. -/
theorem transport (same : Agrees p w v) (a : A) (limit : ℕ) :
    Identifies w a p limit = Identifies v a p limit := by
  induction p generalizing limit with
  | ret | fail => rfl
  | choose p r ip ir =>
    rw [Identifies, Identifies,
      ip (fun q h => same q (by simp [reads,h])),
      ir (fun q h => same q (by simp [reads,h]))]
  | ask q k ih =>
    cases limit with
    | zero => rfl
    | succ n =>
      have head := same q (by simp [reads])
      rw [Identifies, Identifies, ← head]
      cases h : w q with
      | none => rfl
      | some x => exact ih x (fun y hy => same y (by simp [reads, h,hy])) n

theorem available {a : A} {limit : ℕ} (ok : Identifies w a p limit)
    (q : Q) (used : q ∈ reads w p) : ∃ x, w q = some x := by
  induction p generalizing limit with
  | ret | fail => simp [reads] at used
  | choose p r ip ir =>
    rw [reads,List.mem_append] at used
    exact used.elim (ip ok.1) (ir ok.2)
  | ask j k ih =>
    cases limit with
    | zero => exact Empty.elim ok
    | succ n =>
      cases h : w j with
      | none =>
        rw [Identifies,h] at ok
        exact Empty.elim ok
      | some x =>
        rw [Identifies,h] at ok
        simp only [reads,h,List.mem_cons] at used
        rcases used with rfl | further
        · exact ⟨x,h⟩
        · exact ih x ok further

/-- Least coordinates for a certificate robust to arbitrary simultaneous
edits outside a mask, *including* withdrawal. It suffices for necessity
to try withdrawing every omitted prediction at once. -/
theorem least {a : A} {limit : ℕ} (ok : Identifies w a p limit) (keepSet : Set Q) :
    (∀ new : World R, (∀ q ∈ keepSet, w q = new q) → Correct new a p limit) ↔
      ∀ q ∈ reads w p, q ∈ keepSet := by
  classical
  constructor
  · intro robust
    let partialRow : World R := fun q => if q ∈ keepSet then w q else none
    obtain ⟨there⟩ := (identifies_iff ..).mpr
      (robust partialRow (fun q h => by simp [partialRow,h]))
    have within : ∀ q ∈ reads partialRow p, q ∈ keepSet := by
      intro q read
      obtain ⟨x,h⟩ := available there q read
      by_contra absent
      simp [partialRow,absent] at h
    have same : Agrees p partialRow w :=
      fun q h => by simp [partialRow,within q h]
    rwa [← (keep same).1]
  · intro within new agree
    have same : Agrees p w new := fun q h => agree q (within q h)
    exact (identifies_iff ..).mp ⟨cast (transport same a limit) ok⟩

/-- Coordinates are positions, not row contents. -/
def coordinates (rows : List (World R)) (p : Program Q R ℕ) : Set (ℕ × Q) :=
  {z | ∃ u, rows[z.1]? = some u ∧ z.2 ∈ reads u p}

def fill (mask : Set (ℕ × Q)) [DecidablePred (· ∈ mask)] (replacement : ℕ → World R)
    (i : ℕ) (u : World R) : World R :=
  fun q => if (i,q) ∈ mask then u q else replacement i q

theorem catalogue_iff {rows : List (World R)} {program : Program Q R ℕ} {n : ℕ}
    (checked : Covers program n 0 rows)
    (mask : Set (ℕ × Q)) [DecidablePred (· ∈ mask)] :
    (∀ replacement : ℕ → World R,
      Nonempty (Covers program n 0 (rows.mapIdx (fill mask replacement)))) ↔
      coordinates rows program ⊆ mask := by
  have every := (covers_iff ..).mp ⟨checked⟩
  constructor
  · intro robust z used
    rcases z with ⟨i,q⟩
    obtain ⟨u,idx,read⟩ := used
    obtain ⟨proof⟩ := (identifies_iff ..).mpr (every _ _ idx)
    apply (least proof {x | (i,x) ∈ mask}).mp _ q read
    intro new same
    have eq : fill mask (fun _ => new) i u = new := by
      funext a
      by_cases h : (i,a) ∈ mask
      · simp [fill,h,same a h]
      · simp [fill,h]
    apply (covers_iff ..).mp (robust (fun _ => new)) i new
    simp [List.getElem?_mapIdx,idx,eq]
  · intro supported replacement
    apply (covers_iff ..).mpr
    intro i u idx
    rw [List.getElem?_mapIdx, Option.map_eq_some_iff] at idx
    obtain ⟨v,h,rfl⟩ := idx
    have same : Agrees program v (fill mask replacement i v) :=
      fun q read => by simp [fill, supported (show (i,q) ∈ coordinates rows program from ⟨v,h,read⟩)]
    unfold Correct
    rw [← (keep same).2]
    exact every _ _ h

/-- An entire catalogue of reasons can be transported without
choosing new evidence. Distinct indices remain distinct. -/
theorem catalogue_transport (p : Program Q R ℕ) (rows other : List (World R))
    (n base : ℕ) (lengths : rows.length = other.length)
    (aligned : ∀ i : ℕ, ∀ w v, rows[i]? = some w → other[i]? = some v → Agrees p w v) :
    Covers p n base rows = Covers p n base other := by
  induction rows generalizing other base with
  | nil => cases other <;> simp_all
  | cons w rows ih =>
    cases other with
    | nil => contradiction
    | cons v other =>
      simp only [List.length_cons, Nat.succ.injEq] at lengths
      have tail := ih other (base+1) lengths (fun i a b => aligned (i+1) a b)
      rw [Covers,Covers,tail,transport (aligned 0 w v rfl rfl)]

def Fixes (mask : Set (ℕ × Q)) (rows other : List (World R)) : Prop :=
  rows.length = other.length ∧
  ∀ i : ℕ, ∀ w v, rows[i]? = some w → other[i]? = some v →
    ∀ q, (i,q) ∈ mask → w q = v q

/-- Several proposals fit one mask which is safe even under withdrawal
iff their complete path observations agree, row by row. This is stronger
than separate correctness, even stronger than correctness on each of
the explicitly listed edits. -/
theorem common_mask {rows : List (World R)} {program : Program Q R ℕ} {n : ℕ}
    (checked : Covers program n 0 rows) (proposals : Set (List (World R))) :
    (∃ mask : Set (ℕ × Q),
      (∀ table ∈ proposals, Fixes mask rows table) ∧
      ∀ table, Fixes mask rows table → Nonempty (Covers program n 0 table)) ↔
    ∀ table ∈ proposals, rows.length = table.length ∧
      ∀ i : ℕ, ∀ w v, rows[i]? = some w → table[i]? = some v →
        paths (predicted w) program = paths (predicted v) program := by
  classical
  constructor
  · rintro ⟨mask,cohort,safe⟩ table member
    have includes := (catalogue_iff checked mask).mp (fun f => by
      apply safe
      refine ⟨by simp, ?_⟩
      intro i w v hw hv q chosen
      rw [List.getElem?_mapIdx,hw,Option.map_some,Option.some.injEq] at hv
      rw [← hv]
      simp [fill,chosen])
    obtain ⟨same,agree⟩ := cohort table member
    refine ⟨same, fun i w v hw hv => paths_iff.mpr ?_⟩
    exact fun q used => agree i w v hw hv q (includes ⟨w,hw,used⟩)
  · intro h
    refine ⟨coordinates rows program, ?_, ?_⟩
    · intro table member
      obtain ⟨size,all⟩ := h table member
      refine ⟨size, ?_⟩
      rintro i w v hw hv q ⟨u,hu,used⟩
      have eq := Option.some.inj (hw.symm.trans hu)
      exact paths_iff.mp (all i w v hw hv) q (eq.symm ▸ used)
    · rintro table ⟨lengths,agree⟩
      exact ⟨cast (catalogue_transport program rows table n 0 lengths
        (fun i w v hw hv q used => agree i w v hw hv q ⟨w,hw,used⟩)) checked⟩

namespace Controls

open Forecast.Controls

/-- All supplied bits give the right answer. Withdrawing the bit is
different: it stops the program before the constant return. -/
theorem binary_is_weaker :
    (∀ x : Bool, Correct (R := Bits) (fun _ => some x) 0 guess 1) ∧
    ¬ Correct (R := Bits) (fun _ => none) 0 guess 1 ∧
    paths (predicted dark) guess ≠ paths (predicted bright) guess := by
  refine ⟨fun x => (identifies_iff ..).mp ⟨⟨rfl⟩⟩, ?_, ?_⟩
  · rw [← identifies_iff]
    exact fun ⟨h⟩ => Empty.elim h
  · intro same
    have eq := paths_iff.mp same false (by simp [reads,guess,dark])
    contradiction

/-- Two separately certified tables have no common
withdrawal-safe mask. Their answer is the same. -/
theorem incompatible :
    Nonempty (Covers guess 1 0 [dark]) ∧ Nonempty (Covers guess 1 0 [bright]) ∧
    ¬ ∃ mask : Set (ℕ × Bool),
      (∀ table ∈ ({[bright]} : Set (List (World Bits))), Fixes mask [dark] table) ∧
      ∀ table, Fixes mask [dark] table → Nonempty (Covers guess 1 0 table) := by
  refine ⟨unmatched.1, matching.1, ?_⟩
  intro candidate
  obtain ⟨proof⟩ := unmatched.1
  have eq := (common_mask proof _).mp candidate [bright] (Set.mem_singleton _)
  exact binary_is_weaker.2.2 (eq.2 0 dark bright rfl rfl)

end Controls

end Mettapedia.Languages.MeTTa.Relay.StudySupport
