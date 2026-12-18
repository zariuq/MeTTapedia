module

public import Mettapedia.Machines.ReadOnlyQuery
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Dedup

/-!
# An optimal number of physical probes for an adaptive logical trace

A pure address can answer many logical occurrences. The program below
retains every logical request in order, yet probes a backing store only
on the first miss for an address. The lower bound allows any adaptive
implementation and arbitrary side information in a fixed coherent cache.
It counts external probes only, not key construction or table maintenance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery.SharedReads

variable {K L V A : Type*}

def Valid (memory : L → V) (cache : L → Option V) : Prop :=
  ∀ l v, cache l = some v → memory l = v

variable (address : K → L) [DecidableEq L]

def remember (p : Program K V A) (cache : L → Option V) :
    Program L V (Observation K V A) :=
  match p with
  | .pure a => .pure ⟨a, []⟩
  | .read k next =>
    let follow := fun v =>
      map (fun rest => ⟨rest.answer, (k,v) :: rest.reads⟩)
        (remember (next v) (Function.update cache (address k) (some v)))
    match cache (address k) with
    | some v => follow v
    | none => .read (address k) follow

variable (memory : L → V) (p : Program K V A) (cache : L → Option V)

theorem fill (l : L) (valid : Valid memory cache) :
    Valid memory (Function.update cache l (some (memory l))) := by
  intro q v present
  by_cases eq : q = l
  · subst q; simpa using present
  · exact valid q v (by simpa [eq] using present)

theorem answer (valid : Valid memory cache) :
    (run memory (remember address p cache)).answer = run (memory ∘ address) p := by
  induction p generalizing cache with
  | pure => rfl
  | read k next ih =>
    have tail := ih (memory (address k)) _ (fill memory cache (address k) valid)
    cases h : cache (address k) with
    | none => simp only [remember, h, run, run_map, Function.comp_apply, tail]
    | some v =>
      cases valid _ _ h
      simp only [remember, h, run, run_map, Function.comp_apply, tail]

def probes (store : L → V) (query : Program L V (Observation K V A)) :=
  (run store query).reads.map Prod.fst

def requests (address : K → L) (memory : L → V) (p : Program K V A) :=
  (run (memory ∘ address) p).reads.map (fun x => address x.1)

theorem no_extra (valid : Valid memory cache) :
    let actual := probes memory (remember address p cache)
    actual.Nodup ∧ ∀ l ∈ actual, cache l = none ∧ l ∈ requests address memory p := by
  induction p generalizing cache with
  | pure => simp [probes, remember, run]
  | read k next ih =>
    obtain ⟨unique, prior⟩ := ih (memory (address k)) _ (fill memory cache (address k) valid)
    simp only [probes, requests] at unique prior
    cases h : cache (address k) with
    | none =>
      simp only [probes, requests, remember, h, run, run_map, List.map_cons, Function.comp_apply,
        List.nodup_cons]
      refine ⟨⟨?_,unique⟩, ?_⟩
      · intro already
        have impossible := (prior _ already).1
        simp at impossible
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | rest
        · exact ⟨h, List.mem_cons_self ..⟩
        · obtain ⟨cold, read⟩ := prior l rest
          have ne : l ≠ address k := by intro eq; simp [eq] at cold
          exact ⟨by simpa [ne] using cold, List.mem_cons_of_mem _ read⟩
    | some v =>
      cases valid _ _ h
      simp only [probes, requests, remember, h, run, run_map, List.map_cons, Function.comp_apply]
      refine ⟨unique, ?_⟩
      intro l hl
      obtain ⟨cold, read⟩ := prior l hl
      have ne : l ≠ address k := by intro eq; simp [eq] at cold
      exact ⟨by simpa [ne] using cold, List.mem_cons_of_mem _ read⟩

/-- Twin memories can differ at any uncached address. If that address
was logically read, omitting it would make the twin trace unrecoverable. -/
theorem mandatory [Nontrivial V] (valid : Valid memory cache)
    (alternative : Program L V (Observation K V A))
    (correct : ∀ table, Valid table cache →
      (run table alternative).answer = run (table ∘ address) p)
    (l : L) (cold : cache l = none) (used : l ∈ requests address memory p) :
    l ∈ probes memory alternative := by
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp used
  by_contra skipped
  obtain ⟨v, diff⟩ := exists_ne entry.2
  let twin := Function.update memory (address entry.1) v
  have ok : Valid twin cache := by
    intro k b h
    have ne : k ≠ address entry.1 := by intro eq; simp [eq, cold] at h
    simpa [twin, ne] using valid k b h
  have unchanged : run twin alternative = run memory alternative := by
    apply run_eq_of_agrees
    intro r hr
    have ne : r.1 ≠ address entry.1 := fun eq => skipped (List.mem_map.mpr ⟨r, hr, eq⟩)
    simp only [twin, Function.update_of_ne ne]
    exact run_agrees _ _ r hr
  have eq := congrArg Observation.answer unchanged
  rw [correct _ ok, correct _ valid] at eq
  have read := run_agrees (twin ∘ address) p
  rw [eq] at read
  exact diff (by simpa [twin] using read entry present)

theorem optimal [Nontrivial V] (valid : Valid memory cache)
    (alternative : Program L V (Observation K V A))
    (correct : ∀ table, Valid table cache →
      (run table alternative).answer = run (table ∘ address) p) :
    (run memory (remember address p cache)).reads.length ≤
      (run memory alternative).reads.length := by
  obtain ⟨unique, only⟩ := no_extra address memory p cache valid
  have within : probes memory (remember address p cache) ⊆ probes memory alternative :=
    fun {l} hl => mandatory address memory p cache valid alternative correct l
      (only l hl).1 (only l hl).2
  simpa only [probes, List.length_map] using (unique.subperm within).length_le

theorem cold_count [Nontrivial V] :
    (run memory (remember address p (fun _ => none))).reads.length =
      (requests address memory p).dedup.length := by
  let cold := fun _ : L => (none : Option V)
  have valid (m : L → V) : Valid m cold := fun _ _ h => by cases h
  obtain ⟨unique, only⟩ := no_extra address memory p cold (valid _)
  have perm : (probes memory (remember address p cold)).Perm (requests address memory p).dedup := by
    apply (List.perm_ext_iff_of_nodup unique (List.nodup_dedup _)).mpr
    intro l
    rw [List.mem_dedup]
    exact ⟨fun h => (only l h).2,
      mandatory address memory p cold (valid _) _ (fun m => answer address m p cold) l rfl⟩
  simpa only [probes, List.length_map] using perm.length_eq

namespace Controls

/-- Two logical sites alias one generator. Its Boolean value decides
whether a separate fallback is needed. -/
def choose : Program ℕ Bool Bool :=
  .read 0 fun yes => if yes then .read 1 .pure else .read 2 .pure

def location (i : ℕ) := i == 2

def present (b : Bool) : Option Bool := if b then none else some true

theorem alias_preserves_both :
    run not (remember location choose (fun _ => none)) =
      ⟨⟨true, [(0,true),(1,true)]⟩, [(false,true)]⟩ := rfl

theorem warm_uses_no_reads :
    run not (remember location choose present) =
      ⟨⟨true, [(0,true),(1,true)]⟩, []⟩ := rfl

/-- The fallback happens to return true, too. Stale reuse loses the
actual read path even though the Boolean answer does not change. -/
theorem stale_changes_path :
    let actual := run (id ∘ location) choose
    let stale := (run id (remember location choose present)).answer
    actual.answer = stale.answer ∧ actual.reads ≠ stale.reads ∧ ¬ Valid id present := by
  refine ⟨rfl, by decide, ?_⟩
  intro valid
  cases (show false = true from valid false true rfl)

end Controls

end Mettapedia.Machines.ReadOnlyQuery.SharedReads
