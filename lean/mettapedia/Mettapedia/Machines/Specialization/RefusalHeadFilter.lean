module

public import Mettapedia.Machines.PreparedRefusalCache

/-! # Filtering refusal lookups by head

Only a negative answer to the head test can bypass a lookup. Eviction
can leave stale bits. A positive bit never supplies a refusal, even if
the inquiry and the demand happen to agree.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Machines.PreparedRefusalCache.HeadFilter
open CompilerDemandTrace

variable {Stamp Key Plan : Type} (bucket : Key → Fin 64)

abbrev Mask := Fin 64 → Bool

def mark (mask : Mask) (key : Key) : Mask :=
  fun i => decide (i = bucket key) || mask i

def Covers (mask : Mask) (entries : Cache Stamp Key) : Prop :=
  ∀ e ∈ entries, mask (bucket e.key) = true

theorem clear : Covers bucket (fun _ => false) ([] : Cache Stamp Key) := by
  simp [Covers]

variable {mask : Mask} {entries : Cache Stamp Key}

theorem insert (ok : Covers bucket mask entries) (entry : Entry Stamp Key) :
    Covers bucket (mark bucket mask entry.key) (entry :: entries) := by
  intro e mem
  rcases List.mem_cons.mp mem with rfl | rest
  · simp [mark]
  · simp [mark, ok e rest]

theorem evict (ok : Covers bucket mask entries)
    (keep : Entry Stamp Key → Bool) : Covers bucket mask (entries.filter keep) := by
  intro e mem
  exact ok e (List.mem_filter.mp mem).1

variable [DecidableEq Stamp] [DecidableEq Key]

def probe (bits : Mask) (stamp : Stamp) (key : Key) (query : Inquiry)
    (cache : Cache Stamp Key) : Bool :=
  bits (bucket key) && lookup stamp key query cache

theorem probe_exact (ok : Covers bucket mask entries) (stamp : Stamp)
    (key : Key) (query : Inquiry) :
    probe bucket mask stamp key query entries = lookup stamp key query entries := by
  unfold probe
  by_cases hit : mask (bucket key) = true
  · simp [hit]
  · induction entries with
    | nil => simp [lookup]
    | cons e rest ih =>
      have diff : e.key ≠ key := fun eq => hit (eq ▸ ok e List.mem_cons_self)
      have covered : Covers bucket mask rest :=
        fun x mem => ok x (List.mem_cons_of_mem _ mem)
      simp only [lookup, diff, and_false, false_and, ite_false]
      exact ih covered

theorem execute_exact (ok : Covers bucket mask entries) (world : Stamp → Key → Callee Plan)
    (valid : Valid world entries) (stamp : Stamp) (key : Key) (demand : Demand)
    {Result : Type} (publish : Plan → Result) (fallback : Result) :
    (if probe bucket mask stamp key (.entry demand) entries then fallback
     else execute (world stamp key) demand publish fallback) =
      execute (world stamp key) demand publish fallback := by
  rw [probe_exact bucket ok]
  exact execution_exact world stamp key demand entries valid publish fallback

theorem collision :
    let low : Nat → Fin 64 := fun n => ⟨n % 64, Nat.mod_lt n (by decide)⟩
    let bits := mark low (fun _ => false) 7
    let cache : Cache Nat Nat := [⟨1, 7, .source⟩]
    bits (low 71) = true ∧ probe low bits 1 71 (.entry .scalar) cache = false ∧
    probe low bits 1 7 (.entry .scalar) cache = true ∧
    probe low bits 2 7 (.entry .scalar) cache = false := by decide

end Mettapedia.Machines.PreparedRefusalCache.HeadFilter
