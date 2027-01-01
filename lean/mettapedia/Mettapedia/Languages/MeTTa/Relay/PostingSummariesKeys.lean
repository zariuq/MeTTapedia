module

public import Mettapedia.Languages.MeTTa.Relay.PostingSummaries

/-!
# Indexing a suspended computation by the requests it made

For a fixed conversion collect keys from both the written calls and
the effective calls. An inserted occurrence may match any number of
these keys. In particular a wildcard clause can hit several of them.
Deduplicating keys preserves the test even when the answer occurrences
themselves must remain distinct.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestFrontier.Postings

variable {X I A K : Type} [DecidableEq K]

def watched (key : X → K) (reads : Reads (Reply X I)) : Finset K :=
  (reads.map fun q => key q.1).toFinset ∪ (reads.map fun q => key q.2.1).toFinset

theorem mem_watched (key : X → K) (reads : Reads (Reply X I)) (k : K) :
    k ∈ watched key reads ↔ ∃ q ∈ reads, key q.1 = k ∨ key q.2.1 = k := by
  simp [watched,exists_or,and_or_left]

theorem watched_size (key : X → K) (reads : Reads (Reply X I)) :
    (watched key reads).card ≤ 2 * reads.length := by
  exact (Finset.card_union_le _ _).trans (by
    simpa [two_mul] using Nat.add_le_add (List.toFinset_card_le
      (l := reads.map fun q => key q.1))
      (List.toFinset_card_le (l := reads.map fun q => key q.2.1)))

def hitsKey (keys : Finset K) (active : I → Bool) (meets : I → K → Bool) (i : I) :=
  active i = true ∧ ∃ k ∈ keys, meets i k = true

theorem watches {fits : I → X → Bool} (key : X → K) (meets : I → K → Bool)
    (classifies : ∀ i x, fits i x = meets i (key x))
    (reads : Reads (Reply X I)) (active : I → Bool) (i : I) :
    hitsKey (watched key reads) active meets i ↔ Touches reads active fits i := by
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨k,used,same⟩
    obtain ⟨q,mem,left|right⟩ := (mem_watched ..).mp used
    · exact ⟨q,mem,.inl (by rw [classifies,left,same])⟩
    · exact ⟨q,mem,.inr (by rw [classifies,right,same])⟩
  · rintro ⟨q,mem,left|right⟩
    · exact ⟨_,(mem_watched ..).mpr ⟨q,mem,.inl rfl⟩,(classifies ..).symm.trans left⟩
    · exact ⟨_,(mem_watched ..).mpr ⟨q,mem,.inr rfl⟩,(classifies ..).symm.trans right⟩

theorem by_keys [DecidableEq I] {own imports : List I} {active : I → Bool} {fits : I → X → Bool}
    {before : X → Option X} {saved : Tree X (Reply X I) A}
    (reviewed : Current (table (own ++ imports) active fits before) saved.consumed)
    (key : X → K) (meets : I → K → Bool) (classifies : ∀ i x, fits i x = meets i (key x))
    (ins : List I) :
    Accepts (hitsKey (watched key saved.consumed) active meets) ins ↔
      ∃ next, Resumes (table (own ++ ins ++ imports) active fits before) saved next :=
  (exact_summary reviewed _).mpr (watches key meets classifies _ _) ins

namespace Examples

/-- A request for `inc 2` returned a value, `Uno 3` had no matching
row, and the continuation is waiting on a different operation. -/
abbrev Call := String × ℕ
abbrev Reading := Reply Call Call

def relevant : Call := ("inc",2)
def missed : Call := ("Uno",3)
def pending : Call := ("calibrate",4)
def other : Call := ("inc",0)
def convert (x : Call) : Option Call := if x = pending then none else some x

def saved : Tree Call Reading ℕ :=
  .wait pending (fun _ => .ret 7)
    [⟨missed,missed,[],[]⟩,⟨relevant,relevant,[relevant],[relevant]⟩]

theorem current :
    Current (table ([relevant] ++ []) (fun _ => true) (· == ·) convert) saved.consumed := by
  simp [Current,table,saved,Tree.consumed,select,convert,relevant,missed,pending]

/-- The nonmatching clause leaves the job live. A duplicate of a
successful rule and the first rule for an unsuccessful use both
invalidate its saved reads. -/
theorem distinguish :
    let again := fun x => ∃ next, Resumes
      (table ([relevant] ++ [x] ++ []) (fun _ => true) (· == ·) convert) saved next
    again other ∧ ¬ again relevant ∧ ¬ again missed := by
  dsimp only
  rw [accepts_iff current,accepts_iff current,accepts_iff current]
  simp [Accepts,Touches,saved,Tree.consumed,relevant,other,missed]

theorem no_head_only :
    ¬ ∃ stale : String → Prop, ∀ block, Accepts (fun i : Call => stale i.1) block ↔
      ∃ next, Resumes (table ([relevant] ++ block ++ []) (fun _ => true)
        (· == ·) convert) saved next := by
  rintro ⟨stale,valid⟩
  have clear := (valid [other]).mpr distinguish.1
  exact distinguish.2.1 ((valid [relevant]).mp (by
    simpa only [Accepts,List.forall_mem_singleton,relevant,other] using clear))

/-- Even a successful comparison of the written calls alone misses
edits to the effective input after a conversion. -/
theorem check_both :
    let rs : Reads Reading := [⟨other,relevant,[],[]⟩]
    relevant ∈ watched id rs ∧ relevant ∉ rs.map Sigma.fst := by
  simp [watched,relevant,other]

end Examples
end Mettapedia.Languages.MeTTa.Relay.RequestFrontier.Postings
