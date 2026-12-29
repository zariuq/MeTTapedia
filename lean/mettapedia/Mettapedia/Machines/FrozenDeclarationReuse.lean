module

public import Mettapedia.Machines.FrozenReadReuse

/-!
# Term and declaration lifetimes for private workers

A batch of proposed definitions is visible to some later questions in
that batch. The proposed entries can still be removed or changed on
publication. A cache entry which observed such a definition cannot be
promoted just because every term it mentions is public.

With unique names, lookup in a committed prefix followed by an overlay
is left biased. The results here also allow repeated names when earlier
entries shadow later entries. A positional bound rejects every absence
unless the absence is independently checked again.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.FrozenDeclarationReuse

open ReadOnlyQuery FrozenReadReuse

universe u v w z

abbrev Table (Key : Type u) (Value : Type v) := List (Key × Value)

variable {Key : Type u} {Value : Type v} {Answer : Type w} {ProgramId : Type z}
    {Query : Type*} [DecidableEq Key]

def lookup : Table Key Value → Facts Key Value
  | [],_ => none
  | (key,v) :: later,k => if key = k then some v else lookup later k

/-- Position after the hit. Missing entries exceed even the full table. -/
def bound : Table Key Value → Key → Nat
  | [],_ => 1
  | (key,_) :: later,k => if key = k then 1 else bound later k + 1

variable (settled pending : Table Key Value)

theorem extension (k : Key) :
    lookup (settled ++ pending) k = (lookup settled k).orElse (fun _ => lookup pending k) := by
  induction settled with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨name,value⟩
    rw [List.cons_append,lookup,lookup]
    split
    · rfl
    · exact ih

theorem bound_iff (k : Key) :
    bound (settled ++ pending) k ≤ settled.length ↔ (lookup settled k).isSome = true := by
  induction settled with
  | nil =>
    cases pending with
    | nil => simp [bound,lookup]
    | cons pair tail =>
      rcases pair with ⟨name,value⟩
      simp only [List.nil_append,List.length_nil,bound,lookup]
      split <;> simp
  | cons pair tail ih =>
    rcases pair with ⟨name,value⟩
    rw [List.cons_append,bound,lookup,List.length_cons]
    split
    · simp
    · rw [Nat.add_le_add_iff_right]
      exact ih

theorem permanent {k : Key} {value : Value} (found : lookup settled k = some value) :
    lookup (settled ++ pending) k = some value := by
  rw [extension,found]
  rfl

theorem local_iff (witness : Value) {k : Key} {value : Option Value} (found : lookup (settled ++ pending) k = value) :
    bound (settled ++ pending) k ≤ settled.length ↔
      ∀ suffix : Table Key Value, lookup (settled ++ suffix) k = value := by
  rw [bound_iff]
  constructor
  · intro known
    obtain ⟨v,present⟩ := Option.isSome_iff_exists.mp known
    exact fun suffix => (permanent settled suffix present).trans
      ((permanent settled pending present).symm.trans found)
  · intro all
    rw [extension] at found
    cases old : lookup settled k with
    | some => rfl
    | none =>
      have missing := all []
      rw [List.append_nil,old] at missing
      have later := all [(k,witness)]
      rw [extension,old] at later
      simp [lookup,← missing] at later

def ceiling (table : Table Key Value) : Reads Key (Option Value) → Nat
  | [] => 0
  | (k,_) :: more => max (bound table k) (ceiling table more)

theorem ceiling_iff (table : Table Key Value) (reads : Reads Key (Option Value)) (n : Nat) :
    ceiling table reads ≤ n ↔ ∀ r ∈ reads, bound table r.1 ≤ n := by
  induction reads with
  | nil => simp [ceiling]
  | cons pair rs ih =>
    obtain ⟨k,v⟩ := pair
    rw [ceiling,max_le_iff,ih,List.forall_mem_cons]

theorem ceiling_append (table : Table Key Value) (xs ys : Reads Key (Option Value)) :
    ceiling table (xs ++ ys) = max (ceiling table xs) (ceiling table ys) := by
  induction xs with
  | nil => simp [ceiling]
  | cons pair rs ih =>
    obtain ⟨k,v⟩ := pair
    rw [List.cons_append,ceiling,ih,ceiling,max_assoc]

theorem stable (reads : Reads Key (Option Value))
    (old : Agrees (lookup (settled ++ pending)) reads)
    (committed : ceiling (settled ++ pending) reads ≤ settled.length)
    (suffix : Table Key Value) : Agrees (lookup (settled ++ suffix)) reads := by
  intro r hit
  have known := (bound_iff settled pending r.1).mp
    ((ceiling_iff _ _ _).mp committed r hit)
  obtain ⟨v,present⟩ := Option.isSome_iff_exists.mp known
  exact (permanent settled suffix present).trans
    ((permanent settled pending present).symm.trans (old r hit))

theorem necessary_bound (witness : Value) {reads : Reads Key (Option Value)}
    (kept : ∀ suffix : Table Key Value, Agrees (lookup (settled ++ suffix)) reads) :
    ceiling (settled ++ pending) reads ≤ settled.length := by
  refine (ceiling_iff _ _ _).mpr ?_
  intro r hit
  exact (local_iff settled pending witness (kept pending r hit)).mpr fun suffix => kept suffix _ hit

/-- Two numeric bounds characterize preservation of the complete
observation for every replacement of the two private suffixes. -/
theorem invariant_iff (witness : Value) (base scratch : List Value)
    (p : Program (Address Key) (Option Value) Answer) :
    let prior := run (memory base scratch (lookup (settled ++ pending))) p
    let footprint := support prior.reads
    (∀ tail suffix, run (memory base tail (lookup (settled ++ suffix))) p = prior) ↔
      footprint.needed ≤ base.length ∧ ceiling (settled ++ pending) footprint.other ≤ settled.length := by
  dsimp only
  constructor
  · intro kept
    have same := fun suffix =>
      (preserves_iff witness base scratch (lookup (settled ++ pending)) (lookup (settled ++ suffix)) p).mp
        (fun tail => kept tail suffix)
    exact ⟨(same []).1,necessary_bound _ _ witness (fun suffix => (same suffix).2)⟩
  · rintro ⟨terms,fixed⟩ tail suffix
    have old := run_agrees (memory base scratch (lookup (settled ++ pending))) p
    have facts : Agrees (lookup (settled ++ pending))
        (support (run (memory base scratch (lookup (settled ++ pending))) p).reads).other :=
      (external _ _).mpr fun _ _ h => old _ h
    exact (preserves_iff witness _ _ _ _ _).mpr ⟨terms,stable _ _ _ facts fixed suffix⟩ tail


/-- The extra information needed when a query can depend on the
absence of a declaration. It also accumulates an observer flag which
must be applied even if the answer comes from a cache. -/
structure Summary (Key : Type u) where
  needed : Nat
  misses : List Key
  flagged : Bool
  deriving DecidableEq

def join (a b : Summary Key) : Summary Key :=
  ⟨max a.needed b.needed, a.misses ++ b.misses, a.flagged || b.flagged⟩

omit [DecidableEq Key] in
theorem join_assoc (a b c : Summary Key) : join (join a b) c = join a (join b c) := by
  simp [join,max_assoc,List.append_assoc,Bool.or_assoc]

variable (mark : Key → Value → Bool)

/-- A positive lookup already knows its position in the table.
A negative lookup supplies a key to be checked on the next use. -/
def scan (table : Table Key Value) : Reads Key (Option Value) → Summary Key
  | [] => ⟨0,[],false⟩
  | (k,none) :: tail =>
    let rest := scan table tail
    {rest with misses := k :: rest.misses}
  | (k,some v) :: tail =>
    let rest := scan table tail
    ⟨max (bound table k) rest.needed,rest.misses,mark k v || rest.flagged⟩

theorem scan_append (table : Table Key Value) (xs ys : Reads Key (Option Value)) :
    scan mark table (xs ++ ys) = join (scan mark table xs) (scan mark table ys) := by
  induction xs with
  | nil => simp [scan,join]
  | cons pair tail ih =>
    rcases pair with ⟨k,_ | v⟩ <;> simp only [List.cons_append,scan,ih,join,
      max_assoc,Bool.or_assoc]

def recheck (table : Table Key Value) (xs : List Key) :=
  xs.all fun k => (lookup table k).isNone

theorem recheck_append (table : Table Key Value) (xs ys : List Key) :
    recheck table (xs ++ ys) = (recheck table xs && recheck table ys) := by
  simp [recheck]

theorem fixed_hits (reads : Reads Key (Option Value)) (table : Table Key Value) (n : Nat) :
    (scan mark table reads).needed ≤ n ↔
      ∀ k v, (k,some v) ∈ reads → bound table k ≤ n := by
  induction reads with
  | nil => simp [scan]
  | cons pair tail ih =>
    rcases pair with ⟨k,_ | v⟩ <;>
      simp [scan,max_le_iff,ih,or_imp,forall_and]

theorem no_miss (reads : Reads Key (Option Value)) (table : Table Key Value) (k : Key) :
    k ∈ (scan mark table reads).misses ↔ (k,none) ∈ reads := by
  induction reads with
  | nil => simp [scan]
  | cons pair tail ih =>
    rcases pair with ⟨key,_ | v⟩ <;> simp [scan,ih]

theorem checked_iff (reads : Reads Key (Option Value)) (later : Table Key Value)
    (old : Agrees (lookup (settled ++ pending)) reads)
    (positive : (scan mark (settled ++ pending) reads).needed ≤ settled.length) :
    recheck (settled ++ later) (scan mark (settled ++ pending) reads).misses = true ↔
      Agrees (lookup (settled ++ later)) reads := by
  rw [recheck,List.all_eq_true]
  constructor
  · rintro still ⟨k,_ | v⟩ mem
    · exact Option.isNone_iff_eq_none.mp (still k ((no_miss _ _ _ _).mpr mem))
    · have h := (fixed_hits _ _ _ _).mp positive k v mem
      obtain ⟨value,atKey⟩ := Option.isSome_iff_exists.mp ((bound_iff _ _ _).mp h)
      exact (permanent settled later atKey).trans
        ((permanent settled pending atKey).symm.trans (old _ mem))
  · intro retained k miss
    exact Option.isNone_iff_eq_none.mpr (retained _ ((no_miss _ _ _ _).mp miss))

/-- The mark may record a read of an opaque declaration. It is
a property of the reads, independent of the table positions. -/
def effect : Reads Key (Option Value) → Bool
  | [] => false
  | (_,none) :: rs => effect rs
  | (k,some v) :: rs => mark k v || effect rs

theorem flagged (reads : Reads Key (Option Value)) (table : Table Key Value) :
    (scan mark table reads).flagged = effect mark reads := by
  induction reads with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨k,_ | v⟩ <;> simp only [scan,effect,ih]

theorem apply_effect (incoming : Bool) (xs ys : Reads Key (Option Value)) :
    (incoming || effect mark (xs ++ ys)) = ((incoming || effect mark xs) || effect mark ys) := by
  simp only [← flagged mark _ ([] : Table Key Value),scan_append,join,Bool.or_assoc]

theorem may_skip (incoming : Bool) (reads : Reads Key (Option Value)) (table : Table Key Value) :
    (incoming || effect mark reads) = incoming ↔
      (scan mark table reads).flagged = false ∨ incoming = true := by
  rw [flagged]
  cases incoming <;> cases effect mark reads <;> decide

theorem replay_iff (base scratch : List Value) (later : Table Key Value)
    (p : Program (Address Key) (Option Value) Answer) :
    let prior := run (memory base scratch (lookup (settled ++ pending))) p
    let footprint := support prior.reads
    let summary := scan mark (settled ++ pending) footprint.other
    footprint.needed ≤ base.length → summary.needed ≤ settled.length →
    (recheck (settled ++ later) summary.misses = true ↔
      ∀ tail, run (memory base tail (lookup (settled ++ later))) p = prior) := by
  dsimp only
  intro terms positive
  have original := run_agrees (memory base scratch (lookup (settled ++ pending))) p
  have seen : Agrees (lookup (settled ++ pending))
      (support (run (memory base scratch (lookup (settled ++ pending))) p).reads).other :=
    (external _ _).mpr fun _ _ h => original _ h
  rw [checked_iff _ _ _ _ _ seen positive]
  constructor
  · exact fun known tail => run_eq_of_agrees _ _ _ (survives_append original terms known tail)
  · intro kept
    apply (external _ _).mpr
    intro k v h
    rw [← kept []] at h
    exact run_agrees _ _ _ h

def observe (incoming : Bool) (result : Observation (Address Key) (Option Value) Answer) :=
  (result.answer,incoming || effect mark (support result.reads).other)

theorem replay (incoming : Bool) (base scratch growth work : List Value)
    (published proposed : Table Key Value)
    (p : Program (Address Key) (Option Value) Answer) :
    let prior := run (memory base scratch (lookup (settled ++ pending))) p
    let footprint := support prior.reads
    let summary := scan mark (settled ++ pending) footprint.other
    footprint.needed ≤ base.length → summary.needed ≤ settled.length →
    recheck ((settled ++ published) ++ proposed) summary.misses = true →
    observe mark incoming (run (memory (base ++ growth) work
      (lookup ((settled ++ published) ++ proposed))) p) =
      (prior.answer,incoming || summary.flagged) := by
  dsimp only
  intro terms positive checked
  rw [List.append_assoc] at checked ⊢
  have keep := (replay_iff settled pending mark base scratch _ p terms positive).mp checked
    (growth ++ work)
  have rearrange : memory (base ++ growth) work (lookup (settled ++ (published ++ proposed))) =
      memory base (growth ++ work) (lookup (settled ++ (published ++ proposed))) := by
    funext a
    cases a <;> simp [memory]
  rw [rearrange,keep,flagged]
  rfl


/-- Keys and results can carry references which were never dereferenced.
Check them against the old term boundary as well. -/
structure Entry (ProgramId : Type z) (Query : Type*) (Key : Type u) (Answer : Type w) where
  stamp : ProgramId
  key : Query
  answer : Answer
  misses : List Key
  flagged : Bool

variable (reader : Reader ProgramId Query Key Value Answer)

/-- Query identity includes the semantic options. The stamp identifies
the owner and incarnation of the immutable data. The two bounds are
tested at insertion, before the next batch can grow either prefix. -/
def retain (stamp : ProgramId) (key : Query) (limit : Nat)
    (prior : Observation (Address Key) (Option Value) Answer) :
    Option (Entry ProgramId Query Key Answer) :=
  let footprint := support prior.reads
  let summary := scan mark (settled ++ pending) footprint.other
  if high (reader.inputs key ++ reader.exports prior.answer) ≤ limit ∧
      footprint.needed ≤ limit ∧ summary.needed ≤ settled.length then
    some ⟨stamp,key,prior.answer,summary.misses,summary.flagged⟩
  else none

variable [DecidableEq ProgramId] [DecidableEq Query]

def use (stamp : ProgramId) (key : Query) (incoming : Bool) (table : Table Key Value) :
    Option (Entry ProgramId Query Key Answer) → Option (Answer × Bool)
  | none => none
  | some entry =>
    if entry.stamp = stamp ∧ entry.key = key ∧ recheck table entry.misses then
      some (entry.answer,incoming || entry.flagged)
    else none

def resolve (stamp : ProgramId) (key : Query) (incoming : Bool)
    (base scratch : List Value) (table : Table Key Value)
    (saved : Option (Entry ProgramId Query Key Answer)) : Answer × Bool :=
  match use stamp key incoming table saved with
  | some result => result
  | none => observe mark incoming (run (memory base scratch (lookup table)) (reader.program stamp key))

theorem resolve_correct (stamp next : ProgramId) (key wanted : Query) (incoming : Bool)
    (base scratch growth work : List Value) (published proposed : Table Key Value) :
    let prior := run (memory base scratch (lookup (settled ++ pending))) (reader.program stamp key)
    let saved := retain settled pending mark reader stamp key base.length prior
    let table := (settled ++ published) ++ proposed
    resolve mark reader next wanted incoming (base ++ growth) work table saved =
      observe mark incoming (run (memory (base ++ growth) work (lookup table)) (reader.program next wanted)) := by
  dsimp only [resolve,retain]
  split
  · rename_i res used
    split at used
    · rename_i promotable
      rw [use] at used
      split at used
      · rename_i cond
        obtain ⟨rfl,rfl,checked⟩ := cond
        cases used
        exact (replay settled pending mark incoming base scratch growth work published proposed
          (reader.program _ _) promotable.2.1 promotable.2.2 checked).symm
      · contradiction
    · contradiction
  · rfl

namespace Examples

/-- The answer (a term reference) stays the same when the visibility
changes. A consumer observing the flag can tell the difference. -/
def visibility (_ : Nat) (value : Nat × Bool) := value.2

def program (key : Nat) : Program (Address Nat) (Option (Nat × Bool)) Nat :=
  .read (.inr key) fun
    | none => .pure 0
    | some row => .pure row.1

def read (table : Table Nat (Nat × Bool)) := run (memory [] [] (lookup table)) (program 2)

def old : Table Nat (Nat × Bool) := [(1,(0,false))]
def tentative : Table Nat (Nat × Bool) := [(2,(0,true))]
def accepted : Table Nat (Nat × Bool) := [(2,(0,false))]

theorem visibility_changes :
    (read (old ++ tentative)).answer = (read (old ++ accepted)).answer ∧
    observe visibility false (read (old ++ tentative)) ≠ observe visibility false (read (old ++ accepted)) ∧
    (scan visibility (old ++ tentative) (support (read (old ++ tentative)).reads).other).needed >
      old.length := by decide +kernel

theorem absent_to_present :
    let log := (support (read old).reads).other
    let summary := scan visibility old log
    summary.needed ≤ old.length ∧ ceiling old log > old.length ∧
    recheck (old ++ [(3,(0,false))]) summary.misses = true ∧
    recheck (old ++ accepted) summary.misses = false := by decide +kernel

theorem nested_read :
    let first := program 1
    let p := ReadOnlyQuery.bind first fun v => program (v + 2)
    let store := memory [] [] (lookup (old ++ tentative))
    let reads := (support (run store p).reads).other
    let roots := (support (run store first).reads).other
    (scan visibility (old ++ tentative) roots).needed ≤ old.length ∧
    (scan visibility (old ++ tentative) reads).needed > old.length ∧
    (scan visibility (old ++ tentative) reads).flagged = true := by decide +kernel

theorem rollback :
    bound (old ++ tentative) 2 ≤ (old ++ tentative).length ∧
    lookup (old ++ tentative) 2 ≠ lookup old 2 ∧
    (old ++ tentative).length = (old ++ accepted).length ∧
    lookup (old ++ tentative) 2 ≠ lookup (old ++ accepted) 2 := by decide +kernel

theorem observer :
    let log := (support (read (old ++ tentative)).reads).other
    let marked := (scan visibility (old ++ tentative) log).flagged
    (false || marked) ≠ false ∧ (true || marked) = true := by decide +kernel

end Examples

end Mettapedia.Machines.FrozenDeclarationReuse
