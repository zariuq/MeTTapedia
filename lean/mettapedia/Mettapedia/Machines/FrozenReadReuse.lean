module

public import Mettapedia.Machines.ReadCertifiedQueryReuse

/-!
# Reusing a worker's readings across frozen prefixes

A worker sees the immutable prefix and a private suffix. When
publication advances, a slot from that suffix may become the
number of a new public term. Comparing it to the new bound would
allow one incarnation of the slot to stand for another.

A pure adaptive observer can consult terms and other facts. The
latter include negative observations. Compress its record of term
reads to one bound while retaining the other observations. We
characterize preservation of the complete result and read path
under every possible new suffix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.FrozenReadReuse

open ReadOnlyQuery

universe u v w z

abbrev Address (Key : Type u) := Sum Nat Key
abbrev Facts (Key : Type u) (Value : Type v) := Key → Option Value

variable {Key : Type u} {Value : Type v} {Answer : Type w}
    {ProgramId : Type z}

/-- The other facts may describe the revision of a definition,
which universe parameters are allowed, or the absence of a name. -/
def memory (base privatePart : List Value) (facts : Facts Key Value) :
    Address Key → Option Value
  | .inl i => (base ++ privatePart)[i]?
  | .inr key => facts key

structure Support (Key : Type u) (Value : Type v) where
  needed : Nat
  other : Reads Key (Option Value)

def support : Reads (Address Key) (Option Value) → Support Key Value
  | [] => ⟨0,[]⟩
  | (.inl i,_) :: reads =>
    let rest := support reads
    {rest with needed := max (i+1) rest.needed}
  | (.inr k,v) :: reads =>
    let rest := support reads
    {rest with other := (k,v) :: rest.other}

theorem enough (reads : Reads (Address Key) (Option Value)) (n : Nat) :
    (support reads).needed ≤ n ↔ ∀ i value, (.inl i,value) ∈ reads → i < n := by
  induction reads with
  | nil => simp [support]
  | cons pair tail ih =>
    rcases pair with ⟨i | k,v⟩
    · simp [support,ih,max_le_iff,or_imp,forall_and]
    · simp [support,ih]

theorem external (facts : Facts Key Value) (reads : Reads (Address Key) (Option Value)) :
    Agrees facts (support reads).other ↔
      ∀ k v, (.inr k,v) ∈ reads → facts k = v := by
  induction reads with
  | nil => simp [support,Agrees]
  | cons pair tail ih =>
    rcases pair with ⟨i | k,v⟩
    · simp [support,ih]
    · change Agrees facts ((k,v) :: (support tail).other) ↔ _
      rw [Agrees,List.forall_mem_cons]
      change facts k = v ∧ Agrees facts (support tail).other ↔ _
      simp [ih,or_imp,forall_and]

theorem in_base (base suffix : List Value) (facts : Facts Key Value)
    {i : Nat} (old : i < base.length) :
    memory base suffix facts (.inl i) = base[i]? := by
  rw [memory,List.getElem?_append_left old]

variable {base localData : List Value} {prior : Facts Key Value}
    {reads : Reads (Address Key) (Option Value)}

theorem survives_append (original : Agrees (memory base localData prior) reads)
    (bound : (support reads).needed ≤ base.length)
    {facts : Facts Key Value} (retained : Agrees facts (support reads).other)
    (suffix : List Value) : Agrees (memory base suffix facts) reads := by
  rintro ⟨i | k,v⟩ hit
  · have old := (enough reads base.length).mp bound i v hit
    exact (in_base _ _ _ old).trans ((in_base _ localData prior old).symm.trans (original _ hit))
  · exact (external facts reads).mp retained k v hit

/-- After a shrink a former positive read fails. After enough
growth a former negative read succeeds. Neither is portable. -/
theorem varying (exampleValue : Value) (base : List Value) (facts : Facts Key Value)
    (i : Nat) (later : base.length ≤ i) :
    memory base [] facts (.inl i) ≠
      memory base (List.replicate (i+1) exampleValue) facts (.inl i) := by
  rw [memory,memory,List.append_nil,List.getElem?_eq_none later]
  have present : i < (base ++ List.replicate (i+1) exampleValue).length := by simp; omega
  rw [List.getElem?_eq_getElem present]
  nofun

theorem necessary (exampleValue : Value) (facts : Facts Key Value)
    (survives : ∀ suffix, Agrees (memory base suffix facts) reads) :
    (support reads).needed ≤ base.length ∧ Agrees facts (support reads).other := by
  constructor
  · apply (enough reads _).mpr
    intro i v hit
    by_contra later
    exact varying exampleValue base facts i (Nat.le_of_not_gt later)
      ((survives [] _ hit).trans (survives _ _ hit).symm)
  · exact (external _ _).mpr fun _ _ h => survives [] _ h

/-- For an adaptive program this is an equivalence on observations.
An answer alone could coincide despite completely different reads. -/
theorem preserves_iff (exampleValue : Value) (base privatePart : List Value)
    (old newFacts : Facts Key Value) (program : Program (Address Key) (Option Value) Answer) :
    let prior := run (memory base privatePart old) program
    (∀ suffix, run (memory base suffix newFacts) program = prior) ↔
      (support prior.reads).needed ≤ base.length ∧ Agrees newFacts (support prior.reads).other := by
  dsimp only
  constructor
  · intro reuse
    apply necessary exampleValue
    intro suffix
    rw [← reuse suffix]
    exact run_agrees _ _
  · rintro ⟨enoughSpace,other⟩ suffix
    exact run_eq_of_agrees _ _ program
      (survives_append (run_agrees _ _) enoughSpace other suffix)


def high : List Nat → Nat
  | [] => 0
  | i :: rest => max (i+1) (high rest)

theorem high_iff (addresses : List Nat) (n : Nat) :
    high addresses ≤ n ↔ ∀ i ∈ addresses, i < n := by
  induction addresses with
  | nil => simp [high]
  | cons i rest ih => simp [high,ih,max_le_iff]

/-- Every live reference in a key or result must continue to
denote its old object. An absent slot is never a live reference. -/
def Live (base privatePart : List Value) (addresses : List Nat) :=
  ∀ i ∈ addresses, ∀ suffix : List Value,
    ∃ v, (base ++ privatePart)[i]? = some v ∧ (base ++ suffix)[i]? = some v

theorem live_iff (base privatePart : List Value) (addresses : List Nat) :
    Live base privatePart addresses ↔ high addresses ≤ base.length := by
  rw [high_iff]
  constructor
  · intro all i mem
    obtain ⟨x,_,visible⟩ := all i mem []
    rw [List.append_nil] at visible
    exact (List.getElem?_eq_some_iff.mp visible).1
  · intro within i mem suffix
    have old := within i mem
    exact ⟨base[i],by rw [List.getElem?_append_left old,List.getElem?_eq_getElem old],
      by rw [List.getElem?_append_left old,List.getElem?_eq_getElem old]⟩

variable {Query : Type*}

/-- Each operation identifies term references in the key and result.
Counts, modes and numeric flags need not be term references. Semantic
identity includes the owner of the term table and the program version. -/
structure Reader (ProgramId : Type z) (Query : Type*) (Key : Type u) (Value : Type v)
    (Answer : Type w) where
  program : ProgramId → Query → Program (Address Key) (Option Value) Answer
  inputs : Query → List Nat
  exports : Answer → List Nat

structure Saved (ProgramId : Type z) (Query : Type*) (Key : Type u) (Value : Type v)
    (Answer : Type w) where
  stamp : ProgramId
  key : Query
  answer : Answer
  other : Reads Key (Option Value)

variable (reader : Reader ProgramId Query Key Value Answer)

/-- Examine a completed result against the publication boundary that
held when it was produced. No references from a private suffix enter
the cache. Reads on external facts must still be checked on a hit. -/
def save (stamp : ProgramId) (q : Query) (limit : Nat)
    (result : Observation (Address Key) (Option Value) Answer) :
    Option (Saved ProgramId Query Key Value Answer) :=
  let footprint := support result.reads
  if high (reader.inputs q ++ reader.exports result.answer) ≤ limit ∧ footprint.needed ≤ limit
  then some ⟨stamp,q,result.answer,footprint.other⟩
  else none

section
variable [DecidableEq ProgramId] [DecidableEq Query] [DecidableEq Value]

def hit (stamp : ProgramId) (q : Query) (facts : Facts Key Value) :
    Option (Saved ProgramId Query Key Value Answer) → Option Answer
  | none => none
  | some entry =>
    if entry.stamp = stamp ∧ entry.key = q ∧ checkReads facts entry.other = true
    then some entry.answer else none

def resolve (stamp : ProgramId) (q : Query) (base suffix : List Value)
    (facts : Facts Key Value) (saved : Option (Saved ProgramId Query Key Value Answer)) :
    Answer × Nat :=
  match hit stamp q facts saved with
  | some v => (v,0)
  | none => ((run (memory base suffix facts) (reader.program stamp q)).answer,1)

theorem hit_iff (stamp next : ProgramId) (q wanted : Query) (base privatePart : List Value)
    (facts : Facts Key Value) (result : Observation (Address Key) (Option Value) Answer) (a : Answer) :
    hit next wanted facts (save reader stamp q base.length result) = some a ↔
      stamp = next ∧ q = wanted ∧ result.answer = a ∧
        Live base privatePart (reader.inputs q ++ reader.exports result.answer) ∧
        (support result.reads).needed ≤ base.length ∧ Agrees facts (support result.reads).other := by
  rw [live_iff,save]
  split
  · simp only [hit,ite_eq_iff,Option.some.injEq,checkReads_iff]
    grind
  · simp only [hit]
    grind

theorem exact_hit (exampleValue : Value) (stamp next : ProgramId) (q wanted : Query)
    (base privatePart : List Value) (old newFacts : Facts Key Value) (a : Answer) :
    let prior := run (memory base privatePart old) (reader.program stamp q)
    hit next wanted newFacts (save reader stamp q base.length prior) = some a ↔
      stamp = next ∧ q = wanted ∧ prior.answer = a ∧
        Live base privatePart (reader.inputs q ++ reader.exports prior.answer) ∧
        ∀ suffix, run (memory base suffix newFacts) (reader.program stamp q) = prior := by
  dsimp only
  have exactReads := preserves_iff exampleValue base privatePart old newFacts (reader.program stamp q)
  dsimp only at exactReads
  rw [hit_iff reader stamp next q wanted base privatePart,exactReads]

/-- Any number of public appends and a possibly unrelated new
private suffix. On a miss, execute the entire current query. -/
theorem resolve_correct (stamp next : ProgramId) (q wanted : Query)
    (base privatePart growth scratch : List Value) (old newFacts : Facts Key Value) :
    let prior := run (memory base privatePart old) (reader.program stamp q)
    (resolve reader next wanted (base ++ growth) scratch newFacts
      (save reader stamp q base.length prior)).1 =
    (run (memory (base ++ growth) scratch newFacts) (reader.program next wanted)).answer := by
  dsimp only [resolve]
  split
  · rename_i result accepted
    have ok := (hit_iff reader stamp next q wanted base privatePart newFacts _ result).mp accepted
    obtain ⟨rfl,rfl,rfl,_,bound,kept⟩ := ok
    have agree := survives_append (run_agrees _ _) bound kept (growth ++ scratch)
    have same := run_eq_of_agrees _ _ _ agree
    have moved : memory (base ++ growth) scratch newFacts =
        memory base (growth ++ scratch) newFacts := by
      funext address
      cases address <;> simp [memory]
    rw [moved,same]
  · rfl

end


namespace Examples

/-- Look up a term, then consult an optional refinement of its head.
The second component is a count, never an address. -/
def lookup : Reader Nat Nat Nat Nat (Nat × Nat) where
  inputs i := [i]
  exports v := [v.1]
  program version i := .read (.inl i) fun
    | none => .pure (i,0)
    | some h => .read (.inr h) fun
      | none => .pure (i,h + version)
      | some found => .pure (found,h + version)

def absent : Facts Nat Nat := fun _ => none

def issued (base privatePart : List Nat) (facts : Facts Nat Nat) (key : Nat) :=
  save lookup 2 key base.length (run (memory base privatePart facts) (lookup.program 2 key))

theorem surviving :
    resolve lookup 2 0 [9,37] [4] (fun k => if k = 17 then some 0 else none)
      (issued [9] [88] absent 0) = ((0,11),0) := by decide

theorem private_input :
    issued [9] [88] absent 1 = none ∧
    resolve lookup 2 1 [9,37] [] absent (issued [9] [88] absent 1) = ((1,39),1) := by
  constructor <;> rfl

theorem private_result :
    issued [9] [88] (fun _ => some 1) 0 = none := rfl

theorem changed_absence :
    resolve lookup 2 0 [9,37] [] (fun _ => some 1) (issued [9] [] absent 0) = ((1,11),1) := by
  rfl

theorem changed_program :
    resolve lookup 3 0 [9,37] [] absent (issued [9] [] absent 0) = ((0,12),1) := by
  rfl

/-- Checking yesterday's private address against today's larger
prefix incorrectly returns the old count without doing the read. -/
theorem late_boundary :
    let prior := run (memory [9] [88] absent) (lookup.program 2 1)
    resolve lookup 2 1 [9,37] [] absent (save lookup 2 1 2 prior) = ((1,90),0) ∧
    (run (memory [9,37] [] absent) (lookup.program 2 1)).answer = (1,39) := by
  constructor <;> rfl

/-- Two answers can coincide by accident. The observation
still changes when one formerly missing address is supplied. -/
theorem same_answer :
    let p : Program (Address Nat) (Option Nat) Bool := .read (.inl 1) fun _ => .pure true
    let x := run (memory [9] [] absent) p
    let y := run (memory [9] [88] absent) p
    x.answer = y.answer ∧ x.reads ≠ y.reads := by decide

end Examples

end Mettapedia.Machines.FrozenReadReuse
