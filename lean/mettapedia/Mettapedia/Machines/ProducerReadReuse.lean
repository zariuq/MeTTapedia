module

public import Mettapedia.Machines.ReadOnlyQuery
public import Mettapedia.Machines.ConstraintPropagation
public import Mathlib.Data.List.Infix

/-!
# Reusing recursive generator rounds through producer reads

A generator may observe different snapshots while its callees discover
answers. Reuse is justified only if every observed answer list remains an
unchanged prefix of the final list. In an append-only computation, matching
lengths establish equality of the complete lists, including order and repeats.
This also covers a read which found no answers.

The operational model below reads successive snapshots; the comparison runs
the same pure adaptive program against one final store. They are distinct
algorithms. Version validation and the previous round's actual merge establish
that a skipped round cannot add support. This does not establish purity for
arbitrary language programs, a native hash-table correspondence, general
recursive completion, or a bound on C instructions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ProducerReadReuse

open ReadOnlyQuery

universe u v w

variable {Key : Type u} {Value : Type v} {Answer : Type w}

/-- One snapshot per read event; continuations depend on actual read values. -/
def runChanging (stores : Nat → Key → Value) (start : Nat) :
    Program Key Value Answer → Observation Key Value Answer
  | .pure answer => ⟨answer, []⟩
  | .read key next =>
      let value := stores start key
      let rest := runChanging stores (start + 1) (next value)
      ⟨rest.answer, (key, value) :: rest.reads⟩

/-- Agreement retains the entire result and read path, not just support. -/
theorem replay_changing_exact (stores : Nat → Key → Value)
    (final : Key → Value) (start : Nat) (program : Program Key Value Answer)
    (valid : Agrees final (runChanging stores start program).reads) :
    run final program = runChanging stores start program := by
  induction program generalizing start with
  | pure answer => rfl
  | read key next ih =>
      have here : final key = stores start key :=
        valid (key, stores start key) (by simp [runChanging])
      have tail : Agrees final
          (runChanging stores (start + 1) (next (stores start key))).reads := by
        intro observed member
        exact valid observed (by simp [runChanging, member])
      simp only [run, runChanging, here, ih (stores start key) (start + 1) tail]

variable {Item : Type v}

def versions (reads : Reads Key (List Item)) : Reads Key Nat :=
  reads.map fun read => (read.1, read.2.length)

/-- The observed lists may grow, but cannot be replaced or rearranged. -/
def ExtendsReads (final : Key → List Item) (reads : Reads Key (List Item)) : Prop :=
  ∀ read ∈ reads, read.2 <+: final read.1

theorem version_agreement_iff (final : Key → List Item)
    (reads : Reads Key (List Item)) :
    Agrees (fun key => (final key).length) (versions reads) ↔
      ∀ read ∈ reads, (final read.1).length = read.2.length := by
  constructor
  · intro agrees read member
    exact agrees (read.1, read.2.length) (List.mem_map.mpr ⟨read, member, rfl⟩)
  · intro lengths read member
    obtain ⟨original, belongs, rfl⟩ := List.mem_map.mp member
    exact lengths original belongs

/-- Length is a complete change token only under the append-only law. -/
theorem equal_versions_agree (final : Key → List Item)
    (reads : Reads Key (List Item)) (extension : ExtendsReads final reads)
    (valid : checkReads (fun key => (final key).length) (versions reads) = true) :
    Agrees final reads := by
  have lengths := (version_agreement_iff final reads).mp
    ((checkReads_iff _ _).mp valid)
  intro read member
  exact ((extension read member).eq_of_length (lengths read member).symm).symm

theorem version_replay_exact (stores : Nat → Key → List Item)
    (final : Key → List Item) (start : Nat)
    (program : Program Key (List Item) Answer)
    (extension : ExtendsReads final (runChanging stores start program).reads)
    (valid : checkReads (fun key => (final key).length)
      (versions (runChanging stores start program).reads) = true) :
    run final program = runChanging stores start program :=
  replay_changing_exact stores final start program
    (equal_versions_agree final _ extension valid)

/-- A purity license belongs to a particular immutable region snapshot.
Producer versions certify its reads only while that region version is retained.
This does not certify a native mutation counter's snapshot interpretation. -/
theorem region_version_replay_exact {Region Version : Type*}
    (regions : Version → Region) (licensed current : Version)
    (unchanged : current = licensed)
    (program : Region → Program Key (List Item) Answer)
    (stores : Nat → Key → List Item) (final : Key → List Item) (start : Nat)
    (extension : ExtendsReads final
      (runChanging stores start (program (regions licensed))).reads)
    (valid : checkReads (fun key => (final key).length)
      (versions (runChanging stores start (program (regions licensed))).reads) = true) :
    run final (program (regions current)) =
      runChanging stores start (program (regions licensed)) := by
  subst current
  exact version_replay_exact stores final start _ extension valid

/-- Independent callers may materialize fresh views of the same observation. -/
theorem fresh_materialization_exact (stores : Nat → Key → List Item)
    (final : Key → List Item) (start : Nat)
    (program : Program Key (List Item) Answer)
    (extension : ExtendsReads final (runChanging stores start program).reads)
    (valid : checkReads (fun key => (final key).length)
      (versions (runChanging stores start program).reads) = true)
    {Invocation Result : Type*} (materialize : Invocation → Answer → Result)
    (invocation : Invocation) :
    materialize invocation (run final program).answer =
      materialize invocation (runChanging stores start program).answer := by
  rw [version_replay_exact stores final start program extension valid]

/-- The previous round really merged its result before it can be skipped. -/
theorem reusable_round_adds_no_support [DecidableEq Answer]
    (stores : Nat → Key → List Item) (final : Key → List Item) (start : Nat)
    (program : Program Key (List Item) (Finset Answer))
    (before current : Finset Answer)
    (merged : before ∪ (runChanging stores start program).answer ⊆ current)
    (extension : ExtendsReads final (runChanging stores start program).reads)
    (valid : checkReads (fun key => (final key).length)
      (versions (runChanging stores start program).reads) = true) :
    current ∪ (run final program).answer = current := by
  rw [version_replay_exact stores final start program extension valid]
  exact Finset.union_eq_left.mpr (Finset.subset_union_right.trans merged)

/-- A first read and a later different revision cannot both validate. -/
theorem mixed_revision_rejected (final : Key → Nat)
    (key : Key) (first second : Nat) (different : first ≠ second) :
    checkReads final [(key, first), (key, second)] = false := by
  have unequal : ¬ Agrees final [(key, first), (key, second)] := by
    intro valid
    exact different ((valid (key, first) (by simp)).symm.trans
      (valid (key, second) (by simp)))
  cases checked : checkReads final [(key, first), (key, second)] with
  | false => rfl
  | true => exact False.elim (unequal ((checkReads_iff _ _).mp checked))

/-- If a previously empty producer gains an answer, its reader must run again. -/
theorem empty_read_growth_rejected (final : Key → List Item) (key : Key)
    (nonempty : final key ≠ []) :
    checkReads (fun key => (final key).length)
      (versions [(key, ([] : List Item))]) = false := by
  have positive : (final key).length ≠ 0 := by simpa using nonempty
  simp [checkReads, versions, positive]

/-! ## Positive and negative controls -/

def headOrZero : Program Unit (List Nat) Nat :=
  .read () fun answers => .pure (answers.headD 0)

def firstEmpty : Nat → Unit → List Nat := fun _ _ => []
def oneAnswer : Unit → List Nat := fun _ => [7]

def answerFromRegion (region : Nat) : Program Unit (List Nat) Nat :=
  .read () fun _ => .pure region

theorem unchanged_producers_do_not_certify_the_region :
    checkReads (fun _ : Unit => 0)
      (versions (run (fun _ => []) (answerFromRegion 0)).reads) = true ∧
    (run (fun _ => []) (answerFromRegion 0)).answer ≠
      (run (fun _ => []) (answerFromRegion 1)).answer := by decide

theorem absence_is_a_dependency :
    (runChanging firstEmpty 0 headOrZero).answer = 0 ∧
    (run oneAnswer headOrZero).answer = 7 ∧
    checkReads (fun key => (oneAnswer key).length)
      (versions (runChanging firstEmpty 0 headOrZero).reads) = false := by decide

theorem length_alone_does_not_certify_replacement :
    ([1] : List Nat).length = [2].length ∧
    (run (fun _ : Unit => [1]) headOrZero).answer ≠
      (run (fun _ : Unit => [2]) headOrZero).answer := by decide

theorem equal_support_does_not_certify_order_or_multiplicity :
    ([1, 2] : List Nat).toFinset = [2, 1, 1].toFinset ∧
      ([1, 2] : List Nat) ≠ [2, 1, 1] := by decide

def changingPair : Program Bool (List Nat) (List Nat × List Nat) :=
  .read false fun left => .read true fun right => .pure (left, right)

def stableSnapshots : Nat → Bool → List Nat := fun time key =>
  if key then [time] else [3, 3]

theorem changing_unread_snapshots_preserve_the_full_answer :
    run (fun key => if key then [1] else [3, 3]) changingPair =
      runChanging stableSnapshots 0 changingPair := by rfl

def mixedSameProducer : Program Unit (List Nat) (List Nat × List Nat) :=
  .read () fun left => .read () fun right => .pure (left, right)

theorem overwriting_the_first_revision_is_unsound :
    (runChanging (fun time _ => List.replicate time 7) 0 mixedSameProducer).answer =
      ([], [7]) ∧
    (run oneAnswer mixedSameProducer).answer = ([7], [7]) ∧
    checkReads (fun key => (oneAnswer key).length)
      (versions (runChanging (fun time _ => List.replicate time 7)
        0 mixedSameProducer).reads) = false := by decide

#print axioms replay_changing_exact
#print axioms equal_versions_agree
#print axioms version_replay_exact
#print axioms reusable_round_adds_no_support
#print axioms overwriting_the_first_revision_is_unsound

namespace Ordered

/-! A reader can also reuse an incomplete prefix. Suppose one occurrence
of a pure continuation is applied to an append-only producer, in order.
Publishing an already known answer is silent. Other work may add answers
on either side of the read. The cursor is local to that occurrence and
interpretation. -/

variable {A : Type*} [DecidableEq A]

def publish (rows : List A) : List A → List A
  | [] => rows
  | a :: rest => publish (if a ∈ rows then rows else rows ++ [a]) rest

theorem publish_append (rows xs ys : List A) :
    publish rows (xs ++ ys) = publish (publish rows xs) ys := by
  induction xs generalizing rows with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, publish, ih]

theorem publish_prefix (rows candidates : List A) :
    ∃ tail, publish rows candidates = rows ++ tail := by
  induction candidates generalizing rows with
  | nil => exact ⟨[], by simp [publish]⟩
  | cons a rest ih =>
    rw [publish]
    split
    · exact ih rows
    · obtain ⟨tail, h⟩ := ih (rows ++ [a])
      exact ⟨a :: tail, by simpa using h⟩

theorem mem_publish {a : A} (rows candidates : List A) :
    a ∈ publish rows candidates ↔ a ∈ rows ∨ a ∈ candidates := by
  induction candidates generalizing rows with
  | nil => simp [publish]
  | cons b rest ih =>
    rw [publish, ih]
    split <;> simp only [List.mem_append, List.mem_cons] <;> grind

theorem silent {rows old : List A} (seen : old ⊆ rows) : publish rows old = rows := by
  induction old with
  | nil => rfl
  | cons a rest ih =>
    rw [publish, ite_eq_left (seen List.mem_cons_self)]
    exact ih (fun _ h => seen (List.mem_cons_of_mem _ h))

structure Cursor (A : Type*) where
  rows : List A
  used : Nat

def Valid (k : A → List A) (c : Cursor A) : Prop :=
  c.used ≤ c.rows.length ∧ (c.rows.take c.used).flatMap k ⊆ c.rows

structure Round (A : Type*) where
  early : List A
  late : List A

def restart (k : A → List A) (r : Round A) (rows : List A) : List A :=
  let now := publish rows r.early
  publish now (now.flatMap k ++ r.late)

def resume (k : A → List A) (r : Round A) (c : Cursor A) : Cursor A :=
  let now := publish c.rows r.early
  ⟨publish now ((now.drop c.used).flatMap k ++ r.late), now.length⟩

/-- Only the new answers need to enter the continuation. Equality here
is list equality, including the first appearance order. -/
theorem round_exact (k : A → List A) (r : Round A) {c : Cursor A} (h : Valid k c) :
    (resume k r c).rows = restart k r c.rows ∧ Valid k (resume k r c) := by
  let now := publish c.rows r.early
  have passed : (now.take c.used).flatMap k ⊆ now := by
    obtain ⟨more, hm⟩ := publish_prefix c.rows r.early
    dsimp [now]
    rw [hm, List.take_append_of_le_length h.1]
    exact fun _ ha => List.mem_append_left _ (h.2 ha)
  have cut : now.flatMap k =
      (now.take c.used).flatMap k ++ (now.drop c.used).flatMap k := by
    rw [← List.flatMap_append, List.take_append_drop]
  have eq : (resume k r c).rows = restart k r c.rows := by
    change publish now ((now.drop c.used).flatMap k ++ r.late) =
      publish now (now.flatMap k ++ r.late)
    rw [cut, List.append_assoc, publish_append now ((now.take c.used).flatMap k), silent passed]
  refine ⟨eq, ?_⟩
  have keep : now.flatMap k ⊆ restart k r c.rows :=
    fun _ ha => (mem_publish now _).mpr (.inr (List.mem_append_left _ ha))
  have preserved : ∃ tail, restart k r c.rows = now ++ tail := publish_prefix now _
  obtain ⟨tail, ht⟩ := preserved
  unfold Valid
  rw [eq, ht]
  change now.length ≤ (now ++ tail).length ∧
    ((now ++ tail).take now.length).flatMap k ⊆ now ++ tail
  rw [List.take_left, ← ht]
  exact ⟨by rw [ht, List.length_append]; omega, keep⟩

/-- Count only entries supplied to this read, separately from the work
of each continuation or the time to find its keys. -/
def visits (k : A → List A) : List (Round A) → Cursor A → Nat
  | [], _ => 0
  | r :: rs, c => ((publish c.rows r.early).drop c.used).length +
                     visits k rs (resume k r c)

theorem rounds_exact (k : A → List A) (rs : List (Round A)) {c : Cursor A}
    (h : Valid k c) :
    let last := rs.foldl (fun x r => resume k r x) c
    last.rows = rs.foldl (fun xs r => restart k r xs) c.rows ∧
      Valid k last ∧ c.used + visits k rs c = last.used := by
  induction rs generalizing c with
  | nil => exact ⟨rfl, h, by simp [visits]⟩
  | cons r rs ih =>
    obtain ⟨he, hv⟩ := round_exact k r h
    obtain ⟨rows, valid, cost⟩ := ih hv
    simp only [List.foldl_cons, visits, List.length_drop]
    refine ⟨by rw [← he]; exact rows, valid, ?_⟩
    have enough : c.used ≤ (publish c.rows r.early).length := by
      obtain ⟨tail, ht⟩ := publish_prefix c.rows r.early
      rw [ht, List.length_append]
      exact h.1.trans (Nat.le_add_right _ _)
    rw [← cost]
    have used : (resume k r c).used = (publish c.rows r.early).length := rfl
    omega

/-- Changing what a continuation means can make an old input productive
again even if the answer count did not change. -/
example :
    let c : Cursor Nat := ⟨[0], 1⟩
    let r : Round Nat := ⟨[], []⟩
    Valid (fun _ => []) c ∧
      (resume (fun _ => [1]) r c).rows ≠ restart (fun _ => [1]) r c.rows := by
  simp [Valid, resume, restart, publish]

end Ordered

end Mettapedia.Machines.ProducerReadReuse
