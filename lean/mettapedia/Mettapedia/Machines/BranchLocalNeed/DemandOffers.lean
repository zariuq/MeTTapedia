module

public import Mettapedia.Machines.BranchLocalNeed.AddressedPaths
public import Mettapedia.Machines.BranchLocalNeed.LocalStepFrontier

/-!
# A second face of branch-local need: offers to a scheduler

A completed value is stable by cell identity. A choice of *how to
evaluate* an unforced cell is local to an attempt. A retry of that very
cell can make another choice. The question records the cell and the
branch prefix at the attempt; the answer selects an occurrence, not a
rule name or the result it might eventually produce.

This interface constructs just the indicated successor at a fork.
Enumerating the interface reconstructs the original ordered advance,
including the work and receipt graphs. No language-specific changes to
the allocation, local step or commit protocol are required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BranchLocalNeed.DemandOffers

open NeedReference

structure Site where
  cell : CellId
  prefixPath : WorldPath
  extra : ℕ
  deriving DecidableEq

abbrev Reply (site : Site) := Fin (site.extra + 2)

def menu (site : Site) : List (Reply site) := List.finRange _

inductive Turn (M : Type) where
  | next : M → Turn M
  | request (q : Site) (select : Reply q → M) : Turn M

def Turn.all {M : Type} : Turn M → List M
  | .next m => [m]
  | .request q select => (menu q).map select

def Turn.follow {M : Type} (world : ∀ q, Reply q) : Turn M → M
  | .next m => m
  | .request q select => select (world q)

theorem Turn.follow_mem {M : Type} (world : ∀ q, Reply q) (t : Turn M) :
    t.follow world ∈ t.all := by
  cases t with
  | next => exact List.mem_singleton_self _
  | request q f => exact List.mem_map.mpr ⟨_, List.mem_finRange (world q), rfl⟩

variable {O L K U V F N E : Type}

local notation "M" => Machine O L K U V F N E
local notation "C" => CellRecord O V F

/-- Select before constructing the successor. The split path records
the position even for duplicate entries in the rule menu. -/
def enter (m : M) (cell : CellId) (stack : List (Frame K)) (record : C)
    (position : Nat) (chosen : U × L) : M :=
  let owner := m.world.nextEvaluator
  let started := { m.world with nextEvaluator := owner + 1 }
  let fork := (started.fork position).setKnownCache cell record (.evaluating owner)
  let marked := recorded (recorded fork (.evaluate cell owner)) (.chooseRule cell chosen.1)
  finished m marked (.run chosen.2 (.commit cell owner :: stack)) 1 1 2 0

theorem enter_all (m : M) (cell : CellId) (stack : List (Frame K)) (record : C)
    (options : List (U × L)) (offset : ℕ) :
    (List.finRange options.length).map (fun i => enter m cell stack record (offset + i.val) (options.get i)) =
    branchAlternatives m { m.world with nextEvaluator := m.world.nextEvaluator + 1 }
      cell record m.world.nextEvaluator stack offset options := by
  induction options generalizing offset with
  | nil => rfl
  | cons pair tail ih =>
    rw [show List.finRange (pair :: tail).length = (0 : Fin (tail.length + 1)) ::
      (List.finRange tail.length).map Fin.succ from List.finRange_succ,
      List.map_cons, List.map_map, branchAlternatives]
    apply congrArg (List.cons _)
    rw [← ih]
    apply List.map_congr_left
    intro i _
    simp [Nat.add_comm, Nat.add_left_comm]

variable (ext : NeedLocalSteps.Extension O L K U V F N E)

/-- Deterministic steps use the existing machine, including its halt
convention. Only a genuine choice is presented as an unanswered question. -/
def silent (m : M) : Turn M := .next ((NeedLocalSteps.advance ext m).headD m)

def offer (m : M) : Turn M :=
  match m.control with
  | .force cell stack =>
    match m.world.heap.lookup cell with
    | some record =>
      match record.cache with
      | .suspended =>
        match ext.reference.alternatives record.origin with
        | a :: b :: rest =>
          .request ⟨cell, m.world.path, rest.length⟩ fun i =>
            enter m cell stack record i.val ((a :: b :: rest).get i)
        | _ => silent ext m
      | _ => silent ext m
    | none => silent ext m
  | _ => silent ext m

theorem silent_all (m : M) (small : (NeedLocalSteps.step ext m).length ≤ 1) :
    (silent ext m).all = NeedLocalSteps.advance ext m := by
  unfold silent Turn.all NeedLocalSteps.advance
  cases h : NeedLocalSteps.step ext m with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons => simp [h] at small

theorem offer_all (m : M) : (offer ext m).all = NeedLocalSteps.advance ext m := by
  let single : Spec O L K U V F N E := { ext.reference with alternatives := fun _ => [] }
  have one := step_length_le single 1 (Nat.le_refl _) (by intro o; exact Nat.zero_le _) m
  cases shape : m.control with
  | halted out =>
    rw [offer, shape]
    apply silent_all
    simp [NeedLocalSteps.step, step, shape]
  | returned out stack =>
    rw [offer, shape]
    apply silent_all
    simpa only [NeedLocalSteps.step, step, shape, single] using one
  | run state stack =>
    rw [offer, shape]
    apply silent_all
    cases l : ext.localStep state with
    | none => simpa only [NeedLocalSteps.step, step, shape, l, single] using one
    | some => simp [NeedLocalSteps.step, shape, l]
  | force cell stack =>
    cases found : m.world.heap.lookup cell with
    | none =>
      simpa only [offer, shape, found] using silent_all ext m
        (by simp [NeedLocalSteps.step, step, shape, found])
    | some record =>
      cases cache : record.cache with
      | value | stableFault | evaluating =>
        simpa only [offer, shape, found, cache] using silent_all ext m
          (by simp [NeedLocalSteps.step, step, shape, found, cache])
      | suspended =>
        cases options : ext.reference.alternatives record.origin with
        | nil =>
          simpa only [offer, shape, found, cache, options] using silent_all ext m
            (by simp [NeedLocalSteps.step, step, shape, found, cache, options])
        | cons a tail =>
          cases tail with
          | nil =>
            simpa only [offer, shape, found, cache, options] using silent_all ext m
              (by simp [NeedLocalSteps.step, step, shape, found, cache, options])
          | cons b rest =>
            have split := enter_all m cell stack record (a :: b :: rest) 0
            simp only [Nat.zero_add] at split
            simp only [offer, shape, found, cache, options, Turn.all, menu, NeedLocalSteps.advance,
              NeedLocalSteps.step, step, branchAlternatives]
            exact split

theorem advance_grows (m n : M) (member : n ∈ NeedLocalSteps.advance ext m) :
    m.world.path <+: n.world.path := by
  unfold NeedLocalSteps.advance at member
  split at member
  · rw [List.mem_singleton.mp member]
  · exact NeedAddressedPaths.local_grows ext m n member

theorem request_shape {m : M} {q : Site} {f : Reply q → M}
    (asked : offer ext m = .request q f) :
    q.prefixPath = m.world.path ∧ ∀ i, (f i).world.path = q.prefixPath ++ [i.val] := by
  unfold offer at asked
  split at asked <;> try contradiction
  split at asked <;> try contradiction
  split at asked <;> try contradiction
  split at asked <;> try contradiction
  cases asked
  exact ⟨rfl, fun _ => rfl⟩

/-- A world supplies one position per possible request. Positions at
unreached sites are irrelevant. -/
abbrev Policy := ∀ q : Site, Reply q

def walk (w : Policy) (m : M) : ℕ → M
  | 0 => m
  | n+1 => (offer ext (walk w m n)).follow w

def Path (states : ℕ → M) : Prop :=
  ∀ n, states (n+1) ∈ NeedLocalSteps.advance ext (states n)

theorem walk_path (w : Policy) (m : M) : Path ext (walk ext w m) := by
  intro n
  rw [walk, ← offer_all]
  exact Turn.follow_mem _ _

theorem path_grows {s : ℕ → M} (h : Path ext s) {n k : ℕ} (le : k ≤ n) :
    (s k).world.path <+: (s n).world.path := by
  induction le with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (advance_grows ext _ _ (h _))

/-- The order on labels is irrelevant: a read at a step fixes its
answer by its position in that step's public menu. -/
def Read (s : ℕ → M) (n : ℕ) (q : Site) (r : Reply q) : Prop :=
  ∃ f, offer ext (s n) = .request q f ∧ s (n+1) = f r

theorem read_path {s : ℕ → M} {n : ℕ} {q : Site} {r : Reply q} (h : Read ext s n q r) :
    (s n).world.path = q.prefixPath ∧ (s (n+1)).world.path = q.prefixPath ++ [r.val] := by
  obtain ⟨f, asked, next⟩ := h
  obtain ⟨here,there⟩ := request_shape ext asked
  exact ⟨here.symm, by rw [next, there]⟩

theorem read_unique {s : ℕ → M} (path : Path ext s) {i j : ℕ} {q : Site} {a b : Reply q}
    (first : Read ext s i q a) (second : Read ext s j q b) : i = j ∧ a = b := by
  obtain ⟨left, atLeft⟩ := read_path ext first
  obtain ⟨right, atRight⟩ := read_path ext second
  have eq : i = j := by
    rcases lt_trichotomy i j with less|same|more
    · have h := (path_grows ext path (Nat.succ_le_of_lt less)).length_le
      rw [atLeft, right, List.length_append, List.length_singleton] at h
      omega
    · exact same
    · have h := (path_grows ext path (Nat.succ_le_of_lt more)).length_le
      rw [atRight, left, List.length_append, List.length_singleton] at h
      omega
  subst j
  exact ⟨rfl, Fin.ext (List.cons.inj (List.append_cancel_left (atLeft.symm.trans atRight))).1⟩

theorem walk_eq_iff (w : Policy) {s : ℕ → M} (h : Path ext s) :
    walk ext w (s 0) = s ↔ ∀ n q r, Read ext s n q r → w q = r := by
  constructor
  · intro eq n q r used
    obtain ⟨f, offered, next⟩ := used
    have same := congrFun eq (n+1)
    rw [walk, congrFun eq n, offered, Turn.follow, next] at same
    have address := congrArg (fun m : M => m.world.path) same
    simp only [(request_shape ext offered).2] at address
    exact Fin.ext (List.cons.inj (List.append_cancel_left address)).1
  · intro supplies
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [walk, ih]
      have chosen := h n
      rw [← offer_all] at chosen
      cases status : offer ext (s n) with
      | next x =>
        rw [status, Turn.all, List.mem_singleton] at chosen
        exact chosen.symm
      | request q f =>
        rw [status, Turn.all] at chosen
        obtain ⟨i, _, value⟩ := List.mem_map.mp chosen
        rw [Turn.follow, supplies n q i ⟨f, status, value.symm⟩, value]

/-- Joint realization is a compatibility question only about the
positions actually chosen. The family of paths need not be finite. -/
theorem family_iff {I : Type} (paths : I → ℕ → M) (legal : ∀ i, Path ext (paths i)) :
    (∃ w : Policy, ∀ i, walk ext w (paths i 0) = paths i) ↔
      ∀ i j n k q a b, Read ext (paths i) n q a → Read ext (paths j) k q b → a = b := by
  classical
  constructor
  · rintro ⟨w, same⟩ i j n k q a b first second
    have compatible i := (walk_eq_iff ext w (legal i)).mp (same i)
    exact (compatible i n q a first).symm.trans (compatible j k q b second)
  · intro compatible
    have choose : ∀ q : Site, ∃ r : Reply q, ∀ i n a, Read ext (paths i) n q a → r = a := by
      intro q
      by_cases used : ∃ i n a, Read ext (paths i) n q a
      · obtain ⟨i,n,a,first⟩ := used
        exact ⟨a, fun j k b later => compatible i j n k q a b first later⟩
      · exact ⟨⟨0, by omega⟩, fun i n a hit => (used ⟨i,n,a,hit⟩).elim⟩
    choose w hw using choose
    exact ⟨w, fun i => (walk_eq_iff ext w (legal i)).mpr fun n q r => hw q i n r⟩

/-- One policy accounts for all finite cuts of a path simultaneously.
No termination, effective selector, fairness or probabilistic hypothesis. -/
theorem path_iff (s : ℕ → M) :
    Path ext s ↔ ∃ w : Policy, walk ext w (s 0) = s := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (family_iff ext (fun _ : Unit => s) (fun _ => h)).mpr
      (fun _ _ _ _ _ _ _ a b => (read_unique ext h a b).2)
    exact ⟨w, hw ()⟩
  · rintro ⟨w, hw⟩
    have legal := walk_path ext w (s 0)
    rwa [hw] at legal

/-- The stable part of a live heap. A suspended or evaluating cell
does not yet answer, and a retryable failure leaves no stable entry. -/
def settled (m : M) (c : CellId) : Option C :=
  match m.world.heap.lookup c with
  | some (r@⟨_, .value _⟩) | some (r@⟨_, .stableFault _⟩) => some r
  | _ => none

theorem settled_iff {m : M} {c : CellId} {r : C} :
    settled m c = some r ↔ m.world.heap.lookup c = some r ∧ NeedCacheLaws.Cache.Completed r.cache := by
  cases h : m.world.heap.lookup c with
  | none => simp [settled, h]
  | some entry =>
    rcases entry with ⟨origin,cache⟩
    cases cache <;> simp only [settled, h, Option.some.injEq]
    · constructor
      · intro impossible; cases impossible
      · rintro ⟨rfl, done⟩; cases done
    · constructor
      · intro impossible; cases impossible
      · rintro ⟨rfl, done⟩; cases done
    · exact ⟨by rintro rfl; exact ⟨rfl, .value _⟩, And.left⟩
    · exact ⟨by rintro rfl; exact ⟨rfl, .stableFault _⟩, And.left⟩

theorem settled_grows {s : ℕ → M} (h : Path ext s) {i j : ℕ} (le : i ≤ j)
    {c : CellId} {r : C} (first : settled (s i) c = some r) :
    settled (s j) c = some r := by
  induction le with
  | refl => exact first
  | @step n _ ih =>
    have step := h n
    unfold NeedLocalSteps.advance at step
    split at step
    · rwa [List.mem_singleton.mp step]
    · obtain ⟨found,done⟩ := settled_iff.mp ih
      exact settled_iff.mpr ⟨NeedLocalSteps.step_preserves_completed ext (s n) step found done, done⟩

/-- This records exactly the eventual stable facts, not an arbitrary
total completion of cells that may never be allocated. -/
theorem unique_stable_table {s : ℕ → M} (h : Path ext s) :
    ∃! book : CellId → Option C, ∀ c r, book c = some r ↔ ∃ n, settled (s n) c = some r := by
  classical
  have determines (c : CellId) :
      ∃ slot : Option C, ∀ r, slot = some r ↔ ∃ n, settled (s n) c = some r := by
    by_cases has : ∃ n r, settled (s n) c = some r
    · obtain ⟨n,r,seen⟩ := has
      refine ⟨some r, fun t => ⟨fun eq => ⟨n, seen.trans eq⟩, ?_⟩⟩
      rintro ⟨m, here⟩
      exact (settled_grows ext h (Nat.le_max_left n m) seen).symm.trans
        (settled_grows ext h (Nat.le_max_right n m) here)
    · refine ⟨none, fun r => ⟨(fun impossible => nomatch impossible), ?_⟩⟩
      rintro ⟨n, seen⟩
      exact (has ⟨n,r,seen⟩).elim
  choose book law using determines
  refine ⟨book, law, ?_⟩
  intro other spec
  funext c
  have same (r : C) := (spec c r).trans (law c r).symm
  cases o : other c with
  | some r => exact ((same r).mp o).symm
  | none =>
    cases b : book c with
    | none => rfl
    | some r => exact o.symm.trans ((same r).mpr b)

end Mettapedia.Machines.BranchLocalNeed.DemandOffers
