module

public import Mettapedia.Validation.Lean.PeTTa.ImageMemory
public import Mettapedia.GSLT.Dynamics.RegionPortfolio

/-!
# Reading a shared graph across preparation

A caller can inspect its own rows and cells, all its earlier terms
in either direction, and every pair reference below the previous
allocator frontier. This includes failed reverse lookups. The caller
can also retain the exact sequence of replies from the producer.

The hidden spaces are explicit because an image operation and a
renderer with pending arguments can have different write permissions.
The queries below run against the PeTTa state, including the two
selections used by the term and mark readers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa.Terms.GraphObservations

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (rowsAt selected)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open Mettapedia.GSLT.Dynamics.RegionObservations (Family Refinement)

abbrev Hidden := Set NamedSpaces.Name

def imageWrites : Hidden := {pairSlot, nodeSlot, termSlot, imageSlot}

inductive Question (h : Heap) (hidden : Hidden)
  | replies
  | rows (k : NamedSpaces.Name) (publicRow : k ∉ hidden)
  | cell (k : String) (publicCell : k ≠ "&kernel:next")
  | fields (id : Fin h.pairs.next)
  | pairId (l : Intern.Link) (old : l ∈ h.pairs.links)
  | nodeId (n : Node) (old : n ∈ h.nodes)
  | node (n : Node) (old : n ∈ h.nodes)
  | marks (n : Node) (old : n ∈ h.nodes)

variable {h j : Heap} {hidden : Hidden} {p : Program} {s t : State}
    {xs ys : List Atom} {law : ImageLaw}

def read : Question h hidden → State × List Atom → List Atom
  | .replies, (_,rs) => rs
  | .rows k _, (u,_) => rowsAt u k
  | .cell k _, (u,_) => (u.cells k).toList
  | .fields i, (u,_) => reversePairs u (number i.val)
  | .pairId l _, (u,_) => Intern.pairHits u l.left l.right
  | .nodeId n _, (u,_) => indexed u n.node n.key
  | .node n _, (u,_) =>
    selected [("e",number n.id)] (Syntax.lookup "form" "_marks") (.var "form") (rowsAt u termSlot)
  | .marks n _, (u,_) =>
    selected [("e",number n.id)] (Syntax.lookup "_form" "marks") (.var "marks") (rowsAt u termSlot)

def caller (h : Heap) (hidden : Hidden) : Family (State × List Atom) where
  Question := Question h hidden
  Answer _ := List Atom
  read := read

theorem pair_fields (base : Intern.Holds h.pairs s) (current : Intern.Holds j.pairs t)
    (pairs : Intern.Grows h.pairs j.pairs) (i : Fin h.pairs.next) :
    reversePairs s (number i.val) = reversePairs t (number i.val) := by
  rw [base.reverse, current.reverse]
  by_cases found : ∃ l ∈ h.pairs.links, l.id = i.val
  · obtain ⟨l,mem,eq⟩ := found
    rw [← eq,base.byId l mem,current.byId l (pairs.earlier l mem)]
  · push Not at found
    rw [(Intern.expand_missing _ _).mpr (fun l mem eq =>
          found l mem (Intern.number_inj.mp eq)),
        (Intern.expand_missing _ _).mpr (fun l mem eq =>
          found l (pairs.privateIds l mem (by rw [Intern.number_inj.mp eq]; exact i.isLt))
            (Intern.number_inj.mp eq))]

/-- Once a graph has been extended, all the old questions other than
the replies themselves are settled by the store invariants. -/
theorem extension (base : Store p s h.pairs h.nodes) (current : Store p t j.pairs j.nodes)
    (pairs : Intern.Grows h.pairs j.pairs) (nodes : List.IsPrefix h.nodes j.nodes)
    (rows : ∀ k, k ∉ hidden → rowsAt t k = rowsAt s k)
    (cells : ∀ k, k ≠ "&kernel:next" → t.cells k = s.cells k) :
    (caller h hidden).Equivalent (s,xs) (t,ys) ↔ xs = ys := by
  constructor
  · intro same
    exact same (.replies)
  · intro same q
    change read q (s,xs) = read q (t,ys)
    cases q with
    | replies => exact same
    | rows k keep => exact (rows k keep).symm
    | cell k keep => exact congrArg Option.toList (cells k keep).symm
    | fields i => exact pair_fields base.pairs current.pairs pairs i
    | pairId l mem =>
      rw [read,read,base.pairs.query,current.pairs.query,base.pairs.byKey l mem,
        current.pairs.byKey l (pairs.earlier l mem)]
    | nodeId n mem =>
      rw [read,read,base.query,current.query,base.byKey n mem,
        current.byKey n (nodes.subset mem)]
    | node n mem =>
      rw [read,read,base.backward.listed,current.backward.listed,form_hits,form_hits,
        base.byId n mem,current.byId n (nodes.subset mem)]
    | marks n mem =>
      rw [read,read,base.backward.listed,current.backward.listed,mark_hits,mark_hits,
        base.byId n mem,current.byId n (nodes.subset mem)]

theorem growth (base : Memory p law s h) (step : Growth p law s h t j) :
    (caller h imageWrites).Equivalent (s,xs) (t,ys) ↔ xs = ys := by
  apply extension base.toStore step.memory.toStore step.pairs step.nodes _ step.cells
  intro k keep
  simp only [imageWrites,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at keep
  exact step.rows k keep.1 keep.2.1 keep.2.2.1 keep.2.2.2

/-- Stable observations can be composed along growth even when a
later demand uses a larger frontier than an earlier one. -/
def weaken (pairs : Intern.Grows h.pairs j.pairs) (nodes : List.IsPrefix h.nodes j.nodes)
    {more : Hidden} (hide : more ⊆ hidden) :
    Refinement (caller h hidden) (caller j more) where
  question
    | .replies => .replies
    | .rows k pub => .rows k (fun h => pub (hide h))
    | .cell k pub => .cell k pub
    | .fields i => .fields ⟨i.val,lt_of_lt_of_le i.isLt pairs.monotone⟩
    | .pairId l mem => .pairId l (pairs.earlier l mem)
    | .nodeId n mem => .nodeId n (nodes.subset mem)
    | .node n mem => .node n (nodes.subset mem)
    | .marks n mem => .marks n (nodes.subset mem)
  answer _ := id
  preserves q _ := by cases q <;> rfl

/-- Interning one fresh pair is invisible to the initial caller.
The enlarged frontier reveals that pair. A caller that reads the
allocator or treats an absent pair key as fixed also sees the change. -/
theorem first_pair (p : Program) (law : ImageLaw) (s : State) (x y : Atom) (rs : List Atom) :
    let start := restart s
    let finish := Intern.allocatePair start Intern.initial x y
    let later : Heap := ⟨Intern.initial.push x y,[]⟩
    Growth p law start .initial finish later ∧
      (caller .initial imageWrites).Equivalent (start,rs) (finish,rs) ∧
      ¬ (caller later imageWrites).Equivalent (start,rs) (finish,rs) ∧
      start.cells "&kernel:next" ≠ finish.cells "&kernel:next" ∧
      Intern.pairHits start x y ≠ Intern.pairHits finish x y := by
  dsimp only
  have setup := restart_initial s
  generalize restart s = u at setup ⊢
  have base : Memory p law u .initial := Memory.start setup
  have old := Intern.from_start setup
  have added : Intern.Step Intern.initial u x y (Intern.initial.push x y)
      (Intern.allocatePair u Intern.initial x y) (number 1) := .miss rfl
  have moved := base.numbered (added.extension old)
  have now := added.holds old
  refine ⟨moved, (growth base moved).mpr rfl, ?_, ?_, ?_⟩
  · intro same
    have wrong := same (.fields ⟨1,Nat.lt_succ_self 1⟩)
    change reversePairs u (number 1) =
      reversePairs (Intern.allocatePair u Intern.initial x y) (number 1) at wrong
    rw [old.reverse,now.reverse] at wrong
    simp [Intern.initial,Intern.Table.push,Intern.expand] at wrong
  · rw [old.cell,now.cell]
    exact fun eq => (by decide : 1 ≠ 2) (Intern.number_inj.mp (Option.some.inj eq))
  · rw [old.query,now.query]
    simp [Intern.initial,Intern.Table.push,Intern.find]

end Mettapedia.Validation.Lean.PeTTa.Terms.GraphObservations
