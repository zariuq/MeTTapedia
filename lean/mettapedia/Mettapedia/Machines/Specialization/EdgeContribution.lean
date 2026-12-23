module

public import Mettapedia.GSLT.Dynamics.RegionInformationTransport
public import Mettapedia.Logic.Relation.OutgoingEdges
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Factoring the effect of deleting an edge occurrence

An ordered stream of edges propagates path weights. On a DAG, processing
edges by topological source order counts every path (`sweep_counts_paths`).
The factorization below holds even for an arbitrary stream when paths use
increasing occurrence positions. The prefix and suffix are relative to the
selected occurrence, so equal labels in different positions remain distinct.

This computes a weight observation. It does not reconstruct a chosen proof.

The reachability relation alone says which pairs of nodes are joined, and not
what a deletion leaves. The graphs `a → b → c` with and without the edge
`a → c` have one reachability relation, so one code does for the clients that
ask for paths (`static_codes`), and two are needed for clients that may delete
an edge first (`afterDeletion_codes`). The relation can be updated from itself
when an edge is inserted (`static_insert`), and not when one is deleted
(`static_has_no_update_for_deletion`). For clients that delete and ask, the
edges themselves have to be kept (`deletions_determine_edges`). All this is
about the relation alone: whoever still reads the edges can compute it again.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.EdgeContribution

open Relation

section Reachability

variable {V : Type} {old now : V → V → Prop}

/-- Only lost generators require a replacement witness. All replacements
must be valid together in the final graph, even if the edits were batched.
Paths are nonempty, including when both endpoints coincide. -/
theorem transfer (repair : ∀ x y, old x y → ¬now x y → TransGen now x y)
    {x y : V} (path : TransGen old x y) : TransGen now x y := by
  have lift {a b : V} (edge : old a b) : TransGen now a b := by
    by_cases h : now a b
    · exact .single h
    · exact repair a b edge h
  induction path with
  | single e => exact lift e
  | tail _ e ih => exact ih.trans (lift e)

/-- An exact reuse criterion for a cached reachability relation. The
reverse check rules out new reachable pairs introduced by an insertion. -/
theorem changed_edges :
    TransGen old = TransGen now ↔
      (∀ x y, old x y → ¬now x y → TransGen now x y) ∧
      (∀ x y, now x y → ¬old x y → TransGen old x y) := by
  constructor
  · intro equal
    constructor
    · intro x y h _
      rw [← equal]
      exact .single h
    · intro x y h _
      rw [equal]
      exact .single h
  · rintro ⟨forward, reverse⟩
    funext a b
    exact propext ⟨transfer forward, transfer reverse⟩

/-- A new support for (a,c) is sufficient to drop the direct assertion. -/
theorem via (a b c : V) (left : now a b) (right : now b c) :
    TransGen (fun x y => now x y ∨ x = a ∧ y = c) = TransGen now := by
  apply changed_edges.mpr
  constructor
  · rintro x y (h | ⟨rfl, rfl⟩) missing
    · exact (missing h).elim
    · exact .tail (.single left) right
  · exact fun _ _ h absent => (absent (.inl h)).elim

/-- An empty route cannot repair the withdrawal of the only self-loop. -/
theorem lost_loop : TransGen (fun x y : Nat => x = 0 ∧ y = 0) ≠
    TransGen (fun _ _ => False) := by
  intro eq
  have impossible : TransGen (fun _ _ : Nat => False) 0 0 :=
    (changed_edges.mp eq).1 0 0 ⟨rfl, rfl⟩ id
  cases impossible <;> contradiction

end Reachability

/-! ## What has to be kept of a graph -/

section Clients

open Mettapedia.GSLT.Dynamics
open RegionObservations (Family)
open RegionInformationCoding (profile profile_eq_iff encodable_beside_iff least_codes)
open RegionInformationTransport (profile_exact exists_update_iff)

variable {V : Type}

/-- Some path of the graph leads from `x` to `y`. -/
def reaches (graph : Finset (V × V)) (x y : V) : Prop :=
  TransGen (fun x y => (x, y) ∈ graph) x y

/-- The list of edges is a path from `x` to `y`. -/
def IsPath (graph : Finset (V × V)) : V → V → List (V × V) → Prop
  | x, y, [] => x = y
  | x, y, e :: path => e ∈ graph ∧ e.1 = x ∧ IsPath graph e.2 y path

/-- The paths from `x` to `y` that have an edge. -/
def paths (graph : Finset (V × V)) (x y : V) : Set (List (V × V)) :=
  {path | path ≠ [] ∧ IsPath graph x y path}

theorem reaches_iff_path (graph : Finset (V × V)) (x y : V) :
    reaches graph x y ↔ (paths graph x y).Nonempty := by
  constructor
  · intro path
    induction path using TransGen.head_induction_on with
    | @single x edge => exact ⟨[(x, y)], by simp, edge, rfl, rfl⟩
    | @head x z edge _ ih =>
        obtain ⟨path, _, rest⟩ := ih
        exact ⟨(x, z) :: path, by simp, edge, rfl, rest⟩
  · rintro ⟨path, nonempty, steps⟩
    induction path generalizing x with
    | nil => exact absurd rfl nonempty
    | cons e path ih =>
        obtain ⟨edge, rfl, rest⟩ := steps
        cases path with
        | nil => cases rest; exact .single edge
        | cons e' path => exact .head edge (ih _ (by simp) rest)

/-- What may be asked about two nodes of a graph: is there a path, is there an
edge, how many paths are there. -/
inductive Ask (V : Type) where
  | path (x y : V)
  | edge (x y : V)
  | count (x y : V)

def Ask.Answer : Ask V → Type
  | .path _ _ | .edge _ _ => Prop
  | .count _ _ => ℕ∞

noncomputable def Ask.answer (graph : Finset (V × V)) : (ask : Ask V) → ask.Answer
  | .path x y => reaches graph x y
  | .edge x y => (x, y) ∈ graph
  | .count x y => (paths graph x y).encard

/-- The clients that ask whether a path joins two nodes of the graph as it
is. -/
def static : Family (Finset (V × V)) where
  Question := V × V
  Answer _ := Prop
  read ends graph := reaches graph ends.1 ends.2

variable [DecidableEq V]

/-- The clients that first delete a finite set of edges, perhaps none, and
then ask. -/
noncomputable def afterDeletion : Family (Finset (V × V)) where
  Question := Finset (V × V) × Ask V
  Answer client := client.2.Answer
  read client graph := client.2.answer (graph \ client.1)

/-! ### Two graphs with one reachability relation -/

/-- The path `a → b → c`. -/
def chain (a b c : V) : Finset (V × V) := {(a, b), (b, c)}

/-- The path with the edge `a → c` beside it. -/
def chord (a b c : V) : Finset (V × V) := insert (a, c) (chain a b c)

theorem chord_reaches (a b c : V) : reaches (chord a b c) = reaches (chain a b c) := by
  have same := via (now := fun x y => (x, y) ∈ chain a b c) a b c
    (by simp [chain]) (by simp [chain])
  unfold reaches
  rw [← same]
  funext x y
  simp [chord, or_comm]

theorem static_equivalent (a b c : V) :
    (static (V := V)).Equivalent (chain a b c) (chord a b c) := fun ends =>
  (congrFun (congrFun (chord_reaches a b c) ends.1) ends.2).symm

/-- The paths from `a` to `c`, before and after the edge `a → b` is deleted. -/
theorem chain_paths {a b c : V} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    paths (chain a b c) a c = {[(a, b), (b, c)]} ∧ paths (chain a b c \ {(a, b)}) a c = ∅ := by
  constructor <;> ext path <;> rcases path with _ | ⟨e, _ | ⟨e', _ | ⟨e'', path⟩⟩⟩ <;>
    simp [paths, IsPath, chain, Prod.ext_iff] <;> grind

theorem chord_paths {a b c : V} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    paths (chord a b c) a c = {[(a, c)], [(a, b), (b, c)]} ∧
      paths (chord a b c \ {(a, b)}) a c = {[(a, c)]} := by
  constructor <;> ext path <;> rcases path with _ | ⟨e, _ | ⟨e', _ | ⟨e'', path⟩⟩⟩ <;>
    simp [paths, IsPath, chord, chain, Prod.ext_iff] <;> grind

/-- **Where the two graphs differ**: one path from `a` to `c` against two, no
edge against one, and, once `a → b` is deleted, no path against one. -/
theorem afterDeletion_answers {a b c : V} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    ((paths (chain a b c) a c).encard = 1 ∧ (paths (chord a b c) a c).encard = 2) ∧
      ((a, c) ∉ chain a b c ∧ (a, c) ∈ chord a b c) ∧
      (¬ reaches (chain a b c \ {(a, b)}) a c ∧ reaches (chord a b c \ {(a, b)}) a c) ∧
      ((paths (chain a b c \ {(a, b)}) a c).encard = 0 ∧
        (paths (chord a b c \ {(a, b)}) a c).encard = 1) := by
  rw [reaches_iff_path, reaches_iff_path, (chain_paths ab bc ac).1, (chain_paths ab bc ac).2,
    (chord_paths ab bc ac).1, (chord_paths ab bc ac).2]
  refine ⟨⟨Set.encard_singleton _, Set.encard_pair (by simp)⟩, ?_, by simp, by simp⟩
  simp [chain, chord, ab, Ne.symm bc]

theorem static_profiles (a b c : V) :
    (profile static '' {chain a b c, chord a b c}).ncard = 1 := by
  rw [Set.image_pair, (profile_eq_iff static _ _).mpr (static_equivalent a b c),
    Set.pair_eq_singleton, Set.ncard_singleton]

theorem afterDeletion_profiles {a b c : V} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    (profile afterDeletion '' {chain a b c, chord a b c}).ncard = 2 := by
  rw [Set.image_pair, Set.ncard_pair fun same => ?_]
  have after : reaches (chain a b c \ {(a, b)}) a c = reaches (chord a b c \ {(a, b)}) a c :=
    congrFun same ({(a, b)}, .path a c)
  have answers := (afterDeletion_answers ab bc ac).2.2.1
  exact answers.1 (after ▸ answers.2)

/-- **One code does for the static clients**, so no bit has to be kept. -/
theorem static_codes (a b c : V) :
    IsLeast {n | ∃ (encode : ({chain a b c, chord a b c} : Set (Finset (V × V))) → Fin n)
        (decode : Fin n → Option (V × V → Prop)),
        ∀ graph, decode (encode graph) = some (profile static graph.val)} 1 := by
  have least := least_codes static {chain a b c, chord a b c}
  rwa [static_profiles] at least

/-- **The clients that may delete an edge first need two codes.** -/
theorem afterDeletion_codes {a b c : V} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    IsLeast {n | ∃ (encode : ({chain a b c, chord a b c} : Set (Finset (V × V))) → Fin n)
        (decode : Fin n → Option ((client : Finset (V × V) × Ask V) → client.2.Answer)),
        ∀ graph, decode (encode graph) = some (profile afterDeletion graph.val)} 2 := by
  have least := least_codes afterDeletion {chain a b c, chord a b c}
  rwa [afterDeletion_profiles ab bc ac] at least

/-- Two codes are needed because nothing tells the graphs apart for free. A
decoder that has the answer "is there an edge from `a` to `c`" needs one. -/
theorem afterDeletion_codes_beside_edge {a b c : V} (ab : a ≠ b) (bc : b ≠ c) :
    ∃ (encode : ({chain a b c, chord a b c} : Set (Finset (V × V))) → Unit)
      (decode : Prop → Unit → Option ((client : Finset (V × V) × Ask V) → client.2.Answer)),
      ∀ graph, decode ((a, c) ∈ graph.val) (encode graph) =
        some (profile afterDeletion graph.val) := by
  refine (encodable_beside_iff afterDeletion {chain a b c, chord a b c}
    (fun graph => (a, c) ∈ graph) Unit).mpr fun value => ?_
  have finite : {graph ∈ ({chain a b c, chord a b c} : Set (Finset (V × V))) |
      ((a, c) ∈ graph) = value}.Finite := (Set.toFinite _).subset (Set.sep_subset _ _)
  rw [Nat.card_unique]
  refine (Set.ncard_image_le finite).trans ((Set.ncard_le_one finite).mpr ?_)
  have absent : (a, c) ∉ chain a b c := by simp [chain, ab, Ne.symm bc]
  have direct : (a, c) ∈ chord a b c := by simp [chord]
  rintro first ⟨rfl | rfl, one⟩ second ⟨rfl | rfl, two⟩
  · rfl
  · exact absurd (one.trans two.symm ▸ direct) absent
  · exact absurd (two.trans one.symm ▸ direct) absent
  · rfl

/-! ### Insertions and deletions -/

/-- **After one deletion the static answers are not enough.** They answered
every static question about the two graphs, and no function of them gives the
answers once `a → b` is deleted. -/
theorem static_has_no_update_for_deletion {a b c : V} (ab : a ≠ b) (bc : b ≠ c) :
    ¬ ∃ update : (V × V → Prop) → V × V → Unit × (V × V → Prop),
      ∀ graph ∈ ({chain a b c, chord a b c} : Set (Finset (V × V))), ∀ e,
        update (profile static graph) e = ((), profile static (graph.erase e)) := by
  intro update
  have respects := (exists_update_iff static (profile_exact static)
    (fun graph (e : V × V) => ((), graph.erase e)) ⟨chain a b c, by simp⟩).mp update
  have after : reaches ((chain a b c).erase (a, b)) a c =
      reaches ((chord a b c).erase (a, b)) a c :=
    (respects _ (by simp) _ (by simp) (static_equivalent a b c) (a, b)).2 (a, c)
  have direct : reaches ((chord a b c).erase (a, b)) a c :=
    .single (by simp [chord, chain, Ne.symm bc])
  obtain ⟨z, first, _⟩ := TransGen.head'_iff.mp (after ▸ direct)
  simp [chain, ab] at first

/-- An inserted edge joins the nodes that reach its source to the nodes that
its target reaches. -/
theorem reaches_insert (graph : Finset (V × V)) (e : V × V) (x y : V) :
    reaches (insert e graph) x y ↔
      reaches graph x y ∨ (x = e.1 ∨ reaches graph x e.1) ∧ (y = e.2 ∨ reaches graph e.2 y) := by
  obtain ⟨a, c⟩ := e
  have whole := Mettapedia.Logic.Relation.reachable_with_outgoing_iff
    (fun x y => (x, y) ∈ graph) a (· = c)
  have same : (fun x y => (x, y) ∈ insert (a, c) graph) =
      fun x y => (x, y) ∈ graph ∨ x = a ∧ y = c := by
    funext x y
    simp [or_comm]
  unfold reaches
  rw [same]
  constructor
  · intro path
    obtain ⟨z, before, last⟩ := TransGen.tail'_iff.mp path
    rcases last with old | ⟨rfl, rfl⟩
    · rcases (whole x z).mp before with kept | ⟨start, _, rfl, rest⟩
      · exact Or.inl (TransGen.tail' kept old)
      · exact Or.inr ⟨(reflTransGen_iff_eq_or_transGen.mp start).imp Eq.symm id,
          Or.inr (TransGen.tail' rest old)⟩
    · rcases (whole x z).mp before with kept | ⟨start, _, rfl, rest⟩
      · exact Or.inr ⟨(reflTransGen_iff_eq_or_transGen.mp kept).imp Eq.symm id, Or.inl rfl⟩
      · exact Or.inr ⟨(reflTransGen_iff_eq_or_transGen.mp start).imp Eq.symm id, Or.inl rfl⟩
  · have lift : ∀ {u v}, TransGen (fun x y => (x, y) ∈ graph) u v →
        TransGen (fun x y => (x, y) ∈ graph ∨ x = a ∧ y = c) u v :=
      fun path => TransGen.mono (fun _ _ h => Or.inl h) _ _ path
    have new : TransGen (fun x y => (x, y) ∈ graph ∨ x = a ∧ y = c) a c :=
      .single (Or.inr ⟨rfl, rfl⟩)
    rintro (old | ⟨start, rest⟩)
    · exact lift old
    · have upto : TransGen (fun x y => (x, y) ∈ graph ∨ x = a ∧ y = c) x c := by
        rcases start with rfl | start
        · exact new
        · exact (lift start).trans new
      rcases rest with rfl | rest
      · exact upto
      · exact upto.trans (lift rest)

/-- The static answers after an insertion, from the static answers alone. -/
def insertInto (joined : V × V → Prop) (e ends : V × V) : Prop :=
  joined ends ∨ (ends.1 = e.1 ∨ joined (ends.1, e.1)) ∧ (ends.2 = e.2 ∨ joined (e.2, ends.2))

theorem static_insert (graph : Finset (V × V)) (e : V × V) :
    insertInto (profile static graph) e = profile static (insert e graph) :=
  funext fun ends => propext (reaches_insert graph e ends.1 ends.2).symm

/-- Equivalent successors are not enough. An insertion keeps the two graphs
equivalent, but its output, whether the edge was new, tells them apart. -/
theorem static_does_not_tell_a_new_edge {a b c : V} (ab : a ≠ b) (bc : b ≠ c) :
    (∀ e, (static (V := V)).Equivalent (insert e (chain a b c)) (insert e (chord a b c))) ∧
      ¬ ∃ update : (V × V → Prop) → V × V → Prop × (V × V → Prop),
        ∀ graph ∈ ({chain a b c, chord a b c} : Set (Finset (V × V))), ∀ e,
          update (profile static graph) e = (e ∉ graph, profile static (insert e graph)) := by
  refine ⟨fun e => (profile_eq_iff static _ _).mp ?_, fun update => ?_⟩
  · rw [← static_insert, ← static_insert,
      (profile_eq_iff static _ _).mpr (static_equivalent a b c)]
  · have respects := (exists_update_iff static (profile_exact static)
      (fun graph (e : V × V) => (e ∉ graph, insert e graph)) ⟨chain a b c, by simp⟩).mp update
    have outputs : ((a, c) ∉ chain a b c) = ((a, c) ∉ chord a b c) :=
      (respects _ (by simp) _ (by simp) (static_equivalent a b c) (a, c)).1
    have absent : (a, c) ∉ chain a b c := by simp [chain, ab, Ne.symm bc]
    exact (outputs ▸ absent) (by simp [chord])

/-- Insert an edge, or ask whether a path joins two nodes. -/
def grow (graph : Finset (V × V)) : (V × V) ⊕ (V × V) → Prop × Finset (V × V)
  | .inl e => (True, insert e graph)
  | .inr ends => (reaches graph ends.1 ends.2, graph)

/-- The same, from the static answers alone. -/
def growFrom (joined : V × V → Prop) : (V × V) ⊕ (V × V) → Prop × (V × V → Prop)
  | .inl e => (True, insertInto joined e)
  | .inr ends => (joined ends, joined)

/-- Every finite adaptive client that inserts edges and asks for paths gets
its answer and its replies from the static answers of the first graph. -/
theorem growing_clients_factor {Answer : Type}
    (program : ReadOnlyQuery.Program ((V × V) ⊕ (V × V)) Prop Answer) :
    Mettapedia.GSLT.Core.NonFactorization.Factors
      (fun graph : {_graph : Finset (V × V) // True} => profile static graph.val)
      (fun graph : {_graph : Finset (V × V) // True} =>
        ((QueryState.run grow program graph.val).answer,
          (QueryState.run grow program graph.val).reads)) :=
  OperatorChoice.ObserverContracts.observed_run_factors_on grow growFrom (profile static)
    (fun _ => True) (fun _ _ _ => trivial)
    (fun graph _ request => match request with
      | .inl e => Prod.ext rfl (static_insert graph e)
      | .inr _ => rfl) program

/-- **Clients that delete edges and ask for paths tell any two graphs apart**,
so for them the edges themselves have to be kept. -/
theorem deletions_determine_edges {first second : Finset (V × V)}
    (same : ∀ (gone : Finset (V × V)) x y,
      reaches (first \ gone) x y ↔ reaches (second \ gone) x y) : first = second := by
  have inside : ∀ {left right : Finset (V × V)}, (∀ (gone : Finset (V × V)) x y,
      reaches (left \ gone) x y → reaches (right \ gone) x y) → left ⊆ right := by
    rintro left right carries ⟨x, y⟩ member
    have path := carries ((left ∪ right).erase (x, y)) x y
      (.single (Finset.mem_sdiff.mpr ⟨member, Finset.notMem_erase _ _⟩))
    obtain ⟨z, first, _⟩ := TransGen.head'_iff.mp path
    obtain ⟨here, kept⟩ := Finset.mem_sdiff.mp first
    have only : (x, z) = (x, y) := by
      by_contra other
      exact kept (Finset.mem_erase.mpr ⟨other, Finset.mem_union_right _ here⟩)
    exact only ▸ here
  exact Finset.Subset.antisymm (inside fun gone x y => (same gone x y).mp)
    (inside fun gone x y => (same gone x y).mpr)

/-- The least number of codes for a finite set of graphs is then their
number. -/
theorem afterDeletion_codes_of_graphs (graphs : Set (Finset (V × V))) [Finite graphs] :
    IsLeast {n | ∃ (encode : graphs → Fin n)
        (decode : Fin n → Option ((client : Finset (V × V) × Ask V) → client.2.Answer)),
        ∀ graph, decode (encode graph) = some (profile afterDeletion graph.val)} graphs.ncard := by
  have distinct : Function.Injective (profile (afterDeletion (V := V))) := fun _ _ same =>
    deletions_determine_edges fun gone x y => Iff.of_eq (congrFun same (gone, Ask.path x y))
  have least := least_codes afterDeletion graphs
  rwa [Set.ncard_image_of_injective graphs distinct] at least

end Clients

variable {V R : Type} [DecidableEq V] [CommSemiring R]

def seed (v : V) (x : V) : R := if x = v then 1 else 0

def step (e : V × V × R) (state : V → R) (x : V) : R :=
  state x + (state e.1 * e.2.2) * seed e.2.1 x

def run (edges : List (V × V × R)) (state : V → R) :=
  edges.foldl (fun s e => step e s) state

/-- A linear combination of entering states can be evaluated independently. -/
theorem linear (edges : List (V × V × R)) (f g : V → R) (a : R) :
    run edges (fun x => f x + a * g x) =
      fun x => run edges f x + a * run edges g x := by
  induction edges generalizing f g with
  | nil => rfl
  | cons e es ih =>
    have h : step e (fun x => f x + a * g x) =
        fun x => step e f x + a * step e g x := by
      funext x
      simp only [step, add_mul, mul_add, mul_assoc]
      ac_rfl
    change run es (step e (fun x => f x + a * g x)) =
      fun x => run es (step e f) x + a * run es (step e g) x
    rw [h, ih]

/-- At every endpoint pair, the old weight is the remaining weight
plus an outer product of two vectors and the selected edge weight. -/
theorem split (before after : List (V × V × R)) (u v : V) (w : R) (x y : V) :
    run (before ++ (u, v, w) :: after) (seed x) y =
      run (before ++ after) (seed x) y +
        (run before (seed x) u * w) * run after (seed v) y := by
  have h := congrFun (linear after (run before (seed x)) (seed v) (run before (seed x) u * w)) y
  simp only [run, List.foldl_append, List.foldl_cons]
  exact h

/-- A consumer of the total needs only two reductions and a product. -/
theorem total (before after : List (V × V × R)) (u v : V) (w : R)
    (xs ys : Finset V) :
    (∑ x ∈ xs, ∑ y ∈ ys, run (before ++ (u, v, w) :: after) (seed x) y) =
      (∑ x ∈ xs, ∑ y ∈ ys, run (before ++ after) (seed x) y) +
      ((∑ x ∈ xs, run before (seed x) u) * w) *
        (∑ y ∈ ys, run after (seed v) y) := by
  simp only [split, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  exact congrArg (_ + ·) Finset.sum_comm

/-- The suffix sweep reads occurrences in reverse order and reverses
each edge. It accumulates the contribution to a chosen output. -/
def backward (edges : List (V × V × R)) (state : V → R) :=
  edges.foldr (fun e s => step (e.2.1, e.1, e.2.2) s) state

theorem transpose (edges : List (V × V × R)) (x y : V) :
    run edges (seed x) y = backward edges (seed y) x := by
  induction edges generalizing x with
  | nil => simp [run, backward, seed, eq_comm]
  | cons e es ih =>
    change run es (fun z => seed x z + (seed x e.1 * e.2.2) * seed e.2.1 z) y =
      step (e.2.1, e.1, e.2.2) (backward es (seed y)) x
    simp only [linear, ih]
    by_cases h : x = e.1
    · simp [step, seed, h, mul_comm]
    · simp [step, seed, h, Ne.symm h]

def starts (xs : Finset V) (x : V) : R := ∑ a ∈ xs, seed a x

theorem forward_sum (edges : List (V × V × R)) (xs : Finset V) (u : V) :
    run edges (starts xs) u = ∑ x ∈ xs, run edges (seed x) u := by
  induction edges using List.reverseRecOn generalizing u with
  | nil => rfl
  | append_singleton es e ih =>
    have h (s : V → R) : run (es ++ [e]) s u = step e (run es s) u := by
      simp [run]
    simp only [h, step, ih, Finset.sum_add_distrib, Finset.sum_mul]

theorem backward_sum (edges : List (V × V × R)) (ys : Finset V) (v : V) :
    backward edges (starts ys) v = ∑ y ∈ ys, run edges (seed v) y := by
  simp only [transpose]
  induction edges generalizing v with
  | nil => rfl
  | cons e es ih =>
    have h (s : V → R) : backward (e :: es) s v =
        step (e.2.1, e.1, e.2.2) (backward es s) v := rfl
    simp only [h, step, ih, Finset.sum_add_distrib, Finset.sum_mul]

/-- Every single-occurrence deletion can be assessed at its own cut
with the same forward and backward sweeps. Simultaneous deletions can
overlap and cannot in general be added. -/
theorem two_sweeps (before after : List (V × V × R)) (u v : V) (w : R)
    (xs ys : Finset V) :
    (∑ x ∈ xs, ∑ y ∈ ys, run (before ++ (u, v, w) :: after) (seed x) y) =
      (∑ x ∈ xs, ∑ y ∈ ys, run (before ++ after) (seed x) y) +
      (run before (starts xs) u * w) * backward after (starts ys) v := by
  rw [forward_sum, backward_sum, total]

theorem overlapping_deletions :
    let a : Nat × Nat × Nat := (0, 1, 1)
    let b : Nat × Nat × Nat := (1, 2, 1)
    let count := fun edges => run edges (seed 0) 2
    count [a, b] - count [] ≠
      (count [a, b] - count [a]) + (count [a, b] - count [b]) := by decide

/-- A surviving indirect path distinguishes the count from membership. -/
theorem counts_change :
    let tail : List (Nat × Nat × Nat) := [(0, 1, 1), (1, 2, 1)]
    run ((0, 2, 1) :: tail) (seed 0) 2 = 2 ∧ run tail (seed 0) 2 = 1 := by decide

/-- Signed evidence can cancel even when there are two supported paths. -/
theorem cancellation :
    run ([(0,1,1), (0,1,-1)] : List (Nat × Nat × Int)) (seed 0) 1 = 0 ∧
    run ([(0,1,1), (0,1,1)] : List (Nat × Nat × Nat)) (seed 0) 1 = 2 := by decide

/-! ## What the sweep counts -/

/-- The edges are listed once each in topological source order: no edge enters
the source of itself or of an edge listed before it. -/
def SourceOrdered {N : Type} : List (N × N) → Prop
  | [] => True
  | e :: edges => (∀ e' ∈ e :: edges, e'.2 ≠ e.1) ∧ e ∉ edges ∧ SourceOrdered edges

/-- A path uses the first edge of such a list at its start or not at all. -/
theorem path_cons {e : V × V} {edges : List (V × V)}
    (first : ∀ e' ∈ e :: edges, e'.2 ≠ e.1) (x y : V) :
    {path | IsPath (e :: edges).toFinset x y path} =
      {path | IsPath edges.toFinset x y path} ∪
        {path | e.1 = x ∧ ∃ rest, IsPath edges.toFinset e.2 y rest ∧ path = e :: rest} := by
  have grows : ∀ (path : List (V × V)) (z : V), IsPath edges.toFinset z y path →
      IsPath (e :: edges).toFinset z y path := by
    intro path
    induction path with
    | nil => exact fun _ same => same
    | cons d path ih =>
        rintro z ⟨member, source, rest⟩
        exact ⟨by simpa using Or.inr (by simpa using member), source, ih _ rest⟩
  have avoids : ∀ (path : List (V × V)) (z : V), z ≠ e.1 →
      IsPath (e :: edges).toFinset z y path → IsPath edges.toFinset z y path := by
    intro path
    induction path with
    | nil => exact fun _ _ same => same
    | cons d path ih =>
        rintro z away ⟨member, rfl, rest⟩
        have listed : d ∈ e :: edges := by simpa using member
        have inside : d ∈ edges :=
          (List.mem_cons.mp listed).resolve_left fun same => away (same ▸ rfl)
        exact ⟨by simpa using inside, rfl, ih _ (first d listed) rest⟩
  ext path
  constructor
  · intro walk
    cases path with
    | nil => exact Or.inl walk
    | cons d path =>
        obtain ⟨member, rfl, rest⟩ := walk
        have listed : d ∈ e :: edges := by simpa using member
        have onward := avoids path d.2 (first d listed) rest
        rcases List.mem_cons.mp listed with rfl | inside
        · exact Or.inr ⟨rfl, path, onward, rfl⟩
        · exact Or.inl ⟨by simpa using inside, rfl, onward⟩
  · rintro (walk | ⟨rfl, rest, walk, rfl⟩)
    · exact grows path x walk
    · exact ⟨by simp, rfl, grows rest e.2 walk⟩

/-- **The sweep counts the paths.** Over edges of weight one in topological
source order it gives the number of paths, the empty one included. -/
theorem sweep_counts_paths (edges : List (V × V)) (ordered : SourceOrdered edges) (x y : V) :
    {path | IsPath edges.toFinset x y path}.Finite ∧
      run (edges.map fun e => (e.1, e.2, (1 : ℕ))) (seed x) y =
        {path | IsPath edges.toFinset x y path}.ncard := by
  induction edges generalizing x with
  | nil =>
      have only : {path | IsPath (([] : List (V × V)).toFinset) x y path} =
          if y = x then {[]} else ∅ := by
        ext path
        cases path <;> by_cases same : y = x <;> simp [IsPath, same, eq_comm]
      rw [only]
      by_cases same : y = x <;> simp [run, seed, same]
  | cons e edges ih =>
      obtain ⟨first, fresh, rest⟩ := ordered
      rw [path_cons first]
      have through :
          {path | e.1 = x ∧ ∃ rest, IsPath edges.toFinset e.2 y rest ∧ path = e :: rest} =
          if e.1 = x then (e :: ·) '' {path | IsPath edges.toFinset e.2 y path} else ∅ := by
        ext path
        by_cases same : e.1 = x <;> simp [same, eq_comm]
      have value := split [] (edges.map fun e => (e.1, e.2, (1 : ℕ))) e.1 e.2 1 x y
      simp only [List.nil_append] at value
      rw [List.map_cons, value, through, (ih rest x).2, (ih rest e.2).2]
      by_cases same : e.1 = x
      · have apart : Disjoint {path | IsPath edges.toFinset x y path}
            ((e :: ·) '' {path | IsPath edges.toFinset e.2 y path}) := by
          rw [Set.disjoint_left]
          rintro _ walk ⟨path, _, rfl⟩
          exact fresh (by simpa using walk.1)
        have finite := (ih rest e.2).1.image (e :: ·)
        rw [ite_eq_left same]
        refine ⟨(ih rest x).1.union finite, ?_⟩
        rw [Set.ncard_union_eq apart (ih rest x).1 finite,
          Set.ncard_image_of_injective _ List.cons_injective]
        simp [run, seed, same]
      · rw [ite_eq_right same]
        simp [run, seed, same, (ih rest x).1]

/-- The two counts of `counts_change` are numbers of paths, and the sweep finds
them from the edges. -/
theorem counts_change_paths :
    let tail : List (Nat × Nat) := [(0, 1), (1, 2)]
    {path | IsPath ((0, 2) :: tail).toFinset 0 2 path}.ncard = 2 ∧
      {path | IsPath tail.toFinset 0 2 path}.ncard = 1 := by
  intro tail
  rw [← (sweep_counts_paths ((0, 2) :: tail) (by simp [tail, SourceOrdered]) 0 2).2,
    ← (sweep_counts_paths tail (by simp [tail, SourceOrdered]) 0 2).2]
  decide

end Mettapedia.Machines.Specialization.EdgeContribution
