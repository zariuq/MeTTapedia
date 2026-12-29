module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.GSLTCompilation
public import Mettapedia.OSLF.Syntax.OrthogonalHOConfluence

/-!
# Operational Visited-Set BFS on `RuleSyntax.Transition` and Semi-Complete Pair-BFS for Orthogonal HO Convertibility

This module formalizes four tightly coupled constructive developments with no termination
assumption on the underlying rewrite relation:

1. **Section 1 (`AbstractBFS`)**: General layerwise breadth-first search with visited-set
   deduplication (`filterFresh`, `bfsStep`, `bfsRun`, `bfsReaches`) over any finitely-branching
   transition system `Step s t ↔ t ∈ succ s` with `[DecidableEq α]`. Establishes exact
   layerwise minimum-distance invariants (`bfs_layer_invariant`, `bfs_frontiers_pairwise_disjoint`),
   soundness with genuine loop-free `SimplePath` witnesses (`bfsReaches_sound`), exact
   minimum-distance completeness and semi-completeness (`bfsReaches_complete`, `bfs_semi_complete`),
   and finite-component termination with exact reachable-set characterization even with cycles
   (`bfs_empty_frontier_complete`, `bfs_terminates_on_finite_component`).

2. **Section 2 (`CompiledVisitedBFS`)**: Direct compilation of operational visited-set BFS
   onto real `RuleSyntax.Transition` over `Frames.contextual (bfsSig V)` using genuine
   `RuleSyntax.Rule` transforms (`take`, `read`, `Check.predicate .none` absence guards, and
   `produce`), connected via `GSLTCompilation.GuardedBridge`. Establishes well-formedness
   (`compiledBFSProgram_wf`), exact strong step characterization (`guardedStep_cfgBag_iff`),
   strict no-double-expansion and visited-uniqueness invariants
   (`compiled_visited_bfs_no_double_expand`), operational soundness and completeness
   (`compiled_visited_bfs_adequate`), operational finite-component termination
   (`compiled_visited_bfs_terminates_on_finite_component`), and concrete cyclic-graph operational
   halting (`compiled_visited_bfs_halts_on_cycle`).

3. **Section 3 (`PairBFS`)**: Computable interleaved pair-BFS (`pairSucc`, `pairBfsJoin`) for
   forward joinability and symmetric conversion without termination. Establishes exact
   equivalence with `OrthogonalHOConfluence.PairStep` (`pairSucc_iff_pairStep`), soundness and
   semi-completeness under confluence (`pairBfsJoin_sound`, `pairBfsJoin_semi_complete`),
   direct bridges to orthogonal higher-order rewrite systems and contextual `EqClosure`
   (`orthogonal_ho_pairBfs_semi_decides_eqvGen`, `orthogonal_ho_pairBfs_semi_decides_eqClosure`),
   and a verified computable one-step beta-reduction enumerator `lamSucc` on the untyped lambda
   calculus `OrthogonalHOConfluence.PositiveControls.LamSig` (`lamSucc_iff_step`,
   `lam_pairBfs_semi_decides_eqClosure`).

4. **Section 4 (`Controls`)**: Constructive positive and negative separating controls proving
   independent necessity of both visited deduplication and breadth-first scheduling:
   - Positive Control 1: cyclic graph `a → b, b → a, b → c` (unreachable `d`) halts cleanly
     in both abstract BFS and compiled `RuleSyntax.Transition`;
   - Positive Control 2: non-terminating untyped lambda calculus `(λx. c0) Ω` (with the
     self-loop placed first in `lamSucc`) certifies `EqvGen` and `EqClosure` in finite fuel;
   - Negative Control 1: both unpruned leftmost DFS on `(λx. c0) Ω` and visited-pruned leftmost
     DFS on an infinite fresh spine diverge at every fuel where BFS succeeds at `fuel = 1`;
   - Negative Control 2: unpruned BFS never reaches an empty frontier on `a → b, b → a` (and
     suffers `2^k` blowup on `a → [a, b], b → [a, b]`) whereas visited-pruned BFS halts at `k = 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.VisitedBFSCompilation

open _root_.Relation
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.OSLF.Syntax.OrthogonalHOConfluence
open Interface.Frames (Frame contextual)
open Contextual (Terms declarations)
open DelimitedControl.GroundBridge (ground label unincludeTerm
  includeTerm_unincludeTerm MentionsMeta mentionsMeta_generator_iff)
open GSLTCompilation.GuardedBridge

/-! ## Section 1: Abstract Layerwise BFS & Visited-Set Cycle Pruning -/

namespace AbstractBFS

universe u

section Reachability

variable {α : Type u}

/-- Exact `k`-step reachability relation. -/
inductive ReachesIn (Step : α → α → Prop) : Nat → α → α → Prop where
  | zero (s : α) : ReachesIn Step 0 s s
  | succ {k : Nat} {s u t : α} : ReachesIn Step k s u → Step u t → ReachesIn Step (k + 1) s t

theorem reachesIn_head {Step : α → α → Prop} {k : Nat} {s u t : α}
    (h1 : Step s u) (h2 : ReachesIn Step k u t) : ReachesIn Step (k + 1) s t := by
  induction h2 with
  | zero => exact .succ (.zero s) h1
  | succ _ hStep ih => exact .succ (ih h1) hStep

theorem reachesIn_trans {Step : α → α → Prop} {k m : Nat} {s u t : α}
    (h1 : ReachesIn Step k s u) (h2 : ReachesIn Step m u t) : ReachesIn Step (k + m) s t := by
  induction h2 with
  | zero => simpa using h1
  | succ _ hStep ih => exact .succ (ih h1) hStep

theorem reachesIn_to_reflTransGen {Step : α → α → Prop} {k : Nat} {s t : α}
    (h : ReachesIn Step k s t) : ReflTransGen Step s t := by
  induction h with
  | zero => exact .refl
  | succ _ hStep ih => exact ih.tail hStep

theorem reflTransGen_iff_exists_reachesIn {Step : α → α → Prop} {s t : α} :
    ReflTransGen Step s t ↔ ∃ k : Nat, ReachesIn Step k s t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .zero s⟩
    | tail _ hStep ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, .succ hk hStep⟩
  · rintro ⟨_, h⟩
    exact reachesIn_to_reflTransGen h

/-- Adjacent-step validity along a list of vertices. -/
inductive IsChainStep (Step : α → α → Prop) : List α → Prop where
  | nil : IsChainStep Step []
  | single (a : α) : IsChainStep Step [a]
  | cons {a b : α} {rest : List α} :
      Step a b → IsChainStep Step (b :: rest) → IsChainStep Step (a :: b :: rest)

/-- A genuine loop-free simple path carrying an explicit `Nodup` vertex list. -/
structure SimplePath (Step : α → α → Prop) (s t : α) where
  vertices : List α
  head_eq : vertices.head? = some s
  last_eq : vertices.getLast? = some t
  chain : IsChainStep Step vertices
  nodup : vertices.Nodup

/-- Number of transition steps along a simple path (`vertices.length - 1`). -/
def SimplePath.steps {Step : α → α → Prop} {s t : α} (p : SimplePath Step s t) : Nat :=
  p.vertices.length - 1

theorem isChainStep_to_reachesIn {Step : α → α → Prop} {l : List α}
    (hc : IsChainStep Step l) :
    ∀ {s t : α}, l.head? = some s → l.getLast? = some t → ReachesIn Step (l.length - 1) s t := by
  induction hc with
  | nil => intro _ _ hHead; cases hHead
  | single a =>
      intro s t hHead hLast
      simp only [List.head?_cons, Option.some.injEq] at hHead
      simp only [List.getLast?_singleton, Option.some.injEq] at hLast
      subst hHead; subst hLast
      exact .zero a
  | @cons a b rest hab _ ih =>
      intro s t hHead hLast
      simp only [List.head?_cons, Option.some.injEq] at hHead
      subst hHead
      have hLastRest : (b :: rest).getLast? = some t := by
        simpa [List.getLast?_cons_cons] using hLast
      have hStep := reachesIn_head hab (ih rfl hLastRest)
      simpa [List.length_cons] using hStep

theorem SimplePath.to_reachesIn {Step : α → α → Prop} {s t : α} (p : SimplePath Step s t) :
    ReachesIn Step p.steps s t :=
  isChainStep_to_reachesIn p.chain p.head_eq p.last_eq

theorem SimplePath.to_reflTransGen {Step : α → α → Prop} {s t : α} (p : SimplePath Step s t) :
    ReflTransGen Step s t :=
  reachesIn_to_reflTransGen p.to_reachesIn

private theorem isChainStep_append_single {Step : α → α → Prop} {l : List α} {u t : α}
    (hc : IsChainStep Step l) (hLast : l.getLast? = some u) (hut : Step u t) :
    IsChainStep Step (l ++ [t]) := by
  induction hc with
  | nil => cases hLast
  | single a =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hLast
      subst hLast
      exact .cons hut (.single t)
  | @cons a b rest hab _ ih =>
      have hLastRest : (b :: rest).getLast? = some u := by
        simpa [List.getLast?_cons_cons] using hLast
      exact .cons hab (ih hLastRest)

/-- Truncate a vertex list at its first occurrence of `t`. -/
def prefixUntil [DecidableEq α] : List α → α → List α
  | [], _ => []
  | a :: rest, t => if a = t then [a] else a :: prefixUntil rest t

private theorem prefixUntil_head? [DecidableEq α] :
    ∀ {l : List α} {a t : α}, l.head? = some a → (prefixUntil l t).head? = some a
  | [], _, _, h => by cases h
  | _ :: _, _, _, h => by
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      unfold prefixUntil
      split <;> rfl

private theorem prefixUntil_getLast? [DecidableEq α] :
    ∀ {l : List α} {t : α}, t ∈ l → (prefixUntil l t).getLast? = some t
  | [], _, h => nomatch h
  | a :: rest, t, h => by
      unfold prefixUntil
      by_cases hat : a = t
      · simp [hat]
      · simp only [hat, ↓reduceIte]
        have hIn : t ∈ rest := (List.mem_cons.mp h).resolve_left (Ne.symm hat)
        cases rest with
        | nil => exact nomatch hIn
        | cons b bs =>
            have hHead : (prefixUntil (b :: bs) t).head? = some b := prefixUntil_head? rfl
            cases hP : prefixUntil (b :: bs) t with
            | nil => rw [hP] at hHead; cases hHead
            | cons c cs =>
                rw [List.getLast?_cons_cons, ← hP]
                exact prefixUntil_getLast? hIn

private theorem prefixUntil_subset [DecidableEq α] :
    ∀ {l : List α} {t x : α}, x ∈ prefixUntil l t → x ∈ l
  | [], _, _, h => nomatch h
  | a :: rest, t, x, h => by
      unfold prefixUntil at h
      by_cases hat : a = t
      · subst hat
        simp only [↓reduceIte, List.mem_singleton] at h
        subst h
        exact List.mem_cons_self
      · simp only [hat, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | hRest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (prefixUntil_subset hRest)

private theorem prefixUntil_length_le [DecidableEq α] :
    ∀ (l : List α) (t : α), (prefixUntil l t).length ≤ l.length
  | [], _ => Nat.le_refl 0
  | a :: rest, t => by
      unfold prefixUntil
      by_cases hat : a = t
      · simp [hat]
      · simp only [hat, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ (prefixUntil_length_le rest t)

private theorem prefixUntil_nodup [DecidableEq α] :
    ∀ {l : List α} {t : α}, l.Nodup → (prefixUntil l t).Nodup
  | [], _, _ => List.nodup_nil
  | a :: rest, t, hnd => by
      unfold prefixUntil
      by_cases hat : a = t
      · simp [hat]
      · simp only [hat, ↓reduceIte]
        have ⟨hNotMem, hRestNd⟩ := List.nodup_cons.mp hnd
        exact List.nodup_cons.mpr ⟨fun hIn => hNotMem (prefixUntil_subset hIn),
          prefixUntil_nodup hRestNd⟩

private theorem prefixUntil_chain [DecidableEq α] {Step : α → α → Prop} :
    ∀ {l : List α} {t : α}, IsChainStep Step l → t ∈ l → IsChainStep Step (prefixUntil l t)
  | [], _, _, h => nomatch h
  | [a], t, .single _, h => by
      have hat : a = t := (List.mem_singleton.mp h).symm
      simp [prefixUntil, hat, IsChainStep.single]
  | a :: b :: rest, t, .cons hab hRest, h => by
      unfold prefixUntil
      by_cases hat : a = t
      · simp [hat, IsChainStep.single]
      · simp only [hat, ↓reduceIte]
        have hIn : t ∈ b :: rest := (List.mem_cons.mp h).resolve_left (Ne.symm hat)
        have hSub := prefixUntil_chain hRest hIn
        have hHead : (prefixUntil (b :: rest) t).head? = some b := prefixUntil_head? rfl
        cases hP : prefixUntil (b :: rest) t with
        | nil => rw [hP] at hHead; cases hHead
        | cons c cs =>
            rw [hP] at hHead hSub
            simp only [List.head?_cons, Option.some.injEq] at hHead
            subst hHead
            exact .cons hab hSub

/-- Cycle elimination: any `k`-step reachability yields a genuine loop-free `SimplePath`
of at most `k` steps. -/
theorem reachesIn_to_simplePath [DecidableEq α] {Step : α → α → Prop} {k : Nat} {s t : α}
    (h : ReachesIn Step k s t) :
    ∃ p : SimplePath Step s t, p.steps ≤ k := by
  induction h with
  | zero s =>
      exact ⟨{
        vertices := [s]
        head_eq := rfl
        last_eq := rfl
        chain := .single s
        nodup := List.nodup_singleton s
      }, Nat.le_refl 0⟩
  | @succ k s u t _ hut ih =>
      obtain ⟨p, hp⟩ := ih
      by_cases ht : t ∈ p.vertices
      · refine ⟨{
          vertices := prefixUntil p.vertices t
          head_eq := prefixUntil_head? p.head_eq
          last_eq := prefixUntil_getLast? ht
          chain := prefixUntil_chain p.chain ht
          nodup := prefixUntil_nodup p.nodup
        }, ?_⟩
        have hLen := prefixUntil_length_le p.vertices t
        dsimp only [SimplePath.steps] at hp ⊢
        omega
      · have hNonNil : p.vertices ≠ [] := by
          intro hNil
          have hh := p.head_eq
          rw [hNil] at hh
          cases hh
        have hHeadApp : (p.vertices ++ [t]).head? = some s := by
          cases hV : p.vertices with
          | nil => exact absurd hV hNonNil
          | cons a as =>
              have hh := p.head_eq
              rw [hV] at hh
              simpa using hh
        have hNdApp : (p.vertices ++ [t]).Nodup := by
          rw [List.nodup_append]
          refine ⟨p.nodup, List.nodup_singleton t, ?_⟩
          intro x hx y hy hEq
          rw [List.mem_singleton.mp hy] at hEq
          subst hEq
          exact ht hx
        refine ⟨{
          vertices := p.vertices ++ [t]
          head_eq := hHeadApp
          last_eq := by simp
          chain := isChainStep_append_single p.chain p.last_eq hut
          nodup := hNdApp
        }, ?_⟩
        have hPos : 1 ≤ p.vertices.length := by
          cases hV : p.vertices with
          | nil => exact absurd hV hNonNil
          | cons _ _ => simp
        dsimp only [SimplePath.steps] at hp ⊢
        rw [List.length_append, List.length_singleton]
        omega

theorem simplePath_iff_reflTransGen [DecidableEq α] {Step : α → α → Prop} {s t : α} :
    Nonempty (SimplePath Step s t) ↔ ReflTransGen Step s t := by
  constructor
  · rintro ⟨p⟩; exact p.to_reflTransGen
  · intro h
    obtain ⟨k, hk⟩ := reflTransGen_iff_exists_reachesIn.mp h
    obtain ⟨p, _⟩ := reachesIn_to_simplePath hk
    exact ⟨p⟩

end Reachability

section LayerwiseBFS

variable {α : Type u} [DecidableEq α]

/-- Filter candidates to those not yet in `visited`, deduplicating as new elements are seen. -/
def filterFresh (visited : List α) : List α → List α
  | [] => []
  | x :: xs =>
      if x ∈ visited then filterFresh visited xs
      else x :: filterFresh (x :: visited) xs

theorem filterFresh_mem (visited cands : List α) (x : α) :
    x ∈ filterFresh visited cands ↔ x ∈ cands ∧ x ∉ visited := by
  induction cands generalizing visited with
  | nil => simp [filterFresh]
  | cons y ys ih =>
      unfold filterFresh
      by_cases hy : y ∈ visited
      · simp only [hy, ↓reduceIte, ih, List.mem_cons]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd hy h2
          · exact ⟨h1, h2⟩
      · simp only [hy, ↓reduceIte, List.mem_cons, ih, not_or]
        constructor
        · rintro (rfl | ⟨h1, _, h3⟩)
          · exact ⟨.inl rfl, hy⟩
          · exact ⟨.inr h1, h3⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact .inl rfl
          · by_cases hxy : x = y
            · exact .inl hxy
            · exact .inr ⟨h1, hxy, h2⟩

theorem filterFresh_nodup (visited cands : List α) :
    (filterFresh visited cands).Nodup := by
  induction cands generalizing visited with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
      unfold filterFresh
      by_cases hy : y ∈ visited
      · simp only [hy, ↓reduceIte]; exact ih visited
      · simp only [hy, ↓reduceIte]
        refine List.nodup_cons.mpr ⟨?_, ih (y :: visited)⟩
        intro hMem
        exact ((filterFresh_mem (y :: visited) ys y).mp hMem).2 List.mem_cons_self

/-- State of layerwise visited-pruned BFS: current layer `frontier` and cumulative `visited`. -/
structure BFSState (α : Type u) where
  frontier : List α
  visited : List α
deriving DecidableEq

/-- Initial BFS state at layer `0` starting from `start`. -/
def bfsInit (start : α) : BFSState α :=
  { frontier := [start], visited := [start] }

/-- One layerwise BFS expansion step with visited-set deduplication. -/
def bfsStep (succ : α → List α) (st : BFSState α) : BFSState α :=
  let next := filterFresh st.visited (st.frontier.flatMap succ)
  { frontier := next, visited := next ++ st.visited }

/-- Iterate `bfsStep` for `fuel` layers. -/
def bfsRun (succ : α → List α) : Nat → BFSState α → BFSState α
  | 0, st => st
  | fuel + 1, st => bfsRun succ fuel (bfsStep succ st)

/-- Computable fuel-bounded visited-pruned BFS reachability test. -/
def bfsReaches (succ : α → List α) (fuel : Nat) (start target : α) : Bool :=
  decide (target ∈ (bfsRun succ fuel (bfsInit start)).visited)

theorem bfsRun_succ_right (succ : α → List α) (k : Nat) (st : BFSState α) :
    bfsRun succ (k + 1) st = bfsStep succ (bfsRun succ k st) := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => exact ih (bfsStep succ st)

theorem bfsStep_frontier_nil (succ : α → List α) {st : BFSState α} (h : st.frontier = []) :
    bfsStep succ st = st := by
  cases st with
  | mk front vis =>
      simp only at h
      subst h
      rfl

theorem bfsRun_frontier_nil (succ : α → List α) {st : BFSState α} {k : Nat}
    (h : (bfsRun succ k st).frontier = []) :
    ∀ j, k ≤ j → bfsRun succ j st = bfsRun succ k st := by
  intro j hkj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  clear hkj
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← Nat.add_assoc, bfsRun_succ_right, ih]
      exact bfsStep_frontier_nil succ h

/-- Exact layerwise invariant of visited-pruned BFS:
1. `visited` is the exact set of nodes reachable in `≤ k` steps;
2. `frontier` is the exact set of nodes whose minimum distance from `start` is `k`;
3. both `visited` and `frontier` are duplicate-free. -/
theorem bfs_layer_invariant {Step : α → α → Prop} (succ : α → List α)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) (start : α) (k : Nat) :
    let st := bfsRun succ k (bfsInit start)
    (∀ x, x ∈ st.visited ↔ ∃ m ≤ k, ReachesIn Step m start x) ∧
    (∀ x, x ∈ st.frontier ↔ ReachesIn Step k start x ∧ ∀ m < k, ¬ ReachesIn Step m start x) ∧
    st.visited.Nodup ∧ st.frontier.Nodup := by
  induction k with
  | zero =>
      refine ⟨fun x => ?_, fun x => ?_, List.nodup_singleton start, List.nodup_singleton start⟩
      · simp only [bfsRun, bfsInit, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨0, Nat.le_refl 0, .zero _⟩
        · rintro ⟨m, hm, hR⟩
          obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
          cases hR; rfl
      · simp only [bfsRun, bfsInit, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨.zero _, fun m hm => nomatch hm⟩
        · rintro ⟨hR, _⟩
          cases hR; rfl
  | succ k ih =>
      obtain ⟨hVis, hFront, hVisNd, _⟩ := ih
      set prev := bfsRun succ k (bfsInit start)
      have hEq : bfsRun succ (k + 1) (bfsInit start) = bfsStep succ prev :=
        bfsRun_succ_right succ k (bfsInit start)
      have hNextMem : ∀ y,
          y ∈ filterFresh prev.visited (prev.frontier.flatMap succ) ↔
            ReachesIn Step (k + 1) start y ∧ ∀ m < k + 1, ¬ ReachesIn Step m start y := by
        intro y
        rw [filterFresh_mem, List.mem_flatMap]
        constructor
        · rintro ⟨⟨u, huFront, hySucc⟩, hyNotVis⟩
          have huReach := (hFront u).mp huFront
          refine ⟨.succ huReach.1 ((hSucc u y).mpr hySucc), ?_⟩
          intro m hm hRm
          exact hyNotVis ((hVis y).mpr ⟨m, Nat.lt_succ_iff.mp hm, hRm⟩)
        · rintro ⟨hRk1, hMin⟩
          cases hRk1 with
          | @succ _ _ u _ hRku hStep =>
              have huNotEarlier : ∀ m < k, ¬ ReachesIn Step m start u := by
                intro m hm hRmu
                exact hMin (m + 1) (Nat.succ_lt_succ hm) (.succ hRmu hStep)
              refine ⟨⟨u, (hFront u).mpr ⟨hRku, huNotEarlier⟩, (hSucc u y).mp hStep⟩, ?_⟩
              intro hyVis
              obtain ⟨m, hm, hRm⟩ := (hVis y).mp hyVis
              exact hMin m (Nat.lt_succ_of_le hm) hRm
      have hNextNd : (filterFresh prev.visited (prev.frontier.flatMap succ)).Nodup :=
        filterFresh_nodup _ _
      rw [hEq]
      dsimp only [bfsStep]
      refine ⟨fun y => ?_, hNextMem, ?_, hNextNd⟩
      · rw [List.mem_append, hNextMem, hVis]
        constructor
        · rintro (⟨hRk1, _⟩ | ⟨m, hm, hRm⟩)
          · exact ⟨k + 1, Nat.le_refl _, hRk1⟩
          · exact ⟨m, Nat.le_succ_of_le hm, hRm⟩
        · rintro ⟨m, hm, hRm⟩
          by_cases hEarly : ∃ m' ≤ k, ReachesIn Step m' start y
          · exact .inr hEarly
          · have hmEq : m = k + 1 := by
              by_contra hNe
              exact hEarly ⟨m, by omega, hRm⟩
            subst hmEq
            exact .inl ⟨hRm, fun m' hm' hRm' => hEarly ⟨m', Nat.lt_succ_iff.mp hm', hRm'⟩⟩
      · rw [List.nodup_append]
        refine ⟨hNextNd, hVisNd, ?_⟩
        intro x hx y hy hxy
        subst hxy
        exact ((filterFresh_mem _ _ _).mp hx).2 hy

/-- No node is ever expanded twice across distinct BFS layers. -/
theorem bfs_frontiers_pairwise_disjoint {Step : α → α → Prop} (succ : α → List α)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) (start : α) {i j : Nat} (hij : i < j) :
    ∀ x, x ∈ (bfsRun succ i (bfsInit start)).frontier →
      x ∉ (bfsRun succ j (bfsInit start)).frontier := by
  intro x hxi hxj
  have hRi := ((bfs_layer_invariant succ hSucc start i).2.1 x).mp hxi
  have hRj := ((bfs_layer_invariant succ hSucc start j).2.1 x).mp hxj
  exact hRj.2 i hij hRi.1

/-- **Soundness of visited-pruned BFS**: `bfsReaches succ fuel s t = true` implies
`ReflTransGen Step s t` and yields a genuine loop-free `SimplePath` of length `≤ fuel`. -/
theorem bfsReaches_sound {Step : α → α → Prop} (succ : α → List α)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) {fuel : Nat} {s t : α}
    (h : bfsReaches succ fuel s t = true) :
    ReflTransGen Step s t ∧ ∃ p : SimplePath Step s t, p.steps ≤ fuel := by
  have hMem : t ∈ (bfsRun succ fuel (bfsInit s)).visited := of_decide_eq_true h
  obtain ⟨m, hm, hRm⟩ := ((bfs_layer_invariant succ hSucc s fuel).1 t).mp hMem
  obtain ⟨p, hp⟩ := reachesIn_to_simplePath hRm
  exact ⟨reachesIn_to_reflTransGen hRm, ⟨p, Nat.le_trans hp hm⟩⟩

/-- **Minimum-Distance Completeness**: any target reachable in `k` steps is found by layer `k`. -/
theorem bfsReaches_complete {Step : α → α → Prop} (succ : α → List α)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) {k : Nat} {s t : α}
    (h : ReachesIn Step k s t) :
    bfsReaches succ k s t = true :=
  decide_eq_true (((bfs_layer_invariant succ hSucc s k).1 t).mpr ⟨k, Nat.le_refl k, h⟩)

/-- **Exact Semi-Completeness** (no termination assumption, cycles allowed):
visited-pruned BFS preserves every reachable target. -/
theorem bfs_semi_complete {Step : α → α → Prop} (succ : α → List α)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) (s t : α) :
    ReflTransGen Step s t ↔ ∃ k : Nat, bfsReaches succ k s t = true := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := reflTransGen_iff_exists_reachesIn.mp h
    exact ⟨k, bfsReaches_complete succ hSucc hk⟩
  · rintro ⟨_, hk⟩
    exact (bfsReaches_sound succ hSucc hk).1

/-- Once the BFS frontier becomes empty, `visited` equals the exact reachable set. -/
theorem bfs_empty_frontier_complete {Step : α → α → Prop} (succ : α → List α)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) {s : α} {k : Nat}
    (hEmpty : (bfsRun succ k (bfsInit s)).frontier = []) :
    ∀ t, t ∈ (bfsRun succ k (bfsInit s)).visited ↔ ReflTransGen Step s t := by
  intro t
  constructor
  · intro hMem
    obtain ⟨_, _, hRm⟩ := ((bfs_layer_invariant succ hSucc s k).1 t).mp hMem
    exact reachesIn_to_reflTransGen hRm
  · intro hRT
    obtain ⟨m, hm⟩ := reflTransGen_iff_exists_reachesIn.mp hRT
    have hInM : t ∈ (bfsRun succ m (bfsInit s)).visited :=
      ((bfs_layer_invariant succ hSucc s m).1 t).mpr ⟨m, Nat.le_refl m, hm⟩
    by_cases hmk : m ≤ k
    · exact ((bfs_layer_invariant succ hSucc s k).1 t).mpr ⟨m, hmk, hm⟩
    · have hkm : k ≤ m := Nat.le_of_not_ge hmk
      rwa [bfsRun_frontier_nil succ hEmpty m hkm] at hInM

private theorem bfs_visited_length_ge_of_frontier_nonempty (succ : α → List α) (s : α) (k : Nat)
    (hNe : (bfsRun succ k (bfsInit s)).frontier ≠ []) :
    k + 1 ≤ (bfsRun succ k (bfsInit s)).visited.length := by
  induction k with
  | zero => simp [bfsRun, bfsInit]
  | succ k ih =>
      rw [bfsRun_succ_right] at hNe ⊢
      have hPrevNe : (bfsRun succ k (bfsInit s)).frontier ≠ [] := by
        intro hNil
        rw [bfsStep_frontier_nil succ hNil] at hNe
        exact hNe hNil
      have hPrev := ih hPrevNe
      dsimp only [bfsStep] at hNe ⊢
      have hPos : 1 ≤ (filterFresh (bfsRun succ k (bfsInit s)).visited
          ((bfsRun succ k (bfsInit s)).frontier.flatMap succ)).length :=
        List.length_pos_iff.mpr hNe
      rw [List.length_append]
      omega

/-- **Finite-Component Termination**: if every state reachable from `s` lies in a finite list
`U`, then within `U.length` layers `bfsRun` halts with `frontier = []` and `visited` equals
the exact reachable set, even when the graph contains cycles. -/
theorem bfs_terminates_on_finite_component {Step : α → α → Prop} (succ : α → List α)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) {s : α} (U : List α)
    (hBound : ∀ t, ReflTransGen Step s t → t ∈ U) :
    (bfsRun succ U.length (bfsInit s)).frontier = [] ∧
    (∀ t, t ∈ (bfsRun succ U.length (bfsInit s)).visited ↔ ReflTransGen Step s t) := by
  have hInv := bfs_layer_invariant succ hSucc s U.length
  have hSub : (bfsRun succ U.length (bfsInit s)).visited.toFinset ⊆ U.toFinset := by
    intro x hx
    obtain ⟨_, _, hRm⟩ := (hInv.1 x).mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (hBound x (reachesIn_to_reflTransGen hRm))
  have hCardLe : (bfsRun succ U.length (bfsInit s)).visited.length ≤ U.length := by
    calc (bfsRun succ U.length (bfsInit s)).visited.length
        = (bfsRun succ U.length (bfsInit s)).visited.toFinset.card :=
            (List.toFinset_card_of_nodup hInv.2.2.1).symm
      _ ≤ U.toFinset.card := Finset.card_le_card hSub
      _ ≤ U.length := List.toFinset_card_le U
  have hEmpty : (bfsRun succ U.length (bfsInit s)).frontier = [] := by
    by_contra hNe
    have hGe := bfs_visited_length_ge_of_frontier_nonempty succ s U.length hNe
    omega
  exact ⟨hEmpty, bfs_empty_frontier_complete succ hSucc hEmpty⟩

end LayerwiseBFS

end AbstractBFS

/-! ## Section 2: Operational Visited-Set BFS Compiled onto Real `RuleSyntax.Transition` -/

namespace CompiledVisitedBFS

open AbstractBFS

/-- Sorts of the operational visited-BFS `RuleSyntax` target signature. -/
inductive BFSSrt where
  | node
  | nlist
  | atom
deriving DecidableEq

/-- Operators of the operational visited-BFS `RuleSyntax` signature over any vertex type `V`. -/
inductive BFSOp (V : Type) : BFSSrt → Type where
  | nConst (v : V) : BFSOp V .node
  | lNil : BFSOp V .nlist
  | lCons : BFSOp V .nlist
  | aStart : BFSOp V .atom
  | aGoal : BFSOp V .atom
  | aVisited : BFSOp V .atom
  | aExpanded : BFSOp V .atom
  | aScan : BFSOp V .atom
  | aEnqueue : BFSOp V .atom
  | aReached : BFSOp V .atom
  | aUnreachable : BFSOp V .atom

/-- Arities of `BFSOp`. -/
def bfsArity {V : Type} : {s : BFSSrt} → BFSOp V s → List (List BFSSrt × BFSSrt)
  | _, .nConst _ => []
  | _, .lNil => []
  | _, .lCons => [([], .node), ([], .nlist)]
  | _, .aStart => [([], .node), ([], .node)]
  | _, .aGoal => [([], .node)]
  | _, .aVisited => [([], .node)]
  | _, .aExpanded => [([], .node)]
  | _, .aScan => [([], .nlist), ([], .nlist)]
  | _, .aEnqueue => [([], .nlist), ([], .nlist), ([], .nlist)]
  | _, .aReached => [([], .node)]
  | _, .aUnreachable => [([], .node)]

/-- The `OSLF.Binding.Signature` for compiled operational visited-set BFS. -/
abbrev bfsSig (V : Type) : Signature where
  Srt := BFSSrt
  Op := BFSOp V
  arity := bfsArity

section Encoding

variable {V : Type}

/-- Encode a vertex into a closed `.node` term. -/
abbrev encNode (v : V) : Term (bfsSig V) [] .node :=
  .op (.nConst v) .nil

theorem encNode_injective : Function.Injective (encNode (V := V)) :=
  fun _ _ h => BFSOp.nConst.inj (Term.op.inj h).1

/-- Encode a list of vertices into a closed `.nlist` term. -/
def encList : List V → Term (bfsSig V) [] .nlist
  | [] => .op .lNil .nil
  | v :: vs => .op .lCons (.cons (encNode v) (.cons (encList vs) .nil))

theorem encList_injective : Function.Injective (encList (V := V)) := by
  intro xs
  induction xs with
  | nil =>
      intro ys h
      cases ys with
      | nil => rfl
      | cons _ _ => cases h
  | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => cases h
      | cons y ys =>
          have hArgs := Args.cons.inj (eq_of_heq (Term.op.inj h).2)
          exact congrArg₂ List.cons (encNode_injective hArgs.1)
            (ih (Args.cons.inj hArgs.2).1)

private theorem closed_term_canon_aux :
    ∀ (n : Nat) {Γ : Ctx (bfsSig V)} {s : BFSSrt} (t : Term (bfsSig V) Γ s),
      termSize t ≤ n → (hΓ : Γ = []) →
      match s with
      | .node => ∃ v : V, hΓ ▸ t = encNode v
      | .nlist => ∃ xs : List V, hΓ ▸ t = encList xs
      | .atom => True
  | n, _, _, .var i, _, hΓ => by subst hΓ; exact nomatch i
  | _, _, _, .op (.nConst v) .nil, _, hΓ => by subst hΓ; exact ⟨v, rfl⟩
  | _, _, _, .op .lNil .nil, _, hΓ => by subst hΓ; exact ⟨[], rfl⟩
  | 0, _, _, .op .lCons (.cons _ (.cons _ .nil)), hSz, _ => by
      simp [termSize, argsSize] at hSz
  | n + 1, _, _, .op .lCons (.cons hd (.cons tl .nil)), hSz, hΓ => by
      subst hΓ
      have hSz' : termSize hd + termSize tl ≤ n := by
        simpa [termSize, argsSize] using hSz
      obtain ⟨v, hv⟩ := closed_term_canon_aux n hd (by omega) rfl
      obtain ⟨vs, hvs⟩ := closed_term_canon_aux n tl (by omega) rfl
      exact ⟨v :: vs, congrArg (Term.op (S := bfsSig V) BFSOp.lCons)
        (congrArg₂ Args.cons hv (congrArg (fun x => Args.cons x .nil) hvs))⟩
  | _, _, _, .op .aStart _, _, _ => trivial
  | _, _, _, .op .aGoal _, _, _ => trivial
  | _, _, _, .op .aVisited _, _, _ => trivial
  | _, _, _, .op .aExpanded _, _, _ => trivial
  | _, _, _, .op .aScan _, _, _ => trivial
  | _, _, _, .op .aEnqueue _, _, _ => trivial
  | _, _, _, .op .aReached _, _, _ => trivial
  | _, _, _, .op .aUnreachable _, _, _ => trivial

private theorem exists_encNode (t : Term (bfsSig V) [] .node) : ∃ v : V, t = encNode v :=
  closed_term_canon_aux (termSize t) t (Nat.le_refl _) rfl

private theorem exists_encList (t : Term (bfsSig V) [] .nlist) : ∃ xs : List V, t = encList xs :=
  closed_term_canon_aux (termSize t) t (Nat.le_refl _) rfl

/-! ### Ground space atoms (`ScopedAtom (bfsSig V) .atom`) -/

abbrev gStartTm (s t : V) : Term (bfsSig V) [] .atom :=
  .op .aStart (.cons (encNode s) (.cons (encNode t) .nil))
abbrev gGoalTm (t : V) : Term (bfsSig V) [] .atom :=
  .op .aGoal (.cons (encNode t) .nil)
abbrev gVisitedTm (v : V) : Term (bfsSig V) [] .atom :=
  .op .aVisited (.cons (encNode v) .nil)
abbrev gExpandedTm (v : V) : Term (bfsSig V) [] .atom :=
  .op .aExpanded (.cons (encNode v) .nil)
abbrev gScanTm (front next : List V) : Term (bfsSig V) [] .atom :=
  .op .aScan (.cons (encList front) (.cons (encList next) .nil))
abbrev gEnqueueTm (pend front next : List V) : Term (bfsSig V) [] .atom :=
  .op .aEnqueue (.cons (encList pend) (.cons (encList front) (.cons (encList next) .nil)))
abbrev gReachedTm (t : V) : Term (bfsSig V) [] .atom :=
  .op .aReached (.cons (encNode t) .nil)
abbrev gUnreachableTm (t : V) : Term (bfsSig V) [] .atom :=
  .op .aUnreachable (.cons (encNode t) .nil)

abbrev gStart (s t : V) : ScopedAtom (bfsSig V) .atom := ⟨[], gStartTm s t⟩
abbrev gGoal (t : V) : ScopedAtom (bfsSig V) .atom := ⟨[], gGoalTm t⟩
abbrev gVisited (v : V) : ScopedAtom (bfsSig V) .atom := ⟨[], gVisitedTm v⟩
abbrev gExpanded (v : V) : ScopedAtom (bfsSig V) .atom := ⟨[], gExpandedTm v⟩
abbrev gScan (front next : List V) : ScopedAtom (bfsSig V) .atom := ⟨[], gScanTm front next⟩
abbrev gEnqueue (pend front next : List V) : ScopedAtom (bfsSig V) .atom :=
  ⟨[], gEnqueueTm pend front next⟩
abbrev gReached (t : V) : ScopedAtom (bfsSig V) .atom := ⟨[], gReachedTm t⟩
abbrev gUnreachable (t : V) : ScopedAtom (bfsSig V) .atom := ⟨[], gUnreachableTm t⟩

theorem gGoal_injective : Function.Injective (gGoal (V := V)) := fun _ _ h =>
  encNode_injective (Args.cons.inj (eq_of_heq (Term.op.inj (eq_of_heq (Sigma.mk.inj h).2)).2)).1

theorem gVisited_injective : Function.Injective (gVisited (V := V)) := fun _ _ h =>
  encNode_injective (Args.cons.inj (eq_of_heq (Term.op.inj (eq_of_heq (Sigma.mk.inj h).2)).2)).1

theorem gExpanded_injective : Function.Injective (gExpanded (V := V)) := fun _ _ h =>
  encNode_injective (Args.cons.inj (eq_of_heq (Term.op.inj (eq_of_heq (Sigma.mk.inj h).2)).2)).1

theorem gReached_injective : Function.Injective (gReached (V := V)) := fun _ _ h =>
  encNode_injective (Args.cons.inj (eq_of_heq (Term.op.inj (eq_of_heq (Sigma.mk.inj h).2)).2)).1

theorem gUnreachable_injective : Function.Injective (gUnreachable (V := V)) := fun _ _ h =>
  encNode_injective (Args.cons.inj (eq_of_heq (Term.op.inj (eq_of_heq (Sigma.mk.inj h).2)).2)).1

theorem gScan_inj {f1 n1 f2 n2 : List V} (h : gScan f1 n1 = gScan f2 n2) :
    f1 = f2 ∧ n1 = n2 := by
  have hArgs := Args.cons.inj (eq_of_heq (Term.op.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
  exact ⟨encList_injective hArgs.1, encList_injective (Args.cons.inj hArgs.2).1⟩

theorem gEnqueue_inj {p1 f1 n1 p2 f2 n2 : List V} (h : gEnqueue p1 f1 n1 = gEnqueue p2 f2 n2) :
    p1 = p2 ∧ f1 = f2 ∧ n1 = n2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
  have h2 := Args.cons.inj h1.2
  exact ⟨encList_injective h1.1, encList_injective h2.1, encList_injective (Args.cons.inj h2.2).1⟩

theorem gStart_inj {s1 t1 s2 t2 : V} (h : gStart s1 t1 = gStart s2 t2) :
    s1 = s2 ∧ t1 = t2 := by
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
  exact ⟨encNode_injective h1.1, encNode_injective (Args.cons.inj h1.2).1⟩

/-! ### Finite frame and pattern constructors for `RuleSyntax.Rule` on `bfsSig V` -/

abbrev bFrameOf (sorts : List BFSSrt) : Frame (bfsSig V) where
  Names := Fin sorts.length
  arity i := ([], sorts[i])

abbrev bop {F : Frame (bfsSig V)} {s : BFSSrt}
    (o : BFSOp V s) (args : Args (signature (bfsSig V) F.arity) (bfsArity o) []) :
    Term (signature (bfsSig V) F.arity) [] s :=
  .op (.inl o) args

abbrev bmv {sorts : List BFSSrt} (i : Fin sorts.length) :
    Term (signature (bfsSig V) (bFrameOf sorts).arity) [] sorts[i] :=
  generator (bFrameOf sorts).arity i

abbrev fNode {F : Frame (bfsSig V)} (v : V) : Term (signature (bfsSig V) F.arity) [] .node :=
  bop (.nConst v) .nil
abbrev fLNil {F : Frame (bfsSig V)} : Term (signature (bfsSig V) F.arity) [] .nlist :=
  bop .lNil .nil
abbrev fLCons {F : Frame (bfsSig V)} (hd : Term (signature (bfsSig V) F.arity) [] .node)
    (tl : Term (signature (bfsSig V) F.arity) [] .nlist) :
    Term (signature (bfsSig V) F.arity) [] .nlist :=
  bop .lCons (.cons hd (.cons tl .nil))
abbrev fStart {F : Frame (bfsSig V)} (s t : Term (signature (bfsSig V) F.arity) [] .node) :
    Term (signature (bfsSig V) F.arity) [] .atom :=
  bop .aStart (.cons s (.cons t .nil))
abbrev fGoal {F : Frame (bfsSig V)} (t : Term (signature (bfsSig V) F.arity) [] .node) :
    Term (signature (bfsSig V) F.arity) [] .atom :=
  bop .aGoal (.cons t .nil)
abbrev fVisited {F : Frame (bfsSig V)} (v : Term (signature (bfsSig V) F.arity) [] .node) :
    Term (signature (bfsSig V) F.arity) [] .atom :=
  bop .aVisited (.cons v .nil)
abbrev fExpanded {F : Frame (bfsSig V)} (v : Term (signature (bfsSig V) F.arity) [] .node) :
    Term (signature (bfsSig V) F.arity) [] .atom :=
  bop .aExpanded (.cons v .nil)
abbrev fScan {F : Frame (bfsSig V)} (front next : Term (signature (bfsSig V) F.arity) [] .nlist) :
    Term (signature (bfsSig V) F.arity) [] .atom :=
  bop .aScan (.cons front (.cons next .nil))
abbrev fEnqueue {F : Frame (bfsSig V)}
    (pend front next : Term (signature (bfsSig V) F.arity) [] .nlist) :
    Term (signature (bfsSig V) F.arity) [] .atom :=
  bop .aEnqueue (.cons pend (.cons front (.cons next .nil)))
abbrev fReached {F : Frame (bfsSig V)} (t : Term (signature (bfsSig V) F.arity) [] .node) :
    Term (signature (bfsSig V) F.arity) [] .atom :=
  bop .aReached (.cons t .nil)
abbrev fUnreachable {F : Frame (bfsSig V)} (t : Term (signature (bfsSig V) F.arity) [] .node) :
    Term (signature (bfsSig V) F.arity) [] .atom :=
  bop .aUnreachable (.cons t .nil)

abbrev mkBAssign {F : Frame (bfsSig V)}
    (g : (v : F.Names) → Term (bfsSig V) (F.arity v).1 (F.arity v).2) :
    Assignment F.arity (ground (bfsSig V)).arity :=
  fun v => Rigid.includeTerm (ground (bfsSig V)).arity (g v)

private theorem instantiate_includeTerm_bfs {ι κ : Type}
    {A : ι → MetaArity (bfsSig V)} {B : κ → MetaArity (bfsSig V)}
    (σ : Assignment A B) :
    ∀ {Γ : Ctx (bfsSig V)} {s : BFSSrt} (t : Term (bfsSig V) Γ s),
      instantiate σ (Rigid.includeTerm A t) = Rigid.includeTerm B t
  | _, _, .var _ => rfl
  | _, _, .op o args =>
      congrArg (Term.op (S := signature (bfsSig V) B) (.inl o))
        (instantiateArgs_includeArgs_bfs σ args)
where
  instantiateArgs_includeArgs_bfs {ι κ : Type}
      {A : ι → MetaArity (bfsSig V)} {B : κ → MetaArity (bfsSig V)} (σ : Assignment A B) :
      ∀ {as : List (List BFSSrt × BFSSrt)} {Γ : Ctx (bfsSig V)} (args : Args (bfsSig V) as Γ),
        instantiateArgs σ (Rigid.includeArgs A args) = Rigid.includeArgs B args
    | _, _, .nil => rfl
    | _, _, .cons hd tl =>
        congrArg₂ Args.cons (instantiate_includeTerm_bfs σ hd) (instantiateArgs_includeArgs_bfs σ tl)

/-! ### The 8 Compiled `RuleSyntax.Rule` Transforms of Visited-Set BFS -/

/-- Rule 1 (`init`): bootstrap `(start $s $t)` into `(goal $t)`, `(visited $s)`, and `(scan [$s] [])`. -/
def ruleInit : Rule (Terms (bfsSig V)) :=
  let sorts : List BFSSrt := [.node, .node]
  let s := bmv (V := V) (sorts := sorts) ⟨0, by simp [sorts]⟩
  let t := bmv (V := V) (sorts := sorts) ⟨1, by simp [sorts]⟩
  { locals := bFrameOf sorts
    body := ⟨[observe (fStart s t)], [], [], [],
      [observe (fGoal t), observe (fVisited s), observe (fScan (fLCons s fLNil) fLNil)]⟩
    collect := [] }

/-- Rule 2 (`hit`): front vertex matches `(goal $u)` -> emit terminal `(reached $u)`. -/
def ruleHit : Rule (Terms (bfsSig V)) :=
  let sorts : List BFSSrt := [.node, .nlist, .nlist]
  let u := bmv (V := V) (sorts := sorts) ⟨0, by simp [sorts]⟩
  let front := bmv (V := V) (sorts := sorts) ⟨1, by simp [sorts]⟩
  let next := bmv (V := V) (sorts := sorts) ⟨2, by simp [sorts]⟩
  { locals := bFrameOf sorts
    body := ⟨[observe (fScan (fLCons u front) next)], [observe (fGoal u)], [], [],
      [observe (fReached u)]⟩
    collect := [] }

/-- Rule 3 (`expand u`): when front vertex `u` is neither the goal nor already expanded,
record `(expanded u)` and enqueue `succ u` into pending inspection. -/
def ruleExpand (succ : V → List V) (u : V) : Rule (Terms (bfsSig V)) :=
  let sorts : List BFSSrt := [.nlist, .nlist]
  let front := bmv (V := V) (sorts := sorts) ⟨0, by simp [sorts]⟩
  let next := bmv (V := V) (sorts := sorts) ⟨1, by simp [sorts]⟩
  { locals := bFrameOf sorts
    body := ⟨[observe (fScan (fLCons (fNode u) front) next)], [], [],
      [Check.predicate .none (observe (fGoal (fNode u))),
       Check.predicate .none (observe (fExpanded (fNode u)))],
      [observe (fExpanded (fNode u)),
       observe (fEnqueue (Rigid.includeTerm (bFrameOf sorts).arity (encList (succ u))) front next)]⟩
    collect := [] }

/-- Rule 4 (`enqSkip`): candidate successor `$w` already has `(visited $w)` -> prune it. -/
def ruleEnqSkip : Rule (Terms (bfsSig V)) :=
  let sorts : List BFSSrt := [.node, .nlist, .nlist, .nlist]
  let w := bmv (V := V) (sorts := sorts) ⟨0, by simp [sorts]⟩
  let pend := bmv (V := V) (sorts := sorts) ⟨1, by simp [sorts]⟩
  let front := bmv (V := V) (sorts := sorts) ⟨2, by simp [sorts]⟩
  let next := bmv (V := V) (sorts := sorts) ⟨3, by simp [sorts]⟩
  { locals := bFrameOf sorts
    body := ⟨[observe (fEnqueue (fLCons w pend) front next)], [observe (fVisited w)], [], [],
      [observe (fEnqueue pend front next)]⟩
    collect := [] }

/-- Rule 5 (`enqAdd`): candidate successor `$w` is absent from `visited` -> mark visited and enqueue into `next`. -/
def ruleEnqAdd : Rule (Terms (bfsSig V)) :=
  let sorts : List BFSSrt := [.node, .nlist, .nlist, .nlist]
  let w := bmv (V := V) (sorts := sorts) ⟨0, by simp [sorts]⟩
  let pend := bmv (V := V) (sorts := sorts) ⟨1, by simp [sorts]⟩
  let front := bmv (V := V) (sorts := sorts) ⟨2, by simp [sorts]⟩
  let next := bmv (V := V) (sorts := sorts) ⟨3, by simp [sorts]⟩
  { locals := bFrameOf sorts
    body := ⟨[observe (fEnqueue (fLCons w pend) front next)], [], [],
      [Check.predicate .none (observe (fVisited w))],
      [observe (fVisited w), observe (fEnqueue pend front (fLCons w next))]⟩
    collect := [] }

/-- Rule 6 (`enqDone`): pending successor list exhausted -> resume scanning current frontier. -/
def ruleEnqDone : Rule (Terms (bfsSig V)) :=
  let sorts : List BFSSrt := [.nlist, .nlist]
  let front := bmv (V := V) (sorts := sorts) ⟨0, by simp [sorts]⟩
  let next := bmv (V := V) (sorts := sorts) ⟨1, by simp [sorts]⟩
  { locals := bFrameOf sorts
    body := ⟨[observe (fEnqueue fLNil front next)], [], [], [],
      [observe (fScan front next)]⟩
    collect := [] }

/-- Rule 7 (`nextLayer`): current layer finished with nonempty `next` -> advance to next BFS layer. -/
def ruleNextLayer : Rule (Terms (bfsSig V)) :=
  let sorts : List BFSSrt := [.node, .nlist]
  let w := bmv (V := V) (sorts := sorts) ⟨0, by simp [sorts]⟩
  let rest := bmv (V := V) (sorts := sorts) ⟨1, by simp [sorts]⟩
  { locals := bFrameOf sorts
    body := ⟨[observe (fScan fLNil (fLCons w rest))], [], [], [],
      [observe (fScan (fLCons w rest) fLNil)]⟩
    collect := [] }

/-- Rule 8 (`exhausted`): both current and next layers empty -> emit terminal `(unreachable $t)`. -/
def ruleExhausted : Rule (Terms (bfsSig V)) :=
  let sorts : List BFSSrt := [.node]
  let t := bmv (V := V) (sorts := sorts) ⟨0, by simp [sorts]⟩
  { locals := bFrameOf sorts
    body := ⟨[observe (fScan fLNil fLNil)], [observe (fGoal t)], [], [],
      [observe (fUnreachable t)]⟩
    collect := [] }

/-- Site index type of the compiled visited-set BFS `RuleSyntax.Program`. -/
inductive BFSSite (V : Type) where
  | init | hit | expand (u : V) | enqSkip | enqAdd | enqDone | nextLayer | exhausted

/-- Compiled operational visited-set BFS as a genuine `RuleSyntax.Program`. -/
def compiledBFSProgram (succ : V → List V) : RuleSyntax.Program (Terms (bfsSig V)) where
  Site := BFSSite V
  rule
    | .init => ruleInit
    | .hit => ruleHit
    | .expand u => ruleExpand succ u
    | .enqSkip => ruleEnqSkip
    | .enqAdd => ruleEnqAdd
    | .enqDone => ruleEnqDone
    | .nextLayer => ruleNextLayer
    | .exhausted => ruleExhausted

/-- Grounded initial `RuleSyntax.State` encoding query `(start, target)`. -/
def initBFSState (start target : V) : RuleSyntax.State (Terms (bfsSig V)) Nat :=
  initScopedState (gStart start target) [gStart start target]

theorem carriesBag_initBFSState (start target : V) :
    ScopedCarriesBag (initBFSState start target) (Multiset.ofList [gStart start target]) :=
  carriesBag_initScopedState (gStart start target) [gStart start target]

/-! ### `GuardedWellFormedRule` Verification for All 8 Rules -/

private abbrev gmB {F : Frame (bfsSig V)} {s : BFSSrt} (o : BFSOp V s)
    {args : Args (signature (bfsSig V) F.arity) (bfsArity o) []}
    (h : GuardedMatchableArgs (S := bfsSig V) (F := F) args) :
    GuardedMatchable (S := bfsSig V) (F := F) (bop o args) :=
  GuardedMatchable.op (S := bfsSig V) (F := F) o h

private theorem mkBFSRule_wf {F : Frame (bfsSig V)}
    (takeP : Term (signature (bfsSig V) F.arity) [] .atom)
    (readP : List (Term (signature (bfsSig V) F.arity) [] .atom))
    (absP : List (Term (signature (bfsSig V) F.arity) [] .atom))
    (prodP : List (Term (signature (bfsSig V) F.arity) [] .atom))
    (hReadLen : readP.length ≤ 1)
    (hTakeGM : GuardedMatchable takeP)
    (hReadGM : ∀ p ∈ readP, GuardedMatchable p)
    (hAbsGM : ∀ p ∈ absP, GuardedMatchable p)
    (hCov : ∀ v : F.Names, MentionsMeta v takeP ∨ ∃ p ∈ readP, MentionsMeta v p) :
    GuardedWellFormedRule (S := bfsSig V) BFSSrt.atom
      { locals := F
        body := ⟨[observe takeP], readP.map observe, [],
          absP.map (fun p => Check.predicate .none (observe p)), prodP.map observe⟩
        collect := [] } := by
  have hInfo : ∀ v : F.Names, InfoVar (S := bfsSig V)
      { locals := F
        body := ⟨[observe takeP], readP.map observe, [],
          absP.map (fun p => Check.predicate .none (observe p)), prodP.map observe⟩
        collect := [] } v := by
    intro v
    rcases hCov v with h1 | ⟨p, hp, h2⟩
    · exact .inl ⟨observe takeP, List.mem_append_left _ List.mem_cons_self, h1⟩
    · exact .inl ⟨observe p, List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩), h2⟩
  refine ⟨rfl, by simpa using hReadLen, ?_, ?_, (fun _ h => nomatch h), ?_, ?_,
    (fun v h => absurd (hInfo v) h)⟩
  · intro obs hMem
    obtain rfl := List.mem_singleton.mp hMem
    exact ⟨[], takeP, rfl, hTakeGM⟩
  · intro obs hMem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hMem
    exact ⟨[], p, rfl, hReadGM p hp⟩
  · intro c hMem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hMem
    exact .inr ⟨[], p, rfl, hAbsGM p hp⟩
  · intro obs hMem
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hMem
    exact ⟨[], p, rfl, fun v _ => hInfo v⟩

theorem compiledBFSProgram_wf (succ : V → List V) :
    ∀ r ∈ compiledBFSProgram succ, GuardedWellFormedRule (S := bfsSig V) BFSSrt.atom r := by
  rintro r ⟨site, rfl⟩
  dsimp only [compiledBFSProgram] at site ⊢
  cases site with
  | init =>
      exact mkBFSRule_wf (F := bFrameOf [.node, .node])
        (fStart (bmv ⟨0, by simp⟩) (bmv ⟨1, by simp⟩)) [] []
        [fGoal (bmv ⟨1, by simp⟩), fVisited (bmv ⟨0, by simp⟩),
          fScan (fLCons (bmv ⟨0, by simp⟩) fLNil) fLNil]
        (by simp) (gmB .aStart (.cons (.gen _) (.cons (.gen _) .nil)))
        (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun v => Or.inl (by
          fin_cases v <;>
            simp [MentionsMeta, DelimitedControl.GroundBridge.MentionsMetaArgs,
              mentionsMeta_generator_iff]))
  | hit =>
      exact mkBFSRule_wf (F := bFrameOf [.node, .nlist, .nlist])
        (fScan (fLCons (bmv ⟨0, by simp⟩) (bmv ⟨1, by simp⟩)) (bmv ⟨2, by simp⟩))
        [fGoal (bmv ⟨0, by simp⟩)] [] [fReached (bmv ⟨0, by simp⟩)]
        (by simp)
        (gmB .aScan (.cons (gmB .lCons (.cons (.gen _) (.cons (.gen _) .nil))) (.cons (.gen _) .nil)))
        (fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact gmB .aGoal (.cons (.gen _) .nil))
        (fun _ h => nomatch h)
        (fun v => Or.inl (by
          fin_cases v <;>
            simp [MentionsMeta, DelimitedControl.GroundBridge.MentionsMetaArgs,
              mentionsMeta_generator_iff]))
  | expand u =>
      exact mkBFSRule_wf (F := bFrameOf [.nlist, .nlist])
        (fScan (fLCons (fNode u) (bmv ⟨0, by simp⟩)) (bmv ⟨1, by simp⟩)) []
        [fGoal (fNode u), fExpanded (fNode u)]
        [fExpanded (fNode u),
          fEnqueue (Rigid.includeTerm (bFrameOf [.nlist, .nlist]).arity (encList (succ u)))
            (bmv ⟨0, by simp⟩) (bmv ⟨1, by simp⟩)]
        (by simp)
        (gmB .aScan (.cons (gmB .lCons (.cons (gmB (.nConst u) .nil) (.cons (.gen _) .nil))) (.cons (.gen _) .nil)))
        (fun _ h => nomatch h)
        (fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact gmB .aGoal (.cons (gmB (.nConst u) .nil) .nil)
          · exact gmB .aExpanded (.cons (gmB (.nConst u) .nil) .nil))
        (fun v => Or.inl (by
          fin_cases v <;>
            simp [MentionsMeta, DelimitedControl.GroundBridge.MentionsMetaArgs,
              mentionsMeta_generator_iff]))
  | enqSkip =>
      exact mkBFSRule_wf (F := bFrameOf [.node, .nlist, .nlist, .nlist])
        (fEnqueue (fLCons (bmv ⟨0, by simp⟩) (bmv ⟨1, by simp⟩)) (bmv ⟨2, by simp⟩) (bmv ⟨3, by simp⟩))
        [fVisited (bmv ⟨0, by simp⟩)] [] [fEnqueue (bmv ⟨1, by simp⟩) (bmv ⟨2, by simp⟩) (bmv ⟨3, by simp⟩)]
        (by simp)
        (gmB .aEnqueue (.cons (gmB .lCons (.cons (.gen _) (.cons (.gen _) .nil)))
          (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact gmB .aVisited (.cons (.gen _) .nil))
        (fun _ h => nomatch h)
        (fun v => Or.inl (by
          fin_cases v <;>
            simp [MentionsMeta, DelimitedControl.GroundBridge.MentionsMetaArgs,
              mentionsMeta_generator_iff]))
  | enqAdd =>
      exact mkBFSRule_wf (F := bFrameOf [.node, .nlist, .nlist, .nlist])
        (fEnqueue (fLCons (bmv ⟨0, by simp⟩) (bmv ⟨1, by simp⟩)) (bmv ⟨2, by simp⟩) (bmv ⟨3, by simp⟩))
        [] [fVisited (bmv ⟨0, by simp⟩)]
        [fVisited (bmv ⟨0, by simp⟩),
          fEnqueue (bmv ⟨1, by simp⟩) (bmv ⟨2, by simp⟩) (fLCons (bmv ⟨0, by simp⟩) (bmv ⟨3, by simp⟩))]
        (by simp)
        (gmB .aEnqueue (.cons (gmB .lCons (.cons (.gen _) (.cons (.gen _) .nil)))
          (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun _ h => nomatch h)
        (fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact gmB .aVisited (.cons (.gen _) .nil))
        (fun v => Or.inl (by
          fin_cases v <;>
            simp [MentionsMeta, DelimitedControl.GroundBridge.MentionsMetaArgs,
              mentionsMeta_generator_iff]))
  | enqDone =>
      exact mkBFSRule_wf (F := bFrameOf [.nlist, .nlist])
        (fEnqueue fLNil (bmv ⟨0, by simp⟩) (bmv ⟨1, by simp⟩)) [] []
        [fScan (bmv ⟨0, by simp⟩) (bmv ⟨1, by simp⟩)]
        (by simp)
        (gmB .aEnqueue (.cons (gmB .lNil .nil) (.cons (.gen _) (.cons (.gen _) .nil))))
        (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun v => Or.inl (by
          fin_cases v <;>
            simp [MentionsMeta, DelimitedControl.GroundBridge.MentionsMetaArgs,
              mentionsMeta_generator_iff]))
  | nextLayer =>
      exact mkBFSRule_wf (F := bFrameOf [.node, .nlist])
        (fScan fLNil (fLCons (bmv ⟨0, by simp⟩) (bmv ⟨1, by simp⟩))) [] []
        [fScan (fLCons (bmv ⟨0, by simp⟩) (bmv ⟨1, by simp⟩)) fLNil]
        (by simp)
        (gmB .aScan (.cons (gmB .lNil .nil) (.cons (gmB .lCons (.cons (.gen _) (.cons (.gen _) .nil))) .nil)))
        (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun v => Or.inl (by
          fin_cases v <;>
            simp [MentionsMeta, DelimitedControl.GroundBridge.MentionsMetaArgs,
              mentionsMeta_generator_iff]))
  | exhausted =>
      exact mkBFSRule_wf (F := bFrameOf [.node])
        (fScan fLNil fLNil) [fGoal (bmv ⟨0, by simp⟩)] [] [fUnreachable (bmv ⟨0, by simp⟩)]
        (by simp)
        (gmB .aScan (.cons (gmB .lNil .nil) (.cons (gmB .lNil .nil) .nil)))
        (fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact gmB .aGoal (.cons (.gen _) .nil))
        (fun _ h => nomatch h)
        (fun v => Or.inr ⟨fGoal (bmv ⟨0, by simp⟩), List.mem_cons_self, by
          fin_cases v
          simp [MentionsMeta, DelimitedControl.GroundBridge.MentionsMetaArgs,
            mentionsMeta_generator_iff]⟩)

/-! ### Exact Machine Configuration Bisimulation for `compiledBFSProgram` -/

/-- Control phase of the compiled visited-set BFS multiset machine. -/
inductive BFSControl (V : Type) where
  | start (s : V)
  | scan (front next : List V)
  | enqueue (pend front next : List V)
  | reached
  | unreachable

/-- Structured view of a reachable multiset configuration of `compiledBFSProgram`. -/
structure BFSConfig (V : Type) where
  target : V
  visited : List V
  expanded : List V
  control : BFSControl V

/-- Initial machine configuration for query `(start, target)`. -/
def initCfg (start target : V) : BFSConfig V where
  target := target
  visited := []
  expanded := []
  control := .start start

/-- Background persistent atoms (`goal`, `visited`, `expanded`) of a running `BFSConfig`. -/
def cfgBase (c : BFSConfig V) : Multiset (ScopedAtom (bfsSig V) .atom) :=
  gGoal c.target ::ₘ (Multiset.ofList (c.visited.map gVisited) + Multiset.ofList (c.expanded.map gExpanded))

/-- Exact multiset of `ScopedAtom (bfsSig V) .atom` corresponding to a `BFSConfig`. -/
def cfgBag (c : BFSConfig V) : Multiset (ScopedAtom (bfsSig V) .atom) :=
  match c.control with
  | .start s => Multiset.ofList [gStart s c.target]
  | .scan front next => cfgBase c + Multiset.ofList [gScan front next]
  | .enqueue pend front next => cfgBase c + Multiset.ofList [gEnqueue pend front next]
  | .reached => cfgBase c + Multiset.ofList [gReached c.target]
  | .unreachable => cfgBase c + Multiset.ofList [gUnreachable c.target]

/-- Deterministic single-step operational relation on `BFSConfig` induced by the 8 rules. -/
def cfgStep [DecidableEq V] (succ : V → List V) (c : BFSConfig V) : Option (BFSConfig V) :=
  match c.control with
  | .start s =>
      some { target := c.target, visited := [s], expanded := [], control := .scan [s] [] }
  | .scan (u :: front) next =>
      if u = c.target then some { c with control := .reached }
      else if u ∈ c.expanded then none
      else some { c with expanded := u :: c.expanded, control := .enqueue (succ u) front next }
  | .scan [] (w :: rest) => some { c with control := .scan (w :: rest) [] }
  | .scan [] [] => some { c with control := .unreachable }
  | .enqueue (w :: pend) front next =>
      if w ∈ c.visited then some { c with control := .enqueue pend front next }
      else some { c with visited := w :: c.visited, control := .enqueue pend front (w :: next) }
  | .enqueue [] front next => some { c with control := .scan front next }
  | .reached => none
  | .unreachable => none

private theorem not_mem_map_gVisited (xs : List V) {a : ScopedAtom (bfsSig V) .atom}
    (h : ∀ v, gVisited v ≠ a) : a ∉ Multiset.ofList (xs.map gVisited) := by
  intro hMem
  obtain ⟨v, _, hv⟩ := List.mem_map.mp (Multiset.mem_coe.mp hMem)
  exact h v hv

private theorem not_mem_map_gExpanded (xs : List V) {a : ScopedAtom (bfsSig V) .atom}
    (h : ∀ v, gExpanded v ≠ a) : a ∉ Multiset.ofList (xs.map gExpanded) := by
  intro hMem
  obtain ⟨v, _, hv⟩ := List.mem_map.mp (Multiset.mem_coe.mp hMem)
  exact h v hv

private theorem mem_cfgBase_gGoal_iff {c : BFSConfig V} {u : V} :
    gGoal u ∈ cfgBase c ↔ u = c.target := by
  simp only [cfgBase, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_coe, List.mem_map]
  constructor
  · rintro (h | (⟨_, _, h⟩ | ⟨_, _, h⟩))
    · exact gGoal_injective h
    · cases h
    · cases h
  · rintro rfl; exact .inl rfl

private theorem mem_cfgBase_gVisited_iff {c : BFSConfig V} {w : V} :
    gVisited w ∈ cfgBase c ↔ w ∈ c.visited := by
  simp only [cfgBase, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_coe, List.mem_map]
  constructor
  · rintro (h | (⟨v, hv, h⟩ | ⟨_, _, h⟩))
    · cases h
    · exact gVisited_injective h ▸ hv
    · cases h
  · intro hw; exact .inr (.inl ⟨w, hw, rfl⟩)

private theorem mem_cfgBase_gExpanded_iff {c : BFSConfig V} {u : V} :
    gExpanded u ∈ cfgBase c ↔ u ∈ c.expanded := by
  simp only [cfgBase, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_coe, List.mem_map]
  constructor
  · rintro (h | (⟨_, _, h⟩ | ⟨v, hv, h⟩))
    · cases h
    · cases h
    · exact gExpanded_injective h ▸ hv
  · intro hu; exact .inr (.inr ⟨u, hu, rfl⟩)

private theorem not_mem_cfgBase_ctrl {c : BFSConfig V} {a : ScopedAtom (bfsSig V) .atom}
    (hG : ∀ t, gGoal t ≠ a) (hV : ∀ v, gVisited v ≠ a) (hE : ∀ v, gExpanded v ≠ a) :
    a ∉ cfgBase c := by
  simp only [cfgBase, Multiset.mem_cons, Multiset.mem_add, not_or]
  exact ⟨(hG c.target).symm, not_mem_map_gVisited c.visited hV, not_mem_map_gExpanded c.expanded hE⟩

private theorem mem_cfgBag_gGoal_iff {c : BFSConfig V} {u : V} :
    gGoal u ∈ cfgBag c ↔ (match c.control with | .start _ => False | _ => u = c.target) := by
  cases hc : c.control <;> simp only [cfgBag, hc, Multiset.mem_add, Multiset.mem_coe,
    List.mem_singleton, mem_cfgBase_gGoal_iff]
  · constructor
    · intro h; cases h
    · intro h; exact False.elim h
  all_goals
    constructor
    · rintro (h | h); exact h; cases h
    · exact .inl

private theorem mem_cfgBag_gVisited_iff {c : BFSConfig V} {w : V} :
    gVisited w ∈ cfgBag c ↔ (match c.control with | .start _ => False | _ => w ∈ c.visited) := by
  cases hc : c.control <;> simp only [cfgBag, hc, Multiset.mem_add, Multiset.mem_coe,
    List.mem_singleton, mem_cfgBase_gVisited_iff]
  · constructor
    · intro h; cases h
    · intro h; exact False.elim h
  all_goals
    constructor
    · rintro (h | h); exact h; cases h
    · exact .inl

private theorem mem_cfgBag_gExpanded_iff {c : BFSConfig V} {u : V} :
    gExpanded u ∈ cfgBag c ↔ (match c.control with | .start _ => False | _ => u ∈ c.expanded) := by
  cases hc : c.control <;> simp only [cfgBag, hc, Multiset.mem_add, Multiset.mem_coe,
    List.mem_singleton, mem_cfgBase_gExpanded_iff]
  · constructor
    · intro h; cases h
    · intro h; exact False.elim h
  all_goals
    constructor
    · rintro (h | h); exact h; cases h
    · exact .inl

private theorem mem_cfgBag_gStart_iff {c : BFSConfig V} {s t : V} :
    gStart s t ∈ cfgBag c ↔ c.control = .start s ∧ t = c.target := by
  have hBase := not_mem_cfgBase_ctrl (c := c) (a := gStart s t)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  cases hc : c.control <;> simp only [cfgBag, hc, Multiset.mem_add, Multiset.mem_coe,
    List.mem_singleton, hBase, false_or]
  · constructor
    · intro h; obtain ⟨rfl, rfl⟩ := gStart_inj h; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, rfl⟩; cases h1; rfl
  all_goals
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h

private theorem mem_cfgBag_gScan_iff {c : BFSConfig V} {front next : List V} :
    gScan front next ∈ cfgBag c ↔ c.control = .scan front next := by
  have hBase := not_mem_cfgBase_ctrl (c := c) (a := gScan front next)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  cases hc : c.control <;> simp only [cfgBag, hc, Multiset.mem_add, Multiset.mem_coe,
    List.mem_singleton, hBase, false_or]
  · constructor <;> (intro h; cases h)
  · constructor
    · intro h; obtain ⟨rfl, rfl⟩ := gScan_inj h; rfl
    · intro h; cases h; rfl
  all_goals constructor <;> (intro h; cases h)

private theorem mem_cfgBag_gEnqueue_iff {c : BFSConfig V} {pend front next : List V} :
    gEnqueue pend front next ∈ cfgBag c ↔ c.control = .enqueue pend front next := by
  have hBase := not_mem_cfgBase_ctrl (c := c) (a := gEnqueue pend front next)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  cases hc : c.control <;> simp only [cfgBag, hc, Multiset.mem_add, Multiset.mem_coe,
    List.mem_singleton, hBase, false_or]
  · constructor <;> (intro h; cases h)
  · constructor <;> (intro h; cases h)
  · constructor
    · intro h; obtain ⟨rfl, rfl, rfl⟩ := gEnqueue_inj h; rfl
    · intro h; cases h; rfl
  all_goals constructor <;> (intro h; cases h)

theorem mem_cfgBag_gReached_iff {c : BFSConfig V} {t : V} :
    gReached t ∈ cfgBag c ↔ c.control = .reached ∧ t = c.target := by
  have hBase := not_mem_cfgBase_ctrl (c := c) (a := gReached t)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  cases hc : c.control <;> simp only [cfgBag, hc, Multiset.mem_add, Multiset.mem_coe,
    List.mem_singleton, hBase, false_or]
  · constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h
  · constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h
  · constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h
  · constructor
    · intro h; exact ⟨trivial, gReached_injective h⟩
    · rintro ⟨_, rfl⟩; rfl
  · constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h

theorem mem_cfgBag_gUnreachable_iff {c : BFSConfig V} {t : V} :
    gUnreachable t ∈ cfgBag c ↔ c.control = .unreachable ∧ t = c.target := by
  have hBase := not_mem_cfgBase_ctrl (c := c) (a := gUnreachable t)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  cases hc : c.control <;> simp only [cfgBag, hc, Multiset.mem_add, Multiset.mem_coe,
    List.mem_singleton, hBase, false_or]
  · constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h
  · constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h
  · constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h
  · constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h
  · constructor
    · intro h; exact ⟨trivial, gUnreachable_injective h⟩
    · rintro ⟨_, rfl⟩; rfl

private theorem observe_include_eq_scopedLabel {a : ScopedAtom (bfsSig V) .atom}
    {t : Term (bfsSig V) [] .atom}
    (h : observe (Rigid.includeTerm (ground (bfsSig V)).arity t) = scopedLabel (ground (bfsSig V)) a) :
    a = ⟨[], t⟩ := by
  rcases a with ⟨Γa, ta⟩
  have hΓ : [] = Γa := (Sigma.mk.inj h).1
  subst hΓ
  have hT := Rigid.include_injective (ground (bfsSig V)).arity t ta (observe_injective h)
  subst hT
  rfl

private theorem ground_node_eq (t : Term (signature (bfsSig V) (ground (bfsSig V)).arity) [] .node) :
    ∃ v : V, t = Rigid.includeTerm (ground (bfsSig V)).arity (encNode v) := by
  obtain ⟨v, hv⟩ := exists_encNode (unincludeTerm t)
  exact ⟨v, (includeTerm_unincludeTerm t).symm.trans (congrArg (Rigid.includeTerm _) hv)⟩

private theorem ground_nlist_eq (t : Term (signature (bfsSig V) (ground (bfsSig V)).arity) [] .nlist) :
    ∃ xs : List V, t = Rigid.includeTerm (ground (bfsSig V)).arity (encList xs) := by
  obtain ⟨xs, hxs⟩ := exists_encList (unincludeTerm t)
  exact ⟨xs, (includeTerm_unincludeTerm t).symm.trans (congrArg (Rigid.includeTerm _) hxs)⟩

private theorem multiset_le_add_two {α : Type} [DecidableEq α]
    {a b : α} {M : Multiset α} (ha : a ∈ M) (hb : b ∈ M) (hne : a ≠ b) :
    Multiset.ofList [a] + Multiset.ofList [b] ≤ M := by
  rw [Multiset.le_iff_count]
  intro x
  simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil, beq_iff_eq]
  by_cases hxa : a = x
  · subst hxa
    have hc := Multiset.count_pos.mpr ha
    have hba : b ≠ a := hne.symm
    simp only [↓reduceIte, hba]
    omega
  · by_cases hxb : b = x
    · subst hxb
      have hc := Multiset.count_pos.mpr hb
      simp only [hxa, ↓reduceIte]
      omega
    · simp [hxa, hxb]

private theorem list_eq_nil_of_map_nil {α β : Type} {f : α → β} {l : List α}
    (h : ([] : List β) = l.map f) : l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => cases h

private theorem list_eq_one_of_map {α β : Type} {f : α → β} {b1 : β} {l : List α}
    (h : [b1] = l.map f) : ∃ a1, l = [a1] ∧ b1 = f a1 := by
  cases l with
  | nil => cases h
  | cons a1 rest =>
      cases rest with
      | nil => exact ⟨a1, rfl, (List.cons.inj h).1⟩
      | cons _ _ => cases h

private theorem list_eq_two_of_map {α β : Type} {f : α → β} {b1 b2 : β} {l : List α}
    (h : [b1, b2] = l.map f) : ∃ a1 a2, l = [a1, a2] ∧ b1 = f a1 ∧ b2 = f a2 := by
  cases l with
  | nil => cases h
  | cons a1 r1 =>
      cases r1 with
      | nil => cases h
      | cons a2 r2 =>
          cases r2 with
          | nil => exact ⟨a1, a2, rfl, (List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1⟩
          | cons _ _ => cases h

private theorem list_eq_three_of_map {α β : Type} {f : α → β} {b1 b2 b3 : β} {l : List α}
    (h : [b1, b2, b3] = l.map f) :
    ∃ a1 a2 a3, l = [a1, a2, a3] ∧ b1 = f a1 ∧ b2 = f a2 ∧ b3 = f a3 := by
  cases l with
  | nil => cases h
  | cons a1 r1 =>
      cases r1 with
      | nil => cases h
      | cons a2 r2 =>
          cases r2 with
          | nil => cases h
          | cons a3 r3 =>
              cases r3 with
              | nil =>
                  have h1 := List.cons.inj h
                  have h2 := List.cons.inj h1.2
                  have h3 := List.cons.inj h2.2
                  exact ⟨a1, a2, a3, rfl, h1.1, h2.1, h3.1⟩
              | cons _ _ => cases h

private def assign1 {s0 : BFSSrt} (t0 : Term (bfsSig V) [] s0) :
    Assignment (bFrameOf (V := V) [s0]).arity (ground (bfsSig V)).arity :=
  mkBAssign (F := bFrameOf [s0]) (fun i => match i with
    | ⟨0, _⟩ => t0
    | ⟨_ + 1, h⟩ => nomatch (by simp at h : False))

private def assign2 {s0 s1 : BFSSrt} (t0 : Term (bfsSig V) [] s0) (t1 : Term (bfsSig V) [] s1) :
    Assignment (bFrameOf (V := V) [s0, s1]).arity (ground (bfsSig V)).arity :=
  mkBAssign (F := bFrameOf [s0, s1]) (fun i => match i with
    | ⟨0, _⟩ => t0
    | ⟨1, _⟩ => t1
    | ⟨_ + 2, h⟩ => nomatch (by simp at h : False))

private def assign3 {s0 s1 s2 : BFSSrt}
    (t0 : Term (bfsSig V) [] s0) (t1 : Term (bfsSig V) [] s1) (t2 : Term (bfsSig V) [] s2) :
    Assignment (bFrameOf (V := V) [s0, s1, s2]).arity (ground (bfsSig V)).arity :=
  mkBAssign (F := bFrameOf [s0, s1, s2]) (fun i => match i with
    | ⟨0, _⟩ => t0
    | ⟨1, _⟩ => t1
    | ⟨2, _⟩ => t2
    | ⟨_ + 3, h⟩ => nomatch (by simp at h : False))

private def assign4 {s0 s1 s2 s3 : BFSSrt}
    (t0 : Term (bfsSig V) [] s0) (t1 : Term (bfsSig V) [] s1)
    (t2 : Term (bfsSig V) [] s2) (t3 : Term (bfsSig V) [] s3) :
    Assignment (bFrameOf (V := V) [s0, s1, s2, s3]).arity (ground (bfsSig V)).arity :=
  mkBAssign (F := bFrameOf [s0, s1, s2, s3]) (fun i => match i with
    | ⟨0, _⟩ => t0
    | ⟨1, _⟩ => t1
    | ⟨2, _⟩ => t2
    | ⟨3, _⟩ => t3
    | ⟨_ + 4, h⟩ => nomatch (by simp at h : False))

private theorem eval_obs_eq {ι : Type} {A : ι → MetaArity (bfsSig V)}
    {hG : Assignment A (ground (bfsSig V)).arity}
    {pat : Term (signature (bfsSig V) A) [] .atom}
    {t : Term (bfsSig V) [] .atom} {a : ScopedAtom (bfsSig V) .atom}
    (hEq : instantiateObservation hG (observe pat) = scopedLabel (ground (bfsSig V)) a)
    (hEv : instantiate hG pat = Rigid.includeTerm (ground (bfsSig V)).arity t) :
    a = ⟨[], t⟩ :=
  observe_include_eq_scopedLabel ((congrArg observe hEv).symm.trans hEq)

private theorem obs_eq_of_inst {ι : Type} {A : ι → MetaArity (bfsSig V)}
    {hG : Assignment A (ground (bfsSig V)).arity}
    {pat : Term (signature (bfsSig V) A) [] .atom}
    {t : Term (bfsSig V) [] .atom}
    (hEv : instantiate hG pat = Rigid.includeTerm (ground (bfsSig V)).arity t) :
    instantiateObservation hG (observe pat) = scopedLabel (ground (bfsSig V)) ⟨[], t⟩ :=
  congrArg observe hEv

private theorem cfgBag_init_eq (s t : V) :
    open scoped Classical in
    Multiset.ofList [gStart s t] - Multiset.ofList [gStart s t] +
      Multiset.ofList [gGoal t, gVisited s, gScan [s] []] =
    cfgBag { target := t, visited := [s], expanded := [], control := .scan [s] [] } := by
  classical
  rw [tsub_self, zero_add]
  simp only [cfgBag, cfgBase, List.map_cons, List.map_nil, Multiset.coe_nil, Multiset.add_zero]
  ext x
  simp only [Multiset.count_add, Multiset.count_cons, Multiset.coe_count, List.count_cons,
    List.count_nil, beq_iff_eq, eq_comm (a := x)]
  omega

private theorem cfgBag_add_expanded (c : BFSConfig V) (u : V) (ctrl' : BFSControl V)
    (old new : ScopedAtom (bfsSig V) .atom) :
    open scoped Classical in
    (cfgBase c + Multiset.ofList [old]) - Multiset.ofList [old] +
      Multiset.ofList [gExpanded u, new] =
    cfgBase { c with expanded := u :: c.expanded, control := ctrl' } + Multiset.ofList [new] := by
  classical
  rw [Multiset.add_sub_cancel_right]
  ext x
  simp only [cfgBase, List.map_cons, Multiset.count_add, Multiset.count_cons, Multiset.coe_count,
    List.count_cons, List.count_nil, beq_iff_eq, eq_comm (a := x)]
  omega

private theorem cfgBag_add_visited (c : BFSConfig V) (w : V) (ctrl' : BFSControl V)
    (old new : ScopedAtom (bfsSig V) .atom) :
    open scoped Classical in
    (cfgBase c + Multiset.ofList [old]) - Multiset.ofList [old] +
      Multiset.ofList [gVisited w, new] =
    cfgBase { c with visited := w :: c.visited, control := ctrl' } + Multiset.ofList [new] := by
  classical
  rw [Multiset.add_sub_cancel_right]
  ext x
  simp only [cfgBase, List.map_cons, Multiset.count_add, Multiset.count_cons, Multiset.coe_count,
    List.count_cons, List.count_nil, beq_iff_eq, eq_comm (a := x)]
  omega

/-- **Exact Strong Step Characterization (`guardedStep_cfgBag_iff`)**:
on any machine configuration bag `cfgBag c`, `GuardedMultisetStep` of `compiledBFSProgram succ`
coincides EXACTLY with the deterministic operational step `cfgStep succ c`. -/
theorem guardedStep_cfgBag_iff [DecidableEq V] (succ : V → List V) (c : BFSConfig V)
    (M' : Multiset (ScopedAtom (bfsSig V) .atom)) :
    GuardedMultisetStep (S := bfsSig V) BFSSrt.atom (compiledBFSProgram succ) (cfgBag c) M' ↔
      ∃ c', cfgStep succ c = some c' ∧ M' = cfgBag c' := by
  classical
  constructor
  · rintro ⟨r, ⟨site, rfl⟩, taken, read, made,
      ⟨hG, hTake, hRead, _, hChecks, hProd⟩, hLe, rfl⟩
    dsimp only [compiledBFSProgram] at site hG hTake hRead hChecks hProd
    cases site with
    | init =>
        dsimp only [ruleInit] at hG hTake hRead hProd
        obtain ⟨s, hs⟩ := ground_node_eq (hG ⟨0, by simp⟩)
        obtain ⟨t, ht⟩ := ground_node_eq (hG ⟨1, by simp⟩)
        obtain ⟨tk1, rfl, hTk⟩ := list_eq_one_of_map hTake
        obtain rfl := list_eq_nil_of_map_nil hRead
        obtain ⟨m1, m2, m3, rfl, hm1, hm2, hm3⟩ := list_eq_three_of_map hProd
        have hTkEq : tk1 = gStart s t := by
          refine eval_obs_eq hTk ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hs, ht]; rfl
        have hm1Eq : m1 = gGoal t := by
          refine eval_obs_eq hm1 ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, ht]; rfl
        have hm2Eq : m2 = gVisited s := by
          refine eval_obs_eq hm2 ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hs]; rfl
        have hm3Eq : m3 = gScan [s] [] := by
          refine eval_obs_eq hm3 ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hs]; rfl
        subst hTkEq; subst hm1Eq; subst hm2Eq; subst hm3Eq
        have hIn : gStart s t ∈ cfgBag c := Multiset.mem_of_le hLe (by simp)
        obtain ⟨hCtrl, rfl⟩ := mem_cfgBag_gStart_iff.mp hIn
        refine ⟨{ target := c.target, visited := [s], expanded := [], control := .scan [s] [] },
          by simp [cfgStep, hCtrl], ?_⟩
        simpa [cfgBag, hCtrl] using cfgBag_init_eq s c.target
    | hit =>
        dsimp only [ruleHit] at hG hTake hRead hProd
        obtain ⟨u, hu⟩ := ground_node_eq (hG ⟨0, by simp⟩)
        obtain ⟨fr, hfr⟩ := ground_nlist_eq (hG ⟨1, by simp⟩)
        obtain ⟨nx, hnx⟩ := ground_nlist_eq (hG ⟨2, by simp⟩)
        obtain ⟨tk1, rfl, hTk⟩ := list_eq_one_of_map hTake
        obtain ⟨rd1, rfl, hRd⟩ := list_eq_one_of_map hRead
        obtain ⟨m1, rfl, hm1⟩ := list_eq_one_of_map hProd
        have hTkEq : tk1 = gScan (u :: fr) nx := by
          refine eval_obs_eq hTk ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hu, hfr, hnx]; rfl
        have hRdEq : rd1 = gGoal u := by
          refine eval_obs_eq hRd ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hu]; rfl
        have hm1Eq : m1 = gReached u := by
          refine eval_obs_eq hm1 ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hu]; rfl
        subst hTkEq; subst hRdEq; subst hm1Eq
        have hInScan : gScan (u :: fr) nx ∈ cfgBag c := Multiset.mem_of_le hLe (by simp)
        have hInGoal : gGoal u ∈ cfgBag c := Multiset.mem_of_le hLe (by simp)
        have hCtrl := mem_cfgBag_gScan_iff.mp hInScan
        have huEq : u = c.target := by
          have := mem_cfgBag_gGoal_iff.mp hInGoal; rwa [hCtrl] at this
        subst huEq
        refine ⟨{ c with control := .reached }, by simp [cfgStep, hCtrl], ?_⟩
        simp [cfgBag, cfgBase, hCtrl]
    | expand u =>
        dsimp only [ruleExpand] at hG hTake hRead hChecks hProd
        obtain ⟨fr, hfr⟩ := ground_nlist_eq (hG ⟨0, by simp⟩)
        obtain ⟨nx, hnx⟩ := ground_nlist_eq (hG ⟨1, by simp⟩)
        obtain ⟨tk1, rfl, hTk⟩ := list_eq_one_of_map hTake
        obtain rfl := list_eq_nil_of_map_nil hRead
        obtain ⟨m1, m2, rfl, hm1, hm2⟩ := list_eq_two_of_map hProd
        have hTkEq : tk1 = gScan (u :: fr) nx := by
          refine eval_obs_eq hTk ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hfr, hnx]; rfl
        have hm1Eq : m1 = gExpanded u := by
          refine eval_obs_eq hm1 ?_; rfl
        have hm2Eq : m2 = gEnqueue (succ u) fr nx := by
          refine eval_obs_eq hm2 ?_
          simp only [instantiate, instantiateArgs, instantiate_generator,
            instantiate_includeTerm_bfs, hfr, hnx]; rfl
        subst hTkEq; subst hm1Eq; subst hm2Eq
        have hInScan : gScan (u :: fr) nx ∈ cfgBag c := Multiset.mem_of_le hLe (by simp)
        have hCtrl := mem_cfgBag_gScan_iff.mp hInScan
        have huNeT : u ≠ c.target := by
          intro hEq
          have hInGoal : gGoal u ∈ cfgBag c := mem_cfgBag_gGoal_iff.mpr (by rw [hCtrl]; exact hEq)
          exact hChecks _ List.mem_cons_self hG (fun _ _ => rfl) (gGoal u) hInGoal rfl
        have huNotE : u ∉ c.expanded := by
          intro hExp
          have hInExp : gExpanded u ∈ cfgBag c := mem_cfgBag_gExpanded_iff.mpr (by rw [hCtrl]; exact hExp)
          exact hChecks _ (List.mem_cons_of_mem _ List.mem_cons_self)
            hG (fun _ _ => rfl) (gExpanded u) hInExp rfl
        refine ⟨{ c with expanded := u :: c.expanded, control := .enqueue (succ u) fr nx },
          by simp [cfgStep, hCtrl, huNeT, huNotE], ?_⟩
        simpa [cfgBag, hCtrl] using
          cfgBag_add_expanded c u (.enqueue (succ u) fr nx) (gScan (u :: fr) nx) (gEnqueue (succ u) fr nx)
    | enqSkip =>
        dsimp only [ruleEnqSkip] at hG hTake hRead hProd
        obtain ⟨w, hw⟩ := ground_node_eq (hG ⟨0, by simp⟩)
        obtain ⟨pd, hpd⟩ := ground_nlist_eq (hG ⟨1, by simp⟩)
        obtain ⟨fr, hfr⟩ := ground_nlist_eq (hG ⟨2, by simp⟩)
        obtain ⟨nx, hnx⟩ := ground_nlist_eq (hG ⟨3, by simp⟩)
        obtain ⟨tk1, rfl, hTk⟩ := list_eq_one_of_map hTake
        obtain ⟨rd1, rfl, hRd⟩ := list_eq_one_of_map hRead
        obtain ⟨m1, rfl, hm1⟩ := list_eq_one_of_map hProd
        have hTkEq : tk1 = gEnqueue (w :: pd) fr nx := by
          refine eval_obs_eq hTk ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hw, hpd, hfr, hnx]; rfl
        have hRdEq : rd1 = gVisited w := by
          refine eval_obs_eq hRd ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hw]; rfl
        have hm1Eq : m1 = gEnqueue pd fr nx := by
          refine eval_obs_eq hm1 ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hpd, hfr, hnx]; rfl
        subst hTkEq; subst hRdEq; subst hm1Eq
        have hInEnq : gEnqueue (w :: pd) fr nx ∈ cfgBag c := Multiset.mem_of_le hLe (by simp)
        have hInVis : gVisited w ∈ cfgBag c := Multiset.mem_of_le hLe (by simp)
        have hCtrl := mem_cfgBag_gEnqueue_iff.mp hInEnq
        have hwVis : w ∈ c.visited := by
          have := mem_cfgBag_gVisited_iff.mp hInVis; rwa [hCtrl] at this
        refine ⟨{ c with control := .enqueue pd fr nx }, by simp [cfgStep, hCtrl, hwVis], ?_⟩
        simp [cfgBag, cfgBase, hCtrl]
    | enqAdd =>
        dsimp only [ruleEnqAdd] at hG hTake hRead hChecks hProd
        obtain ⟨w, hw⟩ := ground_node_eq (hG ⟨0, by simp⟩)
        obtain ⟨pd, hpd⟩ := ground_nlist_eq (hG ⟨1, by simp⟩)
        obtain ⟨fr, hfr⟩ := ground_nlist_eq (hG ⟨2, by simp⟩)
        obtain ⟨nx, hnx⟩ := ground_nlist_eq (hG ⟨3, by simp⟩)
        obtain ⟨tk1, rfl, hTk⟩ := list_eq_one_of_map hTake
        obtain rfl := list_eq_nil_of_map_nil hRead
        obtain ⟨m1, m2, rfl, hm1, hm2⟩ := list_eq_two_of_map hProd
        have hTkEq : tk1 = gEnqueue (w :: pd) fr nx := by
          refine eval_obs_eq hTk ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hw, hpd, hfr, hnx]; rfl
        have hm1Eq : m1 = gVisited w := by
          refine eval_obs_eq hm1 ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hw]; rfl
        have hm2Eq : m2 = gEnqueue pd fr (w :: nx) := by
          refine eval_obs_eq hm2 ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hw, hpd, hfr, hnx]; rfl
        subst hTkEq; subst hm1Eq; subst hm2Eq
        have hInEnq : gEnqueue (w :: pd) fr nx ∈ cfgBag c := Multiset.mem_of_le hLe (by simp)
        have hCtrl := mem_cfgBag_gEnqueue_iff.mp hInEnq
        have hwNotVis : w ∉ c.visited := by
          intro hVis
          have hEv : instantiateObservation hG
              (observe (fVisited (F := bFrameOf [.node, .nlist, .nlist, .nlist]) (bmv ⟨0, by simp⟩))) =
              scopedLabel (ground (bfsSig V)) (gVisited w) := by
            refine obs_eq_of_inst ?_
            simp only [instantiate, instantiateArgs, instantiate_generator, hw]; rfl
          exact hChecks _ List.mem_cons_self
            hG (fun _ _ => rfl) (gVisited w) (mem_cfgBag_gVisited_iff.mpr (by rw [hCtrl]; exact hVis)) hEv
        refine ⟨{ c with visited := w :: c.visited, control := .enqueue pd fr (w :: nx) },
          by simp [cfgStep, hCtrl, hwNotVis], ?_⟩
        simpa [cfgBag, hCtrl] using
          cfgBag_add_visited c w (.enqueue pd fr (w :: nx)) (gEnqueue (w :: pd) fr nx) (gEnqueue pd fr (w :: nx))
    | enqDone =>
        dsimp only [ruleEnqDone] at hG hTake hRead hProd
        obtain ⟨fr, hfr⟩ := ground_nlist_eq (hG ⟨0, by simp⟩)
        obtain ⟨nx, hnx⟩ := ground_nlist_eq (hG ⟨1, by simp⟩)
        obtain ⟨tk1, rfl, hTk⟩ := list_eq_one_of_map hTake
        obtain rfl := list_eq_nil_of_map_nil hRead
        obtain ⟨m1, rfl, hm1⟩ := list_eq_one_of_map hProd
        have hTkEq : tk1 = gEnqueue [] fr nx := by
          refine eval_obs_eq hTk ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hfr, hnx]; rfl
        have hm1Eq : m1 = gScan fr nx := by
          refine eval_obs_eq hm1 ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hfr, hnx]; rfl
        subst hTkEq; subst hm1Eq
        have hInEnq : gEnqueue [] fr nx ∈ cfgBag c := Multiset.mem_of_le hLe (by simp)
        have hCtrl := mem_cfgBag_gEnqueue_iff.mp hInEnq
        refine ⟨{ c with control := .scan fr nx }, by simp [cfgStep, hCtrl], ?_⟩
        simp [cfgBag, cfgBase, hCtrl]
    | nextLayer =>
        dsimp only [ruleNextLayer] at hG hTake hRead hProd
        obtain ⟨w, hw⟩ := ground_node_eq (hG ⟨0, by simp⟩)
        obtain ⟨rs, hrs⟩ := ground_nlist_eq (hG ⟨1, by simp⟩)
        obtain ⟨tk1, rfl, hTk⟩ := list_eq_one_of_map hTake
        obtain rfl := list_eq_nil_of_map_nil hRead
        obtain ⟨m1, rfl, hm1⟩ := list_eq_one_of_map hProd
        have hTkEq : tk1 = gScan [] (w :: rs) := by
          refine eval_obs_eq hTk ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hw, hrs]; rfl
        have hm1Eq : m1 = gScan (w :: rs) [] := by
          refine eval_obs_eq hm1 ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, hw, hrs]; rfl
        subst hTkEq; subst hm1Eq
        have hInScan : gScan [] (w :: rs) ∈ cfgBag c := Multiset.mem_of_le hLe (by simp)
        have hCtrl := mem_cfgBag_gScan_iff.mp hInScan
        refine ⟨{ c with control := .scan (w :: rs) [] }, by simp [cfgStep, hCtrl], ?_⟩
        simp [cfgBag, cfgBase, hCtrl]
    | exhausted =>
        dsimp only [ruleExhausted] at hG hTake hRead hProd
        obtain ⟨t, ht⟩ := ground_node_eq (hG ⟨0, by simp⟩)
        obtain ⟨tk1, rfl, hTk⟩ := list_eq_one_of_map hTake
        obtain ⟨rd1, rfl, hRd⟩ := list_eq_one_of_map hRead
        obtain ⟨m1, rfl, hm1⟩ := list_eq_one_of_map hProd
        have hTkEq : tk1 = gScan [] [] := by
          refine eval_obs_eq hTk ?_
          simp only [instantiate, instantiateArgs]; rfl
        have hRdEq : rd1 = gGoal t := by
          refine eval_obs_eq hRd ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, ht]; rfl
        have hm1Eq : m1 = gUnreachable t := by
          refine eval_obs_eq hm1 ?_
          simp only [instantiate, instantiateArgs, instantiate_generator, ht]; rfl
        subst hTkEq; subst hRdEq; subst hm1Eq
        have hInScan : gScan [] [] ∈ cfgBag c := Multiset.mem_of_le hLe (by simp)
        have hInGoal : gGoal t ∈ cfgBag c := Multiset.mem_of_le hLe (by simp)
        have hCtrl := mem_cfgBag_gScan_iff.mp hInScan
        have htEq : t = c.target := by
          have := mem_cfgBag_gGoal_iff.mp hInGoal; rwa [hCtrl] at this
        subst htEq
        refine ⟨{ c with control := .unreachable }, by simp [cfgStep, hCtrl], ?_⟩
        simp [cfgBag, cfgBase, hCtrl]
  · rintro ⟨c', hStep, rfl⟩
    cases hCtrl : c.control with
    | start s =>
        simp only [cfgStep, hCtrl, Option.some.injEq] at hStep; subst hStep
        refine ⟨ruleInit, ⟨.init, rfl⟩, [gStart s c.target], [], [gGoal c.target, gVisited s, gScan [s] []],
          ⟨assign2 (encNode s) (encNode c.target), ?_, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩,
          by simp [cfgBag, hCtrl], by simpa [cfgBag, hCtrl] using (cfgBag_init_eq s c.target).symm⟩
        · dsimp only [ruleInit]
          exact congrArg (fun x => [x]) (obs_eq_of_inst
            (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
        · simp only [ruleInit, List.map_cons, List.map_nil]
          exact congrArg₂ List.cons
            (obs_eq_of_inst (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
            (congrArg₂ List.cons
              (obs_eq_of_inst (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
              (congrArg (fun x => [x])
                (obs_eq_of_inst (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))))
    | scan front next =>
        cases front with
        | cons u fr =>
            by_cases huT : u = c.target
            · subst huT
              simp only [cfgStep, hCtrl, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
              refine ⟨ruleHit, ⟨.hit, rfl⟩, [gScan (c.target :: fr) next], [gGoal c.target], [gReached c.target],
                ⟨assign3 (encNode c.target) (encList fr) (encList next),
                  ?_, ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩,
                multiset_le_add_two (mem_cfgBag_gScan_iff.mpr hCtrl)
                  (mem_cfgBag_gGoal_iff.mpr (by rw [hCtrl])) (fun h => by cases h),
                by simp [cfgBag, cfgBase, hCtrl]⟩
              · dsimp only [ruleHit]
                exact congrArg (fun x => [x]) (obs_eq_of_inst
                  (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
              · dsimp only [ruleHit]
                exact congrArg (fun x => [x]) (obs_eq_of_inst
                  (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
              · dsimp only [ruleHit]
                exact congrArg (fun x => [x]) (obs_eq_of_inst
                  (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
            · by_cases huExp : u ∈ c.expanded
              · simp [cfgStep, hCtrl, huT, huExp] at hStep
              · simp only [cfgStep, hCtrl, huT, huExp, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
                refine ⟨ruleExpand succ u, ⟨.expand u, rfl⟩,
                  [gScan (u :: fr) next], [], [gExpanded u, gEnqueue (succ u) fr next],
                  ⟨assign2 (encList fr) (encList next), ?_, rfl, (fun _ h => nomatch h), ?_, ?_⟩,
                  by simp [Multiset.singleton_le, mem_cfgBag_gScan_iff.mpr hCtrl],
                  by simpa [cfgBag, hCtrl] using
                    (cfgBag_add_expanded c u (.enqueue (succ u) fr next) (gScan (u :: fr) next) (gEnqueue (succ u) fr next)).symm⟩
                · dsimp only [ruleExpand]
                  exact congrArg (fun x => [x]) (obs_eq_of_inst
                    (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
                · intro chk hChk
                  change chk ∈ [Check.predicate .none (observe (fGoal (fNode u))),
                    Check.predicate .none (observe (fExpanded (fNode u)))] at hChk
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hChk
                  rcases hChk with rfl | rfl
                  · intro _ _ m hm hEq
                    obtain rfl : m = gGoal u := observe_include_eq_scopedLabel hEq
                    have := mem_cfgBag_gGoal_iff.mp hm; rw [hCtrl] at this; exact huT this
                  · intro _ _ m hm hEq
                    obtain rfl : m = gExpanded u := observe_include_eq_scopedLabel hEq
                    have := mem_cfgBag_gExpanded_iff.mp hm; rw [hCtrl] at this; exact huExp this
                · simp only [ruleExpand, List.map_cons, List.map_nil]
                  exact congrArg₂ List.cons (obs_eq_of_inst rfl)
                    (congrArg (fun x => [x]) (obs_eq_of_inst (by
                      simp only [instantiate, instantiateArgs, instantiate_generator,
                        instantiate_includeTerm_bfs]; rfl)))
        | nil =>
            cases next with
            | cons w rs =>
                simp only [cfgStep, hCtrl, Option.some.injEq] at hStep; subst hStep
                refine ⟨ruleNextLayer, ⟨.nextLayer, rfl⟩, [gScan [] (w :: rs)], [], [gScan (w :: rs) []],
                  ⟨assign2 (encNode w) (encList rs), ?_, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩,
                  by simp [Multiset.singleton_le, mem_cfgBag_gScan_iff.mpr hCtrl],
                  by simp [cfgBag, cfgBase, hCtrl]⟩
                · dsimp only [ruleNextLayer]
                  exact congrArg (fun x => [x]) (obs_eq_of_inst
                    (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
                · dsimp only [ruleNextLayer]
                  exact congrArg (fun x => [x]) (obs_eq_of_inst
                    (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
            | nil =>
                simp only [cfgStep, hCtrl, Option.some.injEq] at hStep; subst hStep
                refine ⟨ruleExhausted, ⟨.exhausted, rfl⟩, [gScan [] []], [gGoal c.target], [gUnreachable c.target],
                  ⟨assign1 (encNode c.target), ?_, ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩,
                  multiset_le_add_two (mem_cfgBag_gScan_iff.mpr hCtrl)
                    (mem_cfgBag_gGoal_iff.mpr (by rw [hCtrl])) (fun h => by cases h),
                  by simp [cfgBag, cfgBase, hCtrl]⟩
                · exact congrArg (fun x => [x]) (obs_eq_of_inst
                    (by simp only [instantiate, instantiateArgs]; rfl))
                · dsimp only [ruleExhausted]
                  exact congrArg (fun x => [x]) (obs_eq_of_inst
                    (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
                · dsimp only [ruleExhausted]
                  exact congrArg (fun x => [x]) (obs_eq_of_inst
                    (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
    | enqueue pend front next =>
        cases pend with
        | cons w pd =>
            by_cases hwVis : w ∈ c.visited
            · simp only [cfgStep, hCtrl, hwVis, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
              refine ⟨ruleEnqSkip, ⟨.enqSkip, rfl⟩, [gEnqueue (w :: pd) front next], [gVisited w], [gEnqueue pd front next],
                ⟨assign4 (encNode w) (encList pd) (encList front) (encList next),
                  ?_, ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩,
                multiset_le_add_two (mem_cfgBag_gEnqueue_iff.mpr hCtrl)
                  (mem_cfgBag_gVisited_iff.mpr (by rw [hCtrl]; exact hwVis)) (fun h => by cases h),
                by simp [cfgBag, cfgBase, hCtrl]⟩
              · dsimp only [ruleEnqSkip]
                exact congrArg (fun x => [x]) (obs_eq_of_inst
                  (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
              · dsimp only [ruleEnqSkip]
                exact congrArg (fun x => [x]) (obs_eq_of_inst
                  (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
              · dsimp only [ruleEnqSkip]
                exact congrArg (fun x => [x]) (obs_eq_of_inst
                  (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
            · simp only [cfgStep, hCtrl, hwVis, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
              refine ⟨ruleEnqAdd, ⟨.enqAdd, rfl⟩, [gEnqueue (w :: pd) front next], [],
                [gVisited w, gEnqueue pd front (w :: next)],
                ⟨assign4 (encNode w) (encList pd) (encList front) (encList next),
                  ?_, rfl, (fun _ h => nomatch h), ?_, ?_⟩,
                by simp [Multiset.singleton_le, mem_cfgBag_gEnqueue_iff.mpr hCtrl],
                by simpa [cfgBag, hCtrl] using
                  (cfgBag_add_visited c w (.enqueue pd front (w :: next)) (gEnqueue (w :: pd) front next) (gEnqueue pd front (w :: next))).symm⟩
              · dsimp only [ruleEnqAdd]
                exact congrArg (fun x => [x]) (obs_eq_of_inst
                  (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
              · intro chk hChk
                obtain rfl := List.mem_singleton.mp hChk
                intro hExt hAgree m hm hEq
                have hInfo0 : InfoVar (S := bfsSig V) ruleEnqAdd ⟨0, by simp⟩ :=
                  .inl ⟨_, List.mem_append_left _ List.mem_cons_self, by
                    dsimp only [ruleEnqAdd, observe]
                    simp [MentionsMeta, DelimitedControl.GroundBridge.MentionsMetaArgs,
                      mentionsMeta_generator_iff]⟩
                have hExt0 : hExt ⟨0, by simp⟩ =
                    Rigid.includeTerm (ground (bfsSig V)).arity (encNode w) := by
                  simpa [assign4, mkBAssign] using hAgree ⟨0, by simp⟩ hInfo0
                dsimp only [ruleEnqAdd] at hExt hExt0 hEq
                have hEv : instantiateObservation hExt
                    (observe (fVisited (F := bFrameOf [.node, .nlist, .nlist, .nlist]) (bmv ⟨0, by simp⟩))) =
                    observe (Rigid.includeTerm (ground (bfsSig V)).arity (gVisitedTm w)) := by
                  refine obs_eq_of_inst ?_
                  simp only [instantiate, instantiateArgs, instantiate_generator, hExt0]; rfl
                obtain rfl : m = gVisited w := observe_include_eq_scopedLabel (hEv.symm.trans hEq)
                have := mem_cfgBag_gVisited_iff.mp hm; rw [hCtrl] at this; exact hwVis this
              · simp only [ruleEnqAdd, List.map_cons, List.map_nil]
                exact congrArg₂ List.cons
                  (obs_eq_of_inst (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
                  (congrArg (fun x => [x]) (obs_eq_of_inst
                    (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl)))
        | nil =>
            simp only [cfgStep, hCtrl, Option.some.injEq] at hStep; subst hStep
            refine ⟨ruleEnqDone, ⟨.enqDone, rfl⟩, [gEnqueue [] front next], [], [gScan front next],
              ⟨assign2 (encList front) (encList next), ?_, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩,
              by simp [Multiset.singleton_le, mem_cfgBag_gEnqueue_iff.mpr hCtrl],
              by simp [cfgBag, cfgBase, hCtrl]⟩
            · dsimp only [ruleEnqDone]
              exact congrArg (fun x => [x]) (obs_eq_of_inst
                (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
            · dsimp only [ruleEnqDone]
              exact congrArg (fun x => [x]) (obs_eq_of_inst
                (by simp only [instantiate, instantiateArgs, instantiate_generator]; rfl))
    | reached => simp [cfgStep, hCtrl] at hStep
    | unreachable => simp [cfgStep, hCtrl] at hStep

/-- Multi-step operational relation on `BFSConfig`. -/
def CfgStepRel [DecidableEq V] (succ : V → List V) (c c' : BFSConfig V) : Prop :=
  cfgStep succ c = some c'

theorem guardedRuns_cfgBag_iff [DecidableEq V] (succ : V → List V) (c : BFSConfig V)
    (M' : Multiset (ScopedAtom (bfsSig V) .atom)) :
    ReflTransGen (GuardedMultisetStep (S := bfsSig V) BFSSrt.atom (compiledBFSProgram succ)) (cfgBag c) M' ↔
      ∃ c', ReflTransGen (CfgStepRel succ) c c' ∧ M' = cfgBag c' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨c, .refl, rfl⟩
    | tail _ hLast ih =>
        obtain ⟨c1, hRun1, rfl⟩ := ih
        obtain ⟨c2, hStep2, rfl⟩ := (guardedStep_cfgBag_iff succ c1 _).mp hLast
        exact ⟨c2, hRun1.tail hStep2, rfl⟩
  · rintro ⟨c', hRun, rfl⟩
    induction hRun with
    | refl => exact .refl
    | tail _ hLast ih => exact ih.tail ((guardedStep_cfgBag_iff succ _ _).mpr ⟨_, hLast, rfl⟩)

/-! ### Operational Invariants: No Double Expansion, Soundness, Completeness, Termination -/

/-- Safety invariant preserved by every operational `cfgStep` from `initCfg start target`. -/
def CfgSafe {Step : V → V → Prop} (start : V) (c : BFSConfig V) : Prop :=
  c.visited.Nodup ∧
  c.expanded.Nodup ∧
  (∀ x ∈ c.visited, ReflTransGen Step start x) ∧
  (∀ x ∈ c.expanded, x ∈ c.visited) ∧
  match c.control with
  | .start s => s = start ∧ c.visited = [] ∧ c.expanded = []
  | .scan front next => (∀ x ∈ front, x ∈ c.visited) ∧ (∀ x ∈ next, x ∈ c.visited)
  | .enqueue pend front next =>
      (∀ x ∈ pend, ReflTransGen Step start x) ∧
      (∀ x ∈ front, x ∈ c.visited) ∧ (∀ x ∈ next, x ∈ c.visited)
  | .reached => c.target ∈ c.visited
  | .unreachable => True

theorem cfgSafe_init {Step : V → V → Prop} (start target : V) :
    CfgSafe (Step := Step) start (initCfg start target) :=
  ⟨List.nodup_nil, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), rfl, rfl, rfl⟩

theorem cfgSafe_step [DecidableEq V] {Step : V → V → Prop} (succ : V → List V)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) {start : V} {c c' : BFSConfig V}
    (hSafe : CfgSafe (Step := Step) start c) (hStep : CfgStepRel succ c c') :
    CfgSafe (Step := Step) start c' := by
  obtain ⟨hVisNd, hExpNd, hVisReach, hExpSub, hCtrlSafe⟩ := hSafe
  unfold CfgStepRel cfgStep at hStep
  cases hCtrl : c.control with
  | start s =>
      rw [hCtrl] at hStep hCtrlSafe
      obtain ⟨rfl, _, _⟩ := hCtrlSafe
      simp only [Option.some.injEq] at hStep; subst hStep
      refine ⟨List.nodup_singleton s, List.nodup_nil, ?_, (fun _ h => nomatch h),
        ⟨(fun _ hx => hx), (fun _ h => nomatch h)⟩⟩
      intro x hx; rw [List.mem_singleton.mp hx]
  | scan front next =>
      rw [hCtrl] at hStep hCtrlSafe
      cases front with
      | cons u fr =>
          by_cases huT : u = c.target
          · simp only [huT, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
            exact ⟨hVisNd, hExpNd, hVisReach, hExpSub, huT ▸ hCtrlSafe.1 u List.mem_cons_self⟩
          · by_cases huExp : u ∈ c.expanded
            · simp [huT, huExp] at hStep
            · simp only [huT, huExp, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
              have huVis := hCtrlSafe.1 u List.mem_cons_self
              refine ⟨hVisNd, List.nodup_cons.mpr ⟨huExp, hExpNd⟩, hVisReach, ?_, ?_, ?_, hCtrlSafe.2⟩
              · intro x hx; rcases List.mem_cons.mp hx with rfl | hxE; exact huVis; exact hExpSub x hxE
              · intro x hx; exact (hVisReach u huVis).tail ((hSucc u x).mpr hx)
              · intro x hx; exact hCtrlSafe.1 x (List.mem_cons_of_mem u hx)
      | nil =>
          cases next with
          | cons w rs =>
              simp only [Option.some.injEq] at hStep; subst hStep
              exact ⟨hVisNd, hExpNd, hVisReach, hExpSub, hCtrlSafe.2, fun _ h => nomatch h⟩
          | nil =>
              simp only [Option.some.injEq] at hStep; subst hStep
              exact ⟨hVisNd, hExpNd, hVisReach, hExpSub, trivial⟩
  | enqueue pend front next =>
      rw [hCtrl] at hStep hCtrlSafe
      cases pend with
      | cons w pd =>
          by_cases hwVis : w ∈ c.visited
          · simp only [hwVis, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
            exact ⟨hVisNd, hExpNd, hVisReach, hExpSub,
              fun x hx => hCtrlSafe.1 x (List.mem_cons_of_mem w hx), hCtrlSafe.2.1, hCtrlSafe.2.2⟩
          · simp only [hwVis, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
            refine ⟨List.nodup_cons.mpr ⟨hwVis, hVisNd⟩, hExpNd, ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hxV
              · exact hCtrlSafe.1 x List.mem_cons_self
              · exact hVisReach x hxV
            · intro x hx; exact List.mem_cons_of_mem w (hExpSub x hx)
            · intro x hx; exact hCtrlSafe.1 x (List.mem_cons_of_mem w hx)
            · intro x hx; exact List.mem_cons_of_mem w (hCtrlSafe.2.1 x hx)
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hxN
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem w (hCtrlSafe.2.2 x hxN)
      | nil =>
          simp only [Option.some.injEq] at hStep; subst hStep
          exact ⟨hVisNd, hExpNd, hVisReach, hExpSub, hCtrlSafe.2.1, hCtrlSafe.2.2⟩
  | reached => rw [hCtrl] at hStep; cases hStep
  | unreachable => rw [hCtrl] at hStep; cases hStep

theorem cfgSafe_runs [DecidableEq V] {Step : V → V → Prop} (succ : V → List V)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) {start target : V} {c : BFSConfig V}
    (hRun : ReflTransGen (CfgStepRel succ) (initCfg start target) c) :
    CfgSafe (Step := Step) start c := by
  induction hRun with
  | refl => exact cfgSafe_init start target
  | tail _ hLast ih => exact cfgSafe_step succ hSucc ih hLast

/-- Pure helper modeling draining a pending successor list `pend` into `(visited, next)`. -/
def drainEnq [DecidableEq V] : List V → List V → List V → List V × List V
  | vis, [], next => (vis, next)
  | vis, w :: pd, next =>
      if w ∈ vis then drainEnq vis pd next
      else drainEnq (w :: vis) pd (w :: next)

private theorem cfgStep_drainEnq [DecidableEq V] (succ : V → List V)
    (tgt : V) (vis exp pend front next : List V) :
    let res := drainEnq vis pend next
    ReflTransGen (CfgStepRel succ)
      { target := tgt, visited := vis, expanded := exp, control := .enqueue pend front next }
      { target := tgt, visited := res.1, expanded := exp, control := .scan front res.2 } := by
  induction pend generalizing vis next with
  | nil => exact .single (by simp [CfgStepRel, cfgStep, drainEnq])
  | cons w pd ih =>
      by_cases hw : w ∈ vis
      · have h1 : CfgStepRel succ
            { target := tgt, visited := vis, expanded := exp, control := .enqueue (w :: pd) front next }
            { target := tgt, visited := vis, expanded := exp, control := .enqueue pd front next } := by
          simp [CfgStepRel, cfgStep, hw]
        simpa [drainEnq, hw] using ReflTransGen.head h1 (ih vis next)
      · have h1 : CfgStepRel succ
            { target := tgt, visited := vis, expanded := exp, control := .enqueue (w :: pd) front next }
            { target := tgt, visited := w :: vis, expanded := exp, control := .enqueue pd front (w :: next) } := by
          simp [CfgStepRel, cfgStep, hw]
        simpa [drainEnq, hw] using ReflTransGen.head h1 (ih (w :: vis) (w :: next))

private theorem drainEnq_spec [DecidableEq V] (vis pend next : List V)
    (hVisNd : vis.Nodup) (hNextNd : next.Nodup) (hNextSub : ∀ x ∈ next, x ∈ vis) :
    let res := drainEnq vis pend next
    res.1.Nodup ∧ res.2.Nodup ∧
    (∀ x, x ∈ res.1 ↔ x ∈ vis ∨ x ∈ pend) ∧
    (∀ x, x ∈ res.2 ↔ x ∈ next ∨ (x ∈ pend ∧ x ∉ vis)) := by
  induction pend generalizing vis next with
  | nil => exact ⟨hVisNd, hNextNd, fun _ => by simp [drainEnq], fun _ => by simp [drainEnq]⟩
  | cons w pd ih =>
      by_cases hw : w ∈ vis
      · have hIH := ih vis next hVisNd hNextNd hNextSub
        refine ⟨by simpa [drainEnq, hw] using hIH.1, by simpa [drainEnq, hw] using hIH.2.1,
          fun x => ?_, fun x => ?_⟩
        · simp only [drainEnq, hw, ↓reduceIte, hIH.2.2.1, List.mem_cons]
          constructor
          · rintro (h | h); exact .inl h; exact .inr (.inr h)
          · rintro (h | (rfl | h)); exact .inl h; exact .inl hw; exact .inr h
        · simp only [drainEnq, hw, ↓reduceIte, hIH.2.2.2, List.mem_cons]
          constructor
          · rintro (h | ⟨h1, h2⟩); exact .inl h; exact .inr ⟨.inr h1, h2⟩
          · rintro (h | ⟨rfl | h1, h2⟩); exact .inl h; exact absurd hw h2; exact .inr ⟨h1, h2⟩
      · have hwNotNext : w ∉ next := fun h => hw (hNextSub w h)
        have hIH := ih (w :: vis) (w :: next)
          (List.nodup_cons.mpr ⟨hw, hVisNd⟩) (List.nodup_cons.mpr ⟨hwNotNext, hNextNd⟩)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hxN
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem w (hNextSub x hxN))
        refine ⟨by simpa [drainEnq, hw] using hIH.1, by simpa [drainEnq, hw] using hIH.2.1,
          fun x => ?_, fun x => ?_⟩
        · simp only [drainEnq, hw, ↓reduceIte, hIH.2.2.1, List.mem_cons]; tauto
        · simp only [drainEnq, hw, ↓reduceIte, hIH.2.2.2, List.mem_cons, not_or]
          constructor
          · rintro ((rfl | hN) | ⟨hPd, _, hNotV⟩)
            · exact .inr ⟨.inl rfl, hw⟩
            · exact .inl hN
            · exact .inr ⟨.inr hPd, hNotV⟩
          · rintro (hN | ⟨rfl | hPd, hNotV⟩)
            · exact .inl (.inr hN)
            · exact .inl (.inl rfl)
            · by_cases hxw : x = w
              · exact .inl (.inl hxw)
              · exact .inr ⟨hPd, hxw, hNotV⟩

/-- Scanning an entire frontier layer either hits `target` or completes the layer into `.scan [] next'`. -/
private theorem cfgStep_run_layer [DecidableEq V] (succ : V → List V) (tgt : V) (front : List V) :
    ∀ (vis exp next : List V),
      vis.Nodup → exp.Nodup → front.Nodup → next.Nodup →
      (∀ x ∈ front, x ∉ exp) → (∀ x ∈ next, x ∈ vis) →
      (∃ vis' exp',
        ReflTransGen (CfgStepRel succ)
          { target := tgt, visited := vis, expanded := exp, control := .scan front next }
          { target := tgt, visited := vis', expanded := exp', control := .reached } ∧
        tgt ∈ front) ∨
      (tgt ∉ front ∧ ∃ vis' exp' next',
        ReflTransGen (CfgStepRel succ)
          { target := tgt, visited := vis, expanded := exp, control := .scan front next }
          { target := tgt, visited := vis', expanded := exp', control := .scan [] next' } ∧
        vis'.Nodup ∧ exp'.Nodup ∧ next'.Nodup ∧
        (∀ x, x ∈ vis' ↔ x ∈ vis ∨ ∃ u ∈ front, x ∈ succ u) ∧
        (∀ x, x ∈ exp' ↔ x ∈ exp ∨ x ∈ front) ∧
        (∀ x, x ∈ next' ↔ x ∈ next ∨ ((∃ u ∈ front, x ∈ succ u) ∧ x ∉ vis))) := by
  induction front with
  | nil =>
      intro vis exp next hV hE _ hN _ _
      exact .inr ⟨by simp, vis, exp, next, .refl, hV, hE, hN,
        fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
  | cons u fr ih =>
      intro vis exp next hV hE hF hN hDisj hNSub
      by_cases huT : u = tgt
      · subst huT
        exact .inl ⟨vis, exp, .single (by simp [CfgStepRel, cfgStep]), List.mem_cons_self⟩
      · have huNotExp : u ∉ exp := hDisj u List.mem_cons_self
        have hExpStep : CfgStepRel succ
            { target := tgt, visited := vis, expanded := exp, control := .scan (u :: fr) next }
            { target := tgt, visited := vis, expanded := u :: exp, control := .enqueue (succ u) fr next } := by
          simp [CfgStepRel, cfgStep, huT, huNotExp]
        have hDrain := cfgStep_drainEnq succ tgt vis (u :: exp) (succ u) fr next
        have hSpec := drainEnq_spec vis (succ u) next hV hN hNSub
        set res := drainEnq vis (succ u) next
        have hToRest : ReflTransGen (CfgStepRel succ)
            { target := tgt, visited := vis, expanded := exp, control := .scan (u :: fr) next }
            { target := tgt, visited := res.1, expanded := u :: exp, control := .scan fr res.2 } :=
          .head hExpStep hDrain
        have ⟨huNotFr, hFrNd⟩ := List.nodup_cons.mp hF
        have hDisj' : ∀ x ∈ fr, x ∉ u :: exp := by
          intro x hx hIn
          rcases List.mem_cons.mp hIn with rfl | hInE
          · exact huNotFr hx
          · exact hDisj x (List.mem_cons_of_mem u hx) hInE
        have hNSub' : ∀ x ∈ res.2, x ∈ res.1 := by
          intro x hx
          rcases (hSpec.2.2.2 x).mp hx with hxN | ⟨hxS, _⟩
          · exact (hSpec.2.2.1 x).mpr (.inl (hNSub x hxN))
          · exact (hSpec.2.2.1 x).mpr (.inr hxS)
        rcases ih res.1 (u :: exp) res.2 hSpec.1 (List.nodup_cons.mpr ⟨huNotExp, hE⟩)
            hFrNd hSpec.2.1 hDisj' hNSub' with
          ⟨vis', exp', hRun, hTgtFr⟩ |
          ⟨hTgtNotFr, vis', exp', next', hRun, hV', hE', hN', hVMem, hEMem, hNMem⟩
        · exact .inl ⟨vis', exp', hToRest.trans hRun, List.mem_cons_of_mem u hTgtFr⟩
        · refine .inr ⟨fun hIn => (List.mem_cons.mp hIn).elim (fun h => huT h.symm) hTgtNotFr,
            vis', exp', next', hToRest.trans hRun, hV', hE', hN', ?_, ?_, ?_⟩
          · intro x; rw [hVMem, hSpec.2.2.1]
            constructor
            · rintro ((h1 | h2) | ⟨v, hv, hxv⟩)
              · exact .inl h1
              · exact .inr ⟨u, List.mem_cons_self, h2⟩
              · exact .inr ⟨v, List.mem_cons_of_mem u hv, hxv⟩
            · rintro (h1 | ⟨v, hv, hxv⟩)
              · exact .inl (.inl h1)
              · rcases List.mem_cons.mp hv with rfl | hvFr
                · exact .inl (.inr hxv)
                · exact .inr ⟨v, hvFr, hxv⟩
          · intro x; rw [hEMem]; simp only [List.mem_cons]; tauto
          · intro x; rw [hNMem, hSpec.2.2.2, hSpec.2.2.1]
            constructor
            · rintro ((h1 | ⟨h2, h3⟩) | ⟨⟨v, hv, hxv⟩, hNot⟩)
              · exact .inl h1
              · exact .inr ⟨⟨u, List.mem_cons_self, h2⟩, h3⟩
              · rw [not_or] at hNot
                exact .inr ⟨⟨v, List.mem_cons_of_mem u hv, hxv⟩, hNot.1⟩
            · rintro (h1 | ⟨⟨v, hv, hxv⟩, hNotV⟩)
              · exact .inl (.inl h1)
              · rcases List.mem_cons.mp hv with rfl | hvFr
                · exact .inl (.inr ⟨hxv, hNotV⟩)
                · by_cases hxU : x ∈ succ u
                  · exact .inl (.inr ⟨hxU, hNotV⟩)
                  · exact .inr ⟨⟨v, hvFr, hxv⟩, by simp [hNotV, hxU]⟩

/-- Layer-by-layer trichotomy of the compiled visited-BFS machine at depth `k`. -/
theorem cfgStep_layer_trichotomy [DecidableEq V] {Step : V → V → Prop} (succ : V → List V)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) (start target : V) (k : Nat) :
    (∃ vis exp,
      ReflTransGen (CfgStepRel succ) (initCfg start target)
        { target := target, visited := vis, expanded := exp, control := .reached }) ∨
    (¬ ReflTransGen Step start target ∧ ∃ vis exp,
      ReflTransGen (CfgStepRel succ) (initCfg start target)
        { target := target, visited := vis, expanded := exp, control := .unreachable }) ∨
    ((∀ m < k, ¬ ReachesIn Step m start target) ∧ ∃ vis exp front,
      ReflTransGen (CfgStepRel succ) (initCfg start target)
        { target := target, visited := vis, expanded := exp, control := .scan front [] } ∧
      vis.Nodup ∧ exp.Nodup ∧ front.Nodup ∧
      (∀ x, x ∈ vis ↔ ∃ m ≤ k, ReachesIn Step m start x) ∧
      (∀ x, x ∈ exp ↔ ∃ m < k, ReachesIn Step m start x) ∧
      (∀ x, x ∈ front ↔ ReachesIn Step k start x ∧ ∀ m < k, ¬ ReachesIn Step m start x)) := by
  induction k with
  | zero =>
      right; right
      refine ⟨(fun m hm => nomatch hm), [start], [], [start],
        .single (by simp [CfgStepRel, cfgStep, initCfg]),
        List.nodup_singleton start, List.nodup_nil, List.nodup_singleton start, ?_, ?_, ?_⟩
      · intro x; simp only [List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨0, Nat.le_refl 0, .zero _⟩
        · rintro ⟨m, hm, hR⟩; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; cases hR; rfl
      · intro x; simp only [List.not_mem_nil, false_iff, not_exists]; intro m hm; exact nomatch hm
      · intro x; simp only [List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨.zero _, fun m hm => nomatch hm⟩
        · rintro ⟨hR, _⟩; cases hR; rfl
  | succ k ih =>
      rcases ih with hReach | hUnreach | ⟨hNotLt, vis, exp, front, hRun, hVNd, hENd, hFNd, hVMem, hEMem, hFMem⟩
      · exact .inl hReach
      · exact .inr (.inl hUnreach)
      · have hDisj : ∀ x ∈ front, x ∉ exp := by
          intro x hx hInE
          obtain ⟨_, hMin⟩ := (hFMem x).mp hx
          obtain ⟨m, hm, hRm⟩ := (hEMem x).mp hInE
          exact hMin m hm hRm
        rcases cfgStep_run_layer succ target front vis exp [] hVNd hENd hFNd List.nodup_nil hDisj (fun _ h => nomatch h) with
          ⟨vis', exp', hLayerRun, _⟩ |
          ⟨hTgtNotFr, vis', exp', next', hLayerRun, hV'Nd, hE'Nd, hN'Nd, hV'Mem, hE'Mem, hN'Mem⟩
        · exact .inl ⟨vis', exp', hRun.trans hLayerRun⟩
        · have hNotLeK : ∀ m < k + 1, ¬ ReachesIn Step m start target := by
            intro m hm hRm
            by_cases hlt : m < k
            · exact hNotLt m hlt hRm
            · have hmEq : m = k := by omega
              subst hmEq
              exact hTgtNotFr ((hFMem target).mpr ⟨hRm, hNotLt⟩)
          have hE'Exact : ∀ x, x ∈ exp' ↔ ∃ m < k + 1, ReachesIn Step m start x := by
            intro x; rw [hE'Mem, hEMem, hFMem]
            constructor
            · rintro (⟨m, hm, hRm⟩ | ⟨hRk, _⟩)
              · exact ⟨m, Nat.lt_succ_of_lt hm, hRm⟩
              · exact ⟨k, Nat.lt_succ_self k, hRk⟩
            · rintro ⟨m, hm, hRm⟩
              by_cases hEarly : ∃ m' < k, ReachesIn Step m' start x
              · exact .inl hEarly
              · have hmEq : m = k := by by_contra hNe; exact hEarly ⟨m, by omega, hRm⟩
                subst hmEq; exact .inr ⟨hRm, fun m' hm' hRm' => hEarly ⟨m', hm', hRm'⟩⟩
          have hN'Exact : ∀ x, x ∈ next' ↔
              ReachesIn Step (k + 1) start x ∧ ∀ m < k + 1, ¬ ReachesIn Step m start x := by
            intro x; rw [hN'Mem]; simp only [List.not_mem_nil, false_or]
            constructor
            · rintro ⟨⟨u, huFr, hxu⟩, hxNotV⟩
              have hu := (hFMem u).mp huFr
              refine ⟨.succ hu.1 ((hSucc u x).mpr hxu), fun m hm hRm => ?_⟩
              exact hxNotV ((hVMem x).mpr ⟨m, Nat.lt_succ_iff.mp hm, hRm⟩)
            · rintro ⟨hRk1, hMin⟩
              cases hRk1 with
              | @succ _ _ u _ hRku hStep =>
                  have huNotEarlier : ∀ m < k, ¬ ReachesIn Step m start u := fun m hm hRmu =>
                    hMin (m + 1) (Nat.succ_lt_succ hm) (.succ hRmu hStep)
                  refine ⟨⟨u, (hFMem u).mpr ⟨hRku, huNotEarlier⟩, (hSucc u x).mp hStep⟩, ?_⟩
                  intro hxV
                  obtain ⟨m, hm, hRm⟩ := (hVMem x).mp hxV
                  exact hMin m (Nat.lt_succ_of_le hm) hRm
          have hV'Exact : ∀ x, x ∈ vis' ↔ ∃ m ≤ k + 1, ReachesIn Step m start x := by
            intro x; rw [hV'Mem, hVMem]
            constructor
            · rintro (⟨m, hm, hRm⟩ | ⟨u, huFr, hxu⟩)
              · exact ⟨m, Nat.le_succ_of_le hm, hRm⟩
              · exact ⟨k + 1, Nat.le_refl _, .succ ((hFMem u).mp huFr).1 ((hSucc u x).mpr hxu)⟩
            · rintro ⟨m, hm, hRm⟩
              by_cases hEarly : ∃ m' ≤ k, ReachesIn Step m' start x
              · exact .inl hEarly
              · have hmEq : m = k + 1 := by by_contra hNe; exact hEarly ⟨m, by omega, hRm⟩
                subst hmEq
                cases hRm with
                | @succ _ _ u _ hRku hStep =>
                    have huNotEarlier : ∀ m' < k, ¬ ReachesIn Step m' start u := fun m' hm' hRmu =>
                      hEarly ⟨m' + 1, Nat.succ_le_of_lt hm', .succ hRmu hStep⟩
                    exact .inr ⟨u, (hFMem u).mpr ⟨hRku, huNotEarlier⟩, (hSucc u x).mp hStep⟩
          cases hNextEq : next' with
          | nil =>
              have hExh : CfgStepRel succ
                  { target := target, visited := vis', expanded := exp', control := .scan [] [] }
                  { target := target, visited := vis', expanded := exp', control := .unreachable } := by
                simp [CfgStepRel, cfgStep]
              have hNotReach : ¬ ReflTransGen Step start target := by
                intro hRT
                have hClosed : ∀ u v, (∃ m ≤ k, ReachesIn Step m start u) → Step u v →
                    ∃ m ≤ k, ReachesIn Step m start v := by
                  intro u v ⟨m, hm, hRmu⟩ huv
                  by_cases hlt : m < k
                  · exact ⟨m + 1, Nat.succ_le_of_lt hlt, .succ hRmu huv⟩
                  · have hmEq : m = k := by omega
                    subst hmEq
                    by_contra hNotV
                    have hvNext : v ∈ next' := (hN'Exact v).mpr ⟨.succ hRmu huv, fun m' hm' hRm' =>
                      hNotV ⟨m', Nat.lt_succ_iff.mp hm', hRm'⟩⟩
                    rw [hNextEq] at hvNext
                    exact nomatch hvNext
                have hAllIn : ∀ t, ReflTransGen Step start t → ∃ m ≤ k, ReachesIn Step m start t := by
                  intro t ht
                  induction ht with
                  | refl => exact ⟨0, Nat.zero_le k, .zero _⟩
                  | tail _ hSt ih' => exact hClosed _ _ ih' hSt
                obtain ⟨m, hm, hRm⟩ := hAllIn target hRT
                exact hNotLeK m (Nat.lt_succ_of_le hm) hRm
              rw [hNextEq] at hLayerRun
              exact .inr (.inl ⟨hNotReach, vis', exp', (hRun.trans hLayerRun).tail hExh⟩)
          | cons w rs =>
              have hAdv : CfgStepRel succ
                  { target := target, visited := vis', expanded := exp', control := .scan [] (w :: rs) }
                  { target := target, visited := vis', expanded := exp', control := .scan (w :: rs) [] } := by
                simp [CfgStepRel, cfgStep]
              rw [hNextEq] at hLayerRun hN'Nd hN'Exact
              exact .inr (.inr ⟨hNotLeK, vis', exp', w :: rs, (hRun.trans hLayerRun).tail hAdv,
                hV'Nd, hE'Nd, hN'Nd, hV'Exact, hE'Exact, hN'Exact⟩)

/-! ### Top-Level Operational Theorems Directly on Real `RuleSyntax.Transition` -/

/-- The compiled `RuleSyntax.Transition` machine reaches a terminal state carrying `(reached target)`. -/
def CompiledReachesTarget (succ : V → List V) (start target : V) : Prop :=
  ∃ w M,
    ReflTransGen (RuleSyntax.Transition (contextual (bfsSig V)) Nat (declarations (bfsSig V))
      (compiledBFSProgram succ)) (initBFSState start target) w ∧
    ScopedCarriesBag w M ∧
    gReached target ∈ M ∧
    (∀ w', ¬ RuleSyntax.Transition (contextual (bfsSig V)) Nat (declarations (bfsSig V))
      (compiledBFSProgram succ) w w')

/-- The compiled `RuleSyntax.Transition` machine halts cleanly at a terminal state carrying `(unreachable target)`. -/
def CompiledHaltsUnreachable (succ : V → List V) (start target : V) : Prop :=
  ∃ w M,
    ReflTransGen (RuleSyntax.Transition (contextual (bfsSig V)) Nat (declarations (bfsSig V))
      (compiledBFSProgram succ)) (initBFSState start target) w ∧
    ScopedCarriesBag w M ∧
    gUnreachable target ∈ M ∧
    (∀ w', ¬ RuleSyntax.Transition (contextual (bfsSig V)) Nat (declarations (bfsSig V))
      (compiledBFSProgram succ) w w')

/-- **Strict Operational Visited & No-Double-Expansion Invariant (`compiled_visited_bfs_no_double_expand`)**:
Along EVERY `RuleSyntax.Transition` run from `initBFSState start target`:
1. every reachable state carries a valid `cfgBag c` with `c.visited.Nodup` and `c.expanded.Nodup`
   (every `aVisited v` and `aExpanded v` atom has multiplicity `≤ 1` in the store);
2. every single `RuleSyntax.Transition` step strictly enforces the visited-list invariant:
   no vertex `u` is ever expanded twice along any run. -/
theorem compiled_visited_bfs_no_double_expand [DecidableEq V] {Step : V → V → Prop}
    (succ : V → List V) (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) (start target : V)
    {w : RuleSyntax.State (Terms (bfsSig V)) Nat}
    (hRun : ReflTransGen (RuleSyntax.Transition (contextual (bfsSig V)) Nat (declarations (bfsSig V))
      (compiledBFSProgram succ)) (initBFSState start target) w) :
    open scoped Classical in
    ∃ c : BFSConfig V,
      ScopedCarriesBag w (cfgBag c) ∧
      c.visited.Nodup ∧
      c.expanded.Nodup ∧
      (∀ v, (cfgBag c).count (gVisited v) ≤ 1) ∧
      (∀ v, (cfgBag c).count (gExpanded v) ≤ 1) ∧
      (∀ w', RuleSyntax.Transition (contextual (bfsSig V)) Nat (declarations (bfsSig V))
        (compiledBFSProgram succ) w w' →
        ∃ c', ScopedCarriesBag w' (cfgBag c') ∧
          ∀ u ∈ c.expanded, u ∈ c'.expanded ∧ c'.expanded.count u = 1) := by
  classical
  have hInitCarry : ScopedCarriesBag (initBFSState start target) (cfgBag (initCfg start target)) :=
    carriesBag_initBFSState start target
  obtain ⟨M, hMRun, hCarry⟩ :=
    guarded_bisim_runs_backward (compiledBFSProgram_wf succ) hInitCarry hRun
  obtain ⟨c, hCfgRun, rfl⟩ := (guardedRuns_cfgBag_iff succ (initCfg start target) M).mp hMRun
  have hSafe := cfgSafe_runs succ hSucc hCfgRun
  have hCountVis : ∀ (d : BFSConfig V), d.visited.Nodup → ∀ v, (cfgBag d).count (gVisited v) ≤ 1 := by
    intro d hNd v
    have hCountList : (Multiset.ofList (d.visited.map gVisited)).count (gVisited v) ≤ 1 := by
      rw [Multiset.coe_count]
      exact List.nodup_iff_count_le_one.mp (hNd.map gVisited_injective) (gVisited v)
    have hZero : ∀ (a : ScopedAtom (bfsSig V) .atom), (gVisited v ≠ a) →
        (Multiset.ofList [a]).count (gVisited v) = 0 := fun a hne =>
      Multiset.count_eq_zero.mpr (fun hMem => hne (List.mem_singleton.mp (Multiset.mem_coe.mp hMem)))
    cases hCtrl : d.control <;> simp only [cfgBag, cfgBase, hCtrl]
    · rw [hZero _ (fun h => by cases h)]; exact Nat.zero_le 1
    all_goals
      have hNeG : gGoal d.target ≠ gVisited v := fun h => by cases h
      rw [Multiset.count_add, Multiset.count_cons, ite_eq_right_iff.mpr (fun h => absurd h.symm hNeG),
        Multiset.count_add,
        Multiset.count_eq_zero.mpr (not_mem_map_gExpanded _ (fun _ h => by cases h)),
        hZero _ (fun h => by cases h)]
      omega
  have hCountExp : ∀ (d : BFSConfig V), d.expanded.Nodup → ∀ v, (cfgBag d).count (gExpanded v) ≤ 1 := by
    intro d hNd v
    have hCountList : (Multiset.ofList (d.expanded.map gExpanded)).count (gExpanded v) ≤ 1 := by
      rw [Multiset.coe_count]
      exact List.nodup_iff_count_le_one.mp (hNd.map gExpanded_injective) (gExpanded v)
    have hZero : ∀ (a : ScopedAtom (bfsSig V) .atom), (gExpanded v ≠ a) →
        (Multiset.ofList [a]).count (gExpanded v) = 0 := fun a hne =>
      Multiset.count_eq_zero.mpr (fun hMem => hne (List.mem_singleton.mp (Multiset.mem_coe.mp hMem)))
    cases hCtrl : d.control <;> simp only [cfgBag, cfgBase, hCtrl]
    · rw [hZero _ (fun h => by cases h)]; exact Nat.zero_le 1
    all_goals
      have hNeG : gGoal d.target ≠ gExpanded v := fun h => by cases h
      rw [Multiset.count_add, Multiset.count_cons, ite_eq_right_iff.mpr (fun h => absurd h.symm hNeG),
        Multiset.count_add,
        Multiset.count_eq_zero.mpr (not_mem_map_gVisited _ (fun _ h => by cases h)),
        hZero _ (fun h => by cases h)]
      omega
  refine ⟨c, hCarry, hSafe.1, hSafe.2.1, hCountVis c hSafe.1, hCountExp c hSafe.2.1, ?_⟩
  intro w' hStep
  obtain ⟨M', hMStep, hCarry'⟩ := guarded_bisim_backward (compiledBFSProgram_wf succ) hCarry hStep
  obtain ⟨c', hCStep, rfl⟩ := (guardedStep_cfgBag_iff succ c M').mp hMStep
  have hSafe' := cfgSafe_step succ hSucc hSafe hCStep
  refine ⟨c', hCarry', fun u hu => ?_⟩
  have huIn : u ∈ c'.expanded := by
    unfold cfgStep at hCStep
    cases hCtrl : c.control with
    | start _ => dsimp only [CfgSafe] at hSafe; rw [hCtrl] at hSafe; rw [hSafe.2.2.2.2.2.2] at hu; exact nomatch hu
    | scan fr nx =>
        rw [hCtrl] at hCStep
        cases fr with
        | nil => cases nx <;> (simp only [Option.some.injEq] at hCStep; subst hCStep; exact hu)
        | cons x xs =>
            by_cases hxT : x = c.target
            · simp only [hxT, ↓reduceIte, Option.some.injEq] at hCStep; subst hCStep; exact hu
            · by_cases hxE : x ∈ c.expanded
              · simp [hxT, hxE] at hCStep
              · simp only [hxT, hxE, ↓reduceIte, Option.some.injEq] at hCStep
                subst hCStep; exact List.mem_cons_of_mem x hu
    | enqueue pd fr nx =>
        rw [hCtrl] at hCStep
        cases pd with
        | nil => simp only [Option.some.injEq] at hCStep; subst hCStep; exact hu
        | cons x xs =>
            by_cases hxV : x ∈ c.visited <;>
              (simp only [hxV, ↓reduceIte, Option.some.injEq] at hCStep; subst hCStep; exact hu)
    | reached => rw [hCtrl] at hCStep; cases hCStep
    | unreachable => rw [hCtrl] at hCStep; cases hCStep
  have hLe := List.nodup_iff_count_le_one.mp hSafe'.2.1 u
  have hPos := List.count_pos_iff.mpr huIn
  exact ⟨huIn, by omega⟩

/-- **Operational Soundness & Completeness (`compiled_visited_bfs_adequate`)**:
Starting from `initBFSState start target`, the compiled `RuleSyntax.Transition` program
reaches a terminal `(reached target)` state **if and only if** `ReflTransGen Step start target`
(equivalently `Nonempty (SimplePath Step start target)`). -/
theorem compiled_visited_bfs_adequate [DecidableEq V] {Step : V → V → Prop}
    (succ : V → List V) (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) (start target : V) :
    (CompiledReachesTarget succ start target ↔ ReflTransGen Step start target) ∧
    (CompiledReachesTarget succ start target ↔ Nonempty (SimplePath Step start target)) := by
  have hMain : CompiledReachesTarget succ start target ↔ ReflTransGen Step start target := by
    constructor
    · rintro ⟨w, M, hRun, hCarry, hReached, _⟩
      obtain ⟨M1, hMRun, hCarry1⟩ :=
        guarded_bisim_runs_backward (compiledBFSProgram_wf succ)
          (carriesBag_initBFSState start target) hRun
      have hEqM : M = M1 := by
        obtain ⟨⟨b, σ, hSol⟩, t1, ht1, rfl⟩ := hCarry
        obtain ⟨_, t2, ht2, rfl⟩ := hCarry1
        apply Multiset.map_congr rfl
        intro o ho
        exact scopedLabel_injective b ((ht1 o ho b σ hSol).symm.trans (ht2 o ho b σ hSol))
      subst hEqM
      obtain ⟨c, hCfgRun, rfl⟩ := (guardedRuns_cfgBag_iff succ (initCfg start target) M).mp hMRun
      have hSafe := cfgSafe_runs succ hSucc hCfgRun
      obtain ⟨hCtrl, hTgtEq⟩ := mem_cfgBag_gReached_iff.mp hReached
      dsimp only [CfgSafe] at hSafe
      rw [hCtrl, ← hTgtEq] at hSafe
      exact hSafe.2.2.1 target hSafe.2.2.2.2
    · intro hRT
      obtain ⟨k, hk⟩ := reflTransGen_iff_exists_reachesIn.mp hRT
      rcases cfgStep_layer_trichotomy succ hSucc start target (k + 1) with
        ⟨vis, exp, hCfgRun⟩ | ⟨hNotRT, _⟩ | ⟨hNotLt, _⟩
      · have hMRun := (guardedRuns_cfgBag_iff succ (initCfg start target) _).mpr ⟨_, hCfgRun, rfl⟩
        obtain ⟨w, hRun, hCarry⟩ :=
          guarded_bisim_runs_forward (compiledBFSProgram_wf succ)
            (carriesBag_initBFSState start target) hMRun
        have hTerm : ∀ w', ¬ RuleSyntax.Transition (contextual (bfsSig V)) Nat
            (declarations (bfsSig V)) (compiledBFSProgram succ) w w' := by
          rw [guarded_terminal_iff (compiledBFSProgram_wf succ) hCarry]
          intro M' hStep
          obtain ⟨_, hCStep, _⟩ := (guardedStep_cfgBag_iff succ _ M').mp hStep
          simp [cfgStep] at hCStep
        exact ⟨w, _, hRun, hCarry, mem_cfgBag_gReached_iff.mpr ⟨rfl, rfl⟩, hTerm⟩
      · exact absurd hRT hNotRT
      · exact absurd hk (hNotLt k (Nat.lt_succ_self k))
  exact ⟨hMain, hMain.trans simplePath_iff_reflTransGen.symm⟩

/-- **Operational Finite-Component Termination (`compiled_visited_bfs_terminates_on_finite_component`)**:
If every state reachable from `start` lies in a finite list `U`, then on real `RuleSyntax.Transition`
the compiled visited-BFS machine ALWAYS halts cleanly at a terminal state (`reached` or `unreachable`). -/
theorem compiled_visited_bfs_terminates_on_finite_component [DecidableEq V] {Step : V → V → Prop}
    (succ : V → List V) (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) {start : V} (target : V)
    (U : List V) (hBound : ∀ t, ReflTransGen Step start t → t ∈ U) :
    (ReflTransGen Step start target → CompiledReachesTarget succ start target) ∧
    (¬ ReflTransGen Step start target → CompiledHaltsUnreachable succ start target) := by
  refine ⟨fun hRT => (compiled_visited_bfs_adequate succ hSucc start target).1.mpr hRT, fun hNotRT => ?_⟩
  rcases cfgStep_layer_trichotomy succ hSucc start target (U.length + 1) with
    ⟨vis, exp, hCfgRun⟩ | ⟨_, vis, exp, hCfgRun⟩ | ⟨_, vis, exp, front, hCfgRun, _, _, _, _, _, hFMem⟩
  · have hSafe := cfgSafe_runs succ hSucc hCfgRun
    exact absurd (hSafe.2.2.1 target hSafe.2.2.2.2) hNotRT
  · have hMRun := (guardedRuns_cfgBag_iff succ (initCfg start target) _).mpr ⟨_, hCfgRun, rfl⟩
    obtain ⟨w, hRun, hCarry⟩ :=
      guarded_bisim_runs_forward (compiledBFSProgram_wf succ)
        (carriesBag_initBFSState start target) hMRun
    have hTerm : ∀ w', ¬ RuleSyntax.Transition (contextual (bfsSig V)) Nat
        (declarations (bfsSig V)) (compiledBFSProgram succ) w w' := by
      rw [guarded_terminal_iff (compiledBFSProgram_wf succ) hCarry]
      intro M' hStep
      obtain ⟨_, hCStep, _⟩ := (guardedStep_cfgBag_iff succ _ M').mp hStep
      simp [cfgStep] at hCStep
    exact ⟨w, _, hRun, hCarry, mem_cfgBag_gUnreachable_iff.mpr ⟨rfl, rfl⟩, hTerm⟩
  · have hTermBFS := (bfs_terminates_on_finite_component succ hSucc U hBound).1
    have hNextEmpty : (bfsRun succ (U.length + 1) (bfsInit start)).frontier = [] := by
      rw [bfsRun_frontier_nil succ hTermBFS (U.length + 1) (Nat.le_succ _)]
      exact hTermBFS
    have hFrontNil : front = [] := by
      cases hEq : front with
      | nil => rfl
      | cons x xs =>
          have hx := (hFMem x).mp (hEq ▸ List.mem_cons_self)
          have hxInBFS := ((bfs_layer_invariant succ hSucc start (U.length + 1)).2.1 x).mpr hx
          rw [hNextEmpty] at hxInBFS
          exact nomatch hxInBFS
    subst hFrontNil
    have hExh : CfgStepRel succ
        { target := target, visited := vis, expanded := exp, control := .scan [] [] }
        { target := target, visited := vis, expanded := exp, control := .unreachable } := by
      simp [CfgStepRel, cfgStep]
    have hMRun := (guardedRuns_cfgBag_iff succ (initCfg start target) _).mpr ⟨_, hCfgRun.tail hExh, rfl⟩
    obtain ⟨w, hRun, hCarry⟩ :=
      guarded_bisim_runs_forward (compiledBFSProgram_wf succ)
        (carriesBag_initBFSState start target) hMRun
    have hTerm : ∀ w', ¬ RuleSyntax.Transition (contextual (bfsSig V)) Nat
        (declarations (bfsSig V)) (compiledBFSProgram succ) w w' := by
      rw [guarded_terminal_iff (compiledBFSProgram_wf succ) hCarry]
      intro M' hStep
      obtain ⟨_, hCStep, _⟩ := (guardedStep_cfgBag_iff succ _ M').mp hStep
      simp [cfgStep] at hCStep
    exact ⟨w, _, hRun, hCarry, mem_cfgBag_gUnreachable_iff.mpr ⟨rfl, rfl⟩, hTerm⟩

end Encoding

/-! ### Operational Cycle Termination on Concrete Cyclic Graph (`a → b → a`, `a → c`, unreachable `d`) -/

/-- Concrete 4-vertex cyclic graph `a → b, b → a, a → c` with unreachable `d`. -/
inductive Cycle4 where
  | a | b | c | d
deriving DecidableEq

/-- Successor list for `Cycle4` with the cycle edge `a → b` listed BEFORE `a → c`. -/
def cycle4Succ : Cycle4 → List Cycle4
  | .a => [.b, .c]
  | .b => [.a]
  | .c => []
  | .d => []

def cycle4Step (x y : Cycle4) : Prop := y ∈ cycle4Succ x

/-- **Operational Cycle Termination (`compiled_visited_bfs_halts_on_cycle`)**:
On the cyclic graph `a → b → a`, `a → c` (where unpruned search loops forever), the compiled
visited-BFS `RuleSyntax.Transition` machine reaches terminal `(reached c)` cleanly AND halts
cleanly at terminal `(unreachable d)` on unreachable `d` without looping! -/
theorem compiled_visited_bfs_halts_on_cycle :
    CompiledReachesTarget cycle4Succ .a .c ∧
    CompiledHaltsUnreachable cycle4Succ .a .d ∧
    ¬ CompiledReachesTarget cycle4Succ .a .d := by
  have hBound : ∀ t, ReflTransGen cycle4Step .a t → t ∈ ([.a, .b, .c] : List Cycle4) := by
    intro t hRT
    induction hRT with
    | refl => simp
    | tail _ hStep ih =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ih
        rcases ih with rfl | rfl | rfl
        · simp only [cycle4Step, cycle4Succ, List.mem_cons, List.not_mem_nil, or_false] at hStep
          rcases hStep with rfl | rfl <;> simp
        · simp only [cycle4Step, cycle4Succ, List.mem_singleton] at hStep
          subst hStep; simp
        · simp [cycle4Step, cycle4Succ] at hStep
  have hReachC : ReflTransGen cycle4Step .a .c := .single (by simp [cycle4Step, cycle4Succ])
  have hNotD : ¬ ReflTransGen cycle4Step .a .d := fun h => by
    have := hBound .d h; simp at this
  have hTermC := compiled_visited_bfs_terminates_on_finite_component (Step := cycle4Step)
    cycle4Succ (fun _ _ => Iff.rfl) .c [.a, .b, .c] hBound
  have hTermD := compiled_visited_bfs_terminates_on_finite_component (Step := cycle4Step)
    cycle4Succ (fun _ _ => Iff.rfl) .d [.a, .b, .c] hBound
  have hAdD := (compiled_visited_bfs_adequate (Step := cycle4Step)
    cycle4Succ (fun _ _ => Iff.rfl) .a .d).1
  exact ⟨hTermC.1 hReachC, hTermD.2 hNotD, fun h => hNotD (hAdD.mp h)⟩

end CompiledVisitedBFS

/-! ## Section 3: Interleaved Pair-BFS Semi-Decision Procedure for Orthogonal HO Convertibility -/

namespace PairBFS

open AbstractBFS
open Mettapedia.Logic.Relation (Confluent)

universe u

section AbstractPairBFS

variable {α : Type u} [DecidableEq α]

/-- Interleaved pair successor list advancing either the left or the right component by one step. -/
def pairSucc (succ : α → List α) (p : α × α) : List (α × α) :=
  (succ p.1).map (fun x' => (x', p.2)) ++ (succ p.2).map (fun y' => (p.1, y'))

/-- Fuel-bounded visited-pair BFS checking whether `(x, y)` reaches any diagonal `(z, z)`. -/
def pairBfsJoin (succ : α → List α) (fuel : Nat) (x y : α) : Bool :=
  (bfsRun (pairSucc succ) fuel (bfsInit (x, y))).visited.any (fun p => decide (p.1 = p.2))

omit [DecidableEq α] in
/-- Exact equivalence between `pairSucc` and `OrthogonalHOConfluence.PairStep`. -/
theorem pairSucc_iff_pairStep {Step : α → α → Prop} (succ : α → List α)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) (p p' : α × α) :
    p' ∈ pairSucc succ p ↔ PairStep Step p p' := by
  rcases p with ⟨x, y⟩
  rcases p' with ⟨x', y'⟩
  simp only [pairSucc, List.mem_append, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨a, ha, rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩)
    · exact .left ((hSucc x a).mpr ha)
    · exact .right ((hSucc y b).mpr hb)
  · intro h
    cases h with
    | left hStep => exact .inl ⟨x', (hSucc x x').mp hStep, rfl, rfl⟩
    | right hStep => exact .inr ⟨y', (hSucc y y').mp hStep, rfl, rfl⟩

omit [DecidableEq α] in
private theorem reachesIn_pair_left {Step : α → α → Prop} {k : Nat} {x x' y : α}
    (h : ReachesIn Step k x x') : ReachesIn (PairStep Step) k (x, y) (x', y) := by
  induction h with
  | zero => exact .zero _
  | succ _ hStep ih => exact .succ ih (.left hStep)

omit [DecidableEq α] in
private theorem reachesIn_pair_right {Step : α → α → Prop} {k : Nat} {x y y' : α}
    (h : ReachesIn Step k y y') : ReachesIn (PairStep Step) k (x, y) (x, y') := by
  induction h with
  | zero => exact .zero _
  | succ _ hStep ih => exact .succ ih (.right hStep)

omit [DecidableEq α] in
private theorem reachesIn_pair_split {Step : α → α → Prop} {m : Nat} {p q : α × α}
    (h : ReachesIn (PairStep Step) m p q) :
    ∃ k₁ k₂ : Nat, k₁ + k₂ = m ∧ ReachesIn Step k₁ p.1 q.1 ∧ ReachesIn Step k₂ p.2 q.2 := by
  induction h with
  | zero r => exact ⟨0, 0, rfl, .zero r.1, .zero r.2⟩
  | succ _ hStep ih =>
      obtain ⟨k₁, k₂, hSum, h1, h2⟩ := ih
      cases hStep with
      | left hL => exact ⟨k₁ + 1, k₂, by omega, .succ h1 hL, h2⟩
      | right hR' => exact ⟨k₁, k₂ + 1, by omega, h1, .succ h2 hR'⟩

omit [DecidableEq α] in
theorem reachesIn_pairStep_iff {Step : α → α → Prop} {m : Nat} {x y x' y' : α} :
    ReachesIn (PairStep Step) m (x, y) (x', y') ↔
      ∃ k₁ k₂ : Nat, k₁ + k₂ = m ∧ ReachesIn Step k₁ x x' ∧ ReachesIn Step k₂ y y' := by
  constructor
  · exact reachesIn_pair_split
  · rintro ⟨k₁, k₂, rfl, h1, h2⟩
    exact reachesIn_trans (reachesIn_pair_left h1) (reachesIn_pair_right h2)

/-- Exact fuel-bounded characterization of `pairBfsJoin`. -/
theorem pairBfsJoin_iff_exists_reachesIn {Step : α → α → Prop} (succ : α → List α)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) (fuel : Nat) (x y : α) :
    pairBfsJoin succ fuel x y = true ↔
      ∃ z : α, ∃ k₁ k₂ : Nat, k₁ + k₂ ≤ fuel ∧ ReachesIn Step k₁ x z ∧ ReachesIn Step k₂ y z := by
  unfold pairBfsJoin
  rw [List.any_eq_true]
  have hInv := (bfs_layer_invariant (Step := PairStep Step) (pairSucc succ)
    (fun p q => (pairSucc_iff_pairStep succ hSucc p q).symm) (x, y) fuel).1
  constructor
  · rintro ⟨⟨a, b⟩, hMem, hEq⟩
    obtain rfl : a = b := of_decide_eq_true hEq
    obtain ⟨m, hm, hRm⟩ := (hInv (a, a)).mp hMem
    obtain ⟨k₁, k₂, hSum, h1, h2⟩ := reachesIn_pairStep_iff.mp hRm
    exact ⟨a, k₁, k₂, hSum ▸ hm, h1, h2⟩
  · rintro ⟨z, k₁, k₂, hSum, h1, h2⟩
    have hPair : ReachesIn (PairStep Step) (k₁ + k₂) (x, y) (z, z) :=
      reachesIn_pairStep_iff.mpr ⟨k₁, k₂, rfl, h1, h2⟩
    exact ⟨(z, z), (hInv (z, z)).mpr ⟨k₁ + k₂, hSum, hPair⟩, decide_eq_true rfl⟩

/-- **Soundness of `pairBfsJoin`**: finding a diagonal pair certifies `PairJoinable` and `EqvGen`. -/
theorem pairBfsJoin_sound {Step : α → α → Prop} (succ : α → List α)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) {fuel : Nat} {x y : α}
    (h : pairBfsJoin succ fuel x y = true) :
    PairJoinable Step x y ∧ EqvGen Step x y := by
  obtain ⟨z, k₁, k₂, _, h1, h2⟩ := (pairBfsJoin_iff_exists_reachesIn succ hSucc fuel x y).mp h
  have hRT1 := reachesIn_to_reflTransGen h1
  have hRT2 := reachesIn_to_reflTransGen h2
  have hPJ : PairJoinable Step x y := pairJoinable_iff_join.mpr ⟨z, hRT1, hRT2⟩
  have hEqv : EqvGen Step x y :=
    EqvGen.trans _ z _ (EqvGen.reflTransGen_le_eqvGen Step _ _ hRT1)
      (EqvGen.symm _ _ (EqvGen.reflTransGen_le_eqvGen Step _ _ hRT2))
  exact ⟨hPJ, hEqv⟩

/-- Exact equivalence between `PairJoinable` and finite-fuel `pairBfsJoin` (no confluence needed). -/
theorem pairBfsJoin_iff_pairJoinable {Step : α → α → Prop} (succ : α → List α)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) (x y : α) :
    PairJoinable Step x y ↔ ∃ fuel : Nat, pairBfsJoin succ fuel x y = true := by
  constructor
  · intro hPJ
    obtain ⟨z, h1, h2⟩ := pairJoinable_iff_join.mp hPJ
    obtain ⟨k₁, hk1⟩ := reflTransGen_iff_exists_reachesIn.mp h1
    obtain ⟨k₂, hk2⟩ := reflTransGen_iff_exists_reachesIn.mp h2
    exact ⟨k₁ + k₂, (pairBfsJoin_iff_exists_reachesIn succ hSucc (k₁ + k₂) x y).mpr
      ⟨z, k₁, k₂, Nat.le_refl _, hk1, hk2⟩⟩
  · rintro ⟨_, h⟩
    exact (pairBfsJoin_sound succ hSucc h).1

/-- **Soundness & Semi-Completeness under Confluence (NO Termination Assumption)**:
For any confluent finitely-branching transition system, symmetric conversion `EqvGen`
is exactly semi-decided by interleaved visited-pair BFS `pairBfsJoin`. -/
theorem pairBfsJoin_semi_complete {Step : α → α → Prop} (succ : α → List α)
    (hSucc : ∀ s t, Step s t ↔ t ∈ succ s) (hConf : Confluent Step) (x y : α) :
    EqvGen Step x y ↔ ∃ fuel : Nat, pairBfsJoin succ fuel x y = true :=
  (pairJoinable_iff_eqvGen_of_confluent hConf).symm.trans
    (pairBfsJoin_iff_pairJoinable succ hSucc x y)

end AbstractPairBFS

/-! ### Direct Bridge to Orthogonal Higher-Order Rewrite Systems (`OrthogonalHOConfluence`) -/

section OrthogonalHOBridge

/-- **Orthogonal HO Pair-BFS Semi-Decision for `EqvGen`**: for any orthogonal higher-order
rewrite system `R` over a free binding signature `S` with a sound-and-complete one-step
successor enumerator `succ`, `pairBfsJoin` semi-decides `EqvGen (Step R)` without termination. -/
theorem orthogonal_ho_pairBfs_semi_decides_eqvGen {S : Signature}
    (R : List (HORule S)) (hOrth : Orthogonal R)
    (Γ : Ctx S) (s : S.Srt) [DecidableEq (Term S Γ s)]
    (succ : Term S Γ s → List (Term S Γ s))
    (hSucc : ∀ t u : Term S Γ s, Mettapedia.OSLF.Syntax.OrthogonalHOConfluence.Step R t u ↔ u ∈ succ t)
    (x y : Term S Γ s) :
    EqvGen (Mettapedia.OSLF.Syntax.OrthogonalHOConfluence.Step R) x y ↔
      ∃ fuel : Nat, pairBfsJoin succ fuel x y = true :=
  pairBfsJoin_semi_complete succ hSucc (orthogonal_ho_confluent hOrth Γ s) x y

/-- **Orthogonal HO Pair-BFS Semi-Decision for Contextual `EqClosure`**: for any orthogonal
shared-metavariable higher-order rewrite system `R`, `pairBfsJoin` semi-decides
`Mettapedia.OSLF.Binding.EqClosure (toEqAxioms R)` directly without any termination hypothesis. -/
theorem orthogonal_ho_pairBfs_semi_decides_eqClosure {S : Signature} {M : List (MetaArity S)}
    (R : List (HORuleM S M)) (hOrth : Orthogonal (R.map HORuleM.toHORule))
    (Γ : Ctx S) (s : S.Srt) [DecidableEq (Term S Γ s)]
    (succ : Term S Γ s → List (Term S Γ s))
    (hSucc : ∀ t u : Term S Γ s,
      Mettapedia.OSLF.Syntax.OrthogonalHOConfluence.Step (R.map HORuleM.toHORule) t u ↔ u ∈ succ t)
    (x y : Term S Γ s) :
    EqClosure (toEqAxioms R) x y ↔
      ∃ fuel : Nat, pairBfsJoin succ fuel x y = true :=
  (orthogonal_ho_eqClosure_iff_pairJoinable R hOrth Γ s x y).trans
    (pairBfsJoin_iff_pairJoinable succ hSucc x y)

end OrthogonalHOBridge

/-! ### Verified Computable One-Step Beta-Reduction Enumerator on `LamSig` -/

section LambdaEnumerator

open Mettapedia.OSLF.Syntax.OrthogonalHOConfluence.PositiveControls

/-- Root beta-redex helper for `lamSuccAux`. -/
def betaRedex {Γ : Ctx LamSig} (a : Term LamSig Γ .tm) :
    Term LamSig Γ .tm → List (Term LamSig Γ .tm)
  | .var _ => []
  | .op .c0 _ => []
  | .op .app _ => []
  | .op .lam (.cons body .nil) => [inst body a]

/-- Root beta-redex helper on `LamOp.app` argument lists. -/
def appRootBeta {Γ : Ctx LamSig} :
    Args LamSig (LamSig.arity LamOp.app) Γ → List (Term LamSig Γ .tm)
  | .cons f (.cons a .nil) => betaRedex a f

mutual
/-- Structural one-step beta-reduction enumerator on `LamSig` terms.
In `lamSuccArgs`, tail reductions precede head reductions, and in `app` congruence steps precede
root beta-reduction, so diverging arguments like `Ω` in `(λx. c0) Ω` come first. -/
def lamSuccAux : {Γ : Ctx LamSig} → {s : LamSrt} → Term LamSig Γ s → List (Term LamSig Γ s)
  | _, _, .var _ => []
  | _, _, .op .c0 _ => []
  | _, _, .op .lam args => (lamSuccArgs args).map (Term.op LamOp.lam)
  | _, _, .op .app args => (lamSuccArgs args).map (Term.op LamOp.app) ++ appRootBeta args

def lamSuccArgs : {as : List (List LamSrt × LamSrt)} → {Γ : Ctx LamSig} →
    Args LamSig as Γ → List (Args LamSig as Γ)
  | _, _, .nil => []
  | _, _, .cons hd tl =>
      (lamSuccArgs tl).map (Args.cons hd) ++ (lamSuccAux hd).map (fun hd' => Args.cons hd' tl)
end

/-- Computable one-step beta-reduction enumerator on `Term LamSig Γ .tm`. -/
abbrev lamSucc {Γ : Ctx LamSig} (t : Term LamSig Γ .tm) : List (Term LamSig Γ .tm) :=
  lamSuccAux t

private theorem betaBody_eta {Γ : Ctx LamSig}
    (body : ContextualAssignment LamSig betaMetas Γ) :
    body = betaBody (body ⟨0, by decide⟩) (body ⟨1, by decide⟩) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨_ + 2, h⟩ => simp [betaMetas] at h

private theorem instClosed_beta_lhs {Γ : Ctx LamSig}
    (b : Term LamSig (.tm :: Γ) .tm) (a : Term LamSig Γ .tm) :
    instClosed (betaBody b a) betaRuleM.lhs = appTerm (lamTerm b) a := by
  unfold instClosed
  simp only [ContextualAssignment.instantiate, ContextualAssignment.instantiateArgs,
    ContextualAssignment.apply]
  have h1 :
      Mettapedia.OSLF.Binding.bind
        (ContextualAssignment.joinSub (S := LamSig) (dependencies := [LamSrt.tm])
          (argsToSub (S := LamSig) (bs := [LamSrt.tm]) (Args.cons (bs := [])
            (Term.var (S := LamSig) (Var.zero : Var (LamSrt.tm :: Γ) LamSrt.tm)) Args.nil))
          (ContextualAssignment.weakenSub (S := LamSig) [LamSrt.tm]
            (ContextualAssignment.weakenSub (S := LamSig) [] (idSub (Γ := Γ)))))
        b = b := by
    have hId :
        ContextualAssignment.joinSub (S := LamSig) (dependencies := [LamSrt.tm])
          (argsToSub (S := LamSig) (bs := [LamSrt.tm]) (Args.cons (bs := [])
            (Term.var (S := LamSig) (Var.zero : Var (LamSrt.tm :: Γ) LamSrt.tm)) Args.nil))
          (ContextualAssignment.weakenSub (S := LamSig) [LamSrt.tm]
            (ContextualAssignment.weakenSub (S := LamSig) [] (idSub (Γ := Γ)))) =
        (fun _ v => Term.var v) := by
      funext s v; cases v <;> rfl
    rw [hId, bind_id]
  have h2 :
      Mettapedia.OSLF.Binding.bind
        (ContextualAssignment.joinSub (S := LamSig) (dependencies := [])
          (argsToSub (S := LamSig) (bs := []) Args.nil)
          (ContextualAssignment.weakenSub (S := LamSig) [] (idSub (Γ := Γ))))
        a = a :=
    bind_weakenSub_nil_id a
  exact congrArg₂ (fun x y => appTerm (lamTerm x) y) h1 h2

private theorem instClosed_beta_rhs {Γ : Ctx LamSig}
    (b : Term LamSig (.tm :: Γ) .tm) (a : Term LamSig Γ .tm) :
    instClosed (betaBody b a) betaRuleM.rhs = inst b a := by
  unfold instClosed inst
  simp only [ContextualAssignment.instantiate, ContextualAssignment.instantiateArgs,
    ContextualAssignment.apply]
  have hA :
      Mettapedia.OSLF.Binding.bind
        (ContextualAssignment.joinSub (S := LamSig) (dependencies := [])
          (argsToSub (S := LamSig) (bs := []) Args.nil)
          (ContextualAssignment.weakenSub (S := LamSig) [] (idSub (Γ := Γ))))
        a = a :=
    bind_weakenSub_nil_id a
  have hExt :
      ContextualAssignment.joinSub (S := LamSig) (dependencies := [LamSrt.tm])
        (argsToSub (S := LamSig) (bs := [LamSrt.tm]) (Args.cons (bs := []) a Args.nil))
        (idSub (Γ := Γ)) = extend a := by
    funext s v; cases v <;> rfl
  rw [hA, hExt]

private theorem root_lamRules_inv {Γ : Ctx LamSig}
    (k : Fin lamRules.length) (hs : (lamRules.get k).sort = .tm)
    (asgn : ContextualAssignment LamSig (lamRules.get k).metas Γ)
    {t u : Term LamSig Γ .tm}
    (hL : t = hs ▸ instClosed asgn (lamRules.get k).lhs)
    (hR : u = hs ▸ instClosed asgn (lamRules.get k).rhs) :
    ∃ (b : Term LamSig (.tm :: Γ) .tm) (a : Term LamSig Γ .tm),
      t = appTerm (lamTerm b) a ∧ u = inst b a := by
  match k with
  | ⟨0, _⟩ =>
      change ContextualAssignment LamSig betaMetas Γ at asgn
      change t = instClosed asgn betaRuleM.lhs at hL
      change u = instClosed asgn betaRuleM.rhs at hR
      let b : Term LamSig (.tm :: Γ) .tm := asgn ⟨0, by decide⟩
      let a : Term LamSig Γ .tm := asgn ⟨1, by decide⟩
      have hAsgn : asgn = betaBody b a := betaBody_eta asgn
      exact ⟨b, a, hL.trans (by rw [hAsgn, instClosed_beta_lhs]),
        hR.trans (by rw [hAsgn, instClosed_beta_rhs])⟩
  | ⟨_ + 1, hk⟩ => simp [lamRules, lamRulesM] at hk

private theorem appRootBeta_sound {Γ : Ctx LamSig} :
    ∀ (args : Args LamSig (LamSig.arity LamOp.app) Γ) (u : Term LamSig Γ .tm),
      u ∈ appRootBeta args →
        Mettapedia.OSLF.Syntax.OrthogonalHOConfluence.Step lamRules (.op LamOp.app args) u
  | .cons (.var _) (.cons _ .nil), _, h => by simp [appRootBeta, betaRedex] at h
  | .cons (.op .c0 _) (.cons _ .nil), _, h => by simp [appRootBeta, betaRedex] at h
  | .cons (.op .app _) (.cons _ .nil), _, h => by simp [appRootBeta, betaRedex] at h
  | .cons (.op .lam (.cons body .nil)) (.cons a .nil), _, h => by
      simp only [appRootBeta, betaRedex, List.mem_singleton] at h
      subst h
      exact beta_step body a

mutual
/-- Exact soundness and completeness of `lamSuccAux` w.r.t. `Step lamRules`. -/
theorem lamSuccAux_iff_step :
    ∀ {Γ : Ctx LamSig} {s : LamSrt} (t u : Term LamSig Γ s),
      Mettapedia.OSLF.Syntax.OrthogonalHOConfluence.Step lamRules t u ↔ u ∈ lamSuccAux t
  | _, .tm, .var _, _ => by
      constructor
      · intro h
        rcases step_inv h with ⟨k, hs, asgn, hL, hR⟩ | ⟨_, _, _, hOp, _, _⟩
        · obtain ⟨_, _, hL', _⟩ := root_lamRules_inv k hs asgn hL hR; cases hL'
        · cases hOp
      · intro h; simp [lamSuccAux] at h
  | _, _, .op .c0 args, _ => by
      cases args with
      | nil =>
          constructor
          · intro h
            rcases step_inv h with ⟨k, hs, asgn, hL, hR⟩ | ⟨_, _, _, hOp, _, hArgs⟩
            · obtain ⟨_, _, hL', _⟩ := root_lamRules_inv k hs asgn hL hR; cases hL'
            · obtain ⟨rfl, hAs⟩ := Term.op.inj hOp; cases eq_of_heq hAs; exact nomatch hArgs
          · intro h; simp [lamSuccAux] at h
  | _, _, .op .lam args, u => by
      constructor
      · intro h
        rcases step_inv h with ⟨k, hs, asgn, hL, hR⟩ | ⟨_, _, _, hOp, hU, hArgs⟩
        · obtain ⟨_, _, hL', _⟩ := root_lamRules_inv k hs asgn hL hR; cases hL'
        · obtain ⟨rfl, hAs⟩ := Term.op.inj hOp; cases eq_of_heq hAs; subst hU
          exact List.mem_map.mpr ⟨_, (lamSuccArgs_iff_stepArgs args _).mp hArgs, rfl⟩
      · intro h
        obtain ⟨args', hMem, rfl⟩ := List.mem_map.mp h
        exact Mettapedia.OSLF.Syntax.OrthogonalHOConfluence.Step.op (S := LamSig) LamOp.lam
          ((lamSuccArgs_iff_stepArgs args args').mpr hMem)
  | _, _, .op .app args, u => by
      constructor
      · intro h
        rcases step_inv h with ⟨k, hs, asgn, hL, hR⟩ | ⟨_, _, _, hOp, hU, hArgs⟩
        · obtain ⟨b, a, hL', hR'⟩ := root_lamRules_inv k hs asgn hL hR
          have hArgsEq : args = .cons (lamTerm b) (.cons a .nil) := eq_of_heq (Term.op.inj hL').2
          subst hArgsEq; subst hR'
          simp [lamSuccAux, appRootBeta, betaRedex]
        · obtain ⟨rfl, hAs⟩ := Term.op.inj hOp; cases eq_of_heq hAs; subst hU
          simp only [lamSuccAux, List.mem_append, List.mem_map]
          exact .inl ⟨_, (lamSuccArgs_iff_stepArgs args _).mp hArgs, rfl⟩
      · intro h
        simp only [lamSuccAux, List.mem_append, List.mem_map] at h
        rcases h with ⟨args', hMem, rfl⟩ | hRoot
        · exact Mettapedia.OSLF.Syntax.OrthogonalHOConfluence.Step.op (S := LamSig) LamOp.app
            ((lamSuccArgs_iff_stepArgs args args').mpr hMem)
        · exact appRootBeta_sound args u hRoot

theorem lamSuccArgs_iff_stepArgs :
    ∀ {as : List (List LamSrt × LamSrt)} {Γ : Ctx LamSig} (args args' : Args LamSig as Γ),
      StepArgs lamRules args args' ↔ args' ∈ lamSuccArgs args
  | _, _, .nil, _ =>
      ⟨(fun h => nomatch h), fun h => by simp [lamSuccArgs] at h⟩
  | _, _, .cons hd tl, args' => by
      constructor
      · intro h
        cases h with
        | head _ hHd =>
            simp only [lamSuccArgs, List.mem_append, List.mem_map]
            exact .inr ⟨_, (lamSuccAux_iff_step hd _).mp hHd, rfl⟩
        | tail _ hTl =>
            simp only [lamSuccArgs, List.mem_append, List.mem_map]
            exact .inl ⟨_, (lamSuccArgs_iff_stepArgs tl _).mp hTl, rfl⟩
      · intro h
        simp only [lamSuccArgs, List.mem_append, List.mem_map] at h
        rcases h with ⟨tl', hTl, rfl⟩ | ⟨hd', hHd, rfl⟩
        · exact .tail hd ((lamSuccArgs_iff_stepArgs tl tl').mpr hTl)
        · exact .head tl ((lamSuccAux_iff_step hd hd').mpr hHd)
end

/-- Exact soundness and completeness of `lamSucc` with respect to `OrthogonalHOConfluence.Step lamRules`. -/
theorem lamSucc_iff_step {Γ : Ctx LamSig} (t u : Term LamSig Γ .tm) :
    Mettapedia.OSLF.Syntax.OrthogonalHOConfluence.Step lamRules t u ↔ u ∈ lamSucc t :=
  lamSuccAux_iff_step t u

/-- **Concrete Orthogonal HO Semi-Decision on Untyped Lambda Calculus**:
`pairBfsJoin lamSucc` exactly semi-decides contextual beta-convertibility `EqClosure`
in every context `Γ`, despite non-termination of `Ω`. -/
theorem lam_pairBfs_semi_decides_eqClosure (Γ : Ctx LamSig) (x y : Term LamSig Γ .tm) :
    EqClosure (toEqAxioms lamRulesM) x y ↔
      ∃ fuel : Nat, pairBfsJoin lamSucc fuel x y = true :=
  orthogonal_ho_pairBfs_semi_decides_eqClosure lamRulesM orthogonal_lamRules Γ .tm lamSucc
    lamSucc_iff_step x y

end LambdaEnumerator

end PairBFS

/-! ## Section 4: Positive & Negative Controls (Necessity of Visited Pruning & BFS) -/

namespace Controls

open AbstractBFS CompiledVisitedBFS PairBFS
open Mettapedia.OSLF.Syntax.OrthogonalHOConfluence.PositiveControls

/-! ### Positive Control 1: Cyclic Graph (`a → b, b → a, b → c`, unreachable `d`) -/

inductive PosCycNode where
  | a | b | c | d
deriving DecidableEq

def posCycSucc : PosCycNode → List PosCycNode
  | .a => [.b]
  | .b => [.a, .c]
  | .c => []
  | .d => []

def posCycStep (x y : PosCycNode) : Prop := y ∈ posCycSucc x

/-- **Positive Control 1 (`posControl_cyclic_visited_bfs_halts_and_decides`)**:
On the cyclic graph `a → b, b → a, b → c` with unreachable `d`:
1. `bfsRun` halts with empty frontier in 3 layers (`frontier = []`);
2. `bfsReaches` finds `c` at `fuel = 2` with a genuine loop-free `SimplePath`;
3. `d` is never reached at any fuel and is provably unreachable;
4. the compiled `RuleSyntax.Transition` machine agrees on both `c` and `d`. -/
theorem posControl_cyclic_visited_bfs_halts_and_decides :
    (bfsRun posCycSucc 3 (bfsInit .a)).frontier = [] ∧
    bfsReaches posCycSucc 2 .a .c = true ∧
    (∃ p : SimplePath posCycStep .a .c, p.steps ≤ 2) ∧
    (∀ fuel, bfsReaches posCycSucc fuel .a .d = false) ∧
    ¬ ReflTransGen posCycStep .a .d ∧
    CompiledReachesTarget posCycSucc .a .c ∧
    CompiledHaltsUnreachable posCycSucc .a .d := by
  have hBound : ∀ t, ReflTransGen posCycStep .a t → t ∈ ([.a, .b, .c] : List PosCycNode) := by
    intro t hRT
    induction hRT with
    | refl => simp
    | tail _ hStep ih =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ih
        rcases ih with rfl | rfl | rfl
        · simp only [posCycStep, posCycSucc, List.mem_singleton] at hStep
          subst hStep; simp
        · simp only [posCycStep, posCycSucc, List.mem_cons, List.not_mem_nil, or_false] at hStep
          rcases hStep with rfl | rfl <;> simp
        · simp [posCycStep, posCycSucc] at hStep
  have hEmpty : (bfsRun posCycSucc 3 (bfsInit .a)).frontier = [] :=
    (bfs_terminates_on_finite_component (Step := posCycStep)
      posCycSucc (fun _ _ => Iff.rfl) [.a, .b, .c] hBound).1
  have hReachC2 : bfsReaches posCycSucc 2 .a .c = true := by decide
  have hSimpC := (bfsReaches_sound (Step := posCycStep) posCycSucc (fun _ _ => Iff.rfl) hReachC2).2
  have hNotD : ¬ ReflTransGen posCycStep .a .d := fun h => by
    have := hBound .d h; simp at this
  have hNoFuelD : ∀ fuel, bfsReaches posCycSucc fuel .a .d = false := by
    intro fuel
    cases h : bfsReaches posCycSucc fuel .a .d with
    | false => rfl
    | true => exact absurd (bfsReaches_sound (Step := posCycStep) posCycSucc (fun _ _ => Iff.rfl) h).1 hNotD
  have hCompC := (compiled_visited_bfs_terminates_on_finite_component (Step := posCycStep)
    posCycSucc (fun _ _ => Iff.rfl) .c [.a, .b, .c] hBound).1
    (bfsReaches_sound (Step := posCycStep) posCycSucc (fun _ _ => Iff.rfl) hReachC2).1
  have hCompD := (compiled_visited_bfs_terminates_on_finite_component (Step := posCycStep)
    posCycSucc (fun _ _ => Iff.rfl) .d [.a, .b, .c] hBound).2 hNotD
  exact ⟨hEmpty, hReachC2, hSimpC, hNoFuelD, hNotD, hCompC, hCompD⟩

/-! ### Positive Control 2: Non-Terminating Orthogonal HO System (`(λx. c0) Ω`) -/

/-- Computable self-loop of `Ω` under `lamSucc`. -/
theorem lamSucc_omega : lamSucc omega = [omega] := rfl

/-- In `lamSucc ((λx. c0) Ω)`, the diverging self-loop precedes the winning redex `c0Term`. -/
theorem lamSucc_kConstOmega : lamSucc kConstOmega = [kConstOmega, c0Term] := rfl

/-- **Positive Control 2 (`posControl_nonterm_ho_pairBfs_succeeds`)**:
On the genuinely non-terminating orthogonal higher-order untyped lambda calculus `LamSig`:
1. `omega` is non-terminating (`lam_not_terminating`);
2. the self-loop `kConstOmega → kConstOmega` strictly precedes the winning redex `kConstOmega → c0Term`
   in `lamSucc kConstOmega`;
3. `pairBfsJoin lamSucc 1 kConstOmega c0Term = true` and `pairBfsJoin lamSucc 2 kConstOmega idC0 = true`,
   certifying `EqvGen` and contextual `EqClosure` in finite fuel despite non-termination;
4. `pairBfsJoin` also certifies higher-order conversion strictly beneath a native binder
   (`underBinder₁` and `underBinder₂` in `fuel = 2`). -/
theorem posControl_nonterm_ho_pairBfs_succeeds :
    (¬ Acc (fun target source => Mettapedia.OSLF.Syntax.OrthogonalHOConfluence.Step lamRules source target) omega) ∧
    lamSucc kConstOmega = [kConstOmega, c0Term] ∧
    pairBfsJoin lamSucc 1 kConstOmega c0Term = true ∧
    pairBfsJoin lamSucc 2 kConstOmega idC0 = true ∧
    pairBfsJoin lamSucc 2 underBinder₁ underBinder₂ = true ∧
    EqvGen (Mettapedia.OSLF.Syntax.OrthogonalHOConfluence.Step lamRules) kConstOmega c0Term ∧
    EqClosure (toEqAxioms lamRulesM) kConstOmega idC0 ∧
    EqClosure (toEqAxioms lamRulesM) underBinder₁ underBinder₂ := by
  have h1 : pairBfsJoin lamSucc 1 kConstOmega c0Term = true :=
    (pairBfsJoin_iff_exists_reachesIn lamSucc lamSucc_iff_step 1 kConstOmega c0Term).mpr
      ⟨c0Term, 1, 0, Nat.le_refl 1, .succ (.zero _) kConstOmega_step_c0, .zero _⟩
  have h2 : pairBfsJoin lamSucc 2 kConstOmega idC0 = true :=
    (pairBfsJoin_iff_exists_reachesIn lamSucc lamSucc_iff_step 2 kConstOmega idC0).mpr
      ⟨c0Term, 1, 1, Nat.le_refl 2, .succ (.zero _) kConstOmega_step_c0, .succ (.zero _) idC0_step_c0⟩
  have h3 : pairBfsJoin lamSucc 2 underBinder₁ underBinder₂ = true :=
    (pairBfsJoin_iff_exists_reachesIn lamSucc lamSucc_iff_step 2 underBinder₁ underBinder₂).mpr
      ⟨underBinderTarget, 1, 1, Nat.le_refl 2,
        .succ (.zero _) underBinder₁_step, .succ (.zero _) underBinder₂_step⟩
  exact ⟨lam_not_terminating, lamSucc_kConstOmega, h1, h2, h3,
    (pairBfsJoin_sound lamSucc lamSucc_iff_step h1).2,
    (lam_pairBfs_semi_decides_eqClosure [] kConstOmega idC0).mpr ⟨2, h2⟩,
    (lam_pairBfs_semi_decides_eqClosure [] underBinder₁ underBinder₂).mpr ⟨2, h3⟩⟩

/-! ### Negative Control 1: Leftmost DFS (Even With Visited Set) Diverges Where BFS Succeeds -/

/-- Standard leftmost depth-first search (stack-based, fuel-bounded). -/
def dfsReachesStack {α : Type} [DecidableEq α] (succ : α → List α) (target : α) :
    Nat → List α → Bool
  | 0, _ => false
  | _, [] => false
  | fuel + 1, x :: rest =>
      if x = target then true
      else dfsReachesStack succ target fuel (succ x ++ rest)

def dfsReaches {α : Type} [DecidableEq α] (succ : α → List α) (fuel : Nat) (start target : α) : Bool :=
  dfsReachesStack succ target fuel [start]

/-- Visited-pruned leftmost depth-first search (fuel-bounded). -/
def dfsVisitedStack {α : Type} [DecidableEq α] (succ : α → List α) (target : α) :
    Nat → List α → List α → Bool
  | 0, _, _ => false
  | _, _, [] => false
  | fuel + 1, visited, x :: rest =>
      if x = target then true
      else if x ∈ visited then dfsVisitedStack succ target fuel visited rest
      else dfsVisitedStack succ target fuel (x :: visited) (succ x ++ rest)

def dfsVisitedReaches {α : Type} [DecidableEq α] (succ : α → List α) (fuel : Nat)
    (start target : α) : Bool :=
  dfsVisitedStack succ target fuel [] [start]

/-- Infinite-depth spine graph `spine 0 → spine 1 → spine 2 → ...` with winning edge
`spine 0 → goal` listed after `spine 1`. -/
inductive InfSpineNode where
  | spine (n : Nat)
  | goal
deriving DecidableEq

def infSpineSucc : InfSpineNode → List InfSpineNode
  | .spine 0 => [.spine 1, .goal]
  | .spine (n + 1) => [.spine (n + 2)]
  | .goal => []

private theorem dfs_diverges_on_self_loop {α : Type} [DecidableEq α]
    (succ : α → List α) {s t : α} {tail : List α}
    (hne : s ≠ t) (hLoop : succ s = s :: tail) :
    ∀ (fuel : Nat) (rest : List α), dfsReachesStack succ t fuel (s :: rest) = false := by
  intro fuel
  induction fuel with
  | zero => intro _; rfl
  | succ fuel ih =>
      intro rest
      simp only [dfsReachesStack, hne, ↓reduceIte, hLoop, List.cons_append]
      exact ih (tail ++ rest)

private theorem dfsVisited_diverges_on_infSpine :
    ∀ (fuel n : Nat) (visited rest : List InfSpineNode),
      (∀ m ≥ n, InfSpineNode.spine m ∉ visited) →
      dfsVisitedStack infSpineSucc .goal fuel visited (.spine n :: rest) = false := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ fuel ih =>
      intro n visited rest hFresh
      have hNotVis : InfSpineNode.spine n ∉ visited := hFresh n (Nat.le_refl n)
      have hFresh' : ∀ m ≥ n + 1, InfSpineNode.spine m ∉ InfSpineNode.spine n :: visited := by
        intro m hm hIn
        rcases List.mem_cons.mp hIn with hEq | hOld
        · cases hEq; omega
        · exact hFresh m (Nat.le_of_succ_le hm) hOld
      cases n with
      | zero =>
          simp only [dfsVisitedStack, reduceCtorEq, ↓reduceIte, hNotVis, infSpineSucc, List.cons_append]
          exact ih 1 (.spine 0 :: visited) (.goal :: rest) hFresh'
      | succ k =>
          simp only [dfsVisitedStack, reduceCtorEq, ↓reduceIte, hNotVis, infSpineSucc,
            List.cons_append, List.nil_append]
          exact ih (k + 2) (.spine (k + 1) :: visited) rest hFresh'

/-- **Negative Control 1 (`negControl_dfs_diverges_where_bfs_succeeds`)**:
1. On real non-terminating untyped lambda calculus (`kConstOmega → [kConstOmega, c0Term]`),
   leftmost DFS returns `false` at EVERY fuel (`∀ fuel, dfsReaches lamSucc fuel kConstOmega c0Term = false`),
   while BFS succeeds at `fuel = 1`;
2. Even **visited-pruned** leftmost DFS fails at EVERY fuel on `infSpineSucc` (walking the
   infinite fresh spine `0 → 1 → 2 → ...` forever without backtracking to `.goal`), while
   visited-pruned BFS finds `.goal` at `fuel = 1`. -/
theorem negControl_dfs_diverges_where_bfs_succeeds :
    (∀ fuel, dfsReaches lamSucc fuel kConstOmega c0Term = false) ∧
    bfsReaches lamSucc 1 kConstOmega c0Term = true ∧
    (∀ fuel, dfsVisitedReaches infSpineSucc fuel (.spine 0) .goal = false) ∧
    bfsReaches infSpineSucc 1 (.spine 0) .goal = true := by
  have hNe : kConstOmega ≠ c0Term := fun h => by cases h
  have hDfsLam : ∀ fuel, dfsReaches lamSucc fuel kConstOmega c0Term = false := fun fuel =>
    dfs_diverges_on_self_loop lamSucc hNe lamSucc_kConstOmega fuel []
  have hBfsLam : bfsReaches lamSucc 1 kConstOmega c0Term = true :=
    bfsReaches_complete lamSucc lamSucc_iff_step (.succ (.zero kConstOmega) kConstOmega_step_c0)
  have hDfsInf : ∀ fuel, dfsVisitedReaches infSpineSucc fuel (.spine 0) .goal = false := fun fuel =>
    dfsVisited_diverges_on_infSpine fuel 0 [] [] (fun _ _ h => nomatch h)
  have hBfsInf : bfsReaches infSpineSucc 1 (.spine 0) .goal = true := by decide
  exact ⟨hDfsLam, hBfsLam, hDfsInf, hBfsInf⟩

/-! ### Negative Control 2: Unpruned BFS Fails to Halt and Blows Up on Finite Cycles -/

/-- Unpruned layerwise BFS frontier without visited-set deduplication. -/
def unprunedFrontier {α : Type} (succ : α → List α) : Nat → List α → List α
  | 0, front => front
  | k + 1, front => unprunedFrontier succ k (front.flatMap succ)

inductive TwoNode where
  | a | b
deriving DecidableEq

/-- Minimal 2-cycle `a → b, b → a`. -/
def twoCycSucc : TwoNode → List TwoNode
  | .a => [.b]
  | .b => [.a]

/-- Branching 2-cycle `a → [a, b], b → [a, b]` exhibiting exact `2^k` frontier blowup without pruning. -/
def branchCycSucc : TwoNode → List TwoNode
  | .a => [.a, .b]
  | .b => [.a, .b]

private theorem unprunedFrontier_twoCyc_len :
    ∀ k (front : List TwoNode), (unprunedFrontier twoCycSucc k front).length = front.length := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro front
      simp only [unprunedFrontier, ih]
      induction front with
      | nil => rfl
      | cons x xs ihf => cases x <;> simp [twoCycSucc, ihf]

private theorem unprunedFrontier_branchCyc_len :
    ∀ k (front : List TwoNode),
      (unprunedFrontier branchCycSucc k front).length = 2 ^ k * front.length := by
  intro k
  induction k with
  | zero => intro _; simp [unprunedFrontier]
  | succ k ih =>
      intro front
      simp only [unprunedFrontier, ih]
      have hFlat : (front.flatMap branchCycSucc).length = 2 * front.length := by
        induction front with
        | nil => rfl
        | cons x xs ihf =>
            cases x <;> (simp only [List.flatMap_cons, branchCycSucc, List.length_append,
              List.length_cons, List.length_nil, ihf]; omega)
      rw [hFlat, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]

/-- **Negative Control 2 (`negControl_unpruned_bfs_fails_to_halt_on_cycle`)**:
1. On the 2-cycle `a → b, b → a`, unpruned BFS NEVER reaches an empty frontier
   (`∀ k, (unprunedFrontier twoCycSucc k [.a]).length ≥ 1`), whereas visited-pruned `bfsRun`
   halts cleanly with `frontier = []` at `k = 2`;
2. On the branching 2-cycle `a → [a, b], b → [a, b]`, unpruned BFS explodes exponentially
   (`(unprunedFrontier branchCycSucc k [.a]).length = 2 ^ k`), whereas visited-pruned `bfsRun`
   halts at `k = 2` with `visited.length = 2`. -/
theorem negControl_unpruned_bfs_fails_to_halt_on_cycle :
    (∀ k, (unprunedFrontier twoCycSucc k [.a]).length ≥ 1) ∧
    (bfsRun twoCycSucc 2 (bfsInit .a)).frontier = [] ∧
    (∀ k, (unprunedFrontier branchCycSucc k [.a]).length = 2 ^ k) ∧
    (bfsRun branchCycSucc 2 (bfsInit .a)).frontier = [] ∧
    (bfsRun branchCycSucc 2 (bfsInit .a)).visited.length = 2 := by
  refine ⟨fun k => by rw [unprunedFrontier_twoCyc_len]; exact Nat.le_refl 1,
    by decide,
    fun k => by rw [unprunedFrontier_branchCyc_len]; simp,
    by decide,
    by decide⟩

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.VisitedBFSCompilation
