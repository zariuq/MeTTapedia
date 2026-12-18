module

public import Mettapedia.GSLT.Compilation.Correctness.ListedPreparation

/-!
# Reading a commuting cone directly

A finite observation may come with a proposed path for each named
origin and one edit proof for each generator equation. The checker
reads the words themselves. Every direct input occurs in exhaustive
search and conversely. No enumeration rank has to be computed by
the caller.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes

open _root_.CategoryTheory
open Mettapedia.GSLT.Scope.DisparitySearch (diagonal exists_diagonal_eq)
open ListedRepresentatives (ranks ranks_onto)

universe u

variable {J : Type u} [SmallCategory J] [DecidableEq J]

/-- Words outside the selected origins are ignored. There is one
edit derivation per requested edge, even for repeated requests. -/
structure Words (J : Type u) (edges : List Nat) where
  path : J → List Nat
  proof : Fin edges.length → List Edit

namespace Words

variable {edges : List Nat} (w : Words J edges) (origins : List J)

def restricted (i : J) : List Nat := if i ∈ origins then w.path i else []

def atRank (origins : List J) (edges : List Nat) (rank : Nat) : Words J edges :=
  ⟨Presentation.wordAt origins (diagonal rank).1,
    fun j => scriptAt (ranks edges.length (diagonal rank).2 j)⟩

omit [SmallCategory J] in
theorem reconstruct (rank : Nat) (i : J) :
    (atRank origins edges rank).restricted origins i =
      Presentation.wordAt origins (diagonal rank).1 i := by
  by_cases present : i ∈ origins <;> simp [restricted,atRank,Presentation.wordAt,present]

omit [SmallCategory J] in
theorem occurs :
    ∃ rank, atRank origins edges rank = ⟨w.restricted origins,w.proof⟩ := by
  obtain ⟨n,hs⟩ := Presentation.wordAt_surjective origins w.path
  choose codes hc using fun i => script_surjective (w.proof i)
  obtain ⟨p,hp⟩ := ranks_onto _ codes
  obtain ⟨rank,eq⟩ := exists_diagonal_eq n p
  have vertices : Presentation.wordAt origins n = w.restricted origins := by
    funext i
    by_cases h : i ∈ origins
    · simp [restricted,h,hs i h]
    · simp [restricted,h,Presentation.wordAt]
  exact ⟨rank,by simp [atRank,eq,vertices,hp,funext hc]⟩

end Words

namespace Presentation

variable (P : Presentation J) (origins : List J) (occupied : origins ≠ [])
    {edges : List Nat} (w : Words J edges)

def explicitTarget : Option J := do
  let k ← P.routes origins (w.restricted origins)
  if (List.finRange edges.length).all (fun i =>
    P.checkEdge origins (w.restricted origins) (edges.get i) (w.proof i)) then some k else none

theorem routed {k : J} (yes : P.explicitTarget origins w = some k) :
    P.routes origins (w.restricted origins) = some k := by
  obtain ⟨j,h,ok⟩ := Option.bind_eq_some_iff.mp yes
  split at ok
  · cases ok;exact h
  · contradiction

def explicitCone : Option (Σ k : J, ∀ i ∈ origins.toFinset, i ⟶ k) :=
  match h : P.explicitTarget origins w with
  | none => none
  | some k =>
    let ok := (P.routes_iff origins occupied _ _).mp (P.routed _ _ h)
    some ⟨k,fun i hi => P.leg i k _ (ok _ (List.mem_toFinset.mp hi))⟩

theorem atRank (edges : List Nat) (rank : Nat) :
    P.explicitCone origins occupied (Words.atRank origins edges rank) =
      P.visit origins occupied edges rank := by
  have words := funext (Words.reconstruct (edges := edges) origins rank)
  have read : P.explicitTarget origins (Words.atRank origins edges rank) =
      P.select origins edges rank := by
    rw [explicitTarget,words,select]
    cases eq : diagonal rank
    simp only [Words.atRank,checks,eq]
    rfl
  unfold explicitCone visit
  split <;> rename_i seen <;> rw [seen] at read <;> split <;> rename_i found <;>
    rw [found] at read <;> try contradiction
  · cases read
    congr 2
    funext i h
    congr 1
    exact congrFun words i

theorem occurs :
    ∃ rank, (Words.atRank origins edges rank).proof = w.proof ∧
      P.explicitCone origins occupied w = P.visit origins occupied edges rank := by
  obtain ⟨rank,matched⟩ := w.occurs origins
  refine ⟨rank,by rw [matched],?_⟩
  rw [← atRank,matched]
  have same : (Words.mk (edges := edges) (w.restricted origins) w.proof).restricted origins =
      w.restricted origins := by
    funext i
    by_cases inside : i ∈ origins <;> simp [Words.restricted,inside]
  have tests : P.explicitTarget origins w =
      P.explicitTarget origins (Words.mk (edges := edges) (w.restricted origins) w.proof) := by
    unfold explicitTarget
    rw [same]
  unfold explicitCone
  split <;> rename_i seen <;> rw [seen] at tests <;> split <;> rename_i found <;>
    rw [found] at tests <;> try contradiction
  · cases tests
    congr 2
    funext i h
    congr 1
    exact (congrFun same i).symm

theorem checked {k : J} {r : ∀ i ∈ origins.toFinset, i ⟶ k}
    (seen : P.explicitCone origins occupied w = some ⟨k,r⟩) :
    P.Inside origins.toFinset edges ∧ ∃ ws, P.Certified origins.toFinset edges k ws r := by
  obtain ⟨n,_,eq⟩ := P.occurs origins occupied w
  have hit := P.visit_sound (eq.symm.trans seen)
  exact ⟨hit.1,_,hit.2⟩

#print axioms occurs
#print axioms checked

end Presentation
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes
