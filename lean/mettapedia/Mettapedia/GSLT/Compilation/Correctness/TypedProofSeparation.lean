module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofTransport
public import Mettapedia.GSLT.Core.EventSeparation

/-!
# Detecting loss of distinctions on typed proof tables

An interpretation reflects all comparisons precisely when no pair of
source slots acquires a new proof equality or a new meeting of endpoints.
A positive comparison has a finite rank. Absence of the comparison at
the source quantifies over all ranks.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Table

open _root_.CategoryTheory
open PresentedRoutes (NamedGraph DiagramReader)
open PresentedRoutes.NamedGraph.Selection (LocalMaps)
open IndexedOperational.EventSpan (Test)

variable {V W S T E D : Type} [DecidableEq V] [DecidableEq W]
    {source : DiagramReader S E equality} {target : DiagramReader T D equality}
    {G : NamedGraph V E} {H : NamedGraph W D}
    {s : G.Selection source} {t : H.Selection target} (a : LocalMaps s t)

theorem populated {α : Type} (p : Fin 2 → α) : List.ofFn p ≠ [] :=
  fun h => by have bad := congrArg List.length h; simp at bad

theorem presentAt {α : Type} [DecidableEq α] (p : Fin 2 → α) (i : Fin 2) :
    p i ∈ (List.ofFn p).toFinset :=
  List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)

variable (origin : Fin 2 → G.Index) (slots : Fin 2 → Nat) (q : Test)

def beforeAt (s : G.Selection source) :=
  answer s (List.ofFn origin) (populated _) [] origin (presentAt origin) slots
    (fun _ : Fin 1 => 0) (fun _ => 1) (fun _ => q)

def afterAt :=
  forward a origin slots (List.ofFn (a.destination ∘ origin)) (populated _) []
    (presentAt (a.destination ∘ origin)) (fun _ : Fin 1 => 0) (fun _ => 1) (fun _ => q)

variable (X : s.Accepted) (Y : t.Accepted) (xs : ∀ i, Fin (X.system.obj (origin i)).size)
    (f : X.diagram.value ⟶ Y.diagram.value) (certified : a.realizes X Y f)

theorem beforeAt_iff :
    (∃ n, (beforeAt origin (fun i => (xs i).val) q s n).isSome) ↔
      q.holds events (eventAt X _ (xs 0)) (eventAt X _ (xs 1)) := by
  unfold beforeAt
  rw [complete s _ _ _ _ _ _ _ _ X xs (by intro n h; cases h)]
  exact ⟨fun h => h 0,fun h _ => h⟩

include certified in
theorem afterAt_iff :
    (∃ n, (afterAt a origin (fun i => (xs i).val) q n).isSome) ↔
      q.holds events (events.carry f (eventAt X _ (xs 0)))
        (events.carry f (eventAt X _ (xs 1))) := by
  unfold afterAt
  rw [forwards_iff a origin X Y _ _ _ _ _ _ _ (by intro n h; cases h) xs f certified]
  exact ⟨fun h => h 0,fun h _ => h⟩

include certified in
theorem separates_iff :
    events.Separates f ↔
      ∀ (r : Fin 2 → G.Index) (p : ∀ i, Fin (X.system.obj (r i)).size) (test : Test),
        (∃ n, (afterAt a r (fun i => (p i).val) test n).isSome) →
        ∃ k, (beforeAt r (fun i => (p i).val) test s k).isSome := by
  rw [events.separates_iff]
  constructor
  · intro detect r p test hit
    exact (beforeAt_iff r test X p).mpr
      (detect test _ _ ((afterAt_iff a r test X Y p f certified).mp hit))
  · intro detect test x y hit
    obtain ⟨⟨i⟩,p,rfl⟩ := events.representative X.diagram x
    obtain ⟨⟨j⟩,r,rfl⟩ := events.representative X.diagram y
    let atVertex : Fin 2 → G.Index := Fin.cases i (fun _ => j)
    let pair : ∀ b, Fin (X.system.obj (atVertex b)).size :=
      Fin.cases (motive := fun b => Fin (X.system.obj (atVertex b)).size) p.val (fun _ => r.val)
    exact (beforeAt_iff atVertex test X pair).mp
      (detect atVertex pair test ((afterAt_iff a atVertex test X Y pair f certified).mpr hit))

#print axioms beforeAt_iff
#print axioms afterAt_iff
#print axioms separates_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Table
