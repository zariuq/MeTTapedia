module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofTransport
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofDetection

/-!
# Comparing actions on proof positions at a common stage

Two representatives can send the same proof to different receiving
objects. Transport the entire requested family by each representative,
then ask the diagram reader for one cone on which all the corresponding
positions coincide. A finite miss makes no assertion about future cones.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Table

open _root_.CategoryTheory
open PresentedRoutes (NamedGraph DiagramReader)
open PresentedRoutes.NamedGraph.Selection (LocalMaps)

variable {V W S T E D : Type} [DecidableEq V] [DecidableEq W]
    {source : DiagramReader S E equality} {target : DiagramReader T D equality}
    {G : NamedGraph V E} {H : NamedGraph W D}
    {s : G.Selection source} {t : H.Selection target} (a b : LocalMaps s t)

namespace Agreement

variable {n : Nat} (origin : Fin n → G.Index)

def pair {α : Type} (x y : Fin n → α) : Bool × Fin n → α
  | (false,i) => x i
  | (true,i) => y i

abbrev destinations := pair (a.destination ∘ origin) (b.destination ∘ origin)

variable (sites : List H.Index) (nonempty : sites ≠ []) (links : List Nat)
    (inside : ∀ i, destinations a b origin i ∈ sites.toFinset)

/-- The same cone is used for both images and every comparison. -/
def compareAt (slots : Fin n → Nat) (rank : Nat) := do
  let left ← transferAll a origin slots
  let right ← transferAll b origin slots
  answer t sites nonempty links (destinations a b origin) inside (pair left right)
    (fun i => (false,i)) (fun i => (true,i)) (fun _ => .same) rank

variable (X : s.Accepted) (Y : t.Accepted)
  {f g : X.diagram.value ⟶ Y.diagram.value}
  (first : a.realizes X Y f) (second : b.realizes X Y g)

include first second in
theorem compareAt_iff (good : H.presentation.Inside sites.toFinset links)
    (xs : ∀ i, Fin (X.system.obj (origin i)).size) :
    (∃ rank, (compareAt a b origin sites nonempty links inside (fun i => (xs i).val) rank).isSome) ↔
      ∀ i, events.carry f (eventAt X _ (xs i)) = events.carry g (eventAt X _ (xs i)) := by
  obtain ⟨ys,sent,acts⟩ := deliver a origin X Y f first xs
  obtain ⟨zs,other,acts'⟩ := deliver b origin X Y g second xs
  let joint : ∀ i, Fin (Y.system.obj (destinations a b origin i)).size
    | (false,i) => ys i
    | (true,i) => zs i
  have eq : pair (fun i => (ys i).val) (fun i => (zs i).val) = fun i => (joint i).val := by
    funext ⟨flag,i⟩
    cases flag <;> rfl
  simp only [compareAt,sent,other,bind,Option.bind_some,eq,← acts,← acts']
  exact complete t sites nonempty links (destinations a b origin) inside
    (fun i : Fin n => (false,i)) (fun i => (true,i)) (fun _ => .same) Y joint good

/-- A source table may be empty. Its two destinations still form a
nonempty request for a common receiving stage. -/
def compareTable (i : G.Index) (size : Nat) :=
  compareAt a b (fun _ : Fin size => i) [a.destination i,b.destination i]
    (by simp) [] (by rintro ⟨flag,k⟩; cases flag <;> simp [destinations,pair]) Fin.val

include first second in
theorem equal_iff :
    f = g ↔ ∀ i, ∃ rank, (compareTable a b i (X.system.obj i).size rank).isSome := by
  rw [proof_images_iff]
  constructor
  · intro h i
    unfold compareTable
    exact (compareAt_iff a b _ _ _ _ _ X Y first second (by intro k hk; cases hk)
      (fun j : Fin (X.system.obj i).size => j)).mpr (h (G.presentation.project.obj i))
  · intro h
    rintro ⟨i⟩
    have result := h i
    unfold compareTable at result
    exact (compareAt_iff a b _ _ _ _ _ X Y first second (by intro k hk; cases hk)
      (fun j : Fin (X.system.obj i).size => j)).mp result

#print axioms compareAt_iff
#print axioms equal_iff

end Agreement
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Table
