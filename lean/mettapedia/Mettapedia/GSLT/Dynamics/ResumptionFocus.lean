module

public import Mettapedia.GSLT.Dynamics.ResumptionAlgebra

/-!
# A focus in a free computation is not the selected continuation

A frame retains exactly the other responses. A handler can precompute
their meanings and propagate a changed subtree up the spine. Discarding
the frame instead executes one alternative and forgets its siblings.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ResumptionFocus
open ResumptionAlgebra
open ResumptionAlgebra (pure bind)

universe u v w z
structure Frame (A : Type u) (O : A → Type v) (X : Type w) where
  action : A
  selected : O action
  siblings : {i : O action // i ≠ selected} → X

variable {A : Type u} {O : A → Type v} {X : Type w} {Y : Type z}

def Frame.map (f : X → Y) (frame : Frame A O X) : Frame A O Y :=
  ⟨frame.action, frame.selected, f ∘ frame.siblings⟩

def remove (a : A) (next : O a → X) (i : O a) : Frame A O X :=
  ⟨a,i,fun j => next j.val⟩

variable [∀ a, DecidableEq (O a)]

def fill (frame : Frame A O X) (x : X) (i : O frame.action) : X :=
  if h : i = frame.selected then x else frame.siblings ⟨i,h⟩

theorem restore (a : A) (next : O a → X) (i : O a) :
    fill (remove a next i) (next i) = next := by
  funext j
  change O a at j
  by_cases e : j = i <;> simp [fill,remove,e]

theorem map_fill (f : X → Y) (frame : Frame A O X) (x : X) :
    fill (frame.map f) (f x) = f ∘ fill frame x := by
  funext j
  change O frame.action at j
  by_cases e : j = frame.selected <;> simp [fill,Frame.map,Function.comp_apply,e]

def ascend (op : (a : A) → (O a → X) → X) (z : List (Frame A O X)) (x : X) :=
  z.foldl (fun v frame => op frame.action (fill frame v)) x

theorem compose (op : (a : A) → (O a → X) → X) (x : X)
    (inner outer : List (Frame A O X)) :
    ascend op (inner ++ outer) x = ascend op outer (ascend op inner x) :=
  List.foldl_append

theorem transport (f : X → Y) (op : (a : A) → (O a → X) → X)
    (target : (a : A) → (O a → Y) → Y)
    (law : ∀ a g, f (op a g) = target a (f ∘ g))
    (z : List (Frame A O X)) (x : X) :
    f (ascend op z x) = ascend target (z.map (Frame.map f)) (f x) := by
  induction z generalizing x with
  | nil => rfl
  | cons frame tail ih =>
    simp only [ascend, List.foldl_cons, List.map_cons] at ih ⊢
    rw [ih,law,map_fill]
    rfl

abbrev Spine (A : Type u) (O : A → Type v) (X : Type w) :=
  List (Frame A O (Computation A O X))

theorem plug (a : A) (next : O a → Computation A O X) (i : O a) (z : Spine A O X) :
    ascend perform (remove a next i :: z) (next i) =
      ascend perform z (perform a next) := by
  change ascend perform z (perform a (fill (remove a next i) (next i))) = _
  rw [restore]

theorem evaluate (ret : X → Y) (op : (a : A) → (O a → Y) → Y)
    (z : Spine A O X) (subtree : Computation A O X) :
    fold ret op (ascend perform z subtree) =
    ascend op (z.map (Frame.map (fold ret op))) (fold ret op subtree) :=
  transport (fold ret op) perform op (fun _ _ => rfl) z subtree

theorem substitute (z : Spine A O X) (subtree : Computation A O X)
    (k : X → Computation A O Y) :
    bind (ascend perform z subtree) k =
      ascend perform (z.map (Frame.map (fun p => bind p k))) (bind subtree k) :=
  evaluate k perform z subtree

/-- Two alternatives share their selected child but not their sibling. -/
theorem child_not_whole :
    let plus := fun _ : Unit => fun k : Bool → ℕ => k false + k true
    let a := fun x : Bool => if x then 1 else 0
    let b := fun x : Bool => if x then 2 else 0
    a false = b false ∧
      ascend (O := fun _ => Bool) plus [remove () a false] (a false) ≠
        ascend (O := fun _ => Bool) plus [remove () b false] (b false) := by
  decide +kernel

end Mettapedia.GSLT.Dynamics.ResumptionFocus
