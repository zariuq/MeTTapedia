module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Receive
public import Mettapedia.Logic.ModalQuantaleSemantics

/-!
# Safety is a greatest fixed point on the received world's execution

The finite probes look for bad states along paths of bounded length.
Universal agreement with all of them is equivalent to the invariant,
even if the private execution branches infinitely. An inductive invariant
and a concrete path to a violation are alternative forms of evidence.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Safety

open Interface (Frames Execution)
open Worlds.Packages
open Mettapedia.Logic.ModalMuCalculus
open Mettapedia.Logic.ModalQuantaleSemantics

variable {Obj : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {X : Frames Tm Hom} {W I : Type} [DecidableEq I] {F : W → Type}
  (A : Execution X I W F) (bad : Set W)

def graph : LTS W Unit := {trans := fun x _ y => A.Moves x y}

def body : Formula Unit 2 := .conj (.var 1) (.box () (.var 0))

def Safe (w : W) := satisfies (graph A) (fun _ : Fin 1 => badᶜ) (.nu body) w

theorem always_iff (w : W) :
    Safe A bad w ↔ ∀ v, Relation.ReflTransGen A.Moves w v → v ∉ bad := by
  constructor
  · rintro ⟨P,mem,closed⟩ v run
    have inside : v ∈ P := by
      induction run with
      | refl => exact mem
      | tail _ step ih => exact (closed _ ih).2 _ step
    exact (closed v inside).1
  · intro h
    exact ⟨{v | Relation.ReflTransGen A.Moves w v},.refl,fun v reach =>
      ⟨h v reach, fun _ st => Relation.ReflTransGen.tail reach st⟩⟩

def clear : ℕ → W → Prop
  | 0, w => w ∉ bad
  | n+1, w => w ∉ bad ∧ ∀ v, A.Moves w v → clear n v

theorem all_depths (w : W) : Safe A bad w ↔ ∀ n, clear A bad n w := by
  constructor
  · rw [always_iff]
    intro safe n
    induction n generalizing w with
    | zero => exact safe w .refl
    | succ n ih =>
      exact ⟨safe w .refl, fun v h => ih v fun z r => safe z (.head h r)⟩
  · intro h
    refine ⟨{x | ∀ n, clear A bad n x},h,?_⟩
    exact fun x hx => ⟨hx 0,fun y st n => (hx (n+1)).2 y st⟩

/-- The permission uses the returned world. A different policy can
require safety of the input or an invariant of every state in the path. -/
def policy : Policy X A := fun _ _ w _ => PLift (Safe A bad w)

theorem receive_iff {Slot : Type} [DecidableEq Slot]
    (s : Receive.Outer Tm W Slot) (m : Access) (i j : Slot) (x y : W) (p : A.Path x y) :
    (∃ h : PLift (Safe A bad y), Receive.Ready s m i j
      (⟨m,x,y,p,h⟩ : Trial A (policy A bad)) y) ↔
      (extend X W).Solvable s.knowledge ∧ i ∈ s.present ∧ s.label i = .inr x ∧
        (m = .move → j ∉ s.present) ∧ ∀ n, clear A bad n y := by
  simp only [Receive.Ready,Receive.binds]
  constructor
  · rintro ⟨h,ok,⟨live,val,_,_⟩,free⟩
    exact ⟨ok,live,val,free,(all_depths ..).mp h.down⟩
  · rintro ⟨ok,live,val,free,h⟩
    exact ⟨⟨(all_depths ..).mpr h⟩,ok,⟨live,val,by simp,by simp⟩,free⟩

theorem finite [Finite W] (w : W) :
    Safe A bad w ↔ w ∈ ((Boolean.bodyOrderHom (graph A) (fun _ : Fin 1 => badᶜ)
      body (by decide) : Set W →o Set W) : Set W → Set W)^[Nat.card W] Set.univ :=
  Boolean.satisfies_nu_iff_mem_iterate_univ _ _ _ _ _

/-- A fixed point as a test is a property of the private dynamics,
independent of a proof search bound. -/
theorem invariant {P : Set W} (good : ∀ w ∈ P, w ∉ bad)
    (step : ∀ w ∈ P, ∀ v, A.Moves w v → v ∈ P) (w : W) (h : w ∈ P) :
    Safe A bad w :=
  ⟨P,h,fun x hx => ⟨good x hx,step x hx⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Safety
