module

public import Mettapedia.Machines.BindingTreeEntry
public import Mettapedia.Machines.BindingTreeSupportControls

/-!
# Controls for deferred abstraction and lexical reuse
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Abstraction.Controls

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open ScopedApplication
open Mettapedia.Machines.SupportWord
open Mettapedia.Machines.Delayed.BindingTrees.Controls (Op)

abbrev Key := Nat × Nat
abbrev E := Syntax Op Key
abbrev P := Builder Op Key

def x : Key := (0,10)
def y : Key := (0,11)
def z : Key := (1,12)
def σ : Signature (Sum Op Key) where
  app := .inl .app
  role
    | .inl .app => .application
    | .inl .lam => .abstraction
    | .inl .letE => .definition
    | _ => .other
  uniqueApp := by
    intro h
    rcases h with op|k
    · cases op <;> simp
    · simp

def pair (a b : E) : E := .node (.inl .pair) (.cons 0 a (.cons 0 b .nil))
def lam (a : E) : E := .node (.inl .lam) (.cons 1 a .nil)

theorem type_matters :
    close [x] 0 (pair (free x) (free y)) = pair (.idx 0) (free y) ∧
    close [x] 0 (pair (free x) (free y)) ≠ pair (.idx 0) (.idx 0) :=
  ⟨rfl,nofun⟩

theorem shared_builder :
    let b : P := Builder.named x
    b (Frame.empty.enter [x]) = .idx 0 ∧
    b (Frame.empty.enter [y,x]) = .idx 1 ∧
    b (Frame.empty.enter [x]) ≠ b (Frame.empty.enter [y,x]) :=
  ⟨rfl,rfl,nofun⟩

theorem same_level_different_index :
    (Frame.empty.enter [x]).level x = (Frame.empty.enter [y,x]).level x ∧
    (Frame.empty.enter [x]).place x ≠ (Frame.empty.enter [y,x]).place x :=
  ⟨rfl,nofun⟩

theorem shadow :
    let frame := Frame.empty.enter [x,y,x]
    frame.place x = some 0 ∧ frame.place y = some 1 ∧
    frame.place z = none := ⟨rfl,rfl,rfl⟩

/-- Distinct source slots can name the same local. Reopening and
re-abstracting can then collapse the older slot. -/
theorem duplicate :
    let t : E := .idx 1
    close [x,x] 0 (fill [free x,free x] 0 t) = .idx 0 ∧
    close [x,x] 0 (fill [free x,free x] 0 t) ≠ t :=
  ⟨rfl,nofun⟩

theorem ambient :
    let t : E := .idx 0
    close [x] 0 t = .idx 1 ∧
    fill [free x] 0 (close [x] 0 t) = t ∧ fill [free x] 0 t ≠ t :=
  ⟨rfl,rfl,nofun⟩

theorem inner_depth :
    let t := lam (pair (free x) (.idx 0))
    let out := fill [.idx 0] 0 (close [x] 0 t)
    out = lam (pair (.idx 1) (.idx 0)) ∧ out ≠ lam (pair (.idx 0) (.idx 0)) :=
  ⟨rfl,nofun⟩

def mixed : P := Builder.node .pair
  (Builder.cons [y,z] (Builder.named x)
    (Builder.cons [x] (Builder.named x) Builder.nil))

theorem siblings :
    mixed (Frame.empty.enter [x]) =
      .node (.inl .pair) (.cons 2 (.idx 2) (.cons 1 (.idx 0) .nil)) :=
  rfl

theorem cache_hit :
    let t := pair (free x) (free x)
    close [x,y] 0 t = close [x,z,z] 0 t ∧ close [x,y] 0 t ≠ close [y,x] 0 t :=
  ⟨rfl,nofun⟩

theorem lane_collision :
    let lane : Lane Key := fun _ => 0
    separated (names lane (free (H := Op) x)) (summarize lane [y]) = false ∧
    close [y] 0 (free (H := Op) x) = free x :=
  ⟨by decide +kernel,rfl⟩

def first : P := Builder.telescope .lam [x,y] (Builder.named x)

theorem argument_order :
    ∃ t, advance σ.inspect 4 (load (σ.language.spine (first .empty) [free y,free z])) = some t ∧
      σ.language.readback t = free y ∧ σ.language.readback t ≠ free z := by
  obtain ⟨t,reached,value⟩ := Builder.enter σ (h := .lam) (args := [free y,free z])
    (keys := [x,y]) rfl rfl (Builder.named_ok x)
  refine ⟨t,reached,?_⟩
  rw [value]
  exact ⟨rfl,nofun⟩

theorem illegal_graft : graft 1 [free y] (close [x] 0 (lam (.idx 1))) = none := rfl

end Mettapedia.Machines.Delayed.BindingTrees.Abstraction.Controls

