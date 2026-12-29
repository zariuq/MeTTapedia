module

public import Mathlib.Order.FixedPoints
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Monotone modal operations with simultaneous fixed points

A block binds a whole finite vector. Its bodies can use the enclosing
registers and every newly bound register. Both the least and greatest
solutions are taken in the product order. One component is then
selected by the enclosing expression.

A change of truth values can land in a proper subset of the target
lattice. To transfer fixed points, it suffices to reflect order, commute
with the equations on the represented part, and know that all fixed
points of the target equations are representable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued

universe u v w z a b

inductive Fixpoint where
  | least
  | greatest
  deriving DecidableEq, Repr

namespace Fixpoint

variable {V : Type u} {W : Type v} [CompleteLattice V] [CompleteLattice W]

noncomputable def solve : Fixpoint → (V →o V) →o V
  | .least => OrderHom.lfp
  | .greatest => OrderHom.gfp

theorem fixed (p : Fixpoint) (F : V →o V) : F (p.solve F) = p.solve F := by
  cases p
  · exact OrderHom.map_lfp F
  · exact OrderHom.map_gfp F

/-- Order reflection is needed only on the image. No preservation of
arbitrary joins by the encoding is assumed. -/
theorem transfer (p : Fixpoint) {embed : V → W} {F : V →o V} {G : W →o W}
    (order : ∀ x y, embed x ≤ embed y ↔ x ≤ y)
    (commute : ∀ x, G (embed x) = embed (F x))
    (range : ∀ y, G y = y → ∃ x, embed x = y) :
    p.solve G = embed (p.solve F) := by
  have reflected (y : W) (fixed : G y = y) : ∃ x, embed x = y ∧ F x = x := by
    obtain ⟨x,rfl⟩ := range y fixed
    rw [commute] at fixed
    exact ⟨x,rfl,le_antisymm ((order _ _).mp fixed.le) ((order _ _).mp fixed.ge)⟩
  have represented : G (embed (p.solve F)) = embed (p.solve F) := by
    rw [commute,p.fixed]
  obtain ⟨x,eq,solution⟩ := reflected _ (p.fixed G)
  cases p with
  | least =>
    apply le_antisymm (OrderHom.lfp_le_fixed G represented)
    exact le_trans ((order _ _).mpr (OrderHom.lfp_le_fixed F solution)) eq.le
  | greatest =>
    refine le_antisymm ?_ (OrderHom.le_gfp G represented.ge)
    exact le_trans eq.ge ((order _ _).mpr (OrderHom.le_gfp F solution.ge))

end Fixpoint

/-- An alternative is a group of worlds. Some group whose members all
pass and every group with some passing member are the dual modalities. -/
inductive Mode where
  | someAll
  | everySome
  deriving DecidableEq, Repr

inductive Program (Atom : Type u) (Label : Type v) (Gate : ℕ → Type w) : ℕ → Type (max u v w)
  | atom {n} (name : Atom) : Program Atom Label Gate n
  | var {n} (i : Fin n) : Program Atom Label Gate n
  | gate {n k} (table : Gate k) (arguments : Fin k → Program Atom Label Gate n) : Program Atom Label Gate n
  | modal {n} (mode : Mode) (label : Label) (body : Program Atom Label Gate n) : Program Atom Label Gate n
  | block {n k} (mode : Fixpoint) (out : Fin k) (bodies : Fin k → Program Atom Label Gate (n+k)) :
      Program Atom Label Gate n

/-- Registers are ordered, with the most recent block appended on the right. -/
abbrev Env (X : Type z) (V : Type a) (n : ℕ) := Fin n → X → V

variable {X : Type z} {V : Type a} {W : Type b}
    {Atom : Type u} {Label : Type v} {Gate : ℕ → Type w} {n k : ℕ}

def join (outer : Env X V n) (inner : Env X V k) : Env X V (n+k) :=
  Fin.addCases outer inner

@[simp] theorem old (outer : Env X V n) (inner : Env X V k) (i : Fin n) :
    join outer inner (Fin.castAdd k i) = outer i := by simp [join]

@[simp] theorem new (outer : Env X V n) (inner : Env X V k) (i : Fin k) :
    join outer inner (Fin.natAdd n i) = inner i := by simp [join]

def change (f : V → W) (env : Env X V n) : Env X W n := fun i x => f (env i x)

theorem change_join (f : V → W) (outer : Env X V n) (inner : Env X V k) :
    change f (join outer inner) = join (change f outer) (change f inner) := by
  funext i x
  cases i using Fin.addCases <;> simp [change]

variable [CompleteLattice V]

theorem join_mono {outer outer' : Env X V n} {inner inner' : Env X V k}
    (left : outer ≤ outer') (right : inner ≤ inner') : join outer inner ≤ join outer' inner' := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa using left i
  | right i => simpa using right i

structure Model (Atom : Type u) (Label : Type v) (Gate : ℕ → Type w)
    (X : Type z) (V : Type a) [CompleteLattice V] where
  atom : Atom → X → V
  gate : ∀ {k}, Gate k → (Fin k → V) →o V
  modal : Mode → Label → (X → V) →o (X → V)
  store : V →o V

namespace Model

/-- One step of the simultaneous system, before taking a fixed point. -/
def equations (store : V →o V) (bodies : Fin k → Env X V (n+k) →o (X → V))
    (outer : Env X V n) : Env X V k →o Env X V k where
  toFun inner i x := store (bodies i (join outer inner) x)
  monotone' := fun _ _ h i x => store.monotone ((bodies i).monotone (join_mono le_rfl h) x)

noncomputable def block (mode : Fixpoint) (out : Fin k) (store : V →o V)
    (bodies : Fin k → Env X V (n+k) →o (X → V)) : Env X V n →o (X → V) where
  toFun outer := mode.solve (equations store bodies outer) out
  monotone' := by
    intro x y le
    have order : equations store bodies x ≤ equations store bodies y :=
      fun _ i s => store.monotone ((bodies i).monotone (join_mono le le_rfl) s)
    exact (mode.solve.monotone order) out

noncomputable def eval (M : Model Atom Label Gate X V) :
    {n : ℕ} → Program Atom Label Gate n → Env X V n →o (X → V)
  | _,.atom a => OrderHom.const _ (M.atom a)
  | _,.var i => ⟨fun env => env i,fun _ _ h => h i⟩
  | _,.gate g ps =>
    { toFun := fun env x => M.gate g (fun i => eval M (ps i) env x)
      monotone' := fun _ _ le x => (M.gate g).monotone fun i => (eval M (ps i)).monotone le x }
  | _,.modal m l p => (M.modal m l).comp (eval M p)
  | _,.block m j ps => block m j M.store (fun i => eval M (ps i))

end Model
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
