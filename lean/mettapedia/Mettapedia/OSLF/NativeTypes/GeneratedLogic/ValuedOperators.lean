module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedModal

/-!
# Scalar operations in a simultaneous system

Constants and unary and binary monotone operations give tables of arity
zero, one and two. A single bound variable has the scalar fixed-point
semantics of the surrounding world lattice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued

universe u v w z a b

variable {X : Type z} {V : Type a} {Atom : Type u} {Label : Type v} {n : ℕ}

abbrev Term (Atom : Type u) (Label : Type v) (V : Type a) [Preorder V] :=
  Program Atom Label (Gate V)

section Gates

variable [Preorder V]

def constant (v : V) : Term Atom Label V n :=
  .gate (k := 0) (OrderHom.const _ v) Fin.elim0

def unary (f : V → V) (mono : Monotone f) (p : Term Atom Label V n) : Term Atom Label V n :=
  .gate (k := 1) ⟨fun x => f (x 0),fun _ _ h => mono (h 0)⟩ (fun _ => p)

def binary (f : V → V → V) (mono : ∀ {a b c d}, a ≤ b → c ≤ d → f a c ≤ f b d)
    (p q : Term Atom Label V n) : Term Atom Label V n :=
  .gate (k := 2) ⟨fun x => f (x 0) (x 1),fun _ _ h => mono (h 0) (h 1)⟩
    (Fin.cons p (fun _ => q))

end Gates

variable [CompleteLattice V]
    (groups : Frame Label X) (atom : Atom → X → V)

theorem constant_eval (v : V) (env : Env X V n) :
    (valued groups atom).eval (constant v) env = fun _ => v := by
  rw [constant,Model.eval]
  rfl

theorem unary_eval (f : V → V) (mono : Monotone f) (p : Term Atom Label V n) (env : Env X V n) :
    (valued groups atom).eval (unary f mono p) env =
      fun x => f ((valued groups atom).eval p env x) := by
  rw [unary,Model.eval]
  rfl

theorem binary_eval (f : V → V → V) (mono : ∀ {a b c d}, a ≤ b → c ≤ d → f a c ≤ f b d)
    (p q : Term Atom Label V n) (env : Env X V n) :
    (valued groups atom).eval (binary f mono p q) env = fun x =>
      f ((valued groups atom).eval p env x) ((valued groups atom).eval q env x) := by
  rw [binary,Model.eval]
  rfl

theorem modal_eval (mode : Mode) (l : Label) (p : Term Atom Label V n) (env : Env X V n) :
    (valued groups atom).eval (.modal mode l p) env =
      aggregate mode (groups l) ((valued groups atom).eval p env) := by
  rw [Model.eval]
  rfl

def push (env : Env X V n) (f : X → V) : Env X V (n+1) :=
  join env (fun _ : Fin 1 => f)

def scalar (p : Env X V (n+1) →o (X → V)) (env : Env X V n) :
    (X → V) →o (X → V) where
  toFun x := p (push env x)
  monotone' := fun _ _ h => p.monotone (join_mono le_rfl (fun _ => h))

theorem single_block (mode : Fixpoint) (p : Term Atom Label V (n+1)) (env : Env X V n) :
    (valued groups atom).eval (.block mode (0 : Fin 1) (fun _ => p)) env =
      mode.solve (scalar ((valued groups atom).eval p) env) := by
  let body := (valued groups atom).eval p
  let F := scalar body env
  let G := Model.equations (OrderHom.id : V →o V) (fun _ : Fin 1 => body) env
  let one : (X → V) → Env X V 1 := fun x _ => x
  have reflect (x y : X → V) : one x ≤ one y ↔ x ≤ y := ⟨fun h => h 0,fun h _ => h⟩
  have commute (x : X → V) : G (one x) = one (F x) := rfl
  have range (z : Env X V 1) (_ : G z = z) : ∃ v, one v = z :=
    ⟨z 0,funext fun i => congrArg z (Subsingleton.elim 0 i)⟩
  rw [Model.eval]
  exact congrFun (mode.transfer reflect commute range) 0

/-- A single group is the whole accessible region. -/
theorem one_group (s : X → Set X) (x : X) (f : X → V) :
    aggregate .someAll (fun y => {s y}) f x = ⨅ y : s x, f y.val := by
  change (⨆ c : ({s x} : Set (Set X)), ⨅ y : c.val, f y.val) = _
  apply le_antisymm
  · apply iSup_le
    rintro ⟨c,h⟩
    cases Set.mem_singleton_iff.mp h
    exact le_rfl
  · exact le_iSup_of_le (⟨s x,rfl⟩ : ({s x} : Set (Set X))) le_rfl

theorem one_group_dual (s : X → Set X) (x : X) (f : X → V) :
    aggregate .everySome (fun y => {s y}) f x = ⨆ y : s x, f y.val := by
  change (⨅ c : ({s x} : Set (Set X)), ⨆ y : c.val, f y.val) = _
  apply le_antisymm
  · exact iInf_le_of_le (⟨s x,rfl⟩ : ({s x} : Set (Set X))) le_rfl
  · apply le_iInf
    rintro ⟨c,h⟩
    cases Set.mem_singleton_iff.mp h
    exact le_rfl

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
