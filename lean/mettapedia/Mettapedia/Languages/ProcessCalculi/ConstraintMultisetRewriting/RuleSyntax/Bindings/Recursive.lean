module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Locality
public import Mathlib.Order.FixedPoints

/-!
# Receiving worlds of the same language

A world is a value with a live presentation. The additional request
`inside` asks the very same system for one private publication on a
received value. Its answers occur positively. A continuation can inspect
such an answer and ask further questions, including about worlds that it
just constructed. There is no hierarchy of types indexed by depth.

Every answered request program has finite evidence even when its branching
is infinite. Consequently taking the union of the finite approximations
gives the least fixed point of the actual publication operator. This
semantics does not infer a negative answer from a finite cutoff.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Recursive

open Interface (Frames)
open LocalProgram (Questions Policy issued execute)
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe uO uOp uSite uArg
variable {W : Type}

/-- Native services are independent of the private transition relation.
The `inside` request is the only recursive occurrence. -/
inductive Call (W : Type) (Base : Type → Type → Type uOp) :
    Type → Type → Type (max 1 uOp)
  | base {A B} : Base A B → Call W Base A B
  | inside : Call W Base W W

abbrev Relation (W : Type) := W → W → Prop

variable {Obj : Type uO} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {O Q : Type} {Base : Obj → Type → Type → Type uOp}

abbrev Service (W : Type) (Base : Obj → Type → Type → Type uOp) (a : Obj) :=
  Call W (Base a)

structure Model (W : Type) (Base : Obj → Type → Type → Type uOp)
    (Tm : Obj → Type) (Hom : Obj → Obj → Type) (O Q : Type) where
  expose : W → Snapshot Tm O Q
  Site : Obj → Type uSite
  Input : Obj → Type uArg
  localService : ∀ a, Meaning (Base a)
  code : ∀ a, Site a → Input a →
    Adaptive.Program (Questions Tm O Q (Service W Base) a) (Change Tm Hom O Q a)
  prior : ∀ a, Site a → Q

variable (M : Model W Base Tm Hom O Q)

def serve (r : Relation W) (a : Obj) : Meaning (Service W Base a) := fun op =>
  match op with
  | .base c => M.localService a c
  | .inside => r

def atRelation (r : Relation W) : LocalProgram.System (Service W Base) Tm Hom O Q where
  Site := M.Site
  Input := M.Input
  service := serve M r
  code := M.code
  prior := M.prior

variable [DecidableEq O] (X : Frames Tm Hom) (P : Policy Tm Q)

/-- A private result has to be represented by the actual live state of
the new value. The contents of unoccupied slots can differ. -/
def layer (r : Relation W) (x y : W) : Prop :=
  ∃ t, (execute X P (atRelation M r)).Moves (M.expose x) t ∧ Locality.Same t (M.expose y)

def authorized (r : Relation W) (s : Snapshot Tm O Q) :=
  @Adaptive.admits (Questions Tm O Q (Service W Base) s.frame)
    (Access.meaning (serve M r s.frame) (Access.atCut s))

theorem response_mono {r t : Relation W} (le : r ≤ t) (s : Snapshot Tm O Q)
    (q : Adaptive.Request (Questions Tm O Q (Service W Base) s.frame)) (b : q.Reply) :
    authorized M r s q b → authorized M t s q b := by
  obtain ⟨op,x⟩ := q
  cases op with
  | slot | region | knowledge => exact id
  | call c =>
    cases c with
    | base => exact id
    | inside => exact le x b

theorem layer_mono : Monotone (layer M X P) := by
  intro r t le x y h
  obtain ⟨u,move,eq⟩ := h
  obtain ⟨i,arg,log,p,⟨tree,proof⟩,ok,law,out⟩ := (LocalProgram.produces ..).mp move
  refine ⟨u,(LocalProgram.produces ..).mpr ⟨i,arg,log,p,⟨tree,?_⟩,ok,law,out⟩,eq⟩
  exact fun q member => response_mono M le _ q.1 q.2 (proof q member)

def stage : ℕ → Relation W
  | 0 => ⊥
  | n+1 => layer M X P (stage n)

theorem growing : Monotone (stage M X P) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih => exact layer_mono M X P ih

def Step : Relation W := fun x y => ∃ n, stage M X P n x y

theorem below (n : ℕ) : stage M X P n ≤ Step M X P := fun _ _ h => ⟨n,h⟩

/-- A fixed finite path of the actual adaptive computation only uses
finitely many approvals from a recursive service. -/
theorem finite_support (s : Snapshot Tm O Q)
    (log : Adaptive.History (Questions Tm O Q (Service W Base) s.frame))
    (ok : Available (authorized M (Step M X P) s) log) :
    ∃ n, Available (authorized M (stage M X P n) s) log := by
  induction log with
  | nil => exact ⟨0,fun _ h => nomatch h⟩
  | cons e rest ih =>
    obtain ⟨q,b⟩ := e
    obtain ⟨first,tail⟩ := (available_cons ..).mp ok
    obtain ⟨n,hs⟩ := ih tail
    have single : ∃ k, authorized M (stage M X P k) s q b := by
      obtain ⟨op,x⟩ := q
      cases op with
      | slot | region | knowledge => exact ⟨0,first⟩
      | call c =>
        cases c with
        | base => exact ⟨0,first⟩
        | inside => exact first
    obtain ⟨k,hk⟩ := single
    refine ⟨max n k,(available_cons ..).mpr ⟨?_,?_⟩⟩
    · exact response_mono M (growing M X P (le_max_right n k)) s q b hk
    · exact fun a h => response_mono M (growing M X P (le_max_left n k)) s a.1 a.2 (hs a h)

theorem unfold (x y : W) : Step M X P x y ↔ layer M X P (Step M X P) x y := by
  constructor
  · rintro ⟨_|n,h⟩
    · exact False.elim h
    · exact layer_mono M X P (below M X P n) x y h
  · rintro ⟨u,move,eq⟩
    obtain ⟨i,arg,log,p,⟨tree,proof⟩,ok,law,out⟩ := (LocalProgram.produces ..).mp move
    obtain ⟨n,good⟩ := finite_support M X P (M.expose x) log proof
    exact ⟨n+1,u,(LocalProgram.produces ..).mpr ⟨i,arg,log,p,⟨tree,good⟩,ok,law,out⟩,eq⟩

theorem least {r : Relation W} (closed : layer M X P r ≤ r) : Step M X P ≤ r := by
  rintro x y ⟨n,h⟩
  suffices sub : stage M X P n ≤ r from sub x y h
  clear h
  induction n with
  | zero => exact bot_le
  | succ n ih => exact (layer_mono M X P ih).trans closed

def operator : Relation W →o Relation W := ⟨layer M X P,layer_mono M X P⟩

theorem least_fixed_point : Step M X P = (operator M X P).lfp := by
  apply le_antisymm
  · exact least M X P (OrderHom.map_lfp (operator M X P)).le
  · exact OrderHom.lfp_le (operator M X P) (fun x y h => (unfold M X P x y).mpr h)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Recursive
