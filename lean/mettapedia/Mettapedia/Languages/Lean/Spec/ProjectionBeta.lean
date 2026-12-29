module

public import Mettapedia.Languages.Lean.Spec.ProjectionWalk
public import Mettapedia.Languages.Lean.Spec.ApplicationSpine

/-!
# Computing a selected projection

In the constructor application the earlier arguments are actual values.
In the field type they are projections. The selected value must have
the requested type, with an explicit conversion when those two types
are spelled differently.

The typed argument walk supplies both the application and the selected
argument. The receiver uses the very same selection as congruence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProjectionBeta

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)
open Expr FieldGuard ProjectionWalk

variable {E : Env} {eqs : Equation → Prop} {safety : DefinitionSafety} {Γ : List LocalDecl}
    {s t a b u v x : Expr} {args params fields indices : List Expr}
    {k n U : Nat} {owner : Name} {r : Check.StructRec} {ls us : List VLevel}

/-- The domain of the selected argument is obtained by opening exactly
the preceding binders. -/
theorem argument {G : Guard} (steps : Through G k s args t) (hit : args[n]? = some v) :
    ∃ a b, Parameters s (args.take n) (.forallE a b) ∧ G (k + n) v a b := by
  induction steps generalizing n with
  | stop => simp at hit
  | @enter k _ _ _ _ _ h _ ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hit
      subst v
      exact ⟨_, _, .start, h⟩
    | succ i =>
      obtain ⟨a, b, before, ok⟩ := ih (n := i) hit
      exact ⟨a, b, .apply before, by rw [show k + (i + 1) = k + 1 + i by omega]; exact ok⟩

def arguments (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety)
    (Γ : List LocalDecl) : Guard :=
  fun _ v a _ => Instances E eqs safety Γ v v a

/-- Substitution keeps the same ordered occurrences and reopens the
codomain at the substituted value. -/
theorem specialize (steps : Through (arguments E eqs safety Γ) k s args t)
    (good : ∀ l ∈ us, l.WF U) :
    Through (fun _ v a _ => TypedDefEq true .semEqZero E eqs U safety
      (Γ.map (LocalDecl.instL us)) v v a) k (s.instL us) (args.map (Expr.instL us)) (t.instL us) := by
  induction steps with
  | stop => exact .stop
  | @enter j a b v vs t h _ ih =>
    rw [instL, List.map_cons]
    refine .enter (h U us good) ?_
    rw [instL_inst] at ih
    exact ih

theorem spine {R : Expr → Expr → Expr → Prop}
    (steps : Through (fun _ v a _ => R v v a) k s args t) : ApplicationSpine R s args args t := by
  induction steps with
  | stop => exact .nil
  | enter h _ ih => exact .arg h ih

theorem applied (steps : Through (arguments E eqs safety Γ) k s args t)
    (head : Instances E eqs safety Γ x x s) :
    Instances E eqs safety Γ (x.appN args) (x.appN args) t := by
  intro U us good
  rw [instL_appN]
  exact (spine (R := TypedDefEq true .semEqZero E eqs U safety (Γ.map (LocalDecl.instL us)))
    (specialize steps good)).apply (head U us good)

theorem constant {ci : ConstInfo} (lookup : E.lookup owner = some ci)
    (permitted : constAllowed safety ci) (scope : ci.type.LevelWF ci.uvars)
    (count : ls.length = ci.uvars) :
    Instances E eqs safety Γ (.const owner ls) (.const owner ls) (ci.type.instL ls) := by
  intro U us good
  rw [instL, instL_instL]
  have levels : ∀ l ∈ ls.map (VLevel.inst us), l.WF U := by
    intro l mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact VLevel.WF.inst good
  have same (xs : List VLevel) : List.Forall₂ (· ≈ ·) xs xs := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons rfl ih
  exact .constDF lookup permitted scope levels levels (by rw [List.length_map, count]) (same _)

/-- Conversion at the occurrence, where the actual earlier arguments
and the earlier projections can have different expressions. -/
def Agrees (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety)
    (Γ : List LocalDecl) (a t : Expr) :=
  a = t ∨ ∃ l, Instances E eqs safety Γ a t (.sort l)

theorem Agrees.cast (same : Agrees E eqs safety Γ a t)
    (value : Instances E eqs safety Γ v v a) : Instances E eqs safety Γ v v t := by
  rcases same with rfl | ⟨l, equal⟩
  · exact value
  intro U us good
  exact .defeqDF (equal U us good) (value U us good)

/-- No typing assumption on the application or its projection is
required. They are assembled from the authorized constructor, the
typed arguments, the type of the family and the selected field. -/
theorem compute (record : Check.structRec? E owner = some r)
    (permitted : ∀ ci, E.lookup r.ctorNm = some ci → constAllowed safety ci)
    (np : params.length = r.nP) (nf : fields.length = r.nF) (ni : indices.length = r.nI)
    (ti : ls.length = r.indU) (ci : ls.length = r.ctorU)
    (ctorScope : r.ctorTy.LevelWF r.ctorU)
    (typed : Instances E eqs safety Γ
      ((Expr.const owner ls).appN (params ++ indices))
      ((Expr.const owner ls).appN (params ++ indices)) (.sort (r.lT.inst ls)))
    (steps : Through (arguments E eqs safety Γ) 0 (r.ctorTy.instL ls) (params ++ fields)
      ((Expr.const owner ls).appN (params ++ indices)))
    (hit : fields[n]? = some v)
    (sel : Reads (Allowed E eqs safety Γ (r.lT.inst ls)) owner
      ((Expr.const r.ctorNm ls).appN (params ++ fields)) params n (r.ctorTy.instL ls) t)
    (agree : ∀ a b, Parameters (r.ctorTy.instL ls) (params ++ fields.take n) (.forallE a b) →
      Agrees E eqs safety Γ a t) :
    Instances E eqs safety Γ (.proj owner n ((Expr.const r.ctorNm ls).appN (params ++ fields))) v t := by
  obtain ⟨_, _, _, _, _, lookup, ctor, _, width⟩ := Check.structRec?_sound record
  have hn : n < r.nF := nf ▸ (List.getElem?_eq_some_iff.mp hit).1
  have pos : (params ++ fields)[r.nP + n]? = some v := by
    rw [← np, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hit]
  have app := applied steps (constant ctor (permitted _ ctor) ctorScope ci)
  have project := ProjectionWalk.project record hn np ni ti ci ctorScope typed app sel
  obtain ⟨a, b, before, ok⟩ := argument steps pos
  rw [← np, List.take_length_add_append] at before
  have value := (agree a b before).cast ok
  intro U us good
  obtain ⟨ts, ds, bs, nr, nd, nb, first, head, next, prior, _⟩ := (specialize steps good).entries
  rw [instL, instL_appN, instL]
  have len : ((params ++ fields).map (Expr.instL us)).length = r.nP + r.nF := by
    rw [List.length_map, List.length_append, np, nf]
  rw [len] at nr nd nb head next prior
  have typedProj := project U us good
  rw [instL, instL_appN, instL] at typedProj
  rw [instL_instL] at first
  refine .projBeta rfl lookup ctor width (by rw [List.length_map, ci]) hn len ?_
    nr nd nb first (fun k => head k.val k.isLt) (fun k => next k.val k.isLt)
    (fun k => prior k.val k.isLt) typedProj (value U us good)
  rw [List.getElem?_map, pos]
  rfl

end Mettapedia.Languages.Lean.Spec.ProjectionBeta
