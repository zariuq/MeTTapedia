module

public import Mettapedia.GSLT.Control.EvaluationStrategyNeed
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ChoiceProjection

/-!
# Removing the order of demanded fields

An order constrains when each field may step. Its relaxation admits any
demanded field. It keeps both the required values for root contraction
and the set of fields. A blocked earlier operand can hide an active
sibling, so completeness requires a progress condition.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperandInterleaving

open Mettapedia.Logic.Relation.StrategyNeed
open Mettapedia.GSLT.InevitableObservation
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling

variable {V : TermView} (fields : V.Con → List ℕ) (value : V.Term → Prop)
    (fire : V.Term → V.Term → Prop)

def ready (t : V.Term) :=
  ∀ c args, V.view t = some (c,args) → ∀ q ∈ fields c, ∃ v, args[q]? = some v ∧ value v

inductive Step (ordered : Bool) : V.Term → V.Term → Prop where
  | root {t u} : ready fields value t → fire t u → Step ordered t u
  | visit {c : V.Con} {args : List V.Term} {i q : ℕ} {x y : V.Term} :
      (fields c)[i]? = some q →
      (ordered = true → ∀ j < i, ∀ k, (fields c)[j]? = some k →
        ∃ v, args[k]? = some v ∧ value v) →
      args[q]? = some x → Step ordered x y →
      Step ordered (V.build c args) (V.build c (args.set q y))

/-- The head-value instance agrees with declaration lowering. The
general step also accepts recursive value tests. -/
theorem ordered_iff [DecidableEq V.Con] (d : Declaration V) (x y : V.Term) :
    Step d.strict (fun t => d.isValue t = true) fire true x y ↔
      d.Lowered fire x y := by
  constructor
  · intro step
    induction step with
    | root ok move => exact .rule ok move
    | visit slot earlier found _ ih => exact .congruence slot (earlier rfl) found ih
  · intro step
    induction step with
    | rule ok move => exact .root ok move
    | congruence slot earlier found _ ih => exact .visit slot (fun _ => earlier) found ih

theorem included : IsStrategy (Step fields value fire true) (Step fields value fire false) := by
  intro t u step
  induction step with
  | root ok move => exact .root ok move
  | visit slot _ found _ ih => exact .visit slot (by simp) found ih

theorem compatible (ordered : Bool) :
    IsStrategy (Step fields value fire ordered) (Declaration.Compatible (V := V) fire) := by
  intro t u step
  induction step with
  | root _ move => exact .root move
  | visit _ _ found _ ih => exact .argument found ih

/-- Two steps wholly inside distinct operands commute. The hypotheses
exclude steps that also update the surrounding term or a shared store. -/
theorem diamond {c : V.Con} {args : List V.Term} {i j q r : ℕ} {x x' y y' : V.Term}
    (left : (fields c)[i]? = some q) (right : (fields c)[j]? = some r)
    (distinct : q ≠ r) (atX : args[q]? = some x) (atY : args[r]? = some y)
    (u : Step fields value fire false x x') (v : Step fields value fire false y y') :
    ∃ z, Step fields value fire false (V.build c (args.set q x')) z ∧
         Step fields value fire false (V.build c (args.set r y')) z := by
  refine ⟨V.build c ((args.set q x').set r y'),?_,?_⟩
  · exact .visit right (by simp) ((List.getElem?_set_ne distinct).trans atY) v
  · rw [List.set_comm x' y' distinct]
    exact .visit left (by simp) ((List.getElem?_set_ne distinct.symm).trans atX) u

/-- Each demanded child is present and in the region. A child that
is not a value has a move in the relaxed semantics. -/
def Serviceable (region : Set V.Term) :=
  ∀ c args, V.build c args ∈ region → ∀ q ∈ fields c,
    ∃ v, args[q]? = some v ∧ v ∈ region ∧
      (value v ∨ ∃ u, Step fields value fire false v u)

theorem enabled {region : Set V.Term} (safe : Serviceable fields value fire region)
    (t : V.Term) (inside : t ∈ region) (active : ∃ u, Step fields value fire false t u) :
    ∃ u, Step fields value fire true t u := by
  classical
  induction t using (measure V.size).wf.induction with
  | h t ih =>
    obtain ⟨_,move⟩ := active
    cases move with
    | root ok step => exact ⟨_,.root ok step⟩
    | @visit c args i q x y slot _ found child =>
      let can (j : ℕ) := ∃ k v w, (fields c)[j]? = some k ∧ args[k]? = some v ∧
        Step fields value fire false v w
      have present : ∃ j, can j := ⟨i,q,x,y,slot,found,child⟩
      obtain ⟨k,v,w,pos,read,inner⟩ := Nat.find_spec present
      obtain ⟨_,same,inRegion,_⟩ := safe c args inside k (List.mem_of_getElem? pos)
      obtain rfl := Option.some.inj (same.symm.trans read)
      have smaller := V.size_arg (V.view_build c args) (List.mem_of_getElem? read)
      obtain ⟨z,next⟩ := ih _ smaller inRegion ⟨w,inner⟩
      refine ⟨_,.visit pos ?_ read next⟩
      intro _ j prior index hit
      obtain ⟨u,atU,_,result⟩ := safe c args inside index (List.mem_of_getElem? hit)
      refine ⟨u,atU,result.resolve_right ?_⟩
      rintro ⟨u',e⟩
      exact Nat.find_min present prior ⟨index,u,u',hit,atU,e⟩

def restrict (region : Set V.Term) (ordered : Bool) (x y : ↥region) :=
  Step fields value fire ordered x.val y.val

variable {region : Set V.Term}

theorem restricts :
    IsStrategy (restrict fields value fire region true) (restrict fields value fire region false) :=
  fun e => included fields value fire e

theorem complete (safe : Serviceable fields value fire region)
    (closed : ∀ x ∈ region, ∀ y, Step fields value fire false x y → y ∈ region) :
    Complete (restrict fields value fire region true) (restrict fields value fire region false) := by
  intro x stopped y move
  obtain ⟨z,e⟩ := enabled fields value fire safe x x.property ⟨y.val,move⟩
  exact stopped ⟨z,closed _ x.property z (included fields value fire e)⟩ e

/-- With progress of demanded children, the earliest and latest
witnesses test whether imposing the order changes any deadline. -/
theorem deadlines_iff (safe : Serviceable fields value fire region)
    (closed : ∀ x ∈ region, ∀ y, Step fields value fire false x y → y ∈ region) (goal : ↥region → Prop) :
    let serial := restrict fields value fire region true
    let any := restrict fields value fire region false
    ((∀ n x, MayWithin serial goal n x ↔ MayWithin any goal n x) ∧
      ∀ n x, Within serial goal n x ↔ Within any goal n x) ↔
      Projection.first any serial goal ∧ Projection.last any serial goal := by
  have sub : IsStrategy (restrict fields value fire region true) (restrict fields value fire region false) :=
    restricts fields value fire
  exact and_congr (Projection.may_iff sub)
    (Projection.must_iff sub (complete fields value fire safe closed))

/-- An active operand behind a blocked first operand is the smallest
counterexample to completeness without a progress hypothesis. -/
theorem hidden_move {c : V.Con} (order : fields c = [0,1]) {x y z : V.Term}
    (pending : ¬value x) (blocked : ∀ v, ¬Step fields value fire true x v)
    (active : Step fields value fire false y z) :
    Step fields value fire false (V.build c [x,y]) (V.build c [x,z]) ∧
      ∀ v, ¬Step fields value fire true (V.build c [x,y]) v := by
  refine ⟨Step.visit (i := 1) (q := 1) (by simp [order]) (by simp) rfl active,?_⟩
  intro v move
  generalize eq : V.build c [x,y] = t at move
  cases move with
  | root ok _ =>
    rw [← eq] at ok
    obtain ⟨u,h,done⟩ := ok c [x,y] (V.view_build ..) 0 (by simp [order])
    exact pending (Option.some.inj h ▸ done)
  | @visit a args i q u w slot earlier found child =>
    have same := congrArg V.view eq
    rw [V.view_build,V.view_build] at same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
    cases i with
    | zero =>
      have atZero : 0 = q := Option.some.inj (by simpa [order] using slot)
      subst q
      obtain rfl := Option.some.inj found
      exact blocked w child
    | succ i =>
      obtain ⟨u,h,done⟩ := earlier rfl 0 (Nat.zero_lt_succ i) 0 (by simp [order])
      exact pending (Option.some.inj h ▸ done)

end Mettapedia.GSLT.Control.OperandInterleaving
