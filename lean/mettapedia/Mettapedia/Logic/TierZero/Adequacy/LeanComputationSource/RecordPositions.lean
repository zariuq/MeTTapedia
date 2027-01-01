module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypedProjection
public import Mettapedia.Languages.Lean.Spec.Versions.ContextAction

/-!
# Comparing fields of a variable by instantiating its receiver

For a constructor with a dependent parameter prefix and any number
of independent fields of a common type, two positions agree on all
receivers exactly when the positions coincide or all values of the
field type agree. The comparison is judgmental. A proof field may
identify different positions.

The constructor, projection permission and projection computation
are those of the selected revision. No structure eta rule is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordPositions

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Check (StructRec)
open ProjectionWalk (Through Select Reads Parameters)
open TypedProjection (Row Typed Allowed)
open RecordEta (typeOf)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

variable {t : Theory} {U i j k n : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {owner : Name} {r : StructRec} {ls : List VLevel} {ps is vs : List Expr}
    {A R C x y p : Expr}

local notation "J" => Revision.Derives t U s

def tail (A R : Expr) : Nat → Expr
  | 0 => R
  | n+1 => .forallE A (tail A R n).lift

theorem take_argument (A R v : Expr) (n : Nat) :
    (tail A R n).lift.inst v = tail A R n := Expr.inst_lift_self ..

theorem supplied (size : vs.length = n) (typed : ∀ a ∈ vs, J Γ a a A) :
    Through (Typed t U s Γ) k (tail A R n) vs R := by
  subst n
  induction vs generalizing k with
  | nil => exact .stop
  | cons a vs ih =>
    refine .enter (typed _ List.mem_cons_self) ?_
    rw [take_argument]
    exact ih fun b m => typed b (List.mem_cons_of_mem _ m)

theorem selected {test : Expr → Prop} (permit : test A) (pos : k ≤ i) (bound : i < k + n) :
    Select test owner p k i (tail A R n) A := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [tail]
    by_cases h : k = i
    · subst k
      exact .here permit
    refine .later (fun _ => permit) ?_
    rw [take_argument]
    exact ih (by omega) (by omega)

theorem as_parameters {G : ProjectionWalk.Guard} (walk : Through G k C vs R) :
    Parameters C vs R := by
  induction walk with
  | stop => exact .start
  | enter _ _ ih => exact .apply ih

theorem before (bound : i < n) (size : i ≤ vs.length) :
    ∃ B, Parameters (tail A R n) (vs.take i) (.forallE A B) := by
  induction i generalizing vs n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => exact ⟨_, .start⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases vs with
      | nil => simp at size
      | cons a vs =>
        obtain ⟨B,h⟩ := ih (vs := vs) (n := n) (by omega) (by simpa using size)
        refine ⟨B,.apply ?_⟩
        rwa [take_argument]

theorem append (left : Parameters C ps A) (right : Parameters A vs R) :
    Parameters C (ps ++ vs) R := by
  induction left with
  | start => exact right
  | apply _ ih => exact .apply (ih right)

structure Layout (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (owner : Name) (r : StructRec) (ls : List VLevel) (ps is : List Expr) (A : Expr) : Prop where
  row : Row t U s Γ owner r ls ps is
  grant : t.allow Features.projections owner
  parameters : Through (Typed t U s Γ) 0 (r.ctorTy.instL ls) ps
    (tail A (typeOf owner ls (ps ++ is)) r.nF)
  permit : Allowed t U s Γ (r.lT.inst ls) A

variable (d : Layout t U s Γ owner r ls ps is A)

include d

theorem read (index : i < r.nF) :
    Reads (Allowed t U s Γ (r.lT.inst ls)) owner p ps i (r.ctorTy.instL ls) A :=
  ⟨_, as_parameters d.parameters, selected d.permit (Nat.zero_le _) (by simpa)⟩

theorem project (index : i < r.nF)
    (obj : J Γ p p (typeOf owner ls (ps ++ is))) :
    J Γ (.proj owner i p) (.proj owner i p) A :=
  d.row.project d.grant index obj (read d index)

theorem build (size : vs.length = r.nF) (typed : ∀ a ∈ vs, J Γ a a A) :
    Through (Typed t U s Γ) 0 (r.ctorTy.instL ls) (ps ++ vs)
      (typeOf owner ls (ps ++ is)) :=
  ProjectionWalk.split.mpr ⟨_, d.parameters, supplied size typed⟩

theorem compute (size : vs.length = r.nF) (typed : ∀ a ∈ vs, J Γ a a A)
    (hit : vs[i]? = some x) :
    J Γ (.proj owner i (typeOf r.ctorNm ls (ps ++ vs))) x A := by
  have within := (List.getElem?_eq_some_iff.mp hit).1
  have index : i < r.nF := by omega
  obtain ⟨B,more⟩ := before (A := A) (R := typeOf owner ls (ps ++ is))
    (vs := vs) index within.le
  have walk := build d size typed
  have result := TypedProjection.apply_all d.row.constructor walk
  refine d.row.compute d.grant index result (read d index) ?_ walk ?_
    (B := A) (C := B) ?_ .same
  · rw [List.length_append, size, d.row.params]
  · rw [← d.row.params, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, hit]
  · rw [← d.row.params, List.take_length_add_append]
    exact append (as_parameters d.parameters) more

/-- A single input can distinguish the two projections if they ever
differ on this pair of field values. No equality is needed on the
other fields. Fill every unselected slot with the second value. -/
theorem realize (first : i < r.nF) (second : j < r.nF) (different : i ≠ j)
    (a : J Γ x x A) (b : J Γ y y A) :
    ∃ v, J Γ v v (typeOf owner ls (ps ++ is)) ∧
      J Γ (.proj owner i v) x A ∧ J Γ (.proj owner j v) y A := by
  let value := fun k : Nat => if k = i then x else y
  let fields := (List.range r.nF).map value
  have length : fields.length = r.nF := by simp [fields]
  have args : ∀ v ∈ fields, J Γ v v A := by
    intro v h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
    unfold value
    split
    · exact a
    · exact b
  have at_slot (k : Nat) (h : k < r.nF) : fields[k]? = some (value k) := by
    simp [fields,h]
  refine ⟨_, TypedProjection.apply_all d.row.constructor (build d length args),
    compute d length args ?_, compute d length args ?_⟩
  · simpa only [value, ite_eq_left rfl] using at_slot i first
  · simpa only [value, ite_eq_right (Ne.symm different)] using at_slot j second

theorem all_receivers (first : i < r.nF) (second : j < r.nF) :
    (∀ v, J Γ v v (typeOf owner ls (ps ++ is)) →
      J Γ (.proj owner i v) (.proj owner j v) A) ↔
      i = j ∨ ∀ a b, J Γ a a A → J Γ b b A → J Γ a b A := by
  constructor
  · intro test
    by_cases h : i = j
    · exact Or.inl h
    right
    intro a b left right
    obtain ⟨v, obj, fst, snd⟩ := realize d first second h left right
    exact fst.symm.trans ((test v obj).trans snd)
  · rintro (rfl | thin) v obj
    · exact project d first obj
    · exact thin _ _ (project d first obj) (project d second obj)

/-- A judgment on a fresh variable applies to every such receiver.
Hence two unequal positions would identify *all* terms of the field
type, including any given separating pair. -/
theorem on_variable (closed : EnvClosed t.visible t.equations)
    (first : i < r.nF) (second : j < r.nF) (different : i ≠ j)
    (equal : J (.cdecl (typeOf owner ls (ps ++ is)) :: Γ)
      (.proj owner i (.bvar 0)) (.proj owner j (.bvar 0)) A.lift)
    (a : J Γ x x A) (b : J Γ y y A) : J Γ x y A := by
  have all := (all_receivers d first second).mp
  refine ((all ?_).resolve_left different) x y a b
  intro v obj
  have h := equal.inst_cdecl closed obj
  rwa [Expr.lift,Expr.inst_lift_self,Expr.inst,Expr.inst_bvar_self,Expr.liftN_zero,
      Expr.inst,Expr.inst_bvar_self,Expr.liftN_zero] at h

theorem separate (closed : EnvClosed t.visible t.equations)
    (first : i < r.nF) (second : j < r.nF) (different : i ≠ j)
    (a : J Γ x x A) (b : J Γ y y A) (apart : ¬ J Γ x y A) :
    ¬ J (.cdecl (typeOf owner ls (ps ++ is)) :: Γ)
      (.proj owner i (.bvar 0)) (.proj owner j (.bvar 0)) A.lift :=
  fun eq => apart (on_variable d closed first second different eq a b)

theorem proof_fields (first : i < r.nF) (second : j < r.nF)
    (prop : J Γ A A (.sort .zero)) (obj : J Γ p p (typeOf owner ls (ps ++ is))) :
    J Γ (.proj owner i p) (.proj owner j p) A :=
  (all_receivers d first second).mpr (.inr fun _ _ => Revision.Derives.proofIrrel prop) _ obj

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordPositions
