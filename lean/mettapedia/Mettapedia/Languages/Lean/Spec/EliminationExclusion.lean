module

public import Mettapedia.Languages.Lean.Spec.Versions.Recursors
import all Lean.Level

/-!
# Reasons against a stronger recursor

A declaration with inferred permissions must say exactly what it
generates. To test its maximality it is enough to rule out the
stronger alternatives. A reason can be much smaller than the typing
derivation of the block. The domain of even a proof field need not
be inspected to rule out K.

These tests concern a reconstructed block. Formation, positivity,
the correctness of the field levels and the agreement of the actual
recursor records remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.EliminationExclusion

open Lean4Lean

/-- A parameter may be positive. The left input of imax does not
matter for this question. -/
def canBeData : VLevel → Bool
  | .zero => false
  | .param _ | .succ _ => true
  | .max a b => canBeData a || canBeData b
  | .imax _ b => canBeData b

theorem data_zero (l : VLevel) : canBeData l = false ↔ l ≈ .zero := by
  simp only [VLevel.equiv_def, VLevel.eval]
  induction l with
  | zero => simp [canBeData, VLevel.eval]
  | succ a => simp [canBeData, VLevel.eval]
  | param n =>
    refine ⟨by simp [canBeData], fun h => ?_⟩
    have := h (List.replicate (n+1) 1)
    simp [VLevel.eval, List.getD_eq_getElem?_getD] at this
  | max a b ih jh =>
    simp [canBeData, ih, jh, VLevel.eval, Nat.max_eq_zero_iff, forall_and]
  | imax a b _ ih =>
    rw [canBeData, ih]
    apply forall_congr'
    intro ρ
    by_cases zero : b.eval ρ = 0 <;>
      simp [VLevel.eval, Lean.Nat.imax, zero, Nat.max_eq_zero_iff]

theorem data_iff (l : VLevel) :
    canBeData l = true ↔ ∃ ρ, 0 < l.eval ρ := by
  rw [← Bool.not_eq_false, data_zero, VLevel.equiv_def]
  constructor
  · intro nonzero
    apply Classical.byContradiction
    intro never
    exact nonzero fun ρ => Nat.eq_zero_of_not_pos fun h => never ⟨ρ,h⟩
  · rintro ⟨ρ,h⟩ zero
    exact Nat.ne_of_gt h (zero ρ)

theorem zero_possible (l : VLevel) :
    levelNeverZero l = false ↔ ¬ VLevel.succ .zero ≤ l := by
  rw [← Bool.not_eq_true, levelNeverZero_iff]
  exact not_congr (forall_congr' fun _ => Nat.pos_iff_ne_zero.symm)

/-- In an inferred elimination a data field has to be a whole returned
index. Passing it to a function in an index does not suffice.
The test crosses one more binder for each remaining field. -/
inductive Unforced (indices : List Expr) : List Field → Prop
  | here {f : Field} {fs : List Field} :
      canBeData f.level = true → Expr.bvar fs.length ∉ indices → Unforced indices (f :: fs)
  | later {f : Field} {fs : List Field} :
      Unforced indices fs → Unforced indices (f :: fs)

theorem position (ret : List Expr) (fs : List Field) :
    Unforced ret fs ↔ ∃ i f, fs[i]? = some f ∧ canBeData f.level = true ∧
      Expr.bvar (fs.length - 1 - i) ∉ ret := by
  constructor
  · intro h
    induction h with
    | here data away => exact ⟨0, _, rfl, data, by simpa⟩
    | later _ ih =>
      obtain ⟨i, f, hit, data, away⟩ := ih
      exact ⟨i+1, f, hit, data, by simpa [Nat.sub_sub, Nat.add_comm] using away⟩
  · induction fs with
    | nil => simp
    | cons f fs ih =>
      rintro ⟨i, g, hit, data, away⟩
      cases i with
      | zero =>
        have ident : f = g := Option.some.inj hit
        subst g
        exact .here data (by simpa using away)
      | succ i =>
        exact .later (ih ⟨i, g, hit, data, by simpa [Nat.sub_sub, Nat.add_comm] using away⟩)

theorem field_test (c : Constructor) :
    Unforced c.ret c.fields ↔ InductDecl.fieldsInRet c = false := by
  rw [position, ← Bool.not_eq_true, InductDecl.fieldsInRet, List.all_eq_true]
  constructor
  · rintro ⟨i,f,hit,data,absent⟩ all
    have passed := all (f,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
    simp [← data_zero, data, absent] at passed
  · intro no
    apply Classical.byContradiction
    intro none
    apply no
    rintro ⟨f,i⟩ present
    have hit := List.mk_mem_zipIdx_iff_getElem?.mp present
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, ← data_zero]
    by_cases h : canBeData f.level = false
    · exact .inl h
    · exact .inr (Classical.byContradiction fun gone =>
        none ⟨i,f,hit,by simpa using h,gone⟩)

inductive Request where
  | k | large
  deriving DecidableEq

/-- These constructors give the structural reasons for excluding a
permission. A block can have more than one type after nested expansion. -/
inductive Obstruction : Request → List InductiveType → Prop
  | empty {q} : Obstruction q []
  | multiple {q t u more} : Obstruction q (t :: u :: more)
  | alternatives {q} {t : InductiveType} {c d more} :
      t.ctors = c :: d :: more → Obstruction q [t]
  | noConstructor {t : InductiveType} : t.ctors = [] → Obstruction .k [t]
  | field {t : InductiveType} {c : Constructor} {f fs} :
      t.ctors = [c] → c.fields = f :: fs → Obstruction .k [t]
  | unforced {t : InductiveType} {c : Constructor} :
      t.ctors = [c] → Unforced c.ret c.fields → Obstruction .large [t]

def Excluded (d : InductDecl) : Request → Prop
  | .k => canBeData d.resultLevel = true ∨ Obstruction .k d.types
  | .large => levelNeverZero d.resultLevel = false ∧ Obstruction .large d.types

theorem excludes_k (d : InductDecl) :
    Excluded d .k ↔ Block.kTarget d = false := by
  rw [Excluded, Block.kTarget, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    ← data_zero, Bool.not_eq_false]
  apply or_congr_right
  cases d.types with
  | nil => exact iff_of_true .empty rfl
  | cons t ts =>
    cases ts with
    | cons => exact iff_of_true .multiple rfl
    | nil =>
      cases h : t.ctors with
      | nil => exact iff_of_true (.noConstructor h) (by simp [h])
      | cons c cs =>
        cases cs with
        | cons => exact iff_of_true (.alternatives h) (by simp [h])
        | nil =>
          simp only [h]
          constructor
          · intro obs
            cases obs with
            | alternatives two => simp [h] at two
            | noConstructor no => simp [h] at no
            | field one fields =>
              simp only [h,List.cons.injEq] at one
              cases one.1
              simp [fields]
          · intro someField
            cases fields : c.fields with
            | nil => simp [fields] at someField
            | cons => exact .field h fields

theorem excludes_large (d : InductDecl) :
    Excluded d .large ↔ d.largeElim = false := by
  rw [Excluded, InductDecl.largeElim, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      zero_possible]
  apply and_congr_right
  intro _
  cases d.types with
  | nil => exact iff_of_true .empty rfl
  | cons t ts =>
    cases ts with
    | cons => exact iff_of_true .multiple rfl
    | nil =>
      cases h : t.ctors with
      | nil =>
        constructor
        · intro obs
          cases obs with
          | alternatives two => simp [h] at two
          | unforced one _ => simp [h] at one
        · simp [h]
      | cons c cs =>
        cases cs with
        | cons => exact iff_of_true (.alternatives h) (by simp [h])
        | nil =>
          simp only [h, ← field_test]
          constructor
          · intro obs
            cases obs with
            | alternatives two => simp [h] at two
            | unforced one fields =>
              simp only [h,List.cons.injEq] at one
              cases one.1
              exact fields
          · exact .unforced h

/-- The inferred rule for K also gives a large recursor. The converse
fails for a constructor with a proof field. -/
theorem k_large {d : InductDecl} (k : Block.kTarget d = true) :
    d.largeElim = true := by
  rw [← Bool.not_eq_false]
  intro small
  have blocked := ((excludes_large d).mpr small).2
  have impossible : ∀ ts, Obstruction .large ts → Obstruction .k ts := by
    intro ts h
    cases h with
    | empty => exact .empty
    | multiple => exact .multiple
    | alternatives h => exact .alternatives h
    | unforced one fields =>
      rename_i t c
      cases eq : c.fields with
      | cons => exact .field one eq
      | nil => rw [eq] at fields; cases fields
  have no := (excludes_k d).mp (.inr (impossible _ blocked))
  exact Bool.noConfusion (no.symm.trans k)

/-- Inspect the permission and universe count on the actual record.
The numbering of a mutual or nested family is immaterial. -/
def grants (params : Nat) (q : Request) : ConstInfo → Bool
  | .recInfo _ u _ _ _ _ _ _ _ k _ =>
    match q with
    | .k => k
    | .large => u == params + 1
  | _ => false

theorem record (d : InductDecl) (q : Request) (unsafeFlag : Bool) (j : Nat) :
    Excluded d q ↔ grants d.uvars q (Block.recInfo d unsafeFlag j) = false := by
  cases q with
  | k => exact excludes_k d
  | large =>
    rw [excludes_large]
    simp only [grants, Block.recInfo, InductDecl.recUvars]
    cases d.largeElim <;> simp

theorem generated {d : InductDecl} {u : Bool} {cs : List ConstInfo} {c : ConstInfo}
    (built : Recursors.generate d .v436 none u = some cs)
    (member : c ∈ cs) (q : Request) :
    Excluded d q ↔ grants d.uvars q c = false := by
  have nonempty : d.types ≠ [] := by
    intro missing
    simp [Recursors.generate, Features.select, missing] at built
  rw [Recursors.generate_legacy d nonempty] at built
  cases built
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
  exact record d q u j

/-- An explicit request for K still needs a nullary constructor.
The corresponding claim for large elimination is release dependent. -/
theorem explicit_k {d : InductDecl} {a : Features} (bad : Excluded d .k)
    (k : a.k = true) (more : List Features) (u : Bool) :
    Recursors.generate d .v438 (some (a :: more)) u = none := by
  have no : Features.decideBlock d (a :: more) = false := by
    apply Bool.eq_false_iff.mpr
    intro permitted
    obtain ⟨_,_,_,row⟩ := (Features.decideBlock_iff.mp permitted).first
    exact Bool.noConfusion (((excludes_k d).mp bad).symm.trans (row.singleton k))
  simp [Recursors.generate, Features.select, no]

end Mettapedia.Languages.Lean.Spec.EliminationExclusion
