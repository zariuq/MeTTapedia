module

public import Mettapedia.Languages.Lean.Spec.Versions.Quotient
public import Mettapedia.Languages.Lean.Spec.ProjectionStability
import all Lean.Level

/-!
# Permissions of an inductive family

A declaration may deliberately omit an operation even when the shape
of the family permits it. The field bound is required when the
unrestricted formation of propositions has not been requested.

The tests here operate on a reconstructed block, after nested families
have been introduced. They check the five permissions, not formation,
positivity, the recursor type or the validity of the reconstruction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

/-- Which features the user requests for one type former. -/
structure Features where
  impredicative : Bool
  large : Bool
  k : Bool
  projections : Bool
  eta : Bool
  deriving DecidableEq, Repr

namespace Features

variable {d : InductDecl} {t : InductiveType} {a b : Features} {c : Constructor} {f : Field}

/-- The shared permissions of a mutual declaration. -/
def uniform (a b : Features) : Bool :=
  a.impredicative == b.impredicative && a.large == b.large && a.k == b.k

/-- Only fields of a predicative family have to lie below its sort. -/
def Fields (d : InductDecl) (t : InductiveType) (a : Features) : Prop :=
  ∀ c ∈ t.ctors, ∀ f ∈ c.fields, a.impredicative = true ∨ f.level ≤ d.resultLevel

/-- A possibly propositional family that eliminates into data must
be alone. Its shape must leave no free choice of a constructor. -/
def Large (d : InductDecl) (t : InductiveType) (a : Features) : Prop :=
  a.impredicative = false ∧
  (d.resultLevel.IsNeverZero ∨
    (d.types.length = 1 ∧ (t.ctors.length = 0 ∨
      (t.ctors.length = 1 ∧ (a.eta = true ∨ a.k = true)))))

structure Permitted (d : InductDecl) (t : InductiveType) (a : Features) : Prop where
  level : t.level ≈ d.resultLevel
  fields : Fields d t a
  prop : a.impredicative = true → d.resultLevel ≈ .zero
  singleton : a.k = true → Block.kTarget d = true
  project : a.projections = true →
    t.ctors.length = 1 ∧ t.indices.length = 0 ∧ a.impredicative = false
  expand : a.eta = true → a.projections = true ∧ Block.isRecB d = false
  eliminate : a.large = true → Large d t a

def check (d : InductDecl) (t : InductiveType) (a : Features) : Bool :=
  decide (t.level ≈ d.resultLevel) &&
  t.ctors.all (fun c => c.fields.all fun f => a.impredicative || decide (f.level ≤ d.resultLevel)) &&
  (!a.impredicative || decide (d.resultLevel ≈ .zero)) &&
  (!a.k || Block.kTarget d) &&
  (!a.projections || (t.ctors.length == 1 && t.indices.isEmpty && !a.impredicative)) &&
  (!a.eta || (a.projections && !Block.isRecB d)) &&
  (!a.large || (!a.impredicative && (levelNeverZero d.resultLevel ||
    (d.types.length == 1 && (t.ctors.isEmpty || (t.ctors.length == 1 && (a.eta || a.k)))))))

private theorem bool_imp (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
  cases x <;> simp

theorem check_iff : check d t a = true ↔ Permitted d t a := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bool_imp]
  simp only [Bool.not_eq_true', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, levelNeverZero_iff, beq_iff_eq,
    List.isEmpty_iff_length_eq_zero]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨level,fields⟩,prop⟩,single⟩,project⟩,expand⟩,elim⟩
    exact ⟨level,fields,prop,single,fun h => and_assoc.mp (project h),expand,elim⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h.level,h.fields⟩,h.prop⟩,h.singleton⟩,
      fun p => and_assoc.mpr (h.project p)⟩,h.expand⟩,h.eliminate⟩

/-- The extra type introduced by a nested occurrence inherits
projections and K from the container and the two block-wide choices
from the head. It is never marked for eta. -/
def auxiliary (head container : Features) : Features :=
  { head with projections := container.projections, k := container.k, eta := false }

theorem auxiliary_uniform : uniform a (auxiliary a b) = true ↔ a.k = b.k := by
  simp [uniform,auxiliary]

/-- Every checked permission on a field of a projectable family
survives universe substitution. -/
theorem Permitted.field_stable (valid : Permitted d t a) (proj : a.projections = true)
    (ctor : c ∈ t.ctors) (mem : f ∈ c.fields) (us : List VLevel) :
    FieldGuard.Pointwise (t.level.inst us) (f.level.inst us) := by
  have pred := (valid.project proj).2.2
  have bound := (valid.fields c ctor f mem).resolve_left (by simp [pred])
  exact ((FieldGuard.Pointwise.of_le bound).congr valid.level (by rfl)).inst us

theorem Permitted.field_legacy (valid : Permitted d t a) (proj : a.projections = true)
    (ctor : c ∈ t.ctors) (mem : f ∈ c.fields) (us : List VLevel) :
    projFieldAllowed .semEqZero (t.level.inst us) (f.level.inst us) :=
  (valid.field_stable proj ctor mem us).semantic

/-- Even a recursive proposition with a single constructor has no
large elimination when the constructor owns a field, including a proof. -/
theorem Permitted.recursive_prop (valid : Permitted d t a) (level : t.level ≈ .zero)
    (recurs : Block.isRecB d = true) (fields : c.fields ≠ [])
    (types : d.types = [t]) (ctors : t.ctors = [c]) :
    a.large = false := by
  apply Bool.eq_false_iff.mpr
  intro large
  have zero := VLevel.equiv_def.mp level []
  have noK : Block.kTarget d = false := by
    simp [Block.kTarget,types,ctors,fields]
  rcases (valid.eliminate large).2 with high | ⟨_,empty | ⟨_,eta | k⟩⟩
  · exact high [] ((VLevel.equiv_def.mp valid.level []).symm.trans zero)
  · simp [ctors] at empty
  · exact Bool.noConfusion (recurs.symm.trans (valid.expand eta).2)
  · exact Bool.noConfusion (noK.symm.trans (valid.singleton k))

/-- The declarations have aligned flags. Every member is tested,
including the auxiliaries in the expanded block. -/
def Aligned (d : InductDecl) (head : Features) (xs : List InductiveType) (flags : List Features) :=
  List.Forall₂ (fun t a => uniform head a = true ∧ Permitted d t a) xs flags

def all (d : InductDecl) (head : Features) : List InductiveType → List Features → Bool
  | [], [] => true
  | t :: ts, a :: as => uniform head a && check d t a && all d head ts as
  | _, _ => false

theorem all_iff {xs : List InductiveType} {flags : List Features} :
    all d a xs flags = true ↔ Aligned d a xs flags := by
  unfold Aligned
  induction xs generalizing flags with
  | nil => cases flags <;> simp [all]
  | cons t ts ih =>
    cases flags with
    | nil => simp [all]
    | cons h hs =>
      rw [all, Bool.and_eq_true, Bool.and_eq_true, check_iff, ih]
      exact ⟨fun h => .cons h.1 h.2, fun h => by cases h; constructor <;> assumption⟩

/-- Lose a projection, eta or large-elimination permission and the
same block may still be admitted, even though its recursor changes.
There is no guess when the format requires explicit flags. -/
def Declared (d : InductDecl) : List Features → Prop
  | [] => False
  | a :: as => Aligned d a d.types (a :: as)

def decideBlock (d : InductDecl) : List Features → Bool
  | [] => false
  | a :: as => all d a d.types (a :: as)

theorem decideBlock_iff {flags : List Features} :
    decideBlock d flags = true ↔ Declared d flags := by
  cases flags with
  | nil => simp [decideBlock,Declared]
  | cons => exact all_iff

theorem Declared.length {flags : List Features} (valid : Declared d flags) :
    d.types.length = flags.length := by
  cases flags with
  | nil => contradiction
  | cons => exact List.Forall₂.length_eq valid

theorem Declared.first {more : List Features} (valid : Declared d (a :: more)) :
    ∃ t ts, d.types = t :: ts ∧ Permitted d t a := by
  change List.Forall₂ _ d.types (a :: more) at valid
  generalize d.types = xs at valid
  cases valid with
  | cons head _ => exact ⟨_,_,rfl,head.2⟩

theorem Declared.member {more : List Features} (valid : Declared d (a :: more))
    (h : b ∈ a :: more) : uniform a b = true ∧ ∃ t ∈ d.types, Permitted d t b := by
  change List.Forall₂ _ d.types (a :: more) at valid
  generalize d.types = ts at valid ⊢
  generalize a :: more = flags at valid h
  induction valid with
  | nil => cases h
  | cons valid _ ih =>
    rcases List.mem_cons.mp h with rfl | m
    · exact ⟨valid.1,_,List.mem_cons_self,valid.2⟩
    · obtain ⟨eq,t,mem,ok⟩ := ih m
      exact ⟨eq,t,List.mem_cons_of_mem _ mem,ok⟩

/-- What the earlier rules compute, prior to checking any
instantiation-specific projection guards. -/
def inferred (d : InductDecl) (t : InductiveType) : Features where
  impredicative := decide (d.resultLevel ≈ .zero)
  large := d.largeElim
  k := Block.kTarget d
  projections := t.ctors.length == 1
  eta := t.ctors.length == 1 && t.indices.isEmpty && !Block.isRecB d

def select (v : Revision) (d : InductDecl) (input : Option (List Features)) :
    Option (List Features) :=
  match v, input with
  | .v436, none => some (d.types.map (inferred d))
  | .v438, some flags => if decideBlock d flags then some flags else none
  | _, _ => none

theorem select_iff {v : Revision} {input : Option (List Features)} {flags : List Features} :
    select v d input = some flags ↔
      (v = .v436 ∧ input = none ∧ flags = d.types.map (inferred d)) ∨
      (v = .v438 ∧ input = some flags ∧ Declared d flags) := by
  cases v <;> cases input <;> simp [select, eq_comm (a := flags)]
  exact ⟨fun ⟨valid,eq⟩ => ⟨eq,eq ▸ decideBlock_iff.mp valid⟩,
    fun ⟨eq,valid⟩ => ⟨decideBlock_iff.mpr (eq.symm ▸ valid),eq⟩⟩

end Features

end Mettapedia.Languages.Lean.Spec
