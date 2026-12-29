module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionTrace
public import Mettapedia.Languages.Lean.Spec.ProjectionWalk
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening the same field in both presentations

An ordinary position is a natural ordinal in the reference language
and a term in the binding signature. Only the number of fields is
used for the bound. The binding context can contain arbitrary open
terms.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ProjectionSpelling

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts)
open Articles (name)
open ProjectionInputs
open ProjectionTrace (Walk Permits positions)
open Introductions (Predicate)
open ContainerInstance (substitute)
open AppliedFamily (field)
open FieldIndices.Scope (position)
open Spec.Expr (forallTel instTel)
open Spec.ProjectionWalk (Select Parameters)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  {src : Scope B Γ} {D : Predicate B} {hs : Facts Judged B Γ}
  {condition : Option (T B Γ level)} {owner : Lean.Name} {j n : Nat}
  {w t u : T B Γ expr} {x a b s : Spec.Expr}

/-- The domain has an expression in the same context and the proof
obligation determined by the receiver. -/
def Allowed (D : Predicate B) (hs : Facts Judged B Γ) (condition : Option (T B Γ level))
    (src : Scope B Γ) (a : Spec.Expr) :=
  ∃ q, src.write a = some q ∧ Permits D hs condition q

abbrev Path (D : Predicate B) (hs : Facts Judged B Γ) (condition : Option (T B Γ level))
    (src : Scope B Γ) (owner : Lean.Name) (w : T B Γ expr) (j n : Nat) (t u : T B Γ expr) :=
  Walk D hs condition (src.recordAt owner).1 (src.recordAt owner).2 w
    (position n) (position j) t u

theorem product :
    src.write (.forallE a b) = some t ↔
      ∃ q z, src.write a = some q ∧ src.push.write b = some z ∧ t = field q z := by
  rw [Scope.write]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  exact ⟨fun ⟨q, hq, z, hz, eq⟩ => ⟨q, z, hq, hz, eq.symm⟩,
    fun ⟨q, z, hq, hz, eq⟩ => ⟨q, hq, z, hz, eq.symm⟩⟩

theorem opened {z : T B (expr :: Γ) expr} (body : src.push.write b = some z)
    (obj : src.write x = some w) (owner : Lean.Name) (i : Nat) :
    src.write (b.inst (.proj owner i x)) =
      some (substitute z (project (src.recordAt owner).1 (src.recordAt owner).2 (position i) w)) := by
  refine ScopeSubstitution.plug body ?_
  rw [Scope.write, obj]
  rfl

theorem encode (obj : src.write x = some w) (input : src.write s = some t)
    (sel : Select (Allowed D hs condition src) owner x j n s a) :
    ∃ u, src.write a = some u ∧ Path D hs condition src owner w j n t u := by
  induction sel generalizing t with
  | here claim =>
    obtain ⟨q, z, hq, _, rfl⟩ := product.mp input
    obtain ⟨r, hr, permission⟩ := claim
    have := Option.some.inj (hq.symm.trans hr)
    subst r
    exact ⟨q, hq, .here permission⟩
  | @later i m a b result prior _ ih =>
    obtain ⟨q, z, hq, hz, rfl⟩ := product.mp input
    obtain ⟨u, done, more⟩ := ih (opened hz obj owner i)
    refine ⟨u, done, .later (fun used => ?_) more⟩
    have needed : b.hasLooseBVar 0 = true := by
      cases h : b.hasLooseBVar 0 with
      | true => rfl
      | false => exact absurd ((ScopeOccurrences.skipped_iff hz).mpr h) used
    obtain ⟨r, hr, permission⟩ := prior needed
    have := Option.some.inj (hq.symm.trans hr)
    subst r
    exact permission

theorem specialize (ds : List Spec.Expr) (b v : Spec.Expr) (k : Nat) :
    (forallTel ds b).inst v k = forallTel (instTel v k ds) (b.inst v (k + ds.length)) := by
  induction ds generalizing k with
  | nil => rfl
  | cons a ds ih =>
    rw [Spec.Expr.forallTel_cons, Spec.Expr.inst, ih, Spec.Expr.instTel_cons, Spec.Expr.forallTel_cons]
    rw [List.length_cons, show k + 1 + ds.length = k + (ds.length + 1) by omega]

/-- A receiver of a type with n fields has exactly that many
constructor binders left after opening the parameters. -/
theorem room {ds params : List Spec.Expr}
    (read : Parameters (forallTel ds b) params s) (width : ds.length = params.length + n) :
    ∃ rest body, rest.length = n ∧ s = forallTel rest body := by
  induction params generalizing b ds with
  | nil =>
    generalize shape : forallTel ds b = t at read
    cases read
    exact ⟨ds, b, by simpa using width, shape.symm⟩
  | cons v params ih =>
    cases ds with
    | nil => simp at width; omega
    | cons a ds =>
      rw [Spec.Expr.forallTel_cons] at read
      cases read with
      | apply tail =>
        rw [specialize] at tail
        apply ih tail
        rw [Spec.Expr.length_instTel]
        simp only [List.length_cons] at width
        omega


theorem field_injective {p q : T B Γ expr} {r v : T B (expr :: Γ) expr}
    (h : field p r = field q v) : p = q ∧ r = v := by
  cases h
  exact ⟨rfl, rfl⟩

/-- The specified field lies before the end of the literal telescope.
Nothing requires the image of a local variable to be a variable, or
the externally supplied representations of names to be injective. -/
theorem decode {ds : List Spec.Expr} {i : T B Γ pos}
    (obj : src.write x = some w)
    (path : Walk D hs condition (src.recordAt owner).1 (src.recordAt owner).2 w (position n) i t u)
    (start : i = position j)
    (input : src.write (forallTel ds b) = some t)
    (inside : n < j + ds.length) :
    ∃ a, src.write a = some u ∧
      Select (Allowed D hs condition src) owner x j n (forallTel ds b) a := by
  induction path generalizing j ds b with
  | @here y z ok =>
    obtain rfl := positions start
    cases ds with
    | nil => simp at inside
    | cons a ds =>
      rw [Spec.Expr.forallTel_cons] at input
      obtain ⟨q, r, hq, _, same⟩ := product.mp input
      obtain ⟨rfl, rfl⟩ := field_injective same
      exact ⟨a, hq, .here ⟨_, hq, ok⟩⟩
  | @later i y z result required tail ih =>
    subst i
    have after := tail.bound (j := j+1) rfl
    cases ds with
    | nil => simp only [List.length_nil] at inside; omega
    | cons a ds =>
      rw [Spec.Expr.forallTel_cons] at input
      obtain ⟨q, r, hq, hr, same⟩ := product.mp input
      obtain ⟨rfl, rfl⟩ := field_injective same
      have openTail := opened hr obj owner j
      rw [specialize] at openTail
      obtain ⟨value, read, rest⟩ := ih (j := j+1) rfl openTail (by
        rw [Spec.Expr.length_instTel]
        simp only [List.length_cons] at inside
        omega)
      refine ⟨value, read, .later (fun used => ⟨_, hq, required ?_⟩) ?_⟩
      · intro unused
        have no := (ScopeOccurrences.skipped_iff hr).mp unused
        exact Bool.noConfusion (no.symm.trans used)
      · rw [← specialize] at rest
        exact rest

theorem exact_at {ds : List Spec.Expr} (obj : src.write x = some w)
    (input : src.write (forallTel ds b) = some t) (inside : n < j + ds.length) :
    Path D hs condition src owner w j n t u ↔
      ∃ a, src.write a = some u ∧
        Select (Allowed D hs condition src) owner x j n (forallTel ds b) a := by
  refine ⟨fun path => decode obj path rfl input inside, ?_⟩
  rintro ⟨a, value, sel⟩
  obtain ⟨u', other, path⟩ := encode obj input sel
  cases Option.some.inj (other.symm.trans value)
  exact path

theorem opened_iff {ds params : List Spec.Expr}
    (obj : src.write x = some w) (args : Parameters (forallTel ds b) params s)
    (scope : src.write s = some t) (inside : params.length + n < ds.length) :
    Path D hs condition src owner w 0 n t u ↔
      ∃ a, src.write a = some u ∧ Select (Allowed D hs condition src) owner x 0 n s a := by
  obtain ⟨rest, last, width, rfl⟩ := room (n := ds.length - params.length) args (by omega)
  exact exact_at obj scope (by omega)

end ProjectionSpelling
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
