module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InductiveAdmission
public import Mettapedia.Languages.Lean.Spec.Versions.PhaseFormation
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading scoped fields of an inductive declaration

Ordinary variables are written in their lexical scope. A recursive
field instead ends in one of the families of the mutual declaration.
Both its argument telescope and its returned indices can be dependent.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace ScopedConstructors
open Mettapedia.Languages.Lean
open FieldIndices (Scope Indexed)
open FamilyIndices (outside)
open Determined (Telescope)
open Spec.Expr (ClosedN)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {env : Scope B Γ} {n : Nat}

/-- Exactly the first n indices are bound by expressions in this
scope. Inserting a family name is distinct from adding a field. -/
def Width (env : Scope B Γ) (n : Nat) := ∀ i, (env.localAt i).isSome = true ↔ i < n

theorem Width.push (h : Width env n) : Width env.push (n+1) := by
  intro i
  cases i with
  | zero => simp [Scope.push]
  | succ i => simp [Scope.push,h i]

theorem Width.outside (h : Width env n) : Width (FamilyIndices.outside env) n := by
  intro i
  simpa [FamilyIndices.outside,FamilyIndices.move] using h i

private theorem both {α β γ : Type} (x : Option α) (y : Option β) (f : α → β → γ) :
    (do return f (← x) (← y)).isSome = true ↔ x.isSome = true ∧ y.isSome = true := by
  cases x <;> cases y <;> simp

private theorem threeInputs {α β γ δ : Type} (x : Option α) (y : Option β) (z : Option γ)
    (f : α → β → γ → δ) :
    (do return f (← x) (← y) (← z)).isSome = true ↔
      x.isSome = true ∧ y.isSome = true ∧ z.isSome = true := by
  cases x <;> cases y <;> cases z <;> simp

/-- The higher-order writer succeeds exactly on the de Bruijn
scope criterion of the independent specification. All external
names, universe levels and literal encodings come from the scope. -/
theorem write_iff (width : Width env n) (e : Spec.Expr) :
    (env.write e).isSome = true ↔ e.ClosedN n := by
  induction e generalizing Γ n with
  | bvar i => exact width i
  | sort | lit | const => simp [Scope.write,ClosedN]
  | app f a ihf iha =>
    exact (both _ _ (AppliedFamily.appAt noSorts)).trans
      (and_congr (ihf width) (iha width))
  | lam a b iha ihb =>
    exact (both _ _ Scope.lam).trans (and_congr (iha width) (ihb width.push))
  | forallE a b iha ihb =>
    exact (both _ _ AppliedFamily.field).trans (and_congr (iha width) (ihb width.push))
  | letE a v b iha ihv ihb =>
    exact (threeInputs _ _ _ Scope.bind).trans
      (and_congr (iha width) (and_congr (ihv width) (ihb width.push)))
  | proj c i a ih =>
    rw [Scope.write,ClosedN]
    cases h : env.write a <;> simpa [h] using ih width

noncomputable section

def arguments (env : Scope B Γ) : List Spec.Expr → Option (List (T B Γ expr))
  | [] => some []
  | x :: xs => do return (← env.write x) :: (← arguments env xs)

theorem arguments_iff (width : Width env n) (xs : List Spec.Expr) :
    (arguments env xs).isSome = true ↔ ∀ x ∈ xs, x.ClosedN n := by
  induction xs with
  | nil => simp [arguments]
  | cons x xs ih =>
    rw [arguments,List.forall_mem_cons]
    exact (both _ _ List.cons).trans (and_congr (write_iff width x) ih)

theorem aligned {xs : List Spec.Expr} {ys : List (T B Γ expr)} (ok : arguments env xs = some ys) :
    List.Forall₂ (fun e t => env.write e = some t) xs ys := by
  induction xs generalizing ys with
  | nil => simp [arguments] at ok; subst ys; exact .nil
  | cons x xs ih =>
    rw [arguments] at ok
    cases hx : env.write x <;> simp [hx] at ok
    cases hs : arguments env xs <;> simp [hs] at ok
    subst ys
    exact .cons hx (ih hs)

/-- For a recursive field read its arguments and final indices.
Its result head is chosen from the mutual block, never from a field. -/
def product (is : List Spec.Expr) : {Ω : List (Ty H V)} →
    Scope B Ω → List Spec.Expr → Option (Telescope B Ω)
  | _,S,[] => (arguments S is).map .result
  | _,S,x :: xs => do return .add (← S.write x) (← product is S.push xs)

theorem product_iff (width : Width env n) (xs is : List Spec.Expr) :
    (product is env xs).isSome = true ↔
      TelClosed n xs ∧ ∀ x ∈ is, x.ClosedN (n + xs.length) := by
  induction xs generalizing Γ n with
  | nil => simp [product,TelClosed,arguments_iff width]
  | cons x xs ih =>
    rw [product,TelClosed,List.length_cons,← Nat.add_assoc,Nat.add_right_comm n xs.length, and_assoc]
    exact (both _ _ Telescope.add).trans (and_congr (write_iff width x) (ih width.push))

end


/-- Family variables are ordered by the mutual block. They are lifted
across a field but do not lengthen the vector of external parameters. -/
abbrev Owners (Γ : List (Ty H V)) := List (Var Γ expr)

def liftOwners (names : Owners Γ) : Owners (expr :: Γ) := names.map Var.succ

noncomputable section

/-- Write a field at the canonical type used by the recursor.
Keep the supplied type in scope as well. The separate conversion premise
equating it to the original domain belongs to field well-formedness. -/
def domain (env : Scope B Γ) (owners : Owners Γ) (f : Spec.Field) : Option (T B Γ expr) := do
  let direct ← env.write f.type
  match f.kind with
  | .nonrecursive => return direct
  | .recursive xs j is =>
    let h ← owners[j]?
    let ts ← product is env xs
    return ts.expression h

theorem domain_iff (d : InductDecl) (width : Width env n) {owners : Owners Γ}
    (size : owners.length = d.ntypes) (f : Spec.Field) :
    (domain env owners f).isSome = true ↔ d.FieldScoped n f := by
  unfold domain InductDecl.FieldScoped
  cases h : env.write f.type with
  | none => simp [← write_iff width,h]
  | some a =>
    have ok := (write_iff width f.type).mp (by simp [h])
    cases shape : f.kind with
    | nonrecursive => simp [ok]
    | recursive xs j is =>
      simp only [ok,true_and]
      have leg : (owners[j]?).isSome = true ↔ j < d.ntypes := by simp [size]
      have ar := product_iff width xs is
      cases own : owners[j]? <;> cases args : product is env xs <;>
        simp_all

def readFields (is : List Spec.Expr) : {Ω : List (Ty H V)} → Scope B Ω → Owners Ω →
    List Spec.Field → Option (Telescope B Ω)
  | _,S,_,[] => (arguments S is).map .result
  | _,S,owners,f :: fs => do
    return .add (← domain S owners f) (← readFields is S.push (liftOwners owners) fs)

/-- The decision is equivalent to the two independent scope clauses
for the fields and the result, with an explicit range check for every
recursive reference. -/
theorem fields_iff (d : InductDecl) (width : Width env n) {owners : Owners Γ}
    (size : owners.length = d.ntypes) (fs : List Spec.Field) (is : List Spec.Expr) :
    (readFields is env owners fs).isSome = true ↔
      d.FieldsScoped n fs ∧ ∀ x ∈ is, x.ClosedN (n + fs.length) := by
  induction fs generalizing Γ n with
  | nil => simp [readFields,InductDecl.FieldsScoped,arguments_iff width]
  | cons f fs ih =>
    rw [readFields,InductDecl.FieldsScoped,List.length_cons,← Nat.add_assoc,
      Nat.add_right_comm n fs.length,and_assoc]
    exact (both _ _ Telescope.add).trans (and_congr (domain_iff d width size f)
      (ih width.push (by simp [liftOwners,size])))

theorem covered (d : InductDecl) (bound : d.Scoped) (width : Width env d.nparams)
    (owners : Owners Γ) (size : owners.length = d.ntypes)
    {k : Nat} {c : Spec.Constructor} (member : (k,c) ∈ d.ctors) :
    ∃ ts, readFields c.ret env owners c.fields = some ts := by
  exact Option.isSome_iff_exists.mp ((fields_iff d width size c.fields c.ret).mpr
    ⟨bound.fields _ member,bound.ret _ member⟩)

theorem indexed {owners : Owners Γ} {fs : List Spec.Field} {is : List Spec.Expr}
    {ts : Telescope B Γ} (ok : readFields is env owners fs = some ts) : Indexed is env fs ts := by
  induction fs generalizing Γ with
  | nil =>
    rw [readFields] at ok
    cases h : arguments env is <;> simp [h] at ok
    subst ts
    exact .result (aligned h)
  | cons f fs ih =>
    rw [readFields] at ok
    cases h : domain env owners f <;> simp [h] at ok
    cases rest : readFields is env.push (liftOwners owners) fs <;> simp [rest] at ok
    subst ts
    exact .add (ih rest)

theorem visible_field {owners : Owners Γ} {fs : List Spec.Field}
    {is : List Spec.Expr} {ts : Telescope B (expr :: Γ)}
    (ok : readFields is env.push (liftOwners owners) fs = some ts) :
    ts.returns .zero ↔ Spec.Expr.bvar fs.length ∈ is :=
  FieldIndices.first_iff (indexed ok)

end


theorem covered_by_formation {v : Revision} {d : InductDecl}
    {J JT : Block.Judgment} {old : InductDecl → Prop}
    (valid : Revision.Layout.Formation v J old JT d)
    (raise : ∀ U Γ e f A, J U Γ e f A → JT U Γ e f A)
    (closed : JT.Closed) (width : Width env d.nparams)
    (owners : Owners Γ) (size : owners.length = d.ntypes)
    {k : Nat} {c : Spec.Constructor} (member : (k,c) ∈ d.ctors) :
    ∃ ts, readFields c.ret env owners c.fields = some ts ∧ Indexed c.ret env c.fields ts := by
  obtain ⟨ts,found⟩ := covered d ((valid.together raise).scoped closed closed) width owners size member
  exact ⟨ts,found,indexed found⟩

/-- Neither a free reference in a field type nor an out-of-range
family number has a representation. The index test also applies to
the telescope of a recursive function field. -/
theorem wrong_owner (d : InductDecl) (width : Width env n) {owners : Owners Γ}
    (size : owners.length = d.ntypes) {f : Spec.Field} {xs j is}
    (kind : f.kind = .recursive xs j is) (past : d.ntypes ≤ j) :
    domain env owners f = none := by
  cases h : domain env owners f with
  | none => rfl
  | some value =>
    have ok := (domain_iff d width size f).mp (by simp [h])
    exact False.elim (Nat.not_lt.mpr past (ok.2 _ _ _ kind).1)

theorem leftover (width : Width env n) (owners : Owners Γ) :
    readFields [.bvar n] env owners [] = none := by
  have wrong := (write_iff width (.bvar n)).not.mpr (Nat.lt_irrefl n)
  rw [readFields,arguments]
  cases eq : env.write (.bvar n) <;> simp [eq] at wrong ⊢

theorem newest_field (env : Scope B Γ) (owners : Owners Γ) :
    readFields [.bvar 0] env.push (liftOwners owners) [] = some (.result [.var .zero]) ∧
    readFields [.bvar 0] (outside env) (liftOwners owners) [] =
      (env.localAt 0).map fun x => .result [Elimination.under x] := by
  refine ⟨rfl,?_⟩
  rw [readFields,arguments,FamilyIndices.outside_write]
  cases h : env.write (.bvar 0) <;> simp [Scope.write] at h <;> simp [h,arguments]

end ScopedConstructors
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
