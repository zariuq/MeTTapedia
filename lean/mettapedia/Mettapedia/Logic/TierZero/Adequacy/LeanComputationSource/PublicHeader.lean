module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexedAdmission
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Writing the public part of a Lean inductive block

Read the common telescope and the public signatures under their
actual scopes. Each family has one new local name. Any auxiliary
row beyond the public prefix still needs its separate nested binder.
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

namespace PublicHeader
open Mettapedia.Languages.Lean
open FormationSpine (Header)
open HeaderScope (parameters owners place)
open ScopedConstructors (Width write_iff)
open FamilyIndices (outside)
open FieldIndices (Scope)
open MemberRendering (rows)
open Revision (HeaderStage)
open ProductFormation (signature)

variable {B : Frame (Constructor.signature Terms Empty)}
  {Γ Δ : List (Ty H Empty)} {env : Scope B Γ} {n : Nat}
  {d : InductDecl} {t : Revision.Theory} {r : Revision.Layout.Request}

abbrev Prefix (B : Frame (Constructor.signature Terms Empty)) (Γ : List (Ty H Empty)) :=
  Σ Δ, Header B Γ Δ

noncomputable section

/-- Type former addresses are new variables in the authored header.
They are outside the de Bruijn scope of the common parameters. -/
def formers : {Γ : List (Ty H Empty)} → Scope B Γ → List InductiveType → Option (Prefix B Γ)
  | _, _, [] => some ⟨_, .stop⟩
  | _, s, ty :: ts => do
    let a ← s.write (signature ty)
    let rest ← formers (outside s) ts
    return ⟨_, .former a rest.2⟩

def write : {Γ : List (Ty H Empty)} → Scope B Γ → List Spec.Expr →
    List InductiveType → Option (Prefix B Γ)
  | _, s, [], ts => formers s ts
  | _, s, a :: ps, ts => do
    let domain ← s.write a
    let rest ← write s.push ps ts
    return ⟨_, .parameter domain rest.2⟩

def render (env : Scope B Γ) (d : InductDecl) : Option (Prefix B Γ) :=
  write env d.params (d.types.take d.norig)

end

private theorem product (xs : List Spec.Expr) (u : VLevel) (k : Nat) :
    (Spec.Expr.forallTel xs (.sort u)).ClosedN k ↔ TelClosed k xs := by
  induction xs generalizing k with
  | nil => exact iff_of_true trivial trivial
  | cons a xs ih =>
    rw [Spec.Expr.forallTel_cons,Spec.Expr.ClosedN,TelClosed,ih]

private theorem pair {α β γ : Type} (x : Option α) (y : Option β) (f : α → β → γ) :
    (do return f (← x) (← y)).isSome = true ↔ x.isSome = true ∧ y.isSome = true := by
  cases x <;> cases y <;> simp

theorem formers_iff (width : Width env n) (ts : List InductiveType) :
    (formers env ts).isSome = true ↔ ∀ ty ∈ ts, TelClosed n ty.indices := by
  induction ts generalizing Γ with
  | nil => simp [formers]
  | cons ty ts ih =>
    rw [List.forall_mem_cons]
    have first := (write_iff width (signature ty)).trans (product _ _ n)
    exact (pair (env.write (signature ty)) (formers (outside env) ts)
      (fun a rest => (⟨_, .former a rest.2⟩ : Prefix B Γ))).trans
      (and_congr first (ih width.outside))

theorem write_iff_scoped (width : Width env n) (ps : List Spec.Expr) (ts : List InductiveType) :
    (write env ps ts).isSome = true ↔
      TelClosed n ps ∧ ∀ ty ∈ ts, TelClosed (n + ps.length) ty.indices := by
  induction ps generalizing Γ n with
  | nil => simpa [write,TelClosed] using formers_iff width ts
  | cons a ps ih =>
    simp only [TelClosed,List.length_cons,← Nat.add_assoc,Nat.add_right_comm n ps.length,and_assoc]
    exact (pair (env.write a) (write env.push ps ts)
      (fun v rest => (⟨_, .parameter v rest.2⟩ : Prefix B Γ))).trans
      (and_congr (write_iff width a) (ih width.push))

theorem total (stage : HeaderStage t r) (start : Width env 0) :
    ∃ header, render env r.d = some header := by
  apply Option.isSome_iff_exists.mp
  apply (write_iff_scoped start _ _).mpr
  refine ⟨stage.scope.params,fun ty mem => ?_⟩
  simpa only [Nat.zero_add,InductDecl.nparams] using
    stage.scope.indices ty (List.mem_of_mem_take mem)


theorem number_formers {ts : List InductiveType} {p : Header B Γ Δ}
    (ok : formers env ts = some ⟨_,p⟩) :
    parameters p = 0 ∧ (owners p).length = ts.length := by
  induction ts generalizing Γ with
  | nil =>
    rw [formers] at ok
    cases ok
    exact ⟨rfl,rfl⟩
  | cons ty ts ih =>
    rw [formers] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,_,⟨Ξ,q⟩,stage,ok⟩ := ok
    cases ok
    obtain ⟨params,own⟩ := ih stage
    exact ⟨params,congrArg Nat.succ own⟩

theorem number {ps : List Spec.Expr} {ts : List InductiveType} {p : Header B Γ Δ}
    (ok : write env ps ts = some ⟨_,p⟩) :
    parameters p = ps.length ∧ (owners p).length = ts.length := by
  induction ps generalizing Γ with
  | nil => exact number_formers ok
  | cons a ps ih =>
    rw [write] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,_,⟨Ξ,q⟩,stage,ok⟩ := ok
    cases ok
    obtain ⟨params,own⟩ := ih stage
    exact ⟨congrArg Nat.succ params,own⟩

theorem size {p : Header B Γ Δ} (ok : render env d = some ⟨_,p⟩) :
    parameters p = d.nparams ∧ (owners p).length = d.norig := by
  have enough : d.norig ≤ d.types.length := d.norig_le_ntypes
  simpa only [InductDecl.nparams,List.length_take,Nat.min_eq_left enough] using
    number (ts := d.types.take d.norig) (ps := d.params) ok

theorem plain_iff (stage : HeaderStage t r) (start : Width env 0)
    {p : Header B Γ Δ} (ok : render env r.d = some ⟨_,p⟩) (mark : Nat → Option Bool) :
    (∃ members, rows (HeaderScope.push p env) (owners p) mark r.d = some members) ↔
      r.d.norig = r.d.ntypes := by
  obtain ⟨arity,bound⟩ := size ok
  constructor
  · rintro ⟨ms,shown⟩
    by_contra unequal
    have inBounds : r.d.norig < r.d.types.length :=
      Nat.lt_of_le_of_ne r.d.norig_le_ntypes unequal
    obtain ⟨f,_,found,_⟩ := MemberRendering.at_position shown (List.getElem?_eq_getElem inBounds)
    have impossible := (List.getElem?_eq_some_iff.mp found).1
    rw [bound] at impossible
    exact (Nat.lt_irrefl _) impossible
  · intro ordinary
    obtain ⟨ms,shown,_⟩ := MemberRendering.complete stage p start arity (bound.trans ordinary) mark
    exact ⟨ms,shown⟩

end PublicHeader
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
