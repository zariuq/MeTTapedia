module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorViews
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a family variable and its spine

The symbolic and ordinary substitutions are applied to the same
written telescope. The parameters stay outside it. Each field
binder moves the family one position away.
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

namespace FamilyViews

open Elimination (under)
open ContainerInstance (shift applyArgs)
open UnseenValues (head)
open AppliedFamily (field appAt)
open ParametricSource (ParameterTerms)
open RecursorViews (Views Related)
open FieldIndices (Scope)
open ScopedConstructors (arguments product)
open AtMotive (along)
open MotiveTable (former later ArgsIn)
open RecursiveArguments (family)
open Determined (Telescope)
open Mettapedia.Languages.Lean
open Spec.Expr (appN forallTel)
open Spec.RecursorProducts (base at_indices)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ Δ : List (Ty H V)} {θ : Views B Γ Δ}
    {src : Scope B Γ} {dst : Scope B Δ} {d : InductDecl}
    {hidden : List Lean.Name} {ps : ArgsIn B Δ} {j k : Nat} {v : Var Γ expr}
    {xs is : List Spec.Expr} {vs : ArgsIn B Γ} {ts : Telescope B Γ}

theorem applied (σ : RecursorSubstitution.Map B Γ Δ) (f : T B Γ expr) (vs : ArgsIn B Γ) :
    RecursorSubstitution.apply σ (Returned.indices f vs) =
      applyArgs (RecursorSubstitution.apply σ f) (vs.map (fun x => RecursorSubstitution.apply σ x)) := by
  induction vs generalizing f with
  | nil => rfl
  | cons x vs ih => exact ih (appAt noSorts f x)

theorem write_spine {e : Spec.Expr} {f : T B Δ expr} {args : ArgsIn B Δ}
    (root : dst.write e = some f) (more : arguments dst is = some args) :
    dst.write (appN e is) = some (applyArgs f args) := by
  have align := ScopedConstructors.aligned more
  clear more
  induction align generalizing f e with
  | nil => exact root
  | @cons x y xs ys first _ ih =>
    rw [Spec.Expr.appN_cons]
    exact ih (e := e.app x) (f := appAt noSorts f y) (by rw [Scope.write,root,first]; rfl)

/-- The same family slot has two readings. Only the left is
a reference to a member under the abstract head. On the right
a nested subject can be an application of an earlier container. -/
structure Image (d : InductDecl) (θ : Views B Γ Δ) (dst : Scope B Δ)
    (ps : ArgsIn B Δ) (k j : Nat) (v : Var Γ expr) : Prop where
  symbolic : θ.inspect (.var v) = former j ps
  applied : dst.write ((base d j).liftN k) = some (θ.read (.var v))

theorem Image.push (h : Image d θ dst ps k j v) :
    Image d θ.push dst.push (later ps) (k+1) j (.succ v) := by
  constructor
  · change θ.push.inspect (under (.var v)) = _
    rw [RecursorViews.older_left,h.symbolic,MotiveTable.after_former]
  · have next := ScopeShift.push_write dst ((base d j).liftN k)
    rw [Spec.Expr.liftN_liftN_merge _ k 1 0 0 (by decide) (Nat.zero_le _),h.applied] at next
    exact next

theorem supplied (relation : Related d hidden θ src dst) (h : Image d θ dst ps k j v)
    (free : ∀ e ∈ is, e.mentions hidden = false)
    (read : arguments src is = some vs) :
    ∃ ys : ArgsIn B Δ, arguments dst (is.map d.toRec) = some ys ∧
      θ.inspect (Returned.indices (.var v) vs) = along (former j ps) ys ∧
      dst.write (d.toRec (d.typeApp j k is)) = some (θ.read (Returned.indices (.var v) vs)) := by
  have left := relation.left.arguments free read
  have right := relation.right.arguments free read
  refine ⟨_,right,?_,?_⟩
  · rw [RecursorViews.across,TelescopeMove.args,right,Option.map_some] at left
    rw [← h.symbolic,Views.inspect,applied,← Option.some.inj left]
    rfl
  · rw [at_indices,Views.read,applied]
    exact write_spine h.applied right

theorem telescope (relation : Related d hidden θ src dst) (h : Image d θ dst ps k j v)
    (external : ∀ e ∈ xs, e.mentions hidden = false)
    (free : ∀ e ∈ is, e.mentions hidden = false)
    (read : product is src xs = some ts) :
    ∃ moved : Telescope B Δ, product (is.map d.toRec) dst (xs.map d.toRec) = some moved ∧
      θ.inspect (ts.expression v) = family moved (former j ps) ∧
      dst.write (d.toRec (forallTel xs (d.typeApp j (k + xs.length) is))) =
        some (θ.read (ts.expression v)) := by
  induction xs generalizing Γ Δ k with
  | nil =>
    rw [product] at read
    obtain ⟨vs,ready,rfl⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨args,hit,first,last⟩ := supplied relation h free ready
    exact ⟨.result args,by rw [List.map_nil,product,hit]; rfl,first,last⟩
  | cons x xs ih =>
    rw [product] at read
    cases dom : src.write x <;> simp [dom] at read
    cases more : product is src.push xs <;> simp [more] at read
    subst ts
    rename_i root rest
    obtain ⟨typed,same⟩ := relation.external (external _ List.mem_cons_self) dom
    obtain ⟨tail,ready,left,right⟩ := ih relation.push h.push
      (fun a ha => external a (List.mem_cons_of_mem _ ha)) more
    refine ⟨.add (θ.read root) tail,?_,?_,?_⟩
    · rw [List.map_cons,product,typed,ready]; rfl
    · rw [Telescope.expression,family,MotiveTable.after_former,← left,
        RecursorViews.inspect_under,← same]
      rfl
    · rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm k xs.length,
        Spec.Expr.forallTel_cons]
      apply EveryProduct.written_field.mpr
      exact ⟨_,_,typed,right,rfl⟩

end FamilyViews
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
