module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodTargets
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Paired constructor rows in a growing context

Only the visible constructor table and its ordinal sequence matter for
the method telescope. A single substitution moves the rest of the table
through a new method, including markers and restored constructors.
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

namespace MethodRows

open Elimination (under)
open ContainerInstance (shift)
open UnseenValues (head sortAt)
open ConstructorLookup (pos first following ctor done stop marker flag)
open ConstructorFormation (repeats)
open RepeatedRows (row)
open RecursorFacts (fresh motive)
open FamilyIndices (outside)
open FieldIndices.Scope (position)
open MotiveTable (ArgsIn member later)
open MethodContext (Entry)
open MethodInstances (bindMethod)
open Mettapedia.Languages.Lean
open Spec.ConstructorOrder (Slot)
open ParametricSource (ParameterTerms)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {hs : Facts Judged B Γ}
    {ctx : MethodSteps.State B Γ} {base : FieldIndices.Scope B Γ}
    {params : ArgsIn B Γ} {decl : InductDecl}
    {xs : List Slot} {j i : Nat} {b : T B (head :: Γ) seqTy} {d : T B Γ seqTy}

/-- Each step consumes syntax in both views. The ordinal restarts at
a family boundary. A restored row already supplies its constructor.
Nothing here presupposes a minor type or an equation derivation. -/
inductive Aligned (hs : Facts Judged B Γ) (ctx : MethodSteps.State B Γ)
    (base : FieldIndices.Scope B Γ) (params : ArgsIn B Γ) (decl : InductDecl) :
    Nat → Nat → List Slot → T B (head :: Γ) seqTy → T B Γ seqTy → Prop
  | finish (j i : Nat) : Aligned hs ctx base params decl j i [] done done
  | boundary {j : Nat}
      {xs : List Slot} {b : T B (head :: Γ) seqTy} {d : T B Γ seqTy} (i : Nat) :
      Aligned hs ctx base params decl (j+1) 0 xs b d →
      Aligned hs ctx base params decl j i xs (stop b) (stop d)
  | group {j i : Nat}
      {xs : List Slot} {b : T B (head :: Γ) seqTy} {d : T B Γ seqTy} :
      Aligned hs ctx base params decl j i xs b d →
      Aligned hs ctx base params decl j i xs (repeats b) (repeats d)
  | ordinary {j i : Nat} {c : Spec.Constructor} {f : T B (head :: Γ) expr} {w : T B Γ expr}
      {xs : List Slot} {b : T B (head :: Γ) seqTy} {d : T B Γ seqTy} :
      fresh (member ctx.owner j) ∈ hs →
      Entry base params decl j c f w (ctx.original (position j) (position i)) →
      Aligned hs ctx base params decl j (i+1) xs b d →
      Aligned hs ctx base params decl j i (⟨j,i,c⟩ :: xs) (ctor f b) (ctor w d)
  | restored {j i : Nat} {c : Spec.Constructor} {f : T B (head :: Γ) expr} {w : T B Γ expr} {xs : List Slot}
      {b : T B (head :: Γ) seqTy} {d : T B Γ seqTy} (a : T B (head :: Γ) expr) (x : T B Γ expr) :
      Entry base params decl j c f w x →
      Aligned hs ctx base params decl j (i+1) xs b d →
      Aligned hs ctx base params decl j i (⟨j,i,c⟩ :: xs) (row a f b) (row x w d)
  | record {j : Nat} {xs : List Slot} {f : T B (head :: Γ) expr} {w : T B Γ expr}
      {b : T B (head :: Γ) seqTy} {d : T B Γ seqTy} (expand : Bool) :
      (expand = true → ctx.flag = DeclaredFeatures.simpleAt noSorts) →
      (∃ n a x q, motive (member ctx.owner j) (sortAt noSorts n) a x q ∈ hs) →
      Aligned hs ctx base params decl j 0 xs (ctor f (stop b)) (ctor w (stop d)) →
      Aligned hs ctx base params decl j 0 xs
        (marker (shift head (flag expand)) (ctor f (stop b))) (marker (flag expand) (ctor w (stop d)))

theorem reclose (ctx : MethodSteps.State B Γ) (j : Nat)
    (present : fresh (member ctx.owner j) ∈ hs) (fact : J B (expr :: Γ)) :
    fresh (member ctx.enter.owner j) ∈ fact :: FamilyFormation.below expr hs := by
  apply List.mem_cons_of_mem
  change fresh (member (under ctx.owner) j) ∈ _
  rw [← MotiveTable.after_member]
  exact List.mem_map.mpr ⟨_,present,rfl⟩

theorem flag_under (expand : Bool) :
    under (flag (B := B) (Γ := Γ) expand) = flag expand := by cases expand <;> rfl

theorem flag_reopen (expand : Bool) :
    reopenUnder expr (shift head (flag (B := B) (Γ := Γ) expand)) = shift head (flag expand) := by
  cases expand <;> rfl

theorem Aligned.enter (rows : Aligned hs ctx base params decl j i xs b d)
    (fact : J B (expr :: Γ)) :
    Aligned (fact :: FamilyFormation.below expr hs) ctx.enter (outside base) (later params)
      decl j i xs (reopenUnder expr b) (under d) := by
  induction rows with
  | finish => exact .finish _ _
  | boundary i _ ih => exact .boundary i ih
  | group _ ih => exact .group ih
  | @ordinary j i c f w xs b d present entry _ ih =>
    have moved := entry.further
    rw [MethodContext.under_original] at moved
    exact .ordinary (reclose ctx j present fact) moved ih
  | restored a x entry _ ih => exact .restored (reopenUnder expr a) (under x) entry.further ih
  | @record j xs f w b d expand granted known _ ih =>
    change Aligned _ _ _ _ _ _ _ _
      (marker (reopenUnder expr (shift head (flag expand)))
        (ctor (reopenUnder expr f) (stop (reopenUnder expr b))))
      (marker (under (flag expand)) (ctor (under w) (stop (under d))))
    rw [flag_reopen,flag_under]
    refine .record expand ?_ ?_ ih
    · intro enabled
      change under ctx.flag = _
      rw [granted enabled]
      rfl
    · obtain ⟨n,a,x,q,hit⟩ := known
      refine ⟨under n,reopenUnder expr a,under x,under q,List.mem_cons_of_mem _ ?_⟩
      change motive (member (under ctx.owner) j) _ _ _ _ ∈ _
      rw [← MotiveTable.after_member]
      exact List.mem_map.mpr ⟨_,hit,rfl⟩

/-- Only fields that actually demand a recursive hypothesis constrain
the flag. This observation is independent of every method binder. -/
def Permits (ctx : MethodSteps.State B Γ) (xs : List Slot) :=
  ∀ s ∈ xs, MinorType.Permits ctx.flag s.ctor.fields

theorem permits_enter (ctx : MethodSteps.State B Γ) (xs : List Slot) :
    Permits ctx xs ↔ Permits ctx.enter xs := by
  have move (t : Slot) : MinorType.Permits ctx.flag t.ctor.fields ↔
      MinorType.Permits ctx.enter.flag t.ctor.fields := by
    constructor
    · intro ok f present ws i is recField
      change under ctx.flag = _
      rw [ok f present ws i is recField]
      rfl
    · intro ok f present ws i is recField
      exact rename_injective (Strengthener.ofWeaken (ParameterTerms Terms B) expr)
        (show under ctx.flag = under DeclaredFeatures.recurs from ok f present ws i is recField)
  exact ⟨fun ok t h => (move t).mp (ok t h),fun ok t h => (move t).mpr (ok t h)⟩

theorem permits_next (ctx : MethodSteps.State B Γ) (s : Slot) (xs : List Slot) :
    Permits ctx (s :: xs) ↔ MinorType.Permits ctx.flag s.ctor.fields ∧ Permits ctx.enter xs := by
  rw [← permits_enter]
  simp only [Permits,List.mem_cons,forall_eq_or_imp]

theorem permits_empty (ctx : MethodSteps.State B Γ) : Permits ctx [] :=
  fun _ m => (List.not_mem_nil m).elim


/-- Renaming a remaining row through a fresh method does not
change its size. Descent uses only the constructor syntax. -/
theorem smaller (w : T B Γ expr) (d : T B Γ seqTy) :
    (under d).size < (ctor w d).size := by
  rw [under,weaken,Term.size_rename]
  change d.size < w.size + (d.size + 0 + 1) + 1
  omega

theorem smaller_restored (x w : T B Γ expr) (d : T B Γ seqTy) :
    (under d).size < (row x w d).size := by
  rw [under,weaken,Term.size_rename]
  change d.size < x.size + (w.size + (d.size + 0 + 1) + 1) + 1
  omega

theorem smaller_boundary (d : T B Γ seqTy) : d.size < (stop d).size := by
  change d.size < d.size + 0 + 1
  omega

theorem smaller_group (d : T B Γ seqTy) : d.size < (repeats d).size := by
  change d.size < d.size + 0 + 1
  omega

theorem smaller_record (w : T B Γ eta) (d : T B Γ seqTy) : d.size < (marker w d).size := by
  change d.size < w.size + (d.size + 0 + 1) + 1
  omega

theorem head_permits {c : Spec.Constructor} (accepted : Permits ctx (⟨j,i,c⟩ :: xs))
    {f : Spec.Field} (here : f ∈ c.fields) {ws index is} (kind : f.kind = .recursive ws index is) :
    ctx.flag = DeclaredFeatures.recurs :=
  accepted _ List.mem_cons_self _ here _ _ _ kind

end MethodRows
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
