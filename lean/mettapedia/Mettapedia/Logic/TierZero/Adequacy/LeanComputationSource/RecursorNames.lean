module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursionSteps
public import Mettapedia.Languages.Lean.Spec.RecursorPrefix
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# An open family head and the shared parameters

Applying the parameter sequence to the actual member and to a bound
member are two instantiations of one function. This identifies the
family key in a motive fact independently of binder names.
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

namespace RecursorNames

open Elimination (under)
open ContainerInstance (shift substitute applyArgs)
open UnseenValues (head const)
open AppliedFamily (appAt)
open FieldIndices.Scope (position)
open MotiveTable (ArgsIn member former later)
open AtMotive (along)
open RecursionInstances (symbolic real withMotive withFamily)
open MethodInstances (supplied)
open RecursorFacts (fresh motive)
open ParametricSource (ParameterTerms)
open Mettapedia.Languages.Lean

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {hs : Facts Judged B Γ} {args values : ArgsIn B Γ}
    {owner : T B Γ head} {p : T B (head :: Γ) expr} {j : Nat}

/-- The head is a genuine bound variable. No family identifier
can occur in the closed parameters supplied to it. -/
noncomputable def parameters (args : ArgsIn B Γ) : T B (head :: Γ) expr :=
  along (const (.var .zero)) args

theorem reopen (args : ArgsIn B Γ) :
    reopenUnder expr (parameters args) = parameters (later args) :=
  TelescopeMove.spine _ _ _

theorem append (args : ArgsIn B Γ) :
    supplied (parameters args) = parameters (later args ++ [.var .zero]) := by
  rw [MethodInstances.supplied,reopen,parameters,parameters,AtMotive.last]
  rfl

theorem apply_head (args : ArgsIn B Γ) (h : T B Γ head) :
    substitute (parameters args) h = applyArgs (const h) args := by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys a ih =>
    rw [parameters,AtMotive.last]
    change appAt noSorts (substitute (parameters ys) h)
      (inst (S := ParameterTerms Terms B) (weaken a) h) = _
    rw [inst_weaken,ih]
    simp [applyArgs]

theorem real_member (args : ArgsIn B Γ) (h : T B Γ head) (j : Nat) :
    real h (position j) (parameters args) = applyArgs (const (member h j)) args :=
  apply_head args _

theorem symbolic_member (args : ArgsIn B Γ) (j : Nat) :
    symbolic (parameters args) (position j) = former j args := by
  have pos : shift head (position (B := B) (Ω := Γ) j) = position j := by
    unfold shift weaken
    exact FamilyIndices.position _ _
  rw [symbolic,pos,← fill_reopened]
  change substitute (reopenUnder head (parameters args)) (member (.var .zero) j) = _
  have move : reopenUnder head (parameters args) = parameters (args.map (shift head)) :=
    TelescopeMove.spine _ _ _
  rw [move,apply_head]
  rfl

theorem locally (active : MethodContext.Local hs) (p_is : p = parameters args)
    (t w : T B Γ expr) (j : Nat) :
    MethodContext.Local (withMotive hs owner (position j) p t w) := by
  subst p
  unfold withMotive
  rw [symbolic_member]
  constructor
  · intro _ found
    rcases List.mem_cons.mp found with rfl | old
    · constructor <;> nofun
    · exact active.weaken.separate _ old
  · exact active.families.add_motive _ _ _ (MotiveTable.root j args)

theorem named (active : MethodContext.Local hs) (d : T B Γ head) :
    MethodContext.Local (fresh d :: hs) := by
  constructor
  · intro _ found
    rcases List.mem_cons.mp found with rfl | old
    · constructor <;> nofun
    · exact active.separate _ old
  · intro _ found
    rcases List.mem_cons.mp found with rfl | old
    · exact ⟨by nofun,by nofun,.other (by nofun)⟩
    · exact active.families _ old

theorem table (tab : MotiveTable.Table hs owner args values) (p_is : p = parameters args)
    (t w : T B Γ expr) :
    MotiveTable.Table (withMotive hs owner (position values.length) p t w) (under owner)
      (later args) (later values ++ [.var .zero]) := by
  subst p
  unfold withMotive
  rw [symbolic_member]
  exact tab.add t w

theorem invisible (ok : ∀ a ∈ hs, Introductions.Clear (judgment% "method") a)
    (owner : T B Γ head) (j : Nat) (p : T B (head :: Γ) expr) (t w : T B Γ expr) :
    ∀ a ∈ withMotive hs owner (position j) p t w, Introductions.Clear (judgment% "method") a := by
  intro _ found
  rcases List.mem_cons.mp found with rfl | old
  · nofun
  obtain ⟨x,prior,rfl⟩ := List.mem_map.mp old
  exact ok x prior

end RecursorNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
