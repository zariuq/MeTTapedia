module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodDerivations
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Processing the methods of one family

Each constructor adds one domain to both sides and to the recursor type.
Only an ordinary constructor requires a freshly declared member. Restored
constructors use the term supplied by the containing family.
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

namespace MethodSteps

open Elimination (under)
open ContainerInstance (substitute shift)
open UnseenValues (head sortAt)
open ConstructorLookup (pos first following ctor done stop marker)
open InductiveAdmission (memberAt typeOfAt goal)
open CopiedConstructors (nameAt)
open DeclaredFeatures (recTy)
open ConstructorFormation (repeats)
open RepeatedRows (row)
open RecursorFacts (fresh motive method)
open MethodInstances (bindMethod supplied)
open MethodSources (ask ruleOfAt)
open MethodDerivations (recovers_iff Clear)
open EquationSteps (Equation wrap)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

/-- Data shared by the type and equation questions while crossing method binders. -/
structure State (B : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) where
  owner : T B Γ head
  flag : T B Γ recTy
  params : T B (head :: Γ) expr
  recursors : T B (head :: Γ) expr

noncomputable section

def State.enter (ctx : State B Γ) : State B (expr :: Γ) :=
  ⟨under ctx.owner,under ctx.flag,reopenUnder expr ctx.params,supplied ctx.recursors⟩

abbrev question (ctx : State B Γ) (k i : T B Γ pos)
    (b : T B (head :: Γ) seqTy) (d : T B Γ seqTy) (g : T B Γ goal) (out : Equation B Γ) :=
  ask ctx.owner k i ctx.flag ctx.params ctx.recursors b d g out.left out.right out.type

abbrev State.constructorHead (ctx : State B Γ) (k i : T B Γ pos) := nameAt noSorts ctx.owner k i

abbrev State.original (ctx : State B Γ) (k i : T B Γ pos) :=
  substitute ctx.params (ctx.constructorHead k i)

end

def Advances (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (ctx : State B Γ) (k i : T B Γ pos) (f : T B (head :: Γ) expr) (w c : T B Γ expr)
    (b : T B (head :: Γ) seqTy) (d : T B Γ seqTy) (g : T B Γ goal) (out : Equation B Γ) : Prop :=
  ∃ n inner, out = wrap n inner ∧
    From A ⟨Γ,hs,MinorInputs.ask ctx.flag (memberAt noSorts ctx.owner k) f w c (.var .zero) n⟩ ∧
    From A ⟨expr :: Γ,bindMethod hs (ctx.constructorHead k i) f w c,
      question ctx.enter (under k) (following (under i)) (reopenUnder expr b) (under d) (under g) inner⟩

variable [DecidableEq V] (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)
  (ctx : State B Γ) (k i : T B Γ pos)
include clean quiet

theorem boundary (b : T B (head :: Γ) seqTy) (d : T B Γ seqTy) (g : T B Γ goal) (out : Equation B Γ) :
    From A ⟨Γ,hs,question ctx k i (stop b) (stop d) g out⟩ ↔
      From A ⟨Γ,hs,question ctx (following k) first b d g out⟩ := by
  obtain ⟨h,r,p,s⟩ := ctx
  obtain ⟨l,v,y⟩ := out
  unfold question
  dsimp only
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | nextFamily _ _ _ _ _ _ _ _ _ _ _ _ sub => exact sub
  · exact .nextFamily _ _ _ _ _ _ _ _ _ _ _ _

theorem restored_group (b : T B (head :: Γ) seqTy) (d : T B Γ seqTy) (g : T B Γ goal)
    (out : Equation B Γ) :
    From A ⟨Γ,hs,question ctx k i (repeats b) (repeats d) g out⟩ ↔
      From A ⟨Γ,hs,question ctx k i b d g out⟩ := by
  obtain ⟨h,r,p,s⟩ := ctx
  obtain ⟨l,v,y⟩ := out
  unfold question
  dsimp only
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | repeatGroup _ _ _ _ _ _ _ _ _ _ _ _ sub => exact sub
  · exact .repeatGroup _ _ _ _ _ _ _ _ _ _ _ _

theorem type_goal (d : T B Γ head) (out : Equation B Γ) :
    From A ⟨Γ,hs,question ctx k i done done (typeOfAt noSorts d) out⟩ ↔
      out.left = substitute ctx.recursors d ∧ out.right = substitute ctx.recursors d ∧
        ∃ t f w q, From A ⟨Γ,hs,motive d t f w q⟩ ∧
          From A ⟨Γ,hs,MotiveTelescope.ask t w q (.var .zero) out.type⟩ := by
  obtain ⟨h,r,p,s⟩ := ctx
  obtain ⟨l,v,y⟩ := out
  unfold question
  dsimp only
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | typeGoal _ _ _ _ _ _ _ _ _ _ _ _ hit endAt => exact ⟨rfl,rfl,_,_,_,_,hit,endAt⟩
  · rintro ⟨rfl,rfl,t,f,w,q,hit,endAt⟩
    exact .typeGoal _ _ _ _ _ _ _ _ _ _ _ _ hit endAt

theorem rule_goal (c : T B Γ head) (out : Equation B Γ) :
    From A ⟨Γ,hs,question ctx k i done done (ruleOfAt noSorts c) out⟩ ↔
      ∃ f w b z, From A ⟨Γ,hs,method c f w b z⟩ ∧
        From A ⟨Γ,hs,EquationSteps.question ctx.recursors f w b z (.var .zero) out⟩ := by
  obtain ⟨h,r,p,s⟩ := ctx
  obtain ⟨l,v,y⟩ := out
  unfold question
  dsimp only
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | ruleGoal _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit endAt => exact ⟨_,_,_,_,hit,endAt⟩
  · rintro ⟨f,w,b,z,hit,endAt⟩
    exact .ruleGoal _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit endAt


theorem ordinary (f : T B (head :: Γ) expr) (w : T B Γ expr)
    (b : T B (head :: Γ) seqTy) (d : T B Γ seqTy) (g : T B Γ goal) (out : Equation B Γ) :
    From A ⟨Γ,hs,question ctx k i (ctor f b) (ctor w d) g out⟩ ↔
      From A ⟨Γ,hs,fresh (memberAt noSorts ctx.owner k)⟩ ∧
        Advances A hs ctx k i f w (ctx.original k i) b d g out := by
  obtain ⟨h,r,p,s⟩ := ctx
  obtain ⟨l,v,y⟩ := out
  unfold question
  dsimp only
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | ordinary _ _ _ _ _ _ _ _ n _ _ _ l v y member minor more =>
      exact ⟨member,n,⟨l,v,y⟩,rfl,minor,more⟩
  · rintro ⟨member,n,⟨l,v,y⟩,same,minor,more⟩
    cases same
    exact .ordinary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ member minor more

theorem restored (a f : T B (head :: Γ) expr) (c w : T B Γ expr)
    (b : T B (head :: Γ) seqTy) (d : T B Γ seqTy) (g : T B Γ goal) (out : Equation B Γ) :
    From A ⟨Γ,hs,question ctx k i (row a f b) (row c w d) g out⟩ ↔
      Advances A hs ctx k i f w c b d g out := by
  obtain ⟨h,r,p,s⟩ := ctx
  obtain ⟨l,v,y⟩ := out
  unfold question
  dsimp only
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | restored _ _ _ _ _ _ _ _ _ _ n _ _ _ l v y minor more =>
      exact ⟨n,⟨l,v,y⟩,rfl,minor,more⟩
  · rintro ⟨n,⟨l,v,y⟩,same,minor,more⟩
    cases same
    exact .restored _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ minor more

theorem record (w : T B Γ eta) (f : T B (head :: Γ) expr) (t : T B Γ expr)
    (b : T B (head :: Γ) seqTy) (d : T B Γ seqTy) (g : T B Γ goal) (out : Equation B Γ) :
    From A ⟨Γ,hs,question ctx k first (marker (shift head w) (ctor f (stop b)))
      (marker w (ctor t (stop d))) g out⟩ ↔
      From A ⟨Γ,hs,DeclaredFeatures.ask w ctx.flag⟩ ∧
      (∃ n a x q, From A ⟨Γ,hs,motive (memberAt noSorts ctx.owner k) (sortAt noSorts n) a x q⟩) ∧
      From A ⟨Γ,hs,question ctx k first (ctor f (stop b)) (ctor t (stop d)) g out⟩ := by
  obtain ⟨h,r,p,s⟩ := ctx
  obtain ⟨l,v,y⟩ := out
  unfold question
  dsimp only
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    generalize raised : shift head w = _w at step
    cases step with
    | record _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ext hit more => exact ⟨ext,⟨_,_,_,_,hit⟩,more⟩
  · rintro ⟨ext,⟨n,a,x,q,hit⟩,more⟩
    exact .record _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ext hit more

end MethodSteps
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
