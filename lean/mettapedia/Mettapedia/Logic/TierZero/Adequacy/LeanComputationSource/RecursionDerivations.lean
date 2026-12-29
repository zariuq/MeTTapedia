module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursionInstances
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Characterizing the recursion judgment

The four source introductions are exhaustive. The parameter step
extends the two partial applications. The two motive steps differ
in whether a public member is introduced.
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

namespace RecursionDerivations

open Elimination (under block paramAt formerAt whereAt)
open BlockFormation (nestedAt)
open AppliedFamily (appAt field)
open UnseenValues (head sortAt)
open InductiveAdmission (abstractHead memberAt firstAt goal recursionAt)
open ContainerInstance (beneath)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos first following)
open RecursorFacts (fresh motive)
open FieldIndices.Scope (lam)


open RecursionInputs
open CopiedConstructors (nextAt)
open Introductions (Predicate)
open RecursorFacts (newAt motiveAt)
open RecursiveOccurrences (lamAt)
open Returned (fieldAt)
open ContainerInstance (shift substitute)
open MethodInstances (supplied)
open ParametricSource (ParameterTerms)

open Introductions (ReadingOf)
open RecursionInstances

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

/-- Only an original family receives a fresh name. The symbolic and
concrete continuations both move past the same motive. -/
inductive Needed (D : Predicate B) : Predicate B
  | parameter {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (m : T B Ω level) (r : T B Ω recTy) (p s : T B (head :: Ω) expr)
      (a : T B Ω expr) (b : T B (head :: expr :: Ω) block) (d : T B (expr :: Ω) block)
      (g : T B Ω goal) (l v y : T B (expr :: Ω) expr) :
      D ⟨expr :: Ω,FamilyFormation.below expr hs,ask (under h) (under m) first (under r) (supplied p) (supplied s) b d
         (under g) l v y⟩ →
      Needed D ⟨Ω,hs,ask h m first r p s (paramAt noSorts (shift head a) (swapFirst b)) (paramAt noSorts a d)
         g (lam a l) (lam a v) (field a y)⟩
  | member {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (m : T B Ω level) (k : T B Ω pos) (r : T B Ω recTy)
      (p s : T B (head :: Ω) expr) (t a : T B Ω expr) (b : T B (head :: expr :: Ω) block)
      (d : T B (expr :: Ω) block) (g : T B Ω goal) (l v y : T B (expr :: Ω) expr) :
      D ⟨Ω,hs,MotiveTelescope.ask t (real h k p) (real h k p) (sortAt noSorts (under m)) a⟩ →
      D ⟨expr :: Ω,withFamily hs h k p t,
         ask (under h) (under m) (following (under k)) (under r) (reopenUnder expr p) (supplied s)
           (supply b p k) (under (substitute d (real h k p))) (under g) l v y⟩ →
      Needed D ⟨Ω,hs,ask h m k r p s
         (formerAt noSorts (shift head t) (swapFirst b)) (formerAt noSorts t d)
         g (lam a l) (lam a v) (field a y)⟩
  | methods {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (m : T B Ω level) (k : T B Ω pos) (r : T B Ω recTy)
      (p s : T B (head :: Ω) expr) (b : T B (head :: Ω) seqTy) (d : T B Ω seqTy) (g : T B Ω goal)
      (l v y : T B Ω expr) :
      D ⟨Ω,hs,MethodSources.ask h first first r p s b d g l v y⟩ →
      Needed D ⟨Ω,hs,ask h m k r p s (whereAt noSorts b) (whereAt noSorts d) g l v y⟩
  | nested {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (m : T B Ω level) (k : T B Ω pos) (r : T B Ω recTy)
      (p s f : T B (head :: Ω) expr) (w t a : T B Ω expr) (b : T B (head :: expr :: Ω) block)
      (d : T B (expr :: Ω) block) (g : T B Ω goal) (l v y : T B (expr :: Ω) expr) :
      D ⟨Ω,hs,MotiveTelescope.ask t w w (sortAt noSorts (under m)) a⟩ →
      D ⟨expr :: Ω,withMotive hs h k p t w,
         ask (under h) (under m) (following (under k)) (under r) (reopenUnder expr p) (supplied s)
           (supply b p k) (under (substitute d w)) (under g) l v y⟩ →
      Needed D ⟨Ω,hs,ask h m k r p s
         (nestedAt noSorts f (shift head t) (swapFirst b)) (nestedAt noSorts w t d)
         g (lam a l) (lam a v) (field a y)⟩

variable [DecidableEq V]

theorem introductions : ReadingOf (B := B) (judgment% "recursion") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | parameter h m r p s a b d g l v y first =>
      exact .parameter h m r p s a b d g l v y
        (lift _ first)
    | member h m k r p s t a b d g l v y first second =>
      exact .member h m k r p s t a b d g l v y
        (lift _ first) (lift _ second)
    | methods h m k r p s b d g l v y first =>
      exact .methods h m k r p s b d g l v y
        (lift _ first)
    | nested h m k r p s f w t a b d g l v y first second =>
      exact .nested h m k r p s f w t a b d g l v y
        (lift _ first) (lift _ second)
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨case0,case1,case2,case3⟩ u step
      cases step with
      | @parameter Ω hs h m r p s a b d g l v y first =>
        exact (parameter_use hs noSorts
          (Fin.cons (kernel! h) (Fin.cons (kernel! m)
          (Fin.cons (kernel! r) (Fin.cons (kernel! p)
          (Fin.cons (kernel! s) (Fin.cons (kernel! a)
          (Fin.cons (kernel! b) (Fin.cons (kernel! d)
          (four (kernel! g) (kernel! l) (kernel! v) (kernel! y))))))))))).mp
          (case0 _ _ _ hs) first
      | @member Ω hs h m k r p s t a b d g l v y first second =>
        exact (member_use hs noSorts
          (Fin.cons (kernel! h) (Fin.cons (kernel! m)
          (Fin.cons (kernel! k) (Fin.cons (kernel! r)
          (Fin.cons (kernel! p) (Fin.cons (kernel! s)
          (Fin.cons (kernel! t) (Fin.cons (kernel! a)
          (Fin.cons (kernel! b) (Fin.cons (kernel! d)
          (four (kernel! g) (kernel! l) (kernel! v) (kernel! y))))))))))))).mp
          (case1 _ _ _ hs) ⟨first,second⟩
      | @methods Ω hs h m k r p s b d g l v y first =>
        exact (methods_use hs noSorts
          (Fin.cons (kernel! h) (Fin.cons (kernel! m)
          (Fin.cons (kernel! k) (Fin.cons (kernel! r)
          (Fin.cons (kernel! p) (Fin.cons (kernel! s)
          (Fin.cons (kernel! b) (Fin.cons (kernel! d)
          (four (kernel! g) (kernel! l) (kernel! v) (kernel! y))))))))))).mp
          (case2 _ _ _ hs) first
      | @nested Ω hs h m k r p s f w t a b d g l v y first second =>
        exact (nested_use hs noSorts
          (Fin.cons (kernel! h) (Fin.cons (kernel! m)
          (Fin.cons (kernel! k) (Fin.cons (kernel! r)
          (Fin.cons (kernel! p) (Fin.cons (kernel! s)
          (Fin.cons (kernel! f) (Fin.cons (kernel! w)
          (Fin.cons (kernel! t) (Fin.cons (kernel! a)
          (Fin.cons (kernel! b) (Fin.cons (kernel! d)
          (four (kernel! g) (kernel! l) (kernel! v) (kernel! y))))))))))))))).mp
          (case3 _ _ _ hs) ⟨first,second⟩
    · intro use
      exact ⟨fun _ σ θ hs => (parameter_use hs σ θ).mpr
          (fun step => use (.parameter _ _ _ _ _ _ _ _ _ _ _ _ step)),
        fun _ σ θ hs => (member_use hs σ θ).mpr
          (fun step => use (.member _ _ _ _ _ _ _ _ _ _ _ _ _ _ step.1 step.2)),
        fun _ σ θ hs => (methods_use hs σ θ).mpr
          (fun step => use (.methods _ _ _ _ _ _ _ _ _ _ _ _ step)),
        fun _ σ θ hs => (nested_use hs σ θ).mpr
          (fun step => use (.nested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ step.1 step.2))⟩

abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "recursion") a

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean quiet

theorem recovers_iff (h : T B Γ head) (m : T B Γ level) (k : T B Γ pos) (r : T B Γ recTy)
    (p s : T B (head :: Γ) expr) (b : T B (head :: Γ) block)
    (d : T B Γ block) (g : T B Γ goal) (l v y : T B Γ expr) :
    From A ⟨Γ,hs,ask h m k r p s b d g l v y⟩ ↔ Needed (From A) ⟨Γ,hs,ask h m k r p s b d g l v y⟩ :=
  introductions.recover clean quiet rfl

end RecursionDerivations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
