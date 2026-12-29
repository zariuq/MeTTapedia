module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodInstances
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering a constructor table derivation

Over a context with no independent methods judgment, the seven
clauses account for every constructor row and both possible goals.
The recursive premise stays in its extended context.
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

namespace MethodDerivations

open Elimination (under markedAt)
open AppliedFamily (appAt field)
open UnseenValues (head sortAt)
open InductiveAdmission (memberAt typeOfAt firstAt goal)
open ContainerInstance (substitute shift)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos first following ctor done stop marker)
open ConstructorFormation (repeatAt entryAt closeAt endAt repeats)
open RepeatedRows (row rowAt)
open CopiedConstructors (nameAt nextAt)
open RecursorFacts (fresh motive method)
open FieldIndices.Scope (lam)

open MethodSources
open Introductions (Predicate)
open RecursorFacts (newAt methodAt motiveAt)
open RecursiveOccurrences (lamAt)
open Returned (fieldAt)

open Introductions (ReadingOf)
open MethodInstances

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

/-- The scope of a method entry is the recursive premise. Its own
minor type and every earlier method are checked before entering it. -/
inductive Needed (D : Predicate B) : Predicate B
  | ordinary {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (k i : T B Ω pos) (r : T B Ω recTy) (p s f : T B (head :: Ω) expr)
      (w n : T B Ω expr) (b : T B (head :: Ω) seqTy) (d : T B Ω seqTy) (g : T B Ω goal)
      (l v y : T B (expr :: Ω) expr) :
      D ⟨Ω,hs,fresh (memberAt noSorts h k)⟩ →
      D ⟨Ω,hs,MinorInputs.ask r (memberAt noSorts h k) f w (substitute p (nameAt noSorts h k i)) (.var .zero) n⟩ →
      D ⟨expr :: Ω,
         bindMethod hs (nameAt noSorts h k i) f w (substitute p (nameAt noSorts h k i)),
         ask (under h) (under k) (following (under i)) (under r) (reopenUnder expr p)
           (supplied s) (reopenUnder expr b) (under d) (under g) l v y⟩ →
      Needed D ⟨Ω,hs,ask h k i r p s (ctor f b) (ctor w d) g (lam n l) (lam n v) (field n y)⟩
  | nextFamily {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (k i : T B Ω pos) (r : T B Ω recTy) (p s : T B (head :: Ω) expr)
      (b : T B (head :: Ω) seqTy) (d : T B Ω seqTy) (g : T B Ω goal) (l v y : T B Ω expr) :
      D ⟨Ω,hs,ask h (following k) first r p s b d g l v y⟩ →
      Needed D ⟨Ω,hs,ask h k i r p s (stop b) (stop d) g l v y⟩
  | record {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (k : T B Ω pos) (r : T B Ω recTy) (p s : T B (head :: Ω) expr)
      (w : T B Ω eta) (n : T B Ω level) (f : T B (head :: Ω) expr) (witness q : T B Ω expr)
      (c : T B (head :: Ω) expr) (t : T B Ω expr) (b : T B (head :: Ω) seqTy) (d : T B Ω seqTy)
      (g : T B Ω goal) (l v y : T B Ω expr) :
      D ⟨Ω,hs,DeclaredFeatures.ask w r⟩ →
      D ⟨Ω,hs,motive (memberAt noSorts h k) (sortAt noSorts n) f witness q⟩ →
      D ⟨Ω,hs,ask h k first r p s (ctor c (stop b)) (ctor t (stop d)) g l v y⟩ →
      Needed D ⟨Ω,hs,ask h k first r p s (marker (shift head w) (ctor c (stop b)))
         (marker w (ctor t (stop d))) g l v y⟩
  | typeGoal {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (k i : T B Ω pos) (r : T B Ω recTy) (p s : T B (head :: Ω) expr)
      (d : T B Ω head) (t : T B Ω expr) (f : T B (head :: Ω) expr) (w q y : T B Ω expr) :
      D ⟨Ω,hs,motive d t f w q⟩ →
      D ⟨Ω,hs,MotiveTelescope.ask t w q (.var .zero) y⟩ →
      Needed D ⟨Ω,hs,ask h k i r p s done done (typeOfAt noSorts d) (substitute s d) (substitute s d) y⟩
  | ruleGoal {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (k i : T B Ω pos) (r : T B Ω recTy) (p s : T B (head :: Ω) expr)
      (c : T B Ω head) (f : T B (head :: Ω) expr) (w b z l v y : T B Ω expr) :
      D ⟨Ω,hs,method c f w b z⟩ →
      D ⟨Ω,hs,EquationInputs.ask s f w b z (.var .zero) l v y⟩ →
      Needed D ⟨Ω,hs,ask h k i r p s done done (ruleOfAt noSorts c) l v y⟩
  | repeatGroup {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (k i : T B Ω pos) (r : T B Ω recTy) (p s : T B (head :: Ω) expr)
      (b : T B (head :: Ω) seqTy) (d : T B Ω seqTy) (g : T B Ω goal) (l v y : T B Ω expr) :
      D ⟨Ω,hs,ask h k i r p s b d g l v y⟩ →
      Needed D ⟨Ω,hs,ask h k i r p s (repeats b) (repeats d) g l v y⟩
  | restored {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (k i : T B Ω pos) (r : T B Ω recTy) (p s a : T B (head :: Ω) expr)
      (c : T B Ω expr) (f : T B (head :: Ω) expr) (w n : T B Ω expr) (b : T B (head :: Ω) seqTy)
      (d : T B Ω seqTy) (g : T B Ω goal) (l v y : T B (expr :: Ω) expr) :
      D ⟨Ω,hs,MinorInputs.ask r (memberAt noSorts h k) f w c (.var .zero) n⟩ →
      D ⟨expr :: Ω,
         bindMethod hs (nameAt noSorts h k i) f w c,
         ask (under h) (under k) (following (under i)) (under r) (reopenUnder expr p)
           (supplied s) (reopenUnder expr b) (under d) (under g) l v y⟩ →
      Needed D ⟨Ω,hs,ask h k i r p s (row a f b) (row c w d) g (lam n l) (lam n v) (field n y)⟩

variable [DecidableEq V]

theorem introductions : ReadingOf (B := B) (judgment% "methods") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | ordinary h k i r p s f w n b d g l v y first second third =>
      exact .ordinary h k i r p s f w n b d g l v y
        (lift _ first) (lift _ second) (lift _ third)
    | nextFamily h k i r p s b d g l v y first =>
      exact .nextFamily h k i r p s b d g l v y
        (lift _ first)
    | record h k r p s w n f witness q c t b d g l v y first second third =>
      exact .record h k r p s w n f witness q c t b d g l v y
        (lift _ first) (lift _ second) (lift _ third)
    | typeGoal h k i r p s d t f w q y first second =>
      exact .typeGoal h k i r p s d t f w q y
        (lift _ first) (lift _ second)
    | ruleGoal h k i r p s c f w b z l v y first second =>
      exact .ruleGoal h k i r p s c f w b z l v y
        (lift _ first) (lift _ second)
    | repeatGroup h k i r p s b d g l v y first =>
      exact .repeatGroup h k i r p s b d g l v y
        (lift _ first)
    | restored h k i r p s a c f w n b d g l v y first second =>
      exact .restored h k i r p s a c f w n b d g l v y
        (lift _ first) (lift _ second)
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨case0,case1,case2,case3,case4,case5,case6⟩ u step
      cases step with
      | @ordinary Ω hs h k i r p s f w n b d g l v y first second third =>
        exact (ordinary_use hs noSorts
          (Fin.cons (kernel! h) (Fin.cons (kernel! k)
          (Fin.cons (kernel! i) (Fin.cons (kernel! r)
          (Fin.cons (kernel! p) (Fin.cons (kernel! s)
          (Fin.cons (kernel! f) (Fin.cons (kernel! w)
          (Fin.cons (kernel! n) (Fin.cons (kernel! b)
          (Fin.cons (kernel! d) (four (kernel! g) (kernel! l) (kernel! v) (kernel! y)))))))))))))).mp
          (case0 _ _ _ hs) ⟨first,second,third⟩
      | @nextFamily Ω hs h k i r p s b d g l v y first =>
        exact (nextFamily_use hs noSorts
          (Fin.cons (kernel! h) (Fin.cons (kernel! k)
          (Fin.cons (kernel! i) (Fin.cons (kernel! r)
          (Fin.cons (kernel! p) (Fin.cons (kernel! s)
          (Fin.cons (kernel! b) (Fin.cons (kernel! d)
          (four (kernel! g) (kernel! l) (kernel! v) (kernel! y))))))))))).mp
          (case1 _ _ _ hs) first
      | @record Ω hs h k r p s w n f witness q c t b d g l v y first second third =>
        exact (record_use hs noSorts
          (Fin.cons (kernel! h) (Fin.cons (kernel! k)
          (Fin.cons (kernel! r) (Fin.cons (kernel! p)
          (Fin.cons (kernel! s) (Fin.cons (kernel! w)
          (Fin.cons (kernel! n) (Fin.cons (kernel! f)
          (Fin.cons (kernel! witness) (Fin.cons (kernel! q)
          (Fin.cons (kernel! c) (Fin.cons (kernel! t)
          (Fin.cons (kernel! b) (Fin.cons (kernel! d)
          (four (kernel! g) (kernel! l) (kernel! v) (kernel! y))))))))))))))))).mp
          (case2 _ _ _ hs) ⟨first,second,third⟩
      | @typeGoal Ω hs h k i r p s d t f w q y first second =>
        exact (typeGoal_use hs noSorts
          (Fin.cons (kernel! h) (Fin.cons (kernel! k)
          (Fin.cons (kernel! i) (Fin.cons (kernel! r)
          (Fin.cons (kernel! p) (Fin.cons (kernel! s)
          (Fin.cons (kernel! d) (Fin.cons (kernel! t)
          (four (kernel! f) (kernel! w) (kernel! q) (kernel! y))))))))))).mp
          (case3 _ _ _ hs) ⟨first,second⟩
      | @ruleGoal Ω hs h k i r p s c f w b z l v y first second =>
        exact (ruleGoal_use hs noSorts
          (Fin.cons (kernel! h) (Fin.cons (kernel! k)
          (Fin.cons (kernel! i) (Fin.cons (kernel! r)
          (Fin.cons (kernel! p) (Fin.cons (kernel! s)
          (Fin.cons (kernel! c) (Fin.cons (kernel! f)
          (Fin.cons (kernel! w) (Fin.cons (kernel! b)
          (four (kernel! z) (kernel! l) (kernel! v) (kernel! y))))))))))))).mp
          (case4 _ _ _ hs) ⟨first,second⟩
      | @repeatGroup Ω hs h k i r p s b d g l v y first =>
        exact (repeatGroup_use hs noSorts
          (Fin.cons (kernel! h) (Fin.cons (kernel! k)
          (Fin.cons (kernel! i) (Fin.cons (kernel! r)
          (Fin.cons (kernel! p) (Fin.cons (kernel! s)
          (Fin.cons (kernel! b) (Fin.cons (kernel! d)
          (four (kernel! g) (kernel! l) (kernel! v) (kernel! y))))))))))).mp
          (case5 _ _ _ hs) first
      | @restored Ω hs h k i r p s a c f w n b d g l v y first second =>
        exact (restored_use hs noSorts
          (Fin.cons (kernel! h) (Fin.cons (kernel! k)
          (Fin.cons (kernel! i) (Fin.cons (kernel! r)
          (Fin.cons (kernel! p) (Fin.cons (kernel! s)
          (Fin.cons (kernel! a) (Fin.cons (kernel! c)
          (Fin.cons (kernel! f) (Fin.cons (kernel! w)
          (Fin.cons (kernel! n) (Fin.cons (kernel! b)
          (Fin.cons (kernel! d) (four (kernel! g) (kernel! l) (kernel! v) (kernel! y)))))))))))))))).mp
          (case6 _ _ _ hs) ⟨first,second⟩
    · intro use
      exact ⟨fun _ σ θ hs => (ordinary_use hs σ θ).mpr
          (fun step => use (.ordinary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ step.1 step.2.1 step.2.2)),
        fun _ σ θ hs => (nextFamily_use hs σ θ).mpr
          (fun step => use (.nextFamily _ _ _ _ _ _ _ _ _ _ _ _ step)),
        fun _ σ θ hs => (record_use hs σ θ).mpr
          (fun step => use (.record _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ step.1 step.2.1 step.2.2)),
        fun _ σ θ hs => (typeGoal_use hs σ θ).mpr
          (fun step => use (.typeGoal _ _ _ _ _ _ _ _ _ _ _ _ step.1 step.2)),
        fun _ σ θ hs => (ruleGoal_use hs σ θ).mpr
          (fun step => use (.ruleGoal _ _ _ _ _ _ _ _ _ _ _ _ _ _ step.1 step.2)),
        fun _ σ θ hs => (repeatGroup_use hs σ θ).mpr
          (fun step => use (.repeatGroup _ _ _ _ _ _ _ _ _ _ _ _ step)),
        fun _ σ θ hs => (restored_use hs σ θ).mpr
          (fun step => use (.restored _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ step.1 step.2))⟩

abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "methods") a

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean quiet

theorem recovers_iff (h : T B Γ head) (k i : T B Γ pos) (r : T B Γ recTy)
    (p s : T B (head :: Γ) expr) (b : T B (head :: Γ) seqTy)
    (d : T B Γ seqTy) (g : T B Γ goal) (l v y : T B Γ expr) :
    From A ⟨Γ,hs,ask h k i r p s b d g l v y⟩ ↔ Needed (From A) ⟨Γ,hs,ask h k i r p s b d g l v y⟩ :=
  introductions.recover clean quiet rfl

end MethodDerivations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
