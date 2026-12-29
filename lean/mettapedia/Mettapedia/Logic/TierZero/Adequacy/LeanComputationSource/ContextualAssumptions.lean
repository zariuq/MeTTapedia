module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContextualAnswer
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorArticle
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The hypotheses of open Lean comparisons

A declaration of a variable starts with that variable. An equation
introducing a universe variable is reflexive and uses a level slot.
A local comparison can also serve as the guard of a branch. Its
truth still needs a proof in the receiving context.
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

namespace ContextualAssumptions

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open ParametricSource (objects ParameterTerms)
open Files (Names Issued)
open Ordinary (From params)
open UnseenValues (convert sameLevel)
open FieldFormation (among)
open ContextualAnswer (Selected placed position GivenHere)

variable {B : Frame (objects logicText Empty)} (M : Places B.Names)
    {Ω : List (Ty H Empty)} {hs : Facts Judged B Ω} {j : J B Ω}
    {A : Files.Closed B → Prop}

inductive Allowed : List SortCode → Tree → Prop where
  | level {i : Nat} {ss : List SortCode} : ss[i]? = some levelSort →
      Allowed ss (equal (.idx i) (.idx i))
  | guard {ss : List SortCode} (x y a : Tree) : Allowed ss (LocalJudgments.equation x y a)
  | family {ss : List SortCode} (i : Nat) : Allowed ss (LocalJudgments.familyVar i)
  | variableAt {ss : List SortCode} (i : Nat) (a : Tree) :
      Allowed ss (LocalJudgments.known (.idx i) a)
  | valued {ss : List SortCode} (i : Nat) (v a : Tree) :
      Allowed ss (LocalJudgments.defined (.idx i) v a)

theorem Allowed.assumption {ss : List SortCode} {x : Tree} (h : Allowed ss x) :
    leanKinds.Assumed levelSemantics x := by
  cases h with
  | level => exact ⟨equalAt,rfl,by decide +kernel,by decide +kernel,fun _ => ⟨_,0,_,_,rfl⟩⟩
  | guard => exact ⟨0,rfl,by decide +kernel,by decide +kernel,by nofun⟩
  | family => exact ⟨LocalJudgments.memberAt,rfl,by decide +kernel,by decide +kernel,fun _ => ⟨_,0,_,_,rfl⟩⟩
  | variableAt i _ =>
    exact ⟨judgmentNames.idxOf "lookup",rfl,by decide +kernel,by decide +kernel,
      fun _ => ⟨_,0,i,_,rfl⟩⟩
  | valued => exact ⟨judgmentNames.idxOf "vlookup",rfl,by decide +kernel,by decide +kernel,fun _ => ⟨_,0,_,_,rfl⟩⟩

theorem Allowed.formed {ss : List SortCode} {x : Tree} (h : Allowed ss x)
    (d : Tree → Prop) (has : d x) : levelSemantics.Formed ss d x := by
  cases h with
  | level ok => exact fun _ => ⟨⟨ok,has⟩,⟨ok,has⟩,trivial⟩
  | guard | family | variableAt | valued => exact fun no => nomatch no

abbrev imageOf (j : J B Ω) :=
  plain (tests := nothing K) ((logic.declared.withTests (claims K)).judgment (inKernel logic j))

abbrev code (j : J B Ω) := codeJudgment inNumbers noParameters M (imageOf j)

abbrev types (Ω : List (Ty H Empty)) :=
  (Ω.map (Ty.weaken extends_logic)).map (codeTy inNumbers.formers noParameters.number)

def Admissible (hs : Facts Judged B Ω) := ∀ j ∈ hs, Allowed (types Ω) (code M j)

theorem admitted (localFacts : Admissible M hs) : GivenHere M A ⟨Ω,hs,j⟩ := by
  let ys := (ContextualAnswer.placed (B := B) ⟨Ω,hs,j⟩).hypotheses
  have allowed : ∀ y ∈ ys, Allowed (types Ω) (codeJudgment inNumbers noParameters M y) := by
    intro y mem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact localFacts v hv
  refine ⟨fun y mem => (allowed y mem).assumption,?_⟩
  intro y mem
  have now := (derivedFrom_code inNumbers noParameters M).mpr
    ((logic.recorded text).derivesBy_closed (I := Lines (recordedLines logic A)) |>.hypothesis mem)
  obtain ⟨i,states,old,_⟩ := (allowed y mem).assumption
  exact ⟨fun _ => now,(allowed y mem).formed _ now,levelSemantics.says_old states old⟩


abbrev slot {s : Ty H Empty} (B : Frame (objects logicText Empty)) (x : Var Ω s) :=
  CommonABT.index (S := ParameterTerms (FamilyFormation.WrittenOut.Terms text.constructors)
    (movedFrame logic.withSplices B)) (mapVar (Ty.weaken extends_logic) s x)

theorem at_level (B : Frame (objects logicText Empty)) (x : Var Ω level) :
    (types Ω)[slot B x]? = some levelSort := by
  induction Ω with
  | nil => cases x
  | cons _ _ ih =>
    cases x with
    | zero => rfl
    | succ x => exact ih x

theorem parameter (x : Var Ω level) :
    Allowed (types Ω) (code M (sameLevel (.var x) (.var x))) := by
  exact .level (at_level B x)

theorem lookup (x : Var Ω expr) (a : T B Ω expr) :
    Allowed (types Ω) (code M (Elimination.bindsAt noSorts (.var x) a)) := by
  exact .variableAt (slot B x) _

theorem owner (x : Var Ω expr) :
    Allowed (types Ω) (code M (among (.var x))) := by
  exact .family (slot B x)

open scoped UnseenValues

/-- The extra observation in the body of a local definition. Both
the value and its type are outside the newly opened binder. -/
noncomputable def valueAt {V : Type} {F : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} (τ : Parameter [] → Ty H V) (x v A : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "vlookup"), τ⟩, .cons x (.cons v (.cons A .nil))⟩

noncomputable def letFacts {V : Type} {F : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} (hs : Facts Judged F Γ) (a v : T F Γ expr) :=
  valueAt noSorts (.var .zero) (under v) (under a) :: Elimination.inside hs a

inductive Local : J B Ω → Prop where
  | parameter (x : Var Ω level) : Local (sameLevel (.var x) (.var x))
  | guard (x y a : T B Ω expr) : Local (convert x y a)
  | lookup (x : Var Ω expr) (a : T B Ω expr) : Local (Elimination.bindsAt noSorts (.var x) a)
  | value (x : Var Ω expr) (v a : T B Ω expr) : Local (valueAt noSorts (.var x) v a)
  | family (x : Var Ω expr) : Local (among (.var x))

theorem Local.allowed (h : Local j) : Allowed (types Ω) (code M j) := by
  cases h with
  | parameter x => exact ContextualAssumptions.parameter M x
  | guard => exact .guard _ _ _
  | lookup x a => exact ContextualAssumptions.lookup M x a
  | value x _ _ => exact .valued (slot B x) _ _
  | family x => exact owner M x

theorem comparison (a b T : T B Ω expr)
    (ordered : DeclaresOnce M (recordedLines logic A))
    (scope : ∀ j ∈ hs, Local j) (F : GuardedPremises.Interpretation (movedFrame logic.withSplices B)) :
    Selected F A ⟨Ω,hs,convert a b T⟩ ↔ From A ⟨Ω,hs,convert a b T⟩ :=
  ContextualAnswer.iff_derived M F ordered (admitted M fun _ mem => (scope _ mem).allowed M)
    (by change 0 < LogicRange.judgmentCount; decide +kernel) (by kernel_rfl)


theorem Local.weaken (localFact : Local j) (s : Ty H Empty) :
    Local (j.weaken [s]) := by
  cases localFact with
  | parameter x => exact .parameter (.succ x)
  | family x => exact .family (.succ x)
  | guard x y a =>
    exact .guard (weaken (S := ParameterTerms Terms B) x) (weaken (S := ParameterTerms Terms B) y)
      (weaken (S := ParameterTerms Terms B) a)
  | value x v a =>
    exact .value (.succ x) (weaken (S := ParameterTerms Terms B) v) (weaken (S := ParameterTerms Terms B) a)
  | lookup x a =>
    exact .lookup (.succ x) (weaken (S := ParameterTerms Terms B) a)

def Locals (hs : Facts Judged B Ω) := ∀ j ∈ hs, Local j

theorem Locals.below (supported : Locals hs) (s : Ty H Empty) :
    Locals (FamilyFormation.below s hs) := by
  intro j mem
  obtain ⟨prior,here,rfl⟩ := List.mem_map.mp mem
  exact (supported _ here).weaken s

theorem Locals.levels (supported : Locals hs) : Locals (Ordinary.withLevel hs) := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact .parameter .zero
  · exact supported.below level _ earlier

theorem Locals.inside (supported : Locals hs) (a : T B Ω expr) :
    Locals (Elimination.inside hs a) := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact .lookup .zero _
  · exact supported.below expr _ earlier

theorem Locals.letE (supported : Locals hs) (a v : T B Ω expr) :
    Locals (letFacts hs a v) := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact .value .zero _ _
  · exact supported.inside a _ earlier

theorem Locals.former (supported : Locals hs) (a : T B Ω expr) :
    Locals (BlockFormation.withFormer hs a) := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact .family .zero
  · exact supported.inside a _ earlier

theorem Locals.enter (supported : Locals hs) {Δ : List (Ty H Empty)}
    (p : FormationSpine.Header B Ω Δ) : Locals (FormationSpine.enter p hs) := by
  induction p with
  | stop => exact supported
  | parameter a _ ih => exact ih (supported.inside a)
  | former a _ ih => exact ih (supported.former a)

theorem initial (N : Type) (U : Nat) : Locals (Ordinary.context N U) := by
  induction U with
  | zero => exact fun _ h => nomatch h
  | succ _ ih => exact ih.levels

end ContextualAssumptions
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
