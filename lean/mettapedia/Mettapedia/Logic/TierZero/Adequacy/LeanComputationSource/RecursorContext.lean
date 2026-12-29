module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorRanges
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Motive and method assumptions stay inside the generating block

A local telescope supplies no motive or method. A new one is
associated with the family or constructor being visited. In an
inner scope the allowed request is renamed together with the fact.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

open Articles (scheme issued)
open UnseenValues (headSays saying sameHead declared atLevel forLevels operationOf secondOf
  saysOperation levelsOperation saysJudgment)
open HeadInstantiation (inContext openAt)
open ParametricSource (ParameterTerms)
open GuardedPremises (Local)

open ReadbackOrigins (Path tag reached)
open UnseenValues (const primitive defined)
open EquationPermission (elimination)
open Elimination (block)
open InductiveAdmission (declaration typeOfAt recursorAt)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos)
open ConstructorMember (ctorName)
open RecursorConclusions (demand)
open QuotientMembers (member quotientSchemeRaw classSortAt quotHead classHead liftHead indHead
  quotType classType liftType indType)

open FieldIndices.Scope (position)
open ConstructorLookup (first following nth after seqTy Row tableOfRows chosen)
open ConstructorLookup.Written (Skip Pick)
open RecordSources (rows)
open Elimination (paramAt whereAt formerAt)

open BlockFormation (nestedAt)
open InductiveAdmission (goal memberAt)
open MethodSources (ruleOfAt)
open ConstructorLookup (ctor done stop marker)
open ConstructorFormation (repeats)
open RepeatedRows (row)
open RecursorSubstitution (Map apply)
open MemberBounds (position_under)

namespace RecursorRanges

noncomputable section

variable {N : Type} {Ω Δ : List (Ty H Empty)} {h : T (Names N) Ω head}
    {widths : List Nat} {j i : Nat} {d : T (Names N) Ω seqTy} {b : T (Names N) Ω block}
    {g : T (Names N) Ω goal}

open Introductions (Clear)
open RecursorFacts (motive method raiseFact)
open RecursionInstances (withMotive withFamily)
open MethodInstances (bindMethod)

inductive Fact (widths : List Nat) (h : T (Names N) Ω head) : J (Names N) Ω → Prop where
  | external {j : J (Names N) Ω} :
      Clear (judgment% "recursion") j → Clear (judgment% "methods") j →
      Clear (judgment% "motive") j → Clear (judgment% "method") j → Fact widths h j
  | typeAt {c t f w q} : Legal widths h (typeOfAt noSorts c) → Fact widths h (motive c t f w q)
  | methodAt {c f t a z} : Legal widths h (ruleOfAt noSorts c) → Fact widths h (method c f t a z)

variable {hs : Facts Judged (Names N) Ω} {item : J (Names N) Ω}

theorem Fact.push (fact : Fact widths h item) : Fact widths (under h) (raiseFact item) := by
  cases fact with
  | external a b c d => exact .external a b c d
  | @typeAt c t f w q legal =>
    exact .typeAt (c := under c) (t := under t) (f := reopenUnder expr f) (w := under w)
      (q := under q) legal.push
  | @methodAt c f t a z legal =>
    exact .methodAt (c := under c) (f := reopenUnder expr f) (t := under t) (a := under a)
      (z := under z) legal.push

def Context (widths : List Nat) (h : T (Names N) Ω head) (hs : Facts Judged (Names N) Ω) :=
  ∀ item ∈ hs, Fact widths h item

theorem Context.start (locals : Locals hs) : Context widths h hs := by
  intro item mem
  cases locals item mem <;> exact .external (by nofun) (by nofun) (by nofun) (by nofun)

theorem Context.recursion (ok : Context widths h hs) :
    ∀ q ∈ hs, Clear (judgment% "recursion") q := by
  intro q mem
  cases ok q mem with
  | external h _ _ _ => exact h
  | typeAt | methodAt => nofun

theorem Context.methods (ok : Context widths h hs) :
    ∀ q ∈ hs, Clear (judgment% "methods") q := by
  intro q mem
  cases ok q mem with
  | external _ h _ _ => exact h
  | typeAt | methodAt => nofun

theorem Context.motiveAt (ok : Context widths h hs)
    {c : T (Names N) Ω head} {f : T (Names N) (head :: Ω) expr} {t w q : TermAt N Ω}
    (mem : motive c t f w q ∈ hs) : Legal widths h (typeOfAt noSorts c) := by
  cases ok _ mem with
  | external _ _ bad _ => exact (bad rfl).elim
  | typeAt legal => exact legal

theorem Context.methodAt (ok : Context widths h hs)
    {c : T (Names N) Ω head} {f : T (Names N) (head :: Ω) expr} {t a z : TermAt N Ω}
    (mem : method c f t a z ∈ hs) : Legal widths h (ruleOfAt noSorts c) := by
  cases ok _ mem with
  | external _ _ _ bad => exact (bad rfl).elim
  | methodAt legal => exact legal

theorem Context.push (ok : Context widths h hs) :
    Context widths (under h) (FamilyFormation.below expr hs) := by
  intro _ mem
  obtain ⟨_,prior,rfl⟩ := List.mem_map.mp mem
  exact (ok _ prior).push

theorem Context.cons (ok : Context widths h hs) (itemOk : Fact widths h item) :
    Context widths h (item :: hs) := List.forall_mem_cons.mpr ⟨itemOk,ok⟩

theorem Context.withType (ok : Context widths h hs) (lt : j < widths.length)
    (p : T (Names N) (head :: Ω) expr) (t w : TermAt N Ω) :
    Context widths (under h) (withMotive hs h (position j) p t w) :=
  ok.push.cons (.typeAt (Legal.push (.typeAt j lt)))

theorem Context.withFamily (ok : Context widths h hs) (lt : j < widths.length)
    (p : T (Names N) (head :: Ω) expr) (t : TermAt N Ω) :
    Context widths (under h) (RecursionInstances.withFamily hs h (position j) p t) :=
  (ok.withType lt p t _).cons (.external (by nofun) (by nofun) (by nofun) (by nofun))

theorem Context.withMethod (ok : Context widths h hs) {m : Nat}
    (found : widths[j]? = some m) (lt : i < m)
    (f : T (Names N) (head :: Ω) expr) (t a : TermAt N Ω) :
    Context widths (under h) (bindMethod hs (ctorName h (position j) (position i)) f t a) :=
  ok.push.cons (.methodAt (Legal.push (.ruleAt j i m found lt)))

end
end RecursorRanges
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
