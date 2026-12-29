module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberSlots
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursionDerivations
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodDerivations
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Ranges of motive and method requests in generated recursors

Positions for a motive are bounded by the family list. Positions for
a method are bounded by the constructor count in the corresponding
row. The bounds depend only on the binding structure of the block
and survive all substitutions, including opening a nested family.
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

inductive Rows (widths : List Nat) :
    {Δ : List (Ty H Empty)} → Nat → Nat → T (Names N) Δ seqTy → Prop where
  | finish {Δ : List (Ty H Empty)} : Rows widths (Δ := Δ) widths.length 0 done
  | boundary {Δ : List (Ty H Empty)} {j i : Nat} {d : T (Names N) Δ seqTy} :
      widths[j]? = some i → Rows widths (j+1) 0 d → Rows widths j i (stop d)
  | ordinary {Δ : List (Ty H Empty)} {j i m : Nat} {d : T (Names N) Δ seqTy} {x} :
      widths[j]? = some m → i < m → Rows widths j (i+1) d → Rows widths j i (ctor x d)
  | label {Δ : List (Ty H Empty)} {j i : Nat} {d : T (Names N) Δ seqTy} {flag} :
      Rows widths j i d → Rows widths j i (marker flag d)
  | copies {Δ : List (Ty H Empty)} {j i : Nat} {d : T (Names N) Δ seqTy} :
      Rows widths j i d → Rows widths j i (repeats d)
  | restored {Δ : List (Ty H Empty)} {j i m : Nat} {d : T (Names N) Δ seqTy} {x y} :
      widths[j]? = some m → i < m → Rows widths j (i+1) d → Rows widths j i (row x y d)

inductive Block (widths : List Nat) :
    {Δ : List (Ty H Empty)} → Nat → T (Names N) Δ block → Prop where
  | finish {Δ : List (Ty H Empty)} {d : T (Names N) Δ seqTy} :
      Rows widths 0 0 d → Block widths widths.length (whereAt noSorts d)
  | param {Δ : List (Ty H Empty)} {a} {b : T (Names N) (expr :: Δ) block} :
      Block widths 0 b → Block widths 0 (paramAt noSorts a b)
  | family {Δ : List (Ty H Empty)} {j : Nat} {t} {b : T (Names N) (expr :: Δ) block} :
      j < widths.length → Block widths (j+1) b → Block widths j (formerAt noSorts t b)
  | nested {Δ : List (Ty H Empty)} {j : Nat} {f t} {b : T (Names N) (expr :: Δ) block} :
      j < widths.length → Block widths (j+1) b → Block widths j (nestedAt noSorts f t b)

theorem Rows.subst (layout : Rows widths j i d) (σ : Map (Names N) Ω Δ) :
    Rows widths j i (apply σ d) := by
  induction layout with
  | finish => exact .finish
  | boundary hit _ ih => exact .boundary hit ih
  | ordinary hit lt _ ih => exact .ordinary hit lt ih
  | label _ ih => exact .label ih
  | copies _ ih => exact .copies ih
  | restored hit lt _ ih => exact .restored hit lt ih

theorem Block.subst (layout : Block widths j b) (σ : Map (Names N) Ω Δ) :
    Block widths j (apply σ b) := by
  induction layout generalizing Δ with
  | finish rows => exact .finish (rows.subst σ)
  | param _ ih => exact .param (ih (RecursorSubstitution.push σ))
  | family lt _ ih => exact .family lt (ih (RecursorSubstitution.push σ))
  | nested lt _ ih => exact .nested lt (ih (RecursorSubstitution.push σ))

theorem Rows.push (layout : Rows widths j i d) : Rows widths j i (under d) := by
  unfold under weaken
  rw [← bind_var_eq_rename]
  exact layout.subst _

theorem Block.push (layout : Block widths j b) : Block widths j (under b) := by
  unfold under weaken
  rw [← bind_var_eq_rename]
  exact layout.subst _

theorem Block.opened {body : T (Names N) (expr :: Ω) block} (layout : Block widths j body)
    (x : TermAt N Ω) : Block widths j (under (substitute body x)) :=
  (layout.subst (extend (S := ParameterTerms Terms (Names N)) x)).push

inductive Legal (widths : List Nat) (h : T (Names N) Ω head) : T (Names N) Ω goal → Prop where
  | typeAt (n : Nat) : n < widths.length → Legal widths h (typeOfAt noSorts (memberAt noSorts h (position n)))
  | ruleAt (n l m : Nat) : widths[n]? = some m → l < m →
      Legal widths h (ruleOfAt noSorts (ctorName h (position n) (position l)))

abbrev typeGoal (h : T (Names N) Ω head) (n : Nat) :=
  typeOfAt noSorts (memberAt noSorts h (position n))

abbrev ruleGoal (h : T (Names N) Ω head) (n l : Nat) :=
  ruleOfAt noSorts (ctorName h (position n) (position l))

theorem move_type (h : T (Names N) Ω head) (n : Nat) :
    under (typeGoal h n) = typeGoal (under h) n :=
  congrArg (fun k => typeOfAt noSorts (memberAt noSorts (under h) k)) (position_under _)

theorem move_rule (h : T (Names N) Ω head) (n l : Nat) :
    under (ruleGoal h n l) = ruleGoal (under h) n l :=
  congrArg₂ (fun k i => ruleOfAt noSorts (ctorName (under h) k i)) (position_under _) (position_under _)

theorem Legal.push (known : Legal widths h g) : Legal widths (under h) (under g) := by
  cases known with
  | typeAt n lt => exact (move_type h n).symm ▸ Legal.typeAt n lt
  | ruleAt n l m hit lt => exact (move_rule h n l).symm ▸ Legal.ruleAt n l m hit lt

theorem Legal.pull (known : Legal widths (under h) (under g)) : Legal widths h g := by
  generalize eq : under g = out at known
  cases known with
  | typeAt n lt =>
    have same := ScopeReflection.cancel (eq.trans (move_type h n).symm)
    exact same.symm ▸ Legal.typeAt n lt
  | ruleAt n l m hit lt =>
    have same := ScopeReflection.cancel (eq.trans (move_rule h n l).symm)
    exact same.symm ▸ Legal.ruleAt n l m hit lt

theorem Legal.family {k : T (Names N) Ω pos}
    (known : Legal widths h (typeOfAt noSorts (memberAt noSorts h k))) :
    ∃ j, k = position j ∧ j < widths.length := by
  cases known with
  | typeAt j lt => exact ⟨j,rfl,lt⟩

theorem Legal.method {k l : T (Names N) Ω pos}
    (known : Legal widths h (ruleOfAt noSorts (ctorName h k l))) :
    ∃ j i m, k = position j ∧ l = position i ∧ widths[j]? = some m ∧ i < m := by
  cases known with
  | ruleAt j i m hit lt => exact ⟨j,i,m,rfl,rfl,hit,lt⟩

end
end RecursorRanges
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
