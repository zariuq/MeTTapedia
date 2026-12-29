module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TargetLevel
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Resolving generated signatures at bounded positions

The family interface reduces to finite lists of names, together
with the equations for constructors in those lists. The source
provides the ordinals and the actual target level. A block with
copied groups may use a longer list of methods than its list of
public constructors.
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

open QuotientMembers (constructorOf recursor induction)
open HeadLevels (positions others)

open HeadComparison (Related)
open HeadLevels (spine)
open FieldIndices.Scope (position)
open IndependentWitnesses (Entry)
open ReadbackEntries (Display Opening)
open Spec (ConstInfo)

open ReadbackOrigins (Ends)
open ReadbackSpecialization (Layers Agrees)
open ReadbackOrdinary (Link)
open GeneratedHeads (Maps Designator Spells)
open HeadInstantiation (Opens)
open LevelTransport (assignment)

open IssuedVocabulary (Preserves Lines Generated)
open MethodSources (ruleOfAt)
open ReadbackOrigins (Restriction)

open ConstructorLookup (Row seqTy tableOfRows emitRow)
open FieldIndices.Scope (position)

namespace RecursorRanges

noncomputable section

variable {N : Type} {Ω : List (Ty H Empty)} {widths : List Nat} {j i : Nat}
    {d : T (Names N) Ω seqTy}

theorem Rows.emit (xs : List (TermAt N Ω)) (found : widths[j]? = some (i + xs.length))
    (tail : Rows widths (j+1) 0 d) : Rows widths j i (emitRow xs d) := by
  induction xs generalizing i with
  | nil => exact .boundary found tail
  | cons x xs ih =>
    refine .ordinary found (by simp) (ih ?_)
    rw [List.length_cons,show i + (xs.length + 1) = i + 1 + xs.length by omega] at found
    exact found

theorem Rows.line (r : Row (Names N) Ω) (found : widths[j]? = some r.fields.length)
    (tail : Rows widths (j+1) 0 d) : Rows widths j 0 (r.write d) := by
  have entry := Rows.emit (i := 0) r.fields (by rw [Nat.zero_add]; exact found) tail
  unfold Row.write
  split
  · exact entry
  · exact .label entry

theorem Rows.suffix (prior : List Nat) (rs : List (Row (Names N) Ω)) :
    Rows (prior ++ rs.map (fun r => r.fields.length)) prior.length 0 (tableOfRows rs) := by
  induction rs generalizing prior with
  | nil =>
    rw [List.map_nil,List.append_nil]
    exact .finish
  | cons r rs ih =>
    refine Rows.line (d := tableOfRows rs) r ?_ ?_
    · rw [List.getElem?_append_right (by omega),Nat.sub_self]
      rfl
    · simpa only [List.append_assoc,List.length_append,List.length_singleton,List.singleton_append,
        List.map_cons] using ih (prior ++ [r.fields.length])

theorem Rows.table (rs : List (Row (Names N) Ω)) :
    Rows (rs.map (fun r => r.fields.length)) 0 0 (tableOfRows rs) := Rows.suffix [] rs

variable {U : Nat} {R : Book N U} {D : ReadbackScope.Reader N U R.names}
    {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω} {Γ : List LocalDecl}
    {h : T (Names N) Ω head} {e : T (Names N) Ω elimination} {r : T (Names N) Ω recTy}
    {B : T (Names N) Ω block} {n : Nat} {members methods : List Nat}

structure Plan (R : Book N U) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) (h : T (Names N) Ω head) (e : T (Names N) Ω elimination)
    (r : T (Names N) Ω recTy) (B : T (Names N) Ω block) (n : Nat) (members methods : List Nat)
    (known : T (Names N) Ω head → Prop := Generated R env) : Prop where
  slots : MemberBounds.Slots N h (const (.var .zero)) B n members
  bounds : Block methods 0 B
  named : ∀ j, j < n → known (member h (position j))
  constructorAt : ∀ j i m, members[j]? = some m → i < m →
    known (ctorName h (position j) (position i))
  recursor : ∀ j, j < methods.length → ∀ u : VLevel, u.WF U →
    From (Issued R.old) ⟨Ω,hs,RecursorTarget.ask e (env.universeAt u)⟩ →
    known (recursorAt noSorts (member h (position j)) (env.universeAt u))
  row : ∀ j i m, methods[j]? = some m → i < m → ∀ u : VLevel, u.WF U →
    ∀ x y t, From (Issued R.old) ⟨Ω,hs,RecursorTarget.ask e (env.universeAt u)⟩ →
    From (Issued R.old) ⟨Ω,hs,demand h (env.universeAt u) r B (ruleGoal h j i) x y t⟩ →
    From (Issued R.old) ⟨Ω,hs,EquationPermission.ask e⟩ →
    From (Issued R.old) ⟨Ω,hs,MajorInputs.ask B (position j)⟩ →
    ∃ df ls, ReadbackEntries.Registered R env Γ x y t df ls

theorem Plan.family {known : T (Names N) Ω head → Prop}
    (plan : Plan R env hs Γ h e r B n members methods known)
    (ctx : R.Context env hs Γ D) : MixedDirectory.Family R env hs Γ h e r B known where
  former := by
    intro k t lookup
    obtain ⟨j,rfl,lt⟩ := plan.slots.former ctx.locals lookup
    exact plan.named j lt
  data := by
    intro k i t lookup
    obtain ⟨j,l,m,rfl,rfl,found,lt⟩ := plan.slots.constructorAt R.places ctx.locals lookup
    exact plan.constructorAt j l m found lt
  elimination := by
    intro m k x y t mode seen
    obtain ⟨j,rfl,lt⟩ := (request ctx.locals plan.bounds seen).family
    obtain ⟨u,wf,rfl⟩ := TargetLevel.level ctx mode
    exact plan.recursor j lt u wf mode
  equation := by
    intro m k i x y t mode seen permission major
    obtain ⟨j,l,size,rfl,rfl,found,lt⟩ := (request ctx.locals plan.bounds seen).method
    obtain ⟨u,wf,rfl⟩ := TargetLevel.level ctx mode
    exact plan.row j l size found lt u wf x y t mode seen permission major

end
end RecursorRanges
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
