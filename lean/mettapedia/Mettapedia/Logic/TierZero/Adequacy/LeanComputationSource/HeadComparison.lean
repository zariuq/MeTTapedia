module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DeclarationOrigins
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorHeads
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Comparing generated heads

The six head rules preserve the scheme of a name, each family and
constructor ordinal, and the place of the extra recursor level.
A comparison can change the supplied levels up to level equality.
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

namespace HeadComparison

noncomputable section

variable {N : Type} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {h k : T (Names N) Ω head}

inductive Related (old : Library N) (hs : Facts Judged (Names N) Ω) :
    T (Names N) Ω head → T (Names N) Ω head → Prop where
  | start {c S} : From (Issued old) ⟨Ω,hs,issued c S⟩ →
      Related old hs (UnseenValues.declared c) (UnseenValues.declared c)
  | levelAt {h k : T (Names N) Ω head} {l m} : Related old hs h k →
      From (Issued old) ⟨Ω,hs,sameLevel l m⟩ → Related old hs (atLevel h l) (atLevel k m)
  | former {h k : T (Names N) Ω head} {i} : Related old hs h k →
      Related old hs (member h i) (member k i)
  | data {h k : T (Names N) Ω head} {i} : Related old hs h k →
      Related old hs (constructorOf h i) (constructorOf k i)
  | eliminate {h k : T (Names N) Ω head} {l m} : Related old hs h k →
      From (Issued old) ⟨Ω,hs,sameLevel l m⟩ → Related old hs (recursor h l) (recursor k m)
  | inductionAt {h k : T (Names N) Ω head} : Related old hs h k →
      Related old hs (induction h) (induction k)

theorem Related.compare (p : Related old hs h k) : From (Issued old) ⟨Ω,hs,sameHead h k⟩ := by
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  induction p with
  | start line => exact HeadLevels.sufficient (.start line)
  | levelAt _ levels ih => exact HeadLevels.sufficient (.step ih levels)
  | former _ ih => exact HeadIntroductions.member closed _ ih
  | data _ ih => exact HeadIntroductions.ctor closed _ ih
  | eliminate _ levels ih => exact RecursorHeads.congruence closed ih levels
  | inductionAt _ ih => exact QuotientMembers.sameInduction_from hs ih

def Good (old : Library N) (q : Query Judged (Names N)) :=
  Locals q.hypotheses → ∀ h k, q.conclusion = sameHead h k → Related old q.hypotheses h k

abbrev Strong (old : Library N) (q : Query Judged (Names N)) := From (Issued old) q ∧ Good old q

theorem keep (proof : From (Issued old) ⟨Ω,hs,sameHead h k⟩) (seen : Locals hs → Related old hs h k) :
    Strong old ⟨Ω,hs,sameHead h k⟩ := by
  refine ⟨proof,?_⟩
  intro locals left right eq
  cases eq
  exact seen locals

theorem use (proof : Strong old ⟨Ω,hs,sameHead h k⟩) (locals : Locals hs) : Related old hs h k :=
  proof.2 locals _ _ rfl

theorem cover : Focus.Covers (judgment% "same") (positions ++ others) [] (fun _ => false) :=
  ⟨by kernel_reflexivity,by simp⟩

theorem read : readings (withRules logicText (part logicText.rules others)) = .ok
    [HeadIntroductions.memberRule.within _,HeadIntroductions.constructorRule.within _,
     RecursorHeads.clause.within _,QuotientMembers.sameInductionReading.within _] := by kernel_reflexivity

variable (C : GuardedPremises.Interpretation (Names N))

theorem direct :
    ∀ r ∈ part (found logicText) positions, r.Holds (Names N) C (Strong old) := by
  refine (HeadLevels.intro_iff C).mpr ?_
  intro Γ facts h k need
  cases need with
  | start line => exact keep (HeadLevels.sufficient (.start line.1)) (fun _ => .start line.1)
  | step prior wf =>
    exact keep (HeadLevels.sufficient (.step prior.1 wf.1)) (fun locals => .levelAt (use prior locals) wf.1)

theorem generated :
    ∀ r ∈ part (found logicText) others, r.Holds (Names N) C (Strong old) := by
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  rw [Introductions.selected read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  refine ⟨?_,?_,?_,?_⟩ <;> intro Γ σ θ hs
  · exact (HeadIntroductions.member_use hs σ θ).mpr fun prior =>
      keep (HeadIntroductions.member closed _ prior.1) (fun locals => .former (use prior locals))
  · exact (HeadIntroductions.constructor_use hs σ θ).mpr fun prior =>
      keep (HeadIntroductions.ctor closed _ prior.1) (fun locals => .data (use prior locals))
  · exact (RecursorHeads.use hs σ θ).mpr fun ⟨prior,levels⟩ =>
      keep (RecursorHeads.congruence closed prior.1 levels.1)
        (fun locals => .eliminate (use prior locals) levels.1)
  · exact (QuotientMembers.sameInduction_use hs σ θ).mpr fun prior =>
      keep (QuotientMembers.sameInduction_from hs prior.1) (fun locals => .inductionAt (use prior locals))

theorem related (locals : Locals hs) (seen : From (Issued old) ⟨Ω,hs,sameHead h k⟩) :
    Related old hs h k := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have clear : ∀ q : Query Judged (Names N),
      q.conclusion.head.index ≠ .inl (judgment% "same") → Good old q := by
    intro q outside _ h k eq
    exact (outside (by rw [eq]; rfl)).elim
  have closed := cover.closed (D := From (Issued old)) (E := Good old) I
    (pageOf logicText).derivesBy_closed (by
      intro Δ facts j mem valid h k eq
      cases valid _ mem <;> cases eq) clear (by simp) (by
      unfold part
      rw [List.filterMap_append,List.forall_mem_append]
      exact ⟨direct I,generated I⟩)
  refine (seen _ closed ?_).2 locals _ _ rfl
  intro ps goal law all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ law (fun a mem => (all a mem).1),clear goal ?_⟩
  rcases law with test | line
  · cases test; nofun
  · cases line with
    | line _ hit => exact HeadLevels.clean_lib _ hit

theorem exact_at (locals : Locals hs) :
    From (Issued old) ⟨Ω,hs,sameHead h k⟩ ↔ Related old hs h k :=
  ⟨related locals,Related.compare⟩

theorem no_crossing {i j : T (Names N) Ω pos} (locals : Locals hs) :
    ¬ From (Issued old) ⟨Ω,hs,sameHead (member h i) (constructorOf k j)⟩ := by
  intro hit
  cases related locals hit

end
end HeadComparison
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
