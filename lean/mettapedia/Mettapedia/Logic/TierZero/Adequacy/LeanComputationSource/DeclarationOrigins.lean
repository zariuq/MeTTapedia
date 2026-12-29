module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackSpine
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyMember
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorMember
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering the declaration behind an imported head

An imported name has either an issued scheme, specialized at the
actual level arguments, or one of seven generated signatures. The
latter retain the path to their parent block and the premises that
identify the selected member. Only an issued name can expose a body.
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

namespace DeclarationOrigins

noncomputable section

variable {N : Type} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {h : T (Names N) Ω head} {S : T (Names N) Ω scheme}
    {v : T (Names N) Ω UnseenValues.value} {w b : TermAt N Ω}

/-- Parent paths include the instantiations between the issued line
and the generating rule. -/
inductive Origin (old : Library N) (hs : Facts Judged (Names N) Ω) :
    T (Names N) Ω head → T (Names N) Ω scheme → Prop where
  | direct {h : T (Names N) Ω head} {S : T (Names N) Ω scheme} :
      Path old hs h S → Origin old hs h S
  | former {h : T (Names N) Ω head} {l e r k B t} :
      Path old hs h (declaration l e r B) →
      From (Issued old) ⟨Ω,hs,FamilyMember.lookup h (member h k) (const (.var .zero)) B t⟩ →
      Origin old hs (member h k) (saying t primitive)
  | constructorAt {h : T (Names N) Ω head} {l e r k i B t} :
      Path old hs h (declaration l e r B) →
      From (Issued old) ⟨Ω,hs,FamilyMember.lookup h (ctorName h k i) (const (.var .zero)) B t⟩ →
      Origin old hs (ctorName h k i) (saying t primitive)
  | eliminator {h : T (Names N) Ω head} {l m e r k B x y t} :
      Path old hs h (declaration l e r B) →
      From (Issued old) ⟨Ω,hs,RecursorTarget.ask e m⟩ →
      From (Issued old) ⟨Ω,hs,demand h m r B (typeOfAt noSorts (member h k)) x y t⟩ →
      Origin old hs (recursorAt noSorts (member h k) m) (saying t primitive)
  | classes {h : T (Names N) Ω head} {e u m ed} :
      Path old hs h (quotientSchemeRaw e u ed) →
      From (Issued old) ⟨Ω,hs,classSortAt noSorts ed u m⟩ →
      Origin old hs (quotHead h) (saying (quotType u m) primitive)
  | classOf {h : T (Names N) Ω head} {e u ed} :
      Path old hs h (quotientSchemeRaw e u ed) →
      Origin old hs (classHead h) (saying (classType h u) primitive)
  | lift {h : T (Names N) Ω head} {e u m ed} :
      Path old hs h (quotientSchemeRaw e u ed) →
      From (Issued old) ⟨Ω,hs,sameLevel m m⟩ →
      Origin old hs (liftHead h m) (saying (liftType h e u m) primitive)
  | induct {h : T (Names N) Ω head} {e u ed} :
      Path old hs h (quotientSchemeRaw e u ed) →
      Origin old hs (indHead h) (saying (indType h u) primitive)

theorem parent (locals : Locals hs) (seen : From (Issued old) ⟨Ω,hs,headSays h S⟩)
    (special : tag S ≠ some saysOperation) : Path old hs h S := by
  rcases reached seen locals rfl with ⟨_,_,eq,p⟩ | ⟨_,bad⟩
  · cases eq; exact p
  · exact (special bad).elim

def Good (old : Library N) (q : Query Judged (Names N)) :=
  Locals q.hypotheses → ∀ h S, q.conclusion = headSays h S → Origin old q.hypotheses h S

abbrev Strong (old : Library N) (q : Query Judged (Names N)) := From (Issued old) q ∧ Good old q

theorem keep (proof : From (Issued old) ⟨Ω,hs,headSays h S⟩) (seen : Locals hs → Origin old hs h S) :
    Strong old ⟨Ω,hs,headSays h S⟩ := by
  refine ⟨proof,?_⟩
  intro locals k T₁ eq
  cases eq
  exact seen locals

open HeadInstantiation (positions others)

theorem cover : Focus.Covers (judgment% "says") (positions ++ others) [] (fun _ => false) :=
  ⟨by kernel_reflexivity,by simp⟩

theorem read : readings (withRules logicText (part logicText.rules others)) = .ok
    [FamilyMember.published.within _,ConstructorMember.statement.within _,
     RecursorConclusions.recursor.within _,QuotientMembers.quotientMemberReading.within _,
     QuotientMembers.classMemberReading.within _,QuotientMembers.liftMemberReading.within _,
     QuotientMembers.inductionMemberReading.within _] := by kernel_reflexivity

variable (C : GuardedPremises.Interpretation (Names N))

theorem direct :
    ∀ r ∈ part (found logicText) positions, r.Holds (Names N) C (Strong old) := by
  refine (HeadInstantiation.intro_iff C).mpr ?_
  intro Γ facts h S need
  cases need with
  | start line =>
    exact keep (HeadInstantiation.sufficient (.start line.1)) (fun locals =>
      .direct (ReadbackOrigins.direct locals line.1))
  | step prior wf =>
    exact keep (HeadInstantiation.sufficient (.step prior.1 wf.1)) (fun locals =>
      .direct (.step (ReadbackOrigins.atLevels (reached prior.1) locals) wf.1))

theorem generated :
    ∀ r ∈ part (found logicText) others, r.Holds (Names N) C (Strong old) := by
  have holds := LocalBinding.included (D := From (Issued old)) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed C
  rw [Introductions.selected read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intro Γ σ θ hs
  · refine (FamilyMember.published_use hs σ θ).mpr fun ⟨line,index⟩ => keep ?_ ?_
    · exact (FamilyMember.published_use hs σ θ).mp
        (holds (FamilyMember.published.within _) (by simp) _ _ _ hs) ⟨line.1,index.1⟩
    · exact fun locals => .former (parent locals line.1 (by nofun)) index.1
  · refine (ConstructorMember.publish hs σ θ).mpr fun ⟨line,index⟩ => keep ?_ ?_
    · exact (ConstructorMember.publish hs σ θ).mp
        (holds (ConstructorMember.statement.within _) (by simp) _ _ _ hs) ⟨line.1,index.1⟩
    · exact fun locals => .constructorAt (parent locals line.1 (by nofun)) index.1
  · refine (RecursorUse.recursor_use hs σ θ).mpr fun ⟨line,mode,request⟩ => keep ?_ ?_
    · exact (RecursorUse.recursor_use hs σ θ).mp
        (holds (RecursorConclusions.recursor.within _) (by simp) _ _ _ hs) ⟨line.1,mode.1,request.1⟩
    · exact fun locals => .eliminator (parent locals line.1 (by nofun)) mode.1 request.1
  · refine (QuotientMembers.quotientMember_use hs σ θ).mpr fun ⟨line,sort⟩ => keep ?_ ?_
    · exact (QuotientMembers.quotientMember_use hs σ θ).mp
        (holds (QuotientMembers.quotientMemberReading.within _) (by simp) _ _ _ hs) ⟨line.1,sort.1⟩
    · exact fun locals => .classes (parent locals line.1 (by nofun)) sort.1
  · refine (QuotientMembers.classMember_use hs σ θ).mpr fun line => keep ?_ ?_
    · exact (QuotientMembers.classMember_use hs σ θ).mp
        (holds (QuotientMembers.classMemberReading.within _) (by simp) _ _ _ hs) line.1
    · exact fun locals => .classOf (parent locals line.1 (by nofun))
  · refine (QuotientMembers.liftMember_use hs σ θ).mpr fun ⟨line,level⟩ => keep ?_ ?_
    · exact (QuotientMembers.liftMember_use hs σ θ).mp
        (holds (QuotientMembers.liftMemberReading.within _) (by simp) _ _ _ hs) ⟨line.1,level.1⟩
    · exact fun locals => .lift (parent locals line.1 (by nofun)) level.1
  · refine (QuotientMembers.inductionMember_use hs σ θ).mpr fun line => keep ?_ ?_
    · exact (QuotientMembers.inductionMember_use hs σ θ).mp
        (holds (QuotientMembers.inductionMemberReading.within _) (by simp) _ _ _ hs) line.1
    · exact fun locals => .induct (parent locals line.1 (by nofun))

theorem classified (locals : Locals hs) (seen : From (Issued old) ⟨Ω,hs,headSays h S⟩) :
    Origin old hs h S := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have clear : ∀ q : Query Judged (Names N),
      q.conclusion.head.index ≠ .inl (judgment% "says") → Good old q := by
    intro q outside _ h S eq
    exact (outside (by rw [eq]; rfl)).elim
  have closed := cover.closed (D := From (Issued old)) (E := Good old) I
    (pageOf logicText).derivesBy_closed (by
      intro Δ facts j mem valid h T₁ eq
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
    | line _ hit => exact HeadInstantiation.clean_lib _ hit

theorem transparent (locals : Locals hs)
    (seen : From (Issued old) ⟨Ω,hs,headSays h (saying w (defined b))⟩) :
    Path old hs h (saying w (defined b)) := by
  cases classified locals seen with
  | direct path => exact path

end
end DeclarationOrigins
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
