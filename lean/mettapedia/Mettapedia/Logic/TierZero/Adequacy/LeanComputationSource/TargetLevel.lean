module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorRequests
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackSpine
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a recursor's target level

A large eliminator justifies its target by level equality. The
other two primitive policies fix level zero. The two wrappers
inherit the level from their premise.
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

open RecursorConclusions (intoAt)
open RecursorTarget (ask)
open Elimination (kAt largeAt smallAt)
open FieldLevels (anyAt earlierAt)
open UnseenValues (sameLevelAt)

namespace TargetLevel

noncomputable section

def sites : List Nat := evaluated%
  (["IntoAny","IntoProp","IntoUnbounded","IntoK","EarlierInto"].map names.idxOf)

abbrev Rule := ProjectionInputs.Rule sites

def arbitraryTarget : Rule :=
  let env := scope (names := []) [("m",level)]
  let m : T (unknowns env) [] level := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk [] env ([premise [] (sameLevel m m)],ask (largeAt noSorts) m)

def fixed (loose : Bool) : Rule :=
  let env := scope (names := []) []
  .mk [] env ([],ask (if loose then anyAt noSorts else smallAt noSorts) (zeroAt noSorts))

def wrapped (legacy : Bool) : Rule :=
  let env := scope (names := []) [("E",elimination),("m",level)]
  let e : T (unknowns env) [] elimination := .op (.inr (.mk (0 : Fin 2))) .nil
  let m : T (unknowns env) [] level := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] env ([premise [] (ask e m)],ask (if legacy then earlierAt noSorts e else kAt noSorts e) m)

theorem read : readings (withRules logicText (part logicText.rules sites)) =
    .ok [arbitraryTarget,fixed false,fixed true,wrapped false,wrapped true] := by kernel_reflexivity

variable {N : Type} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {e : T (Names N) Ω elimination} {m : T (Names N) Ω level}
    {C : GuardedPremises.Interpretation (Names N)} {D : Query Judged (Names N) → Prop}

theorem arbitrary_use (hs : Facts Judged (Names N) Ω) (σ : Parameter [] → Ty H Empty)
    (θ : Given arbitraryTarget σ (Names N) Ω) :
    let m : T (Names N) Ω level := kernel! θ (0 : Fin 1)
    Goes C D hs arbitraryTarget σ θ ↔
      (D ⟨Ω,hs,sameLevel m m⟩ → D ⟨Ω,hs,ask (largeAt noSorts) m⟩) := by
  intro m
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,sameLevelAt (image σ) (written m) (written m)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := intoAt (image σ) (largeAt (image σ)) (written m))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq]; rfl)

theorem fixed_use (loose : Bool) (hs : Facts Judged (Names N) Ω) (σ : Parameter [] → Ty H Empty)
    (θ : Given (fixed loose) σ (Names N) Ω) :
    Goes C D hs (fixed loose) σ θ ↔ D ⟨Ω,hs,ask
      (if loose then anyAt noSorts else smallAt noSorts) (zeroAt noSorts)⟩ := by
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := intoAt (image σ) (if loose then anyAt (image σ) else smallAt (image σ))
      (zeroAt (image σ))) (by cases loose <;> kernel_rfl)
    (by simp only [sorts_none (image σ)]; rfl)

theorem wrapped_use (legacy : Bool) (hs : Facts Judged (Names N) Ω) (σ : Parameter [] → Ty H Empty)
    (θ : Given (wrapped legacy) σ (Names N) Ω) :
    let e : T (Names N) Ω elimination := kernel! θ (0 : Fin 2)
    let m : T (Names N) Ω level := kernel! θ (1 : Fin 2)
    Goes C D hs (wrapped legacy) σ θ ↔
      (D ⟨Ω,hs,ask e m⟩ → D ⟨Ω,hs,ask (if legacy then earlierAt noSorts e else kAt noSorts e) m⟩) := by
  intro e m
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,intoAt (image σ) (written e) (written m)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq]; rfl)
  · exact .trans (b := intoAt (image σ)
        (if legacy then earlierAt (image σ) (written e) else kAt (image σ) (written e)) (written m))
      (by cases legacy <;> kernel_rfl) (by simp only [sorts_none (image σ),written_eq]; rfl)

def Good (old : Library N) (q : Query Judged (Names N)) :=
  Locals q.hypotheses → ∀ e m, q.conclusion = ask e m →
    m = zeroAt noSorts ∨ From (Issued old) ⟨q.context,q.hypotheses,sameLevel m m⟩

abbrev Strong (old : Library N) (q : Query Judged (Names N)) := From (Issued old) q ∧ Good old q

theorem keep (proof : From (Issued old) ⟨Ω,hs,ask e m⟩)
    (origin : Locals hs → m = zeroAt noSorts ∨ From (Issued old) ⟨Ω,hs,sameLevel m m⟩) :
    Strong old ⟨Ω,hs,ask e m⟩ := by
  refine ⟨proof,?_⟩
  intro locals k l eq
  cases eq
  exact origin locals

theorem fixed_step (C : GuardedPremises.Interpretation (Names N)) (loose : Bool) :
    (fixed loose).Holds (Names N) C (Strong old) := by
  have within : fixed loose ∈ [arbitraryTarget,fixed false,fixed true,wrapped false,wrapped true] := by
    cases loose <;> simp
  have rule := LocalBinding.included (D := From (Issued old)) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed C _ within
  intro Γ σ θ facts
  exact (fixed_use loose facts σ θ).mpr (keep ((fixed_use loose facts σ θ).mp (rule _ _ _ facts))
    (fun _ => .inl rfl))

theorem wrapped_step (C : GuardedPremises.Interpretation (Names N)) (legacy : Bool) :
    (wrapped legacy).Holds (Names N) C (Strong old) := by
  have within : wrapped legacy ∈ [arbitraryTarget,fixed false,fixed true,wrapped false,wrapped true] := by
    cases legacy <;> simp
  have rule := LocalBinding.included (D := From (Issued old)) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed C _ within
  intro Γ σ θ facts
  exact (wrapped_use legacy facts σ θ).mpr fun prior =>
    keep ((wrapped_use legacy facts σ θ).mp (rule _ _ _ facts) prior.1) (fun locals => prior.2 locals _ _ rfl)

theorem cover : Focus.Covers (judgment% "into") sites [] (fun _ => false) :=
  ⟨by kernel_reflexivity,by simp⟩

theorem origin (locals : Locals hs) (seen : From (Issued old) ⟨Ω,hs,ask e m⟩) :
    m = zeroAt noSorts ∨ From (Issued old) ⟨Ω,hs,sameLevel m m⟩ := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have clear : ∀ q : Query Judged (Names N),
      q.conclusion.head.index ≠ .inl (judgment% "into") → Good old q := by
    intro q outside _ h k eq
    exact (outside (by rw [eq]; rfl)).elim
  have closed := cover.closed (D := From (Issued old)) (E := Good old) I
    (pageOf logicText).derivesBy_closed (by
      intro Δ facts j mem valid h k eq
      cases valid _ mem <;> cases eq) clear (by simp) (by
      rw [Introductions.selected read (by kernel_reflexivity) I]
      simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      refine ⟨?_,fixed_step I false,fixed_step I true,wrapped_step I false,wrapped_step I true⟩
      intro Γ σ θ facts
      have rule := LocalBinding.included (D := From (Issued old)) read (by kernel_reflexivity)
        (pageOf logicText).derivesBy_closed I arbitraryTarget List.mem_cons_self
      exact (arbitrary_use facts σ θ).mpr fun proof =>
        keep ((arbitrary_use facts σ θ).mp (rule _ _ _ facts) proof.1) (fun _ => .inr proof.1))
  refine (seen _ closed ?_).2 locals _ _ rfl
  intro ps goal law all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ law (fun a mem => (all a mem).1),clear goal ?_⟩
  rcases law with test | line
  · cases test; nofun
  · cases line with
    | line _ hit => obtain ⟨_,_,rfl⟩ := hit; nofun

theorem level {U : Nat} {R : Book N U} {D : ReadbackScope.Reader N U R.names}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} (ctx : R.Context env hs Γ D)
    (seen : From (Issued R.old) ⟨Ω,hs,ask e m⟩) :
    ∃ u : VLevel, u.WF U ∧ env.universeAt u = m := by
  rcases origin ctx.locals seen with rfl | proof
  · exact ⟨.zero,trivial,ctx.scale.zero⟩
  · obtain ⟨u,_,wf,_,eq,_⟩ := ctx.scale.compare ctx.locals proof
    exact ⟨u,wf,eq.symm⟩

end
end TargetLevel
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
