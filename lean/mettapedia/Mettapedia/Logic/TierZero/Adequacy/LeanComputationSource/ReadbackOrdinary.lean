module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackSpecialization
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A declaration by declaration criterion for ordinary signatures

The printed line gives the type and, precisely when unfolding is
available, the body at the declaration's own universe parameters.
A specialization at the caller's levels is derived from these data.
Neither direction assumes a conversion involving the new constant.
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

open ReadbackOrigins (Restriction header)

open ReadbackOrigins (Accounted Lifted Path Ends)
open ReadbackGuards (Without Avoids)
open ReadbackOwnerGuards (Requires primitive)

open HeadLevels (fromOutside spine)
open HeadInstantiation (Opens)
open ReadbackCapabilities (Plain)
open LevelTransport (publish)

open LevelTransport (assignment)
open RecursorSubstitution (Map apply under_apply)
open ScopeSubstitution (Carries)
open FamilyControls (Directory environment)

open Spec (ConstInfo)
open ReadbackEntries (Opening)
open IndependentWitnesses (Entry)
open UnseenValues (Unseen defined)

namespace ReadbackOrdinary

noncomputable section

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {M : Places N} {P : Name → Prop} {Γ : List LocalDecl}
    {env : Scope (Names N) Ω} {h : T (Names N) Ω head} {a : N} {ls ms : List VLevel}
    {R : Book N U} {d : Directory N} {S : Files.Says N} {c : Name} {ci : ConstInfo}
    {w : TermAt N Ω} {v : T (Names N) Ω UnseenValues.value}

inductive Content (P : Name → Prop) (ci : ConstInfo) (source : Scope (Names N) (params ci.uvars)) :
    T (Names N) (params ci.uvars) UnseenValues.value → Prop where
  | sealed {val} : ci.deltaValue? = none → Unseen val → Content P ci source val
  | transparent {x b} : ci.deltaValue? = some x → x.LevelWF ci.uvars → x.NamesIn P →
      source.write x = some b → Content P ci source (defined b)

/-- A signature appears once at its exported telescope. The public
lookup, safety mask and type are checked in the visible view. -/
structure Link (R : Book N U) (d : Directory N) (a : N) (S : Files.Says N)
    (c : Name) (ci : ConstInfo)
    (source : Scope (Names N) (params ci.uvars) := environment R.places d ci.uvars) : Prop where
  label : d.names c = a
  active : R.names c
  seen : R.theory.visible.lookup c = some ci
  permitted : Spec.constAllowed R.safety ci
  scope : ci.type.LevelWF ci.uvars
  names : ci.type.NamesIn R.names
  printed : ∃ t v, S = publish (n := ci.uvars) (saying t v) ∧
    source.write ci.type = some t ∧ Content R.names ci source v

open ReadbackSpecialization (Layers Agrees)

variable {root : Scope (Names N) (params U)}
    {source : Scope (Names N) (params ci.uvars)} {D : ReadbackScope.Reader N U R.names}

theorem Content.exposed {V : T (Names N) (params ci.uvars) UnseenValues.value}
    (stored : Content P ci source V) (path : Layers root env)
    (agree : Agrees (assignment root.universeAt ls ci.uvars) ls source root) (wf : ∀ l ∈ ls, l.WF U) (b : TermAt N Ω)
    (revealed : apply (assignment env.universeAt ls ci.uvars) V = defined b) :
    ∃ x, ci.deltaValue? = some x ∧ x.LevelWF ci.uvars ∧ Reads U P env b (x.instL ls) := by
  cases stored with
  | sealed _ hidden =>
    have no : Unseen (defined b) := revealed ▸
      (show Unseen (apply (assignment env.universeAt ls ci.uvars) _) from hidden.moved _)
    cases no
  | transparent found valid active word =>
    cases revealed
    exact ⟨_,found,valid,agree.specialize path word active wf⟩

theorem Link.depth (ok : Link R d a S c ci source) : ReadbackSpine.Depth saysOperation ci.uvars S := by
  obtain ⟨t,v,rfl,_⟩ := ok.printed
  exact ReadbackSpine.published _ _

theorem Link.opening (link : Link R d a S c ci source)
    (path : Layers root env) (ctx : R.Context env hs Γ D)
    (mapped : ∀ us : List VLevel, (∀ l ∈ us, l.WF U) → us.length = ci.uvars →
      env.constantAt c us = spine env.universeAt a us)
    (agrees : ls.length = ci.uvars → Agrees (assignment root.universeAt ls ci.uvars) ls source root)
    (valid : ∀ l ∈ ls, l.WF U)
    (opened : Opens env.universeAt (inContext Ω S) ls.reverse (saying w v)) :
    Opening R env hs Γ (spine env.universeAt a ls) w v c ls ci := by
  have count : ls.length = ci.uvars :=
    List.length_reverse.symm.trans ((link.depth.move _).finished opened (by change some saysOperation ≠ some levelsOperation; decide +kernel)).1
  obtain ⟨t,V,rfl,word,content⟩ := link.printed
  have eq := opened.functional (LevelTransport.applied _ ls count _)
  let σ := assignment env.universeAt ls ci.uvars
  change saying w v = saying (apply σ t) (apply σ V) at eq
  cases eq
  refine ⟨⟨link.seen,link.permitted,link.scope,valid,valid,count,ReferenceConversion.reflexive _⟩,
    link.active,mapped ls valid count,.exact ((agrees count).specialize path word link.names valid),?_,?_⟩
  · intro k same
    obtain ⟨ms,good,relative,atK⟩ := ReadbackSpine.agreement ctx.toState valid same
    exact ⟨ms,good,relative,(mapped ms good (relative.length_eq.symm.trans count)).trans atK⟩
  · intro b same
    exact content.exposed path (agrees count) valid b same

theorem Link.resolution (link : Link R d a S c ci)
    (path : Extension (environment R.places d U) env hs Γ)
    (ctx : R.Context env hs Γ)
    (valid : ∀ l ∈ ls, l.WF U)
    (opened : Opens env.universeAt (inContext Ω S) ls.reverse (saying w v)) :
    Opening R env hs Γ (spine env.universeAt a ls) w v c ls ci :=
  link.opening (.ordinary path) ctx
    (fun us _ _ => by rw [ReadbackSpecialization.names path,link.label])
    (ReadbackSpecialization.ordinary R.places d U) valid opened

structure Supplied (R : Book N U) (d : Directory N) : Prop where
  vocabulary : R.root = environment R.places d U
  contexts : R.rule = .scoped
  issued : ∀ a S, (a,S) ∈ R.old → ∃ c ci, Link R d a S c ci

theorem Supplied.plain (all : Supplied R d) : Plain R.old := by
  intro a S hit
  obtain ⟨_,_,stored⟩ := all.issued a S hit
  exact stored.depth.ends

theorem Supplied.directory (all : Supplied R d) : ReadbackEntries.Directory R := by
  intro Ω env hs Γ h w v path ctx seen
  obtain ⟨a,S,ls,present,valid,rfl,opened⟩ := ReadbackSpine.opening ctx.toState all.plain seen
  obtain ⟨c,ci,link⟩ := all.issued a S present
  rw [all.vocabulary] at path
  exact ⟨c,ls,ci,link.resolution path ctx valid opened⟩

theorem Supplied.steps (all : Supplied R d) (C : GuardedPremises.Interpretation (Names N)) :
    R.Steps C CoreReadback.primitives :=
  all.plain.steps R C all.directory

/-- This direction requires no completeness or order assumption on
the issued library. The visible theory may contain further material. -/
theorem Supplied.sound (all : Supplied R d) (path : Extension R.root env hs Γ)
    (ctx : R.Context env hs Γ) {x y : TermAt N Ω}
    (seen : From (Issued R.old) ⟨Ω,hs,convert x y w⟩) :
    ReadbackTerms.Pair U R.names R.theory R.safety env Γ x y w := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact R.recover C (all.steps C) path ctx seen

end
end ReadbackOrdinary
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
