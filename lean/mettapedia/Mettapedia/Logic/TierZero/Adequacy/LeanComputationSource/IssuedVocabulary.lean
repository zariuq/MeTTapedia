module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.GeneratedHeads
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.UniqueDeclaration
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackOrdinary
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# An issued line in the vocabulary of a mixed library

The original declaration is read at its own level parameters.
Specialization supplies the actual level vector, including under
local definitions. The dictionary of older names may itself contain
generated constants. A family or quotient header cannot be mistaken
for a direct name, even after opening its levels.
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

namespace IssuedVocabulary

noncomputable section

variable {N : Type} {U : Nat} {R : Book N U} {D : ReadbackScope.Reader N U R.names}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {root : Scope (Names N) (params U)} {Γ : List LocalDecl} {M : Places N} {P : Name → Prop}
    {ls : List VLevel} {h : T (Names N) Ω head} {n : Name} {ci : ConstInfo}
    {w : TermAt N Ω} {v : T (Names N) Ω UnseenValues.value} {key : Designator N}
    {a : N} {S : Files.Says N} {k : Nat}

/-- The extra local assumptions between the root and a use retain all
older hypotheses. No interpretation of the extra assumptions is needed
for transporting a public signature. -/
inductive Stack (root : Scope (Names N) (params U)) :
    {Δ : List (Ty H Empty)} → Scope (Names N) Δ → Facts Judged (Names N) Δ → Prop where
  | start : (∀ i, root.localAt i = none) → Stack root root (context N U)
  | push {Δ : List (Ty H Empty)} {e : Scope (Names N) Δ} {hs : Facts Judged (Names N) Δ} {next : Facts Judged (Names N) (expr :: Δ)} :
      Stack root e hs → FamilyFormation.below expr hs ⊆ next → Stack root e.push next

theorem Stack.layers (stack : Stack root env hs) : Layers root env := by
  induction stack with
  | start clear => exact .start clear
  | push _ _ ih => exact ih.push

class Preserves (D : ReadbackScope.Reader N U P) : Prop where
  stack : ∀ {Ω} {root : Scope (Names N) (params U)} {env : Scope (Names N) Ω} {hs Γ},
    D.path root env hs Γ → Stack root env hs

theorem Preserves.layers {D : ReadbackScope.Reader N U P} [Preserves D] (path : D.path root env hs Γ) :
    Layers root env := (Preserves.stack (D := D) path).layers

instance ordinary (N : Type) (U : Nat) (P : Name → Prop) : Preserves (ReadbackScope.printed N U P) where
  stack := by
    intro Ω root env hs Γ path
    change Extension root env hs Γ at path
    induction path with
    | start clear => exact .start clear
    | next _ _ ih => exact ih.push (fun _ m => List.mem_cons_of_mem _ m)
    | letE _ _ _ ih => exact ih.push (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))

instance numeric (M : Places N) (other U : Nat) (P : Name → Prop) :
    Preserves (ValueWords.reader M other U P) where
  stack := by
    intro Ω root env hs Γ path
    change ValueWords.Route M other U P root env hs Γ at path
    induction path with
    | start _ empty => exact .start empty
    | next _ _ ih | assign _ _ ih => exact ih.push (fun _ m => List.mem_cons_of_mem _ m)
    | letE _ _ _ ih | guarded _ _ ih | guardedBinder _ _ ih =>
      exact ih.push (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))

theorem maps (given : Maps U root n k key) (path : Layers root env) : Maps U env n k key := by
  induction path with
  | start => exact given
  | push _ ih => exact ih.push

theorem terminal {f : VLevel → T (Names N) Ω level} {src out : T (Names N) Ω scheme}
    (ends : Ends k src) (opened : Opens f src ls out) : Ends k out := by
  induction ls generalizing out with
  | nil => exact (show out = src from opened).symm ▸ ends
  | cons u us ih =>
    obtain ⟨_,prior,rfl⟩ := opened
    exact (ih prior).opened _

inductive Line (R : Book N U) (a : N) (S : Files.Says N) : Prop where
  | header {tag : Nat} : tag ≠ saysOperation → Ends tag S → Line R a S
  | direct {d : FamilyControls.Directory N} {c : Name} {ci : ConstInfo}
      {source : Scope (Names N) (params ci.uvars)} :
      Link R d a S c ci source → Maps U R.root c ci.uvars (.named a) →
      (∀ ls : List VLevel, ls.length = ci.uvars →
        Agrees (assignment R.root.universeAt ls ci.uvars) ls source R.root) → Line R a S

theorem Line.ordinary {d : FamilyControls.Directory N} (rootAt : R.root = FamilyControls.environment R.places d U)
    (link : Link R d a S n ci) : Line R a S := by
  refine .direct link ?_ ?_
  · rw [rootAt]
    intro ls h good size spell
    cases spell
    rw [← link.label]
    rfl
  · rw [rootAt]
    exact fun _ size => ReadbackSpecialization.ordinary R.places d U size

theorem Line.opened (line : Line R a S) (path : Layers R.root env) (ctx : R.Context env hs Γ D)
    (valid : ∀ l ∈ ls, l.WF U)
    (opened : Opens env.universeAt (inContext Ω S) ls.reverse (saying w v)) :
    ∃ c ci, Opening R env hs Γ (spine env.universeAt a ls) w v c ls ci := by
  cases line with
  | header other ends =>
    rcases (terminal (ends.rename _) opened).now with bad | bad
    · cases bad
    · exact (other (Option.some.inj bad.symm)).elim
  | direct link identifier agree =>
    exact ⟨_,_,link.opening path ctx (fun us wf size => maps identifier path wf size (.named a us))
      (agree ls) valid opened⟩

def Lines (R : Book N U) := ∀ a s, (a,s) ∈ R.old → Line R a s

theorem Lines.ordinary {d : FamilyControls.Directory N} (all : ReadbackOrdinary.Supplied R d) : Lines R := by
  intro a s there
  obtain ⟨_,_,link⟩ := all.issued a s there
  exact Line.ordinary all.vocabulary link

theorem Lines.signature [Preserves D] (all : Lines R) (path : D.path R.root env hs Γ)
    (ctx : R.Context env hs Γ D) (issued : Path R.old hs h (saying w v)) :
    ∃ c ls ci, Opening R env hs Γ h w v c ls ci := by
  obtain ⟨a,s,ls,there,valid,rfl,opened⟩ := ReadbackSpine.levels ctx.toState issued
  obtain ⟨n,ci,read⟩ := (all _ _ there).opened (Preserves.layers (D := D) path) ctx valid opened
  exact ⟨n,ls,ci,read⟩

/-- A generated constant needs one visible declaration and a public
address at every well-formed level vector of its arity. -/
structure Visible (R : Book N U) (key : Designator N) (n : Name) (ci : ConstInfo) : Prop where
  active : R.names n
  seen : R.theory.visible.lookup n = some ci
  safe : Spec.constAllowed R.safety ci
  levels : ci.type.LevelWF ci.uvars
  names : ci.type.NamesIn R.names
  publicName : Maps U R.root n ci.uvars key

inductive Generated (R : Book N U) (env : Scope (Names N) Ω) :
    T (Names N) Ω head → Prop where
  | visible {key : Designator N} {n : Name} {ci : ConstInfo} {ls : List VLevel}
      {h : T (Names N) Ω head} :
      Visible R key n ci → Spells env key ls h → (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars →
      Generated R env h

def Announced (R : Book N U) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (n : Name) (ls : List VLevel) (A : Expr) :=
  ∃ w v, Reads U R.names env w A ∧
    From (Issued R.old) ⟨Ω,hs,headSays (env.constantAt n ls) (saying w v)⟩

theorem Stack.announce (stack : Stack R.root env hs) {A : Expr}
    (rootAt : Announced R R.root (context N U) n ls A) : Announced R env hs n ls A := by
  have closed : A.ClosedN 0 := by
    obtain ⟨_,_,typed,_⟩ := rootAt
    exact (ScopedConstructors.write_iff (ConversionLibrary.width (MixedAnswers.Aligned.start stack.layers.empty)) _).mp
      (Option.isSome_iff_exists.mpr ⟨_,typed.word⟩)
  induction stack with
  | start => exact rootAt
  | push prior keep ih =>
    obtain ⟨w,v,read,yes⟩ := ih
    have lifted := Substitutive.weaken (MixedTransport.move R.old) [expr] yes
    refine ⟨under w,under v,?_,Substitutive.more (MixedTransport.move R.old) lifted (fun _ h => keep h)⟩
    simpa only [Expr.lift,closed.liftN_eq (Nat.zero_le _)] using read.lift

theorem Visible.announce (site : Visible R key n ci)
    (entries : ConversionLibrary.Entries R.places R.old R.theory U R.safety R.root)
    (stack : Stack R.root env hs) (valid : ∀ l ∈ ls, l.WF U) (size : ls.length = ci.uvars) :
    Announced R env hs n ls (ci.type.instL ls) := by
  obtain ⟨w,v,read,seen,_⟩ := entries.signatures
    ⟨site.seen,site.safe,site.levels,valid,valid,size,ReferenceConversion.reflexive _⟩
  have locals : Locals (context N U) := by
    intro j mem
    obtain ⟨x,rfl⟩ := (LevelFacts.in_file N U j).mp mem
    exact .parameter x
  exact stack.announce ⟨w,v,⟨Expr.LevelWF.instL valid _,(Expr.namesIn_instL R.names _ _).mpr site.names,read⟩,
    seen.read R.places locals (by change UnseenValues.saysJudgment < LogicRange.judgmentCount; decide +kernel)
      (by kernel_rfl)⟩

/-- Once a generated head has been located, uniqueness fixes the
answer from the public entry, including under local definitions. -/
theorem Generated.opening [Preserves D] (given : Generated R env h)
    (ordered : (R.old.map Prod.fst).Nodup)
    (entries : ConversionLibrary.Entries R.places R.old R.theory U R.safety R.root)
    (path : D.path R.root env hs Γ) (ctx : R.Context env hs Γ D)
    (actual : From (Issued R.old) ⟨Ω,hs,headSays h (saying w primitive)⟩) :
    ∃ c ls ci, Opening R env hs Γ h w primitive c ls ci := by
  cases given with
  | visible site address wf size =>
    have stack := Preserves.stack (D := D) path
    have mapped := maps site.publicName stack.layers
    obtain ⟨u,v,read,issued⟩ := site.announce entries stack wf size
    rw [mapped wf size address] at issued
    obtain ⟨rfl,rfl⟩ := UniqueDeclaration.signature R.places ordered ctx.locals actual issued
    exact ⟨_,_,_,address.opening ctx
      ⟨site.seen,site.safe,site.levels,wf,wf,size,ReferenceConversion.reflexive _⟩ site.active
      mapped (.exact read)⟩

end
end IssuedVocabulary
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
