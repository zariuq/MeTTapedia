module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IssuedVocabulary
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackQuotient
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Resolving generated signatures at their parent declaration

The seven generated forms use two kinds of parent. The family supplies
its slots, its permitted recursor types and its computation rows. The
quotient supplies the four built-in signatures and the permitted lift
domains. Both are identified by an issued line, with every supplied
level accounted for.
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

namespace MixedDirectory

noncomputable section

variable {N : Type} {U : Nat} {R : Book N U} {D : ReadbackScope.Reader N U R.names}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {Γ : List LocalDecl} {M : Places N} {P : Name → Prop}

structure Family (R : Book N U) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) (h : T (Names N) Ω head) (e : T (Names N) Ω elimination)
    (r : T (Names N) Ω recTy) (B : T (Names N) Ω block)
    (known : T (Names N) Ω head → Prop := Generated R env) : Prop where
  former : ∀ ⦃k t⦄, From (Issued R.old)
    ⟨Ω,hs,FamilyMember.lookup h (member h k) (const (.var .zero)) B t⟩ →
    known (member h k)
  data : ∀ ⦃k i t⦄, From (Issued R.old)
    ⟨Ω,hs,FamilyMember.lookup h (ctorName h k i) (const (.var .zero)) B t⟩ →
    known (ctorName h k i)
  elimination : ∀ ⦃m k x y t⦄, From (Issued R.old) ⟨Ω,hs,RecursorTarget.ask e m⟩ →
    From (Issued R.old) ⟨Ω,hs,demand h m r B (typeOfAt noSorts (member h k)) x y t⟩ →
    known (recursorAt noSorts (member h k) m)
  equation : ∀ ⦃m k i x y t⦄, From (Issued R.old) ⟨Ω,hs,RecursorTarget.ask e m⟩ →
    From (Issued R.old) ⟨Ω,hs,demand h m r B (ruleOfAt noSorts (ctorName h k i)) x y t⟩ →
    From (Issued R.old) ⟨Ω,hs,EquationPermission.ask e⟩ →
    From (Issued R.old) ⟨Ω,hs,MajorInputs.ask B k⟩ →
    ∃ df ls, ReadbackEntries.Registered R env Γ x y t df ls

structure Quotients (R : Book N U) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) (h e : T (Names N) Ω head) (u : T (Names N) Ω level)
    (ed : T (Names N) Ω QuotientAgreement.edition)
    (known : T (Names N) Ω head → Prop := Generated R env) : Prop where
  classes : ∀ ⦃m⦄, From (Issued R.old) ⟨Ω,hs,classSortAt noSorts ed u m⟩ →
    known (quotHead h)
  classOf : known (classHead h)
  lift : ∀ ⦃m⦄, From (Issued R.old) ⟨Ω,hs,sameLevel m m⟩ →
    known (liftHead h m)
  induct : known (indHead h)
  reduction : ∀ ⦃c ls m⦄, R.names c → (∀ v ∈ ls, v.WF U) → env.constantAt c ls = liftHead h m →
    ∃ p q, c = Spec.quotLiftName ∧ ls = [p,q] ∧ ReadbackQuotient.License R env Γ h p q

/-- Which source heads can be identified in a reference directory.
The strict spelling and a value reading use the same positions. -/
abbrev Vocabulary (N : Type) := ∀ {Ω : List (Ty H Empty)}, Scope (Names N) Ω → T (Names N) Ω head → Prop

def Families (R : Book N U) (D : ReadbackScope.Reader N U R.names)
    (known : Vocabulary N := fun env => Generated R env) :=
  ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ h l e r B⦄, D.path R.root env hs Γ → R.Context env hs Γ D →
    Path R.old hs h (declaration l e r B) → Family R env hs Γ h e r B (known env)

def Classes (R : Book N U) (D : ReadbackScope.Reader N U R.names)
    (known : Vocabulary N := fun env => Generated R env) :=
  ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ h e u ed⦄, D.path R.root env hs Γ → R.Context env hs Γ D →
    Path R.old hs h (quotientSchemeRaw e u ed) → Quotients R env hs Γ h e u ed (known env)

theorem Families.none (absent : Restriction ReadbackOwnerGuards.families R.old) : Families R D := by
  intro Ω env hs Γ h l e r B path ctx parent
  exact (absent.permitted ctx.locals parent.generated rfl rfl List.mem_cons_self).elim

theorem Classes.none (absent : Restriction ReadbackOwnerGuards.quotient R.old) : Classes R D := by
  intro Ω env hs Γ h e u ed path ctx parent
  exact (absent.permitted ctx.locals parent.generated rfl rfl List.mem_cons_self).elim

structure Table (R : Book N U) (D : ReadbackScope.Reader N U R.names := ReadbackScope.printed N U R.names)
    (known : Vocabulary N := fun env => Generated R env) : Prop where
  follows : Preserves D
  lines : Lines R
  families : Families R D known
  classes : Classes R D known

theorem Table.ordinary {d : FamilyControls.Directory N} (supply : ReadbackOrdinary.Supplied R d) :
    Table R :=
  ⟨inferInstance,.ordinary supply,
    .none (supply.plain.excludes (by decide +kernel) (by decide +kernel)),
    .none (supply.plain.excludes (by decide +kernel) (by decide +kernel))⟩

variable {known : Vocabulary N}

theorem Table.locate (table : Table R D known)
    {h : T (Names N) Ω head} {w : TermAt N Ω} {v : T (Names N) Ω UnseenValues.value}
    (path : D.path R.root env hs Γ) (ctx : R.Context env hs Γ D)
    (seen : From (Issued R.old) ⟨Ω,hs,headSays h (saying w v)⟩) :
    (∃ n ls ci, Opening R env hs Γ h w v n ls ci) ∨ (v = primitive ∧ known env h) := by
  let _ := table.follows
  cases DeclarationOrigins.classified ctx.locals seen with
  | direct p => exact .inl (table.lines.signature path ctx p)
  | former p lookup => exact .inr ⟨rfl,(table.families path ctx p).former lookup⟩
  | constructorAt p lookup => exact .inr ⟨rfl,(table.families path ctx p).data lookup⟩
  | eliminator p mode ask => exact .inr ⟨rfl,(table.families path ctx p).elimination mode ask⟩
  | classes p sort => exact .inr ⟨rfl,(table.classes path ctx p).classes sort⟩
  | classOf p => exact .inr ⟨rfl,(table.classes path ctx p).classOf⟩
  | lift p levels => exact .inr ⟨rfl,(table.classes path ctx p).lift levels⟩
  | induct p => exact .inr ⟨rfl,(table.classes path ctx p).induct⟩

theorem Table.entries (table : Table R D) (ordered : (R.old.map Prod.fst).Nodup)
    (entries : ConversionLibrary.Entries R.places R.old R.theory U R.safety R.root) :
    ReadbackEntries.Directory R D := by
  let _ := table.follows
  intro Ω env hs Γ h w v path ctx seen
  rcases table.locate path ctx seen with direct | ⟨rfl,given⟩
  · exact direct
  · exact given.opening ordered entries path ctx seen

theorem Families.rows (all : Families R D known) : ReadbackEntries.Rows R D := by
  intro Ω env hs Γ h k i l m e r B x y t path ctx line mode ask permission major
  have parent := DeclarationOrigins.parent ctx.locals line (by nofun)
  exact (all path ctx parent).equation mode ask permission major

theorem Classes.reductions (all : Classes R D known) : ReadbackQuotient.Directory R D := by
  intro Ω env hs Γ h e l m ed c ls path ctx line active valid key
  have parent := DeclarationOrigins.parent ctx.locals line (by nofun)
  exact (all path ctx parent).reduction active valid key

/-- Resolving a declaration and reading its comparison partner are
separate operations. A declared head has an exact type at its original
level assignment. Its partner can use an omitted, fixed level. -/
structure Catalog (R : Book N U) (D : ReadbackScope.Reader N U R.names) : Prop where
  follows : Preserves D
  heads : ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ h w v⦄,
    D.path R.root env hs Γ → R.Context env hs Γ D →
    From (Issued R.old) ⟨Ω,hs,headSays h (saying w v)⟩ →
    ∃ n ls ci, Entry R.theory U R.safety n ls ls ci ∧ R.names n ∧ env.constantAt n ls = h
  interpret : ReadbackEntries.Interpret R D
  rows : ReadbackEntries.Rows R D
  reductions : ReadbackQuotient.Directory R D

theorem Table.catalog (table : Table R D) (ordered : (R.old.map Prod.fst).Nodup)
    (entries : ConversionLibrary.Entries R.places R.old R.theory U R.safety R.root) :
    Catalog R D where
  follows := table.follows
  heads := by
    intro Ω env hs Γ h w v path ctx seen
    obtain ⟨_,_,_,opening⟩ := table.entries ordered entries path ctx seen
    exact ⟨_,_,_,opening.entry,opening.active,opening.identity⟩
  interpret := (table.entries ordered entries).interpret
  rows := table.families.rows
  reductions := table.classes.reductions

end
end MixedDirectory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
