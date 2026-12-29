module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadComparison
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackSpecialization
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a generated name at all its equivalent universe arguments

A designator records where the name occurs in the parent declaration.
A recursor level can precede the block levels, or follow them as in a
quotient lift. The head comparison rules recover the level vector on
the right from the one on the left.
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

namespace GeneratedHeads

noncomputable section

inductive Designator (N : Type) where
  | named (a : N)
  | family (base : Designator N) (ordinal : Nat)
  | ctor (base : Designator N) (ordinal : Nat)
  | leading (base : Designator N)
  | trailing (base : Designator N)
  | inductionAt (base : Designator N)

variable {N : Type} {Ω : List (Ty H Empty)}

inductive Spells (env : Scope (Names N) Ω) :
    Designator N → List VLevel → T (Names N) Ω head → Prop where
  | named (a : N) (ls : List VLevel) : Spells env (.named a) ls (spine env.universeAt a ls)
  | family {key ls h} (i : Nat) : Spells env key ls h →
      Spells env (.family key i) ls (member h (position i))
  | ctor {key ls h} (i : Nat) : Spells env key ls h →
      Spells env (.ctor key i) ls (constructorOf h (position i))
  | leading {key ls h} (u : VLevel) : Spells env key ls h →
      Spells env (.leading key) (u :: ls) (recursor h (env.universeAt u))
  | trailing {key ls h} (u : VLevel) : Spells env key ls h →
      Spells env (.trailing key) (ls ++ [u]) (recursor h (env.universeAt u))
  | inductionAt {key ls h} : Spells env key ls h →
      Spells env (.inductionAt key) ls (induction h)

variable {U : Nat} {R : Book N U} {D : ReadbackScope.Reader N U R.names}
    {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω} {Γ : List LocalDecl}
    {h k : T (Names N) Ω head} {ls ms : List VLevel} {key : Designator N}
    {n : Name} {ci : ConstInfo} {w : TermAt N Ω}

theorem shifted_member (h : T (Names N) Ω head) (i : Nat) :
    under (member h (position i)) = member (under h) (position i) :=
  congrArg (member (under h)) (FamilyIndices.position (fun _ x => .succ x) i)

theorem shifted_ctor (h : T (Names N) Ω head) (i : Nat) :
    under (constructorOf h (position i)) = constructorOf (under h) (position i) :=
  congrArg (constructorOf (under h)) (FamilyIndices.position (fun _ x => .succ x) i)

theorem Spells.push (ok : Spells env key ls h) : Spells env.push key ls (under h) := by
  induction ok with
  | named a ls =>
    unfold spine
    rw [ReadbackSpecialization.under_head]
    exact .named a ls
  | family i _ ih => rw [shifted_member]; exact .family i ih
  | ctor i _ ih => rw [shifted_ctor]; exact .ctor i ih
  | leading u _ ih => exact .leading u ih
  | trailing u _ ih => exact .trailing u ih
  | inductionAt _ ih => exact .inductionAt ih

theorem Spells.pull {g : T (Names N) (expr :: Ω) head} (ok : Spells env.push key ls g) :
    ∃ h, Spells env key ls h ∧ under h = g := by
  induction ok with
  | named a ls => exact ⟨_,.named a ls,ReadbackSpecialization.under_head _ _ _⟩
  | family i _ ih =>
    obtain ⟨h,word,rfl⟩ := ih
    exact ⟨_,.family i word,shifted_member h i⟩
  | ctor i _ ih =>
    obtain ⟨h,word,rfl⟩ := ih
    exact ⟨_,.ctor i word,shifted_ctor h i⟩
  | leading u _ ih =>
    obtain ⟨_,word,rfl⟩ := ih
    exact ⟨_,.leading u word,rfl⟩
  | trailing u _ ih =>
    obtain ⟨_,word,rfl⟩ := ih
    exact ⟨_,.trailing u word,rfl⟩
  | inductionAt _ ih =>
    obtain ⟨_,word,rfl⟩ := ih
    exact ⟨_,.inductionAt word,rfl⟩

theorem alternate (ctx : R.Context env hs Γ D) {u : VLevel} {m : T (Names N) Ω level}
    (valid : u.WF U) (same : From (Issued R.old) ⟨Ω,hs,sameLevel (env.universeAt u) m⟩) :
    ∃ v, v.WF U ∧ u ≈ v ∧ m = env.universeAt v := by
  obtain ⟨p,v,wf,ok,left,right,eq⟩ := ctx.scale.compare ctx.locals same
  obtain rfl := ctx.distinct.level _ _ valid wf left
  exact ⟨_,ok,eq,right⟩

theorem Spells.related (written : Spells env key ls h) (ctx : R.Context env hs Γ D)
    (valid : ∀ l ∈ ls, l.WF U) (same : Related R.old hs h k) :
    ∃ ms : List VLevel, (∀ l ∈ ms, l.WF U) ∧ List.Forall₂ (· ≈ ·) ls ms ∧ Spells env key ms k := by
  induction written generalizing k with
  | named a ls =>
    obtain ⟨ms,good,relative,rfl⟩ := ReadbackSpine.agreement ctx.toState valid same.compare
    exact ⟨_,good,relative,.named a ms⟩
  | family i _ ih =>
    cases same with
    | former prior =>
      obtain ⟨_,good,relative,term⟩ := ih valid prior
      exact ⟨_,good,relative,.family i term⟩
  | ctor i _ ih =>
    cases same with
    | data prior =>
      obtain ⟨_,good,relative,term⟩ := ih valid prior
      exact ⟨_,good,relative,.ctor i term⟩
  | inductionAt _ ih =>
    cases same with
    | inductionAt prior =>
      obtain ⟨_,good,relative,term⟩ := ih valid prior
      exact ⟨_,good,relative,.inductionAt term⟩
  | leading u _ ih =>
    cases same with
    | eliminate prior levels =>
      obtain ⟨wf,rest⟩ := List.forall_mem_cons.mp valid
      obtain ⟨v,ok,eq,rfl⟩ := alternate ctx wf levels
      obtain ⟨ys,good,relative,term⟩ := ih rest prior
      exact ⟨v::ys,List.forall_mem_cons.mpr ⟨ok,good⟩,.cons eq relative,.leading v term⟩
  | trailing u _ ih =>
    cases same with
    | eliminate prior levels =>
      obtain ⟨rest,wf⟩ := List.forall_mem_append.mp valid
      obtain ⟨v,ok,eq,rfl⟩ := alternate ctx (List.forall_mem_singleton.mp wf) levels
      obtain ⟨ys,good,relative,term⟩ := ih rest prior
      exact ⟨ys ++ [v],List.forall_mem_append.mpr ⟨good,List.forall_mem_singleton.mpr ok⟩,
        List.rel_append relative (.cons eq .nil),.trailing v term⟩

/-- The directory is consulted at the name and arity of an actual
entry. It need not assign a meaning to the name at any other arity. -/
def Maps (U : Nat) (env : Scope (Names N) Ω) (n : Name) (arity : Nat) (key : Designator N) :=
  ∀ ⦃ls : List VLevel⦄ ⦃h⦄, (∀ l ∈ ls, l.WF U) → ls.length = arity →
    Spells env key ls h → env.constantAt n ls = h

theorem Maps.push {arity : Nat} (maps : Maps U env n arity key) : Maps U env.push n arity key := by
  intro ls h levels size word
  obtain ⟨_,prior,rfl⟩ := word.pull
  exact congrArg under (maps levels size prior)

theorem Spells.opening (written : Spells env key ls h) (ctx : R.Context env hs Γ D)
    (entry : Entry R.theory U R.safety n ls ls ci) (active : R.names n)
    (maps : Maps U env n ci.uvars key) (typeOf : Display R env Γ w (ci.type.instL ls)) :
    Opening R env hs Γ h w primitive n ls ci := by
  refine ⟨entry,active,maps entry.left entry.arity written,typeOf,?_,?_⟩
  · intro k same
    obtain ⟨ms,wf,eq,word⟩ := written.related ctx entry.left (HeadComparison.related ctx.locals same)
    exact ⟨ms,wf,eq,maps wf (eq.length_eq.symm.trans entry.arity) word⟩
  · intro _ bad
    cases bad

end
end GeneratedHeads
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
