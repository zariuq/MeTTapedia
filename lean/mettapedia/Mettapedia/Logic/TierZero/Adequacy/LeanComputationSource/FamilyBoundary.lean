module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NestedWidth
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NamedContainer
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Admission at a nested family boundary

The parameter and former hypotheses specify local names. They cannot
change which declaration is copied or the number of binders it needs.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace FamilyBoundary

open Elimination (block)
open FormationSpine (Header wrap enter)
open Files (Names Issued)
open HeadLevels (instanceAt localContext origin)
open HeadInstantiation (Opens inContext)
open NamedContainer (TermAt family)
open InductiveAdmission (declaration firstAt)
open NestedWidth (Layers)
open Mettapedia.Languages.Lean

section Assumptions
variable {K : Frame (Constructor.signature Terms Empty)}
  {Γ Δ : List (Ty H Empty)} {hs : Facts Judged K Γ}

/-- The only new local facts in the parameter and family telescope. -/
def Binder (a : J K Γ) : Prop :=
  a.head.index = .inl (judgment% "lookup") ∨ a.head.index = .inl (judgment% "among")

theorem inside (ok : ∀ a ∈ hs, Binder a) (t : T K Γ expr) :
    ∀ a ∈ Elimination.inside hs t, Binder a := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact .inl rfl
  obtain ⟨prior,live,rfl⟩ := List.mem_map.mp rest
  exact ok prior live

theorem under_header (h : Header K Γ Δ) (ok : ∀ a ∈ hs, Binder a) :
    ∀ a ∈ enter h hs, Binder a := by
  induction h with
  | stop => exact ok
  | parameter a _ ih => exact ih (inside ok a)
  | former a _ ih =>
    apply ih
    intro b mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact .inr rfl
    exact inside ok a b rest

theorem Binder.separate {a : J K Γ} (h : Binder a) :
    NamedContainer.Local a ∧ RestoredGroups.Clear a := by
  rcases a with ⟨⟨idx,σ⟩,args⟩
  rcases h with one | two
  · change idx = _ at one
    subst idx
    exact ⟨⟨by nofun,by nofun,by nofun,by nofun,by nofun,by nofun,rfl⟩,by constructor <;> nofun⟩
  · change idx = _ at two
    subst idx
    exact ⟨⟨by nofun,by nofun,by nofun,by nofun,by nofun,by nofun,rfl⟩,by constructor <;> nofun⟩

end Assumptions

variable {N : Type} (M : Places N) (I : GuardedPremises.Interpretation (Names N))
  (Δ : List (Ty H Empty)) {U : Nat}
  {lib : List (N × Files.Says N)} {name : N} {ls : List VLevel}
  {hs : Facts LogicRange.Judged (Names N) (LevelAgreement.context Δ U)}

theorem protected_facts (localFacts : ∀ a ∈ hs, Binder a) :
    ∀ a ∈ localContext M Δ hs, RestoredGroups.Clear a := by
  intro a mem
  rcases List.mem_append.mp mem with source | here
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp source
    constructor <;> nofun
  exact (localFacts a here).separate.2


open BlockFormation (formed)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos)
open FieldIndices (Scope)

variable {revision : Revision} {imp : Bool} {policy : Recursors.Policy}
  {l n : TermAt N Δ U level} {e : TermAt N Δ U elimination}
  {r : TermAt N Δ U recTy} {S : Files.Says N}
  {K : List (Ty H Empty)} {d : InductDecl}
  {env : Scope (Names N) (LevelAgreement.context Δ U)}
  {h : Header (Names N) (LevelAgreement.context Δ U) K}
  {tail : T (Names N) K block} {p m : Nat}
  {k : TermAt N Δ U pos} {args : List (TermAt N Δ U expr)} {type : TermAt N Δ U expr}
  {body : T (Names N) (expr :: LevelAgreement.context Δ U) block}
  (ordered : (lib.map (·.1)).Nodup) (wf : ∀ u ∈ ls, u.WF U) (prior : (name,S) ∈ lib)
  (opened : Opens (origin M Δ U) (inContext (LevelAgreement.context Δ U) S) ls.reverse
    (declaration n (RecursorTarget.describe revision imp policy) r (wrap h tail)))
  (rendered : PublicHeader.render env d = some ⟨_,h⟩)
  (pending : Layers (Names N) tail p)
  (further : Layers (Names N) body m)

include ordered wf prior opened rendered pending further I

/-- All four constraints follow from formation, without assumptions
about how a copy was found or which eliminator the new family has. -/
theorem constraints (locals : ∀ a ∈ hs, Binder a)
    (admitted : From (Issued lib) ⟨_,localContext M Δ hs,formed l e
      (family Δ (instanceAt M Δ U name ls) k args type body)⟩) :
    k = firstAt noSorts ∧ policy.k = false ∧ args.length = d.nparams ∧ d.norig ≤ m + 1 := by
  obtain ⟨first,plain,_,consumed,copying⟩ :=
    (NamedContainer.formed_iff M I Δ ordered (fun a h => (locals a h).separate.1)
      wf prior opened k args type body).mp admitted
  have count : Layers (Names N) (family Δ (instanceAt M Δ U name ls) k args type body) (m+1) :=
    .step _ _ further
  obtain ⟨arity,bound,_⟩ := NestedWidth.copied_arity RestoredGroups.issued
    (protected_facts M Δ locals) rendered pending consumed copying count count
  exact ⟨first,plain,arity,bound⟩

end FamilyBoundary
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
