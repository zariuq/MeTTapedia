module

public import Mettapedia.GSLT.Compilation.ProductiveCommitStreams
public import Mettapedia.GSLT.Compilation.TemporalPrefixVerdicts

/-! # Temporal observations of the installed Transform program

A finite closed object region suffices to answer a future-LTL question
on the program's infinite commit streams. The physical states may still
grow without bound. All tests, including next, read the initial object
and subsequent committed destinations.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.CommittedTemporalQueries

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Uniform.DemandTransformation
open Mettapedia.Logic.FutureLTL
open Mettapedia.Logic.Relation.GeneralizedBuchi (Fits)
open ProductiveCommitStreams (PhysicalWord ObjectWord)
open TemporalPrefixVerdicts (mayAfter regionRows)

variable {P O : Type} [DecidableEq O] [DecidableEq P]
variable {S : GSLT} [DecidableEq S.Term] {R : Relations} {p : List Clause} {moves : List Nat}

def Compatible (R : Relations) (p : List Clause) (moves : List Nat) (physical : SState O)
    (initial : Expr) (tests : List (Expr → Bool)) (word : Nat → Expr) : Prop :=
  PhysicalWord R p moves physical initial word ∧ Fits tests word

/-- One query over the finite region. The region need only cover the
moves originating in it. The outside of the object system can be infinite. -/
def check (D : Finset S.Term) (rows : S.Term → Finset S.Term) (s : D) (encode : S.Term → Expr)
    (read : Expr → P → Bool) (tests : List (Expr → Bool)) (f : Formula P) : Bool :=
  mayAfter (regionRows D rows) {s} (fun x => read (encode x.val))
    ((tests.map fun c x => c (encode x)).map fun c x => c x.val) f

theorem check_iff (D : Finset S.Term) (rows : S.Term → Finset S.Term)
    (closed : ∀ x ∈ D, rows x ⊆ D) (covers : ∀ x ∈ D, ∀ y, y ∈ rows x ↔ S.Step x y)
    (s : D) (encode : S.Term → Expr) (physical : SState O)
    (words : ∀ w, PhysicalWord R p moves physical (encode s.val) w ↔ ObjectWord S.Step encode s.val w)
    (read : Expr → P → Bool) (tests : List (Expr → Bool)) (f : Formula P) :
    check D rows s encode read tests f = true ↔
      ∃ w, Compatible R p moves physical (encode s.val) tests w ∧ Holds read w f 0 := by
  unfold check
  rw [TemporalPrefixVerdicts.region_may (S := S) D rows closed covers s (fun x => read (encode x))
    (tests.map fun c x => c (encode x)) f]
  constructor
  · rintro ⟨path,⟨start,edges,fits⟩,yes⟩
    refine ⟨fun t => encode (path t),⟨(words _).mpr ⟨path,start,edges,fun _ => rfl⟩,
      (TemporalPrefixVerdicts.fits_map ..).mp fits⟩,(TemporalPrefixVerdicts.holds_map ..).mp yes⟩
  · rintro ⟨w,⟨stream,fits⟩,yes⟩
    obtain ⟨path,start,edges,labels⟩ := (words w).mp stream
    obtain rfl : (fun n => encode (path n)) = w := funext labels
    exact ⟨path,⟨start,edges,(TemporalPrefixVerdicts.fits_map ..).mpr fits⟩,
      (TemporalPrefixVerdicts.holds_map ..).mpr yes⟩

def verdict (D : Finset S.Term) (rows : S.Term → Finset S.Term) (s : D) (encode : S.Term → Expr)
    (read : Expr → P → Bool) (tests : List (Expr → Bool)) (f : Formula P) :=
  PrefixVerdicts.fromPossibilities (check D rows s encode read tests f) (check D rows s encode read tests (.neg f))

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open CompiledMoveObservations.Language (row objectSystem)
open Mettapedia.GSLT.Compilation.Uniform

local instance (env : RelationEnv) (canonical : LanguageDef.Source) (bound : List TypeExpr) (type : TypeExpr) :
    DecidableEq (objectSystem env canonical bound type).Term :=
  inferInstanceAs (DecidableEq (ObjectTerm canonical bound type))

/-- All four answers, including an inconsistent prefix, for the ordinary
compiler output. A productive infinite continuation must exist for a
definitive yes or no. -/
theorem compiled {env : RelationEnv} {authored canonical : LanguageDef.Source} {type : TypeExpr} {supply : List String}
    (verified : CompiledGSLT.RunsAsSortedGSLT env authored canonical type supply) :
    ∃ program, EquationRules.clausesOf canonical supply = .ok program ∧
      EquationRules.compile authored supply = .ok (runRules program EquationRules.moves) ∧
      ∀ (bound : List TypeExpr), bound ∈ collectionFreeContexts FreeTypeContext.empty →
      ∀ (D : Finset (ObjectTerm canonical bound type)) (rows : ObjectTerm canonical bound type → Finset (ObjectTerm canonical bound type)),
        (∀ x ∈ D, rows x ⊆ D) → (∀ x ∈ D, ∀ y, y ∈ rows x ↔ TypedEquations.ObjectMove env canonical bound type x y) →
        ∀ (s : D) (O : Type) [DecidableEq O] [Infinite O] (physical : SState O),
        ReadsBag physical {current (row canonical bound type s.val)} →
        ∀ (read : Expr → P → Bool) (tests : List (Expr → Bool)) (f : Formula P),
        verdict (S := objectSystem env canonical bound type) D rows s (row canonical bound type) read tests f =
          PrefixVerdicts.verdict (Compatible (DemandRules.premiseRelations env canonical) program EquationRules.moves
            physical (row canonical bound type s.val)) (fun w => Holds read w f 0) tests := by
  obtain ⟨p,clauses,output,stream⟩ := ProductiveCommitStreams.compiled verified
  refine ⟨p,clauses,output,?_⟩
  intro bound legal D rows closed covers s O dec inf physical repr read tests f
  have correspondence := stream bound legal s.val O physical repr
  exact PrefixVerdicts.fromPossibilities_exact _ _ _ _ _
    (check_iff (S := objectSystem env canonical bound type) D rows closed covers s _ physical correspondence read tests f)
    (check_iff (S := objectSystem env canonical bound type) D rows closed covers s _ physical correspondence read tests (.neg f))

end Mettapedia.GSLT.Compilation.CommittedTemporalQueries
