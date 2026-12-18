module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawReplay
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawModels
public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionReplay

/-!
# Source semantics for closed operational premises
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar.Proofs (Assembly)
open AuthoredCompilation (Family)
open LbnfDecode (Decode)
open Judgments (Declaration Inference Call Blocks)

namespace Patterns

open Judgments.Meaning (Model)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open Engine (RelationEnv)
open ReferenceStep (Witness equivalentSetoid)
open OpenTypingSearch (Test)
open scoped Mettapedia.OSLF.MeTTaIL.PatternEnumeration

instance (g : Guards) : DecidableEq (model g).Val := inferInstanceAs (DecidableEq Pattern)

namespace Closed

variable (p : Program) (env : RelationEnv)

def query (A B : TypeExpr) : ContextualReduction.Judgment := ⟨fun _ => none,[],A,B⟩

/-- Only steps of this application, including all their typed premise
calls and collection visits, can discharge a reduction premise. -/
def Motion (A B : TypeExpr) (x y : Pattern) :=
  ∃ (w : Witness) (offers : List p.input.family.Offer) (level : Nat),
    (w,y,offers) ∈ p.input.family.search env (query A B) x level

theorem motion_iff (A B : TypeExpr) (x y : Pattern) :
    Motion p env A B x y ↔
      ∃ (w : Witness) (vs : List p.input.family.sites.Site),
        TypedFirings.Fires (TypedFirings.compile env p.input.family.sites)
          (TypedFirings.typing p.input.family.signature (fun _ => none)) [] A B x w y vs := by
  constructor
  · rintro ⟨w,offers,seen⟩
    obtain ⟨vs,ran,_⟩ := (Family.search_iff ..).mp seen
    exact ⟨w,vs,ran⟩
  · rintro ⟨w,vs,ran⟩
    exact ⟨w,_,(Family.search_iff _ env (query A B) x w y _).mpr ⟨vs,ran,rfl⟩⟩

def movement (A B : TypeExpr) (x y : Pattern) : Test (Motion p env A B x y) where
  run n := (List.range (n+1)).any fun k =>
    (p.input.family.search env (query A B) x k).any (·.2.1 == y)
  sound n h := by
    obtain ⟨k,_,hit⟩ := List.any_eq_true.mp h
    obtain ⟨⟨w,z,offers⟩,seen,eq⟩ := List.any_eq_true.mp hit
    change z == y at eq
    cases beq_iff_eq.mp eq
    exact ⟨w,offers,k,seen⟩
  complete h := by
    obtain ⟨w,offers,k,seen⟩ := h
    exact ⟨k,fun n le => List.any_eq_true.mpr ⟨k,List.mem_range.mpr (by omega),
      List.any_eq_true.mpr ⟨(w,y,offers),seen,beq_iff_eq.mpr rfl⟩⟩⟩

/-- Structural conversion sees precisely the residual equation list.
In particular it cannot invoke a promoted equation from the original
presentation, even below an object constructor. -/
def Structural (A B : TypeExpr) (x y : Pattern) :=
  A = B ∧ HasType (language p.rows) (fun _ => none) [] x A ∧
    HasType (language p.rows) (fun _ => none) [] y B ∧
    (equivalentSetoid env (language p.rows)).r x y

def structuralTest (A B : TypeExpr) (x y : Pattern) : Test (Structural p env A B x y) :=
  let check := OpenTypingSearch.typed (language p.rows) (fun _ => none) []
  (Test.exactTest (A = B)).both ((check x A).both ((check y B).both
    (TypedConversion.conditional env (language p.rows) [x,y] x y)))

/-- Closed terms permit movement in any outer scope. Open judgment
calls and hypothetical premises still use the full renaming model. -/
def guards : Guards where
  holds r A B x y := x.isWellScopedAt 0 ∧ y.isWellScopedAt 0 ∧
    match r with
    | .step => Motion p env A B x y
    | .equation => Structural p env A B x y
  stable := by
    intro r A B v w f ok
    rw [closed ok.1 f,closed ok.2.1 f]
    exact ok

abbrev semantics := model (guards p env)

def relation (r : Judgments.Relation) (A B : TypeExpr) (x y : Pattern) :
    Test ((semantics p env).holds r A B x y) := by
  refine (Test.exactTest (x.isWellScopedAt 0 = true)).both
    ((Test.exactTest (y.isWellScopedAt 0 = true)).both ?_)
  cases r with
  | step => exact movement p env A B x y
  | equation => exact structuralTest p env A B x y

/-- A reverse list of all intermediate states and their sorts.
A final reflexive comparison checks the initial state. -/
def chain (A : TypeExpr) (x : Pattern) :
    List (TypeExpr × Pattern) → TypeExpr → Pattern → Prop
  | [],B,y => A = B ∧ x = y
  | (C,v) :: vs,B,y => chain A x vs C v ∧ (semantics p env).holds .step C B v y

theorem chain_iff (A B : TypeExpr) (x y : Pattern) :
    (∃ vs, chain p env A x vs B y) ↔ (semantics p env).Path A B x y := by
  constructor
  · rintro ⟨vs,h⟩
    induction vs generalizing B y with
    | nil =>
      obtain ⟨rfl,rfl⟩ := h
      exact .refl _
    | cons v vs ih =>
      obtain ⟨prior,last⟩ := h
      exact .tail (ih _ _ prior) last
  · intro h
    refine Model.Path.rec
      (motive := fun B x y _ => ∃ vs, chain p env A x vs B y) ?_ ?_ h
    · exact fun _ => ⟨[],rfl,rfl⟩
    · intro B C u v w path step ih
      obtain ⟨vs,prior⟩ := ih
      exact ⟨(B,v) :: vs,prior,step⟩

def chainTest (A : TypeExpr) (x : Pattern) :
    ∀ vs B y, Test (chain p env A x vs B y)
  | [],B,y => Test.exactTest (A = B ∧ x = y)
  | (C,v) :: vs,B,y => (chainTest A x vs C v).both (relation p env .step C B v y)

def tests : InferenceSearch.Tests (semantics p env) := by
  intro c A B x y depth
  cases c with
  | holds r => exact relation p env r A B x y
  | path =>
    exact (Test.guess (α := List (TypeExpr × Pattern))
      (fun vs => chainTest p env A x vs B y)).via (chain_iff p env A B x y)
  | apart => rw [InferenceSearch.apart_iff]; exact Test.exactTest _

abbrev replay := Replay.verify (tests p env) p.declarations p.inferences

theorem replay_iff (q : InferenceSearch.Goal (semantics p env) p.declarations) :
    (∃ c, replay p env c q) ↔ Answer (semantics p env) p.declarations p.inferences q :=
  Replay.verify_iff _ _

#print axioms motion_iff
#print axioms chain_iff
#print axioms tests
#print axioms replay_iff

end Closed
end Patterns

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
