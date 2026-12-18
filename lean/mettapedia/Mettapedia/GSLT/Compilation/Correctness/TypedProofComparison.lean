module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofSubmission
public import Mettapedia.GSLT.Compilation.Correctness.PresentedEvents
public import Mettapedia.GSLT.Compilation.Correctness.ListedAnswers

/-!
# Comparing typed proof occurrences and their endpoints

An occurrence is compared by its supplied position, including on a
repeated use of the same proof. A join of endpoints checks the free
type assignment, ambient telescope, sort and term. All those fields
are present in the named table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapTypeExpr mapTypeExpr_comp mapTypeExpr_id)
open LanguageDef.WellSorted (FreeTypeContext)
open ContextualReduction (Judgment)
open Control.OperatorTemplates (Action term compose applied unit)
open ReplacementInterpretations

open PresentedRoutes (ArrowEquality DiagramReader assemble assemble_iff)
open ListedRepresentatives (ranks ranks_onto)

namespace Table

open IndexedOperational (EventSpan)
open IndexedOperational.EventSpan (Side Test)
open PresentedRoutes (NamedGraph Words)
open PresentedRoutes.NamedGraph.Selection (Response vertex)

variable (A : Data) (i j : Fin A.size)

def named := A.family.issued (A.position i)

def pointMatch (a b : Bool) :=
  let p := point (A.position i) a
  let q := point (A.position j) b
  Record.same Interpretation.identity (A.rows i).context (A.rows j).context &&
    decide (q.ambient = p.ambient) && decide (q.sort = p.sort) && decide (q.term = p.term)

theorem pointMatch_iff (a b : Bool) :
    pointMatch A i j a b ↔ point (A.position i) a = point (A.position j) b := by
  have shape (p q : Typed.State) :
      (((q.free = p.free ∧ q.ambient = p.ambient) ∧ q.sort = p.sort) ∧ q.term = p.term) ↔ p = q := by
    cases p
    cases q
    simp [and_assoc,eq_comm]
  have freeAt (k : Fin A.size) (s : Bool) :
      free (A.rows k).context = (point (A.position k) s).free := by
    cases s <;> exact (A.rows k).states.symm
  have unmoved (s : FreeTypeContext) : FreeTypeContext.map Interpretation.identity.types s = s :=
    FreeTypeContext.map_id _
  simp only [pointMatch,Bool.and_eq_true,decide_eq_true_eq,Record.same_iff,unmoved,
    freeAt i a,freeAt j b]
  exact shape _ _

def coincides (A : Data) (i j : Fin A.size) : Test → Bool
  | .same => i == j
  | .meet a b => pointMatch A i j (isTarget a) (isTarget b)
where
  isTarget : Side → Bool
    | .source => false
    | .target => true

theorem coincides_iff (q : Test) :
    coincides A i j q ↔ q.here replay (named A i) (named A j) := by
  cases q with
  | same =>
    change i == j ↔ named A i = named A j
    rw [beq_iff_eq]
    exact ⟨fun h => h ▸ rfl,fun h => congrArg (fun p : A.family.Replay => p.val) h⟩
  | meet a b =>
    cases a <;> cases b <;> exact (pointMatch_iff A i j _ _).trans (endpoint_iff ..).symm

def events : EventSpan (underlying ⋙ emitted) where
  events := underlying ⋙ checked
  endpoints _ := during
  natural _ _ := rfl
  covers _ _ _ := Iff.rfl

theorem moved {A B : Object} (f : A ⟶ B) (i : Fin A.size) :
    events.events.map f (named A i) = named B (value f i) := rfl

#print axioms coincides_iff
#print axioms moved

end Table
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
