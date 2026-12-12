module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains

/-! # Conditions on the parts of atoms
Absence of redexes is relative to the strategy. A predicate, a cardinality
and an exact collection of addresses observe different things. Existing
unknowns are interpreted at solutions; querying cannot create addresses
inside an as-yet unknown value. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
namespace RulePositions
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

theorem contractible_iff (m : Policy) (R : Tree → Tree → Prop) (s : Tree) (p : Path) :
    (∃ t, ContextStep m R s p t) ↔ ∃ a b, probe m s p = some a ∧ R a b := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨a,b,found,red,_⟩ := (context_exact ..).mp h
    exact ⟨a,b,found,red⟩
  · rintro ⟨a,b,found,red⟩
    induction p generalizing s with
    | nil => cases found; exact ⟨_,.root red⟩
    | cons i p ih =>
      cases s with
      | leaf => cases found
      | node tag xs =>
        cases ok : m tag xs i <;> cases hit : xs[i]? <;> simp [probe,ok,hit] at found
        obtain ⟨_,inside⟩ := ih _ found
        exact ⟨_,.child hit ok inside⟩

theorem normal_iff_absent (m : Policy) (R : Tree → Tree → Prop) (s : Tree) :
    (¬ ∃ p t, ContextStep m R s p t) ↔
      ∀ p ∈ addresses m s, ∀ a, probe m s p = some a → ¬ ∃ b, R a b := by
  constructor
  · rintro no p _ a found ⟨b,rule⟩
    exact no ⟨p,(contractible_iff ..).mpr ⟨a,b,found,rule⟩⟩
  · rintro no ⟨p,t,moved⟩
    obtain ⟨a,b,found,rule⟩ := (contractible_iff ..).mp ⟨t,moved⟩
    exact no p ((address_exact ..).mpr (by simp [found])) a found ⟨b,rule⟩
end RulePositions

namespace RuleDomains
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Interface RulePositions
variable {Obj O V : Type} {H : Obj → Obj → Type} [DecidableEq O] (X : Frames (@Values Obj) H)

/-- The check is over *all* solutions. A concrete answer can be certified
iff the observation does not vary between models, provided one model exists.
Instantiate the observer with identity, cardinality, or emptiness. -/
theorem settled_iff (s : State (@Values Obj) O) (m : Policy) (info : EquationStore Tree)
    (pat : Tree) (observe : Finset (Slot O) → V) (sol : X.Solvable (a := s.frame) info) :
    (∃ answer, X.Entails info (fun b (σ : H s.frame b) =>
      observe (matchesAt X σ (expose m s).label (visible m s) pat) = answer)) ↔
    ∀ b c (σ : H s.frame b) (τ : H s.frame c), X.Models σ info → X.Models τ info →
      observe (matchesAt X σ (expose m s).label (visible m s) pat) =
      observe (matchesAt X τ (expose m s).label (visible m s) pat) := by
  constructor
  · rintro ⟨answer,all⟩ b c σ τ hs ht
    exact (all b σ hs).trans (all c τ ht).symm
  · intro steady
    obtain ⟨c,τ,ht⟩ := sol
    exact ⟨_,fun b σ hs => steady b c σ τ hs ht⟩

end RuleDomains
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
