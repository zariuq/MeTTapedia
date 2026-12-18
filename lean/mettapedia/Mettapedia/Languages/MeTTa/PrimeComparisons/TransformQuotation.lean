module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseAdmission
public import Mettapedia.Languages.MeTTa.PrimeCandidates.StagedReflective.InternalContextualTransport
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Strategies.QuotationDemand
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachedScopedRules
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# An open quotation as a retained Transform premise

The source argument is used before the pause. The second use, in the
target context, supplies the transported body. Agreement here observes
the selected contextual route itself, not just its action on one input.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.TransformQuotation

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface
open ScopedPremiseContinuation
open Mettapedia.GSLT.LanguageDef Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Substitution
open PrimeCandidates.ContextualDataFibration PrimeCandidates.DataFibration
open PrimeCandidates.InternalContextualTransport

abbrev code : Judgments where
  Context := ContextualLanguage
  Claim Γ := StructuralMorphism.DeclaredSort Γ.language
  Witness {Γ} sort := (fibre Γ).BaseEl sort

noncomputable section
open Classical

variable {K : Type} (src dst : Scope code.Context)
    (key : K) (routes : K → ContextualMorphism src.telescope dst.telescope)
    (world : OpenScopes code.Context) (active : src.live world = true)
    {i j : code.Claim src.telescope} (arg : code.Witness i) (body : code.Witness j)
    (depth : Nat)

def quoteTicket (active : src.live world = true) :
    Ticket code K (ContextualMorphism src.telescope dst.telescope) Pattern :=
  Ticket.pair (F := code) key routes world src dst (p := i)
    (q := (routes key).route.mapSort j) arg (transportOpenTerm (routes key) body)
    (fun r a b => instantiateBVarAt depth (transportOpenTerm r a).1 b.1)
    (mapPattern (routes key).route.symbols (instantiateBVarAt depth arg.1 body.1)) active

theorem quote_iff (now : OpenScopes code.Context)
    (current : K → ContextualMorphism src.telescope dst.telescope) :
    (quoteTicket src dst key routes world arg body depth active).Allows now current ↔
      current key = routes key ∧ src.live now = true ∧ dst.live now = true := by
  unfold quoteTicket
  rw [Ticket.pair_iff]
  apply and_congr_right
  intro same
  rw [same, transportOpenTerm_pattern, transportOpenTerm_pattern,
    contextual_route_commutes_with_instantiation]
  simp

universe o t h f s a

/-- Different firings may request different quotations and routes.
No new execution relation is needed: the step still supplies its own
guards, occurrence selection and result. -/
theorem admits_quotation {Obj : Type o} {Tm : Obj → Type t} {Hom : Obj → Obj → Type h}
    {X : Frames Tm Hom} {O : Type a} [DecidableEq O] {S : Type s}
    {F : S → Type f} (P : Step X O S F) (scopes : S → OpenScopes code.Context)
    (read : S → K → ContextualMorphism src.telescope dst.telescope)
    (select : ∀ {s}, F s → K) (inputs : ∀ {s}, F s → code.Witness i)
    (bodies : ∀ {s}, F s → code.Witness j) (index : ∀ {s}, F s → Nat)
    {state : S} (e : F state) (live : src.live world = true) :
    (OnStep.restrict (Witness := fun {_} _ => Pattern) P scopes read
      (fun f => quoteTicket src dst (select f) routes world (inputs f) (bodies f)
        (index f) live)).Admits e ↔
      P.Admits e ∧ read state (select e) = routes (select e) ∧
        src.live (scopes state) = true ∧ dst.live (scopes state) = true := by
  rw [OnStep.admits_pair, quote_iff]

theorem same_route_reopened_refuses (registry : Openings code.Context)
    (generation : src.owner.generation = registry.generation src.owner.handle) :
    ¬ (quoteTicket src dst key routes world arg body depth active).Allows
      ((registry.exit src.owner).enter src.owner.handle src.telescope).read routes := by
  rw [quote_iff, registry.reopened_is_not_old src generation]
  simp

open PrimeCandidates.QuotationDemand Mettapedia.GSLT.Core.NonFactorization

/-- Knowing the effect of *every* quotation plus the returned value of
this discard still fails to recover its work. -/
theorem quote_and_value_forget_demand :
    let call := Expr.discard .tick (.literal 7)
    ¬ Factors (fun s => ((fun t => evaluate s (.quote t)), (evaluate s call).1))
      (fun s => (evaluate s call).2) := by
  exact NonTrivialFiber.not_factors ⟨.eager, .byName, rfl, by decide⟩

end
section Spelling

open Mettapedia.GSLT.Core.NonFactorization

open SpaceTheory.ReachedScopedRules SpaceTheory.ReachedScopedRules.Controls
open OSLFCore (Atom)

def spell (keep : Bool) (x : String) :=
  lowerSurface zeroArity { forms with preserveNames := keep } byName []
    (abstract x (atomCall "f" (.var x)))

theorem names_not_recoverable : ¬ Factors (spell false) (spell true) := by
  refine NonTrivialFiber.not_factors ⟨"x", "y", ?_, ?_⟩
  · cbv
  · intro eq
    let tag : Physical zeroArity → Option Atom
      | .idx _ => none
      | .node ⟨_, .inl a⟩ _ => some a.1
      | .node ⟨_, .inr _⟩ _ => none
    have same := congrArg (Option.bind · tag) eq
    cbv at same
    simp [tag] at same

/-- Renaming the closest binder along with its use changes no slot.
Referring to the outer binder instead must change the lowered term. -/
theorem shadowing_distinguishes_outer :
    let read := lowerSurface zeroArity forms byName ["x"]
    read (abstract "x" (.var "x")) = read (abstract "y" (.var "y")) ∧
    read (abstract "y" (.var "y")) =
      some (constructor zeroArity (.expression [.symbol "lambda"]) (.cons 1 (.idx 0) .nil)) ∧
    read (abstract "y" (.var "x")) =
      some (constructor zeroArity (.expression [.symbol "lambda"]) (.cons 1 (.idx 1) .nil)) := by
  exact ⟨by cbv, by cbv, by cbv⟩

end Spelling

end Mettapedia.Languages.MeTTa.PrimeComparisons.TransformQuotation
