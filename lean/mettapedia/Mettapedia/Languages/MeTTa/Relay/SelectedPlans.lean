module

public import Mettapedia.Languages.MeTTa.Relay.LeanRevision
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SelectedSpine

/-!
# Receiving dependent proof contributions from the Lean presentation

A plan fixes an expected statement. Contributors can cite different
slices of its library. After the drafts have been reconciled, their
answers determine a comparison of the actual assembled proof term
with itself at that statement. Reuse at publication checks the later
theory's observations as well as the invitation and worker scopes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Languages.MeTTa.Relay.SelectedPlans

open Mettapedia.Languages.Lean.Spec Revision
open Mettapedia.GSLT.ProofPlans (Draft)
open Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory Scope
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open SelectedSpine (Written Answer Host TermAt)
open Files (Names Issued)
open ProofPublication
open Mettapedia.Machines SpaceService NativeStoreScopes NativeStoreTransactions
open Mettapedia.OSLF.Framework.FiniteModels
open _root_.Lean (DefinitionSafety)
open LeanAssembly (Plan Assignment)

universe u v
variable {N : Type} {Ω : List (Ty H Empty)} {I : Type u} {V : I → Type v}

/-- All answers share a scope, an edition and a vocabulary. Only
the ordinary imports needed for this read are exposed. -/
structure Context (N : Type) (Ω : List (Ty H Empty)) where
  places : Places N
  prior : DeclarationOrder.Library N
  assumptions : GuardedPremises.Facts Articles.Judged (Names N) Ω
  names : ConstantTable.Table
  levels : Nat
  locals : List LocalDecl

structure InScope (c : Context N Ω) (t : Theory) (s : DefinitionSafety) : Prop where
  ordered : (c.prior.map Prod.fst).Nodup
  supports : OrdinaryLibrary.Supplies c.places c.names c.prior
  permitted : ConstantTable.Available c.names t s
  binders : ContextualAssumptions.Locals c.assumptions
  reading : LocalJudgments.Context c.names c.levels c.locals
    (LevelAgreement.written (B := Names N) (Γ := Ω) noParameters c.places c.assumptions)

structure Submission (N : Type) (Ω : List (Ty H Empty)) where
  head : TermAt N Ω
  arguments : List (TermAt N Ω)
  initial : TermAt N Ω
  goal : TermAt N Ω

variable {c : Context N Ω} {r : Submission N Ω} {p : Plan V}
    {team : List (Draft V)} {xs : ∀ i, V i} {t later : Theory} {s : DefinitionSafety}

abbrev spells (c : Context N Ω) := Written (Ω := Ω) c.places c.names c.levels c.locals.length

structure Fits (c : Context N Ω) (r : Submission N Ω) (p : Plan V)
    (team : List (Draft V)) (xs : ∀ i, V i) : Prop where
  coherent : Assignment team xs
  function : spells c r.head (p.head xs)
  arguments : List.Forall₂ (spells c) r.arguments (p.arguments xs)
  statement : spells c r.goal p.expected

structure Contributed (c : Context N Ω) (r : Submission N Ω) : Prop where
  start : Answer c.prior c.assumptions r.head r.head r.initial
  inputs : ApplicationJudgment.Feed (Answer c.prior c.assumptions)
    r.initial r.arguments r.arguments r.goal

theorem Fits.reorder {other : List (Draft V)} {ys : ∀ i, V i}
    (given : Fits c r p team xs) (arrivals : team.Perm other) (same : Assignment other ys) :
    Fits c r p other ys ∧ p.term xs = p.term ys := by
  obtain rfl := (given.coherent.move arrivals).unique same
  exact ⟨{given with coherent := same},rfl⟩

theorem term (valid : InScope c t s) (input : Fits c r p team xs) (answers : Contributed c r) :
    Revision.Derives t c.levels s c.locals (p.term xs) (p.term xs) p.expected :=
  SelectedSpine.whole valid.supports valid.binders valid.reading valid.permitted
    input.function input.function input.arguments input.arguments input.statement
    answers.start answers.inputs

theorem receive (valid : InScope c t s) (input : Fits c r p team xs) (answers : Contributed c r)
    (closed : EnvClosed t.visible t.equations) :
    (∀ F : Host N, ContextualAnswer.Selected F (Issued c.prior)
      ⟨Ω,c.assumptions,UnseenValues.convert (Returned.indices r.head r.arguments)
        (Returned.indices r.head r.arguments) r.goal⟩) ∧
    TypedDefEq true t.guard t.visible t.equations c.levels s c.locals
      (p.term xs) (p.term xs) p.expected :=
  SelectedSpine.both valid.supports valid.binders valid.reading valid.permitted closed
    input.function input.function input.arguments input.arguments input.statement
    answers.start answers.inputs

theorem prepare {es : List Equation} (valid : InScope c t s) (input : Fits c r p team xs)
    (answers : Contributed c r) (complete : Core.Complete t es) :
    ∃ facts, Evidence.validate t es s facts = true ∧
      p.Reusable t c.levels s c.locals xs facts :=
  Conversion.finite_transport (q := ⟨c.levels,s,c.locals,p.term xs,p.term xs,p.expected⟩)
    complete (term valid input answers)


/-- The selected answers supply a finite read set. At any later
publication the original contributor order is irrelevant. Validation
must succeed in the actual proposed theory, including its feature
permissions and equations. The invitation and draft observations are
protected by the same transaction. -/
theorem publication {es : List Equation} (valid : InScope c t s)
    (input : Fits c r p team xs) (answers : Contributed c r)
    (complete : Core.Complete t es) :
    ∃ facts, Evidence.validate t es s facts = true ∧
      ∀ (workers : List (Worker (Draft V))) (question : Worker (Option (Plan V × Theory)))
        (base live next : Store) (writes : List Scope) (changes : List Mutation)
        (later : Theory) (equations : List Equation) (policy : AxiomPolicy),
        (review question.2 base).answer = some (p,later) →
        team.Perm (readTeam workers base) →
        Evidence.SameProfile t later → Core.Complete later equations →
        Evidence.validate later equations s facts = true → History policy later →
        commitViews live base (scopes workers base ++ footprint question.2 base)
          writes changes = .ok next →
        (ReadOnlyQuery.run (memory live) question.1).answer = some (p,later) ∧
        Assignment (fresh workers live) xs ∧
        TypedDefEq true later.guard later.visible later.equations c.levels s c.locals
          (p.term xs) (p.term xs) p.expected := by
  obtain ⟨facts,checked,transfer⟩ := prepare valid input answers complete
  refine ⟨facts,checked,?_⟩
  intro workers question base live next writes changes later equations policy
    welcome arrivals profile all kept history commit
  exact p.republish workers question welcome transfer input.coherent arrivals profile all kept history commit

end Mettapedia.Languages.MeTTa.Relay.SelectedPlans
