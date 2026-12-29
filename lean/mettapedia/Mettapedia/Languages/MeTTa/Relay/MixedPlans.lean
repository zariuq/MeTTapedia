module

public import Mettapedia.Languages.MeTTa.Relay.SelectedPlans
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentWitnesses

/-!
# Collaborative applications with public family members

A partial application can be sent while the next argument is still
unknown. Keep the actual dependent type of the prefix. The receiver
can replace private proof bodies and can check the mathematical and
transactional dependencies independently.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Languages.MeTTa.Relay.MixedPlans

open Mettapedia.Languages.Lean.Spec Revision
open Mettapedia.GSLT.ProofPlans (Draft)
open Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory Scope Expr
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open JudgmentsWithProofs (exists_interpretation movedFrame)
open SelectedSpine (Answer Host)
open Files (Names Issued)
open IndependentWitnesses (Piece)
open MixedAnswers (Spelled Aligned)
open ProofPublication
open Mettapedia.Machines SpaceService NativeStoreScopes NativeStoreTransactions
open Mettapedia.OSLF.Framework.FiniteModels
open _root_.Lean (DefinitionSafety)
open LeanAssembly (Plan Assignment)

universe u v
variable {N : Type} {Ω : List (Ty H Empty)} {I : Type u} {V : I → Type v}

structure Workspace (N : Type) (Ω : List (Ty H Empty)) where
  names : Places N
  prior : DeclarationOrder.Library N
  spelling : FieldIndices.Scope (Names N) Ω
  hypotheses : GuardedPremises.Facts Articles.Judged (Names N) Ω
  levels : Nat
  locals : List LocalDecl
  available : (prior.map Prod.fst).Nodup
  aligned : Aligned N spelling hypotheses locals

variable {w : Workspace N Ω} {t : Theory} {s : DefinitionSafety}
    {p : Plan V} {team : List (Draft V)} {xs : ∀ i, V i}

abbrev At (w : Workspace N Ω) (t : Theory) (s : DefinitionSafety) :=
  Piece w.names w.prior t w.levels s w.spelling w.hypotheses w.locals

theorem feed {x y A T : Expr} {as bs : List Expr}
    (fn : At w t s x y A) (items : ApplicationSpine (At w t s) A as bs T) :
    At w t s (x.appN as) (y.appN bs) T := by
  induction items generalizing x y with
  | nil => exact fn
  | arg h _ ih => exact ih (.apply fn h)
  | convert h _ ih => exact ih (.change h fn)

/-- Open a prefix without choosing a continuation. A new collaborator
can query it at exactly the resulting type. -/
theorem partial_result {x A T : Expr} {as : List Expr}
    (fn : At w t s x x A) (items : ApplicationSpine (At w t s) A as as T) :
    Spelled w.spelling (x.appN as) (x.appN as) T (Answer w.prior w.hypotheses) ∧
    Revision.Derives t w.levels s w.locals (x.appN as) (x.appN as) T := by
  obtain ⟨⟨a,b,c,l,r,ty,src⟩,typed⟩ := (feed fn items).assemble w.aligned
  exact ⟨⟨a,b,c,l,r,ty,(Answer.iff_derived w.names w.aligned.locals w.available).mpr src⟩,typed⟩

/-- The expected type belongs to the invitation. The actual arguments
are built from one coherent assignment, including any repeated input. -/
def Supplied (w : Workspace N Ω) (t : Theory) (s : DefinitionSafety)
    (p : Plan V) (team : List (Draft V)) (xs : ∀ i, V i) :=
  Assignment team xs ∧ ∃ A, At w t s (p.head xs) (p.head xs) A ∧
    ApplicationSpine (At w t s) A (p.arguments xs) (p.arguments xs) p.expected

theorem Supplied.reorder {other : List (Draft V)} {ys : ∀ i, V i}
    (done : Supplied w t s p team xs) (order : team.Perm other) (valid : Assignment other ys) :
    Supplied w t s p other ys ∧ p.term xs = p.term ys := by
  obtain rfl := (done.1.move order).unique valid
  exact ⟨⟨valid,done.2⟩,rfl⟩

theorem Supplied.split (n : Nat) :
    Supplied w t s p team xs ↔ Assignment team xs ∧
      ∃ A T, At w t s (p.head xs) (p.head xs) A ∧
        ApplicationSpine (At w t s) A ((p.arguments xs).take n) ((p.arguments xs).take n) T ∧
        ApplicationSpine (At w t s) T ((p.arguments xs).drop n) ((p.arguments xs).drop n) p.expected := by
  constructor
  · rintro ⟨ok,A,fn,items⟩
    obtain ⟨T,front,rest⟩ := (ApplicationSpine.split n).mp items
    exact ⟨ok,A,T,fn,front,rest⟩
  · rintro ⟨ok,A,T,fn,front,rest⟩
    exact ⟨ok,A,fn,(ApplicationSpine.split n).mpr ⟨T,front,rest⟩⟩

theorem Supplied.root (done : Supplied w t s p team xs) :
    At w t s (p.term xs) (p.term xs) p.expected := by
  obtain ⟨_,_,fn,items⟩ := done
  exact feed fn items

/-- The receipt protects both the mathematical dependencies of the
actual proof and the workers' observations in the store. A later
library can retain a shorter proof at any unobserved body. -/
theorem publication {es : List Equation} (done : Supplied w t s p team xs)
    (complete : Core.Complete t es) :
    ∃ facts, Evidence.validate t es s facts = true ∧
      ∀ (workers : List (Worker (Draft V))) (question : Worker (Option (Plan V × Theory)))
        (base live next : Store) (writes : List Scope) (changes : List Mutation)
        (later : Theory) (equations : List Equation) (policy : AxiomPolicy)
        (short prior : DeclarationOrder.Library N),
        (review question.2 base).answer = some (p,later) →
        team.Perm (readTeam workers base) →
        Evidence.SameProfile t later → Core.Complete later equations →
        Evidence.validate later equations s facts = true → History policy later →
        UnseenValues.AlikeLists w.prior short → (∀ e ∈ short, e ∈ prior) →
        (prior.map Prod.fst).Nodup →
        commitViews live base (scopes workers base ++ footprint question.2 base)
          writes changes = .ok next →
        (ReadOnlyQuery.run (memory live) question.1).answer = some (p,later) ∧
        Assignment (fresh workers live) xs ∧
        Spelled w.spelling (p.term xs) (p.term xs) p.expected (Answer prior w.hypotheses) ∧
        TypedDefEq true later.guard later.visible later.equations w.levels s w.locals
          (p.term xs) (p.term xs) p.expected := by
  obtain ⟨facts,checked,transfer⟩ := done.root.reusable w.aligned complete
  refine ⟨facts,checked,?_⟩
  intro workers question base live next writes changes later equations policy short prior
    welcome arrivals profile all kept history alike includes once commit
  have reuse : p.Reusable t w.levels s w.locals xs facts :=
    fun u eqs same whole valid => (transfer u eqs short prior same whole valid alike includes).2
  obtain ⟨invitation,teamOK,typed⟩ := p.republish workers question welcome reuse done.1
    arrivals profile all kept history commit
  obtain ⟨a,b,c,l,r,ty,source⟩ := (transfer later equations short prior profile all kept alike includes).1
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices (Names N))
  exact ⟨invitation,teamOK,⟨a,b,c,l,r,ty,F,prior,once,fun _ m => m,source F⟩,typed⟩


/-- Extension can be checked once, when an independently populated
work area is brought into the common library. It does not rerun
selection or change the hypotheses of any open body. -/
theorem reuse {M : Places N} {older newer : DeclarationOrder.Library N}
    {env : FieldIndices.Scope (Names N) Ω} {hs : GuardedPremises.Facts Articles.Judged (Names N) Ω}
    {U : Nat} {Γ : List LocalDecl} {x y T : Expr} (keep : ∀ e ∈ older, e ∈ newer)
    (work : Piece M older t U s env hs Γ x y T) : Piece M newer t U s env hs Γ x y T := by
  have move {Δ : List (Ty H Empty)} {facts : GuardedPremises.Facts Articles.Judged (Names N) Δ}
      {j : Articles.J (Names N) Δ} (h : MixedAnswers.Observation older facts j) :
      MixedAnswers.Observation newer facts j := by
    obtain ⟨F,used,ordered,subset,ran⟩ := h
    exact ⟨F,used,ordered,fun _ e => keep _ (subset _ e),ran⟩
  induction work with
  | request localAnswer =>
    obtain ⟨used,D,subset,rest⟩ := localAnswer
    exact .request ⟨used,D,fun _ e => keep _ (subset _ e),rest⟩
  | imported entry facts =>
    obtain ⟨a,b,c,said,same⟩ := facts
    exact .imported entry ⟨a,b,c,move said,move same⟩
  | sort left right same level obs => exact .sort left right same level (move obs)
  | slot seen => exact .slot seen
  | apply _ _ f a => exact .apply f a
  | change _ _ p q => exact .change p q
  | abstraction atName _ _ a b => exact .abstraction atName a b
  | product atName scale _ _ a b => exact .product atName scale a b
  | reduce atName _ _ a b => exact .reduce atName a b
  | plug atName _ _ _ a b c => exact .plug atName a b c
  | related atName _ _ _ _ a b c d => exact .related atName a b c d

end Mettapedia.Languages.MeTTa.Relay.MixedPlans
