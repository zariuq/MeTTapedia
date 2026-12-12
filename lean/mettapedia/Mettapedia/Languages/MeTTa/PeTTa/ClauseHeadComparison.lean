module

public import Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadEvidence
public import Mettapedia.Logic.LP.ContextualGuardVariants

/-! # Checking a proposed activation against a reached head boundary
Read the proposed binding environment on the captured clause and caller
coordinates. There is no primitive service, retry continuation or guest
world update in this checker. It checks one original boundary in a common
fresh namespace, not completion of a predicate or provenance of a foreign log. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadComparison
open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.UnificationRenaming (rename)
open IntrinsicTypeFacts (TypeTerm signature)
open MainlineOpenTypeGuard (Bindings)
open MainlineBodyPlanning (Clause)
open MainlineClauseExecution (support matchingHead Session)
open ClauseHeadEvidence (event Event)
variable {C W G Eta : Type}

structure Claim (C : Type) where
  slot : Nat
  firstName : Nat
  cut : C
  bindings : Bindings

inductive Verdict where | agree | disagree | unchecked
  deriving DecidableEq, Repr

def viewed (args : List TypeTerm) (first : Nat) (c : Clause G Eta) :=
  args ++ (support c).map (rename (first + ·))

def compare [DecidableEq C] (lookup : Nat → Option (Clause G Eta)) (name : TypeTerm)
    (args : List TypeTerm) (e : Event C) (candidate : Claim C) : Verdict :=
  if e.site ≠ .beforeBody then .unchecked
  else if e.slot ≠ candidate.slot then .disagree
  else if e.firstName ≠ candidate.firstName then .unchecked
  else match lookup e.slot, e.projection with
    | some c, some (caller,locals) =>
      if matchingHead name args.length c && decide (candidate.cut = e.cut) &&
          decide (caller = args.map candidate.bindings.applyTerm) &&
          decide (locals = (support c).map (fun t => candidate.bindings.applyTerm
            (rename (candidate.firstName + ·) t))) then .agree else .disagree
    | _,_ => .unchecked



/-- Exactly the bindings the caller or this opened clause can distinguish
through the listed terms. Hidden variables need not agree. Slot and world
cut remain independent conditions even for identical clause text. -/
theorem agreement_iff [DecidableEq C] (lookup : Nat → Option (Clause G Eta)) (name : TypeTerm)
    (c : Clause G Eta) (args : List TypeTerm) (i first : Nat) (atI : lookup i = some c)
    (entered : matchingHead name args.length c = true)
    (b : Bindings) (view : W → C) (s : Session W) (p : Claim C) :
    compare lookup name args (event view args (first + ·) i (support c) .beforeBody (some b) s) p = .agree ↔
      i = p.slot ∧ first = p.firstName ∧ p.cut = view s.world ∧
        ∀ t ∈ viewed args first c, ∀ x ∈ t.freeVars, b x = p.bindings x := by
  rcases p with ⟨j,base,cut,b'⟩
  by_cases ij : i = j
  · subst j
    by_cases fb : first = base
    · subst base
      simp [compare,event,atI,entered,viewed]
      intro _
      constructor
      · rintro ⟨caller,locals⟩ t (h | ⟨v,h,rfl⟩)
        · exact ContextualGuardVariants.bindings_agree_of_term_agreement (caller t h)
        · exact ContextualGuardVariants.bindings_agree_of_term_agreement (locals v h)
      · intro agree
        exact ⟨fun t h => Subst.applyTerm_congr (agree t (.inl h)),
          fun v h => Subst.applyTerm_congr (agree _ (.inr ⟨v,h,rfl⟩))⟩
    · simp [compare,event,fb]
  · simp [compare,event,ij]

end Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadComparison

