module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoRoundHosting
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MatchingExchanges
public import Mathlib.Algebra.BigOperators.Fin

/-! # A decidable criterion for ignoring partner assignment on a balanced channel

This is about the final closed-process inventory of one entry round, not
general confluence. It computes the contributions by ρ substitution and
canonicalization. Different bodies and payloads are allowed. -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment.Pairings
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Canonical (canonicalize)
open CanonicalBag LanguageDefGSLT CanonicalReaction
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph

structure Family (n : ℕ) where
  rc : Fin n → Pattern
  sc : Fin n → Pattern
  body : Fin n → Pattern
  payload : Fin n → Pattern
  receives (i) : IsPrime (input (rc i) (body i))
  sends (j) : IsPrime (output (sc j) (payload j))
  channels (i j) : canonicalize (rc i) = canonicalize (sc j)

variable {n : ℕ}

def comm (F : Family n) (i j : Fin n) : GroundComm :=
  ⟨F.rc i,F.sc j,F.body i,F.payload j,F.receives i,F.sends j,F.channels i j⟩

def contribution (F : Family n) (i j : Fin n) : Multiset Pattern := (comm F i j).reactum.1

def rules (F : Family n) (p : Equiv.Perm (Fin n)) := List.ofFn (fun i => comm F i (p i))

def inventory (F : Family n) : Multiset Pattern :=
  (∑ i, {input (F.rc i) (F.body i)}) + ∑ j, {output (F.sc j) (F.payload j)}

theorem before (F : Family n) (p : Equiv.Perm (Fin n)) : inputs (rules F p) = inventory F := by
  unfold inputs rules inventory
  rw [List.map_ofFn,Fin.sum_ofFn,← Equiv.sum_comp p (fun j => ({output (F.sc j) (F.payload j)} : Multiset Pattern)),
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem after_ (F : Family n) (p : Equiv.Perm (Fin n)) :
    outputs (rules F p) = MatchingExchanges.total (contribution F) p := by
  unfold outputs rules MatchingExchanges.total
  rw [List.map_ofFn,Fin.sum_ofFn]
  rfl

def accept : {n : ℕ} → Family n → Bool
  | 0, _ => true
  | _+1, F => MatchingExchanges.check (contribution F) 0 0

theorem accepts_iff (F : Family n) : accept F = true ↔
    ∀ p : Equiv.Perm (Fin n), outputs (rules F p) = outputs (rules F (Equiv.refl _)) := by
  cases n with
  | zero =>
    simp [accept,rules,outputs]
  | succ k =>
    simp only [accept,after_]
    exact MatchingExchanges.check_exact ..

/-- The state and numbering of the hosted fragment are chosen before the
pairing. The observable target records all unmatched primes as well. -/
def realizations (s : State) (v : ReadValue) (F : Family n) (p : Equiv.Perm (Fin n))
    (out : Multiset Pattern) : Prop :=
  ∃ (es : List Event) (t : State) (Q : RhoProcess), es.map Event.rule = rules F p ∧ es.Pairwise Apart ∧
    (∀ e ∈ es, Ready s v e) ∧ Round s es t ∧ Represents t Q ∧ (fromProcess Q).1 = out

theorem hosted {s : State} {P : RhoProcess} (start : Represents s P)
    (F : Family n) (rest : Multiset Pattern) (entry : (fromProcess P).1 = inventory F + rest) :
    ∃ mid v, Relation.ReflTransGen Administers s mid ∧
      (∀ p out, realizations mid v F p out ↔ out = outputs (rules F p) + rest) ∧
      (accept F = true ↔ ∀ p out, realizations mid v F p out →
        realizations mid v F (Equiv.refl _) out) := by
  obtain ⟨mid,v,pre,_,all_⟩ := compiled_snapshot_iff start
  have semantics (p : Equiv.Perm (Fin n)) (out) :
      realizations mid v F p out ↔ out = outputs (rules F p) + rest := by
    refine (all_ (rules F p) out).symm.trans ?_
    rw [before,entry]
    constructor
    · rintro ⟨r,same,answer⟩; rwa [← add_left_cancel same] at answer
    · intro answer; exact ⟨rest,rfl,answer⟩
  refine ⟨mid,v,pre,semantics,?_⟩
  rw [accepts_iff]
  constructor
  · intro eq p out actual
    exact (semantics _ _).mpr ((semantics _ _).mp actual |>.trans (congrArg (· + rest) (eq p)))
  · intro safe p
    have haveIt := (semantics p _).mpr rfl
    exact add_right_cancel ((semantics _ _).mp (safe p _ haveIt))

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment.Pairings
