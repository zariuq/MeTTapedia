module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionReductionPolicy
public import Mettapedia.Logic.LP.DirectionalMatching
public import Mettapedia.Logic.LP.TotalUnificationStructural

/-!
# Checked contractions for ordered first-order search

The procedure can decline an opportunity. Each success is justified
by a simplification rule on the selected occurrence and the remaining
store. Search completeness does not require an exhaustive simplifier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Contraction

open Mettapedia.Logic.LP
open Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance Scheduled
open DirectionalMatching

universe u v
variable {sig : LPSignature.{u,u,v,u}}
  [DecidableEq sig.vars] [DecidableEq sig.constants] [DecidableEq sig.functionSymbols]
  (ord : StableOrder sig) [DecidableRel ord.gt] [DecidableRel ord.litGt]

/-- The witness is erased when compiled. -/
def Valid (c : NClause sig) (ctx out : List (NClause sig)) :=
  ∃ ps, (∀ p ∈ ps, p ∈ ctx) ∧ NSimplification ord c ps out

abbrev Result (c : NClause sig) (ctx : List (NClause sig)) :=
  Option {out // Valid ord c ctx out}

def localRule (c : NClause sig) (ctx : List (NClause sig)) : Result ord c ctx :=
  c.attach.findSome? fun ⟨L,mem⟩ =>
    if pos : L.negative = false then
      if diag : L.lhs = L.rhs then
        some ⟨[],[],by simp,.tautology c L mem pos diag⟩
      else
        c.attach.findSome? fun ⟨M,other⟩ =>
          if both : M.negative = true ∧ ((M.lhs = L.lhs ∧ M.rhs = L.rhs) ∨
              (M.lhs = L.rhs ∧ M.rhs = L.lhs)) then
            some ⟨[],[],by simp,.complementary c L M mem other pos both.1 both.2⟩
          else none
    else none

/-- Literal inclusion with multiplicity; no claim to complete
subsumption search modulo matching. -/
def subsume (c : NClause sig) (ctx : List (NClause sig)) : Result ord c ctx :=
  ctx.attach.findSome? fun ⟨d,mem⟩ =>
    if ok : d.length < c.length ∧
        ((d.subst (Subst.id sig) : NClause sig) : Multiset (NLit sig)) ≤ c then
      some ⟨[],[d],by simpa using mem,.subsumption c d _ ok.2 ok.1⟩
    else none

def removeFalse (c : NClause sig) (ctx : List (NClause sig)) : Result ord c ctx :=
  (Focus.single c).attach.findSome? fun ⟨(L,rest),atL⟩ =>
    if h : L.negative = true ∧ L.lhs = L.rhs then
      some ⟨[rest],[],by simp,by
        obtain ⟨M,_,side,s,t,rfl,rfl⟩ := Focus.mem_single.mp atL
        apply NSimplification.deleteFalse
        · rcases side with rfl|e
          · exact h.1
          rw [e] at h
          exact h.1
        · rcases side with rfl|e
          · exact h.2
          rw [e] at h
          exact h.2.symm⟩
    else none

/-- Use the structurally recursive unifier for kernel computation. -/
def directed (l u : Term sig) :=
  let rigid := fun x => x ∈ subjectVars [(l,u)]
  (unifyTotalStructural (RigidUnification.encodeEqs rigid [(l,u)])).map
    (RigidUnification.projectSubst rigid)

theorem directed_eq (l u : Term sig) : directed l u = matchMany [(l,u)] := by
  simp only [directed,unifyTotalStructural_eq_unifyTotal,matchMany,RigidUnification.solve]

/-- Match a positive unit against a selected subterm. The target's
variables are rigid. A successful match only licenses rewriting when
both the term and literal order checks pass. -/
def demodulate (c : NClause sig) (ctx : List (NClause sig)) : Result ord c ctx :=
  ctx.attach.findSome? fun ⟨d,mem⟩ =>
    match d with
    | [⟨false,l,r⟩] =>
      (Focus.single c).attach.findSome? fun ⟨(L,rest),atL⟩ =>
        (Focus.spots L.lhs).attach.findSome? fun ⟨(z,u),hit⟩ =>
          match m : directed l u with
          | none => none
          | some σ =>
            if h : ord.gt (σ.applyTerm l) (σ.applyTerm r) ∧
                ∃ K ∈ c, ord.litGt K (posLit (σ.applyTerm l) (σ.applyTerm r)) then
              some ⟨[⟨L.negative, z.fill (σ.applyTerm r), L.rhs⟩ :: rest],
                [[posLit l r]],by simpa [posLit] using mem,by
                  rw [directed_eq] at m
                  have matched : σ.applyTerm l = u :=
                    (matchMany_sound _ _ m).2 (l,u) List.mem_cons_self
                  have foc := Focus.filled _ hit
                  obtain ⟨M,_,side,s,t,rfl,rfl⟩ := Focus.mem_single.mp atL
                  rcases side with rfl|e'
                  · exact NSimplification.demodulation s t L l r σ z _
                      (Or.inl ⟨by rw [matched]; exact foc,rfl⟩) h.1 h.2
                  · rw [e'] at foc ⊢
                    exact NSimplification.demodulation s t M l r σ z _
                      (Or.inr ⟨by rw [matched]; exact foc,rfl⟩) h.1 h.2⟩
            else none
    | _ => none

def simplify : Simplifier (NClause sig) := fun c ctx =>
  (localRule ord c ctx <|> subsume ord c ctx <|> removeFalse ord c ctx <|>
    demodulate ord c ctx).map Subtype.val

theorem checked : Checks (NSimplification ord) (simplify ord) := by
  intro c ctx out h
  obtain ⟨result,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact result.property

/-- Distinguish an empty *clause* from an empty list of replacements.
No successful contraction can discard a contradiction. -/
theorem keeps_empty (ctx : List (NClause sig)) : simplify ord [] ctx = none := by
  cases h : simplify ord [] ctx with
  | none => rfl
  | some out =>
    obtain ⟨_,_,step⟩ := checked ord [] ctx out h
    exact (Maintenance.empty_essential step).elim

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Contraction
