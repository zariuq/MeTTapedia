module

public import Mettapedia.Validation.MeTTa.Relay.Compact
public import Mettapedia.SetTheory.Hyperuniverse.ComprehensionDecision

/-!
# Replay of a comparison under compact membership

The article presents the two operands together. Recover their order
from the syntax, not from material pairing, which is commutative.
Replay establishes formation. A second check recomputes the verdict
from the two expressions, not from the rule numbers in the article.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.Compact

open Mettapedia.Validation.GSLT.InferenceReceipt (Order)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.SetTheory
open Mettapedia.SetTheory.Hyperuniverse
open PositiveTests
open Mettapedia.Tools.Formats.GSLT
open Transport (Stage Certified)

inductive Comparison where
  | member | equal | included

def Comparison.holds : Comparison → N → N → Prop
  | .member => Hyperuniverse.member
  | .equal => Eq
  | .included => fun a b => ∀ x, Hyperuniverse.member x a → Hyperuniverse.member x b

def Comparison.check : Comparison → Expression → Expression → Bool
  | .member => PositivePlans.mem
  | .equal => PositivePlans.same
  | .included => PositivePlans.subset

theorem Comparison.check_iff (op : Comparison) (a b : Expression) :
    op.check a b = true ↔ op.holds (value a) (value b) := by
  cases op
  · exact PositivePlans.mem_iff a b
  · exact PositivePlans.same_iff a b
  · exact PositivePlans.subset_iff a b

def Comparison.review (S : Stage) (o : Order S.program) (level : Nat) (op : Comparison)
    (left right : Pattern) (proof sub : Atom) (claimed : Bool) :
    Except String (Certified S) := do
  let (c,e) ← replay S o level "denotes" [.apply "PairSet" [left,right]] proof sub
  let .pair a b := e | throw "missing operands"
  if op.check a b = claimed then return c else throw "incorrect comparison"

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (declIndex)

private theorem operands {S : Stage} {o : Order S.program} {level : Nat}
    {left right : Pattern} {proof sub : Atom} {c : Certified S} {a b : Expression}
    (ok : replay S o level "denotes" [.apply "PairSet" [left,right]] proof sub =
      .ok (c,.pair a b)) : Comprehension.write a = left ∧ Comprehension.write b = right := by
  unfold replay at ok
  split at ok
  · rename_i e parsed
    obtain ⟨_,_,eq⟩ := Except.bind_eq_ok ok
    cases eq
    have result : Comprehension.write (.pair a b) = .apply "PairSet" [left,right] :=
      Comprehension.write_read _ _ parsed
    simpa [Comprehension.write] using result
  · contradiction

theorem Comparison.review_sound {S : Stage} {o : Order S.program} {level : Nat}
    {op : Comparison} {left right : Pattern} {proof sub : Atom}
    {claimed : Bool} {c : Certified S}
    (ok : review S o level op left right proof sub claimed = .ok c) :
    c.Supported ∧
    (∃ j, declIndex S.heads "denotes" = some j ∧
      c.goal = ⟨(0:Nat),[],(j,[.apply "PairSet" [left,right]])⟩ ∧
      Answer S.model S.heads S.rules c.goal) ∧
    ∃ a b, Comprehension.write a = left ∧ Comprehension.write b = right ∧
      ∀ f, Interprets f → (claimed = true ↔ op.holds (f a) (f b)) := by
  unfold review at ok
  obtain ⟨⟨d,e⟩,done,res⟩ := Except.bind_eq_ok ok
  cases e with
  | empty | union | collect => contradiction
  | pair a b =>
    simp only at res
    split at res
    · rename_i eq
      cases res
      obtain ⟨l,r⟩ := operands done
      obtain ⟨supported,accepted,_⟩ := replay_sound done
      refine ⟨supported,accepted,a,b,l,r,fun f hf => ?_⟩
      rw [hf.unique,← eq,check_iff]
    · contradiction

/-- Once formation has replayed, neither positive nor negative decisions
can be lost at the comparison step. -/
theorem Comparison.review_at {S : Stage} {o : Order S.program} {level : Nat}
    (op : Comparison) {left right : Pattern} {proof sub : Atom}
    {a b : Expression} {c : Certified S}
    (ok : replay S o level "denotes" [.apply "PairSet" [left,right]] proof sub =
      .ok (c,.pair a b)) (claimed : Bool) :
    review S o level op left right proof sub claimed = .ok c ↔
      (claimed = true ↔ op.holds (value a) (value b)) := by
  rw [← check_iff,review,ok]
  simp only [bind,Except.bind]
  cases claimed <;> cases test : op.check a b <;> simp [pure,Except.pure]

end Mettapedia.Validation.MeTTa.Relay.Compact
