module

public import Mettapedia.Validation.MeTTa.Relay.CompactComparison
public import Mettapedia.Logic.WorldModel.StockInterpretation

/-!
# Receiving a claim about replacement after arbitrary withdrawals

The receiver starts with the original derivation families. It constructs
their class expressions itself in one shared directory, then demands a
comparison article for those two particular expressions in that order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.StockReview

open Mettapedia.Validation.GSLT.InferenceReceipt (Order)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Mettapedia.GSLT.Dynamics PositiveWitnesses SupportProfiles
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.SetTheory.Hyperuniverse PositiveTests
open Mettapedia.Tools.Formats.GSLT
open Mettapedia.Logic.WorldModel.StockInterpretation
open Mettapedia.Data
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (declIndex)
open Transport (Stage Certified)

abbrev Key (names : List String) := {s // s ∈ names}

def tag {names : List String} (i : Key names) :=
  PositiveStocks.code (names.idxOf i.val)

theorem faithful (names : List String) : Function.Injective (value ∘ (tag (names := names))) := by
  intro i j h
  have same : names.idxOf i.val = names.idxOf j.val := PositiveStocks.code_injective h
  apply Subtype.ext
  have hi := List.getElem_idxOf (List.idxOf_lt_length_of_mem i.property)
  have hj := List.getElem_idxOf (List.idxOf_lt_length_of_mem j.property)
  refine hi.symm.trans (Eq.trans ?_ hj)
  exact getElem_congr rfl same _

variable {names : List String}

def request (p : PositiveTest (Key names)) :=
  Comprehension.write (PositiveStocks.classOf tag p)

def review (S : Stage) (o : Order S.program) (level : Nat) (p q : PositiveTest (Key names))
    (proof sub : Atom) (claimed : Bool) : Except String (Certified S) :=
  Compact.Comparison.included.review S o level (request p) (request q) proof sub claimed

theorem review_sound {S : Stage} {o : Order S.program} {level : Nat}
    {p q : PositiveTest (Key names)} {proof sub : Atom} {claimed : Bool} {c : Certified S}
    (ok : review S o level p q proof sub claimed = .ok c) :
    c.Supported ∧
    (∃ j, declIndex S.heads "denotes" = some j ∧
      c.goal = ⟨(0:Nat),[],(j,[.apply "PairSet" [request p,request q]])⟩ ∧
      Answer S.model S.heads S.rules c.goal) ∧
    (claimed = true ↔ ∀ r, 0 < (retain List.toFinset r (paths id p)).length →
      0 < (retain List.toFinset r (paths id q)).length) := by
  obtain ⟨supported,accepted,a,b,l,r,law⟩ := Compact.Comparison.review_sound ok
  have inj := Function.LeftInverse.injective (f := Comprehension.write)
    (g := fun a => (Comprehension.read a).getD .empty)
    (by intro x; simp [Comprehension.read_write])
  obtain rfl := inj l
  obtain rfl := inj r
  refine ⟨supported,accepted,?_⟩
  rw [← replacement (faithful names) id,PositivePlans.subset_iff]
  exact law value interprets

end Mettapedia.Validation.MeTTa.Relay.StockReview
