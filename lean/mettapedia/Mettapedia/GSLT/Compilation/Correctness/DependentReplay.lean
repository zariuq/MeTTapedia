module

public import Mettapedia.GSLT.Compilation.Correctness.DependentDerivations
public import Mettapedia.GSLT.Compilation.Correctness.ReturnReplayCompleteness

/-!
# Replay of dependent inferences

A certificate chooses a declaration, its substitution and the evidence
for its typing obligations. The checker recovers the actual children
from those choices. References to preceding proofs retain the entire
dependent telescope and all hypotheses, in declaration order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation (Answers)
open DependentFormation.Standard (decoder choices Evidence)
open FormationSensitiveRuleSignature (judgment)
open ModuleSource.JudgmentTelescopes (Header Rule)
open DependentSignatures (Profile)

variable {n m : Nat}

open Hosting.Premises
open ReturnReplay (Move Reader Results Complete)

variable {ds : Signature}

def Call.key (q : Call ds n) := (q.index,forward q.values)

theorem Call.key_injective : Function.Injective (Call.key (ds := ds) (n := n)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ eq
  obtain ⟨rfl,same⟩ := Prod.mk.inj eq
  have move := (vector_iff _ u).mpr same.symm
  have self := (vector_iff _ v).mpr rfl
  cases Option.some.inj (move.symm.trans self)
  rfl

instance callDec : DecidableEq (Call ds n) := Call.key_injective.decidableEq

instance requestDec : DecidableEq (Request ds) := by
  rintro ⟨a,Γ,xs,q⟩ ⟨b,Δ,ys,u⟩
  by_cases same : a = b
  · subst b
    exact decidable_of_iff (Γ = Δ ∧ xs = ys ∧ q = u) (by
      constructor
      · rintro ⟨rfl,rfl,rfl⟩; rfl
      · intro same
        cases same
        exact ⟨rfl,rfl,rfl⟩)
  · exact .isFalse fun e => same (congrArg Request.depth e)

variable (L : Language)

structure Ticket where
  citation : Citation L
  evidence : Receipts (activate L citation).obligations.checks

def reader : Reader (machine L) (Ticket L) where
  clause q ticket :=
    let inst := activate L ticket.citation
    if q = inst.result then
      some (ticket.citation,instructions inst.obligations ticket.evidence)
    else none
  entered := by
    intro q ticket id b found
    dsimp only at found
    split at found
    · rename_i same
      cases found
      exact ⟨same,ticket.evidence,rfl⟩
    · contradiction
  test := Packet.verify L.entry
  checked := fun h => h
  sameRequest q r := decide (q = r)
  transport := by
    intro q available v h e
    have same := of_decide_eq_true h
    exact same.symm ▸ e

theorem complete : Complete (reader L) where
  localScopes := rfl
  names := by
    rintro q id b ⟨rfl,h,rfl⟩
    exact ⟨⟨id,h⟩,by simp [reader]⟩
  tests g := fun h => h
  reflexive q := by simp [reader]

abbrev Record := List (Move (Request L.judgments) Unit (Ticket L))

def review (book : Results (Request L.judgments) Unit) (q : Request L.judgments)
    (log : Record L) : Bool :=
  match ReturnReplay.replay (reader L) book (fun _ _ => 1) log ⟨.call q,[]⟩ with
  | some (⟨.returned (),[]⟩,_) => true
  | _ => false

theorem review_iff {book : Results (Request L.judgments) Unit} (ok : book.Valid (machine L))
    (q : Request L.judgments) :
    (∃ log, review L book q log) ↔ Derives L q := by
  rw [← answer_iff,CallReturn.Program.leastModel_iff_derivable]
  refine Iff.trans ?_ ((complete L).answer ok (fun _ _ => 1) q ())
  apply exists_congr
  intro log
  constructor
  · intro h
    unfold review at h
    split at h
    · rename_i _ found
      exact ⟨_,found⟩
    · contradiction
  · rintro ⟨t,h⟩
    simp [review,h]

def accept (q : Request L.judgments) (signatureProof : Receipts L.declarations)
    (log : Record L) : Bool :=
  replay L.entry L.declarations signatureProof && review L #[] q log

theorem accept_iff (q : Request L.judgments) :
    (∃ signatureProof log, accept L q signatureProof log) ↔ Formed L ∧ Derives L q := by
  have empty : Results.Valid (machine L) #[] := by
    intro i r v h
    simp at h
  simp only [accept,Bool.and_eq_true,exists_and_left,exists_and_right,
    review_iff L empty,verified]

/-- Search can propose any receipt, but the original request alone
decides which declaration applications have to be checked. -/
def suggest (fuel : Nat) (id : Citation L) : Option (Ticket L) := do
  return ⟨id,← propose L.entry fuel (activate L id).obligations.checks⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.accept_iff
