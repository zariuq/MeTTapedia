module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeStore
public import Mettapedia.Languages.Megalodon.BudgetIndependent

import all Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeStore
import all Mettapedia.Languages.Megalodon.BudgetIndependent
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! A borrowed local LCF inference over proof occurrences of the resident
HOTG store. A caller supplies addresses and a rule witness. Checking the
step reads the stored context and proposition at each address; its work
does not include reconstructing the proofs that issued the premises. -/
namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonBorrowedInference

open Mettapedia.Languages.Megalodon
open MathdataKernel BorrowedProofCursor
open Mettapedia.Logic.DerivationGraph
open MegalodonNativeStore

def judgment (row : ProofRow) : Judgment := ⟨row.context,row.proposition⟩

def readParents (s : Store) : List Nat → Option (List Judgment)
  | [] => some []
  | id :: ids => do
    let row ← s.proofs[id]?
    return judgment row :: (← readParents s ids)

/-- The Boolean tests a particular witness at the store's present fuel.
A false answer can also arise when bounded normalization exhausts its fuel. -/
def check (s : Store) (ids : List Nat) (w : Witness) (concl : Judgment) : Bool :=
  match readParents s ids with
  | none => false
  | some parents => decide (requirements s.env s.fuel w concl = some parents)

/-- Exact local rule licensing for the addresses in the submitted order. -/
theorem licensed_iff (s : Store) (ids : List Nat) (concl : Judgment) :
    (∃ w, check s ids w concl = true) ↔
      ∃ parents, readParents s ids = some parents ∧ Rules s.env s.fuel parents concl := by
  constructor
  · rintro ⟨w,ok⟩
    cases rd : readParents s ids with
    | none => simp [check,rd] at ok
    | some parents =>
      exact ⟨parents,rfl,requirements_sound (by simpa [check,rd] using ok)⟩
  · rintro ⟨parents,rd,rule⟩
    obtain ⟨w,licensed⟩ := requirements_complete rule
    exact ⟨w,by simp [check,rd,licensed]⟩

private theorem parent_sound {s : Store} (valid : s.Valid) (ids : List Nat)
    {ps : List Judgment} (seen : readParents s ids = some ps) :
    ∀ j ∈ ps, Derives (BudgetIndependent.UnboundedRules s.env) j := by
  induction ids generalizing ps with
  | nil => simp [readParents] at seen; subst ps; simp
  | cons i rest ih =>
    cases rd : s.proofs[i]? with
    | none => simp [readParents,rd] at seen
    | some row =>
      cases tail : readParents s rest with
      | none => simp [readParents,rd,tail] at seen
      | some remaining =>
        simp [readParents,rd,tail] at seen
        subst ps
        intro j member
        rcases List.mem_cons.mp member with same | later
        · subst j
          exact (BudgetIndependent.original_iff s.env (judgment row)).2 (handle_sound valid rd)
        · exact ih tail _ later

/-- Each borrowed premise can have its own normalization budget. Successful
local checking yields an original proof at a finite common budget. The
existential proof is a semantic consequence; it is not an input to check. -/
theorem accepted_original {s : Store} (valid : s.Valid) (ids : List Nat) (w : Witness)
    (concl : Judgment) (ok : check s ids w concl = true) :
    ∃ fuel proof, inferProof s.env fuel concl.context.typeDepth concl.context.terms
      concl.context.hypotheses proof = some concl.proposition := by
  obtain ⟨ps,rd,rule⟩ := (licensed_iff s ids concl).1 ⟨w,ok⟩
  apply (BudgetIndependent.original_iff s.env concl).1
  exact .node ps concl ⟨s.fuel,rule⟩ (parent_sound valid ids rd)

/-- Missing addresses unconditionally refuse, even for an otherwise valid conclusion. -/
theorem missing_refused {s : Store} {id : Nat} (missing : s.proofs[id]? = none)
    (before after : List Nat) (w : Witness) (concl : Judgment) :
    check s (before ++ id :: after) w concl = false := by
  have blocked : readParents s (before ++ id :: after) = none := by
    induction before with
    | nil => simp [readParents,missing]
    | cons h t ih => cases rd : s.proofs[h]? <;> simp [readParents,rd,ih]
  simp [check,blocked]

/-- Two ports refer to particular occurrences. The first must prove the
implication and the second its antecedent in this same context. -/
theorem proof_app_iff {s : Store} {fn arg : Nat} {f x : ProofRow}
    (func : s.proofs[fn]? = some f) (argument : s.proofs[arg]? = some x)
    (ctx : ProofJudgment.Context) (dom cod : Tm) :
    check s [fn,arg] (.proofApp dom) ⟨ctx,cod⟩ = true ↔
      judgment f = ⟨ctx,.imp dom cod⟩ ∧ judgment x = ⟨ctx,dom⟩ := by
  simp [check,readParents,func,argument,requirements]
  exact and_congr eq_comm eq_comm


end Mettapedia.Logic.TierZero.Adequacy.MegalodonBorrowedInference

end
