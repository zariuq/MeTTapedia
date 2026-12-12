module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonBorrowedInference
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeControls

import all Mettapedia.Logic.TierZero.Adequacy.MegalodonBorrowedInference
import all Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeControls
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

/-! The finite Egal universe fixture specializes an already-issued theorem.
These controls check its address, context, argument and conclusion separately. -/
namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonBorrowedInference.Controls

open Mettapedia.Languages.Megalodon
open MegalodonNativeControls MegalodonNativeStore MegalodonNativeHOTG
open MathdataKernel BorrowedProofCursor

def body : Tm := .app (.app (.prim 1) (.db 0)) (.app (.prim 6) (.db 0))
def specializeEmpty : Witness := .termApp (.named emptyHash) setTp body

private theorem required (ctx : ProofJudgment.Context) (goal : Tm)
    (typed : inferTerm env0 ctx.typeDepth ctx.terms (.named emptyHash) = some setTp) :
    requirements s1_step1.env s1_step1.fuel specializeEmpty ⟨ctx,goal⟩ =
      (if emptyInUnivNorm = goal then some [⟨ctx,univOfInNorm⟩] else none) := by
  have delta : deltaNormalize env0 16 (.named emptyHash) = some (.prim 2) := by
    simp [deltaNormalize,env0,envPreGrant,NativeAdmission.addKnown,NativeAdmission.addTerm,
      Environment.lookupTerm?,lookupTermList?,inHash,emptyHash,univOfHash]
  have norm : MathdataKernel.normalize env0 16 (Tm.instantiate (.prim 2) body) = some emptyInUnivNorm := by
    simp [MathdataKernel.normalize,MathdataKernel.deltaNormalize,body,emptyInUnivNorm,
      Tm.instantiate,Tm.instantiateAt,Tm.shift,Tm.normalize,Tm.normalizeOne]
  change requirements env0 16 specializeEmpty ⟨ctx,goal⟩ = _
  change requirements env0 16 (.termApp (.named emptyHash) setTp body) ⟨ctx,goal⟩ =
    (if emptyInUnivNorm = goal then some [⟨ctx,.all setTp body⟩] else none)
  simp [requirements,typed,delta,norm]

private theorem read1 : readParents s1_step1 [1] = some [⟨emptyCtx,univOfInNorm⟩] := rfl

theorem cited_universe : check s1_step1 [1] specializeEmpty (judgment row2) = true := by
  change check s1_step1 [1] specializeEmpty ⟨emptyCtx,emptyInUnivNorm⟩ = true
  simp [check,read1,required emptyCtx emptyInUnivNorm (by decide)]

theorem absent_parent : check s1_step1 [2] specializeEmpty (judgment row2) = false :=
  missing_refused (id := 2) (by rfl) [] [] _ _

theorem changed_claim : check s1_step1 [1] specializeEmpty ⟨emptyCtx,emptyInEmpty⟩ = false := by
  simp [check,read1,required emptyCtx emptyInEmpty (by decide),
    show emptyInUnivNorm ≠ emptyInEmpty by decide]

theorem changed_context :
    check s1_step1 [1] specializeEmpty ⟨emptyCtx.termBinder setTp, emptyInUnivNorm⟩ = false := by
  simp [check,read1,required (emptyCtx.termBinder setTp) emptyInUnivNorm (by decide),
    show emptyCtx.termBinder setTp ≠ emptyCtx by decide]

end Mettapedia.Logic.TierZero.Adequacy.MegalodonBorrowedInference.Controls

end
