module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BitSplit
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BitStep
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading the complete binary-digits method

The three binary choices determine the operation. The method is
licensed by the entry to the bounded worker, the table and selector
equations, the two halves, and the worker's own clauses at zero and
at successor. Each premise is used at its original local scope.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation
open Files (Names)
open CoreReadback (Book)
open ValueNumbers (Family)
open CodedDerivations

namespace ValueOperations

noncomputable section

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}

set_option maxHeartbeats 3500000 in
theorem halves (ok : Family R i) (coherent : Coherent R) (C : GuardedPremises.Interpretation (Names N)) :
    ∀ r ∈ part (found logicText) HalvesReading.sites, r.Holds (Names N) C (Running R other i) := by
  have holds := LocalBinding.included HalvesReading.read (by kernel_reflexivity) R.closed C
    HalvesReading.clause List.mem_cons_self
  rw [Introductions.selected HalvesReading.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (HalvesReading.use hs σ θ).mpr fun ⟨header,test,division,residue,add,start,ff,
    choose₁,ft,choose₂,tf,choose₃,tt,digit,half,first,second,left,right,bound,result,both⟩ =>
    ⟨issued ?_ ?_,rounds_elsewhere _ (by nofun)⟩
  · exact (HalvesReading.use hs σ θ).mp (holds _ _ _ hs)
      ⟨header.1.1.1,test.1.1.1,division.1.1.1,residue.1.1.1,add.1.1.1,start.1.1.1,ff.1.1.1,
        choose₁.1.1.1,ft.1.1.1,choose₂.1.1.1,tf.1.1.1,choose₃.1.1.1,tt.1.1.1,digit.1.1.1,half.1.1.1,
        first.1.1.1,second.1.1.1,left.1.1.1,right.1.1.1,bound.1.1.1,result.1.1.1,both.1.1.1⟩
  intro env Γ path ctx
  have display := ok.resolve path ctx.locals header.1.1.1
  obtain ⟨key,F,G,Q,word,worker,index,_,_,_,_,_,entry⟩ := start.2 _ _ _ _ rfl path ctx
  obtain ⟨_,E,eq,check⟩ := resolve path ctx test.1
  obtain ⟨A,Y,N',ty,yes,no,compare⟩ := check.decision rfl
  obtain ⟨D,div,quotient⟩ := methodAt path ctx .div division.1
  obtain ⟨M,mod,remainder⟩ := methodAt path ctx .mod residue.1
  obtain ⟨V,plus,sum⟩ := methodAt path ctx .add add.1
  obtain ⟨O,C',a,b,d,operator,selector,one,two,three,table⟩ :=
    BitTable.recover ok path ctx display (.inl coherent) ty yes no (R.use ff.1.1 path ctx)
      choose₁.1.1.1 (R.use ft.1.1 path ctx) choose₂.1.1.1 (R.use tf.1.1 path ctx)
      choose₃.1.1.1 (R.use tt.1.1 path ctx) first.1.1 second.1.1
  obtain ⟨L,H,low,high,parts⟩ :=
    BitTable.separate ok path ctx display ty eq div mod compare
      (quotient.function ok.installed) (remainder.function ok.installed) digit.1.1 half.1.1
  refine ⟨key,F,word,?_⟩
  rw [one,two,three]
  refine .binary (o := .digitwise a b d)
    (.bits entry table parts ⟨sum.function ok.installed,?_,?_,?_⟩)
  · exact fun y n q => BitTable.left ok path ctx display worker index entry.worker operator selector yes no
      left.1.1 y n q
  · exact fun x n q => BitTable.right ok path ctx display worker index entry.worker operator selector yes no
      right.1.1 x n q
  · exact fun x n q y => BitTable.both ok path ctx display worker index entry.worker operator selector
      plus low high bound.1.1 result.1.1 both.1.1 x n q y

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
