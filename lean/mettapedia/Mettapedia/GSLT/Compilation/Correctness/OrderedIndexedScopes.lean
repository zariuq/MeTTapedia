module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedDependentPartitions
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# The two variables of a dependent function field

Under the inner binder the bound index has coordinate zero and the
surrounding judgment parameter has coordinate one. A header can
recover the outer index only if it occurs in the field sort. Rows
at a different instantiated header cannot be silently regrouped.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Rows

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion

open LanguageDef.ModuleSource
open JudgmentTelescopes (Header)

def functionHeader (localIndex : Bool) : Header :=
  ⟨"mark",[⟨"n",[],.name "Nat"⟩],
    [⟨"f",[⟨"i",.name "Nat"⟩],.app (.name "TagValue")
      (.name (if localIndex then "i" else "n"))⟩],.ordinary,none,false⟩

def domain (localIndex : Bool) : Signature :=
  [⟨functionHeader localIndex,2,
    .snoc (.snoc .nil nat) (.pi nat (value (if localIndex then .var 0 else .var 1)))⟩]

def outer (x b : Term 0) : Call (domain false) 0 :=
  ⟨⟨0,by decide⟩,Fin.cases (.lam (rename wk b)) (Fin.cases x Fin.elim0)⟩

def advance (localIndex : Bool) : Templates (domain localIndex) (pair target) :=
  ⟨id,fun i => match i with
    | ⟨0,_⟩ => row (n:=2) target (succ (.var 1))⟩

def outerKey (x : Term 0) := ("mark",[nat (n:=0),.pi nat (value (rename wk x))])
def innerKey := ("mark",[nat (n:=0),.pi nat (value (.var 0))])

set_option maxHeartbeats 0
set_option maxRecDepth 70000

theorem decoded_scope (localIndex : Bool) :
    programFor (functionHeader localIndex) = .ok (lang (domain localIndex)) := by
  cases localIndex <;> kernel_reflexivity

theorem formed_scope (localIndex : Bool) : Formed (lang (domain localIndex)) := by
  refine (formed_iff _).mp (good ?_)
  cases localIndex <;> kernel_reflexivity

theorem advance_typed (localIndex : Bool) :
    Typed (L := lang (domain localIndex)) (K := lang (pair target)) (advance localIndex) := by
  refine ⟨(Typed.identity (lang (domain localIndex))).constants,?_⟩
  intro i
  have ready : Valid entry (((advance localIndex).body i).requirements
      (((domain localIndex).get i).telescope.mapConst (advance localIndex).names)) := by
    refine good ?_
    match i with
    | ⟨0,_⟩ =>
      cases localIndex
      · change tests ((row target (n := 2) (succ (.var 1))).requirements
          (.snoc (.snoc .nil nat) (.pi nat (value (.var 1)))))
        kernel_reflexivity
      · change tests ((row target (n := 2) (succ (.var 1))).requirements
          (.snoc (.snoc .nil nat) (.pi nat (value (.var 0)))))
        kernel_reflexivity
  exact ((slots_iff ..).mp ready).2

theorem scope_headers :
    empty (advance false) ⟨0,by decide⟩ (outerKey zero).2 = some atSucc ∧
    empty (advance true) ⟨0,by decide⟩ innerKey.2 = none ∧
    empty (advance false) ⟨0,by decide⟩ innerKey.2 = none := by
  decide +kernel

theorem specialized (x b : Term 0) :
    key (outer x b) = outerKey x ∧
    key ((advance false).call (outer x b)) = ("view",[nat,value (succ x)]) := by
  have eq : x.mapConst id = x := Tm.mapConst_id _
  constructor
  · rfl
  · change ("view",[nat,value (succ (x.mapConst id))]) = _
    rw [eq]

theorem agrees (x b : Term 0) :
    empty (advance false) (outer x b).index (outerKey x).2 =
      some (key ((advance false).call (outer x b))) := by
  rw [← (specialized x b).1]
  change empty _ _ (sorts (outer x b)) = _
  rw [empty_iff]
  refine ⟨?_,rfl⟩
  change used (sorts (row (n:=2) target (succ (.var 1)))) ⊆
    used (generic ((domain false).get ⟨0,by decide⟩))
  decide +kernel

theorem mismatched :
    let q := outer (succ zero) (tag zero)
    key q ≠ outerKey zero ∧
    empty (advance false) q.index (outerKey zero).2 = some atSucc ∧
    key ((advance false).call q) ≠ atSucc := by
  decide +kernel

#print axioms decoded_scope
#print axioms advance_typed
#print axioms scope_headers
#print axioms agrees
#print axioms mismatched

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Rows
