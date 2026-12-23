module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedDependentRows
import all Init.Prelude

/-!
# Stable partition of dependent replies and its empty controls

The incoming rows Zero, Succ(Zero), Zero share one source header.
Their images have two distinct headers determined by the value
of their own first field. The first header keeps original positions
zero and two, in that order. The empty controls exercise both a
visible dependency and a genuinely undetermined one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Rows

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion

open RowPartitions (positions)

variable {n : Nat}

theorem mark_key (x : Term n) : key (mark x) = ("mark",[nat]) := by rfl

theorem indexed_key (x : Term n) :
    key (row target x) = ("view",[nat,value x]) := by rfl

theorem routed (x : Term n) :
    (expand false).call (mark x) = row target x := by
  have eq : x.mapConst id = x := Tm.mapConst_id _
  change Call.mk (ds := pair target) ⟨0,by decide⟩ _ = Call.mk _ _
  apply congrArg (Call.mk _)
  funext i
  change Fin 2 at i
  fin_cases i
  · change tag (x.mapConst id) = tag x
    rw [eq]
  · exact eq


theorem advanced (h : LanguageDef.ModuleSource.JudgmentTelescopes.Header) (x : Term n) :
    (shift h).call (row h x) = row target (succ x) := by
  have eq : x.mapConst id = x := Tm.mapConst_id _
  change Call.mk (ds := pair target) ⟨0,by decide⟩ _ = Call.mk _ _
  apply congrArg (Call.mk _)
  funext i
  change Fin 2 at i
  fin_cases i
  · change tag (succ (x.mapConst id)) = tag (succ x)
    rw [eq]
  · change succ (x.mapConst id) = succ x
    rw [eq]

theorem successive (x : Term n) :
    key (((expand false).thenMap (shift target)).call (mark x)) =
      ("view",[nat,value (succ x)]) := by
  rw [key_comp,routed,advanced,indexed_key]

def inputs : List (Call plain 0) := [mark zero,mark (succ zero),mark zero]
def outputs := inputs.map (expand false).call
def atZero := key (row target (n := 0) zero)
def atSucc := key (row target (n := 0) (succ zero))

theorem split :
    positions key ("mark",[nat]) inputs = [0,1,2] ∧
    positions key atZero outputs = [0,2] ∧ positions key atSucc outputs = [1] ∧
    (RowPartitions.indexed key atZero outputs).map (fun p => forward p.1.values) =
      [[zero,tag zero],[zero,tag zero]] ∧
    (RowPartitions.indexed key atSucc outputs).map (fun p => forward p.1.values) =
      [[succ zero,tag (succ zero)]] := by
  decide +kernel

theorem distinct : atZero ≠ atSucc := by decide +kernel

theorem incoming : ∀ q ∈ inputs, Valid entry (q.requirements .nil) := by
  intro q hit
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl <;> refine good ?_ <;> kernel_reflexivity

theorem formed_output (q : Call (pair target) 0) (h : q ∈ outputs) :
    ∃ receipts, replay entry (q.requirements .nil) receipts := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact (typed (expand_typed false) p .nil (incoming _ hp)).1

theorem invalid_index :
    ¬ tests ((typedPair target (n := 0) zero (tag (succ zero))).requirements .nil) := by
  decide +kernel

theorem empty_tables :
    empty (expand false) ⟨0,by decide⟩ [nat (n:=0)] = none ∧
    empty (expand true) ⟨0,by decide⟩ [nat (n:=0)] = some atZero ∧
    empty (shift source) ⟨0,by decide⟩ [nat (n:=0),value zero] = some atSucc ∧
    empty (shift source) ⟨0,by decide⟩ [nat (n:=0),nat] = none := by
  decide +kernel

theorem ambiguous :
    ¬ ∃! output : List (Term 0),
      Possible (expand false).names (generic (plain.get ⟨0,by decide⟩))
        (sorts ((expand false).body ⟨0,by decide⟩)) [nat] output := by
  rw [← determined]
  decide +kernel

theorem typed_ambiguity :
    ∃ q ∈ inputs, ∃ r ∈ inputs, key q = key r ∧
      key ((expand false).call q) ≠ key ((expand false).call r) ∧
      Valid entry (q.requirements .nil) ∧ Valid entry (r.requirements .nil) := by
  have here : mark zero ∈ inputs := List.mem_cons_self
  have later : mark (succ zero) ∈ inputs := List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨mark zero,here,mark (succ zero),later,rfl,?_,incoming _ here,incoming _ later⟩
  rw [routed,routed]
  exact distinct

#print axioms split
#print axioms formed_output
#print axioms empty_tables
#print axioms ambiguous
#print axioms typed_ambiguity

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Rows
