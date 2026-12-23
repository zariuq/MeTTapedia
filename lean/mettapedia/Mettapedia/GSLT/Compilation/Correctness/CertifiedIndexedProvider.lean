module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedIndexedReceipts
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTypedProvider
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# An installed typed provider with local rank recovery

The first table holds two equal tuples. Repeating the entire table
is idempotent. Omitting either tuple inside a repeated declaration
is a conflict, even if a different family is queried. Swapping the
two complete tables leaves both local ranks unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Indexed

open DependentJudgments.Headers
open TypedRows (Table Publication)
open RowPartitions (load)

def header : TypedRows.Input plain 0 := ⟨⟨0,by decide⟩,[Rows.nat]⟩

def release (available : List (Table 0)) :=
  TypedRows.publish catalog batch header expansion 10 .nil formation formed input available

def firstTable : Table 0 := (Rows.atZero,[[first,Rows.tag first],[first,Rows.tag first]])
def secondTable : Table 0 := (Rows.atSucc,[[next,Rows.tag next]])
def changed : Table 0 := (Rows.atZero,[[first,Rows.tag first]])
def tables : List (Table 0) := [firstTable,secondTable]
def reversed := [secondTable,firstTable]

def issuedTables (book : List (Table 0)) : Publication .presentation plain display 0 :=
  ⟨prior,result,tables,book⟩

theorem active : catalog.Active batch := by
  intro r mem
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
  have candidate : ((⟨"mark",[if i = 1 then one else zero]⟩,r),i) ∈ catalog.rows batch := by
    rw [published]
    have bound : i < 3 := (List.getElem?_eq_some_iff.mp atIndex).choose
    apply List.mem_of_getElem? (i := i)
    interval_cases i <;> cases atIndex <;> rfl
  exact Option.isSome_of_eq_some ((catalog.rows_iff _).mp candidate).2

theorem header_agrees : header.agrees prior := by kernel_reflexivity

theorem decision (available : List (Table 0)) :
    release available = (load (available ++ tables)).map issuedTables := by
  have all : batch.all (fun r => (catalog.issue r).isSome) := List.all_eq_true.mpr active
  have run : prior.mapM (TypedRows.move expansion 10 .nil formation formed) = some result := by
    have h := sent
    unfold TypedRows.project at h
    erw [checked,Option.bind_eq_bind,Option.bind_some] at h
    exact h
  have proposal : TypedRows.proposal header expansion result = some tables := by
    have nonempty : result.isEmpty = false := by kernel_reflexivity
    rw [TypedRows.proposal,nonempty,ite_eq_right (by decide),split.2.2.2]
    rfl
  unfold release TypedRows.publish
  erw [all,checked_target,expansion_checked]
  simp only [guard,↓reduceIte,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
  erw [checked,Option.bind_some,header_agrees]
  simp only [↓reduceIte,Option.bind_some]
  erw [run,Option.bind_some,proposal,Option.bind_some]
  cases load (available ++ tables) <;> rfl

theorem loaded : release [] = some (issuedTables tables) := by
  rw [decision]
  kernel_reflexivity

theorem duplicate : release [firstTable] = some (issuedTables tables) := by
  rw [decision]
  kernel_reflexivity

theorem swapped : release reversed = some (issuedTables reversed) := by
  rw [decision]
  kernel_reflexivity

theorem conflict : release [changed] = none ∧ release [secondTable,changed] = none := by
  rw [decision,decision]
  constructor <;> kernel_reflexivity

theorem identical : RowPartitions.find reversed = RowPartitions.find tables := by
  have h : load reversed = some reversed := by kernel_reflexivity
  have g : load tables = some tables := by kernel_reflexivity
  exact RowPartitions.same_queries h g (fun _ => (List.Perm.swap firstTable secondTable []).mem_iff)

theorem rows :
    RowPartitions.find tables Rows.atZero = some firstTable.2 ∧
    RowPartitions.find tables Rows.atSucc = some secondTable.2 ∧
    RowPartitions.find reversed Rows.atZero = some firstTable.2 ∧
    RowPartitions.find reversed Rows.atSucc = some secondTable.2 := by
  rw [identical]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem empty_pending :
    TypedRows.publish catalog [] header expansion 10 .nil formation formed [] [] = none := by
  unfold TypedRows.publish
  have empty : TypedRows.build catalog [] plain .nil formation [] = some [] := by
    rw [TypedRows.build,ite_eq_left checked_source]
    rfl
  rw [checked_target,expansion_checked]
  simp only [List.all_nil,guard,↓reduceIte,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
    empty,List.mapM_nil]
  rfl

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Indexed
