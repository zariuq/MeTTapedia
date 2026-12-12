module

public import Mettapedia.GSLT.Compilation.EvaluationWireDemand
public import Batteries.Tactic.OpenPrivate
import all Mettapedia.GSLT.Compilation.EvaluationWirePaths

/-! # Address depth and separation in compiled argument lists

Looking up operand i crosses i+2 public ports of the object encoding:
one list field, i tails, one selected item. Distinct operand occurrences
remain apart. With unbounded constructor arity there is no uniform bound
on physical path depth for a single source descent. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open EvaluationMetagraphValues (tag)
open private tag_inj from Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (text)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (sym)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (cell)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (form)

@[simp] theorem item_length (i : Nat) : (itemPort i).length = i+1 := by induction i <;> simp_all [itemPort]

theorem route_length (p : Path) : (route p).length = (p.map (·+2)).sum := by
  induction p with
  | nil => rfl
  | cons i ps ih =>
    simp only [route,List.length_append,List.length_cons,item_length,ih,List.map_cons,List.sum_cons]

theorem bounded_depth {p : Path} {arity : Nat} (inRange : ∀ i ∈ p, i < arity) :
    (route p).length ≤ (arity+1) * p.length := by
  rw [route_length]
  induction p with
  | nil => simp
  | cons i ps ih =>
    have bound := inRange i List.mem_cons_self
    have tail := ih (fun n mem => inRange n (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem prefix_apart (head a b : Path) : Apart (head ++ a) (head ++ b) ↔ Apart a b := by
  induction head with
  | nil => rfl
  | cons i rest ih =>
    constructor
    · intro h
      cases h with
      | branch ne => exact (ne rfl).elim
      | underPart _ tail => exact ih.mp tail
    · exact fun h => .underPart i (ih.mpr h)

private theorem separate_cells {i j : Nat} (ne : i ≠ j) (p q : Path) :
    Apart (itemPort i ++ p) (itemPort j ++ q) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => contradiction
    | succ j => exact .branch (by decide)
  | succ i ih =>
    cases j with
    | zero => exact .branch (by decide)
    | succ j => exact .underPart 1 (ih (fun h => ne (congrArg Nat.succ h)))

theorem apart_iff (p q : Path) : Apart (route p) (route q) ↔ Apart p q := by
  induction p generalizing q with
  | nil => constructor <;> intro impossible <;> cases impossible
  | cons i p ih =>
    cases q with
    | nil => constructor <;> intro impossible <;> cases impossible
    | cons j q =>
      by_cases eq : i = j
      · subst j
        change Apart ((1 :: itemPort i) ++ route p) ((1 :: itemPort i) ++ route q) ↔ _
        rw [prefix_apart,ih]
        exact (prefix_apart [i] p q).symm
      · exact ⟨fun _ => .branch eq,fun _ => .underPart 1 (separate_cells eq _ _)⟩

namespace FarOperand
def work := Pattern.apply "Work" []
def done_ := Pattern.apply "Done" []
def source (n : Nat) := Pattern.apply "Box" (List.replicate n work ++ [done_])

private theorem leaf_misses (bits : List Bool) (p : Path) :
    part? (.leaf bits) p ≠ some (wire done_) := by cases p <;> simp [part?,done_,wire,form]

private theorem at_nullary (c : String) (p : Path) :
    part? (wire (.apply c [])) p = some (wire done_) ↔ p = [] ∧ c = "Done" := by
  cases p with
  | nil =>
    simp [part?,wire,done_,form,text,tag_inj.eq_iff]
  | cons i ps =>
    cases i with
    | zero => simpa [part?,wire,form,text] using leaf_misses (false :: tag c) ps
    | succ i =>
      cases i with
      | zero => simpa [part?,wire,form,spine,sym] using leaf_misses (true :: false :: tag "nil") ps
      | succ i => simp [wire,form,part?]

private theorem spine_at (n : Nat) (p : Path) :
    part? (spine (List.replicate n work ++ [done_])) p = some (wire done_) ↔ p = itemPort n := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [part?,spine,cell,form,wire,done_,tag_inj.eq_iff,itemPort]
    | cons i ps =>
      cases i with
      | zero => simpa [spine,cell,form,part?,itemPort,done_] using at_nullary "Done" ps
      | succ i => cases i with
        | zero => simpa [spine,cell,form,part?,sym,itemPort] using leaf_misses (true :: false :: tag "nil") ps
        | succ i => simp [spine,cell,form,part?,itemPort]
  | succ n ih =>
    cases p with
    | nil => simp [part?,List.replicate_succ,spine,cell,form,wire,done_,tag_inj.eq_iff,itemPort]
    | cons i ps =>
      cases i with
      | zero =>
        change (part? (wire (.apply "Work" [])) ps = some (wire done_)) ↔ _
        rw [at_nullary]
        simp [itemPort]
      | succ i =>
        cases i with
        | zero => simpa [part?,List.replicate_succ,spine,cell,form,itemPort] using ih ps
        | succ i => simp [part?,List.replicate_succ,spine,cell,form,itemPort]

/-- Every physical path to the distinguished ground operand has the stated
length, including paths not proposed by the guest translator. -/
theorem only_path (n : Nat) (p : Path) : part? (wire (source n)) p = some (wire done_) ↔ p = route [n] := by
  cases p with
  | nil => simp [source,wire,done_,form,text,part?,route,tag_inj.eq_iff]
  | cons i ps =>
    cases i with
    | zero => simpa [source,wire,form,text,part?,route] using leaf_misses (false :: tag "Box") ps
    | succ i => cases i with
      | zero => simpa [source,wire,form,part?,route] using spine_at n ps
      | succ i => simp [source,wire,form,part?,route]

theorem no_constant_bound (budget : Nat) :
    ∃ (s : Pattern) (p : Path), p.length = 1 ∧ EvaluationObjectPorts.read s p = some done_ ∧
      ∀ q, part? (wire s) q = some (wire done_) → budget < q.length := by
  refine ⟨source budget,[budget],rfl,?_,?_⟩
  · simp [source,EvaluationObjectPorts.read]
  · intro q get
    rw [(only_path _ _).mp get,route_length]
    simp

end FarOperand
end Mettapedia.GSLT.Compilation.EvaluationWirePaths
