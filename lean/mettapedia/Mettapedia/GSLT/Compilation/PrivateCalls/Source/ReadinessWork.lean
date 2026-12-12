module

public import Mettapedia.OSLF.MeTTaIL.PatternTreeSize
public import Mettapedia.Data.List.NatSums

/-! # Work of structural readiness checks -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerPlan

open Mettapedia.Data.List (sum_map_le_of_subset)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.MeTTaIL.PatternTreeSize (nodes listNodes)

/-- Entering a value judgment costs one unit. Each recursive value check
is a call in the same judgment, stopping at its first failed premise. -/
def readyWork (fields : String → Option (List Nat)) (subject : Pattern) : Nat × Bool :=
  match subject with
  | .apply head args =>
    match fields head with
    | none => (1,false)
    | some positions =>
      positions.foldl (fun (spent,ready) index =>
        if ready then
          match _found : args[index]? with
          | none => (spent,false)
          | some child =>
            let (work,ok) := readyWork fields child
            (spent + work,ok)
        else (spent,false)) (1,true)
  | _ => (1,false)
termination_by sizeOf subject
decreasing_by
  have smaller := List.sizeOf_lt_of_mem (List.mem_of_getElem? _found)
  simp_wf
  omega

private def argumentNodes (args : List Pattern) (index : Nat) : Nat := (args[index]?.map nodes).getD 0

private theorem all_argument_nodes (args : List Pattern) :
    ((List.range args.length).map (argumentNodes args)).sum = listNodes args := by
  induction args with
  | nil => rfl
  | cons first rest ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,listNodes]
    rw [show argumentNodes (first :: rest) ∘ Nat.succ = argumentNodes rest by
      funext i; simp [argumentNodes],ih]
    simp [argumentNodes]

private theorem selected_argument_nodes (args : List Pattern) {indices : List Nat} (unique : indices.Nodup) :
    (indices.map (argumentNodes args)).sum ≤ listNodes args := by
  let valid := fun index : Nat => decide (index < args.length)
  have removeOutside (positions : List Nat) : (positions.map (argumentNodes args)).sum =
      ((positions.filter valid).map (argumentNodes args)).sum := by
    induction positions with
    | nil => rfl
    | cons index rest ih =>
      by_cases exists_ : index < args.length
      · simp [valid,exists_,ih]
      · simp [valid,exists_,ih,argumentNodes]
  rw [removeOutside,← all_argument_nodes]
  exact sum_map_le_of_subset _ (unique.filter _) (fun index present => by
    have inside := (List.mem_filter.mp present).2
    exact List.mem_range.mpr (by simpa [valid] using inside))

/-- A structural readiness check visits a constructor occurrence at most
once when the declared field indices at each constructor are distinct. -/
theorem readyWork_le_nodes (fields : String → Option (List Nat))
    (distinct : ∀ head positions, fields head = some positions → positions.Nodup) (subject : Pattern) :
    (readyWork fields subject).1 ≤ nodes subject := by
  induction subject using Pattern.inductionOn with
  | happly head args ih =>
    cases resolved : fields head with
    | none => simp [readyWork,resolved,nodes]
    | some indices =>
      simp only [readyWork,resolved,nodes]
      refine (Mettapedia.Data.List.foldl_cost_le indices (argumentNodes args) _ Prod.fst ?_ (1,true)).trans
        (Nat.add_le_add_left (selected_argument_nodes args (distinct head indices resolved)) 1)
      intro current index
      obtain ⟨spent,ready⟩ := current
      cases ready
      · simp
      · cases found : args[index]? with
        | none => simp [found,argumentNodes]
        | some child =>
          simpa [found,argumentNodes] using Nat.add_le_add_left (ih child (List.mem_of_getElem? found)) spent
  | hsubst => simp [readyWork,nodes]; omega
  | _ => simp [readyWork,nodes]

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerPlan
