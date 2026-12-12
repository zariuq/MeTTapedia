module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference

/-! Scheduling and sharing for the address-only HOL theorem issuer. Flat
instructions select a finite operation table. An explicit frame tape may
open nested goals, cite an earlier result repeatedly, or publish a child. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open HOLNativeTermGraph (Id)

def runFlatWith (ops : BindingOps) (grants : Array Id) (keys : Array Primitive)
    (s : State) (code : List FlatOp) : Option State := code.foldlM (flatStepWith ops grants keys) s

inductive Linked (keys : Array Primitive) : List FlatOp → List Instruction → Prop where
  | nil : Linked keys [] []
  | cons {r : FlatOp} {kind : Primitive} {fs ds} (found : keys[r.key]? = some kind) (tail : Linked keys fs ds) :
      Linked keys (r::fs) (⟨kind,r.parents,r.origin⟩ :: ds)

theorem run_flat_linked (ops : BindingOps) (grants : Array Id) {keys : Array Primitive}
    {fs : List FlatOp} {ds : List Instruction} (linked : Linked keys fs ds) (s : State) :
    runFlatWith ops grants keys s fs = runDAGWith ops grants s ds := by
  induction linked generalizing s with
  | nil => rfl
  | @cons f k fs ds hit _ ih =>
    simp only [runFlatWith,runDAGWith,List.foldlM_cons,selected_flat_step ops grants _ _ _ _ hit]
    cases stepWith ops grants s ⟨k,f.parents,f.origin⟩ with
    | none => rfl
    | some next => exact ih next

private theorem cited_from (ops : BindingOps) (grants : Array Id) (s : State) (ids : List Id) (f : Frame)
    (rest : List Frame) :
    (ids.map Command.cite).foldlM (frameStepWith ops grants) (s, f::rest) =
      if ids.all (fun id => id < s.proofs.size) then
        some (s,{f with revParents := ids.reverse ++ f.revParents} :: rest) else none := by
  induction ids generalizing f with
  | nil => simp
  | cons i ids ih =>
    by_cases valid : i < s.proofs.size
    · simp [frameStepWith,valid,ih,List.append_assoc]
    · simp [frameStepWith,valid]

private theorem view_inside (s : State) (ids : List Id) (ps : List Parts)
    (read : ids.mapM (view s) = some ps) : ids.all (fun i => i < s.proofs.size) = true := by
  induction ids generalizing ps with
  | nil => rfl
  | cons i ids ih =>
    simp only [List.mapM_cons] at read
    obtain ⟨x,hit,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨xs,more,_⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,atId,_⟩ := Option.bind_eq_some_iff.mp hit
    simp [ih xs more, (Array.getElem?_eq_some_iff.mp atId).1]

theorem frame_block (ops : BindingOps) (grants : Array Id) (s : State) (i : Instruction) :
    (frameBlock i).foldlM (frameStepWith ops grants) (s,[]) =
      (stepWith ops grants s i).map (fun r => (r,[])) := by
  obtain ⟨op,parents,origin⟩ := i
  simp only [frameBlock, List.foldlM_cons, frameStepWith, bind, Option.bind_some, List.foldlM_append]
  rw [cited_from]
  by_cases all : parents.all (fun j => j < s.proofs.size) = true
  · simp [all, List.foldlM, List.reverse_reverse]
    cases stepWith ops grants s ⟨op,parents,origin⟩ <;> rfl
  · have missed : parents.mapM (view s) = none := by
      cases h : parents.mapM (view s) with
      | none => rfl
      | some ps => exact (all (view_inside s parents ps h)).elim
    simp [all,stepWith,missed]

def runFramesWith (ops : BindingOps) (grants : Array Id) (s : State) (tape : List Command) : Option State := do
  let (out,stack) ← tape.foldlM (frameStepWith ops grants) (s,[])
  guard stack.isEmpty
  return out

private theorem blocks (ops : BindingOps) (grants : Array Id) (s : State) (ds : List Instruction) :
    (ds.flatMap frameBlock).foldlM (frameStepWith ops grants) (s,[]) =
      (runDAGWith ops grants s ds).map (fun out => (out,[])) := by
  induction ds generalizing s with
  | nil => rfl
  | cons i ds ih =>
    simp only [List.flatMap_cons, List.foldlM_append, frame_block, runDAGWith, List.foldlM_cons]
    cases h : stepWith ops grants s i with
    | none => rfl
    | some next => exact ih next

theorem run_cited (ops : BindingOps) (grants : Array Id) (s : State) (ds : List Instruction) :
    runFramesWith ops grants s (ds.flatMap frameBlock) = runDAGWith ops grants s ds := by
  unfold runFramesWith
  rw [blocks]
  cases runDAGWith ops grants s ds <;> rfl

/-- All three routes produce exactly the same physical store, including
term allocations, theorem origins, ordered premise uses, and refusal. -/
theorem triangle (ops : BindingOps) (grants : Array Id) {keys : Array Primitive}
    {fs : List FlatOp} {ds : List Instruction} (linked : Linked keys fs ds) (s : State) :
    runFlatWith ops grants keys s fs = runDAGWith ops grants s ds ∧
      runDAGWith ops grants s ds = runFramesWith ops grants s (ds.flatMap frameBlock) :=
  ⟨run_flat_linked ops grants linked s,(run_cited ops grants s ds).symm⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
