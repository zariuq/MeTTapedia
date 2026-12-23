module

public import Mettapedia.Languages.HOLLight.ReplayOccupancySteps
public import Mettapedia.Machines.OccupancyRoots

/-!
# Independently held roots during HOLR replay

An emitted result and a label capture the theorem at commitment.
The retained object must survive a later drop of its source cell.
After successful delivery a live handle owns the theorem instead of
the pending queue. A failed transfer leaves that queue intact.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.ReplayOccupancy

open Mettapedia.Machines.SparseOccupancy
open Mettapedia.Machines.ResourceOwnership (Heap ValidRoots Live)
open RuleModulePrimitives RuleModuleKernelSoundness

structure Kept where
  pending : List Obj
  labels : List (BNat × Str × Obj)
  handles : List Obj
  deriving DecidableEq

def Kept.start : Kept := ⟨[],[],[]⟩

def Kept.emit (k : Kept) (o : Obj) := {k with pending := k.pending ++ [o]}

def Kept.label (k : Kept) (i : BNat) (name : Str) (o : Obj) :=
  {k with labels := (i,name,o)::k.labels}

def Kept.deliver (k : Kept) (allocated : Bool) : Option Obj × Kept :=
  match k.pending with
  | [] => (none,k)
  | o :: os =>
    if allocated then (some o,{k with pending := os, handles := k.handles ++ [o]})
    else (none,k)

def Kept.roots (k : Kept) : List Obj :=
  k.handles ++ k.pending ++ k.labels.map (·.2.2)

theorem Kept.delivered (k : Kept) (allocated : Bool) :
    (k.deliver allocated).2.roots = k.roots := by
  cases h : k.pending <;> cases allocated <;> simp [deliver,h,roots]

theorem Kept.failure (k : Kept) : k.deliver false = (none,k) := by
  cases h : k.pending <;> simp [deliver,h]

theorem Kept.captured (k : Kept) (o : Obj) (i : BNat) (name : Str) :
    o ∈ (k.emit o).roots ∧ o ∈ (k.label i name o).roots := by
  simp [roots,emit,label]

/-- Environments and non-stream owners are supplied separately.
The ordered list can contain repeated objects. -/
def visit (x : Indices) (tb : Tables) (k : Kept) : List Obj :=
  (x.types.scan (val tb.types.next)).filterMap (objects tb.types) ++
  (x.terms.scan (val tb.terms.next)).filterMap (objects tb.terms) ++
  (x.thms.scan (val tb.thms.next)).filterMap (objects tb.thms) ++
  k.pending ++ k.labels.reverse.map (·.2.2)

def scanAll (tb : Tables) (k : Kept) : List Obj :=
  fullScan tb.types ++ fullScan tb.terms ++ fullScan tb.thms ++
  k.pending ++ k.labels.reverse.map (·.2.2)

theorem Covers.visit_eq {x : Indices} {tb : Tables} (h : Covers x tb) (k : Kept) :
    visit x tb k = scanAll tb k := by
  rw [visit,h.types.roots,h.terms.roots,h.thms.roots]
  rfl

theorem after_prefix {p : Policy} {m : Mode} {endState : Replay}
    {path : List (Record × Replay)} (steps : Prefix (initialReplay p m) path endState) (k : Kept) :
    visit (run initial (initialReplay p m) path) endState.tables k = scanAll endState.tables k :=
  ((start p m).prefix steps).visit_eq k

variable {x : Index} {tb : Table} {i : Nat} {obj : Obj}

theorem Tracks.active (h : Tracks x tb) :
    x.Valid (val tb.next) (Retention.active (objects tb)) := by
  have eq : Retention.active (objects tb) = slots tb := by
    funext j
    unfold Retention.active slots objects
    cases tableGet tb (enc j) <;> rfl
  rw [eq]
  exact h.index

theorem drop_objects (tb : Table) (i : Nat) :
    objects (tableSet tb (enc i) .dropped) = Function.update (objects tb) i none := by
  funext j
  rw [objects,tableGet_tableSet]
  by_cases same : j = i
  · simp [same]
  · have ne : enc i ≠ enc j := fun eq =>
      same ((val_enc j).symm.trans ((congrArg val eq.symm).trans (val_enc i)))
    rw [ite_eq_right ne,Function.update_of_ne same]
    rfl

/-- Each position is an owner. Repeated outputs are allowed. -/
def Kept.owners (k : Kept) := k.roots.zipIdx.map Prod.swap |>.toFinset

theorem Kept.held {k : Kept} (m : obj ∈ k.roots) :
    ∃ owner, (owner,obj) ∈ k.owners := by
  obtain ⟨j,bound,rfl⟩ := List.getElem_of_mem m
  exact ⟨j,List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(k.roots[j],j),List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem bound),rfl⟩)⟩

theorem survives {k : Kept} {V : Type} (h : Tracks x tb)
    (read : objects tb i = some obj) (retained : obj ∈ k.roots)
    (heap : Heap Obj V)
    (ok : ValidRoots heap (Retention.roots x (val tb.next) (objects tb) k.owners)) :
    Live heap (Retention.roots (x.set i false) (val tb.next)
      (objects (tableSet tb (enc i) .dropped)) k.owners) obj := by
  obtain ⟨_,owner⟩ := Kept.held retained
  rw [drop_objects]
  exact Retention.kept h.active read heap ok owner


/-- Capture happens at the committing record, before an identifier
can be dropped. A failed operation acquires no retained output. -/
def capture (k : Kept) (rp : Replay) (r : Record) (after : Replay) : Kept :=
  if after.book.nfailed = rp.book.nfailed then
    match r with
    | .emit j =>
      match getThm? rp.tables j with
      | some (th,d) => k.emit (.thm th d)
      | none => k
    | .label j n =>
      match getThm? rp.tables j, getName? rp.tables n with
      | some (th,d),some name => k.label j name (.thm th d)
      | _,_ => k
    | _ => k
  else k

theorem emit_commits {rp : Replay} {h : BNat} {th : HThm} {deps : Ids}
    (read : getThm? rp.tables h = some (th,deps)) (k : Kept) :
    ∃ after, StepRel rp (.emit h) (.continue after) ∧
      capture k rp (.emit h) after = k.emit (.thm th deps) ∧
      after.book.emitted = .cons th rp.book.emitted := by
  refine ⟨_,.ok ?_ (.emit read),?_,rfl⟩
  · rw [validate,vUse]
    unfold getThm? at read
    split at read
    · rename_i _ _ present
      rw [present]
    · contradiction
  · simp [commitOk,capture,read]

theorem label_commits {rp : Replay} {h n : BNat} {th : HThm} {deps : Ids} {name : Str}
    (read : getThm? rp.tables h = some (th,deps)) (nm : getName? rp.tables n = some name)
    (k : Kept) :
    ∃ after, StepRel rp (.label h n) (.continue after) ∧
      capture k rp (.label h n) after = k.label h name (.thm th deps) ∧
      after.book.labels = .cons h name rp.book.labels := by
  refine ⟨_,.ok ?_ (.label nm),?_,rfl⟩
  · rw [validate,vUse,vName]
    unfold getThm? at read
    unfold getName? at nm
    split at read
    · rename_i _ _ present
      split at nm
      · rename_i _ named
        rw [present,named]
        rfl
      · contradiction
    · contradiction
  · simp [commitOk,capture,read,nm]

theorem commit_drop {rp : Replay} {h : BNat} (ok : vDrop rp.tables.thms h = .valid) (k : Kept) :
    ∃ after, StepRel rp (.dropThm h) (.continue after) ∧
      capture k rp (.dropThm h) after = k ∧
      vUse after.tables.thms h = .invalid .droppedRef := by
  refine ⟨_,.ok ok (.dropThm),by simp [capture],?_⟩
  change vUse (tableSet rp.tables.thms h .dropped) h = _
  rw [vUse,tableGet_tableSet,ite_eq_left rfl]

end Mettapedia.Languages.HOLLight.ReplayOccupancy
