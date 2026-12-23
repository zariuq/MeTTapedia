module

public import Mettapedia.Validation.Lean.PeTTa.DeferredCalls
public import Mettapedia.Machines.SliceSupport
public import Mettapedia.GSLT.Dynamics.RegionReuse

/-!
# An executable guard for reuse of a deferred PeTTa image

Record the relative position, including absence, of each distinct
local in the source. A mask for a change of scope is sufficient to
skip exact checks on disjoint lanes. On overlap the certificate has
the exact coordinates needed to decide whether to reuse the image.
The frame depth can change even when no old level has changed.

Graph identity is local to the same table and its extensions. A typed
reading still requires the new scope to satisfy the template judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa.Terms.Deferred.Admission

open Mettapedia.Machines ReadOnlyQuery SparseOccupancy SupportWord
open Mettapedia.Machines.Delayed
open BindingTrees.Abstraction (Frame mentions)
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability.Reuse (safe)

/-- Distinct local keys can be collected at construction of a node, by
union of its child summaries. A binder still has both of its fields. -/
def locals : Tree → List Key
  | .leaf (.localAt n ty) => [(n,ty)]
  | .leaf _ => []
  | .fork _ a b => locals a ∪ locals b

theorem distinct (x : Tree) : (locals x).Nodup := by
  induction x with
  | leaf l => cases l <;> simp [locals]
  | fork _ _ _ _ right => exact List.Nodup.union _ right

theorem membership (x : Tree) (k : Key) :
    k ∈ locals x ↔ mentions k (encode x) = true := by
  induction x with
  | leaf l =>
    cases l <;> simp [locals,encode,atom,BindingTrees.Abstraction.free,
      mentions,BindingTrees.Abstraction.mentionsFields]
  | fork j x y l r =>
    simp [locals,encode,branch,mentions,BindingTrees.Abstraction.mentionsFields,l,r]

structure Receipt where
  reads : ReadOnlyQuery.Reads Key (Option Nat)
  word : Word

variable (lane : Lane Key)

def capture (x : Tree) (F : Frame Key) : Receipt :=
  let reads := samples F.place (locals x)
  ⟨reads,footprint lane reads⟩

def accepts (r : Receipt) (dirty : Word) (G : Frame Key) : Bool :=
  if separated r.word dirty then true else checkReads G.place r.reads

variable {F G : Frame Key} {ks ls common : List Key} {dirty : Word} {x : Tree}

theorem exact_test (change : Changes lane F.place G.place dirty) :
    accepts (capture lane x F) dirty G = true ↔ Agree x F G := by
  have readings : Agrees G.place (samples F.place (locals x)) ↔ Agree x F G := by
    rw [agrees_samples_iff]
    exact ⟨fun h k used => (h k ((membership x k).mpr used)).symm,
      fun h k used => (h k ((membership x k).mp used)).symm⟩
  unfold accepts
  split
  · rename_i clear
    have old := (agrees_samples_iff F.place F.place (locals x)).mpr (fun _ _ => rfl)
    exact iff_of_true rfl (readings.mp (untouched lane change old clear))
  · exact (checkReads_iff _ _).trans readings

private theorem absent {k : Key} {keys : List Key} (miss : k ∉ keys) :
    BindingTrees.Abstraction.find k keys = none := by
  cases h : BindingTrees.Abstraction.find k keys with
  | none => rfl
  | some i => exact (miss (List.mem_of_getElem? (BindingTrees.Abstraction.find_slot h))).elim

/-- Kept innermost slots have the same indices. All differences must
come from one of the two remaining tails, including any shadowing. -/
theorem tails (before : F.Represents (common ++ ks)) (after : G.Represents (common ++ ls)) :
    Changes lane F.place G.place (summarize lane ks ||| summarize lane ls) := by
  intro k changed
  apply Covers.union (covers lane ks) (covers lane ls) k
  by_contra outside
  obtain ⟨left,right⟩ := not_or.mp outside
  apply changed
  rw [before.locate,after.locate,BindingTrees.Abstraction.find_append,
    BindingTrees.Abstraction.find_append,absent left,absent right]

/-- At the shared query interface, the test accepts the largest safe
set of old replies on closed sources. Only the new frame is queried. -/
def image (F : Frame Key) (x : Tree) := delay 0 x F

theorem maximal (small : x.extent ≤ 0) (before : F.Represents ks)
    (after : G.Represents ls) (change : Changes lane F.place G.place dirty) :
    (⟨x,image F x⟩ : Sigma fun _ : Tree => Tree) ∈
        safe image (fun _ => image G) Set.univ Set.univ ↔
      accepts (capture lane x F) dirty G = true := by
  rw [exact_test lane change,Agree,← (delay_ok small).reuse before after]
  constructor
  · intro retained
    exact (retained (Set.mem_univ _) F (Set.mem_univ _) rfl).symm
  · intro eq _ _ _ _
    exact eq.symm

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (Program)
open Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open Mettapedia.Languages.MeTTa.PeTTa.Serial (Invokes)
open Abstraction (Slot)

variable {h j : Heap} {p : Program} {s t : State} {i out : Nat}
  {value : Atom} {v : Slot} {xs : List Slot}
  {Γ : Scope.Context} {e : Mettapedia.Languages.Lean.Spec.Expr}

/-- The current call can allocate further nodes. Its returned identifier
equals the old one exactly when the pre-call guard accepts. -/
theorem invocation (code : Closing.Code p) (memory : Memory p substitution s h)
    (target : Read h.nodes v.id v.tree) (source : Read h.nodes i x)
    (old : Entry h.nodes i F out) (rep : F.Represents ks)
    (change : Changes lane F.place (Frame.empty.enter [key v]).place dirty)
    (call : Invokes p s "kernel:image" [closeOp v.level v.id,number i] t [value]) :
    ∃ j, Growth p substitution s h t j ∧
      (accepts (capture lane x F) dirty (Frame.empty.enter [key v]) = true ↔
        value = number out) := by
  have prior := old
  obtain ⟨y,b,read,ok,_⟩ := old
  cases source.unique read memory.toStore
  obtain ⟨j,o,grow,rfl,_,result⟩ := close_call code memory target source ok call
  refine ⟨j,grow,?_⟩
  rw [exact_test lane change,Intern.number_inj,eq_comm]
  exact ((prior.more grow.nodes).same_id result grow.memory.toStore
    (source.more grow.nodes) rep (Frame.from_names _)).symm

/-- A new typed use can read the original identifier in the larger graph.
The certificate determines the identifier. The scope judgment determines
what that identifier means at this use. -/
theorem typed {law : ImageLaw} (growth : Growth p law s h t j)
    (source : Read h.nodes i x) (old : Entry h.nodes i F out) (rep : F.Represents ks)
    (change : Changes lane F.place (Frame.empty.enter (xs.map key)).place dirty)
    (yes : accepts (capture lane x F) dirty (Frame.empty.enter (xs.map key)))
    (scope : Abstraction.Template j Γ xs x e) :
    Denotes j Γ xs.length (number out) e := by
  have reuse := ((old.more growth.nodes).exact_reuse growth.memory.toStore
    (source.more growth.nodes) rep (Frame.from_names (xs.map key))).mpr
      ((exact_test lane change).mp yes)
  exact reuse.typed growth.memory.toStore (source.more growth.nodes) scope

namespace Controls

/-- One local occurs both outside and inside the binder. -/
def term : Tree :=
  .fork .lam (.leaf (.localAt 2 11))
    (.fork .app (.leaf (.bound 0)) (.leaf (.localAt 2 11)))

def distinctLanes : Lane Key := fun k => ⟨k.1 % 64, Nat.mod_lt _ (by decide)⟩
def oneLane : Lane Key := fun _ => 0
def old : Frame Key := Frame.empty.enter [(2,11)]
def extra : Frame Key := Frame.empty.enter [(2,11),(3,12)]
def deeper : Frame Key := Frame.empty.enter [(3,12),(2,11)]
def added (l : Lane Key) := summarize l [(3,12)]

theorem collision :
    (capture oneLane term old).reads = [((2,11),some 0)] ∧
    separated (capture distinctLanes term old).word (added distinctLanes) = true ∧
    separated (capture oneLane term old).word (added oneLane) = false ∧
    accepts (capture oneLane term old) (added oneLane) extra = true ∧
    image old term = image extra term := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  exact ((delay_ok (x := term) (by decide +kernel)).reuse
    (Frame.from_names [(2,11)]) (Frame.from_names [(2,11),(3,12)])).mpr
      ((exact_test oneLane (tails oneLane (common := [(2,11)]) (ks := []) (ls := [(3,12)])
        (Frame.from_names _) (Frame.from_names _))).mp (by decide +kernel))

theorem shifting :
    old.level (2,11) = deeper.level (2,11) ∧
    old.place (2,11) ≠ deeper.place (2,11) ∧
    accepts (capture distinctLanes term old) (added distinctLanes) deeper = true ∧
    ¬ Changes distinctLanes old.place deeper.place (added distinctLanes) ∧
    accepts (capture distinctLanes term old)
      (summarize distinctLanes [(2,11),(3,12)]) deeper = false ∧
    image old term ≠ image deeper term := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,nofun⟩
  intro unsound
  have wrong := unsound (2,11) (by decide +kernel)
  exact Bool.false_ne_true wrong

theorem type_reference_matters :
    let other := Frame.empty.enter [(2,12)]
    accepts (capture oneLane term old) (bit 0) other = false ∧
      image old term ≠ image other term := by
  exact ⟨by decide +kernel,nofun⟩

end Controls

end Mettapedia.Validation.Lean.PeTTa.Terms.Deferred.Admission
