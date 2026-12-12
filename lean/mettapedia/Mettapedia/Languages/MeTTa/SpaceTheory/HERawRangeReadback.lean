module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

@[expose] public section

/-!
# Source-ordered readback of an HE range return

The initial range chain inherits the caller's names. At resumption the
new function wrapper also receives the reached chain's names, but the
native instruction has already copied the earlier scope. Each return
therefore reads through its own saved scope. The private chain bindings
are separate from the ordinary binding frame.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Spec.Eval.Entry (Value)
open HERawFunctionFrames (Chain WrapperFrame plan shared fill wrapperScope)
open HERawEquationEntry (Call)

theorem generated_chain_has_its_original_names (names : Names) (call : Call) (space token : GroundedValue)
    (outside : List String) (name : String) :
    name ∈ (chain names call space token (enclosingNames outside call space)).scope ↔
      name ∈ enclosingNames outside call space := by
  simp only [chain,List.mem_append]
  constructor
  · rintro (already | fromOperand)
    · exact already
    · have used := (List.mem_filter.mp fromOperand).1
      have input : name ∈ atomVariables call.reduced.erase := by
        simpa [evalOperand,Value.erase,atomVariables,atomListVariables] using used
      simp [enclosingNames,Value.erase,atomVariables,atomListVariables,input]
  · exact Or.inl

theorem return_native_frame_names (args : Args) : atomVariables args.returnNativeFrame.erase = args.scope := by
  simp [Args.returnNativeFrame,Args.nativeArguments,Args.scope,Value.erase,atomVariables,atomListVariables]

structure ReturnLayout where
  chain : Chain
  functionScope : List String
  nativeScope : List String
  invocationScope : List String

def Resumption.layout (resumed : Resumption) (original reached : List String) : ReturnLayout :=
  let template := returnAtom (.var resumed.returned)
  let function := Value.expression .active [.symbol "function",resumed.args.returnNativeInstruction resumed.token]
  let returned : Chain := ⟨resumed.returned,template,original ++ shared function template,.active⟩
  ⟨returned,returned.scope ++ reached,returned.scope ++ resumed.args.scope,original ++ returned.scope⟩

/-- The syntax retains the original scope, while the live address
supplies the names accumulated by the waiting chain. -/
def reachedReadback (saved : Chain) (scopes : HERawFunctionFrames.SharedScopes) (address : Nat)
    (value : Value) : Option (Resumption × ReturnLayout) := do
  let reached ← scopes[address]?
  let resumed ← resumeResumption saved value
  return (resumed,resumed.layout saved.scope reached)

theorem reached_readback_exact {saved : Chain} {scopes : HERawFunctionFrames.SharedScopes} {address : Nat}
    {value : Value} {resumed : Resumption} {layout : ReturnLayout} :
    reachedReadback saved scopes address value = some (resumed,layout) ↔
      ∃ reached, scopes[address]? = some reached ∧ resumeResumption saved value = some resumed ∧
        layout = resumed.layout saved.scope reached := by
  constructor
  · intro ready
    obtain ⟨reached,available,later⟩ := Option.bind_eq_some_iff.mp ready
    obtain ⟨actual,decoded,same⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
    exact ⟨reached,available,decoded,rfl⟩
  · rintro ⟨reached,available,decoded,rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨reached,available,Option.bind_eq_some_iff.mpr ⟨resumed,decoded,rfl⟩⟩

/-- Name inheritance changes the saved function, not the chain below
it or the native instruction's already captured variable set. -/
theorem return_layout_is_installed (resumed : Resumption) (original reached : List String) :
    let layout := resumed.layout original reached
    let native := resumed.args.returnNativeInstruction resumed.token
    let before := plan .throughFunctions original (resumedTemplate resumed.args resumed.returned resumed.token) []
    before = ⟨.pending native,[.function .active layout.chain.scope,.chain layout.chain]⟩ ∧
      (before.inheritNearest original reached).2 =
        ⟨.pending native,[.function .active layout.functionScope,.chain layout.chain]⟩ ∧
      layout.nativeScope = wrapperScope original before.frames ++ atomVariables resumed.args.returnNativeFrame.erase := by
  dsimp only
  have opening : plan .throughFunctions original (resumedTemplate resumed.args resumed.returned resumed.token) [] =
      ⟨.pending (resumed.args.returnNativeInstruction resumed.token),
        [.function .active (resumed.layout original reached).chain.scope,.chain (resumed.layout original reached).chain]⟩ :=
    resumed_installs_native resumed.args resumed.returned resumed.token original
  rw [opening,return_native_frame_names]
  exact ⟨rfl,rfl,rfl⟩

def ReturnLayout.checkedChild (layout : ReturnLayout) (args : Args) (name : String) : Chain :=
  let template := returnAtom (.var name)
  ⟨name,template,layout.nativeScope ++ shared args.mettaInstruction template,.active⟩

theorem checked_child_is_installed (layout : ReturnLayout) (args : Args) (name : String)
    (checks : args.shortcut = none) :
    plan .throughFunctions layout.nativeScope (args.nativeResult name) [] =
      ⟨.pending args.mettaInstruction,[.chain (layout.checkedChild args name)]⟩ :=
  native_check_installs_metta args name layout.nativeScope checks

/-- Projection can be performed on the child of an explicit `return`:
the constant head contributes no names or mark changes. -/
theorem exit_return_atom (frame : RawBindingScopeExit.Frame) (visible : RawBindingScopeExit.Visibility)
    (schedule : RawBindingScopeExit.Schedule) (value : Value) :
    RawBindingScopeExit.exit frame visible schedule (returnAtom value) =
      (RawBindingScopeExit.exit frame visible schedule value).map (fun pair => (returnAtom pair.1,pair.2)) := by
  unfold RawBindingScopeExit.exit
  by_cases complete : RawBindingScopeExit.complete frame visible schedule
  · simp only [ite_eq_left complete]
    cases RawBindingScopeExit.retire schedule.removals frame with
    | none => rfl
    | some retired =>
      simp [returnAtom,RawBindingScopeExit.expose,Value.substitute,Value.rebuildStatus]
  · simp only [ite_eq_right complete,Option.map_none]

inductive ReturnAction where
  | expose (scope : List String)
  | fillPrivate (binder : String)

def ReturnLayout.finishWord (layout : ReturnLayout) (native : List String) : List ReturnAction :=
  [.expose native,.expose layout.functionScope,.expose layout.chain.scope,
    .fillPrivate layout.chain.binder,.expose layout.invocationScope]

/-- A sentinel or literal stopped result returns through the native
call and its wrappers without entering the range `metta`. -/
def ReturnLayout.shortcutWord (layout : ReturnLayout) : List ReturnAction := layout.finishWord layout.nativeScope

/-- The checked result first returns through its private inner chain.
Resuming that chain extends the waiting native handler before it runs. -/
def ReturnLayout.checkedWord (layout : ReturnLayout) (args : Args) (name : String) : List ReturnAction :=
  let child := layout.checkedChild args name
  [.expose child.scope,.fillPrivate child.binder] ++ layout.finishWord (layout.nativeScope ++ child.scope)

structure CheckAllocation where
  binder : String
  supply : TypeReadSupply.Supply

def checkProtectedNames (before : TypeReadSupply.Supply) (layout : ReturnLayout) (frame : RawBindingScopeExit.Frame) :
    List String :=
  protectRepresentatives frame
    (layout.chain.binder :: (layout.nativeScope ++ layout.functionScope ++ layout.invocationScope ++
      RawBindingScopeExit.names frame ++
      frame.flatMap (fun group => group.payload.toList.flatMap (fun value => atomVariables value.erase)) ++ before.used))

/-- The ordinary native return allocates a private child binder before
the pending `metta` reaches its depth check. Stopped results do not
take this allocation path. -/
def allocateCheck (before : TypeReadSupply.Supply) (layout : ReturnLayout) (frame : RawBindingScopeExit.Frame) : CheckAllocation :=
  let forbidden := checkProtectedNames before layout frame
  let name := instanceName forbidden ["ret"] before.next "ret"
  ⟨name,⟨name :: forbidden,before.next + 1⟩⟩

theorem allocated_check_is_private (before : TypeReadSupply.Supply) (layout : ReturnLayout) (frame : RawBindingScopeExit.Frame) :
    let checked := allocateCheck before layout frame
    checked.binder ∉ checkProtectedNames before layout frame ∧
      checked.supply.used = checked.binder :: checkProtectedNames before layout frame ∧ checked.supply.next = before.next + 1 :=
  ⟨instanceName_not_mem _ _ _ _,rfl,rfl⟩

abbrev Reply := Value × RawBindingScopeExit.Frame

/-- Actual scope exits use their own legal name traversal. A missing or
cyclic private read leaves the particular template occurrence in place. -/
inductive Readback : List ReturnAction → Reply → Reply → Prop where
  | done (result : Reply) : Readback [] result result
  | expose {scope rest frame value projected kept result schedule} :
      RawBindingScopeExit.Exits frame scope.contains schedule value projected kept →
      Readback rest (projected,kept) result →
      Readback (.expose scope :: rest) (value,frame) result
  | fill {name rest value frame result} :
      Readback rest (resultSlot name value,frame) result →
      Readback (.fillPrivate name :: rest) (value,frame) result

def ReturnAction.fixes (value : Value) (frame : RawBindingScopeExit.Frame) : ReturnAction → Prop
  | .expose scope => ∀ name ∈ RawBindingScopeExit.names frame, name ∈ scope
  | .fillPrivate name => name ∉ atomVariables value.erase

def ReturnAction.fixes? (value : Value) (frame : RawBindingScopeExit.Frame) : ReturnAction → Bool
  | .expose scope => (RawBindingScopeExit.names frame).all scope.contains
  | .fillPrivate name => !(atomVariables value.erase).contains name

theorem ReturnAction.fixes_exact (value : Value) (frame : RawBindingScopeExit.Frame) (step : ReturnAction) :
    step.fixes? value frame = true ↔ step.fixes value frame := by
  cases step <;> simp [ReturnAction.fixes?,ReturnAction.fixes,List.all_eq_true]

/-- A shortcut through the readback is valid only when the omitted
scopes and private assignments actually preserve the reached result. -/
theorem readback_of_retained_frame {word : List ReturnAction} {value : Value} {frame : RawBindingScopeExit.Frame}
    (preserve : ∀ step ∈ word, step.fixes value frame) : Readback word (value,frame) (value,frame) := by
  induction word with
  | nil => exact .done _
  | cons first rest ih =>
    have tail := ih fun step present => preserve step (List.mem_cons_of_mem _ present)
    have fixed := preserve first List.mem_cons_self
    cases first with
    | expose scope =>
      have visible : ∀ name ∈ RawBindingScopeExit.names frame, scope.contains name = true :=
        fun key member => List.contains_iff_mem.mpr (fixed key member)
      let schedules : RawBindingScopeExit.Schedule := ⟨RawBindingScopeExit.names frame,[]⟩
      have complete : RawBindingScopeExit.complete frame scope.contains schedules := by
        refine ⟨?_,fun _ found => found⟩
        have noneDepart : (RawBindingScopeExit.names frame).filter (fun name => !scope.contains name) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro member found
          have inScope : member ∈ scope := fixed member found
          simp [inScope]
        rw [noneDepart]
        exact .nil
      exact .expose ((RawBindingScopeExit.exits_retaining_all_iff visible).mpr ⟨complete,rfl,rfl⟩) tail
    | fillPrivate name => exact .fill (by rw [result_slot_of_fresh name value fixed]; exact tail)

theorem readback_keeps_the_whole_result {word : List ReturnAction} {source result : Reply}
    (read : Readback word source result)
    (preserve : ∀ step ∈ word, step.fixes source.1 source.2) : result = source := by
  induction read with
  | done returned => rfl
  | @expose scope rest current term projected kept result schedule first more ih =>
    have fixed := preserve (.expose scope) List.mem_cons_self
    have visible : ∀ name ∈ RawBindingScopeExit.names current, scope.contains name = true :=
      fun key member => List.contains_iff_mem.mpr (fixed key member)
    obtain ⟨_,rfl,rfl⟩ := (RawBindingScopeExit.exits_retaining_all_iff visible).mp first
    exact ih fun step present => preserve step (List.mem_cons_of_mem _ present)
  | @fill name rest term current result more ih =>
    have fixed := preserve (.fillPrivate name) List.mem_cons_self
    rw [result_slot_of_fresh name term fixed] at ih
    exact ih fun step present => preserve step (List.mem_cons_of_mem _ present)

theorem readback_of_fixed_word {word : List ReturnAction} {value : Value} {frame : RawBindingScopeExit.Frame}
    (checked : word.all (ReturnAction.fixes? value frame) = true) : Readback word (value,frame) (value,frame) :=
  readback_of_retained_frame fun step present =>
    (step.fixes_exact value frame).mp (List.all_eq_true.mp checked step present)

#print axioms generated_chain_has_its_original_names
#print axioms reached_readback_exact
#print axioms return_layout_is_installed
#print axioms checked_child_is_installed
#print axioms allocated_check_is_private
#print axioms exit_return_atom
#print axioms readback_of_retained_frame
#print axioms readback_keeps_the_whole_result

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

end
