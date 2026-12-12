module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry

@[expose] public section

/-!
# Function and chain frames on a raw activation

Installation descends into the child of a chain before the first atom is
exposed to the call's scope. The chain frame keeps the template untouched.
When a child returns, its own scope exit precedes the binder substitution.
The installed continuation inherits the departing chain's visible names.
The function delimiter then unwraps `return`, resumes embedded work, or
produces the source NoReturn diagnostic; these are not type-cast decisions.
-/

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value Status)
open Spec.Eval.Minimal (embeddedInstruction)

structure Chain where
  binder : String
  template : Value
  scope : List String
  status : Status := .active

def Chain.savedAtom (saved : Chain) : Value :=
  .expression saved.status [.symbol "chain",.symbol "%Nested%",.var saved.binder,saved.template]

/-- A parent subject can be a saved atom, the reached binding capture,
or a known absence of a parent. Known absence is not an unresolved
reference. -/
inductive SavedParent where
  | fixed (value : Value)
  | capture (surplus : List Value := [])
  | unparented

/-- Distinct invocation occurrences allocate distinct scopes. Sibling
continuations of one invocation keep the same address. -/
abbrev SharedScopes := List (List String)

def SharedScopes.inherit (scopes : SharedScopes) (address : Nat) (names : List String) : SharedScopes :=
  scopes.modify address (· ++ names)

theorem SharedScopes.inherit_here (scopes : SharedScopes) (address : Nat) (names : List String) :
    (scopes.inherit address names)[address]? = scopes[address]?.map (· ++ names) := by
  induction scopes generalizing address with
  | nil => cases address <;> rfl
  | cons first rest ih =>
    cases address with
    | zero => rfl
    | succ i => exact ih i

theorem SharedScopes.inherit_elsewhere (scopes : SharedScopes) {address other : Nat} (different : other ≠ address)
    (names : List String) : (scopes.inherit address names)[other]? = scopes[other]? := by
  induction scopes generalizing address other with
  | nil => cases address <;> cases other <;> rfl
  | cons first rest ih =>
    cases address <;> cases other <;> simp_all [SharedScopes.inherit,List.modify]

theorem SharedScopes.append_opens_at_length (scopes : SharedScopes) (names : List String) :
    (scopes ++ [names])[scopes.length]? = some names := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

inductive Finish where
  | functionResult (status : Status := .active)
  | callResult (invocation : Value) (address : Nat)
  | rangeResult (saved : Chain) (address : Nat)
  /-- A delimited operand whose enclosing source stack is not stored in
  this cursor. A known depth is the absolute depth of its waiting handler. -/
  | operandResult (parent : Option SavedParent := none) (sourceDepth : Option Nat := none)
  | root

def Finish.isFunction : Finish → Bool
  | .functionResult _ => true
  | _ => false

/-- The two direct return handlers. A range chain first fills its saved
template, rather than forwarding the result directly. -/
def Finish.hasHandler : Finish → Bool
  | .functionResult _ | .callResult .. => true
  | _ => false

theorem Finish.handler_of_function {finish : Finish} (function : finish.isFunction = true) :
    finish.hasHandler = true := by
  cases finish with
  | functionResult _ => rfl
  | callResult _ _ | rangeResult _ _ | operandResult _ _ | root => cases function

def Finish.isOperand : Finish → Bool
  | .operandResult .. | .root => true
  | _ => false

theorem Finish.function_not_operand {finish : Finish} (function : finish.isFunction = true) :
    finish.isOperand = false := by
  cases finish with
  | functionResult _ => rfl
  | callResult _ _ | rangeResult _ _ | operandResult _ _ | root => cases function

def Finish.isRoot : Finish → Bool
  | .root => true
  | _ => false

def Finish.sharedScope : Finish → Option Nat
  | .callResult _ address | .rangeResult _ address => some address
  | _ => none

def Finish.savedParent : Finish → Option SavedParent
  | .functionResult status => some (.fixed (.expression status [.symbol "function",.symbol "%Nested%"]))
  | .callResult invocation _ => some (.fixed invocation)
  | .rangeResult saved _ => some (.fixed saved.savedAtom)
  | .operandResult parent _ => parent
  | .root => some .unparented

structure Cursor where
  atom : Value
  outside : List String
  chains : List Chain
  finish : Finish := .functionResult

def enclosing (outside : List String) : List Chain → List String
  | [] => outside
  | first :: _ => first.scope

def Cursor.scope (current : Cursor) : List String := enclosing current.outside current.chains

def Cursor.atRoot (current : Cursor) : Bool := current.finish.isRoot && current.chains.isEmpty

def Cursor.reachedOutside (cursor : Cursor) (shared : SharedScopes) : Option (List String) :=
  match cursor.finish.sharedScope with
  | some address => shared[address]?
  | none => some cursor.outside

def Cursor.returnScope (cursor : Cursor) (shared : SharedScopes) : Option (List String) :=
  match cursor.chains with
  | first :: _ => some first.scope
  | [] => cursor.reachedOutside shared

/-- A finished root is read at publication, without a return to a
parent scope. A chain still waiting in this cursor is a real parent.
A shared invocation reads its scope when the child actually returns. -/
def Cursor.Exits (cursor : Cursor) (shared : SharedScopes) (frame : RawBindingScopeExit.Frame)
    (schedule : RawBindingScopeExit.Schedule) (value projected : Value) (kept : RawBindingScopeExit.Frame) : Prop :=
  if cursor.atRoot then projected = value ∧ kept = frame
  else match cursor.returnScope shared with
    | some scope => RawBindingScopeExit.Exits frame scope.contains schedule value projected kept
    | none => False

theorem Cursor.root_exit_exact {cursor : Cursor} (atRoot : cursor.atRoot = true)
    {shared : SharedScopes}
    {frame kept : RawBindingScopeExit.Frame} {schedule : RawBindingScopeExit.Schedule} {value projected : Value} :
    cursor.Exits shared frame schedule value projected kept ↔ projected = value ∧ kept = frame := by
  simp [Cursor.Exits,atRoot]

def shared (nested template : Value) : List String :=
  (atomVariables nested.erase).filter (atomVariables template.erase).contains

inductive WrapperKind where
  | chain | function
  deriving DecidableEq

/-- The first syntactic action taken when installing a wrapper. A failed
wrapper keeps its entire authored subject and does not acquire a frame. -/
inductive Opening where
  | chain (status : Status) (nested : Value) (binder : String) (template : Value)
  | function (status : Status) (body : Value)
  | malformed (kind : WrapperKind)
  | primitive

def opening : Value → Opening
  | .expression status [.symbol "chain",nested,.var binder,template] => .chain status nested binder template
  | .expression status [.symbol "function",body@(.expression _ _)] => .function status body
  | .expression _ (.symbol "chain" :: _) => .malformed .chain
  | .expression _ (.symbol "function" :: _) => .malformed .function
  | _ => .primitive

/-- A wrapper head is selected even when its operands are malformed:
installation, not ordinary evaluation, gives the diagnostic. -/
inductive WrapperInput : Value → Prop where
  | chain {status tail} : WrapperInput (.expression status (.symbol "chain" :: tail))
  | function {status tail} : WrapperInput (.expression status (.symbol "function" :: tail))

theorem WrapperInput.embedded {input : Value} (wrapper : WrapperInput input) :
    embeddedInstruction input.erase = true := by
  cases wrapper <;> simp [Value.erase,embeddedInstruction]

theorem wrapper_input_iff (input : Value) : WrapperInput input ↔ opening input ≠ .primitive := by
  constructor
  · intro wrapper
    cases wrapper <;> (unfold opening; split <;> simp_all)
  · intro wrapper
    unfold opening at wrapper
    split at wrapper
    · exact .chain
    · exact .function
    · exact .chain
    · exact .function
    · exact (wrapper rfl).elim

private theorem chain_child_smaller {input nested template : Value} {status : Status} {binder : String}
    (opened : opening input = .chain status nested binder template) : sizeOf nested < sizeOf input := by
  unfold opening at opened
  split at opened <;> cases opened
  simp_wf
  omega

private theorem function_child_smaller {input body : Value} {status : Status}
    (opened : opening input = .function status body) : sizeOf body < sizeOf input := by
  unfold opening at opened
  split at opened <;> cases opened
  simp_wf
  omega

/-- Frames are stored nearest first. Installation puts a hole in the
saved wrapper; it never substitutes into a saved chain template. -/
inductive WrapperFrame where
  | chain (saved : Chain)
  | function (status : Status) (scope : List String)

def WrapperFrame.scope : WrapperFrame → List String
  | .chain saved => saved.scope
  | .function _ scope => scope

def WrapperFrame.savedAtom : WrapperFrame → Value
  | .chain saved => saved.savedAtom
  | .function status _ => .expression status [.symbol "function",.symbol "%Nested%"]

def WrapperFrame.inherit (names : List String) : WrapperFrame → WrapperFrame
  | .chain saved => .chain {saved with scope := saved.scope ++ names}
  | .function status scope => .function status (scope ++ names)

@[simp] theorem WrapperFrame.inherited_scope (names : List String) (saved : WrapperFrame) :
    (saved.inherit names).scope = saved.scope ++ names := by cases saved <;> rfl

@[simp] theorem WrapperFrame.inherited_atom (names : List String) (saved : WrapperFrame) :
    (saved.inherit names).savedAtom = saved.savedAtom := by cases saved <;> rfl

def wrapperScope (outside : List String) : List WrapperFrame → List String
  | [] => outside
  | saved :: _ => saved.scope

def chainLayer (outside : List String) (frames : List WrapperFrame) (status : Status)
    (nested : Value) (binder : String) (template : Value) : WrapperFrame :=
  .chain ⟨binder,template,wrapperScope outside frames ++ shared nested template,status⟩

inductive InstalledLeaf where
  | pending (value : Value)
  | rejected (kind : WrapperKind) (subject : Value)

structure Installation where
  leaf : InstalledLeaf
  frames : List WrapperFrame

/-- Chain execution extends the scope of the nearest parent of the newly
installed leaf. Its saved syntax, the leaf, and farther parents are kept. -/
def Installation.inheritNearest (outside names : List String) (installed : Installation) : List String × Installation :=
  match installed.frames with
  | [] => (outside ++ names,installed)
  | first :: older => (outside,{installed with frames := first.inherit names :: older})

theorem Installation.inherit_nearest_scope (outside names : List String) (installed : Installation) :
    let after := installed.inheritNearest outside names
    wrapperScope after.1 after.2.frames = wrapperScope outside installed.frames ++ names := by
  rcases installed with ⟨leaf,frames⟩
  cases frames with
  | nil => rfl
  | cons first older => exact WrapperFrame.inherited_scope names first

theorem Installation.inherit_keeps_saved_atoms (outside names : List String) (installed : Installation) :
    (installed.inheritNearest outside names).2.frames.map WrapperFrame.savedAtom =
      installed.frames.map WrapperFrame.savedAtom := by
  rcases installed with ⟨leaf,frames⟩
  cases frames with
  | nil => rfl
  | cons first older =>
    change (first.inherit names).savedAtom :: older.map WrapperFrame.savedAtom =
      first.savedAtom :: older.map WrapperFrame.savedAtom
    rw [WrapperFrame.inherited_atom]

theorem Installation.inherit_keeps_older_frames (outside names : List String) (installed : Installation) :
    (installed.inheritNearest outside names).2.frames.tail = installed.frames.tail := by
  rcases installed with ⟨leaf,frames⟩
  cases frames <;> rfl

theorem Installation.inherit_keeps_leaf (outside names : List String) (installed : Installation) :
    (installed.inheritNearest outside names).2.leaf = installed.leaf := by
  rcases installed with ⟨leaf,frames⟩
  cases frames <;> rfl

/-- A chain transfers its names to the nearest parent of the newly
installed leaf, if there is one. There is no exterior scope to edit
once a chain resumption reaches a bare root. -/
def Installation.inheritAtReturn (installed : Installation) (finish : Finish) (outside names : List String) :
    List String × Installation :=
  if (finish.isRoot || finish.sharedScope.isSome) && installed.frames.isEmpty then (outside,installed)
  else installed.inheritNearest outside names

theorem Installation.inherit_at_return_scope (installed : Installation) (finish : Finish) (outside names : List String) :
    let after := installed.inheritAtReturn finish outside names
    wrapperScope after.1 after.2.frames =
      if (finish.isRoot || finish.sharedScope.isSome) && installed.frames.isEmpty then wrapperScope outside installed.frames
      else wrapperScope outside installed.frames ++ names := by
  unfold Installation.inheritAtReturn
  split
  · rfl
  · exact installed.inherit_nearest_scope outside names

theorem Installation.inherit_at_return_preserves_frames (installed : Installation) (finish : Finish)
    (outside names : List String) :
    (installed.inheritAtReturn finish outside names).2.frames.length = installed.frames.length := by
  unfold Installation.inheritAtReturn
  split
  · rfl
  · simpa only [List.length_map] using congrArg List.length (installed.inherit_keeps_saved_atoms outside names)

def Installation.inheritShared (installed : Installation) (finish : Finish) (shared : SharedScopes)
    (names : List String) : SharedScopes :=
  match finish.sharedScope, installed.frames with
  | some address, [] => shared.inherit address names
  | _,_ => shared

/-- Installation may be factored at a function delimiter when that frame
is already represented by the enclosing typed activation. The complete
minimal entry uses `throughFunctions`; factoring does not change the
syntax or the order of chain frames in the prefix. -/
inductive InstallRegion where
  | throughFunctions | chainPrefix
  deriving DecidableEq

def plan (region : InstallRegion) (outside : List String) (input : Value) (frames : List WrapperFrame) : Installation :=
  match _found : opening input with
  | .chain status nested binder template =>
    plan region outside nested (chainLayer outside frames status nested binder template :: frames)
  | .function status body =>
    if region = .throughFunctions then
      plan region outside body (.function status (wrapperScope outside frames) :: frames)
    else ⟨.pending input,frames⟩
  | .malformed kind => ⟨.rejected kind input,frames⟩
  | .primitive => ⟨.pending input,frames⟩
termination_by sizeOf input
decreasing_by
  · exact chain_child_smaller _found
  · exact function_child_smaller _found

inductive Installs (region : InstallRegion) (outside : List String) : Value → List WrapperFrame → Installation → Prop where
  | descendChain {input nested template status binder frames reached} :
      opening input = .chain status nested binder template →
      Installs region outside nested (chainLayer outside frames status nested binder template :: frames) reached →
      Installs region outside input frames reached
  | descendFunction {input body status frames reached} :
      opening input = .function status body → region = .throughFunctions →
      Installs region outside body (.function status (wrapperScope outside frames) :: frames) reached →
      Installs region outside input frames reached
  | rejected {input kind frames} :
      opening input = .malformed kind →
      Installs region outside input frames ⟨.rejected kind input,frames⟩
  | suspendedFunction {input body status frames} :
      opening input = .function status body → region = .chainPrefix →
      Installs region outside input frames ⟨.pending input,frames⟩
  | pending {input frames} :
      opening input = .primitive → Installs region outside input frames ⟨.pending input,frames⟩

theorem Installs.exact {region : InstallRegion} {outside : List String} {input : Value} {frames : List WrapperFrame}
    {result : Installation} (source : Installs region outside input frames result) : plan region outside input frames = result := by
  induction source with
  | descendChain opened _ inner => rw [plan,opened]; exact inner
  | @descendFunction input body status frames reached opened enters _ inner =>
    rw [plan,opened]
    change (if region = .throughFunctions then
      plan region outside body (.function status (wrapperScope outside frames) :: frames)
      else ⟨.pending input,frames⟩) = reached
    rw [ite_eq_left enters]
    exact inner
  | rejected opened => rw [plan,opened]
  | suspendedFunction opened separated => subst region; rw [plan,opened]; simp only [reduceCtorEq, ite_false]
  | pending opened => rw [plan,opened]

theorem plan_installs (region : InstallRegion) (outside : List String) (input : Value) (frames : List WrapperFrame) :
    Installs region outside input frames (plan region outside input frames) := by
  rw [plan]
  cases seen : opening input with
  | chain status nested binder template =>
    exact .descendChain seen (plan_installs region outside nested
      (chainLayer outside frames status nested binder template :: frames))
  | function status body =>
    cases region with
    | throughFunctions => exact .descendFunction seen rfl (plan_installs .throughFunctions outside body
        (.function status (wrapperScope outside frames) :: frames))
    | chainPrefix => exact .suspendedFunction seen rfl
  | malformed _ => exact .rejected seen
  | primitive => exact .pending seen
termination_by sizeOf input
decreasing_by
  · exact chain_child_smaller seen
  · exact function_child_smaller seen

theorem plan_exact {region : InstallRegion} {outside : List String} {input : Value} {frames : List WrapperFrame}
    {result : Installation} : plan region outside input frames = result ↔ Installs region outside input frames result :=
  ⟨fun same => same ▸ plan_installs region outside input frames, Installs.exact⟩

theorem Installs.keeps_original_parents {region : InstallRegion} {outside : List String} {input : Value}
    {frames : List WrapperFrame} {result : Installation} (source : Installs region outside input frames result) :
    ∃ added, result.frames = added ++ frames := by
  induction source with
  | @descendChain _ nested template status binder frames _ _ _ ih =>
    obtain ⟨added, shape⟩ := ih
    exact ⟨added ++ [chainLayer outside frames status nested binder template],
      by simp only [shape,List.append_assoc,List.singleton_append]⟩
  | @descendFunction _ _ status frames _ _ _ _ ih =>
    obtain ⟨added, shape⟩ := ih
    exact ⟨added ++ [.function status (wrapperScope outside frames)],
      by simp only [shape,List.append_assoc,List.singleton_append]⟩
  | _ => exact ⟨[],rfl⟩

theorem Installs.rejected_subject_is_malformed {region : InstallRegion} {outside : List String} {input : Value}
    {frames : List WrapperFrame} {result : Installation} {kind : WrapperKind} {subject : Value}
    (source : Installs region outside input frames result) (failed : result.leaf = .rejected kind subject) :
    opening subject = .malformed kind := by
  induction source with
  | descendChain _ _ ih | descendFunction _ _ _ ih => exact ih failed
  | rejected opened => cases failed; exact opened
  | suspendedFunction | pending => cases failed

def WrapperKind.expected : WrapperKind → String
  | .chain => "(chain <nested> (: <var> Variable) <templ>)"
  | .function => "(function (: <body> Expression))"

def WrapperKind.diagnostic (kind : WrapperKind) (input : Value) (rendered : String) : Value :=
  .expression .active [.symbol "Error",input,.symbol ("expected: " ++ kind.expected ++ ", found: " ++ rendered)]

def chainFrames : List WrapperFrame → Option (List Chain)
  | [] => some []
  | .chain saved :: later => (chainFrames later).map (saved :: ·)
  | .function .. :: _ => none

def asChainFrames (saved : List Chain) : List WrapperFrame := saved.map WrapperFrame.chain

@[simp] theorem chainFrames_asChainFrames (saved : List Chain) : chainFrames (asChainFrames saved) = some saved := by
  induction saved with
  | nil => rfl
  | cons first rest ih =>
    change (chainFrames (asChainFrames rest)).map (first :: ·) = some (first :: rest)
    rw [ih]
    rfl

theorem wrapperScope_asChainFrames (outside : List String) (saved : List Chain) :
    wrapperScope outside (asChainFrames saved) = enclosing outside saved := by cases saved <;> rfl

def Installation.cursor (outside : List String) (planned : Installation) : Option Cursor :=
  match planned.leaf with
  | .pending value => (chainFrames planned.frames).map fun chains => ⟨value,outside,chains,.functionResult⟩
  | .rejected .. => none

def install (outside : List String) (input : Value) (saved : List Chain) : Option Cursor :=
  (plan .chainPrefix outside input (asChainFrames saved)).cursor outside

def Installation.rejection (outside : List String) (planned : Installation) : Option (WrapperKind × Cursor) :=
  match planned.leaf with
  | .pending _ => none
  | .rejected kind input =>
    (chainFrames planned.frames).map fun chains => (kind,⟨input,outside,chains,.functionResult⟩)

def installRejected (outside : List String) (input : Value) (saved : List Chain) : Option (WrapperKind × Cursor) :=
  (plan .chainPrefix outside input (asChainFrames saved)).rejection outside

theorem ready_installation_does_not_reject {outside : List String} {input : Value} {saved : List Chain}
    {reached : Cursor} (ready : install outside input saved = some reached) : installRejected outside input saved = none := by
  cases leaf : (plan .chainPrefix outside input (asChainFrames saved)).leaf with
  | pending _ => simp only [installRejected, Installation.rejection, leaf]
  | rejected _ _ => simp [install, Installation.cursor, leaf] at ready

theorem rejected_cursor_has_malformed_subject {outside : List String} {input : Value} {saved : List Chain}
    {kind : WrapperKind} {cursor : Cursor} (rejected : installRejected outside input saved = some (kind,cursor)) :
    opening cursor.atom = .malformed kind := by
  cases phase : (plan .chainPrefix outside input (asChainFrames saved)).leaf with
  | pending _ => simp [installRejected, Installation.rejection, phase] at rejected
  | rejected actual subject =>
    have issued := rejected
    simp only [installRejected, Installation.rejection, phase] at issued
    obtain ⟨layers,_,equation⟩ := Option.map_eq_some_iff.mp issued
    cases equation
    exact (plan_installs .chainPrefix outside input (asChainFrames saved)).rejected_subject_is_malformed phase

theorem chain_plan_projects (outside : List String) (input : Value) (frames : List WrapperFrame) (saved : List Chain)
    (projected : chainFrames frames = some saved) :
    ∃ installed, chainFrames (plan .chainPrefix outside input frames).frames = some installed := by
  rw [plan]
  cases seen : opening input with
  | chain status child binder template =>
    let layer := chainLayer outside frames status child binder template
    have witness : chainFrames (layer :: frames) =
        some (⟨binder,template,wrapperScope outside frames ++ shared child template,status⟩ :: saved) := by
      simp [layer,chainLayer,chainFrames,projected]
    exact chain_plan_projects outside child (layer :: frames) _ witness
  | function _ _ | malformed _ | primitive => exact ⟨saved,projected⟩
termination_by sizeOf input
decreasing_by exact chain_child_smaller seen

theorem chain_installation_is_ready_or_rejected (outside : List String) (input : Value) (saved : List Chain) :
    (∃ cursor, install outside input saved = some cursor) ∨
    (∃ kind cursor, installRejected outside input saved = some (kind,cursor)) := by
  obtain ⟨frames, shape⟩ := chain_plan_projects outside input (asChainFrames saved) saved (chainFrames_asChainFrames saved)
  cases phase : (plan .chainPrefix outside input (asChainFrames saved)).leaf with
  | pending value =>
    exact .inl ⟨⟨value,outside,frames,.functionResult⟩,by simp [install,Installation.cursor,phase,shape]⟩
  | rejected kind subject =>
    exact .inr ⟨kind,⟨subject,outside,frames,.functionResult⟩,
      by simp [installRejected,Installation.rejection,phase,shape]⟩

/-- A chain creates one private binding and substitutes it into the
template. The ordinary bindings are not overwritten, even if they contain
the same spelling. The raw full-read rule controls reopening of marks. -/
def fill (name : String) (value template : Value) : Value :=
  RawBindingReadout.materialize [(name,.assigned value)] template

theorem chain_child_installed (outside : List String) (saved : List Chain) (headState : Spec.Eval.Entry.Status)
    (nested template : Value) (binder : String) :
    install outside (.expression headState [.symbol "chain",nested,.var binder,template]) saved =
      install outside nested (⟨binder,template,enclosing outside saved ++ shared nested template,headState⟩ :: saved) := by
  unfold install
  rw [plan]
  change (plan .chainPrefix outside nested
      (chainLayer outside (asChainFrames saved) headState nested binder template :: asChainFrames saved)).cursor outside = _
  rw [chainLayer,wrapperScope_asChainFrames]
  rfl

inductive Terminal where
  | returned (value : Value)
  | runAgain (value : Value)
  | needsCapture

def noReturn (subject : Value) : Value := .expression .active [.symbol "Error",subject,.symbol "NoReturn"]

def completeWithParent (parent : Option SavedParent) (value : Value) : Terminal :=
  match value with
  | .expression _ [.symbol "return",returned] => .returned returned
  | other =>
    if embeddedInstruction other.erase then .runAgain other
    else
      match parent with
      | none | some .unparented => .returned (noReturn other)
      | some (.fixed saved) => .returned (noReturn saved)
      | some (.capture _) => .needsCapture

def completeFrom (parent : Option Value) (value : Value) : Terminal :=
  completeWithParent (parent.map SavedParent.fixed) value

def complete (caller : Atom) (value : Value) : Terminal := completeFrom (some (.ofAtom caller)) value

theorem completeFrom_noninstruction (parent : Option Value) {value : Value}
    (terminal : embeddedInstruction value.erase = false)
    (notReturn : ∀ result, value.erase ≠ .expression [.symbol "return",result]) :
    completeFrom parent value =
      .returned (.expression .active [.symbol "Error",parent.getD value,.symbol "NoReturn"]) := by
  unfold completeFrom completeWithParent
  split
  · rename_i _ result
    exact (notReturn result.erase (by simp [Value.erase])).elim
  · simp only [terminal, Bool.false_eq_true, ite_false]
    cases parent <;> rfl

theorem complete_capture_requests_the_reached_parent {value : Value}
    (terminal : embeddedInstruction value.erase = false)
    (notReturn : ∀ result, value.erase ≠ .expression [.symbol "return",result]) :
    completeWithParent (some .capture) value = .needsCapture := by
  unfold completeWithParent
  split
  · rename_i _ result
    exact (notReturn result.erase (by simp [Value.erase])).elim
  · simp only [terminal, Bool.false_eq_true, ite_false]

theorem complete_unparented_noninstruction {value : Value}
    (terminal : embeddedInstruction value.erase = false)
    (notReturn : ∀ result, value.erase ≠ .expression [.symbol "return",result]) :
    completeWithParent (some .unparented) value = .returned (noReturn value) := by
  unfold completeWithParent
  split
  · rename_i _ result
    exact (notReturn result.erase (by simp [Value.erase])).elim
  · simp only [terminal, Bool.false_eq_true, ite_false]

theorem complete_returns_without_reading_again (caller : Atom) (status : Spec.Eval.Entry.Status) (value : Value) :
    complete caller (.expression status [.symbol "return",value]) = .returned value := rfl

theorem complete_noninstruction (caller : Atom) {value : Value} (terminal : embeddedInstruction value.erase = false)
    (notReturn : ∀ result, value.erase ≠ .expression [.symbol "return",result]) :
    complete caller value = .returned (.ofAtom (Atom.error caller (.symbol "NoReturn"))) := by
  rw [complete, completeFrom_noninstruction (some (.ofAtom caller)) terminal notReturn]
  simp [Atom.error,Value.ofAtom]

#print axioms chain_child_installed
#print axioms complete_returns_without_reading_again
#print axioms complete_noninstruction
#print axioms complete_capture_requests_the_reached_parent
#print axioms complete_unparented_noninstruction
#print axioms Cursor.root_exit_exact
#print axioms Installation.inherit_at_return_scope
#print axioms Installation.inherit_at_return_preserves_frames
#print axioms SharedScopes.inherit_here
#print axioms SharedScopes.inherit_elsewhere
#print axioms SharedScopes.append_opens_at_length
#print axioms wrapper_input_iff

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames

end
