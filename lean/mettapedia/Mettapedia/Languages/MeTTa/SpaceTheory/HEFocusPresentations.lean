module

public import Mettapedia.Languages.MeTTa.HE.FramePresentation
public import Mettapedia.Languages.MeTTa.HE.EquationOrbitCatalogue
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentTraceNames
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusRenaming

/-!
# A binding presentation throughout an HE continuation

Exact syntax, annotated values, stored occurrence identities, and list
order are retained. Only the finite presentations of binding theories may
vary. World agreement is a parameter: a saved binding handle may denote
equivalent frames in different worlds, but the active context is the same.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Eval.Steps (EquationWork)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open RecursiveTasks.Contextual (Task Continuation renameCallSite renameCallOffer)
open FramePresentation (Agrees)
open EquationOrbitCatalogue (WorkAgrees)
open HEFocused (Focus Leaf Parent returnNext)
open MachineReports.UpToRenaming (Presents forall₂_refl_of)
open HEWorldStepRenaming (renameLeaf renameParent renameFocus)

abbrev Results := List.Forall₂ Presents
abbrev Frames := List.Forall₂ Agrees
abbrev Works := List.Forall₂ WorkAgrees

theorem works_refl (work : List EquationWork) : Works work work :=
  forall₂_refl_of (fun item => ⟨rfl, rfl, rfl, rfl, rfl, .refl item.bindings⟩) work

theorem results_refl (rows : List Result) : Results rows rows := forall₂_refl_of Presents.refl rows

theorem frames_refl (frames : List Frame) : Frames frames frames := forall₂_refl_of Agrees.refl frames

theorem result_frame {first second : Result} (same : Presents first second) : Agrees first.2 second.2 :=
  ⟨same.2.1, same.2.2⟩

theorem singleton (value : Entry.Value) {before after : Frame} (same : Agrees before after) :
    Results [(value, before)] [(value, after)] := .cons ⟨rfl, same.environment, same.bindings⟩ .nil

theorem results_rename {a b : List Result} (same : Results a b) (p : Equiv.Perm String) :
    Results (a.map (Result.rename p)) (b.map (Result.rename p)) :=
  List.rel_map (fun _ _ item => item.rename p) same

theorem frames_rename {a b : List Frame} (same : Frames a b) (p : Equiv.Perm String) :
    Frames (a.map (Frame.rename p)) (b.map (Frame.rename p)) :=
  List.rel_map (fun _ _ item => item.rename p) same

theorem works_rename {a b : List EquationWork} (same : Works a b) (p : Equiv.Perm String) :
    Works (a.map (EquationWork.rename p)) (b.map (EquationWork.rename p)) := by
  apply List.rel_map _ same
  intro first second item
  exact ⟨item.position, congrArg (renameTypeVars p) item.left, congrArg (renameTypeVars p) item.right,
    congrArg (renameTypeVars p) item.pattern, congrArg (renameTypeVars p) item.body, item.bindings.rename p⟩

inductive OfferAgrees : CallOffer Frame → CallOffer Frame → Prop where
  | tuple : OfferAgrees .tuple .tuple
  | invoke {signature a b} : Agrees a b → OfferAgrees (.invoke signature a) (.invoke signature b)
  | diagnostic {error a b} : Agrees a b → OfferAgrees (.diagnostic error a) (.diagnostic error b)

theorem OfferAgrees.refl (offer : CallOffer Frame) : OfferAgrees offer offer := by
  cases offer with
  | tuple => exact .tuple
  | invoke _ frame => exact .invoke (.refl frame)
  | diagnostic _ frame => exact .diagnostic (.refl frame)

theorem OfferAgrees.rename {first second : CallOffer Frame} (same : OfferAgrees first second) (p : Equiv.Perm String) :
    OfferAgrees (renameCallOffer p first) (renameCallOffer p second) := by
  cases same with
  | tuple => exact .tuple
  | invoke frames => exact .invoke (frames.rename p)
  | diagnostic frames => exact .diagnostic (frames.rename p)

theorem offers_rename {first second : List (CallOffer Frame)}
    (same : List.Forall₂ OfferAgrees first second) (p : Equiv.Perm String) :
    List.Forall₂ OfferAgrees (first.map (renameCallOffer p)) (second.map (renameCallOffer p)) :=
  List.rel_map (fun _ _ relation => relation.rename p) same

inductive TaskAgrees : Task → Task → Prop where
  | atom {l s v t a b} : Agrees a b → TaskAgrees (.atom l s v t a) (.atom l s v t b)
  | tuple {l s v a b} : Agrees a b → TaskAgrees (.tuple l s v a) (.tuple l s v b)
  | branches {l s v a b} : Results a b → TaskAgrees (.branches l s v a) (.branches l s v b)
  | arguments {l s r a b} : Agrees a b → TaskAgrees (.arguments l s r a) (.arguments l s r b)
  | argumentBranches {l s v r a b} : Results a b →
      TaskAgrees (.argumentBranches l s v r a) (.argumentBranches l s v r b)
  | function {l s t f h r a b} : Agrees a b → TaskAgrees (.function l s t f h r a) (.function l s t f h r b)
  | functionBranches {l s r a b} : Results a b → TaskAgrees (.functionBranches l s r a) (.functionBranches l s r b)
  | invocations {l s t f h r a b} : Frames a b → TaskAgrees (.invocations l s t f h r a) (.invocations l s t f h r b)
  | offers {l s h r t a b xs ys} : Agrees a b → List.Forall₂ OfferAgrees xs ys →
      TaskAgrees (.offers ⟨l,s,h,r,t,a⟩ xs) (.offers ⟨l,s,h,r,t,b⟩ ys)
  | minimal {l s c v a b} : Agrees a b → TaskAgrees (.minimal l s c v a) (.minimal l s c v b)
  | body {l s c v a b} : Agrees a b → TaskAgrees (.body l s c v a) (.body l s c v b)
  | invocation {l s c v a b} : Agrees a b → TaskAgrees (.invocation l s c v a) (.invocation l s c v b)
  | invocationEquations {l s v a b w w'} : Agrees a b → Works w w' →
      TaskAgrees (.invocationEquations l s v a w) (.invocationEquations l s v b w')
  | boundary {l s c site v a b} : Agrees a b → TaskAgrees (.boundary l s c site v a) (.boundary l s c site v b)
  | boundaryBatch {l s c site a b} : Results a b → TaskAgrees (.boundaryBatch l s c site a) (.boundaryBatch l s c site b)
  | calls {l s t a b} : Results a b → TaskAgrees (.calls l s t a) (.calls l s t b)
  | call {l s v t a b} : Agrees a b → TaskAgrees (.call l s v t a) (.call l s v t b)
  | equations {l s v t a b w w'} : Agrees a b → Works w w' →
      TaskAgrees (.equations l s v t a w) (.equations l s v t b w')
  | returned {l s o t v a b} : Agrees a b → TaskAgrees (.returned l s o t v a) (.returned l s o t v b)
  | capture {a b saved c d} : Results a b → Agrees c d → TaskAgrees (.capture a saved c) (.capture b saved d)
  | restore {pairs a b c d} : Results a b → Agrees c d → TaskAgrees (.restore pairs a c) (.restore pairs b d)

theorem TaskAgrees.refl (task : Task) : TaskAgrees task task := by
  cases task
  case offers site pending =>
    cases site
    exact .offers (.refl _) (forall₂_refl_of OfferAgrees.refl pending)
  all_goals constructor <;> first | exact Agrees.refl _ | exact results_refl _ | exact frames_refl _ | exact works_refl _

theorem TaskAgrees.rename {first second : Task} (related : TaskAgrees first second) (p : Equiv.Perm String) :
    TaskAgrees (first.rename p) (second.rename p) := by
  cases related <;> constructor <;> first
    | exact Agrees.rename (by assumption) p
    | exact results_rename (by assumption) p
    | exact frames_rename (by assumption) p
    | exact works_rename (by assumption) p
    | exact offers_rename (by assumption) p

inductive ContinuationAgrees : Continuation → Continuation → Prop where
  | publish (value : Atom) : ContinuationAgrees (.publish value) (.publish value)
  | singleton : ContinuationAgrees .singleton .singleton
  | branches (l s tail) : ContinuationAgrees (.branches l s tail) (.branches l s tail)
  | tupleTail (head : Entry.Value) : ContinuationAgrees (.tupleTail head) (.tupleTail head)
  | arguments (l s original requests) : ContinuationAgrees (.arguments l s original requests) (.arguments l s original requests)
  | argumentTail (head : Entry.Value) : ContinuationAgrees (.argumentTail head) (.argumentTail head)
  | functionHeads (l s requests) : ContinuationAgrees (.functionHeads l s requests) (.functionHeads l s requests)
  | functionAssemble (head : Entry.Value) : ContinuationAgrees (.functionAssemble head) (.functionAssemble head)
  | diagnostics {errors a b} : Agrees a b → ContinuationAgrees (.diagnostics errors a) (.diagnostics errors b)
  | boundaryBatch (l s caller site) : ContinuationAgrees (.boundaryBatch l s caller site) (.boundaryBatch l s caller site)
  | calls (l s expected) : ContinuationAgrees (.calls l s expected) (.calls l s expected)
  | append {a b} : TaskAgrees a b → ContinuationAgrees (.append a) (.append b)
  | prepend {a b} : Results a b → ContinuationAgrees (.prepend a) (.prepend b)
  | collect {a b} : Agrees a b → ContinuationAgrees (.collect a) (.collect b)

theorem ContinuationAgrees.refl (frame : Continuation) : ContinuationAgrees frame frame := by
  cases frame <;> constructor <;> first | exact Agrees.refl _ | exact TaskAgrees.refl _ | exact results_refl _

theorem ContinuationAgrees.rename {first second : Continuation} (same : ContinuationAgrees first second)
    (p : Equiv.Perm String) : ContinuationAgrees (first.rename p) (second.rename p) := by
  cases same <;> constructor <;> first
    | exact Agrees.rename (by assumption) p
    | exact TaskAgrees.rename (by assumption) p
    | exact results_rename (by assumption) p

abbrev Stacks := List.Forall₂ ContinuationAgrees

theorem stacks_refl (stack : List Continuation) : Stacks stack stack := forall₂_refl_of ContinuationAgrees.refl stack

theorem stacks_rename {first second : List Continuation} (same : Stacks first second) (p : Equiv.Perm String) :
    Stacks (first.map (Continuation.rename p)) (second.map (Continuation.rename p)) :=
  List.rel_map (fun _ _ item => item.rename p) same

inductive LeafAgrees : Leaf → Leaf → Prop where
  | work {a b} : TaskAgrees a b → LeafAgrees (.work a) (.work b)
  | returning {a b} : Results a b → LeafAgrees (.returning a) (.returning b)

theorem LeafAgrees.refl (leaf : Leaf) : LeafAgrees leaf leaf :=
  match leaf with | .work task => .work (.refl task) | .returning rows => .returning (results_refl rows)

theorem LeafAgrees.rename {first second : Leaf} (same : LeafAgrees first second) (p : Equiv.Perm String) :
    LeafAgrees (renameLeaf p first) (renameLeaf p second) := by
  cases same with
  | work tasks => exact .work (tasks.rename p)
  | returning rows => exact .returning (results_rename rows p)

variable {Context World : Type}

structure ParentAgrees (first second : Parent Context) : Prop where
  label : first.scope = second.scope
  stack : Stacks first.stack second.stack

abbrev Parents (Context : Type) := List.Forall₂ (ParentAgrees (Context := Context))

structure FocusAgrees (worlds : World → World → Prop) (first second : Focus Context World) : Prop where
  world : worlds first.world second.world
  label : first.scope = second.scope
  leaf : LeafAgrees first.leaf second.leaf
  stack : Stacks first.stack second.stack
  parents : Parents Context first.parents second.parents
  published : Results first.emitted second.emitted

theorem FocusAgrees.rename {worlds : World → World → Prop} {first second : Focus Context World}
    (same : FocusAgrees worlds first second) (names : Equiv.Perm String) (worldMap : Equiv.Perm World)
    (preserves : ∀ {a b}, worlds a b → worlds (worldMap a) (worldMap b)) :
    FocusAgrees worlds (renameFocus names worldMap first) (renameFocus names worldMap second) :=
  ⟨preserves same.world, same.label, same.leaf.rename names, stacks_rename same.stack names,
    List.rel_map (fun _ _ parent => ⟨parent.label, stacks_rename parent.stack names⟩) same.parents,
    results_rename same.published names⟩

/-- Resuming a suspended caller and publishing at the root preserve the
same correspondence. At the root one occurrence, not the set of its
equal values, is transferred to the public history. -/
theorem returnNext_related {worlds : World → World → Prop} {a b : World} (live : worlds a b) (label : Context)
    {first second : List Result} (answers : Results first second) {parents parents' : List (Parent Context)}
    (relates : Parents Context parents parents') {emitted emitted' : List Result} (history : Results emitted emitted') :
    Option.Rel (FocusAgrees worlds) (returnNext a label first parents emitted) (returnNext b label second parents' emitted') := by
  cases relates with
  | cons parent rest => exact .some ⟨live, parent.label, .returning answers, parent.stack, rest, history⟩
  | nil =>
    cases answers with
    | nil => exact .none
    | cons item rest =>
      exact .some ⟨live, rfl, .returning rest, .nil, .nil, List.rel_append history (.cons item .nil)⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations
