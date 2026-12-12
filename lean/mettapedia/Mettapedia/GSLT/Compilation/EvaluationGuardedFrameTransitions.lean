module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedFrames
public import Mettapedia.GSLT.Control.EvaluationMustSegments

/-! # Authored execution at each guarded CEK control phase

The expected physical menu is derived from the named source strategy.
A visit saves the untouched siblings and the unexecuted suffix. After
the child returns, the continuation refills the operand and either
visits the next field or reaches the terminal instruction. A root
offer may take several source-machine transitions to select a proof.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.LocalStrategy (Item Word Offer Place inspect visit)
open Mettapedia.Machines.Refocusing (BranchingStrategy Configuration)
open Mettapedia.GSLT.InevitableObservation
open EvaluationStructuralValues

abbrev Program := EvaluationLocalWords.Program

def sourceStep (p : Program) (mode : String) (s t : Source mode) :=
  t ∈ ((Control.LocalStrategy.machine p.interface).machine mode).step s

def sourceGoal (goal : Goal) {mode : String} : Source mode → Prop
  | .search (.ret v .nil) => goal.accepts v = true
  | _ => False

inductive Exits where
  | blocked
  | moves (first : State) (more : List State)
  | done_ (v : Pattern)

def Exits.nodes : Exits → List State
  | .blocked | .done_ _ => []
  | .moves first more => first :: more

def Exits.accepts (goal : Goal) : Exits → Bool
  | .done_ v => goal.accepts v
  | _ => false

def Exits.frontier {X : Type} (exits : Exits) (goal : Goal) (f : State → X) : Frontier X :=
  match exits with
  | .blocked => .blocked
  | .moves first more => .open_ (fun x => x ∈ (first::more).map f)
  | .done_ v => if goal.accepts v then .open_ (fun _ => False) else .blocked

structure Route (p : Program) (mode : String) (state : State) where
  exits : Exits
  paid : Bool
  source : ∀ goal, Segment (sourceStep p mode) (sourceGoal goal) (state.source p mode) paid
    (exits.frontier goal (State.source p mode))
  observation : ∀ root goal, goal.hit root (state.wire root) = exits.accepts goal
  rank : paid = false → ∀ v ∈ exits.nodes, v.rank < state.rank

private theorem eval_step (p : Program) (mode sort : String) (t : Pattern) (k : List Saved) (q : Source mode) :
    sourceStep p mode ((State.eval sort t k).source p mode) q ↔
      q = decision p mode t (p.interface.word mode t) k := by
  simp [sourceStep,State.source,decision,Control.LocalStrategy.machine,BranchingStrategy.machine,
    BranchingStrategy.searchStep]
  rfl

theorem ret_step (p : Program) (mode sort : String) (v : Pattern) (f : Saved) (outer : List Saved) (q : Source mode) :
    sourceStep p mode ((State.ret sort v (f::outer)).source p mode) q ↔
      q = decision p mode (f.put v) f.rest outer := by
  simp [sourceStep,State.source,stackSource,decision,Control.LocalStrategy.machine,BranchingStrategy.machine,
    BranchingStrategy.searchStep]
  rfl

structure Selected (p : Program) (mode : String) (head : String) (word : Word) (args : List Pattern) (outer : List Saved) where
  sort : String
  child : Pattern
  saved : Saved
  exact_ : decision p mode (.apply head args) word outer = (State.eval sort child (saved::outer)).source p mode

def selected (p : Program) {mode head : String} (plan : Plan p mode head) (i : Nat)
    {field : String} (here : plan.visits[i]? = some field) (sort : String) (args : List Pattern) (k : List Saved) :
    Except String (Selected p mode head (plan.suffix i) args k) := do
  let slot ← readPort p head field
  let some ⟨child,available⟩ := args[slot.index.val]?.attach | throw s!"{head}.{field}: operand is missing"
  have inside : slot.index.val < args.length := (List.getElem?_eq_some_iff.mp available).choose
  have same : args[slot.index.val] = child := Option.some.inj
    ((List.getElem?_eq_getElem inside).symm.trans available)
  let left := args.take slot.index.val
  let right := args.drop (slot.index.val+1)
  have length : left.length = slot.index.val := by simp [left,Nat.min_eq_left (Nat.le_of_lt inside)]
  have original : args = left ++ child :: right := by
    change args = args.take slot.index.val ++ child :: args.drop (slot.index.val+1)
    have tail := List.drop_eq_getElem_cons inside
    rw [same] at tail
    rw [←tail,List.take_append_drop]
  let saved : Saved := ⟨head,i,slot.sort,sort,left,right,plan.suffix (i+1)⟩
  return ⟨slot.sort,child,saved,by
    have found := slot.locate left right length child
    change p.interface.locate (.apply head (left ++ child :: right)) field = _ at found
    rw [← original] at found
    rw [plan.visit here]
    simp [decision,inspect,visit,found,State.source,stackSource,saved,Saved.put,
      Offer.decision,Configuration.dispatch]⟩

private theorem focus_segments (p : Program) (mode sort : String) (t : Pattern) (k : List Saved)
    (first : Witness × Pattern) (more : List (Witness × Pattern)) (goal : Goal) :
    Segment (sourceStep p mode) (sourceGoal goal) (.focus (stackSource mode k) (t,first,more)) true
      ((Exits.moves (.eval sort first.2 k) (more.map fun e => .eval sort e.2 k)).frontier goal (State.source p mode)) := by
  let ctx := stackSource mode k
  let redex := (t,first,more)
  let ends := fun (y z : Source mode) =>
    ∃ e ∈ first :: more, y = .attempt ctx redex e ∧ z = (State.eval sort e.2 k).source p mode
  have exact_ (y : Source mode) :
      sourceStep p mode (.focus ctx redex) y ↔ ∃ e ∈ first::more, .attempt ctx redex e = y := by
    exact List.mem_map
  have block : Segment (sourceStep p mode) (sourceGoal goal) (.focus ctx redex) true
      (.open_ (fun z => ∃ y, sourceStep p mode (.focus ctx redex) y ∧ ends y z)) := by
    apply Segment.branch (used := true) (by intro h; contradiction)
      ⟨.attempt ctx redex first,(exact_ _).mpr ⟨first,List.mem_cons_self,rfl⟩⟩
    intro y move
    obtain ⟨e,m,rfl⟩ := (exact_ y).mp move
    let dest := (State.eval sort e.2 k).source p mode
    have same : (ends (.attempt ctx redex e)) = (· = dest) := by
      funext z; apply propext
      change (∃ f ∈ first :: more, Configuration.attempt ctx redex e = Configuration.attempt ctx redex f ∧
        z = (State.eval sort f.2 k).source p mode) ↔ z = dest
      constructor
      · rintro ⟨f,_,eq,h⟩
        let key : Source mode → Option (Witness × Pattern) :=
          fun q => match q with | .attempt _ _ value => some value | _ => none
        obtain rfl : e = f := Option.some.inj (congrArg key eq)
        exact h
      · intro same; exact ⟨e,m,rfl,same⟩
    rw [same]
    apply Segment.forced (y := dest) (by intro h; contradiction) _ (.idle _)
    intro z
    change z ∈ [dest] ↔ z = dest
    exact List.mem_singleton
  have same : (fun z => ∃ y, sourceStep p mode (.focus ctx redex) y ∧ ends y z) =
      fun z => z ∈ ((State.eval sort first.2 k) :: more.map (fun (e : Witness × Pattern) => .eval sort e.2 k)).map (State.source p mode) := by
    funext z; apply propext
    rw [show State.eval sort first.2 k :: List.map (fun (e : Witness × Pattern) => State.eval sort e.2 k) more =
      (first::more).map (fun (e : Witness × Pattern) => State.eval sort e.2 k) by rfl,List.map_map]
    simp only [List.mem_map,Function.comp_apply,ends]
    constructor
    · rintro ⟨_,_,e,seen,_,rfl⟩
      exact ⟨e,seen,rfl⟩
    · rintro ⟨e,m,rfl⟩; exact ⟨_,(exact_ _).mpr ⟨e,m,rfl⟩,e,m,rfl,rfl⟩
  rw [same] at block
  exact block

structure Finishes (p : Program) (mode : String) (state : Source mode) where
  exits : Exits
  paid : Bool
  correct : ∀ goal, Segment (sourceStep p mode) (sourceGoal goal) state paid
    (exits.frontier goal (State.source p mode))
  respectsPhase : ∀ goal, exits.accepts goal = false
  smaller : ∀ v ∈ exits.nodes, v.rank < 2

def finishes (p : Program) (mode sort : String) (t : Pattern) (word : Word) (k : List Saved) :
    Except String (Finishes p mode (decision p mode t word k)) := do
  match read : inspect p.interface mode t word with
  | .value => do
    let next := State.ret sort t k
    return ⟨.moves next [],false,fun goal => by
      have eq : decision p mode t word k = next.source p mode := by simp [decision,read,Offer.decision,Configuration.dispatch,next,State.source]
      rw [eq]
      simpa [Exits.frontier] using (Segment.idle (step := sourceStep p mode) (hit := sourceGoal goal) (next.source p mode)),
      fun _ => rfl,fun v mem => by
        obtain rfl : v = next := List.mem_singleton.mp mem
        change 1 < 2; decide⟩
  | .root first more => do
    return ⟨.moves (.eval sort first.2 k) (more.map fun (e : Witness × Pattern) => .eval sort e.2 k),true,fun goal => by
      simpa [decision,read,Offer.decision,Configuration.dispatch] using focus_segments p mode sort t k first more goal,
      fun _ => rfl,fun v mem => by
        change v ∈ (first::more).map (fun (e : Witness × Pattern) => State.eval sort e.2 k) at mem
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
        change 0 < 2; decide⟩
  | .stuck => do
    return ⟨.blocked,true,fun goal => by
      have eq : decision p mode t word k = .blocked (stackSource mode k) t := by simp [decision,read,Offer.decision,Configuration.dispatch]
      rw [eq]
      exact .deadlock (by intro h; contradiction) (by intro y; simp [sourceStep,BranchingStrategy.machine]),
      fun _ => rfl,fun _ e => False.elim (List.not_mem_nil e)⟩
  | .pending => throw "a native root menu must have a closed provider"
  | .child .. => throw "the terminal instruction still demands an operand"

def route (p : Program) (mode : String) : (state : State) → Except String (Route p mode state)
  | .eval sort (.apply head args) k => do
    let plan ← readPlan p mode head
    match here : plan.visits[0]? with
    | some field =>
      let child ← selected p plan 0 here sort args k
      let next := State.eval child.sort child.child (child.saved :: k)
      have exact_ (q : Source mode) : sourceStep p mode ((State.eval sort (.apply head args) k).source p mode) q ↔
          q = next.source p mode := by rw [eval_step,←plan.start args,child.exact_]
      return ⟨.moves next [],true,fun goal => by
        simpa [Exits.frontier] using Segment.forced (step := sourceStep p mode) (hit := sourceGoal goal)
          (by intro h; contradiction) exact_ (.idle (next.source p mode)),
        by intros; simp [Goal.hit,State.wire,Exits.accepts],by intro impossible; cases impossible⟩
    | none =>
      let finished ← finishes p mode sort (.apply head args) plan.ending k
      have ending : p.interface.word mode (.apply head args) = plan.ending := (plan.start args).symm.trans (plan.end_ here)
      return ⟨finished.exits,true,fun goal =>
        .forced (by intro h; contradiction) (fun q => by rw [eval_step,ending]) (finished.correct goal),
        by intro root goal; simp [Goal.hit,State.wire,finished.respectsPhase],by intro impossible; cases impossible⟩
  | .eval .. => .error "an evaluation seed must be constructor-headed"
  | .reduce sort t word k => do
    let finished ← finishes p mode sort t word k
    return ⟨finished.exits,finished.paid,finished.correct,
      by intro root goal; simp [Goal.hit,State.wire,finished.respectsPhase],
      fun _ => finished.smaller⟩
  | .ret sort v (f::outer) => do
    let plan ← readPlan p mode f.head
    let i := f.visit+1
    let parent := f.put v
    if restore : f.rest = plan.suffix i then
      match here : plan.visits[i]? with
      | some field =>
        let child ← selected p plan i here f.parentSort (f.left ++ v :: f.right) outer
        let next := State.eval child.sort child.child (child.saved :: outer)
        have exact_ (q : Source mode) : sourceStep p mode ((State.ret sort v (f::outer)).source p mode) q ↔
            q = next.source p mode := by rw [ret_step,restore,show f.put v = .apply f.head (f.left ++ v :: f.right) from rfl,child.exact_]
        return ⟨.moves next [],true,fun goal => by
          simpa [Exits.frontier] using Segment.forced (step := sourceStep p mode) (hit := sourceGoal goal)
            (by intro h; contradiction) exact_ (.idle (next.source p mode)),
          by intros; simp [Goal.hit,State.wire,Exits.accepts],by intro impossible; cases impossible⟩
      | none =>
        let next := State.reduce f.parentSort parent f.rest outer
        have exact_ (q : Source mode) : sourceStep p mode ((State.ret sort v (f::outer)).source p mode) q ↔
            q = next.source p mode := ret_step p mode sort v f outer q
        return ⟨.moves next [],true,fun goal => by
          simpa [Exits.frontier] using Segment.forced (step := sourceStep p mode) (hit := sourceGoal goal)
            (by intro h; contradiction) exact_ (.idle (next.source p mode)),
          by intros; simp [Goal.hit,State.wire,Exits.accepts],by intro impossible; cases impossible⟩
    else throw "the saved frame changed the parent's remaining instruction word"
  | .ret sort v [] => do
    let next := State.done_ v
    return ⟨.moves next [],false,fun goal => by simpa [Exits.frontier,State.source,stackSource,next] using
      (Segment.idle (step := sourceStep p mode) (hit := sourceGoal goal) (next.source p mode)),
      by intros; simp [Goal.hit,State.wire,Exits.accepts],
      fun _ x m => by obtain rfl : x = next := List.mem_singleton.mp m; change 0 < 1; decide⟩
  | .done_ v => .ok ⟨.done_ v,true,fun goal => by
      by_cases good : goal.accepts v = true
      · rw [Exits.frontier,ite_eq_left good]; exact .success good
      · rw [Exits.frontier,ite_eq_right good]
        exact .deadlock good (by intro y; simp [sourceStep,State.source,BranchingStrategy.machine,BranchingStrategy.searchStep]),
      by intro root goal; cases goal <;> simp [Goal.hit,Goal.accepts,State.wire,EvaluationMachineLowering.value,Exits.accepts],
      by intro impossible; cases impossible⟩

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames
