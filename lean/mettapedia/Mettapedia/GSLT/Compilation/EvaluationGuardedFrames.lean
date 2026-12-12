module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedSourceMust

/-! # Source readback of a frame saved by the emitted guarded CEK

A frame's constructor and visit ordinal name a declared operand. The
siblings are split around that operand. Its source continuation keeps
the named strategy's unexecuted suffix and refills exactly that hole.
The wire encoding leaves the previous operand out of the frame.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.LocalStrategy (Item Word Language namedSlot Place Config Stack)
open Control.AuthoredEvaluation.Named (parameters)
open EvaluationMachineLowering
open EvaluationStructuralValues
open Mettapedia.Machines.Refocusing (Configuration Decision)

structure Port (p : EvaluationLocalWords.Program) (head field : String) where
  parameters_ : List TermParam
  declared : parameters p.presentation head = .ok parameters_
  index : Fin parameters_.length
  named : namedSlot parameters_ field = some index
  sort : String
  label : String
  simple : parameters_[index.val] = .simple label (.base sort)

def readPort (p : EvaluationLocalWords.Program) (head field : String) : Except String (Port p head field) := do
  match declared : parameters p.presentation head with
  | .error msg => throw msg
  | .ok ps =>
    match named : namedSlot ps field with
    | none => throw s!"{head}.{field}: no unique parameter"
    | some index =>
      match simple : ps[index.val] with
      | .simple label (.base sort) => return ⟨ps,declared,index,named,sort,label,simple⟩
      | _ => throw s!"{head}.{field}: expected a plain operand at a base sort"

theorem Port.read {p head field} (port : Port p head field) :
    readPort p head field = .ok port := by
  obtain ⟨ps,decl,i,chosen,sort,label,simple⟩ := port
  unfold readPort
  split
  · rename_i err actual
    rw [decl] at actual
    contradiction
  · rename_i found actual
    have same := Except.ok.inj (actual.symm.trans decl)
    subst found
    split
    · rename_i actual
      rw [chosen] at actual
      contradiction
    · rename_i j actual
      have same := Option.some.inj (actual.symm.trans chosen)
      subst j
      split
      · rename_i label' sort' read
        have same := read.symm.trans simple
        simp only [TermParam.simple.injEq,TypeExpr.base.injEq] at same
        obtain ⟨rfl,rfl⟩ := same
        rfl
      · simp_all

theorem readPort_complete {p head field ps i label sort} (decl : parameters p.presentation head = .ok ps)
    (chosen : namedSlot ps field = some i) (simple : ps[i.val] = .simple label (.base sort)) :
    (readPort p head field).isOk = true := by
  rw [Port.read ⟨ps,decl,i,chosen,sort,label,simple⟩]
  rfl

def fill (head : String) (left right : List Pattern) (x : Pattern) := Pattern.apply head (left ++ x :: right)

theorem Port.locate {p head field} (port : Port p head field) (left right : List Pattern)
    (position : left.length = port.index.val) (v : Pattern) :
    p.interface.locate (fill head left right v) field =
      some (⟨v,fill head left right⟩ : Place Pattern) := by
  have within : port.index.val < (left ++ v :: right).length := by simp [←position]
  have atSlot : (left ++ v :: right)[port.index.val] = v := by
    rw [List.getElem_append_right (by omega : left.length ≤ port.index.val)]
    simp [position]
  have refills : (fun x => Pattern.apply head ((left ++ v :: right).set port.index.val x)) = fill head left right := by
    funext x
    simp [fill, List.set_append_right _ _ (by omega : left.length ≤ port.index.val),position]
  have simple : port.parameters_.get port.index = .simple port.label (.base port.sort) := port.simple
  change (EvaluationLocalWords.place p.presentation (.apply head (left ++ v :: right)) field).map
    Subtype.val = some ⟨v, fill head left right⟩
  unfold EvaluationLocalWords.place
  simp only [port.declared,Except.toOption,bind,Option.bind,
    port.named,dite_eq_left within,simple,atSlot,refills,pure,Option.map_some]

def wordAt (p : EvaluationLocalWords.Program) (mode head : String) : Word := p.interface.word mode (.apply head [])

theorem wordAt_apply (p : EvaluationLocalWords.Program) (mode head : String) (xs : List Pattern) :
    p.interface.word mode (.apply head xs) = wordAt p mode head := rfl

structure Plan (p : EvaluationLocalWords.Program) (mode head : String) where
  visits : List String
  ending : Word
  terminal : ending = [] ∨ ending = [.root]
  authored : wordAt p mode head = visits.map (fun f => .field f none) ++ ending

def localVisits (word : Word) : List String :=
  word.filterMap fun item : Item String String => match item with | .field f none => some f | _ => none

def terminalSuffix (word : Word) : Word :=
  if word.getLast? == some .root then [.root] else []

def readPlan (p : EvaluationLocalWords.Program) (mode head : String) : Except String (Plan p mode head) := do
  let word := wordAt p mode head
  let visits := localVisits word
  let ending := terminalSuffix word
  if valid : (ending = [] ∨ ending = [.root]) ∧ word = visits.map (fun f => .field f none) ++ ending then
    return ⟨visits,ending,valid.1,valid.2⟩
  else throw s!"{head}: expected local field visits followed by a terminal instruction"

private theorem visit_names (names : List String) :
    localVisits (names.map (fun x => Item.field (Mode := String) x none)) = names := by
  unfold localVisits
  induction names with
  | nil => rfl
  | cons name rest ih => exact congrArg (List.cons name) ih

theorem Plan.read {p mode head} (plan : Plan p mode head) :
    readPlan p mode head = .ok plan := by
  obtain ⟨names,ending,tail,eq⟩ := plan
  let word := wordAt p mode head
  have shape : terminalSuffix word = ending ∧ localVisits word = names := by
    change terminalSuffix (wordAt p mode head) = ending ∧ localVisits (wordAt p mode head) = names
    rw [eq]
    rcases tail with rfl | rfl
    · rw [List.append_nil,visit_names]
      refine ⟨?_,rfl⟩
      unfold terminalSuffix
      rw [List.getLast?_map]
      cases names.getLast? <;> rfl
    · refine ⟨?_,?_⟩
      · unfold terminalSuffix
        have last (xs : Word) : (xs ++ [Item.root]).getLast? = some Item.root := by simp
        rw [last]
        rfl
      · have visits : localVisits (names.map (fun f => .field f none) ++ [.root]) =
            localVisits (names.map (fun f => .field f none)) := by
          unfold localVisits
          rw [List.filterMap_append]
          exact List.append_nil _
        exact visits.trans (visit_names names)
  have valid : (terminalSuffix word = [] ∨ terminalSuffix word = [.root]) ∧
      word = (localVisits word).map (fun f => .field f none) ++ terminalSuffix word := by
    rw [shape.1,shape.2]
    exact ⟨tail,eq⟩
  unfold readPlan
  dsimp only
  rw [dite_eq_left valid]
  obtain ⟨ends,visits⟩ := shape
  subst names ending
  rfl

/-- Admission is decided against the authored word, including its
default, before inspecting any native frame. -/
theorem readPlan_iff (p : EvaluationLocalWords.Program) (mode head : String) :
    (readPlan p mode head).isOk = true ↔ ∃ names : List String, ∃ ending : Word,
      (ending = [] ∨ ending = [.root]) ∧ wordAt p mode head = names.map (fun f => .field f none) ++ ending := by
  constructor
  · intro valid
    cases read : readPlan p mode head with
    | error err => rw [read] at valid; cases valid
    | ok plan => exact ⟨plan.visits,plan.ending,plan.terminal,plan.authored⟩
  · rintro ⟨names,ending,tail,eq⟩
    rw [Plan.read ⟨names,ending,tail,eq⟩]
    rfl

def Plan.suffix {p mode head} (plan : Plan p mode head) (visit : Nat) : Word :=
  (plan.visits.drop visit).map (fun f => .field f none) ++ plan.ending

theorem Plan.start {p mode head} (plan : Plan p mode head) (xs : List Pattern) :
    plan.suffix 0 = p.interface.word mode (.apply head xs) := by simp [Plan.suffix,wordAt_apply,plan.authored]

theorem Plan.visit {p mode head} (plan : Plan p mode head) {i f} (at_ : plan.visits[i]? = some f) :
    plan.suffix i = .field f none :: plan.suffix (i+1) := by
  have drop : plan.visits.drop i = f :: plan.visits.drop (i+1) :=
    by rw [List.drop_eq_getElem?_toList_append,at_]; rfl
  simp [Plan.suffix,drop]

theorem Plan.end_ {p mode head} (plan : Plan p mode head) {i} (ended : plan.visits[i]? = none) :
    plan.suffix i = plan.ending := by
  rw [Plan.suffix,List.drop_of_length_le (List.getElem?_eq_none_iff.mp ended)]
  rfl

structure Saved where
  head : String
  visit : Nat
  portSort : String
  parentSort : String
  left : List Pattern
  right : List Pattern
  rest : Word
  deriving DecidableEq

def Saved.put (f : Saved) := fill f.head f.left f.right

def Saved.wellSorted (f : Saved) (sig : ConstructorEquality.Signature) : Bool :=
  match sig f.head with
  | none => false
  | some (s,fields) =>
    s == f.parentSort && fields[f.left.length]? == some f.portSort &&
      ConstructorEquality.objectsAt sig (fields.take f.left.length) f.left &&
      ConstructorEquality.objectsAt sig (fields.drop (f.left.length+1)) f.right

private theorem join_operands {sig : ConstructorEquality.Signature} {ss xs ts ys}
    (left : ConstructorEquality.Objects sig ss xs) (right : ConstructorEquality.Objects sig ts ys) :
    ConstructorEquality.Objects sig (ss ++ ts) (xs ++ ys) := by
  induction ss generalizing xs with
  | nil => cases left; exact right
  | cons s ss ih => cases left with | cons a tail => exact .cons a (ih tail)

/-- An accepted saved frame restores its caller's sort for every returned
value at the port sort. The old operand plays no part in the proof. -/
theorem Saved.put_sorted (f : Saved) {sig : ConstructorEquality.Signature}
    (checked : f.wellSorted sig = true) {v : Pattern} (returned : ConstructorEquality.Object sig f.portSort v) :
    ConstructorEquality.Object sig f.parentSort (f.put v) := by
  cases shape : sig f.head with
  | none => simp [Saved.wellSorted,shape] at checked
  | some info =>
    obtain ⟨s,fields⟩ := info
    simp only [Saved.wellSorted,shape,Bool.and_eq_true,beq_iff_eq] at checked
    obtain ⟨⟨⟨owner,slot⟩,before⟩,after_⟩ := checked
    have tail := List.drop_eq_getElem?_toList_append (l := fields) (i := f.left.length)
    rw [slot] at tail
    simp only [Option.toList_some,List.singleton_append] at tail
    have split : fields = fields.take f.left.length ++ f.portSort :: fields.drop (f.left.length+1) := by
      conv_lhs => rw [←List.take_append_drop f.left.length fields]
      rw [tail]
    have siblings := join_operands ((ConstructorEquality.objectsAt_iff ..).mp before)
      (.cons returned ((ConstructorEquality.objectsAt_iff ..).mp after_))
    exact .app (owner ▸ shape) (split.symm ▸ siblings)

def Saved.wire (f : Saved) (outer : Pattern) : Pattern :=
  packFrame NativeTable.layout f.head f.visit (f.left ++ f.right) outer

def stackWire (root : String) : List Saved → Pattern
  | [] => .apply (NativeTable.layout.halt root) []
  | f :: rest => f.wire (stackWire root rest)

def stackSource (mode : String) : List Saved → Stack Pattern String String Witness mode mode
  | [] => .nil
  | f :: rest => .cons (stackSource mode rest) ⟨f.put,f.rest⟩

inductive State where
  | eval (sort : String) (term : Pattern) (stack : List Saved)
  | reduce (sort : String) (term : Pattern) (rest : Word) (stack : List Saved)
  | ret (sort : String) (term : Pattern) (stack : List Saved)
  | done_ (term : Pattern)
  deriving DecidableEq

def State.wire (root : String) : State → Pattern
  | .eval sort t k => .apply (NativeTable.layout.eval sort) [t,stackWire root k]
  | .reduce sort t _ k => .apply (NativeTable.layout.reduce sort) [t,stackWire root k]
  | .ret sort t k => .apply (NativeTable.layout.ret sort) [t,stackWire root k]
  | .done_ t => value NativeTable.layout root t

abbrev Source (mode : String) := Config Pattern String String Witness mode

def decision (p : EvaluationLocalWords.Program) (mode : String) (t : Pattern) (word : Word) (stack : List Saved) : Source mode :=
  Configuration.dispatch (stackSource mode stack)
    ((Control.LocalStrategy.Offer.decision mode t) (Control.LocalStrategy.inspect p.interface mode t word))

def State.source (p : EvaluationLocalWords.Program) (mode : String) : State → Source mode
  | .eval _ t k => .search (.eval t (stackSource mode k))
  | .reduce _ t w k => decision p mode t w k
  | .ret _ t k => .search (.ret t (stackSource mode k))
  | .done_ t => .search (.ret t .nil)

def State.rank : State → Nat
  | .eval .. => 0
  | .reduce .. => 2
  | .ret .. => 1
  | .done_ _ => 0

def sortAt (p : EvaluationLocalWords.Program) (t : Pattern) : Except String String := do
  let .apply head _ := t | throw "expected a closed constructor term"
  let sig := ConstructorEquality.Wire.signature p.presentation
  let some (s,_) := sig head | throw s!"{head}: no ordinary constructor signature"
  unless ConstructorEquality.objectAt sig s t do throw s!"{head}: object differs from its constructor signature"
  return s

def frame (p : EvaluationLocalWords.Program) {mode head : String} (plan : Plan p mode head) (j : Nat)
    (parentSort : String) (siblings : List Pattern) : Except String Saved := do
  let some f := plan.visits[j]? | throw s!"{head}: no such field visit"
  let slot ← readPort p head f
  unless siblings.length + 1 = slot.parameters_.length do throw s!"{head}: incorrect number of saved operands"
  let result : Saved :=
    ⟨head,j,slot.sort,parentSort,siblings.take slot.index.val,siblings.drop slot.index.val,plan.suffix (j+1)⟩
  unless result.wellSorted (ConstructorEquality.Wire.signature p.presentation) do
    throw s!"{head}: saved operands do not fit their original fields"
  return result

def frameKeys (p : EvaluationLocalWords.Program) (mode : String) (tag : String) : List (String × String × Nat) :=
  p.presentation.terms.flatMap fun g =>
    match readPlan p mode g.label with
    | .error _ => []
    | .ok plan =>
      ((List.range plan.visits.length).filter (fun j => NativeTable.layout.frame g.label j == tag)).map
        (fun j => (g.label,g.category,j))

def readStack (p : EvaluationLocalWords.Program) (mode root : String) : String → Pattern → Except String (List Saved)
  | sort,.apply tag args => do
    if tag = NativeTable.layout.halt root ∧ sort = root ∧ args = [] then return []
    else
      let [(head,parentSort,j)] := frameKeys p mode tag | throw s!"{tag}: unknown or ambiguous saved field"
      match _reversed : args.reverse with
      | [] => throw s!"{tag}: missing outer continuation"
      | outer :: revSiblings =>
        let plan ← readPlan p mode head
        let f ← frame p plan j parentSort revSiblings.reverse
        unless f.portSort == sort do throw s!"{tag}: returned operand has the wrong sort"
        return f :: (← readStack p mode root parentSort outer)
  | _,_ => throw "expected a CEK continuation constructor"
termination_by _ pat => sizeOf pat
decreasing_by
  have mem : outer ∈ args := List.mem_reverse.mp (_reversed.symm ▸ List.mem_cons_self)
  have := List.sizeOf_lt_of_mem mem
  simp_wf
  omega

def readState (p : EvaluationLocalWords.Program) (mode root : String) (w : Pattern) : Except String State := do
  let state ← match w with
    | .apply tag [term,k] => do
      let sort ← sortAt p term
      let stack ← readStack p mode root sort k
      if tag == NativeTable.layout.eval sort then pure (.eval sort term stack)
      else if tag == NativeTable.layout.ret sort then pure (.ret sort term stack)
      else if tag == NativeTable.layout.reduce sort then do
        let .apply head _ := term | throw "expected an ordinary root"
        let plan ← readPlan p mode head
        pure (.reduce sort term plan.ending stack)
      else throw s!"{tag}: unknown machine phase"
    | .apply tag [term] => do
      unless tag == NativeTable.layout.done_ root do throw s!"{tag}: expected a final value"
      unless (← sortAt p term) == root do throw "finished value has the wrong sort"
      pure (.done_ term)
    | _ => throw "expected an emitted CEK state"
  unless state.wire root == w do throw "the state did not round-trip through its frame readback"
  return state

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames
