module

public import Mettapedia.GSLT.Control.LocalStrategyRuns
public import Mettapedia.GSLT.Distinction.OrderedScheduleTransport

/-! # Compiling a restriction on root attempts into local strategy instructions

A known-empty root scan can advance without inspecting a guest rule. This is
valid through a field call when replacing that field preserves the parent's
restriction. Subsidiaries make their own decisions on the child they receive.
Every finite return retains its complete word of guest occurrences.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.LocalStrategy.RootRestriction
variable {T M F E : Type}

def strip (stopped : Bool) : List (Item M F) → List (Item M F)
  | [] => []
  | .root :: rest => if stopped then strip stopped rest else .root :: strip stopped rest
  | item :: rest => item :: strip stopped rest

@[simp] theorem strip_false (word : List (Item M F)) : strip false word = word := by
  induction word with
  | nil => rfl
  | cons i more ih => cases i <;> simp [strip,ih]

theorem strip_visits (stop : Bool) (fs : List F) (tail : List (Item M F)) :
    strip stop (fs.map (fun f => Item.field f none) ++ tail) =
      fs.map (fun f => Item.field f none) ++ strip stop tail := by
  induction fs with
  | nil => rfl
  | cons _ rest ih => simp [strip,ih]

/-- The source discipline gives a definitive empty frontier at these roots. -/
def restrict (l : Language T M F E) (stop : T → Bool) : Language T M F E :=
  {l with roots := fun t => if stop t then [] else l.roots t, closed := fun t => stop t || l.closed t}

/-- The compiled plan skips these attempts and retains the ordinary guest scanner. -/
def specialize (l : Language T M F E) (stop : T → Bool) : Language T M F E :=
  {l with word := fun m t => strip (stop t) (l.word m t)}

def stable (l : Language T M F E) (stop : T → Bool) :=
  ∀ t f p, l.locate t f = some p → ∀ u, stop (p.put u) = stop t

private def offer (stopped : Bool) : Offer T M F E → Offer T M F E
  | .child sub p tail => .child sub p (strip stopped tail)
  | .root first more => .root first more
  | .value => .value
  | .stuck => .stuck
  | .pending => .pending

private theorem next_offer {l : Language T M F E} {stop : T → Bool} {m t word out}
    (h : Offers (restrict l stop) m t word out) :
    Offers (specialize l stop) m t (strip (stop t) word) (offer (stop t) out) := by
  induction h with
  | value h => exact .value h
  | stuck h => exact .stuck h
  | child selected => exact .child selected
  | missing absent => exact .missing absent
  | guardHit holds selected => exact .guardHit holds selected
  | guardFieldMissing holds absent => exact .guardFieldMissing holds absent
  | guardSkip different _ ih => exact .guardSkip different ih
  | guardMissing absent => exact .guardMissing absent
  | fire found =>
    cases st : stop t with
    | false => simpa [strip,st,offer] using (Offers.fire (l := specialize l stop) (rest := _) (by simpa [restrict,st,specialize] using found))
    | true => simp [restrict,st] at found
  | wait empty open_ =>
    have st : stop t = false := (Bool.or_eq_false_iff.mp open_).1
    have closed := (Bool.or_eq_false_iff.mp open_).2
    simpa [strip,st,offer] using (Offers.wait (l := specialize l stop) (rest := _) (by simpa [restrict,st,specialize] using empty) closed)
  | pass empty closed _ ih =>
    cases st : stop t with
    | true => simpa [strip,st] using ih
    | false =>
      simp only [strip,st,Bool.false_eq_true,ite_false,strip_false] at ih ⊢
      exact .pass (by simpa [restrict,st,specialize] using empty)
        (by simpa [restrict,st,specialize] using closed) ih

private theorem read {l : Language T M F E} {stop : T → Bool} {m t word} :
    inspect (specialize l stop) m t (strip (stop t) word) =
      offer (stop t) (inspect (restrict l stop) m t word) :=
  (inspect_iff ..).mpr (next_offer ((inspect_iff ..).mp rfl))

private theorem child_site {l : Language T M F E} {m t word sub p rest}
    (selected : Offers l m t word (.child sub p rest)) : ∃ f, l.locate t f = some p := by
  generalize eq : Offer.child sub p rest = out at selected
  induction selected <;> cases eq
  all_goals first | exact ⟨_,by assumption⟩ | apply_assumption; rfl

theorem forward {l : Language T M F E} {stop : T → Bool} (preserves : stable l stop)
    {m t word w a} (run : Evaluates (restrict l stop) m t word w a) :
    Evaluates (specialize l stop) m t (strip (stop t) word) w a := by
  induction run with
  | value selected => exact .value (next_offer selected)
  | contract selected member _ ih => exact .contract (next_offer selected) member ih
  | field selected _ _ child rest =>
    obtain ⟨f,site⟩ := child_site selected
    exact .field (next_offer selected) child (by simpa only [preserves _ f _ site] using rest)

private theorem backward_aux {l : Language T M F E} {stop : T → Bool} (preserves : stable l stop)
    {m t compiled w a} (run : Evaluates (specialize l stop) m t compiled w a) :
    ∀ word, compiled = strip (stop t) word → Evaluates (restrict l stop) m t word w a := by
  induction run with
  | @value m t _ selected =>
    rintro word rfl
    have seen := (inspect_iff ..).mpr selected
    rw [read] at seen
    cases actual : inspect (restrict l stop) m t word <;> simp [actual,offer] at seen
    exact .value ((inspect_iff ..).mp actual)
  | @contract m t _ e v first more w a selected member _ ih =>
    rintro word rfl
    have seen := (inspect_iff ..).mpr selected
    rw [read] at seen
    cases actual : inspect (restrict l stop) m t word <;> simp [actual,offer] at seen
    obtain ⟨rfl,rfl⟩ := seen
    exact .contract ((inspect_iff ..).mp actual) member (ih _ rfl)
  | @field m t _ sub p rest w v z a selected _ _ child later =>
    rintro word rfl
    have seen := (inspect_iff ..).mpr selected
    rw [read] at seen
    cases actual : inspect (restrict l stop) m t word <;> simp [actual,offer] at seen
    obtain ⟨rfl,rfl,rfl⟩ := seen
    have picked := (inspect_iff ..).mp actual
    obtain ⟨f,site⟩ := child_site picked
    exact .field picked (child _ rfl) (later _ (by rw [preserves _ f _ site]))

theorem runs_iff {l : Language T M F E} {stop : T → Bool} (preserves : stable l stop)
    (m : M) (t a : T) (w : List E) :
    Path (specialize l stop) (.search (.eval (kind := m) t .nil)) w (.search (.ret a .nil)) ↔
    Evaluates (restrict l stop) m t (l.word m t) w a := by
  rw [machine_iff]
  exact ⟨fun h => backward_aux preserves h _ rfl,forward preserves⟩

/-- At the final instruction, a closed empty frontier is exactly the
condition for erasing a root attempt without changing its offer. -/
theorem terminal_iff (l : Language T M F E) (m : M) (t : T) :
    inspect l m t [.root] = inspect l m t [] ↔ l.roots t = [] ∧ l.closed t = true := by
  cases h : l.roots t <;> cases c : l.closed t <;> cases a : l.accepts m t <;> simp [inspect,h,c,a]
open Mettapedia.Machines.Refocusing
open Mettapedia.GSLT.Distinction (OrderedSimulation)

/-- Frames on the two machines retain the same reconstruction function.
Every possible return to that frame gives the compiled residual word. -/
inductive Stacks (stop : T → Bool) {root : M} :
    {kind : M} → Stack T M F E root kind → Stack T M F E root kind → Prop where
  | nil : Stacks stop (root := root) (.nil : Stack T M F E root root) .nil
  | push {outer inner : M} {k k' : Stack T M F E root outer} {put : T → T} {rest rest' : List (Item M F)}
      (parent : Stacks stop k k') (resume : ∀ v, rest' = strip (stop (put v)) rest) :
      Stacks stop (kind := inner) (k.cons ⟨put,rest⟩) (k'.cons ⟨put,rest'⟩)

inductive Related (stop : T → Bool) {root : M} : Config T M F E root → Config T M F E root → Prop where
  | eval {m} {k k' : Stack T M F E root m} (stack : Stacks stop k k') (t : T) :
      Related stop (.search (.eval t k)) (.search (.eval t k'))
  | ret {m} {k k' : Stack T M F E root m} (stack : Stacks stop k k') (v : T) :
      Related stop (.search (.ret v k)) (.search (.ret v k'))
  | focus {m} {k k' : Stack T M F E root m} (stack : Stacks stop k k') (r : T × (E × T) × List (E × T)) :
      Related stop (.focus k r) (.focus k' r)
  | attempt {m} {k k' : Stack T M F E root m} (stack : Stacks stop k k') (r : T × (E × T) × List (E × T)) (e : E × T) :
      Related stop (.attempt k r e) (.attempt k' r e)
  | blocked {m} {k k' : Stack T M F E root m} (stack : Stacks stop k k') (t : T) :
      Related stop (.blocked k t) (.blocked k' t)

theorem Stacks.plug {stop : T → Bool} {root m : M} {k k' : Stack T M F E root m}
    (h : Stacks stop k k') (t : T) : k.plug t = k'.plug t := by
  induction h generalizing t with
  | nil => rfl
  | push _ _ ih => exact ih _

private theorem dispatch {l : Language T M F E} {stop : T → Bool} (preserves : stable l stop)
    {root m : M} {k k' : Stack T M F E root m} (paired : Stacks stop k k') (t : T) (word : List (Item M F)) :
    Related stop (Configuration.dispatch k ((inspect (restrict l stop) m t word).decision m t))
      (Configuration.dispatch k' ((inspect (specialize l stop) m t (strip (stop t) word)).decision m t)) := by
  rw [read]
  cases h : inspect (restrict l stop) m t word with
  | value => exact .ret paired _
  | stuck | pending => exact .blocked paired _
  | root first more => exact .focus paired _
  | child sub p rest =>
    obtain ⟨f,located⟩ := child_site ((inspect_iff ..).mp h)
    exact .eval (.push paired (fun v => by rw [preserves _ f _ located])) _

private theorem attempts {stop : T → Bool} {root m : M} {k k' : Stack T M F E root m}
    (paired : Stacks stop k k') (r : T × (E × T) × List (E × T)) (choices : List (E × T)) :
    List.Forall₂ (Related stop) (choices.map (.attempt k r)) (choices.map (.attempt k' r)) := by
  induction choices with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.attempt paired _ _) ih

/-- Each paid frame-machine transition has exactly the same ordered
successor occurrences, including duplicate candidates and blocked states. -/
theorem ordered {l : Language T M F E} {stop : T → Bool} (preserves : stable l stop) (root : M) :
    OrderedSimulation ((machine (restrict l stop)).machine root) ((machine (specialize l stop)).machine root)
      (Related stop) where
  halted := by
    intro x y h
    cases h with
    | ret paired _ => cases paired <;> rfl
    | eval | focus | attempt | blocked => rfl
  step := by
    intro x y h
    cases h with
    | eval paired t => exact .cons (dispatch preserves paired t _) .nil
    | blocked => exact .nil
    | focus paired r => exact attempts paired r _
    | attempt paired r e => exact .cons (.eval paired e.2) .nil
    | ret paired v =>
      cases paired with
      | nil => exact .nil
      | @push outer inner k k' put rest rest' parent resume =>
        change List.Forall₂ _ [Configuration.dispatch k (Offer.decision outer (put v)
          (inspect (restrict l stop) outer (put v) rest))] [Configuration.dispatch k' (Offer.decision outer (put v)
          (inspect (specialize l stop) outer (put v) rest'))]
        rw [resume v]
        exact .cons (dispatch preserves parent _ _) .nil

/-- Observations at one physical machine state. The focused alternative
list records both candidate identity and order, even for equal endpoints. -/
structure Observation (T E : Type) where
  term : T
  stable : Bool
  answer : Option T
  alternatives : List (E × T)
  events : List E

def observe {root : M} (q : Config T M F E root) : Observation T E where
  term := q.readback
  stable := q.stable
  answer := match q with | .search s => Mettapedia.Machines.Refocusing.answer s | _ => none
  alternatives := match q with | .focus _ r => r.2.1 :: r.2.2 | _ => []
  events := eventAt q

theorem observations {stop : T → Bool} {root : M} {q r : Config T M F E root} (h : Related stop q r) :
    observe q = observe r := by
  cases h with
  | ret paired v =>
    cases paired with
    | nil => rfl
    | @push outer inner k k' put rest rest' parent resume =>
      exact congrArg (fun t => (⟨t,false,none,[],[]⟩ : Observation T E)) (parent.plug (put v))
  | eval paired t => exact congrArg (fun x => (⟨x,false,none,[],[]⟩ : Observation T E)) (paired.plug t)
  | blocked paired t => exact congrArg (fun x => (⟨x,true,none,[],[]⟩ : Observation T E)) (paired.plug t)
  | focus paired r => exact congrArg (fun x => (⟨x,true,none,r.2.1 :: r.2.2,[]⟩ : Observation T E)) (paired.plug r.1)
  | attempt paired r e => exact congrArg (fun x => (⟨x,false,none,[],[e.1]⟩ : Observation T E)) (paired.plug r.1)

/-- Complete ordered frontiers agree under readback at every machine fuel. -/
theorem frontier {l : Language T M F E} {stop : T → Bool} (preserves : stable l stop)
    (root : M) (t : T) (fuel : Nat) :
    (((machine (restrict l stop)).machine root).runFrontier fuel [.search (.eval t .nil)]).map observe =
    (((machine (specialize l stop)).machine root).runFrontier fuel [.search (.eval t .nil)]).map observe := by
  have eqView {xs ys : List (Config T M F E root)} (hs : List.Forall₂ (Related stop) xs ys) :
      xs.map observe = ys.map observe := by
    induction hs with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons,observations h,ih]
  exact eqView ((ordered preserves root).runFrontier fuel (.cons (.eval .nil t) .nil))

theorem infinite_iff {l : Language T M F E} {stop : T → Bool} (preserves : stable l stop)
    (root : M) (t : T) (stream : Nat → Observation T E) :
    OrderedSimulation.ObservesInfinite ((machine (restrict l stop)).machine root)
      (.search (.eval t .nil)) observe stream ↔
    OrderedSimulation.ObservesInfinite ((machine (specialize l stop)).machine root)
      (.search (.eval t .nil)) observe stream :=
  (ordered preserves root).infinite_observations (.eval .nil t) observe observe (fun _ _ h => observations h) stream

end Mettapedia.GSLT.Control.LocalStrategy.RootRestriction
