module

public import Mettapedia.GSLT.Control.Dispatch

/-!
# Controls for dispatch groups

The language of the controls: tags `a` and `b`, pairs of tags, and decisions `yes` and `no`, all values; the questions
`match (x, y)` and `match x`, which are no values.

* First match over `CaseA : match (a, x)`, `CaseB : match (x, b)`, `Default : match p`: `(a, b)` goes to `CaseA` and
  never to `CaseB` or `Default`; `(b, b)` goes to `CaseB`; `(b, a)` goes to `Default`. Reversing `CaseA` and `CaseB`
  sends
  `(a, b)` to `CaseB`. The lowered rules give the same outcomes; there are 6 of them.
* Without `Default` the group is not exhaustive, and its residual is exactly the uncovered argument `(b, a)`.
  `CaseA` after `Default` is unreachable. `CaseA` and `CaseB` overlap, so they are no exclusive group; `match (a, x)`
  and
  `match (b, x)` are an exhaustive exclusive group, and need no order.
* A repeated variable `(x, x)` is a linear shape with a premise `same(x₀, x₁) ~> yes`; without it the shape would also
  take `(a, b)`.
* A guard with no answer leaves the input pending and never falls through to the default; a guard answering no falls
  through.
* Two arms with the same result are told apart by their labels.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.DispatchControls

/-- The constructors of the controls. -/
inductive Op where
  | tagA | tagB | pair | yes | no | matchPair | matchTag
  deriving DecidableEq

/-- The sorts of the controls. -/
inductive Sorts where
  | tag | pair | decision | pairQuestion | tagQuestion
  deriving DecidableEq

abbrev Term : Type := ConTree Op

noncomputable abbrev view : TermView := TermView.ofConTree Op

/-- The sorted signature: tags are `a` and `b`, a pair holds two tags, a decision is yes or no, and the questions ask
about a pair or a tag. -/
abbrev signature : SortedSignature view where
  Sorts := Sorts
  constructors
    | .tag => [.tagA, .tagB]
    | .pair => [.pair]
    | .decision => [.yes, .no]
    | .pairQuestion => [.matchPair]
    | .tagQuestion => [.matchTag]
  arguments
    | .pair => [.tag, .tag]
    | .matchPair => [.pair]
    | .matchTag => [.tag]
    | _ => []
  nodup s := by cases s <;> decide

/-- The values: tags, pairs and decisions; the questions are no values. -/
def valuesDecl : Declaration view := ⟨[.tagA, .tagB, .pair, .yes, .no], fun _ => []⟩

abbrev a : Term := .node .tagA []
abbrev b : Term := .node .tagB []
abbrev pair (x y : Term) : Term := .node .pair [x, y]
abbrev askPair (p : Term) : Term := .node .matchPair [p]
abbrev askTag (x : Term) : Term := .node .matchTag [x]

/-- The value view of the signature: questions keep no constructor, so their sorts are opaque there. -/
noncomputable abbrev values : SortedSignature view := signature.values valuesDecl

theorem conforms_tag {t : Term} (tagged : t = a ∨ t = b) : Conforms values .tag t := by
  rcases tagged with rfl | rfl
  · exact .mk (c := Op.tagA) rfl (by decide) .nil
  · exact .mk (c := Op.tagB) rfl (by decide) .nil

theorem conforms_pair {x y : Term} (tx : x = a ∨ x = b) (ty : y = a ∨ y = b) :
    Conforms values .pair (pair x y) :=
  .mk (c := Op.pair) rfl (by decide) (.cons (conforms_tag tx) (.cons (conforms_tag ty) .nil))

theorem inhabited : values.Inhabited
  | .tag => ⟨a, conforms_tag (.inl rfl)⟩
  | .pair => ⟨pair a a, conforms_pair (.inl rfl) (.inl rfl)⟩
  | .decision => ⟨.node .yes [], .mk (c := Op.yes) rfl (by decide) .nil⟩
  | .pairQuestion => ⟨.var 0, .unshaped (by decide) rfl⟩
  | .tagQuestion => ⟨.var 0, .unshaped (by decide) rfl⟩

/-! ## First match -/

/-- Arm labels. -/
inductive Label where
  | caseA | caseB | default | eqArm | guarded | arm1 | arm2
  deriving DecidableEq

/-- Results. -/
inductive Answer where
  | resA (x : Term) | resB (x : Term) | resDef (p : Term) | same | diff | ok | fallback

/-- Questions of the premises: equality of two tags, and a guard with a fixed verdict. -/
inductive Question where
  | sameTag (x y : Term)
  | guard (verdict : Option Bool)

/-- A decision. -/
def decision (verdict : Bool) : Term := .node (if verdict then .yes else .no) []

/-- Answers to the premises, decisions. Equality of tags is the four positive rules of a judgment. -/
def answer : Question → Option Term
  | .sameTag (.node .tagA []) (.node .tagA []) => some (decision true)
  | .sameTag (.node .tagB []) (.node .tagB []) => some (decision true)
  | .sameTag (.node .tagA []) (.node .tagB []) => some (decision false)
  | .sameTag (.node .tagB []) (.node .tagA []) => some (decision false)
  | .sameTag _ _ => none
  | .guard verdict => verdict.map decision

abbrev hole : Shape Op := .hole
abbrev shapeA : Shape Op := .con .tagA []
abbrev shapeB : Shape Op := .con .tagB []

/-- The first binding. -/
def first (bindings : List Term) : Term := bindings.headD (.var 0)

/-- The second binding. -/
def second (bindings : List Term) : Term := (bindings.drop 1).headD (.var 0)

abbrev DArm : Type := Arm signature Label Question Answer

/-- The binding at a position a question reads. -/
def read (xs : List (Option Term)) (k : Nat) : Term := (xs.getD k none).getD (.var 0)

/-- A premise whose answer must be yes, reading the bindings at `reads`. -/
def yes (reads : List Nat) (ask : List (Option Term) → Question) : Premise signature Question :=
  ⟨reads, ask, .decision, .con .yes []⟩

theorem yes_sorted : WellSorted values .decision (.con .yes []) := by
  refine WellSorted.con (sig := values) (s := Sorts.decision) (c := Op.yes) (args := []) (by decide) .nil

/-- The pair shapes of the arms. -/
abbrev pairA : Shape Op := .con .pair [shapeA, hole]
abbrev pairB : Shape Op := .con .pair [hole, shapeB]

def caseA : DArm := ⟨.caseA, .con .matchPair [pairA], [], fun σ => .resA (first σ)⟩
def caseB : DArm := ⟨.caseB, .con .matchPair [pairB], [], fun σ => .resB (first σ)⟩
def default : DArm := ⟨.default, .con .matchPair [hole], [], fun σ => .resDef (first σ)⟩

def orderAB : List DArm := [caseA, caseB, default]
def orderBA : List DArm := [caseB, caseA, default]

/-- `(a, b)` fits `CaseA`, `CaseB` and `Default`; first match takes `CaseA`. -/
theorem first_match_ab :
    firstMatch answer orderAB (askPair (pair a b)) = .dispatched .caseA (.resA b) ∧
    firstMatch answer orderAB (askPair (pair b b)) = .dispatched .caseB (.resB b) ∧
    firstMatch answer orderAB (askPair (pair b a)) = .dispatched .default (.resDef (pair b a)) ∧
    firstMatch answer orderBA (askPair (pair a b)) = .dispatched .caseB (.resB a) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem sorted_tag (c : Op) (tagged : c = .tagA ∨ c = .tagB) :
    WellSorted values .tag (.con (Con := view.Con) c []) := by
  rcases tagged with rfl | rfl
  · exact WellSorted.con (sig := values) (s := Sorts.tag) (c := Op.tagA) (args := []) (by decide) .nil
  · exact WellSorted.con (sig := values) (s := Sorts.tag) (c := Op.tagB) (args := []) (by decide) .nil

theorem sorted_pairA : WellSorted values .pair pairA := by
  refine WellSorted.con (sig := values) (s := Sorts.pair) (c := Op.pair) (args := [shapeA, hole]) (by decide) ?_
  exact .cons (sorted_tag _ (.inl rfl)) (.cons .hole .nil)

theorem sorted_pairB : WellSorted values .pair pairB := by
  refine WellSorted.con (sig := values) (s := Sorts.pair) (c := Op.pair) (args := [hole, shapeB]) (by decide) ?_
  exact .cons .hole (.cons (sorted_tag _ (.inr rfl)) .nil)

theorem orderAB_sound : ∀ arm ∈ orderAB, Arm.Sound valuesDecl answer (sig := signature) Op.matchPair arm := by
  intro arm member
  simp only [orderAB, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨.inr ⟨[pairA], rfl, .cons sorted_pairA .nil⟩, fun p premise => by cases premise⟩
  · exact ⟨.inr ⟨[pairB], rfl, .cons sorted_pairB .nil⟩, fun p premise => by cases premise⟩
  · exact ⟨.inr ⟨[hole], rfl, .cons .hole .nil⟩, fun p premise => by cases premise⟩

/-- **The lowered rules agree**: on `match (a, b)` they answer `CaseA` and nothing else. -/
theorem lowered_ab :
    Lowered valuesDecl (graph answer) (sig := signature) orderAB (askPair (pair a b))
      (.dispatched .caseA (.resA b)) ∧
    ¬ Lowered valuesDecl (graph answer) (sig := signature) orderAB (askPair (pair a b))
      (.dispatched .caseB (.resB a)) ∧
    ¬ Lowered valuesDecl (graph answer) (sig := signature) orderAB (askPair (pair a b))
      (.dispatched .default (.resDef (pair a b))) := by
  have iff := fun r => lowered_iff (sig := signature) valuesDecl answer (c := Op.matchPair)
    (t := askPair (pair a b)) rfl
    (.cons (conforms_pair (.inl rfl) (.inr rfl)) .nil) orderAB_sound (r := r)
  refine ⟨(iff _).mpr ⟨rfl, rfl⟩, fun lowered => ?_, fun lowered => ?_⟩
  · have := ((iff _).mp lowered).1
    rw [first_match_ab.1] at this
    cases this
  · have := ((iff _).mp lowered).1
    rw [first_match_ab.1] at this
    cases this

/-- Six lowered rules: one firing rule per arm, one per question complement member (`match (b, x)` for `CaseA`,
`match (x, a)` for `CaseB`), and the exhausted rule. -/
theorem orderAB_rules : loweredRuleCount (sig := signature) valuesDecl orderAB = 6 := by decide

/-! ## Exhaustiveness, reachability and exclusive groups

These are decided on the arms' argument shapes, at the sort of the question's argument, in the value view. -/

/-- Without `Default` the residual is exactly the uncovered argument `(b, a)`. -/
theorem missing_arm_residual : residual values .pair [pairA, pairB] = [.con .pair [shapeB, .con .tagA []]] := rfl

theorem missing_arm_not_exhaustive : ¬ Exhaustive values .pair [pairA, pairB] := by
  have sorted : ∀ p ∈ [pairA, pairB], WellSorted values .pair p := by
    intro p member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact sorted_pairA
    · exact sorted_pairB
  rw [exhaustive_iff sorted inhabited, missing_arm_residual]
  simp

/-- With `Default` the group is exhaustive. -/
theorem orderAB_exhaustive : Exhaustive values .pair [pairA, pairB, hole] := by
  rw [exhaustive_iff (fun p member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact sorted_pairA
    · exact sorted_pairB
    · exact .hole) inhabited]
  rfl

/-- `CaseA` placed after `Default` is unreachable. -/
theorem shadowed_arm : ¬ Reachable values .pair [hole] pairA := by
  rw [reachable_iff (fun q member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    exact .hole) sorted_pairA inhabited]
  decide

/-- `CaseB` after `CaseA` is reachable: `(b, b)`. -/
theorem caseB_reachable : Reachable values .pair [pairA] pairB :=
  ⟨pair b b, conforms_pair (.inr rfl) (.inr rfl), fun q member => by
    simp only [List.mem_singleton] at member
    subst member
    rfl, rfl⟩

instance : Inhabited Term := ⟨.var 0⟩

/-- `CaseA` and `CaseB` overlap at `match (a, b)`: no exclusive group. -/
theorem overlapping : ¬ Exclusive [caseA, caseB] := by decide

def onlyA : DArm := ⟨.caseA, .con .matchPair [.con .pair [shapeA, hole]], [], fun σ => .resA (first σ)⟩
def onlyB : DArm := ⟨.caseB, .con .matchPair [.con .pair [shapeB, hole]], [], fun σ => .resB (first σ)⟩

/-- `match (a, x)` and `match (b, x)` are an exhaustive exclusive group, and first match is the same in either order. -/
theorem exclusive_ok : Exclusive [onlyA, onlyB] ∧
    residual values .pair [.con .pair [shapeA, hole], .con .pair [shapeB, hole]] = [] ∧
    ∀ t, firstMatch answer [onlyA, onlyB] t = firstMatch answer [onlyB, onlyA] t :=
  ⟨by decide, rfl, fun t => firstMatch_perm answer (by decide) (List.Perm.swap _ _ []) t⟩

/-! ## Repeated variables and guards are premises -/

def eqArm : DArm :=
  ⟨.eqArm, .con .matchPair [.con .pair [hole, hole]], [yes [0, 1] fun xs => .sameTag (read xs 0) (read xs 1)],
      fun _ => .same⟩
def diffArm : DArm := ⟨.default, .con .matchPair [hole], [], fun _ => .diff⟩

/-- `(x, x)` is the linear shape `(x₀, x₁)` with the premise `same(x₀, x₁) ~> yes`. -/
theorem repeated_variable :
    firstMatch answer [eqArm, diffArm] (askPair (pair a a)) = .dispatched .eqArm .same ∧
    firstMatch answer [eqArm, diffArm] (askPair (pair a b)) = .dispatched .default .diff := ⟨rfl, rfl⟩

def eqArmUnasked : DArm := ⟨.eqArm, .con .matchPair [.con .pair [hole, hole]], [], fun _ => .same⟩

/-- Without the premise the linear shape also takes `(a, b)`. -/
theorem repeated_variable_needs_premise :
    firstMatch answer [eqArmUnasked, diffArm] (askPair (pair a b)) = .dispatched .eqArm .same := rfl

def guardedArm (verdict : Option Bool) : DArm :=
  ⟨.guarded, .con .matchTag [hole], [yes [] fun _ => .guard verdict], fun _ => .ok⟩
def fallbackArm : DArm := ⟨.default, .con .matchTag [hole], [], fun _ => .fallback⟩

/-- **A guard with no answer leaves the input pending**, never falling through to the default; a guard answering no
falls through; a guard answering yes fires. -/
theorem guard_verdicts :
    firstMatch answer [guardedArm none, fallbackArm] (askTag a) = .pending .guarded ∧
    firstMatch answer [guardedArm (some false), fallbackArm] (askTag a) = .dispatched .default .fallback ∧
    firstMatch answer [guardedArm (some true), fallbackArm] (askTag a) = .dispatched .guarded .ok :=
  ⟨rfl, rfl, rfl⟩

/-- The lowered rules answer nothing where the guard has no answer. -/
theorem guard_pending_unlowered (r : Resolution Label Answer) :
    ¬ Lowered valuesDecl (graph answer) (sig := signature) [guardedArm none, fallbackArm] (askTag a) r := by
  intro lowered
  have := (lowered_iff (sig := signature) valuesDecl answer (c := Op.matchTag) (t := askTag a) rfl
    (.cons (conforms_tag (.inl rfl)) .nil)
    (fun arm member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · refine ⟨.inr ⟨[hole], rfl, .cons .hole .nil⟩, fun p premise => ?_⟩
        simp only [guardedArm, List.mem_singleton] at premise
        subst premise
        exact ⟨yes_sorted, fun _ a answered => by simp [yes, answer] at answered⟩
      · exact ⟨.inr ⟨[hole], rfl, .cons .hole .nil⟩, fun p premise => by cases premise⟩) (r := r)).mp lowered
  rw [guard_verdicts.1] at this
  obtain ⟨rfl, decided⟩ := this
  cases decided

/-! ## Premises in parallel

The lowered rules reject at a premise on its own answer, so premises that read no binding of one another combine in no
order: a no decides even beside a question without an answer. A premise that reads a binding is asked only once that
binding is known. -/

/-- An arm with two guards. -/
def twoGuards (first second : Option Bool) : DArm :=
  ⟨.guarded, .con .matchTag [hole], [yes [] fun _ => .guard first, yes [] fun _ => .guard second], fun _ => .ok⟩

/-- **A no beside a question without an answer falls through**, in either order; premises in order wait instead. -/
theorem pending_beside_no :
    firstMatch answer [twoGuards none (some false), fallbackArm] (askTag a) = .dispatched .default .fallback ∧
    firstMatch answer [twoGuards (some false) none, fallbackArm] (askTag a) = .dispatched .default .fallback ∧
    sequential answer (twoGuards none (some false)).premises [a] = none ∧
    verdict answer (twoGuards none (some false)).premises [a] = some false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **A yes beside a question without an answer waits**: the arm may still fire. -/
theorem pending_beside_yes :
    firstMatch answer [twoGuards none (some true), fallbackArm] (askTag a) = .pending .guarded ∧
    firstMatch answer [twoGuards (some true) none, fallbackArm] (askTag a) = .pending .guarded :=
  ⟨rfl, rfl⟩

/-- An arm whose second premise reads the binding of its first. -/
def dependent (first : Option Bool) : DArm :=
  ⟨.guarded, .con .matchTag [hole],
    [⟨[], fun _ => .guard first, .decision, hole⟩, yes [1] fun _ => .guard (some false)], fun _ => .ok⟩

/-- **A premise reading an unknown binding is not asked**: its no does not decide while the binding it reads waits,
and it does once that binding is known. -/
theorem dependent_waits :
    firstMatch answer [dependent none, fallbackArm] (askTag a) = .pending .guarded ∧
    firstMatch answer [dependent (some true), fallbackArm] (askTag a) = .dispatched .default .fallback :=
  ⟨rfl, rfl⟩

/-! ## The label is part of the outcome -/

def sameRow (label : Label) (verdict : Bool) : DArm :=
  ⟨label, .con .matchTag [hole], [yes [] fun _ => .guard (some verdict)], fun _ => .ok⟩

/-- **Same result, different returned arm**: both groups produce the same result, and their outcomes differ by the arm
that fired. -/
theorem same_result_different_arm :
    firstMatch answer [sameRow .arm1 true, sameRow .arm2 true] (askTag a) = .dispatched .arm1 .ok ∧
    firstMatch answer [sameRow .arm1 false, sameRow .arm2 true] (askTag a) = .dispatched .arm2 .ok ∧
    firstMatch answer [sameRow .arm1 true, sameRow .arm2 true] (askTag a) ≠
      firstMatch answer [sameRow .arm1 false, sameRow .arm2 true] (askTag a) := by
  have first : firstMatch answer [sameRow .arm1 true, sameRow .arm2 true] (askTag a) = .dispatched .arm1 .ok := rfl
  have second : firstMatch answer [sameRow .arm1 false, sameRow .arm2 true] (askTag a) = .dispatched .arm2 .ok :=
    rfl
  refine ⟨first, second, ?_⟩
  rw [first, second]
  intro same
  cases same

end Mettapedia.GSLT.Control.DispatchControls
