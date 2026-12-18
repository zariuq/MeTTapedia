module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns

/-!
# Using a captured remainder at a constructor

A variable bound to a whole vector, bag or set can supply its elements
to the same kind of collection with an empty prefix. Both readings move
the members to the argument's scope. Failure to close an escaping binder
therefore agrees as well. A variable of collection sort alone does not
license the splice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match Substitution

namespace Remainder

private theorem down (k : Nat) (xs : List Pattern) :
    xs.mapM (lowerBVars? 0 k) = lowerBVarsList? 0 k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,ih,lowerBVarsList?]
    cases lowerBVars? 0 k x <;> cases lowerBVarsList? 0 k xs <;> rfl

private theorem up (k : Nat) (xs : List Pattern) :
    xs.mapM (fun x => some (liftBVars 0 k x)) = some (liftBVarsList 0 k xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.mapM_cons,ih]; rfl

theorem movement (home dest : Nat) (kind : CollType) (xs : List Pattern) :
    moveBVars home dest (.collection kind xs none) =
      (xs.mapM (moveBVars home dest)).map (.collection kind · none) := by
  by_cases le : home ≤ dest
  · have eq : moveBVars home dest = fun x => some (liftBVars 0 (dest - home) x) :=
      funext fun _ => ite_eq_left le
    simp only [eq,up,liftBVars,Option.map_some]
  · have eq : moveBVars home dest = lowerBVars? 0 (home - dest) :=
      funext fun _ => ite_eq_right le
    rw [eq,down,lowerBVars?]

variable {bs : Bindings} {kind : CollType} {name key : String} {xs : List Pattern}

def Holds (bs : Bindings) (name : String) (kind : CollType) :=
  ∃ key xs, bs.find? (·.1 == name) = some (key,Pattern.collection kind xs none)

theorem at_use (value : Holds bs name kind) (sites : Pattern) (d : Nat) :
    applyBindingsMoved? sites bs d (.fvar name) =
      applyBindingsMoved? sites bs d (.collection kind [] (some name)) := by
  obtain ⟨_,xs,atKey⟩ := value
  simp only [applyBindingsMoved?,applyBindingsMovedList?,restSpliceMoved?,atKey,BEq.rfl,↓reduceIte]
  cases captureDepth name 0 sites with
  | none => rfl
  | some h =>
    dsimp only
    rw [movement]
    cases xs.mapM (moveBVars h d) <;> rfl

/-- This covers an arbitrary argument, with the original constructor
and all of its other fields intact. -/
theorem field (value : Holds bs name kind) (sites : Pattern) (d : Nat)
    (head : String) (before after : List Pattern) :
    applyBindingsMoved? sites bs d (.apply head (before ++ .fvar name :: after)) =
    applyBindingsMoved? sites bs d (.apply head (before ++ .collection kind [] (some name) :: after)) := by
  simp only [applyBindingsMoved?]
  congr 1
  induction before with
  | nil => simp only [List.nil_append,applyBindingsMovedList?,at_use value]
  | cons x tail ih => simp only [List.cons_append,applyBindingsMovedList?,ih]

theorem request_eq (value : Holds bs name kind) (f : Frame) (ordinary : f.address = none)
    (d : Nat) (head : String) (before after : List Pattern) :
    (request .schematic f d (.apply head (before ++ .fvar name :: after))).offer bs =
    (request .schematic f d (.apply head (before ++ .collection kind [] (some name) :: after))).offer bs := by
  rw [request_exact,request_exact]
  simp only [Inputs.send,ordinary]
  exact field value _ _ _ _ _

/-- The occurrence that binds a vector suffix determines the value
without a groundness or closed-element hypothesis. -/
theorem tail (r : RewriteRule) (op x : String) (a : Pattern)
    (shape : r.left = .apply op [.collection .vec [.fvar x] (some name)])
    (direct : r.bindings = none) (different : x ≠ name)
    (read : bs ∈ Inputs.schematic.matchLeft r
      (.apply op [.collection .vec (a :: xs) none])) :
    bs = [(name,.collection .vec xs none),(x,a)] := by
  have zero (y : String) (path : List Nat) (v : Pattern) :
      Inputs.schematic.leftValue r y path 0 v = some v := by
    simp only [Inputs.leftValue,direct,Inputs.atBinding]
    have free : binderFree r.left = true := by rw [shape]; rfl
    cases stamp : captureDepth y 0 r.left with
    | none => simp [moveBVars,liftBVars_zero]
    | some here =>
      have low := captureDepth_of_binderFree y 0 r.left free here stamp
      simp [moveBVars,low,liftBVars_zero]
  have distinct := beq_eq_false_iff_ne.mpr different
  unfold Inputs.matchLeft at read
  simp [shape,matchPatternReading,matchArgsReading,readBinding,zero,mergeBindingsWith,
    List.find?,distinct] at read
  exact read

theorem recursive_call (r : RewriteRule) (op x : String) (a : Pattern)
    (shape : r.left = .apply op [.collection .vec [.fvar x] (some name)])
    (direct : r.bindings = none) (different : x ≠ name)
    (read : bs ∈ Inputs.schematic.matchLeft r
      (.apply op [.collection .vec (a :: xs) none])) (d : Nat) :
    let f := Inputs.schematic.start r
    (request .schematic f d (.apply op [.fvar name])).offer bs =
    (request .schematic f d (.apply op [.collection .vec [] (some name)])).offer bs := by
  apply request_eq (name := name) (kind := .vec) (before := [])
  · rw [tail r op x a shape direct different read]
    exact ⟨name,xs,by simp⟩
  · simp [Inputs.start,Address.start,direct]

theorem missing (name : String) (kind : CollType) :
    applyBindingsMoved? (.fvar name) [] 0 (.fvar name) ≠
      applyBindingsMoved? (.fvar name) [] 0 (.collection kind [] (some name)) := by
  simp [applyBindingsMoved?,applyBindingsMovedList?,restSpliceMoved?]

theorem captured_open :
    let env := [("xs", Pattern.collection .vec [.bvar 0,.bvar 0] none)]
    let site := Pattern.lambda (some "x") (.fvar "xs")
    applyBindingsMoved? site env 2 (.collection .vec [] (some "xs")) =
        some (.collection .vec [.bvar 1,.bvar 1] none) ∧
      applyBindingsMoved? site env 0 (.collection .vec [] (some "xs")) = none := by
  decide +kernel

#print axioms movement
#print axioms request_eq
#print axioms recursive_call
#print axioms missing
#print axioms captured_open

end Remainder
end Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns
