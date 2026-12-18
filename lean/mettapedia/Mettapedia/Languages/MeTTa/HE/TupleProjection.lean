module

public import Mettapedia.Languages.MeTTa.HE.CompletedDelivery

/-!
# Projection through a tuple of literal fields

The prepared program receives values. Splitting a tuple constructs an
unmarked tail. On the tuple path, re-evaluating the fields at an undefined
demand returns the same tail and the same bindings. Hence every continuation
of that path can consume the projection directly. The caller must separately
exclude equation and executable-head dispatch on every suffix. This result
does not justify skipping evaluation of a symbol-headed tail.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.TupleProjection

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.HE.CompletedDelivery

variable (s : Space) (d : GroundedDispatch) (b : Bindings)

theorem literal (x : GroundedValue) (live : List Atom) {fuel : Nat} (enough : 2 ≤ fuel) :
    evalAtom s d (.grounded x) Atom.undefinedType b fuel live = [(.grounded x, b)] := by
  cases fuel with
  | zero => omega
  | succ n =>
    apply evalAtom_leaf_of (by rfl) (by rfl) _ _ b (by
      change 1 ≤ n
      omega)
    · simp [getAtomTypes, accepts, Atom.undefinedType]
      split <;> simp
    · intro ty _ reject
      simp [accepts] at reject

def tuple (xs : List GroundedValue) : Atom := .expression (xs.map Atom.grounded)

theorem read_tuple (xs : List GroundedValue) (live : List Atom) {fuel : Nat}
    (enough : xs.length + 2 ≤ fuel) :
    interpretTuple s d (tuple xs) b fuel live = [(tuple xs, b)] := by
  induction xs generalizing fuel live with
  | nil =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [tuple, List.map_nil]
      rw [interpretTuple]
      rfl
  | cons x xs ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have room : 2 ≤ n := by simp at enough; omega
      cases xs with
      | nil =>
        simp only [tuple, List.map_cons, List.map_nil]
        rw [interpretTuple, literal s d b x _ room]
        rfl
      | cons y ys =>
        have tail := ih (.grounded x :: live) (fuel := n) (by simp at enough ⊢; omega)
        simp only [tuple, List.map_cons] at tail ⊢
        rw [interpretTuple, literal s d b x _ room]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        change (interpretTuple s d _ b n (.grounded x :: live)).map _ = _
        rw [tail]
        rfl

/-- The suffix invariant is about dispatch, independent of how the
consumer will use its argument. Check every possible future head. -/
def Inert : List GroundedValue → Prop
  | [] => True
  | x :: xs => d.isExecutable (.grounded x) = false ∧
      NoEquationMatch s (tuple (x :: xs)) ∧ Inert xs

theorem suffix (xs : List GroundedValue) (safe : Inert s d xs) (i : Nat) :
    Inert s d (xs.drop i) := by
  induction i generalizing xs with
  | zero => exact safe
  | succ i ih =>
    cases xs with
    | nil => exact safe
    | cons x xs => exact ih xs safe.2.2

theorem evaluate_suffix (xs : List GroundedValue) (safe : Inert s d xs)
    (live : List Atom) {fuel : Nat} (enough : xs.length + 4 ≤ fuel) :
    evalAtom s d (tuple xs) Atom.undefinedType b fuel live = [(tuple xs, b)] := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 3 := ⟨fuel - 3, by omega⟩
  cases xs with
  | nil =>
    have unit : typeCast Atom.unit Atom.undefinedType s b (n + 2) = [(Atom.unit, b)] := by
      unfold typeCast
      simp only [rawTypeLookup, getAtomTypes, Atom.unit, List.isEmpty_nil, ↓reduceIte]
      apply typeCastLoop_accepted (by rfl) (by change 1 ≤ n + 2; omega)
      · intro t _ h
        simp [accepts] at h
      · simp [accepts]
    change evalAtom s d Atom.unit _ _ _ _ = _
    rw [evalAtom]
    exact unit
  | cons x xs =>
    have fields := read_tuple s d b (x :: xs) (Atom.undefinedType :: live)
      (fuel := n + 1) (by simp at enough ⊢; omega)
    have call := invoke_completed (operator := .grounded x)
      (arguments := xs.map Atom.grounded) safe.1 (by rfl) safe.2.1 (by rfl)
      Atom.undefinedType b n live none
    have headType : ∃ name, getAtomTypes s (.grounded x) = [.symbol name] := by
      cases x <;> simp [getAtomTypes, getGroundedType, Atom.undefinedType]
      split <;> simp
    obtain ⟨name, headType⟩ := headType
    simp only [tuple, List.map_cons] at fields ⊢
    apply evalAtom_of_interpretExpression ⟨_, _, rfl⟩ (by rfl) (by rfl)
    · rw [interpretExpression]
      simp only [headType, List.flatMap_cons, isFunctionType, Bool.false_eq_true,
        ↓reduceIte, List.flatMap_nil, List.any_cons, Bool.not_false, Bool.true_or,
        fields, call, List.append_nil]
      rfl
    · simp [isErrorAtom]

/-- Compose two actual HE operations with an arbitrary consumer. The
consumer can itself fail, suspend or have multiple identical answers. -/
theorem destructure_resume {α : Type} (x : GroundedValue) (xs : List GroundedValue)
    (safe : Inert s d (x :: xs)) (live : List Atom)
    (k : Atom → Atom → Bindings → List α) {fuel : Nat}
    (enough : xs.length + 4 ≤ fuel) :
    (minimalStep s d (.expression [.symbol "decons-atom", tuple (x :: xs)]) b
      (fuel + 1) live).flatMap (fun entry => match entry with
        | (.expression [head, rest], env) =>
            (evalAtom s d rest Atom.undefinedType env fuel live).flatMap fun r => k head r.1 r.2
        | _ => []) = k (.grounded x) (tuple xs) b := by
  have split : minimalStep s d (.expression [.symbol "decons-atom", tuple (x :: xs)])
      b (fuel + 1) live = [(.expression [.grounded x, tuple xs], b)] := by
    simp only [tuple, List.map_cons]
    rw [minimalStep]
  rw [split]
  simp [evaluate_suffix s d b xs safe.2.2 live enough]

/-- At zero fuel even one literal tuple has no answer. -/
theorem empty_allowance (x : GroundedValue) (live : List Atom) :
    interpretTuple s d (tuple [x]) b 0 live ≠ [(tuple [x], b)] := by
  rw [interpretTuple]
  simp

open CompletedDelivery.Controls

/-- Deconstructing a tuple may expose callable syntax. Returning the
literal suffix directly would give a different answer. -/
theorem callable_tail :
    ∃ n, ∀ k live,
      minimalStep wrapSpace GroundedDispatch.none
        (.expression [.symbol "decons-atom", .expression [.grounded (.int 0), .symbol "foo"]])
        Bindings.empty (n + k + 1) live =
          [(.expression [.grounded (.int 0), fooCall], Bindings.empty)] ∧
      evalAtom wrapSpace GroundedDispatch.none fooCall Atom.undefinedType Bindings.empty
        (n + k) live ≠ [(fooCall, Bindings.empty)] := by
  obtain ⟨n, h⟩ := completedProvenance_not_fixpoint
  refine ⟨n, fun k live => ⟨?_, ?_⟩⟩
  · rw [minimalStep]
  · rw [(h k live).2]
    simp [fooCall, bar]

/-- Even a tuple with purely numeric fields can match an equation.
Its source form changes meaning under this edit, but the same retained
tuple delivered as a completed value still denotes the original result. -/
theorem numeric_tail_edit :
    let arg := tuple [.int 1, .int 2]
    let rhs := tuple [.int 9]
    let base := Space.ofList []
    let changed := base.add (equation arg rhs)
    evalAtom base GroundedDispatch.none arg Atom.undefinedType Bindings.empty 16 [] =
        [(arg, Bindings.empty)] ∧
    evalAtom changed GroundedDispatch.none arg Atom.undefinedType Bindings.empty 16 [] =
        [(rhs, Bindings.empty)] ∧
    completedCallReturn changed arg Atom.undefinedType Bindings.empty 16 =
        [(arg, Bindings.empty)] := by
  decide +kernel

end Mettapedia.Languages.MeTTa.HE.TupleProjection
