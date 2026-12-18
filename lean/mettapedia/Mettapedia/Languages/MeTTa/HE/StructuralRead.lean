module

public import Mettapedia.Languages.MeTTa.HE.KindArgumentCode
public import Mettapedia.Languages.MeTTa.HE.TupleProjection

/-!
# Structural reads in a prepared HE equation

The operator at every suffix matters, including operators which are themselves
expressions. Check the operator type, dispatch and equation exclusions as the
tree is classified. A successful classification authorizes a recursive consumer
to take either part by value. The fuel bound is a sufficient source allowance.

A held metatype read has a different justification. It can observe a root
even when the subject could be an active call. A variable reads the current
substitution. A fixed outer constructor needs no traversal of its children.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.StructuralRead

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Subst subst)
open CompletedDelivery

inductive Read where
  | constant (tag : Atom)
  | slot (name : String)

def compile : Atom → Read
  | .var v => .slot v
  | .symbol _ => .constant Atom.symbolType
  | .grounded _ => .constant Atom.groundedType
  | .expression _ => .constant Atom.expressionType

def observe (σ : Subst) : Read → Atom
  | .constant t => t
  | .slot v => getMetaType ((σ v).getD (.var v))

theorem observe_subst (σ : Subst) (a : Atom) :
    observe σ (compile a) = getMetaType (subst σ a) := by
  cases a <;> simp [subst, compile, observe, getMetaType]

theorem observe_iff (σ : Subst) (a t : Atom) :
    Spec.Eval.MetaTypeRel (subst σ a) t ↔ t = observe σ (compile a) := by
  rw [observe_subst]
  exact ⟨KindArgumentCode.meta_unique, fun e => e.symm ▸ KindArgumentCode.meta_total _⟩

theorem alias_changes_root :
    let a := Atom.var "t"
    observe (fun _ => some (.symbol "leaf")) (compile a) ≠
      observe (fun _ => some (.expression [])) (compile a) := by decide

/-- An empty construction and a literal unit have the same undefined
type. For the shared formal of equality this check preserves the incoming
bindings for every peer type. -/
theorem unit_peer (s : Space) (peer : Atom) (b : Bindings) {fuel : Nat} (enough : 0 < fuel) :
    (getAtomTypes s (.expression [])).flatMap (fun t => matchTypes peer t b fuel) = [b] ∧
    (getAtomTypes s Atom.unit).flatMap (fun t => matchTypes t peer b fuel) = [b] := by
  have ty : getAtomTypes s Atom.unit = [Atom.undefinedType] := by
    simp [getAtomTypes, Atom.unit]
  have cost : matchFuel Atom.undefinedType ≤ fuel := enough
  change (getAtomTypes s Atom.unit).flatMap _ = _ ∧ _
  rw [ty]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact ⟨matchTypes_accepted_right (by rfl) (by simp [accepts]) b cost,
         matchTypes_accepted (by rfl) (accepts_undefined peer) b cost⟩

/-- Each constructor stores the evidence required by HE at this cut.
The tail is classified even when the caller uses only the first field. -/
inductive Stable (s : Space) (d : GroundedDispatch) : Atom → Nat → Prop where
  | leaf {x : Atom} {name : String} (leaf : isLeaf x = true)
      (clean : isEmptyOrError x = false) (kind : getAtomTypes s x = [.symbol name]) :
      Stable s d x 2
  | unit : Stable s d (.expression []) 4
  | pair {x : Atom} {xs : List Atom} {name : String} {i j : Nat}
      (first : Stable s d x i) (rest : Stable s d (.expression xs) j)
      (kind : getAtomTypes s x = [.symbol name])
      (inactive : d.isExecutable x = false)
      (ordinary : minimalInstruction (.expression (x :: xs)) = false)
      (clean : isErrorAtom (.expression (x :: xs)) = false)
      (excluded : NoEquationMatch s (.expression (x :: xs))) :
      Stable s d (.expression (x :: xs)) (max i j + 3)

variable {s : Space} {d : GroundedDispatch} {x : Atom} {xs : List Atom} {n : Nat}

theorem Stable.clean (safe : Stable s d x n) : isEmptyOrError x = false := by
  cases safe with
  | leaf _ h _ => exact h
  | unit => rfl
  | pair _ _ _ _ _ e _ => simp [isEmptyOrError, isEmptyAtom, Atom.empty, e]

def Value (s : Space) (d : GroundedDispatch) (a : Atom) (bound : Nat) : Prop :=
  ∀ (b : Bindings) (live : List Atom) (fuel : Nat), bound ≤ fuel →
    evalAtom s d a Atom.undefinedType b fuel live = [(a, b)]

def Fields (s : Space) (d : GroundedDispatch) (a : Atom) (bound : Nat) : Prop :=
  ∀ (xs : List Atom), a = .expression xs →
    ∀ (b : Bindings) (live : List Atom) (fuel : Nat), bound ≤ fuel →
      interpretTuple s d a b fuel live = [(a, b)]

theorem stable_read (safe : Stable s d x n) : Value s d x n ∧ Fields s d x n := by
  induction safe with
  | @leaf a name leaf clean kind =>
    constructor
    · intro b live fuel enough
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      apply evalAtom_leaf_of leaf (by rfl) _ _ b (by change 1 ≤ k; omega)
      · simp [kind, accepts_undefined]
      · simp [accepts_undefined]
    · rintro xs rfl
      contradiction
  | unit =>
    constructor
    · intro b live fuel enough
      exact TupleProjection.evaluate_suffix s d b [] (by constructor) live (by simpa using enough)
    · rintro xs _ b live (_|fuel) enough
      · omega
      · rw [interpretTuple]
        rfl
  | @pair a as name i j h t kind inactive ordinary clean excluded ih it =>
    have fields : Fields s d (.expression (a :: as)) (max i j + 1) := by
      rintro _ _ b live (_|k) enough
      · omega
      cases as with
      | nil =>
        rw [interpretTuple, ih.1 b _ _ (by omega)]
        simp [tupleSingleton, h.clean]
      | cons y ys =>
        rw [interpretTuple, ih.1 b _ _ (by omega)]
        simp only [List.flatMap_cons, List.flatMap_nil, h.clean, Bool.false_eq_true,
          ite_false, List.append_nil]
        rw [it.2 _ rfl b _ _ (by omega)]
        simp [t.clean, atomElements]
    constructor
    · intro b live fuel enough
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
      have call := invoke_completed inactive ordinary excluded clean
        Atom.undefinedType b k live none
      have args := fields _ rfl b (Atom.undefinedType :: live) (k + 1) (by omega)
      apply evalAtom_of_interpretExpression ⟨_, _, rfl⟩
        (by simp [isEmptyOrError, isEmptyAtom, Atom.empty, clean]) (by rfl)
      · rw [interpretExpression]
        simp only [kind, List.flatMap_cons, isFunctionType, Bool.false_eq_true,
          ↓reduceIte, List.flatMap_nil, List.any_cons, Bool.not_false, Bool.true_or,
          args, call, List.append_nil]
        rfl
      · simpa using clean
    · intro xs eq b live fuel enough
      exact fields xs eq b live fuel (by omega)

theorem split (safe : Stable s d (.expression (x :: xs)) n) :
    ∃ i j, i < n ∧ j < n ∧ Stable s d x i ∧ Stable s d (.expression xs) j := by
  cases safe with
  | leaf impossible => contradiction
  | pair h t _ _ _ _ _ => exact ⟨_, _, by omega, by omega, h, t⟩

/-- Either projection can be passed to another call. Keep the same
realized bindings and the complete ordered result of its consumer. -/
theorem resume {A : Type} (safe : Stable s d (.expression (x :: xs)) n)
    (b : Bindings) (live : List Atom) (k : Atom → Atom → Bindings → List A)
    {fuel : Nat} (enough : n ≤ fuel) :
    (minimalStep s d (.expression [.symbol "decons-atom", .expression (x :: xs)]) b
      (fuel + 1) live).flatMap (fun entry => match entry with
        | (.expression [head, rest], env) =>
            (evalAtom s d head Atom.undefinedType env fuel live).flatMap fun first =>
              (evalAtom s d rest Atom.undefinedType first.2 fuel live).flatMap fun tail =>
                k first.1 tail.1 tail.2
        | _ => []) = k x (.expression xs) b := by
  obtain ⟨i, j, hi, hj, h, t⟩ := split safe
  have head := (stable_read h).1 b live fuel (by omega)
  have tail := (stable_read t).1 b live fuel (by omega)
  rw [minimalStep]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, head, tail]

theorem preserves_suffix (safe : Stable s d (.expression xs) n) (i : Nat) :
    ∃ m ≤ n, Stable s d (.expression (xs.drop i)) m := by
  induction i generalizing xs n with
  | zero => exact ⟨_, le_rfl, safe⟩
  | succ i ih =>
    cases xs with
    | nil => exact ⟨_, le_rfl, safe⟩
    | cons a as =>
      obtain ⟨_, _, _, lt, _, tail⟩ := split safe
      obtain ⟨m, le, h⟩ := ih tail
      exact ⟨m, le.trans lt.le, h⟩

/-- The support of a tree read includes the new expressions built by
taking tails. Merely watching the stored subterms misses these. -/
inductive Projection : Atom → Atom → Prop where
  | here (a : Atom) : Projection a a
  | first {a v : Atom} {as : List Atom} (p : Projection a v) :
      Projection (.expression (a :: as)) v
  | rest {a v : Atom} {as : List Atom} (p : Projection (.expression as) v) :
      Projection (.expression (a :: as)) v

/-- Only the absence of matching equations is consumed. Their right
sides and their order need not be compared. -/
structure ReadsAgree (s s' : Space) (d d' : GroundedDispatch) (a : Atom) : Prop where
  types : ∀ v, Projection a v → getAtomTypes s' v = getAtomTypes s v
  executable : ∀ v, Projection a v → d'.isExecutable v = d.isExecutable v
  candidates : ∀ v, Projection a v → ∀ avoid fuel,
    (queryEquationsAvoiding avoid s' v fuel).isEmpty =
    (queryEquationsAvoiding avoid s v fuel).isEmpty

variable {s' : Space} {d' : GroundedDispatch}

theorem ReadsAgree.restrict {a : Atom} (agree : ReadsAgree s s' d d' x)
    (lift : ∀ v, Projection a v → Projection x v) : ReadsAgree s s' d d' a :=
  ⟨fun v p => agree.types v (lift v p), fun v p => agree.executable v (lift v p),
   fun v p => agree.candidates v (lift v p)⟩

theorem transfer (safe : Stable s d x n) (agree : ReadsAgree s s' d d' x) :
    Stable s' d' x n := by
  induction safe with
  | leaf leaf clean kind =>
    exact .leaf leaf clean ((agree.types _ (.here _)).trans kind)
  | unit => exact .unit
  | pair h t kind inactive ordinary clean excluded ih it =>
    have left := agree.restrict (fun _ p => .first p)
    have right := agree.restrict (fun _ p => .rest p)
    refine .pair (ih left) (it right) ((left.types _ (.here _)).trans kind)
      ((left.executable _ (.here _)).trans inactive) ordinary clean ?_
    intro avoid fuel
    have lookup := agree.candidates _ (.here _) avoid fuel
    rw [excluded avoid fuel] at lookup
    exact List.isEmpty_iff.mp lookup

/-- Construct in the old world and consume in the current one. The
consumer can return any ordered list, including repeats or no answers.
The two primitive steps each require a nonzero allowance. -/
theorem construct_resume {A : Type} (safe : Stable s d (.expression (x :: xs)) n)
    (agree : ReadsAgree s s' d d' (.expression (x :: xs)))
    (b : Bindings) (live : List Atom) (k : Atom → Atom → Bindings → List A)
    {fuel : Nat} (enough : n ≤ fuel) :
    (minimalStep s d (.expression [.symbol "cons-atom", x, .expression xs]) b
      (fuel + 1) live).flatMap (fun built =>
        (minimalStep s' d' (.expression [.symbol "decons-atom", built.1]) built.2
          (fuel + 1) live).flatMap fun entry => match entry with
          | (.expression [head, rest], env) =>
              (evalAtom s' d' head Atom.undefinedType env fuel live).flatMap fun first =>
                (evalAtom s' d' rest Atom.undefinedType first.2 fuel live).flatMap fun tail =>
                  k first.1 tail.1 tail.2
          | _ => []) = k x (.expression xs) b := by
  rw [minimalStep]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact resume (transfer safe agree) b live k enough

theorem insufficient_allowance (b : Bindings) (live : List Atom) :
    minimalStep s d (.expression [.symbol "cons-atom", x, .expression xs]) b 0 live ≠
      [(.expression (x :: xs), b)] := by
  simp [minimalStep]

open CompletedDelivery.Controls

theorem callable_suffix_rejected (n : Nat) :
    ¬ Stable wrapSpace GroundedDispatch.none
      (.expression [.grounded (.int 0), .symbol "foo"]) n := by
  intro allowed
  obtain ⟨_, m, _, _, _, tail⟩ := split allowed
  obtain ⟨bound, never⟩ := TupleProjection.callable_tail
  exact (never m []).2 ((stable_read tail).1 Bindings.empty [] _ (by omega))

theorem nested_data :
    Stable (Space.ofList []) GroundedDispatch.none
      (.expression [.symbol "f", .expression [.symbol "a"]]) 13 := by
  have closed (a : Atom) : NoEquationMatch (Space.ofList []) a :=
    noEquationMatch_of_no_equations a (by simp [Space.ofList])
  have inner : Stable (Space.ofList []) GroundedDispatch.none
      (.expression [.symbol "a"]) 7 :=
    .pair (name := "%Undefined%")
      (.leaf (name := "%Undefined%") (by rfl) (by rfl) (by rfl))
      .unit (by rfl) (by rfl) (by rfl) (by rfl) (closed _)
  have tail : Stable (Space.ofList []) GroundedDispatch.none
      (.expression [.expression [.symbol "a"]]) 10 :=
    .pair (name := "%Undefined%") inner .unit (by rfl) (by rfl) (by rfl)
      (by rfl) (closed _)
  exact .pair (name := "%Undefined%")
    (.leaf (name := "%Undefined%") (by rfl) (by rfl) (by rfl))
    tail (by rfl) (by rfl) (by rfl) (by rfl) (closed _)

end Mettapedia.Languages.MeTTa.HE.StructuralRead
