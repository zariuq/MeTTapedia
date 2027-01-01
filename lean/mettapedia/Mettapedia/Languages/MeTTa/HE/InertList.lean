module

public import Mettapedia.Languages.MeTTa.HE.LiteralList

/-!
# Inert symbol-headed trees closed under HE list construction and projection

`LiteralList` establishes self-evaluation and closure under `cons-atom` and
`decons-atom` for flat lists of inactive grounded values. This module lifts
those results to nested trees containing inactive grounded values, inert
symbols, and expressions built from them.

Every suffix of an inert list can become a top-level expression after
`decons-atom`, placing any interior element (including a nested expression or
symbol) in operator position. Requiring every symbol to be non-empty,
non-error, non-minimal, equation-free at head position, inactive under
dispatch, and free of non-`%Undefined%` symbol or headed-expression type
annotations—together with `Named` equations, `NamedExprTypes`, and inactive
expression dispatch—yields a fragment strictly generalizing `LiteralList`
that is closed under `cons-atom` and `decons-atom` and satisfies
self-evaluation at `%Undefined%` demand.

All value observations below are at `%Undefined%` demand, for enough source
fuel, without changing bindings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.InertList

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open CompletedDelivery
open LiteralList (Named Inactive Literals)
open TupleProjection (tuple evaluate_suffix)

/-! ## Inertness predicates -/

/-- An atom that never triggers an active grounded execution.
Strictly generalizes `LiteralList.Inactive` from grounded values to any atom. -/
def InactiveAtom (d : GroundedDispatch) (a : Atom) : Prop :=
  d.isExecutable a = false ∨ ∀ args, d.execute a args = .noReduce

/-- Expressions are never active grounded operations. -/
def ExprInactive (d : GroundedDispatch) : Prop :=
  ∀ es, InactiveAtom d (.expression es)

theorem exprInactive_none : ExprInactive GroundedDispatch.none :=
  fun _ => Or.inl rfl

theorem exprInactive_standard : ExprInactive GroundedDispatch.standard :=
  fun _ => Or.inl rfl

/-- No stored equation in `s` has a left-hand side headed by symbol `name`. -/
def NoHeadEquation (s : Space) (name : String) : Prop :=
  ∀ args rhs, Atom.expression [.symbol "=", .expression (.symbol name :: args), rhs] ∉ s.atoms

/-- Every explicit type annotation `(: a ty)` in `s` declares `%Undefined%`. -/
def NoNonUndefinedType (s : Space) (a : Atom) : Prop :=
  ∀ ty ∈ getAnnotatedTypes s a, ty = Atom.undefinedType

/-- No nonempty expression headed by `name` has a non-`%Undefined%` type
annotation in `s`. -/
def NoHeadExprType (s : Space) (name : String) : Prop :=
  ∀ args, NoNonUndefinedType s (.expression (.symbol name :: args))

/-- Every non-`%Undefined%` type annotation on a nonempty expression in `s`
targets a symbol-headed expression (no annotations on grounded-headed or
nested-expression-headed expressions). -/
def NamedExprTypes (s : Space) : Prop :=
  ∀ h ts ty, Atom.expression [.symbol ":", .expression (h :: ts), ty] ∈ s.atoms →
    ty ≠ Atom.undefinedType → ∃ name, h = .symbol name

/-- A symbol is inert in `(s, d)` when it is not `Empty`, not `Error`, not a
minimal instruction head, has no head equation, is inactive under grounded
dispatch, and carries no non-`%Undefined%` symbol or headed-expression type. -/
structure InertSymbol (s : Space) (d : GroundedDispatch) (name : String) : Prop where
  notEmpty : name ≠ "Empty"
  notError : name ≠ "Error"
  notMinimal : minimalInstruction (.expression [.symbol name]) = false
  noHeadEq : NoHeadEquation s name
  inactive : InactiveAtom d (.symbol name)
  untyped : NoNonUndefinedType s (.symbol name)
  noExprType : NoHeadExprType s name

/-- Inert atoms: inactive grounded values, inert symbols, the empty
expression, and expressions whose head and tail are inert. Variables are
excluded because they can unify with named equation heads. -/
inductive InertAtom (s : Space) (d : GroundedDispatch) : Atom → Prop where
  | grounded {x : GroundedValue} (inactive : Inactive d x) :
      InertAtom s d (.grounded x)
  | symbol {name : String} (ok : InertSymbol s d name) :
      InertAtom s d (.symbol name)
  | nil :
      InertAtom s d (.expression [])
  | cons {h : Atom} {ts : List Atom}
      (head : InertAtom s d h)
      (tail : InertAtom s d (.expression ts)) :
      InertAtom s d (.expression (h :: ts))

/-! ## Structural fuel bounds -/

mutual
/-- Sufficient fuel for `interpretTuple` on an inert expression's elements. -/
def tupleFuel : List Atom → Nat
  | [] => 1
  | [a] => evalFuel a + 1
  | a :: b :: rest => max (evalFuel a) (tupleFuel (b :: rest)) + 1

/-- Sufficient fuel for `evalAtom` on an inert atom at `%Undefined%` demand. -/
def evalFuel : Atom → Nat
  | .expression [] => 4
  | .expression (h :: ts) => tupleFuel (h :: ts) + 2
  | _ => 2
end

theorem two_le_evalFuel (a : Atom) : 2 ≤ evalFuel a := by
  cases a with
  | symbol _ | var _ | grounded _ => simp [evalFuel]
  | expression es =>
    cases es with
    | nil => simp [evalFuel]
    | cons h ts =>
      cases ts with
      | nil => simp [evalFuel, tupleFuel]
      | cons h2 rest => simp [evalFuel, tupleFuel]

theorem evalFuel_lt_tupleFuel (h : Atom) (ts : List Atom) :
    evalFuel h < tupleFuel (h :: ts) := by
  cases ts <;> simp [tupleFuel]

theorem evalFuel_head_lt (h : Atom) (ts : List Atom) :
    evalFuel h < evalFuel (.expression (h :: ts)) := by
  have := evalFuel_lt_tupleFuel h ts
  simp only [evalFuel]
  omega

theorem evalFuel_tail_lt (h : Atom) (ts : List Atom) :
    evalFuel (.expression ts) < evalFuel (.expression (h :: ts)) := by
  cases ts with
  | nil =>
    have := two_le_evalFuel h
    simp only [evalFuel, tupleFuel]
    omega
  | cons h2 rest =>
    simp only [evalFuel, tupleFuel]
    omega

theorem tupleFuel_grounded_cons (x : GroundedValue) (xs : List GroundedValue) :
    tupleFuel ((x :: xs).map Atom.grounded) = xs.length + 3 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have h := ih y
    simp only [List.map_cons] at h ⊢
    rw [tupleFuel, h]
    simp [evalFuel]

/-- On flat literal lists, `evalFuel` matches `LiteralList.own`'s `xs.length + 4`. -/
theorem evalFuel_tuple (xs : List GroundedValue) :
    evalFuel (tuple xs) = xs.length + 4 := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have h := tupleFuel_grounded_cons x xs
    simp only [tuple, List.map_cons] at h ⊢
    rw [evalFuel, h]
    simp

/-! ## Structural closure and generalization of `LiteralList` -/

variable {s : Space} {d : GroundedDispatch}

theorem InertAtom.of_grounded {x : GroundedValue} (ok : Inactive d x) :
    InertAtom s d (.grounded x) :=
  .grounded ok

/-- Every literal list from `LiteralList` is an `InertAtom`. -/
theorem InertAtom.of_literal {xs : List GroundedValue} (ok : Literals d xs) :
    InertAtom s d (tuple xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (.grounded ok.parts.1) (ih ok.parts.2)

theorem InertAtom.parts {h : Atom} {ts : List Atom}
    (ok : InertAtom s d (.expression (h :: ts))) :
    InertAtom s d h ∧ InertAtom s d (.expression ts) := by
  cases ok with
  | cons head tail => exact ⟨head, tail⟩

theorem InertAtom.of_list {xs : List Atom} (all : ∀ a ∈ xs, InertAtom s d a) :
    InertAtom s d (.expression xs) := by
  induction xs with
  | nil => exact .nil
  | cons h ts ih =>
    exact .cons (all h List.mem_cons_self) (ih fun a mem => all a (List.mem_cons_of_mem _ mem))

theorem InertAtom.mem {a : Atom} {xs : List Atom}
    (ok : InertAtom s d (.expression xs)) (member : a ∈ xs) :
    InertAtom s d a := by
  induction xs with
  | nil => cases member
  | cons h ts ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ok.parts.1
    · exact ih ok.parts.2 later

theorem InertAtom.drop {xs : List Atom} (ok : InertAtom s d (.expression xs)) (i : Nat) :
    InertAtom s d (.expression (xs.drop i)) := by
  induction i generalizing xs with
  | zero => exact ok
  | succ i ih =>
    cases xs with
    | nil => exact .nil
    | cons _ ts => exact ih ok.parts.2

theorem InertAtom.append {xs ys : List Atom}
    (left : InertAtom s d (.expression xs)) (right : InertAtom s d (.expression ys)) :
    InertAtom s d (.expression (xs ++ ys)) := by
  induction xs with
  | nil => exact right
  | cons h ts ih => exact .cons left.parts.1 (ih left.parts.2)

theorem InertAtom.reverse {xs : List Atom} (ok : InertAtom s d (.expression xs)) :
    InertAtom s d (.expression xs.reverse) :=
  .of_list fun _ mem => ok.mem (List.mem_reverse.mp mem)

theorem InertAtom.ground {a : Atom} (ok : InertAtom s d a) : atomVariables a = [] := by
  induction ok with
  | grounded _ => rfl
  | symbol _ => rfl
  | nil => rfl
  | cons _ _ ih it =>
    simpa [atomVariables, atomListVariables] using ⟨ih, it⟩

theorem InertAtom.notError {h : Atom} {ts : List Atom} (ok : InertAtom s d h) :
    isErrorAtom (.expression (h :: ts)) = false := by
  cases ok with
  | grounded _ => rfl
  | nil => rfl
  | cons _ _ => rfl
  | symbol sym => simp [isErrorAtom, sym.notError]

theorem InertAtom.clean {a : Atom} (ok : InertAtom s d a) :
    isEmptyOrError a = false := by
  cases ok with
  | grounded _ => rfl
  | nil => rfl
  | symbol sym => exact isEmptyOrError_symbol sym.notEmpty
  | cons head _ =>
    simp [isEmptyOrError, isEmptyAtom, Atom.empty, head.notError]

theorem InertAtom.notMinimal {h : Atom} {ts : List Atom} (ok : InertAtom s d h) :
    minimalInstruction (.expression (h :: ts)) = false := by
  cases ok with
  | grounded _ => rfl
  | nil => rfl
  | cons _ _ => rfl
  | symbol sym => exact sym.notMinimal

theorem InertAtom.inactive {a : Atom} (exprInactive : ExprInactive d)
    (ok : InertAtom s d a) : InactiveAtom d a := by
  cases ok with
  | grounded h => exact h
  | symbol sym => exact sym.inactive
  | nil => exact exprInactive []
  | cons _ _ => exact exprInactive _

/-! ## Equation and type exclusions -/

private theorem separate_head {h : Atom} {sym : String} {u v : List Atom}
    (mismatch : ∀ k, matchAtoms h (.symbol sym) k = []) (fuel : ℕ) :
    matchAtoms (.expression (h :: u)) (.expression (.symbol sym :: v)) fuel = [] := by
  have noLists (k : ℕ) :
      matchAtomsList (h :: u) (.symbol sym :: v) [Bindings.empty] k = [] := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [matchAtomsList, mismatch]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, matchAtomsList_nil_acc]
  cases fuel with
  | zero => rfl
  | succ k =>
    rw [matchAtoms]
    simp [getMetaType, Atom.expressionType, noLists]

private theorem mismatch_symbol_ne {a b : String} (ne : a ≠ b) (k : ℕ) :
    matchAtoms (.symbol a) (.symbol b) k = [] :=
  (matchAtoms_ground_ne k).1 (.symbol a) (.symbol b) rfl rfl (by simp [ne])

private theorem mismatch_expr_symbol (sub : List Atom) (sym : String) (k : ℕ) :
    matchAtoms (.expression sub) (.symbol sym) k = [] := by
  cases k with
  | zero => rfl
  | succ k =>
    simp [matchAtoms, getMetaType, Atom.expressionType, Atom.symbolType]

/-- Under `Named s`, no stored equation matches an expression headed by an
`InertAtom`. -/
theorem InertAtom.excluded (named : Named s) {h : Atom} (ok : InertAtom s d h)
    (ts : List Atom) : NoEquationMatch s (.expression (h :: ts)) := by
  cases ok with
  | grounded _ => exact LiteralList.excluded named _ ts
  | @symbol name sym =>
    intro avoid fuel
    cases eq : queryEquationsAvoiding avoid s (.expression (.symbol name :: ts)) fuel with
    | nil => rfl
    | cons item tail =>
      obtain ⟨rhs, qb⟩ := item
      obtain ⟨lhs, rhs0, i, stored, _, fits, _⟩ :=
        queryEquationsAvoiding_matchAtoms_witness (eq ▸ List.mem_cons_self)
      rw [List.mem_zipIdx_iff_getElem?] at stored
      have mem := List.mem_of_getElem? stored
      obtain ⟨head, args, rfl⟩ := named lhs rhs0 mem
      by_cases same : head = name
      · subst same
        exact (sym.noHeadEq args rhs0 mem).elim
      · simp only [freshenEquationAvoiding, renameAtom, renameAtomList] at fits
        rw [separate_head (mismatch_symbol_ne (Ne.symm same))] at fits
        exact (List.not_mem_nil fits).elim
  | nil =>
    intro avoid fuel
    cases eq : queryEquationsAvoiding avoid s (.expression (.expression [] :: ts)) fuel with
    | nil => rfl
    | cons item tail =>
      obtain ⟨rhs, qb⟩ := item
      obtain ⟨lhs, rhs0, i, stored, _, fits, _⟩ :=
        queryEquationsAvoiding_matchAtoms_witness (eq ▸ List.mem_cons_self)
      rw [List.mem_zipIdx_iff_getElem?] at stored
      obtain ⟨head, args, rfl⟩ := named lhs rhs0 (List.mem_of_getElem? stored)
      simp only [freshenEquationAvoiding, renameAtom, renameAtomList] at fits
      rw [separate_head (mismatch_expr_symbol [] head)] at fits
      exact (List.not_mem_nil fits).elim
  | cons _ _ =>
    intro avoid fuel
    cases eq : queryEquationsAvoiding avoid s (.expression (.expression (_ :: _) :: ts)) fuel with
    | nil => rfl
    | cons item tail =>
      obtain ⟨rhs, qb⟩ := item
      obtain ⟨lhs, rhs0, i, stored, _, fits, _⟩ :=
        queryEquationsAvoiding_matchAtoms_witness (eq ▸ List.mem_cons_self)
      rw [List.mem_zipIdx_iff_getElem?] at stored
      obtain ⟨head, args, rfl⟩ := named lhs rhs0 (List.mem_of_getElem? stored)
      simp only [freshenEquationAvoiding, renameAtom, renameAtomList] at fits
      rw [separate_head (mismatch_expr_symbol _ head)] at fits
      exact (List.not_mem_nil fits).elim

theorem noNonUndefinedType_of_annotated {a : Atom}
    (h : ∀ ty, Atom.expression [.symbol ":", a, ty] ∈ s.atoms → ty = Atom.undefinedType) :
    NoNonUndefinedType s a := by
  intro ty mem
  unfold getAnnotatedTypes at mem
  rw [List.mem_filterMap] at mem
  obtain ⟨entry, entryMem, eq⟩ := mem
  cases entry with
  | expression es =>
    cases es with
    | nil => simp at eq
    | cons tag rest =>
      cases tag with
      | symbol name =>
        by_cases hcolon : name = ":"
        · subst hcolon
          cases rest with
          | nil => simp at eq
          | cons a' rest2 =>
            cases rest2 with
            | nil => simp at eq
            | cons ty' rest3 =>
              cases rest3 with
              | nil =>
                simp only [beq_iff_eq] at eq
                split at eq
                · rename_i same
                  subst same
                  injection eq with hty
                  subst hty
                  exact h ty' entryMem
                · cases eq
              | cons _ _ => simp at eq
        · simp [hcolon] at eq
      | _ => simp at eq
  | _ => simp at eq

private theorem fallback_types_all_undefined {types : List Atom}
    (h : ∀ ty ∈ types, ty = Atom.undefinedType) :
    (if types.isEmpty then [Atom.undefinedType] else types) ≠ [] ∧
    ∀ ty ∈ (if types.isEmpty then [Atom.undefinedType] else types), ty = Atom.undefinedType := by
  cases types with
  | nil => simp
  | cons t ts =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact ⟨List.cons_ne_nil t ts, h⟩

/-- Every `InertAtom` has a nonempty list of non-function types in `s`. -/
theorem InertAtom.types_nonfunc (exprTypes : NamedExprTypes s) {a : Atom}
    (ok : InertAtom s d a) :
    getAtomTypes s a ≠ [] ∧ ∀ ty ∈ getAtomTypes s a, isFunctionType ty = false := by
  cases ok with
  | @grounded x _ =>
    have kind : ∃ name, getAtomTypes s (.grounded x) = [.symbol name] := by
      cases x <;> simp [getAtomTypes, getGroundedType, Atom.undefinedType]
      split <;> simp
    obtain ⟨name, kind⟩ := kind
    rw [kind]
    simp [isFunctionType]
  | symbol sym =>
    have ⟨hne, hall⟩ := fallback_types_all_undefined sym.untyped
    refine ⟨?_, ?_⟩
    · simpa [getAtomTypes] using hne
    · intro ty mem
      have eq := hall ty (by simpa [getAtomTypes] using mem)
      subst eq
      rfl
  | nil =>
    simp [getAtomTypes, isFunctionType, Atom.undefinedType]
  | @cons h ts head _ =>
    have noAnn : NoNonUndefinedType s (.expression (h :: ts)) := by
      cases head with
      | symbol sym => exact sym.noExprType ts
      | grounded _ =>
        refine noNonUndefinedType_of_annotated fun ty mem => ?_
        by_contra ne
        obtain ⟨_, eq⟩ := exprTypes _ ts ty mem ne
        cases eq
      | nil =>
        refine noNonUndefinedType_of_annotated fun ty mem => ?_
        by_contra ne
        obtain ⟨_, eq⟩ := exprTypes _ ts ty mem ne
        cases eq
      | cons _ _ =>
        refine noNonUndefinedType_of_annotated fun ty mem => ?_
        by_contra ne
        obtain ⟨_, eq⟩ := exprTypes _ ts ty mem ne
        cases eq
    have ⟨hne, hall⟩ := fallback_types_all_undefined noAnn
    refine ⟨?_, ?_⟩
    · simpa [getAtomTypes] using hne
    · intro ty mem
      have eq := hall ty (by simpa [getAtomTypes] using mem)
      subst eq
      rfl

/-! ## Core self-evaluation, construction, and projection theorems -/

private theorem inactive_call {op : Atom} {args : List Atom}
    (inactive : InactiveAtom d op)
    (ordinary : minimalInstruction (.expression (op :: args)) = false)
    (noEq : NoEquationMatch s (.expression (op :: args)))
    (clean : isErrorAtom (.expression (op :: args)) = false)
    (b : Bindings) (n : ℕ) (live : List Atom) :
    invoke s d (.ordinary Atom.undefinedType) (.expression (op :: args)) b
      (n + 1) live none = [(.expression (op :: args), b)] := by
  cases status : d.isExecutable op with
  | false => exact invoke_completed status ordinary noEq clean Atom.undefinedType b n live none
  | true =>
    have refused := inactive.resolve_left (by simp [status])
    rw [invoke]
    simp [InvocationMode.errorPassthrough, clean, status, refused]

private theorem interpretExpression_inert {h : Atom} {ts : List Atom}
    (hne : getAtomTypes s h ≠ [])
    (hnonfunc : ∀ ty ∈ getAtomTypes s h, isFunctionType ty = false)
    (b : Bindings) (n : ℕ) (live : List Atom)
    (fields : interpretTuple s d (.expression (h :: ts)) b (n + 1) (Atom.undefinedType :: live) =
      [(.expression (h :: ts), b)])
    (call : invoke s d (.ordinary Atom.undefinedType) (.expression (h :: ts)) b (n + 1) live none =
      [(.expression (h :: ts), b)]) :
    interpretExpression s d (.expression (h :: ts)) Atom.undefinedType b (n + 2) live =
      [(.expression (h :: ts), b)] := by
  have hflat : ∀ (f : Atom → ResultSet),
      (∀ t, isFunctionType t = false → f t = []) →
      (getAtomTypes s h).flatMap f = [] :=
    fun f hf => List.flatMap_eq_nil_iff.mpr fun t mt => hf t (hnonfunc t mt)
  have hasNonFunc :
      (getAtomTypes s h).any (fun t => !isFunctionType t || t == Atom.undefinedType) = true := by
    cases eq : getAtomTypes s h with
    | nil => exact (hne eq).elim
    | cons t rest =>
      have ht := hnonfunc t (eq ▸ List.mem_cons_self)
      simp [ht]
  rw [interpretExpression]
  simp only [hasNonFunc, ↓reduceIte, fields, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, call]
  rw [hflat _ (fun t ht => by simp [ht])]
  rfl

private theorem eval_inert_symbol {name : String} (sym : InertSymbol s d name)
    (b : Bindings) (live : List Atom) {fuel : ℕ} (enough : 2 ≤ fuel) :
    evalAtom s d (.symbol name) Atom.undefinedType b fuel live = [(.symbol name, b)] := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  have ⟨hne, hall⟩ := fallback_types_all_undefined sym.untyped
  have hne' : getAtomTypes s (.symbol name) ≠ [] := by simpa [getAtomTypes] using hne
  have hall' : ∀ ty ∈ getAtomTypes s (.symbol name), ty = Atom.undefinedType := by
    intro ty mem
    exact hall ty (by simpa [getAtomTypes] using mem)
  apply evalAtom_leaf_of (by rfl) (by rfl) _ _ b (by change 1 ≤ k; omega)
  · cases eq : getAtomTypes s (.symbol name) with
    | nil => exact (hne' eq).elim
    | cons ty rest =>
      have hty := hall' ty (eq ▸ List.mem_cons_self)
      subst hty
      simp [accepts_undefined]
  · intro ty _ reject
    simp [accepts_undefined] at reject

/-- Joint self-evaluation (`StructuralRead.Value`) and tuple-element
self-interpretation (`StructuralRead.Fields`) for any `InertAtom`. -/
theorem InertAtom.own_and_fields (named : Named s) (exprTypes : NamedExprTypes s)
    (exprInactive : ExprInactive d) {a : Atom} (ok : InertAtom s d a) :
    StructuralRead.Value s d a (evalFuel a) ∧
    (∀ ts, a = .expression ts → StructuralRead.Fields s d a (tupleFuel ts)) := by
  induction ok with
  | grounded _ =>
    refine ⟨fun b live fuel enough => TupleProjection.literal s d b _ live enough, ?_⟩
    rintro ts eq
    cases eq
  | symbol sym =>
    refine ⟨fun b live fuel enough => eval_inert_symbol sym b live enough, ?_⟩
    rintro ts eq
    cases eq
  | nil =>
    refine ⟨fun b live fuel enough => evaluate_suffix s d b [] (by constructor) live enough, ?_⟩
    rintro ts' eq
    cases eq
    rintro _ _ b live (_|fuel) enough
    · simp [tupleFuel] at enough
    · rw [interpretTuple]
      rfl
  | @cons h ts head tail ih it =>
    have fields : StructuralRead.Fields s d (.expression (h :: ts)) (tupleFuel (h :: ts)) := by
      rintro xs eq b live fuel enough
      cases eq
      cases ts with
      | nil =>
        obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [tupleFuel] at enough; omega⟩
        rw [interpretTuple, ih.1 b live k (by simp [tupleFuel] at enough; omega)]
        simp [tupleSingleton, head.clean]
      | cons h2 rest =>
        obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [tupleFuel] at enough; omega⟩
        have hRoom : evalFuel h ≤ k := by simp [tupleFuel] at enough; omega
        have tRoom : tupleFuel (h2 :: rest) ≤ k := by simp [tupleFuel] at enough; omega
        rw [interpretTuple, ih.1 b _ k hRoom]
        simp only [List.flatMap_cons, List.flatMap_nil, head.clean, Bool.false_eq_true,
          ite_false, List.append_nil]
        rw [it.2 (h2 :: rest) rfl _ rfl b _ k tRoom]
        simp [tail.clean, atomElements]
    refine ⟨?_, fun _ eq => by injection eq with hts; subst hts; exact fields⟩
    intro b live fuel enough
    have hlt := evalFuel_lt_tupleFuel h ts
    have h2 := two_le_evalFuel h
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 3 := ⟨fuel - 3, by simp [evalFuel] at enough; omega⟩
    have tRoom : tupleFuel (h :: ts) ≤ n + 1 := by simp [evalFuel] at enough; omega
    have ⟨hne, hnonfunc⟩ := head.types_nonfunc exprTypes
    have call := inactive_call (head.inactive exprInactive) head.notMinimal
      (head.excluded named ts) head.notError b n live
    apply evalAtom_of_interpretExpression ⟨h, ts, rfl⟩
      (InertAtom.cons head tail).clean (by rfl)
    · exact interpretExpression_inert hne hnonfunc b n live
        (fields _ rfl b (Atom.undefinedType :: live) (n + 1) tRoom) call
    · simp [head.notError]

/-- Under `Named s`, `NamedExprTypes s`, and `ExprInactive d`, every
`InertAtom` evaluates to itself at `%Undefined%` demand without changing
bindings. -/
theorem InertAtom.own (named : Named s) (exprTypes : NamedExprTypes s)
    (exprInactive : ExprInactive d) {a : Atom} (ok : InertAtom s d a) :
    StructuralRead.Value s d a (evalFuel a) :=
  (ok.own_and_fields named exprTypes exprInactive).1

/-- Constructing a list/expression via `cons-atom` from an `InertAtom` head
and an `InertAtom` list tail yields an `InertAtom` that evaluates to itself. -/
theorem InertAtom.construct {A : Type} (named : Named s) (exprTypes : NamedExprTypes s)
    (exprInactive : ExprInactive d) {h : Atom} {ts : List Atom}
    (head : InertAtom s d h) (tail : InertAtom s d (.expression ts))
    (b : Bindings) (live : List Atom) {fuel : ℕ}
    (enough : evalFuel (.expression (h :: ts)) ≤ fuel)
    (k : Atom → Bindings → List A) :
    (minimalStep s d (.expression [.symbol "cons-atom", h, .expression ts]) b
      (fuel + 1) live).flatMap (fun entry =>
        (evalAtom s d entry.1 Atom.undefinedType entry.2 fuel live).flatMap
          fun got => k got.1 got.2) = k (.expression (h :: ts)) b := by
  have built : InertAtom s d (.expression (h :: ts)) := .cons head tail
  have ready := built.own named exprTypes exprInactive b live fuel enough
  rw [minimalStep]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ready]

/-- Projecting head and tail via `decons-atom` from an `InertAtom` list
yields `InertAtom` components that evaluate to themselves. -/
theorem InertAtom.project {A : Type} (named : Named s) (exprTypes : NamedExprTypes s)
    (exprInactive : ExprInactive d) {h : Atom} {ts : List Atom}
    (ok : InertAtom s d (.expression (h :: ts)))
    (b : Bindings) (live : List Atom) {fuel : ℕ}
    (enough : max (evalFuel h) (evalFuel (.expression ts)) ≤ fuel)
    (k : Atom → Atom → Bindings → List A) :
    (minimalStep s d (.expression [.symbol "decons-atom", .expression (h :: ts)]) b
      (fuel + 1) live).flatMap (fun entry => match entry with
        | (.expression [a, t], env) =>
          (evalAtom s d a Atom.undefinedType env fuel live).flatMap fun head =>
            (evalAtom s d t Atom.undefinedType head.2 fuel live).flatMap fun tail =>
              k head.1 tail.1 tail.2
        | _ => []) = k h (.expression ts) b := by
  have ⟨hOk, tOk⟩ := ok.parts
  have head := hOk.own named exprTypes exprInactive b live fuel (by omega)
  have tail := tOk.own named exprTypes exprInactive b live fuel (by omega)
  rw [minimalStep]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, head, tail]

/-- Convenience form of `InertAtom.project` using the parent expression's own
fuel bound. -/
theorem InertAtom.project_of_fuel {A : Type} (named : Named s) (exprTypes : NamedExprTypes s)
    (exprInactive : ExprInactive d) {h : Atom} {ts : List Atom}
    (ok : InertAtom s d (.expression (h :: ts)))
    (b : Bindings) (live : List Atom) {fuel : ℕ}
    (enough : evalFuel (.expression (h :: ts)) ≤ fuel)
    (k : Atom → Atom → Bindings → List A) :
    (minimalStep s d (.expression [.symbol "decons-atom", .expression (h :: ts)]) b
      (fuel + 1) live).flatMap (fun entry => match entry with
        | (.expression [a, t], env) =>
          (evalAtom s d a Atom.undefinedType env fuel live).flatMap fun head =>
            (evalAtom s d t Atom.undefinedType head.2 fuel live).flatMap fun tail =>
              k head.1 tail.1 tail.2
        | _ => []) = k h (.expression ts) b := by
  have hlt := evalFuel_head_lt h ts
  have tlt := evalFuel_tail_lt h ts
  exact ok.project named exprTypes exprInactive b live (by omega) k

/-- Bridge to `StructuralRead.Stable` when dispatch never executes any atom
and annotated types on inert expressions/symbols are absent (so `getAtomTypes`
returns the singleton `[%Undefined%]`). -/
theorem InertAtom.toStable (named : Named s)
    (noAnn : ∀ a, InertAtom s d a → (∀ x, a ≠ .grounded x) → getAnnotatedTypes s a = [])
    (noExec : ∀ a, d.isExecutable a = false)
    {a : Atom} (ok : InertAtom s d a) :
    ∃ n, StructuralRead.Stable s d a n := by
  induction ok with
  | @grounded x _ =>
    have kind : ∃ name, getAtomTypes s (.grounded x) = [.symbol name] := by
      cases x <;> simp [getAtomTypes, getGroundedType, Atom.undefinedType]
      split <;> simp
    obtain ⟨name, kind⟩ := kind
    exact ⟨2, .leaf (name := name) rfl rfl kind⟩
  | @symbol name sym =>
    have ann : getAnnotatedTypes s (.symbol name) = [] :=
      noAnn (.symbol name) (.symbol sym) (fun _ h => by cases h)
    have kind : getAtomTypes s (.symbol name) = [.symbol "%Undefined%"] := by
      simp [getAtomTypes, ann, Atom.undefinedType]
    exact ⟨2, .leaf (name := "%Undefined%") rfl (isEmptyOrError_symbol sym.notEmpty) kind⟩
  | nil =>
    exact ⟨4, .unit⟩
  | @cons h ts head tail ih it =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := it
    have kind : ∃ name, getAtomTypes s h = [.symbol name] := by
      cases head with
      | @grounded x _ =>
        cases x <;> simp [getAtomTypes, getGroundedType, Atom.undefinedType]
        split <;> simp
      | symbol sym =>
        have ann : getAnnotatedTypes s (.symbol _) = [] :=
          noAnn _ (.symbol sym) (fun _ h => by cases h)
        exact ⟨"%Undefined%", by simp [getAtomTypes, ann, Atom.undefinedType]⟩
      | nil =>
        exact ⟨"%Undefined%", by simp [getAtomTypes, Atom.undefinedType]⟩
      | cons h' ts' =>
        have ann : getAnnotatedTypes s (.expression (_ :: _)) = [] :=
          noAnn _ (.cons h' ts') (fun _ h => by cases h)
        exact ⟨"%Undefined%", by simp [getAtomTypes, ann, Atom.undefinedType]⟩
    obtain ⟨name, kind⟩ := kind
    exact ⟨max i j + 3, .pair hi hj kind (noExec h) head.notMinimal head.notError
      (head.excluded named ts)⟩

/-! ## Positive examples and negative counterexamples -/

namespace Controls

open CompletedDelivery.Controls (equation)

/-- Positive example: a space with active equations and function types for
unrelated symbols (`twice`), alongside an inert symbol-headed GSLT list
`(LCons (Rule a b) LNil)` under `GroundedDispatch.standard`. -/
def gsltSpace : Space := Space.ofList [
  equation (.expression [.symbol "twice", .var "x"]) (.expression [.var "x", .var "x"]),
  .expression [.symbol ":", .symbol "twice", arrowType [.symbol "Number"] (.symbol "Number")]
]

def gsltRule : Atom := .expression [.symbol "Rule", .symbol "a", .symbol "b"]
def gsltList : Atom := .expression [.symbol "LCons", gsltRule, .symbol "LNil"]

theorem gslt_named : Named gsltSpace := by
  intro lhs rhs mem
  change _ ∈ [_, _] at mem
  simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
    Atom.expression.injEq, List.cons.injEq] at mem
  rcases mem with h | h
  · exact ⟨"twice", [.var "x"], h.2.1⟩
  · exact absurd h.1 (by decide)

theorem gslt_exprTypes : NamedExprTypes gsltSpace := by
  intro h ts ty mem _
  change _ ∈ [_, _] at mem
  simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
    Atom.expression.injEq, List.cons.injEq] at mem
  rcases mem with h1 | h2
  · exact absurd h1.1 (by decide)
  · cases h2.2.1

private theorem gslt_inert_symbol {name : String}
    (neTwice : name ≠ "twice")
    (neEmpty : name ≠ "Empty")
    (neError : name ≠ "Error")
    (notMin : minimalInstruction (.expression [.symbol name]) = false) :
    InertSymbol gsltSpace GroundedDispatch.standard name where
  notEmpty := neEmpty
  notError := neError
  notMinimal := notMin
  noHeadEq := by
    intro args rhs mem
    change _ ∈ [_, _] at mem
    simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
      Atom.expression.injEq, List.cons.injEq] at mem
    rcases mem with h1 | h2
    · exact neTwice (Atom.symbol.inj h1.2.1.1)
    · exact absurd h2.1 (by decide)
  inactive := Or.inl rfl
  untyped := noNonUndefinedType_of_annotated fun ty mem => by
    change _ ∈ [_, _] at mem
    simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
      Atom.expression.injEq, List.cons.injEq] at mem
    rcases mem with h1 | h2
    · exact absurd h1.1 (by decide)
    · exact (neTwice (by simpa using h2.2.1)).elim
  noExprType := fun args => noNonUndefinedType_of_annotated fun ty mem => by
    change _ ∈ [_, _] at mem
    simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
      Atom.expression.injEq, List.cons.injEq] at mem
    rcases mem with h1 | h2
    · exact absurd h1.1 (by decide)
    · cases h2.2.1

theorem gslt_inert : InertAtom gsltSpace GroundedDispatch.standard gsltList := by
  have hLCons := gslt_inert_symbol (name := "LCons") (by decide) (by decide) (by decide) (by decide)
  have hRule := gslt_inert_symbol (name := "Rule") (by decide) (by decide) (by decide) (by decide)
  have hA := gslt_inert_symbol (name := "a") (by decide) (by decide) (by decide) (by decide)
  have hB := gslt_inert_symbol (name := "b") (by decide) (by decide) (by decide) (by decide)
  have hLNil := gslt_inert_symbol (name := "LNil") (by decide) (by decide) (by decide) (by decide)
  exact .cons (.symbol hLCons)
    (.cons (.cons (.symbol hRule) (.cons (.symbol hA) (.cons (.symbol hB) .nil)))
      (.cons (.symbol hLNil) .nil))

/-- `(LCons (Rule a b) LNil)` evaluates to itself uniformly across all bindings
and retained scopes, and projecting it via `decons-atom` returns `LCons` and
`((Rule a b) LNil)` intact. -/
theorem gslt_own_and_project (b : Bindings) (live : List Atom) {fuel : ℕ}
    (enough : evalFuel gsltList ≤ fuel) :
    evalAtom gsltSpace GroundedDispatch.standard gsltList Atom.undefinedType b fuel live =
      [(gsltList, b)] ∧
    (minimalStep gsltSpace GroundedDispatch.standard
      (.expression [.symbol "decons-atom", gsltList]) b (fuel + 1) live).flatMap
      (fun entry => match entry with
        | (.expression [a, t], env) =>
          (evalAtom gsltSpace GroundedDispatch.standard a Atom.undefinedType env fuel live).flatMap
            fun head =>
              (evalAtom gsltSpace GroundedDispatch.standard t Atom.undefinedType head.2 fuel live).flatMap
                fun tail => [(head.1, tail.1, tail.2)]
        | _ => []) = [(.symbol "LCons", .expression [gsltRule, .symbol "LNil"], b)] :=
  ⟨gslt_inert.own gslt_named gslt_exprTypes exprInactive_standard b live fuel enough,
   gslt_inert.project_of_fuel gslt_named gslt_exprTypes exprInactive_standard b live enough
     (fun a t env => [(a, t, env)])⟩

/-! ### Negative counterexample 1: active symbol with matching equation -/

def boomSpace : Space := Space.ofList [
  equation (.expression [.symbol "boom"]) (.symbol "BOOM")
]

def boomList : Atom :=
  .expression [.symbol "LCons", .expression [.symbol "boom"], .symbol "LNil"]

theorem boomSpace_named : Named boomSpace := by
  intro lhs rhs mem
  change _ ∈ [_] at mem
  simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
    Atom.expression.injEq, List.cons.injEq] at mem
  exact ⟨"boom", [], mem.2.1⟩

theorem boomSpace_exprTypes : NamedExprTypes boomSpace := by
  intro h ts ty mem _
  change _ ∈ [_] at mem
  simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
    Atom.expression.injEq, List.cons.injEq] at mem
  exact absurd mem.1 (by decide)

/-- A symbol with a matching equation `(= (boom) BOOM)` inside a list fails
`InertAtom` and actually reduces during evaluation. -/
theorem active_symbol_equation_reduces :
    ¬ InertAtom boomSpace GroundedDispatch.none boomList ∧
    evalAtom boomSpace GroundedDispatch.none boomList Atom.undefinedType Bindings.empty 20 [] =
      [(.expression [.symbol "LCons", .symbol "BOOM", .symbol "LNil"], Bindings.empty)] ∧
    evalAtom boomSpace GroundedDispatch.none boomList Atom.undefinedType Bindings.empty 20 [] ≠
      [(boomList, Bindings.empty)] := by
  refine ⟨?_, ?_, ?_⟩
  · intro ok
    have boomExpr : InertAtom boomSpace GroundedDispatch.none (.expression [.symbol "boom"]) :=
      ok.parts.2.parts.1
    cases boomExpr with
    | cons h _ =>
      cases h with
      | symbol sym =>
        exact sym.noHeadEq [] (.symbol "BOOM") (by decide)
  · decide +kernel
  · decide +kernel

/-! ### Negative counterexample 2: open-head and grounded-head equations (violating `Named`) -/

def openHeadSpace : Space := Space.ofList [
  equation (.expression [.var "f", .var "x", .var "y"]) (.symbol "BOOM")
]

def lconsList : Atom :=
  .expression [.symbol "LCons", .grounded (.int 1), .symbol "LNil"]

private theorem assign_of_unbound {b : Bindings} {v : String} {val : Atom}
    (h : b.lookup v = none) :
    b.assign v val = { b with assignments := b.assignments ++ [(v, val)] } := by
  simp [Bindings.assign, Bindings.isBound, h]

private theorem merge_single_fresh {b : Bindings} {v : String} {val : Atom} (k : ℕ)
    (hk : 2 ≤ k) (noEq : b.equalities = []) (unbound : b.lookup v = none) :
    mergeBindings b (Bindings.empty.assign v val) k = [b.assign v val] := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have eqOrd : b.eqClassOrdered v = [v] := by
    simp [Bindings.eqClassOrdered, Bindings.eqVarsInOrder, noEq]
  have cv : b.classValues v = [] := by
    simp [Bindings.classValues, eqOrd, unbound]
  simp [mergeBindings, Bindings.assign, Bindings.empty, Bindings.isBound, Bindings.lookup,
    addVarBinding, cv]

private theorem match_atom_var_ground {a : Atom} {v : String} {k : ℕ}
    (notVar : getMetaType a ≠ .symbol "Variable")
    (ground : Mettapedia.Languages.MeTTa.SubstitutionAlgebra.vars a = []) :
    matchAtoms a (.var v) (k + 1) = [Bindings.empty.assign v a] := by
  have hloop : (Bindings.empty.assign v a).hasLoop = false := by
    apply Bindings.hasLoop_false_of_assignment_vars_nil
    intro entry mem
    simp only [Bindings.assign, Bindings.empty, Bindings.isBound, Bindings.lookup,
      List.lookup_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.mem_singleton] at mem
    subst mem
    exact ground
  cases a with
  | symbol _ | grounded _ | expression _ =>
    simp [matchAtoms, getMetaType, Atom.symbolType, Atom.groundedType,
      Atom.expressionType, Atom.variableType, hloop]
  | var _ => exact (notVar rfl).elim

private theorem match_var_ground {v : String} {a : Atom} {k : ℕ}
    (notVar : getMetaType a ≠ .symbol "Variable")
    (ground : Mettapedia.Languages.MeTTa.SubstitutionAlgebra.vars a = []) :
    matchAtoms (.var v) a (k + 1) = [Bindings.empty.assign v a] := by
  have hloop : (Bindings.empty.assign v a).hasLoop = false := by
    apply Bindings.hasLoop_false_of_assignment_vars_nil
    intro entry mem
    simp only [Bindings.assign, Bindings.empty, Bindings.isBound, Bindings.lookup,
      List.lookup_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.mem_singleton] at mem
    subst mem
    exact ground
  cases a with
  | symbol _ | grounded _ | expression _ =>
    simp [matchAtoms, getMetaType, Atom.symbolType, Atom.groundedType,
      Atom.expressionType, Atom.variableType, hloop]
  | var _ => exact (notVar rfl).elim

private theorem matchAtoms_expr_step (ls rs : List Atom) (n : ℕ) (hlen : ls.length = rs.length) :
    matchAtoms (.expression ls) (.expression rs) (n + 1) =
      (matchAtomsList ls rs [Bindings.empty] n).filter (fun b => !b.hasLoop) := by
  rw [matchAtoms]
  simp [getMetaType, Atom.expressionType, hlen]

private theorem matchAtomsList_step {l r : Atom} {ls rs : List Atom} {b b' : Bindings}
    {v : String} {val : Atom} {k : ℕ} (hk : 2 ≤ k)
    (hm : matchAtoms l r k = [Bindings.empty.assign v val])
    (noEq : b.equalities = []) (unbound : b.lookup v = none)
    (hassign : b.assign v val = b') :
    matchAtomsList (l :: ls) (r :: rs) [b] (k + 1) = matchAtomsList ls rs [b'] k := by
  rw [matchAtomsList, hm]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [merge_single_fresh k hk noEq unbound, hassign]

private theorem eval_single_eq_boom {lhs target : Atom} {b' : Bindings}
    (htup : interpretTuple (Space.ofList [equation lhs (.symbol "BOOM")])
      GroundedDispatch.none target Bindings.empty 18 [Atom.undefinedType] =
      [(target, Bindings.empty)])
    (hhead : ∃ op rest tyName, target = .expression (op :: rest) ∧
      getAtomTypes (Space.ofList [equation lhs (.symbol "BOOM")]) op = [.symbol tyName] ∧
      isEmptyOrError target = false ∧ isErrorAtom target = false ∧
      minimalInstruction target = false)
    (hmatch : matchAtoms target
      (freshenEquationAvoiding (equationScope [] target Atom.undefinedType Bindings.empty) 0
        lhs (.symbol "BOOM")).1 17 = [b'])
    (hloop : b'.hasLoop = false) :
    evalAtom (Space.ofList [equation lhs (.symbol "BOOM")]) GroundedDispatch.none target
      Atom.undefinedType Bindings.empty 20 [] = [(.symbol "BOOM", b')] := by
  obtain ⟨op, rest, tyName, rfl, hty, hclean, hnotErr, hnotMin⟩ := hhead
  have hrf : (freshenEquationAvoiding (equationScope [] (.expression (op :: rest))
      Atom.undefinedType Bindings.empty) 0 lhs (.symbol "BOOM")).2 = .symbol "BOOM" := rfl
  have halias : Spec.Type.Presentation.BindingTheory.aliasConstraints Bindings.empty =
      Bindings.empty := rfl
  have hquery : rawQueryResults (Space.ofList [equation lhs (.symbol "BOOM")])
      (.expression (op :: rest)) Atom.undefinedType Bindings.empty 17 [] =
      [(.symbol "BOOM", b')] := by
    unfold rawQueryResults queryEquationsAvoiding
    simp only [Space.ofList, equation, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hmatch, hrf, halias]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      mergeBindings_empty, List.filterMap_cons, List.filterMap_nil,
      hloop, Bool.false_eq_true, ↓reduceIte, Bindings.applyFull]
  have hboom : evalAtom (Space.ofList [equation lhs (.symbol "BOOM")]) GroundedDispatch.none
      (.symbol "BOOM") Atom.undefinedType b' 17 [] = [(.symbol "BOOM", b')] := by
    apply evalAtom_leaf_of (by rfl) (by rfl) _ _ b' (by decide)
    · simp [Space.ofList, equation, getAtomTypes, getAnnotatedTypes, accepts_undefined]
    · intro ty _ reject; simp [accepts_undefined] at reject
  have hnotExec : GroundedDispatch.none.isExecutable op = false := rfl
  have hres : invocationResult (Space.ofList [equation lhs (.symbol "BOOM")]) GroundedDispatch.none
      (.symbol "BOOM") b' 17 (InvocationMode.pendingScope (.ordinary Atom.undefinedType) [])
      (some (.expression (op :: rest))) = [(.symbol "BOOM", b')] := rfl
  have hinvoke : invoke (Space.ofList [equation lhs (.symbol "BOOM")]) GroundedDispatch.none
      (.ordinary Atom.undefinedType) (.expression (op :: rest)) Bindings.empty 18 [] none =
      [(.symbol "BOOM", b')] := by
    rw [invoke]
    simp only [InvocationMode.errorPassthrough, hnotErr, hnotExec, hnotMin,
      Bool.false_eq_true, ↓reduceIte, InvocationMode.expected, hquery, List.isEmpty_cons,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, hres,
      ordinaryCallReturn_evaluate (.expression (op :: rest)) (.symbol "BOOM") b' _
        (by decide) (by decide), hboom]
  apply evalAtom_of_interpretExpression ⟨op, rest, rfl⟩ hclean (by rfl)
  · rw [interpretExpression]
    simp only [hty, List.flatMap_cons, isFunctionType, Bool.false_eq_true, ↓reduceIte,
      List.flatMap_nil, List.any_cons, Bool.not_false, Bool.true_or, List.append_nil,
      List.nil_append, htup, hinvoke]
    rfl
  · simp [isErrorAtom]

private theorem openHead_inert_symbol {name : String}
    (neEmpty : name ≠ "Empty") (neError : name ≠ "Error")
    (notMin : minimalInstruction (.expression [.symbol name]) = false) :
    InertSymbol openHeadSpace GroundedDispatch.none name where
  notEmpty := neEmpty
  notError := neError
  notMinimal := notMin
  noHeadEq := by
    intro args rhs mem
    change _ ∈ [_] at mem
    simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
      Atom.expression.injEq, List.cons.injEq] at mem
    cases mem.2.1.1
  inactive := Or.inl rfl
  untyped := noNonUndefinedType_of_annotated fun ty mem => by
    change _ ∈ [_] at mem
    simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
      Atom.expression.injEq, List.cons.injEq] at mem
    exact absurd mem.1 (by decide)
  noExprType := fun args => noNonUndefinedType_of_annotated fun ty mem => by
    change _ ∈ [_] at mem
    simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
      Atom.expression.injEq, List.cons.injEq] at mem
    exact absurd mem.1 (by decide)

/-- An open-head equation `(= ($f $x $y) BOOM)` violates `Named` and breaks
`InertAtom.own` even for an otherwise inert `(LCons 1 LNil)`. -/
theorem open_head_equation_breaks_own :
    ¬ Named openHeadSpace ∧
    InertAtom openHeadSpace GroundedDispatch.none lconsList ∧
    (∃ b', evalAtom openHeadSpace GroundedDispatch.none lconsList Atom.undefinedType
      Bindings.empty 20 [] = [(.symbol "BOOM", b')]) ∧
    evalAtom openHeadSpace GroundedDispatch.none lconsList Atom.undefinedType Bindings.empty 20 [] ≠
      [(lconsList, Bindings.empty)] := by
  have heval : ∃ b', evalAtom openHeadSpace GroundedDispatch.none lconsList Atom.undefinedType
      Bindings.empty 20 [] = [(.symbol "BOOM", b')] := by
    generalize hren : instanceName (equationScope [] lconsList Atom.undefinedType Bindings.empty)
      (atomVariables (.expression [.var "f", .var "x", .var "y"]) ++
        atomVariables (.symbol "BOOM")).eraseDups 0 = ren
    have hinj : Function.Injective ren := by
      rw [← hren]; exact instanceName_injective _ _ _
    have hfx : ren "f" ≠ ren "x" := fun h => absurd (hinj h) (by decide)
    have hfy : ren "f" ≠ ren "y" := fun h => absurd (hinj h) (by decide)
    have hxy : ren "x" ≠ ren "y" := fun h => absurd (hinj h) (by decide)
    let b1 : Bindings := { assignments := [(ren "f", .symbol "LCons")], equalities := [] }
    let b2 : Bindings := { assignments := [(ren "f", .symbol "LCons"), (ren "x", .grounded (.int 1))],
                           equalities := [] }
    let b3 : Bindings := { assignments := [(ren "f", .symbol "LCons"), (ren "x", .grounded (.int 1)),
                                           (ren "y", .symbol "LNil")], equalities := [] }
    have hb1_eq : Bindings.empty.assign (ren "f") (.symbol "LCons") = b1 := rfl
    have hb1_lu : b1.lookup (ren "x") = none := by
      simp [b1, Bindings.lookup, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hfx)]
    have hb2_eq : b1.assign (ren "x") (.grounded (.int 1)) = b2 := by
      rw [assign_of_unbound hb1_lu]; rfl
    have hb2_lu : b2.lookup (ren "y") = none := by
      simp [b2, Bindings.lookup, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hfy),
        beq_eq_false_iff_ne.mpr (Ne.symm hxy)]
    have hb3_eq : b2.assign (ren "y") (.symbol "LNil") = b3 := by
      rw [assign_of_unbound hb2_lu]; rfl
    have hloop3 : b3.hasLoop = false := by
      apply Bindings.hasLoop_false_of_assignment_vars_nil
      intro entry mem
      simp only [b3, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> rfl
    have hmatch : matchAtoms lconsList
        (freshenEquationAvoiding (equationScope [] lconsList Atom.undefinedType Bindings.empty) 0
          (.expression [.var "f", .var "x", .var "y"]) (.symbol "BOOM")).1 17 = [b3] := by
      unfold freshenEquationAvoiding
      simp only [renameAtom, renameAtomList]
      rw [hren]
      dsimp only [lconsList]
      rw [matchAtoms_expr_step [.symbol "LCons", .grounded (.int 1), .symbol "LNil"]
        [.var (ren "f"), .var (ren "x"), .var (ren "y")] 16 rfl]
      rw [matchAtomsList_step (by omega) (match_atom_var_ground (by decide) rfl) rfl rfl hb1_eq]
      rw [matchAtomsList_step (by omega) (match_atom_var_ground (by decide) rfl) rfl hb1_lu hb2_eq]
      rw [matchAtomsList_step (by omega) (match_atom_var_ground (by decide) rfl) rfl hb2_lu hb3_eq]
      rw [matchAtomsList]
      simp [hloop3]
    refine ⟨b3, eval_single_eq_boom (by decide +kernel)
      ⟨.symbol "LCons", [.grounded (.int 1), .symbol "LNil"], "%Undefined%",
        rfl, rfl, rfl, rfl, rfl⟩
      hmatch hloop3⟩
  refine ⟨?_, ?_, heval, ?_⟩
  · intro named
    obtain ⟨_, _, eq⟩ := named (.expression [.var "f", .var "x", .var "y"]) (.symbol "BOOM")
      (by decide)
    cases eq
  · exact .cons (.symbol (openHead_inert_symbol (by decide) (by decide) (by decide)))
      (.cons (.grounded (Or.inl rfl))
        (.cons (.symbol (openHead_inert_symbol (by decide) (by decide) (by decide))) .nil))
  · obtain ⟨b', hb'⟩ := heval
    rw [hb']
    intro eq
    injection eq with h1 _
    injection h1 with h2 _
    cases h2

def openHeadBinarySpace : Space := Space.ofList [
  equation (.expression [.var "f", .var "x"]) (.symbol "BOOM")
]

/-- Even a binary open-head equation `(= ($f $x) BOOM)` breaks `InertAtom.project`
on `(LCons 1 LNil)`: `decons-atom` exposes `(1 LNil)`, which matches `($f $x)` and
reduces to `BOOM`. -/
theorem open_head_binary_breaks_tail :
    ¬ Named openHeadBinarySpace ∧
    (∃ b', evalAtom openHeadBinarySpace GroundedDispatch.none
      (.expression [.grounded (.int 1), .symbol "LNil"]) Atom.undefinedType
      Bindings.empty 20 [] = [(.symbol "BOOM", b')]) := by
  refine ⟨?_, ?_⟩
  · intro named
    obtain ⟨_, _, eq⟩ := named (.expression [.var "f", .var "x"]) (.symbol "BOOM") (by decide)
    cases eq
  · let tailExpr : Atom := .expression [.grounded (.int 1), .symbol "LNil"]
    generalize hren : instanceName (equationScope [] tailExpr Atom.undefinedType Bindings.empty)
      (atomVariables (.expression [.var "f", .var "x"]) ++
        atomVariables (.symbol "BOOM")).eraseDups 0 = ren
    have hinj : Function.Injective ren := by
      rw [← hren]; exact instanceName_injective _ _ _
    have hfx : ren "f" ≠ ren "x" := fun h => absurd (hinj h) (by decide)
    let b1 : Bindings := { assignments := [(ren "f", .grounded (.int 1))], equalities := [] }
    let b2 : Bindings := { assignments := [(ren "f", .grounded (.int 1)), (ren "x", .symbol "LNil")],
                           equalities := [] }
    have hb1_eq : Bindings.empty.assign (ren "f") (.grounded (.int 1)) = b1 := rfl
    have hb1_lu : b1.lookup (ren "x") = none := by
      simp [b1, Bindings.lookup, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hfx)]
    have hb2_eq : b1.assign (ren "x") (.symbol "LNil") = b2 := by
      rw [assign_of_unbound hb1_lu]; rfl
    have hloop2 : b2.hasLoop = false := by
      apply Bindings.hasLoop_false_of_assignment_vars_nil
      intro entry mem
      simp only [b2, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> rfl
    have hmatch : matchAtoms tailExpr
        (freshenEquationAvoiding (equationScope [] tailExpr Atom.undefinedType Bindings.empty) 0
          (.expression [.var "f", .var "x"]) (.symbol "BOOM")).1 17 = [b2] := by
      unfold freshenEquationAvoiding
      simp only [renameAtom, renameAtomList]
      rw [hren]
      dsimp only [tailExpr]
      rw [matchAtoms_expr_step [.grounded (.int 1), .symbol "LNil"]
        [.var (ren "f"), .var (ren "x")] 16 rfl]
      rw [matchAtomsList_step (by omega) (match_atom_var_ground (by decide) rfl) rfl rfl hb1_eq]
      rw [matchAtomsList_step (by omega) (match_atom_var_ground (by decide) rfl) rfl hb1_lu hb2_eq]
      rw [matchAtomsList]
      simp [hloop2]
    refine ⟨b2, eval_single_eq_boom (by decide +kernel)
      ⟨.grounded (.int 1), [.symbol "LNil"], "Number", rfl, rfl, rfl, rfl, rfl⟩
      hmatch hloop2⟩

def groundedHeadSpace : Space := Space.ofList [
  equation (.expression [.grounded (.int 1), .grounded (.int 2)]) (.symbol "BOOM")
]

def lconsNumbers : Atom :=
  .expression [.symbol "LCons", .grounded (.int 1), .grounded (.int 2)]

/-- A grounded-head equation `(= (1 2) BOOM)` violates `Named` without matching
any symbol-headed query; `decons-atom` on `(LCons 1 2)` exposes `(1 2)`, which
reduces to `BOOM`. -/
theorem grounded_head_equation_breaks_projection :
    ¬ Named groundedHeadSpace ∧
    InertAtom groundedHeadSpace GroundedDispatch.none lconsNumbers ∧
    (minimalStep groundedHeadSpace GroundedDispatch.none
      (.expression [.symbol "decons-atom", lconsNumbers]) Bindings.empty 21 []).flatMap
      (fun entry => match entry with
        | (.expression [_, t], env) =>
          evalAtom groundedHeadSpace GroundedDispatch.none t Atom.undefinedType env 20 []
        | _ => []) = [(.symbol "BOOM", Bindings.empty)] := by
  refine ⟨?_, ?_, ?_⟩
  · intro named
    obtain ⟨_, _, eq⟩ := named (.expression [.grounded (.int 1), .grounded (.int 2)])
      (.symbol "BOOM") (by decide)
    cases eq
  · refine .cons (.symbol ?_) (.cons (.grounded (Or.inl rfl)) (.cons (.grounded (Or.inl rfl)) .nil))
    refine ⟨by decide, by decide, by decide, ?_, Or.inl rfl, ?_, ?_⟩
    · intro args rhs mem
      change _ ∈ [_] at mem
      simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
        Atom.expression.injEq, List.cons.injEq] at mem
      cases mem.2.1.1
    · exact noNonUndefinedType_of_annotated fun ty mem => by
        change _ ∈ [_] at mem
        simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
          Atom.expression.injEq, List.cons.injEq] at mem
        exact absurd mem.1 (by decide)
    · intro args
      exact noNonUndefinedType_of_annotated fun ty mem => by
        change _ ∈ [_] at mem
        simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
          Atom.expression.injEq, List.cons.injEq] at mem
        exact absurd mem.1 (by decide)
  · decide +kernel

/-! ### Negative counterexample 3: declared non-`%Undefined%` type & executable grounded op -/

def typedOpSpace : Space := Space.ofList [
  .expression [.symbol ":", .symbol "f", arrowType [.symbol "Number"] (.symbol "Number")]
]

def badTypedList : Atom :=
  .expression [.symbol "LCons", .expression [.symbol "f", .grounded (.string "x")], .symbol "LNil"]

/-- A symbol with a declared non-`%Undefined%` function type inside a list
fails `InertAtom` and breaks self-evaluation even with zero equations. -/
theorem declared_function_type_breaks_own :
    Named typedOpSpace ∧
    NamedExprTypes typedOpSpace ∧
    ¬ InertAtom typedOpSpace GroundedDispatch.none badTypedList ∧
    evalAtom typedOpSpace GroundedDispatch.none badTypedList Atom.undefinedType Bindings.empty 20 [] ≠
      [(badTypedList, Bindings.empty)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lhs rhs mem
    change _ ∈ [_] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false,
      Atom.expression.injEq, List.cons.injEq] at mem
    exact absurd mem.1 (by decide)
  · intro h ts ty mem _
    change _ ∈ [_] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false,
      Atom.expression.injEq, List.cons.injEq] at mem
    cases mem.2.1
  · intro ok
    have fSym : InertAtom typedOpSpace GroundedDispatch.none (.symbol "f") :=
      ok.parts.2.parts.1.parts.1
    cases fSym with
    | symbol sym =>
      have eq := sym.untyped (arrowType [.symbol "Number"] (.symbol "Number")) (by decide)
      cases eq
  · decide +kernel

def execOp : GroundedValue := .custom "Op" "boom"

def execDispatch : GroundedDispatch where
  isExecutable
    | .grounded (.custom "Op" "boom") => true
    | _ => false
  execute
    | .grounded (.custom "Op" "boom"), _ => .ok [(.symbol "BOOM", Bindings.empty)]
    | _, _ => .noReduce

def execList : Atom :=
  .expression [.symbol "LCons", .expression [.grounded execOp, .grounded (.int 1)], .symbol "LNil"]

/-- An active executable grounded operation inside a list fails `InertAtom` and
reduces during evaluation even in an empty space. -/
theorem executable_grounded_breaks_own :
    ¬ InertAtom (Space.ofList []) execDispatch execList ∧
    evalAtom (Space.ofList []) execDispatch execList Atom.undefinedType Bindings.empty 20 [] =
      [(.expression [.symbol "LCons", .symbol "BOOM", .symbol "LNil"], Bindings.empty)] ∧
    evalAtom (Space.ofList []) execDispatch execList Atom.undefinedType Bindings.empty 20 [] ≠
      [(execList, Bindings.empty)] := by
  refine ⟨?_, ?_, ?_⟩
  · intro ok
    have opOk : InertAtom (Space.ofList []) execDispatch (.grounded execOp) :=
      ok.parts.2.parts.1.parts.1
    cases opOk with
    | grounded inactive =>
      rcases inactive with h1 | h2
      · cases h1
      · have h := h2 []
        cases h
  · decide +kernel
  · decide +kernel

/-! ### Negative counterexample 4: expression-level type annotations on projected suffixes -/

def exprTypedSpace : Space := Space.ofList [
  .expression [.symbol ":", .expression [.symbol "Rule", .symbol "a"],
    arrowType [.symbol "Number"] (.symbol "Number")]
]

def exprTypedList : Atom :=
  .expression [.symbol "LCons", .expression [.symbol "Rule", .symbol "a"], .grounded (.string "x")]

/-- A non-`%Undefined%` type annotation on a symbol-headed subexpression
`(: (Rule a) (-> Number Number))` violates `NoHeadExprType` on `Rule`;
`decons-atom` places `(Rule a)` in head position of the tail `((Rule a) "x")`,
which then fails self-evaluation. -/
theorem headed_expr_type_breaks_projection :
    ¬ InertAtom exprTypedSpace GroundedDispatch.none exprTypedList ∧
    evalAtom exprTypedSpace GroundedDispatch.none
      (.expression [.expression [.symbol "Rule", .symbol "a"], .grounded (.string "x")])
      Atom.undefinedType Bindings.empty 20 [] ≠
      [(.expression [.expression [.symbol "Rule", .symbol "a"], .grounded (.string "x")],
        Bindings.empty)] := by
  refine ⟨?_, ?_⟩
  · intro ok
    have ruleSym : InertAtom exprTypedSpace GroundedDispatch.none (.symbol "Rule") :=
      ok.parts.2.parts.1.parts.1
    cases ruleSym with
    | symbol sym =>
      have eq := sym.noExprType [.symbol "a"]
        (arrowType [.symbol "Number"] (.symbol "Number")) (by decide)
      cases eq
  · decide +kernel

def headlessExprTypedSpace : Space := Space.ofList [
  .expression [.symbol ":", .expression [.grounded (.int 1), .grounded (.int 2)],
    arrowType [.symbol "Number"] (.symbol "Number")]
]

def headlessExprTypedTail : Atom :=
  .expression [.expression [.grounded (.int 1), .grounded (.int 2)], .grounded (.string "x")]

/-- A headless expression type annotation `(: (1 2) (-> Number Number))`
violates `NamedExprTypes` even when `InertAtom` holds for every node, breaking
`InertAtom.own` on `((1 2) "x")`. -/
theorem headless_expr_type_breaks_own :
    ¬ NamedExprTypes headlessExprTypedSpace ∧
    InertAtom headlessExprTypedSpace GroundedDispatch.none headlessExprTypedTail ∧
    evalAtom headlessExprTypedSpace GroundedDispatch.none headlessExprTypedTail
      Atom.undefinedType Bindings.empty 20 [] ≠
      [(headlessExprTypedTail, Bindings.empty)] := by
  refine ⟨?_, ?_, ?_⟩
  · intro namedTy
    obtain ⟨_, eq⟩ := namedTy (.grounded (.int 1)) [.grounded (.int 2)]
      (arrowType [.symbol "Number"] (.symbol "Number")) (by decide) (by decide)
    cases eq
  · exact .cons (.cons (.grounded (Or.inl rfl)) (.cons (.grounded (Or.inl rfl)) .nil))
      (.cons (.grounded (Or.inl rfl)) .nil)
  · decide +kernel

/-! ### Negative counterexample 5: variable and special symbols inside a list -/

def fooSpace : Space := Space.ofList [
  equation (.expression [.symbol "foo", .var "x"]) (.symbol "BOOM")
]

def varList : Atom :=
  .expression [.symbol "LCons", .var "v", .grounded (.int 1)]

/-- Even in a `Named` space, a variable inside a list fails `InertAtom`:
`decons-atom` exposes `($v 1)`, which unifies with `(= (foo $x) BOOM)`. -/
theorem variable_in_list_breaks_projection :
    Named fooSpace ∧
    ¬ InertAtom fooSpace GroundedDispatch.none varList ∧
    (∃ b', evalAtom fooSpace GroundedDispatch.none
      (.expression [.var "v", .grounded (.int 1)]) Atom.undefinedType Bindings.empty 20 [] =
      [(.symbol "BOOM", b')]) ∧
    evalAtom fooSpace GroundedDispatch.none
      (.expression [.var "v", .grounded (.int 1)]) Atom.undefinedType Bindings.empty 20 [] ≠
      [(.expression [.var "v", .grounded (.int 1)], Bindings.empty)] := by
  let tailExpr : Atom := .expression [.var "v", .grounded (.int 1)]
  have heval : ∃ b', evalAtom fooSpace GroundedDispatch.none tailExpr
      Atom.undefinedType Bindings.empty 20 [] = [(.symbol "BOOM", b')] := by
    have hv_in : "v" ∈ equationScope [] tailExpr Atom.undefinedType Bindings.empty := by
      simp [equationScope, tailExpr, atomVariables, atomListVariables]
    generalize hren : instanceName (equationScope [] tailExpr Atom.undefinedType Bindings.empty)
      (atomVariables (.expression [.symbol "foo", .var "x"]) ++
        atomVariables (.symbol "BOOM")).eraseDups 0 = ren
    have hxne : ren "x" ≠ "v" := by
      intro h
      have hnot := instanceName_not_mem (equationScope [] tailExpr Atom.undefinedType Bindings.empty)
        (atomVariables (.expression [.symbol "foo", .var "x"]) ++
          atomVariables (.symbol "BOOM")).eraseDups 0 "x"
      rw [hren, h] at hnot
      exact hnot hv_in
    let b1 : Bindings := { assignments := [("v", .symbol "foo")], equalities := [] }
    let b2 : Bindings := { assignments := [("v", .symbol "foo"), (ren "x", .grounded (.int 1))],
                           equalities := [] }
    have hb1_eq : Bindings.empty.assign "v" (.symbol "foo") = b1 := rfl
    have hb1_lu : b1.lookup (ren "x") = none := by
      simp [b1, Bindings.lookup, List.lookup, beq_eq_false_iff_ne.mpr hxne]
    have hb2_eq : b1.assign (ren "x") (.grounded (.int 1)) = b2 := by
      rw [assign_of_unbound hb1_lu]; rfl
    have hloop2 : b2.hasLoop = false := by
      apply Bindings.hasLoop_false_of_assignment_vars_nil
      intro entry mem
      simp only [b2, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> rfl
    have hmatch : matchAtoms tailExpr
        (freshenEquationAvoiding (equationScope [] tailExpr Atom.undefinedType Bindings.empty) 0
          (.expression [.symbol "foo", .var "x"]) (.symbol "BOOM")).1 17 = [b2] := by
      unfold freshenEquationAvoiding
      simp only [renameAtom, renameAtomList]
      rw [hren]
      dsimp only [tailExpr]
      rw [matchAtoms_expr_step [.var "v", .grounded (.int 1)]
        [.symbol "foo", .var (ren "x")] 16 rfl]
      rw [matchAtomsList_step (by omega) (match_var_ground (by decide) rfl) rfl rfl hb1_eq]
      rw [matchAtomsList_step (by omega) (match_atom_var_ground (by decide) rfl) rfl hb1_lu hb2_eq]
      rw [matchAtomsList]
      simp [hloop2]
    refine ⟨b2, eval_single_eq_boom (by decide +kernel)
      ⟨.var "v", [.grounded (.int 1)], "%Undefined%", rfl, rfl, rfl, rfl, rfl⟩
      hmatch hloop2⟩
  refine ⟨?_, ?_, heval, ?_⟩
  · intro lhs rhs mem
    change _ ∈ [_] at mem
    simp only [equation, List.mem_cons, List.not_mem_nil, or_false,
      Atom.expression.injEq, List.cons.injEq] at mem
    exact ⟨"foo", [.var "x"], mem.2.1⟩
  · intro ok
    have varOk : InertAtom fooSpace GroundedDispatch.none (.var "v") := ok.parts.2.parts.1
    cases varOk
  · obtain ⟨b', hb'⟩ := heval
    rw [hb']
    intro eq
    injection eq with h1 _
    injection h1 with h2 _
    cases h2

/-- `Empty` and minimal instruction heads (`cons-atom`) inside a list fail
`InertAtom` and break self-evaluation even in an empty space. -/
theorem special_symbols_break_own :
    let emptyList := Atom.expression [.symbol "LCons", .symbol "Empty", .symbol "LNil"]
    let minimalList := Atom.expression
      [.symbol "LCons", .expression [.symbol "cons-atom", .grounded (.int 1), .expression []],
       .symbol "LNil"]
    ¬ InertAtom (Space.ofList []) GroundedDispatch.none emptyList ∧
    evalAtom (Space.ofList []) GroundedDispatch.none emptyList Atom.undefinedType
      Bindings.empty 20 [] = [(.symbol "Empty", Bindings.empty)] ∧
    ¬ InertAtom (Space.ofList []) GroundedDispatch.none minimalList ∧
    evalAtom (Space.ofList []) GroundedDispatch.none minimalList Atom.undefinedType
      Bindings.empty 20 [] =
      [(.expression [.symbol "LCons", .expression [.grounded (.int 1)], .symbol "LNil"],
        Bindings.empty)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ok
    have eOk := ok.parts.2.parts.1
    cases eOk with
    | symbol sym => exact sym.notEmpty rfl
  · decide +kernel
  · intro ok
    have mOk := ok.parts.2.parts.1.parts.1
    cases mOk with
    | symbol sym =>
      have h := sym.notMinimal
      cases h
  · decide +kernel

end Controls

end Mettapedia.Languages.MeTTa.HE.InertList
