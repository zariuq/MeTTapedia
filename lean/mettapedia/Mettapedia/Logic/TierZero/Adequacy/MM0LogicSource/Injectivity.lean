module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Representation

/-!
# Terms without defined operations are determined by their values

Two terms over the primitive operations of a table that have the same value, for different variables of the
context at different places and for different names, are the same term (`value_injective`). So the terms of a
page that have the same value are equal after all definitions are unfolded.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.GSLTPresentation (regularPositions regularPositions_nodup)
open Mettapedia.OSLF.Binding

/-! ## Applications of terms without names -/

/-- The head and the arguments of an application. -/
def unwind : Nameless → List Nameless → Nameless × List Nameless
  | .app f a, as => unwind f (a :: as)
  | .index i, as => (.index i, as)
  | .name x, as => (.name x, as)
  | .symbol f, as => (.symbol f, as)
  | .abs t, as => (.abs t, as)

theorem unwind_foldl (h : Nameless) (as bs : List Nameless) :
    unwind (as.foldl .app h) bs = unwind h (as ++ bs) := by
  induction as generalizing h with
  | nil => rfl
  | cons a as ih => exact ih (.app h a)

theorem abstractions_injective : ∀ (k : Nat) {t t' : Nameless}, abstractions k t = abstractions k t' → t = t'
  | 0, _, _, same => same
  | k + 1, _, _, same => abstractions_injective k (Nameless.abs.inj same)

/-! ## Variables at different places -/

/-- The variables of `Γ` stand at different places below `n`. -/
def Levels {Γ : List Nat} (ν : Valuation Γ) (n : Nat) : Prop :=
  ∃ l : (s : Nat) → Var Γ s → Nat, (∀ s v, ν s v = level (l s v)) ∧ (∀ s v, l s v < n) ∧
    ∀ s v v', l s v = l s v' → v = v'

theorem under_congr {Srt M : Type} {Γ : List Srt} (ν : Valuation Γ M) : ∀ (bs : List Srt) {vs vs' : Nat → M},
    (∀ j < bs.length, vs j = vs' j) → under bs vs ν = under bs vs' ν
  | [], _, _, _ => rfl
  | _ :: bs, vs, vs', same => by
    funext s v
    cases v with
    | zero => exact same 0 (by simp)
    | succ v =>
      exact congrFun (congrFun (under_congr ν bs fun j hj => same (j + 1) (by simpa using hj)) s) v

theorem Levels.under {Γ : List Nat} {ν : Valuation Γ} {n : Nat} (levels : Levels ν n) (bs : List Nat)
    {vs : Nat → Value} (new : ∀ j < bs.length, vs j = level (n + j)) :
    Levels (under bs vs ν) (n + bs.length) := by
  obtain ⟨l, stands, inside, apart⟩ := levels
  have all : ∀ (bs : List Nat) (m : Nat) (vs : Nat → Value), n ≤ m → (∀ j < bs.length, vs j = level (m + j)) →
      ∃ l' : (s : Nat) → Var (bs ++ Γ) s → Nat,
        (∀ s v, MM0LogicSource.under bs vs ν s v = level (l' s v)) ∧
        (∀ s v, l' s v < n ∨ m ≤ l' s v ∧ l' s v < m + bs.length) ∧ ∀ s v v', l' s v = l' s v' → v = v' := by
    intro bs
    induction bs with
    | nil => exact fun m vs _ _ => ⟨l, stands, fun s v => .inl (inside s v), apart⟩
    | cons b bs ih =>
      intro m vs hm new
      obtain ⟨l', stands', inside', apart'⟩ := ih (m + 1) (fun j => vs (j + 1)) (by omega) fun j hj =>
        (new (j + 1) (by simpa using hj)).trans (congrArg level (by omega))
      refine ⟨fun s v => match v with | .zero => m | .succ v => l' s v, fun s v => ?_, fun s v => ?_,
        fun s v v' same => ?_⟩
      · cases v with
        | zero => exact new 0 (by simp)
        | succ v => exact stands' s v
      · cases v with
        | zero => exact .inr ⟨Nat.le_refl _, by simp⟩
        | succ v =>
          rcases inside' s v with h | h
          · exact .inl h
          · exact .inr ⟨by show m ≤ l' s v; omega, by show l' s v < _; simp only [List.length_cons]; omega⟩
      · cases v with
        | zero =>
          cases v' with
          | zero => rfl
          | succ v' =>
            have := inside' _ v'
            change m = l' _ v' at same
            omega
        | succ v =>
          cases v' with
          | zero =>
            have := inside' _ v
            change l' _ v = m at same
            omega
          | succ v' => exact congrArg Var.succ (apart' s v v' same)
  obtain ⟨l', stands', inside', apart'⟩ := all bs n vs (Nat.le_refl _) new
  exact ⟨l', stands', fun s v => by have := inside' s v; omega, apart'⟩

/-! ## Terms -/

/-- Different names for the elements of `W`, applied to their arguments. -/
def distinctNames {W : Type} (code : W → Nat) : Names W := fun i vs n =>
  (vs.map fun v => v n).foldl .app (.name (code i))

section
variable {W : Type} {e : W → List Nat × Nat} {signature : TermSignature} {defs : List (Nat × Definition.Body)}
  {code : W → Nat}

/-- The value of a term over primitive operations and different names. -/
abbrev plainValue (defs : List (Nat × Definition.Body)) (code : W → Nat) {Γ : List Nat} {s : Nat}
    (t : TableTerm (primitives signature defs) e Γ s) (ν : Valuation Γ) : Value :=
  value (withNames (tableAlgebra (symbolValue signature defs)) (distinctNames code)) t ν

theorem unwind_variable {Γ : List Nat} {s : Nat} {ν : Valuation Γ} {l : (s : Nat) → Var Γ s → Nat}
    (stands : ∀ s v, ν s v = level (l s v)) (v : Var Γ s) (n : Nat) :
    unwind (plainValue (signature := signature) (e := e) defs code (.var v) ν n) [] =
      (.index (n - (l s v + 1)), []) := by
  show unwind (ν s v n) [] = _
  rw [stands]
  rfl

/-- The value of a primitive operation: the operation applied to its arguments below their binders. -/
theorem unwind_operation {Γ : List Nat} {s : Nat} (o : Operation (primitives signature defs) s)
    (xs : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e)
      ((regularPositions o.declaration.arguments).map (argumentArity o.declaration.arguments)) Γ)
    (ν : Valuation Γ) (n : Nat) :
    unwind (plainValue defs code (.op (.inl o) xs) ν n) [] =
      (.symbol o.symbol, (regularPositions o.declaration.arguments).map
        (argumentValue o.declaration.arguments (argumentClosures o.declaration.arguments
          (values (withNames (tableAlgebra (symbolValue signature defs)) (distinctNames code)) xs ν)) n)) := by
  obtain ⟨none, known⟩ := primitives_iff.mp o.known
  show unwind (symbolValue signature defs o.symbol _ n) [] = _
  rw [symbolValue_primitive none, argumentsOf_eq known, primitive, unwind_foldl]
  simp [unwind]

theorem unwind_name {Γ : List Nat} (i : W)
    (xs : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e)
      ((e i).1.map fun b => ([], b)) Γ) (ν : Valuation Γ) (n : Nat) :
    unwind (plainValue defs code (.op (.inr (.mk i)) xs) ν n) [] =
      (.name (code i), ((values (withNames (tableAlgebra (symbolValue signature defs)) (distinctNames code)) xs ν).map
        fun g => g fun _ => junk).map fun v => v n) := by
  show unwind (List.foldl _ _ _) [] = _
  rw [unwind_foldl]
  simp [unwind]

theorem unwound {t t' : Nameless} (same : t = t') : unwind t [] = unwind t' [] := congrArg (unwind · []) same

/-- Arguments that have the same values below their binders. -/
def SameArguments (defs : List (Nat × Definition.Body)) (code : W → Nat) {as : List (List Nat × Nat)} {Γ : List Nat}
    (xs ys : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e) as Γ)
    (ν : Valuation Γ) (n : Nat) : Prop :=
  ∀ (j : Nat) (a : List Nat × Nat), as[j]? = some a → ∃ vs : Nat → Value,
    (∀ i < a.1.length, vs i = level (n + i)) ∧
      (values (withNames (tableAlgebra (symbolValue signature defs)) (distinctNames code)) xs ν).getD j
        (fun _ => junk) vs (n + a.1.length) =
      (values (withNames (tableAlgebra (symbolValue signature defs)) (distinctNames code)) ys ν).getD j
        (fun _ => junk) vs (n + a.1.length)

theorem operation_injective {Γ : List Nat} {s : Nat} {o o' : Operation (primitives signature defs) s}
    {xs : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e)
      ((regularPositions o.declaration.arguments).map (argumentArity o.declaration.arguments)) Γ}
    {ys : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e)
      ((regularPositions o'.declaration.arguments).map (argumentArity o'.declaration.arguments)) Γ}
    {ν : Valuation Γ} {n : Nat} (ih : ∀ ys, SameArguments defs code xs ys ν n → xs = ys)
    (same : plainValue defs code (.op (.inl o) xs) ν n = plainValue defs code (.op (.inl o') ys) ν n) :
    (Term.op (.inl o) xs : TableTerm (primitives signature defs) e Γ s) = .op (.inl o') ys := by
  have both := (unwind_operation o xs ν n).symm.trans ((unwound same).trans (unwind_operation o' ys ν n))
  simp only [Prod.mk.injEq, Nameless.symbol.injEq] at both
  obtain ⟨f, d, known, result⟩ := o
  obtain ⟨f', d', known', result'⟩ := o'
  obtain ⟨rfl, both⟩ := both
  obtain rfl := Option.some.inj (known.symm.trans known')
  refine congrArg (fun zs => Term.op (S := ContextualFamily.signature (tableSignature (primitives signature defs)) e)
    (.inl (⟨f, d, known, result⟩ : Operation (primitives signature defs) _)) zs) (ih ys ?_)
  intro j a ha
  rw [List.getElem?_map] at ha
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ha
  have member := List.mem_of_getElem? hu
  have index : (regularPositions d.arguments).idxOf u = j := by
    obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp hu
    exact (regularPositions_nodup _).idxOf_getElem _ inside
  have here := abstractions_injective _ (List.map_inj_left.mp both u member)
  simp only [argumentClosures, ite_eq_left member, index, opened_eq, ← scopeOf_eq_needs member] at here
  refine ⟨fun j => lookup ((scopeOf d.arguments u).getD j 0) (stackOf (scopeOf d.arguments u) fun j => level (n + j)),
    fun i hi => lookup_stackOf (scopeOf_nodup _ _) (fun j => level (n + j)) (by simpa [argumentArity] using hi), ?_⟩
  simpa [argumentArity] using here

theorem name_injective (apart : ∀ i j, code i = code j → i = j) {Γ : List Nat} {i i' : W}
    {xs : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e)
      ((e i).1.map fun b => ([], b)) Γ}
    {ys : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e)
      ((e i').1.map fun b => ([], b)) Γ}
    {ν : Valuation Γ} {n : Nat} (ih : ∀ ys, SameArguments defs code xs ys ν n → xs = ys)
    (sorts : (e i).2 = (e i').2)
    (same : plainValue defs code (.op (.inr (.mk i)) xs) ν n = plainValue defs code (.op (.inr (.mk i')) ys) ν n) :
    (sorts ▸ (Term.op (.inr (.mk i)) xs : TableTerm (primitives signature defs) e Γ (e i).2) :
      TableTerm (primitives signature defs) e Γ (e i').2) = .op (.inr (.mk i')) ys := by
  have both := (unwind_name i xs ν n).symm.trans ((unwound same).trans (unwind_name i' ys ν n))
  simp only [Prod.mk.injEq, Nameless.name.injEq] at both
  obtain ⟨names, both⟩ := both
  obtain rfl := apart _ _ names
  refine congrArg (fun zs => Term.op (S := ContextualFamily.signature (tableSignature (primitives signature defs)) e)
    (.inr (.mk i)) zs) (ih ys ?_)
  intro j a ha
  rw [List.getElem?_map] at ha
  obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp ha
  refine ⟨fun _ => junk, fun _ h => by simp at h, ?_⟩
  have here := congrArg (fun l => (l[j]?).getD (.index 0)) both
  simp only [List.getElem?_map, Option.map_map] at here
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  cases hx : (values (withNames (tableAlgebra (symbolValue signature defs)) (distinctNames code)) xs ν)[j]? with
  | none =>
    cases hy : (values (withNames (tableAlgebra (symbolValue signature defs)) (distinctNames code)) ys ν)[j]? with
    | none => rfl
    | some g => simpa [hx, hy, junk_apply] using here
  | some g =>
    cases hy : (values (withNames (tableAlgebra (symbolValue signature defs)) (distinctNames code)) ys ν)[j]? with
    | none => simpa [hx, hy, junk_apply] using here
    | some g' => simpa [hx, hy] using here

theorem variable_injective {Γ : List Nat} {s : Nat} {v v' : Var Γ s} {ν : Valuation Γ} {n : Nat} (levels : Levels ν n)
    (same : plainValue (signature := signature) (e := e) defs code (.var v) ν n =
      plainValue (signature := signature) (e := e) defs code (.var v') ν n) : v = v' := by
  obtain ⟨l, stands, inside, distinct⟩ := levels
  have both := (unwind_variable stands v n).symm.trans ((unwound same).trans (unwind_variable stands v' n))
  simp only [Prod.mk.injEq, Nameless.index.injEq, and_true] at both
  exact distinct s v v' (by have := inside s v; have := inside s v'; omega)

mutual
/-- **Terms over primitive operations with the same value are equal.** -/
theorem value_injective (apart : ∀ i j, code i = code j → i = j) : ∀ {Γ : List Nat} {s s' : Nat}
    (t : TableTerm (primitives signature defs) e Γ s) (t' : TableTerm (primitives signature defs) e Γ s')
    (sorts : s = s') {ν : Valuation Γ} {n : Nat}, Levels ν n →
      plainValue defs code t ν n = plainValue defs code t' ν n → sorts ▸ t = t'
  | _, _, _, .var _, .var _, sorts, _, _, levels, same => by
    subst sorts
    exact congrArg _ (variable_injective levels same)
  | _, _, _, .var v, .op (.inl o) ys, _, ν, n, ⟨_, stands, _, _⟩, same =>
    absurd ((unwind_variable stands v n).symm.trans ((unwound same).trans (unwind_operation o ys ν n))) (by simp)
  | _, _, _, .var v, .op (.inr (.mk i)) ys, _, ν, n, ⟨_, stands, _, _⟩, same =>
    absurd ((unwind_variable stands v n).symm.trans ((unwound same).trans (unwind_name i ys ν n))) (by simp)
  | _, _, _, .op (.inl o) xs, .var v', _, ν, n, ⟨_, stands, _, _⟩, same =>
    absurd ((unwind_operation o xs ν n).symm.trans ((unwound same).trans (unwind_variable stands v' n))) (by simp)
  | _, _, _, .op (.inl _) xs, .op (.inl _) _, sorts, _, _, levels, same => by
    subst sorts
    exact operation_injective (fun ys => values_injective apart xs ys levels) same
  | _, _, _, .op (.inl o) xs, .op (.inr (.mk i)) ys, _, ν, n, _, same =>
    absurd ((unwind_operation o xs ν n).symm.trans ((unwound same).trans (unwind_name i ys ν n))) (by simp)
  | _, _, _, .op (.inr (.mk i)) xs, .var v', _, ν, n, ⟨_, stands, _, _⟩, same =>
    absurd ((unwind_name i xs ν n).symm.trans ((unwound same).trans (unwind_variable stands v' n))) (by simp)
  | _, _, _, .op (.inr (.mk i)) xs, .op (.inl o) ys, _, ν, n, _, same =>
    absurd ((unwind_name i xs ν n).symm.trans ((unwound same).trans (unwind_operation o ys ν n))) (by simp)
  | _, _, _, .op (.inr (.mk _)) xs, .op (.inr (.mk _)) _, sorts, _, _, levels, same =>
    name_injective apart (fun ys => values_injective apart xs ys levels) sorts same

theorem values_injective (apart : ∀ i j, code i = code j → i = j) : ∀ {as : List (List Nat × Nat)} {Γ : List Nat}
    (xs ys : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e) as Γ)
    {ν : Valuation Γ} {n : Nat}, Levels ν n → SameArguments defs code xs ys ν n → xs = ys
  | _, _, .nil, .nil, _, _, _, _ => rfl
  | _, _, .cons (bs := bs) x xs, .cons y ys, _, _, levels, same => by
    obtain ⟨vs, new, first⟩ := same 0 _ rfl
    have head := value_injective apart x y rfl (levels.under bs new) first
    have tail := values_injective apart xs ys levels fun j a ha => same (j + 1) a ha
    exact congrArg₂ (Args.cons (bs := bs)) head tail
end
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
