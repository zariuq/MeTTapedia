module

public import Mettapedia.OSLF.Syntax.SchemeMatching
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualSubstitution

/-!
# Substitution and instances of schemes

A scheme has two kinds of variables: those that are bound around it, and its unknowns. Its instance has the variables
of the surroundings as well. This file has the three laws for them.

* A substitution for the variables of the surroundings acts on the values of the unknowns (`substitute_fill`).
* A substitution for the variables around a scheme acts on its instance in the same way (`fill_substitute`).
* An instance of an instance is one instance (`fill_fill`).

They hold for schemes that conform to a signature, where every unknown stands with the same number of arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

variable {P Q K N M : Type}

/-! ## Below binders -/

theorem underBinders_below {depth i : Nat} (σ : Nat → Term K) (below : i < depth) :
    underBinders depth σ i = .idx i := by
  rw [underBinders_eq, ite_eq_left below]

theorem underBinders_above {depth i : Nat} (σ : Nat → Term K) (above : depth ≤ i) :
    underBinders depth σ i = Term.lift 0 depth (σ (i - depth)) := by
  rw [underBinders_eq, ite_eq_right (Nat.not_lt.mpr above)]

theorem lift_nothing (t : Term K) : Term.lift 0 0 t = t := by
  rw [lift_zero_eq_renameMany, show (fun i : Nat => 0 + i) = id from funext Nat.zero_add, Term.renameMany_id]

theorem lift_lift (m n : Nat) (t : Term K) : Term.lift 0 m (Term.lift 0 n t) = Term.lift 0 (n + m) t := by
  simp only [lift_zero_eq_renameMany, Term.renameMany_comp]
  congr 1
  funext i
  omega

theorem lift_idx (m i : Nat) : Term.lift 0 m (.idx i : Term K) = .idx (i + m) := by
  rw [lift_zero_eq_renameMany, Term.renameMany_idx, Nat.add_comm]

theorem underBinders_underBinders (depth m : Nat) (σ : Nat → Term K) :
    underBinders m (underBinders depth σ) = underBinders (depth + m) σ := by
  funext i
  by_cases inner : i < m
  · rw [underBinders_below _ inner, underBinders_below _ (by omega)]
  · rw [underBinders_above _ (by omega)]
    by_cases middle : i - m < depth
    · rw [underBinders_below _ middle, underBinders_below _ (by omega), lift_idx]
      congr 1
      omega
    · rw [underBinders_above _ (by omega), underBinders_above _ (by omega), lift_lift]
      congr 2
      omega

/-- A substitution moves below binders. -/
theorem substitute_lift (depth : Nat) (σ : Nat → Term K) (t : Term K) :
    Term.substituteMany (underBinders depth σ) (Term.lift 0 depth t) = Term.lift 0 depth (Term.substituteMany σ t) := by
  simp only [lift_zero_eq_renameMany, Term.substituteMany_rename, Term.renameMany_substitute]
  congr 1
  funext i
  rw [underBinders_above _ (by omega), lift_zero_eq_renameMany]
  congr 2
  omega

/-! ## Fields -/

/-- How many variables each field binds. -/
def bound : Fields K → List Nat
  | .nil => []
  | .cons n _ rest => n :: bound rest

theorem length_children : ∀ fields : Fields K, (children fields).length = (bound fields).length
  | .nil => rfl
  | .cons _ _ rest => by rw [children, bound, List.length_cons, List.length_cons, length_children rest]

theorem bound_substitute (σ : Nat → Term K) : ∀ fields : Fields K, bound (substituteFields σ fields) = bound fields
  | .nil => rfl
  | .cons b t rest => by rw [substitute_fields_cons, bound, bound, bound_substitute σ rest]

theorem bound_fill (operation : P → K) (value : N → Term K) (depth : Nat) : ∀ fields : Fields (P ⊕ N),
    bound (fillFields operation value depth fields) = bound fields
  | .nil => rfl
  | .cons b t rest => by rw [fillFields, bound, bound, bound_fill operation value depth rest]

/-- Fields without binders are changed one by one. -/
theorem children_substitute (σ : Nat → Term K) : ∀ {n : Nat} {fields : Fields K},
    bound fields = List.replicate n 0 →
      children (substituteFields σ fields) = (children fields).map (Term.substituteMany σ)
  | _, .nil, _ => rfl
  | 0, .cons .., plain => nomatch plain
  | _ + 1, .cons b t rest, plain => by
      obtain ⟨rfl, others⟩ := List.cons.inj plain
      rw [substitute_fields_cons, children, children, List.map_cons, underBinders_zero, children_substitute σ others]

theorem children_fill (operation : P → K) (value : N → Term K) (depth : Nat) : ∀ {n : Nat} {fields : Fields (P ⊕ N)},
    bound fields = List.replicate n 0 →
      children (fillFields operation value depth fields) = (children fields).map (fill operation value depth)
  | _, .nil, _ => rfl
  | 0, .cons .., plain => nomatch plain
  | _ + 1, .cons b t rest, plain => by
      obtain ⟨rfl, others⟩ := List.cons.inj plain
      rw [fillFields, children, children, List.map_cons, children_fill operation value depth others]
      rfl

/-! ## What the variables of a value become -/

theorem supplied_below {depth i : Nat} {arguments : List (Term K)} (below : i < arguments.length) :
    supplied depth arguments i = arguments[i] := by
  rw [supplied, List.getElem?_eq_getElem below, Option.getD_some]

theorem supplied_above {depth i : Nat} {arguments : List (Term K)} (above : arguments.length ≤ i) :
    supplied depth arguments i = .idx (i - arguments.length + depth) := by
  rw [supplied, List.getElem?_eq_none above, Option.getD_none]

/-- The variables of a value after the arguments belong to the surroundings. -/
theorem substitute_supplied_lift (depth : Nat) (arguments : List (Term K)) (t : Term K) :
    Term.substituteMany (supplied depth arguments) (Term.lift 0 arguments.length t) = Term.lift 0 depth t := by
  rw [lift_zero_eq_renameMany, Term.substituteMany_rename, lift_zero_eq_renameMany, ← Term.substituteMany_renaming]
  congr 1
  funext i
  rw [supplied_above (by omega)]
  congr 1
  omega

/-- An unknown without arguments stands for its value. -/
theorem fill_unknown (operation : P → K) (value : N → Term K) (depth : Nat) (n : N) :
    fill operation value depth (.node (.inr n) .nil) = Term.lift 0 depth (value n) := by
  rw [fill, ← substitute_supplied_lift depth [] (value n), List.length_nil, lift_nothing]
  rfl

/-! ## Schemes that conform to a signature -/

/-- What the heads of a scheme bind: an operation as it is declared, and an unknown nothing in any of its arguments. -/
def bindings (operations : P → List Nat) (arity : N → Nat) : P ⊕ N → List Nat :=
  Sum.elim operations fun n => List.replicate (arity n) 0

section Conform
variable {operations : P → List Nat} {arity : N → Nat} {signature : K → List Nat}

theorem bound_of_conforms : ∀ {expected : List Nat} {fields : Fields K},
    Term.Fields.conforms signature expected fields = true → bound fields = expected
  | [], .nil, _ => rfl
  | _ :: expected, .cons _ _ rest, conform => by
      simp only [Term.Fields.conforms, Bool.and_eq_true, decide_eq_true_eq] at conform
      rw [bound, conform.1.1, bound_of_conforms conform.2]
  | [], .cons .., conform | _ :: _, .nil, conform => nomatch conform

theorem conforms_children : ∀ {expected : List Nat} {fields : Fields K},
    Term.Fields.conforms signature expected fields = true → ∀ t ∈ children fields, Term.conforms signature t = true
  | _, .nil, _, _, mem => nomatch mem
  | [], .cons .., known, _, _ => nomatch known
  | _ :: _, .cons _ t rest, known, u, mem => by
      simp only [Term.Fields.conforms, Bool.and_eq_true] at known
      rcases List.mem_cons.mp mem with rfl | mem
      · exact known.1.2
      · exact conforms_children known.2 u mem

theorem conforms_underBinders {σ : Nat → Term K} (conform : ∀ i, Term.conforms signature (σ i) = true) (depth i : Nat) :
    Term.conforms signature (underBinders depth σ i) = true := by
  by_cases below : i < depth
  · rw [underBinders_below _ below, Term.conforms_idx]
  · rw [underBinders_above _ (by omega), Term.conforms_lift, conform]

mutual
theorem conforms_substitute {σ : Nat → Term K} (conform : ∀ i, Term.conforms signature (σ i) = true) (t : Term K) :
    Term.conforms signature t = true → Term.conforms signature (Term.substituteMany σ t) = true := by
  match t with
  | .idx i => exact fun _ => by rw [Term.substituteMany_idx, conform]
  | .node head fields =>
      intro known
      rw [substitute_node, Term.conforms]
      exact conforms_substituteFields conform _ fields known

theorem conforms_substituteFields {σ : Nat → Term K} (conform : ∀ i, Term.conforms signature (σ i) = true)
    (expected : List Nat) (fields : Fields K) :
    Term.Fields.conforms signature expected fields = true →
      Term.Fields.conforms signature expected (substituteFields σ fields) = true := by
  match expected, fields with
  | [], .nil => exact fun known => known
  | [], .cons .. => exact fun known => nomatch known
  | _ :: _, .nil => exact fun known => nomatch known
  | b :: expected, .cons depth t rest =>
      intro known
      simp only [Term.Fields.conforms, Bool.and_eq_true] at known
      rw [substitute_fields_cons, Term.Fields.conforms, known.1.1,
        conforms_substitute (conforms_underBinders conform depth) t known.1.2,
        conforms_substituteFields conform expected rest known.2]
      rfl
end

theorem conforms_supplied {arguments : List (Term K)} (conform : ∀ t ∈ arguments, Term.conforms signature t = true)
    (depth i : Nat) : Term.conforms signature (supplied depth arguments i) = true := by
  unfold supplied
  cases found : arguments[i]? with
  | none => rfl
  | some t => exact conform t (List.mem_of_getElem? found)

mutual
/-- An instance conforms, if the values do. -/
theorem conforms_fill {operation : P → K} (same : ∀ p, signature (operation p) = operations p) {value : N → Term K}
    (conform : ∀ n, Term.conforms signature (value n) = true) (depth : Nat) (scheme : Term (P ⊕ N)) :
    Term.conforms (bindings operations arity) scheme = true →
      Term.conforms signature (fill operation value depth scheme) = true := by
  match scheme with
  | .idx i => exact fun _ => rfl
  | .node (.inl p) fields =>
      intro known
      rw [fill, Term.conforms, same]
      exact conforms_fillFields same conform depth _ fields known
  | .node (.inr n) fields =>
      intro known
      rw [fill]
      exact conforms_substitute (conforms_supplied (conforms_children
        (conforms_fillFields same conform depth _ fields known)) depth) _ (conform n)

theorem conforms_fillFields {operation : P → K} (same : ∀ p, signature (operation p) = operations p)
    {value : N → Term K} (conform : ∀ n, Term.conforms signature (value n) = true) (depth : Nat) (expected : List Nat)
    (fields : Fields (P ⊕ N)) : Term.Fields.conforms (bindings operations arity) expected fields = true →
      Term.Fields.conforms signature expected (fillFields operation value depth fields) = true := by
  match expected, fields with
  | [], .nil => exact fun known => known
  | [], .cons .. => exact fun known => nomatch known
  | _ :: _, .nil => exact fun known => nomatch known
  | b :: expected, .cons binders t rest =>
      intro known
      simp only [Term.Fields.conforms, Bool.and_eq_true] at known
      rw [fillFields, Term.Fields.conforms, known.1.1, conforms_fill same conform (depth + binders) t known.1.2,
        conforms_fillFields same conform depth expected rest known.2]
      rfl
end

/-! ## The surroundings -/

mutual
/-- **A substitution for the variables of the surroundings acts on the values of the unknowns.** -/
theorem substitute_fill (operation : P → K) (value : N → Term K) (σ : Nat → Term K) (depth : Nat)
    (scheme : Term (P ⊕ N)) (conform : Term.conforms (bindings operations arity) scheme = true)
    (closed : Term.supportedAt depth scheme = true) :
    Term.substituteMany (underBinders depth σ) (fill operation value depth scheme) =
      fill operation (fun n => Term.substituteMany (underBinders (arity n) σ) (value n)) depth scheme := by
  match scheme with
  | .idx i =>
      rw [fill, fill, Term.substituteMany_idx, underBinders_below _ (by simpa [Term.supportedAt] using closed)]
  | .node (.inl p) fields =>
      rw [fill, fill, substitute_node, substitute_fillFields operation value σ depth _ fields conform closed]
  | .node (.inr n) fields =>
      have plain : bound (fillFields operation value depth fields) = List.replicate (arity n) 0 :=
        (bound_fill operation value depth fields).trans (bound_of_conforms conform)
      have length : (children (fillFields operation value depth fields)).length = arity n := by
        rw [length_children, plain, List.length_replicate]
      rw [fill, fill, ← substitute_fillFields operation value σ depth _ fields conform closed,
        children_substitute _ plain, Term.substituteMany_comp, Term.substituteMany_comp]
      congr 1
      funext i
      by_cases below : i < arity n
      · rw [supplied_below (by omega), underBinders_below _ below, Term.substituteMany_idx,
          supplied_below (by rw [List.length_map]; omega), List.getElem_map]
      · have shifted := substitute_supplied_lift depth ((children (fillFields operation value depth fields)).map
          (Term.substituteMany (underBinders depth σ))) (σ (i - arity n))
        rw [List.length_map, length] at shifted
        rw [supplied_above (by omega), Term.substituteMany_idx, underBinders_above _ (by omega),
          underBinders_above _ (by omega), shifted, length]
        congr 2
        omega

theorem substitute_fillFields (operation : P → K) (value : N → Term K) (σ : Nat → Term K) (depth : Nat)
    (expected : List Nat) (fields : Fields (P ⊕ N))
    (conform : Term.Fields.conforms (bindings operations arity) expected fields = true)
    (closed : Term.Fields.supportedAt depth fields = true) :
    substituteFields (underBinders depth σ) (fillFields operation value depth fields) =
      fillFields operation (fun n => Term.substituteMany (underBinders (arity n) σ) (value n)) depth fields := by
  match expected, fields with
  | [], .nil => rfl
  | [], .cons .. => exact nomatch conform
  | _ :: _, .nil => exact nomatch conform
  | b :: expected, .cons binders t rest =>
      simp only [Term.Fields.conforms, Bool.and_eq_true] at conform
      simp only [Term.Fields.supportedAt, Bool.and_eq_true] at closed
      rw [fillFields, fillFields, substitute_fields_cons, underBinders_underBinders,
        substitute_fill operation value σ (depth + binders) t conform.1.2 closed.1,
        substitute_fillFields operation value σ depth expected rest conform.2 closed.2]
end

/-! ## The variables around a scheme -/

mutual
/-- **A substitution for the variables around a scheme acts on its instance in the same way.** The scheme stands below
`source` variables before, and below `target` variables afterwards. -/
theorem fill_substitute (operation : P → K) (value : N → Term K) (source target : Nat) {τ : Nat → Term (P ⊕ N)}
    {σ : Nat → Term K} (same : ∀ i b, fill operation value (target + b) (Term.lift 0 b (τ i)) = Term.lift 0 b (σ i))
    (outside : ∀ i, σ (source + i) = .idx (target + i)) (scheme : Term (P ⊕ N))
    (conform : Term.conforms (bindings operations arity) scheme = true) :
    fill operation value target (Term.substituteMany τ scheme) =
      Term.substituteMany σ (fill operation value source scheme) := by
  match scheme with
  | .idx i =>
      have here := same i 0
      rw [Nat.add_zero, lift_nothing, lift_nothing] at here
      rw [fill, Term.substituteMany_idx, Term.substituteMany_idx, here]
  | .node (.inl p) fields =>
      rw [substitute_node, fill, fill, substitute_node,
        fillFields_substitute operation value source target same outside _ fields conform]
  | .node (.inr n) fields =>
      have plain : bound (fillFields operation value source fields) = List.replicate (arity n) 0 :=
        (bound_fill operation value source fields).trans (bound_of_conforms conform)
      rw [substitute_node, fill, fill,
        fillFields_substitute operation value source target same outside _ fields conform,
        children_substitute _ plain, Term.substituteMany_comp]
      congr 1
      funext i
      by_cases below : i < (children (fillFields operation value source fields)).length
      · rw [supplied_below below, supplied_below (by rwa [List.length_map]), List.getElem_map]
      · rw [supplied_above (by rw [List.length_map]; omega), supplied_above (by omega), Term.substituteMany_idx,
          List.length_map, Nat.add_comm _ source, outside, Nat.add_comm]

theorem fillFields_substitute (operation : P → K) (value : N → Term K) (source target : Nat) {τ : Nat → Term (P ⊕ N)}
    {σ : Nat → Term K} (same : ∀ i b, fill operation value (target + b) (Term.lift 0 b (τ i)) = Term.lift 0 b (σ i))
    (outside : ∀ i, σ (source + i) = .idx (target + i)) (expected : List Nat) (fields : Fields (P ⊕ N))
    (conform : Term.Fields.conforms (bindings operations arity) expected fields = true) :
    fillFields operation value target (substituteFields τ fields) =
      substituteFields σ (fillFields operation value source fields) := by
  match expected, fields with
  | [], .nil => rfl
  | [], .cons .. => exact nomatch conform
  | _ :: _, .nil => exact nomatch conform
  | b :: expected, .cons binders t rest =>
      simp only [Term.Fields.conforms, Bool.and_eq_true] at conform
      rw [substitute_fields_cons, fillFields, fillFields, substitute_fields_cons,
        fill_substitute operation value (source + binders) (target + binders) (τ := underBinders binders τ)
          (σ := underBinders binders σ) (fun i b => ?_) (fun i => ?_) t conform.1.2,
        fillFields_substitute operation value source target same outside expected rest conform.2]
      · by_cases below : i < binders
        · rw [underBinders_below _ below, underBinders_below _ below, lift_idx, lift_idx, fill]
        · rw [underBinders_above _ (by omega), underBinders_above _ (by omega),
            lift_lift, lift_lift, Nat.add_assoc, same]
      · rw [underBinders_above _ (by omega), show source + binders + i - binders = source + i by omega,
          outside, lift_idx]
        congr 1
        omega
end

/-- The instance of a scheme moves below binders. -/
theorem fill_lift (operation : P → K) (value : N → Term K) (depth b : Nat) (scheme : Term (P ⊕ N))
    (conform : Term.conforms (bindings operations arity) scheme = true) :
    fill operation value (depth + b) (Term.lift 0 b scheme) = Term.lift 0 b (fill operation value depth scheme) := by
  rw [lift_zero_eq_renameMany, lift_zero_eq_renameMany, ← Term.substituteMany_renaming, ← Term.substituteMany_renaming]
  refine fill_substitute operation value depth (depth + b) (fun i c => ?_) (fun i => ?_) scheme conform
  · rw [lift_idx, lift_idx, fill]
  · congr 1
    omega

/-- The instance of an unknown's tree, when its arguments are schemes. -/
theorem fill_supplied (operation : P → K) (value : N → Term K) (around depth : Nat) {arguments : List (Term (P ⊕ N))}
    (conforms : ∀ t ∈ arguments, Term.conforms (bindings operations arity) t = true) (scheme : Term (P ⊕ N))
    (conform : Term.conforms (bindings operations arity) scheme = true) :
    fill operation value (around + depth) (Term.substituteMany (supplied depth arguments) scheme) =
      Term.substituteMany (supplied depth (arguments.map (fill operation value (around + depth))))
        (fill operation value (around + arguments.length) scheme) := by
  refine fill_substitute operation value (around + arguments.length) (around + depth) (fun i b => ?_) (fun i => ?_)
    scheme conform
  · by_cases below : i < arguments.length
    · rw [supplied_below below, supplied_below (by rwa [List.length_map]), List.getElem_map,
        fill_lift operation value _ b _ (conforms _ (List.getElem_mem below))]
    · rw [supplied_above (by omega), supplied_above (by rw [List.length_map]; omega), lift_idx, lift_idx, fill,
        List.length_map]
  · rw [supplied_above (by rw [List.length_map]; omega), List.length_map]
    congr 1
    omega

/-! ## Instances of instances -/

section Twice
variable {inner : P → List Nat} {uses : N → Nat} {outer : Q → List Nat} {holes : M → Nat}

mutual
/-- **An instance of an instance is one instance.** The values of the first step stand below `around` variables. -/
theorem fill_fill (first : P → Q) (second : Q → K) (schemes : N → Term (Q ⊕ M))
    (value : M → Term K) (around depth : Nat)
    (conforms : ∀ n, Term.conforms (bindings outer holes) (schemes n) = true)
    (operations : ∀ p, outer (first p) = inner p) (scheme : Term (P ⊕ N))
    (conform : Term.conforms (bindings inner uses) scheme = true) :
    fill second value (around + depth) (fill (Sum.inl ∘ first) schemes depth scheme) =
      fill (second ∘ first) (fun n => fill second value (around + uses n) (schemes n)) depth scheme := by
  match scheme with
  | .idx i => rfl
  | .node (.inl p) fields =>
      rw [fill, fill, Function.comp_apply, fill,
        fillFields_fill first second schemes value around depth conforms operations _ fields conform]
      rfl
  | .node (.inr n) fields =>
      have known := fillFields_fill first second schemes value around depth conforms operations _ fields conform
      have plain : bound (fillFields (Sum.inl ∘ first) schemes depth fields) = List.replicate (uses n) 0 :=
        (bound_fill _ schemes depth fields).trans (bound_of_conforms conform)
      have length : (children (fillFields (Sum.inl ∘ first) schemes depth fields)).length = uses n := by
        rw [length_children, plain, List.length_replicate]
      have made : ∀ t ∈ children (fillFields (Sum.inl ∘ first) schemes depth fields),
          Term.conforms (bindings outer holes) t = true :=
        conforms_children (conforms_fillFields (operations := inner) (arity := uses) (signature := bindings outer holes)
          (operation := Sum.inl ∘ first) operations conforms depth _ fields conform)
      rw [fill, fill, fill_supplied second value around depth made _ (conforms n), length,
        ← children_fill second value (around + depth) plain, known]

theorem fillFields_fill (first : P → Q) (second : Q → K) (schemes : N → Term (Q ⊕ M)) (value : M → Term K)
    (around depth : Nat) (conforms : ∀ n, Term.conforms (bindings outer holes) (schemes n) = true)
    (operations : ∀ p, outer (first p) = inner p) (expected : List Nat) (fields : Fields (P ⊕ N))
    (conform : Term.Fields.conforms (bindings inner uses) expected fields = true) :
    fillFields second value (around + depth) (fillFields (Sum.inl ∘ first) schemes depth fields) =
      fillFields (second ∘ first) (fun n => fill second value (around + uses n) (schemes n)) depth fields := by
  match expected, fields with
  | [], .nil => rfl
  | [], .cons .. => exact nomatch conform
  | _ :: _, .nil => exact nomatch conform
  | b :: expected, .cons binders t rest =>
      simp only [Term.Fields.conforms, Bool.and_eq_true] at conform
      rw [fillFields, fillFields, fillFields, Nat.add_assoc,
        fill_fill first second schemes value around (depth + binders) conforms operations t conform.1.2,
        fillFields_fill first second schemes value around depth conforms operations expected rest conform.2]
end

end Twice

end Conform

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
