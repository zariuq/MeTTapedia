module

public import Mettapedia.GSLT.LanguageDef.SignatureIndexedABTHeadMap

/-!
# Instances of schemes over binding trees

A scheme is a binding tree whose heads are operations or unknowns. An instance supplies an operation for
each operation of the scheme and a tree for each unknown. The arguments of an unknown replace the first
variables of its tree; the other variables belong to the surroundings of the scheme.

An instance depends only on what is supplied for the heads that occur in the scheme (`fill_congr`).
Conversely it determines some of them (`fill_determines`): every operation outside the arguments of an
unknown, and every unknown that stands at distinct variables of the binders above it. An unknown at
other arguments is not determined: `f a` is the same tree for `f := λ x. x` and `f := λ x. a`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

variable {P K N : Type}

/-! ## Instances -/

/-- The trees in a list of fields, without the binders declared for them. -/
def children : Fields K → List (Term K)
  | .nil => []
  | .cons _ tree rest => tree :: children rest

/-- What the variables of an unknown's tree become below `depth` binders: the first ones the arguments,
the others the variables of the surroundings. -/
def supplied (depth : Nat) (arguments : List (Term K)) (i : Nat) : Term K :=
  arguments[i]?.getD (.idx (i - arguments.length + depth))

mutual
/-- The instance of a scheme below `depth` binders. -/
def fill (operation : P → K) (value : N → Term K) (depth : Nat) : Term (P ⊕ N) → Term K
  | .idx i => .idx i
  | .node (.inl p) fields => .node (operation p) (fillFields operation value depth fields)
  | .node (.inr n) fields =>
      Term.substituteMany (supplied depth (children (fillFields operation value depth fields))) (value n)

/-- The instances of the fields of a scheme. -/
def fillFields (operation : P → K) (value : N → Term K) (depth : Nat) : Fields (P ⊕ N) → Fields K
  | .nil => .nil
  | .cons binders tree rest =>
      .cons binders (fill operation value (depth + binders) tree) (fillFields operation value depth rest)
end

/-! ## What an instance depends on -/

mutual
/-- The heads that occur in a scheme. -/
def heads : Term (P ⊕ N) → List (P ⊕ N)
  | .idx _ => []
  | .node head fields => head :: headsFields fields

def headsFields : Fields (P ⊕ N) → List (P ⊕ N)
  | .nil => []
  | .cons _ tree rest => heads tree ++ headsFields rest
end

/-- Two choices supply the same for the heads in a list. -/
structure Agree (operation operation' : P → K) (value value' : N → Term K) (known : List (P ⊕ N)) : Prop where
  operations : ∀ p, .inl p ∈ known → operation p = operation' p
  values : ∀ n, .inr n ∈ known → value n = value' n

namespace Agree
variable {operation operation' : P → K} {value value' : N → Term K} {known known' : List (P ⊕ N)}

theorem mono (agree : Agree operation operation' value value' known) (sub : ∀ h ∈ known', h ∈ known) :
    Agree operation operation' value value' known' :=
  ⟨fun p mem => agree.operations p (sub _ mem), fun n mem => agree.values n (sub _ mem)⟩

theorem append (first : Agree operation operation' value value' known)
    (second : Agree operation operation' value value' known') :
    Agree operation operation' value value' (known ++ known') :=
  ⟨fun p mem => (List.mem_append.mp mem).elim (first.operations p) (second.operations p),
    fun n mem => (List.mem_append.mp mem).elim (first.values n) (second.values n)⟩

theorem nil : Agree operation operation' value value' ([] : List (P ⊕ N)) :=
  ⟨fun _ mem => (List.not_mem_nil mem).elim, fun _ mem => (List.not_mem_nil mem).elim⟩

end Agree

mutual
/-- **An instance depends only on the heads that occur in the scheme.** -/
theorem fill_congr {operation operation' : P → K} {value value' : N → Term K} (depth : Nat)
    (scheme : Term (P ⊕ N)) (agree : Agree operation operation' value value' (heads scheme)) :
    fill operation value depth scheme = fill operation' value' depth scheme := by
  match scheme with
  | .idx i => rfl
  | .node (.inl p) fields =>
      have rest := fillFields_congr depth fields
        (agree.mono fun h mem => by simp only [heads, List.mem_cons, mem, or_true])
      simp only [fill, rest, agree.operations p (by simp [heads])]
  | .node (.inr n) fields =>
      have rest := fillFields_congr depth fields
        (agree.mono fun h mem => by simp only [heads, List.mem_cons, mem, or_true])
      simp only [fill, rest, agree.values n (by simp [heads])]

theorem fillFields_congr {operation operation' : P → K} {value value' : N → Term K} (depth : Nat)
    (fields : Fields (P ⊕ N)) (agree : Agree operation operation' value value' (headsFields fields)) :
    fillFields operation value depth fields = fillFields operation' value' depth fields := by
  match fields with
  | .nil => rfl
  | .cons binders tree rest =>
      simp only [fillFields,
        fill_congr (depth + binders) tree
          (agree.mono fun h mem => by simp only [headsFields, List.mem_append, mem, true_or]),
        fillFields_congr depth rest
          (agree.mono fun h mem => by simp only [headsFields, List.mem_append, mem, or_true])]
end

/-! ## What an instance determines -/

/-- The variables that a list of fields consists of, when there is nothing else in it. -/
def variables? : Fields (P ⊕ N) → Option (List Nat)
  | .nil => some []
  | .cons 0 (.idx i) rest => (variables? rest).map (i :: ·)
  | _ => none

/-- The arguments of an unknown are distinct variables bound within the scheme. -/
def distinct (depth : Nat) (fields : Fields (P ⊕ N)) : Bool :=
  match variables? fields with
  | some is => is.all (· < depth) && decide is.Nodup
  | none => false

mutual
/-- The heads that an instance determines: the operations outside the arguments of an unknown, and the
unknowns whose arguments are distinct bound variables. -/
def rigid (depth : Nat) : Term (P ⊕ N) → List (P ⊕ N)
  | .idx _ => []
  | .node (.inl p) fields => .inl p :: rigidFields depth fields
  | .node (.inr n) fields => if distinct depth fields then [.inr n] else []

def rigidFields (depth : Nat) : Fields (P ⊕ N) → List (P ⊕ N)
  | .nil => []
  | .cons binders tree rest => rigid (depth + binders) tree ++ rigidFields depth rest
end

theorem children_variables (operation : P → K) (value : N → Term K) (depth : Nat) :
    ∀ (fields : Fields (P ⊕ N)) (is : List Nat), variables? fields = some is →
      children (fillFields operation value depth fields) = is.map Term.idx
  | .nil, is, found => by
      obtain rfl := Option.some.inj found
      rfl
  | .cons 0 (.idx i) rest, is, found => by
      simp only [variables?, Option.map_eq_some_iff] at found
      obtain ⟨js, tail, rfl⟩ := found
      simp only [fillFields, fill, children, List.map_cons,
        children_variables operation value depth rest js tail]
  | .cons 0 (.node _ _) _, _, found => by simp [variables?] at found
  | .cons (_ + 1) _ _, _, found => by simp [variables?] at found

/-- Where the variables of an unknown's tree go, when its arguments are variables. -/
def position (depth : Nat) (is : List Nat) (i : Nat) : Nat := is[i]?.getD (i - is.length + depth)

theorem supplied_variables (depth : Nat) (is : List Nat) :
    supplied depth (is.map (Term.idx (Head := K))) = fun i => .idx (position depth is i) := by
  funext i
  simp only [supplied, position, List.getElem?_map, List.length_map]
  cases is[i]? <;> rfl

theorem position_injective {depth : Nat} {is : List Nat} (below : ∀ i ∈ is, i < depth)
    (nodup : is.Nodup) : Function.Injective (position depth is) := by
  intro i j same
  simp only [position] at same
  by_cases hi : i < is.length <;> by_cases hj : j < is.length
  · simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] at same
    exact (List.Nodup.getElem_inj_iff nodup).mp same
  · simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_none (Nat.le_of_not_lt hj),
      Option.getD_some, Option.getD_none] at same
    have := below _ (List.getElem_mem hi)
    omega
  · simp only [List.getElem?_eq_getElem hj, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      Option.getD_some, Option.getD_none] at same
    have := below _ (List.getElem_mem hj)
    omega
  · simp only [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_eq_none (Nat.le_of_not_lt hj),
      Option.getD_none] at same
    omega

/-- An unknown at distinct bound variables is determined by its instance. -/
theorem value_determined {operation operation' : P → K} {value value' : N → Term K} {depth : Nat}
    {fields : Fields (P ⊕ N)} (pattern : distinct depth fields = true) {t t' : Term K}
    (same : Term.substituteMany (supplied depth (children (fillFields operation value depth fields))) t =
      Term.substituteMany (supplied depth (children (fillFields operation' value' depth fields))) t') :
    t = t' := by
  unfold distinct at pattern
  split at pattern
  · rename_i is found
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at pattern
    rw [children_variables operation value depth fields is found,
      children_variables operation' value' depth fields is found, supplied_variables,
      Term.substituteMany_renaming, Term.substituteMany_renaming] at same
    have inverse := Function.leftInverse_invFun (position_injective pattern.1 pattern.2)
    exact (Term.renameMany_leftInverse _ _ inverse).injective same
  · contradiction

mutual
/-- **An instance determines the rigid heads of its scheme.** -/
theorem fill_determines {operation operation' : P → K} {value value' : N → Term K} (depth : Nat)
    (scheme : Term (P ⊕ N))
    (same : fill operation value depth scheme = fill operation' value' depth scheme) :
    Agree operation operation' value value' (rigid depth scheme) := by
  match scheme with
  | .idx i => exact .nil
  | .node (.inl p) fields =>
      simp only [fill, Term.node.injEq] at same
      have rest := fillFields_determines depth fields same.2
      refine ⟨fun q mem => ?_, fun n mem => ?_⟩
      · simp only [rigid, List.mem_cons, Sum.inl.injEq] at mem
        rcases mem with rfl | mem
        · exact same.1
        · exact rest.operations q mem
      · simp only [rigid, List.mem_cons, reduceCtorEq, false_or] at mem
        exact rest.values n mem
  | .node (.inr n) fields =>
      by_cases pattern : distinct depth fields = true
      · refine ⟨fun q mem => ?_, fun m mem => ?_⟩
        · simp [rigid, pattern] at mem
        · simp only [rigid, pattern, ↓reduceIte, List.mem_singleton, Sum.inr.injEq] at mem
          subst mem
          simp only [fill] at same
          exact value_determined pattern same
      · simp only [rigid, pattern]
        exact .nil

theorem fillFields_determines {operation operation' : P → K} {value value' : N → Term K} (depth : Nat)
    (fields : Fields (P ⊕ N))
    (same : fillFields operation value depth fields = fillFields operation' value' depth fields) :
    Agree operation operation' value value' (rigidFields depth fields) := by
  match fields with
  | .nil => exact .nil
  | .cons binders tree rest =>
      simp only [fillFields, Fields.cons.injEq, true_and] at same
      exact (fill_determines (depth + binders) tree same.1).append
        (fillFields_determines depth rest same.2)
end

/-! ## A change of heads before an instance -/

mutual
theorem fill_mapHeads {P' : Type} (change : P' → P) (operation : P → K) (value : N → Term K)
    (depth : Nat) (scheme : Term (P' ⊕ N)) :
    fill operation value depth (mapHeads (Sum.map change id) scheme) =
      fill (operation ∘ change) value depth scheme := by
  match scheme with
  | .idx i => rfl
  | .node (.inl p) fields =>
      simp only [mapHeads, Sum.map_inl, fill, fillFields_mapHeads change operation value depth fields,
        Function.comp_apply]
  | .node (.inr n) fields =>
      simp only [mapHeads, Sum.map_inr, id_eq, fill,
        fillFields_mapHeads change operation value depth fields]

theorem fillFields_mapHeads {P' : Type} (change : P' → P) (operation : P → K) (value : N → Term K)
    (depth : Nat) (fields : Fields (P' ⊕ N)) :
    fillFields operation value depth (mapFieldHeads (Sum.map change id) fields) =
      fillFields (operation ∘ change) value depth fields := by
  match fields with
  | .nil => rfl
  | .cons binders tree rest =>
      simp only [mapFieldHeads, fillFields, fill_mapHeads change operation value (depth + binders) tree,
        fillFields_mapHeads change operation value depth rest]
end

/-! ## Examples -/

namespace Examples

/-- `f x` below one binder, for an unknown `f`. -/
def atVariable : Term (Unit ⊕ Bool) := .node (.inl ()) (.cons 1 (.node (.inr true) (.cons 0 (.idx 0) .nil)) .nil)

/-- `f a` for two unknowns. -/
def atTerm : Term (Unit ⊕ Bool) := .node (.inr true) (.cons 0 (.node (.inr false) .nil) .nil)

/-- Applied to the variable of a binder, `f` is determined. -/
theorem atVariable_rigid : rigid 0 atVariable = [.inl (), .inr true] := by decide +kernel

/-- Applied to another unknown, it is not, and neither is the other. -/
theorem atTerm_rigid : rigid 0 atTerm = ([] : List (Unit ⊕ Bool)) := by decide +kernel

/-- Two choices of `f` with the same instance of `f a`: the identity, and the constant function `a`. -/
theorem atTerm_not_determined (a : Term Unit) (closed : Term.supportedAt 0 a = true) :
    fill (id : Unit → Unit) (fun b => bif b then .idx 0 else a) 0 atTerm =
      fill (id : Unit → Unit) (fun b => bif b then Term.renameMany (· + 1) a else a) 0 atTerm := by
  have fixed (σ : Nat → Term Unit) : Term.substituteMany σ a = a := by
    conv_rhs => rw [← Term.substituteMany_ids a]
    exact Term.substituteMany_congr_scoped (depth := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) a closed
  simp only [atTerm, fill, fillFields, Bool.cond_true, Bool.cond_false, Term.substituteMany_idx, children,
    Term.substituteMany_rename, fixed]
  rfl

end Examples

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

#print axioms Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme.fill_congr
#print axioms Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme.fill_determines
