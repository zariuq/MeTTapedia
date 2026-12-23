module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Injectivity
public import Mettapedia.Languages.MM0.GSLTCompleteness

/-!
# Renaming of bound variables is equality of values

`AlphaEqUnder` relates two expressions that differ in the names of bound variables; it is defined on the
expressions of MM0, by pairs of names. For expressions without defined terms:

* `alpha_eval`: such expressions have the same value;
* `alpha_of_eval`: typed expressions with the same value are related, if the regular variables stand for
  different names.

The relation is right for expressions without defined terms only. An application of a defined term that gives
one variable at two bound places is unfolded by MM0 with that variable at both places, and which of the two
binds an occurrence depends on the body of the definition, not on the order of the places.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Kernel.Preterm (applyArgs HasType FitsBinder SymbolsWithin symbolsWithin_applyArgs)
open Mettapedia.Languages.MM0.GSLTPresentation
  (boundPositions regularPositions boundDeps mem_boundPositions_iff mem_regularPositions_iff mem_boundDeps_iff
    boundPositions_nodup regularPositions_nodup)
open Mettapedia.Languages.MM0.GSLTCompleteness
  (AlphaEqUnder AlphaEq lookupPair extractBoundPairs extractBoundPairs_of_boundSlots)

/-- No defined term occurs in the expression. -/
abbrev DefinitionFree (defs : List (Nat × Definition.Body)) (e : Preterm) : Prop :=
  SymbolsWithin (fun f => defs.lookup f = none) e

/-- A typed expression is a variable or a declared term with all its arguments. -/
theorem typed_shape {signature : TermSignature} {ctx : Context} {e : Preterm} {s : Nat}
    (typed : HasType signature ctx e [] s) :
    (∃ x b, e = .var x ∧ ctx[x]? = some b ∧ b.sort = s) ∨
      ∃ f d as, e = applyArgs (.term f) as ∧ signature f = some d ∧ d.resultSort = s ∧
        List.Forall₂ (FitsBinder signature ctx) as d.arguments :=
  typed_induction (motive := fun e s => (∃ x b, e = .var x ∧ ctx[x]? = some b ∧ b.sort = s) ∨
      ∃ f d as, e = applyArgs (.term f) as ∧ signature f = some d ∧ d.resultSort = s ∧
        List.Forall₂ (FitsBinder signature ctx) as d.arguments)
    (fun x b known => .inl ⟨x, b, rfl, known, rfl⟩)
    (fun f d as known fits _ => .inr ⟨f, d, as, rfl, known, rfl, fits⟩) typed

/-! ## Renamed expressions have the same value -/

section
variable {T : Theory} {ctx : Context} {κ : Nat → Closure}

/-- Paired names stand for the same. -/
def Paired (ρ : List (Nat × Nat)) (L L' : Stack) : Prop := ∀ i j, lookupPair ρ i j → lookup i L = lookup j L'

/-- The names of `args` and `args'` at the places `ks`. -/
abbrev NamesAt (args args' : List Preterm) (ks : List Nat) (pairs : List (Nat × Nat)) : Prop :=
  List.Forall₂ (fun k p => args[k]? = some (Preterm.var p.1) ∧ args'[k]? = some (Preterm.var p.2)) ks pairs

theorem namesOf_var {as : List Preterm} {u y : Nat} (h : as[u]? = some (.var y)) : namesOf as u = some y := by
  simp [namesOf, h, nameOf]

theorem Paired.enter {ρ : List (Nat × Nat)} {L L' : Stack} (paired : Paired ρ L L') {args args' : List Preterm}
    {ks : List Nat} {pairs : List (Nat × Nat)} (names : NamesAt args args' ks pairs) (vs : Nat → Value) :
    Paired (pairs ++ ρ) (enter (namesOf args) (stackOf ks vs) ++ L)
      (enter (namesOf args') (stackOf ks vs) ++ L') := by
  induction names generalizing vs with
  | nil => exact paired
  | @cons k p ks pairs here _ ih =>
    intro i j related
    rw [stackOf, enter_cons, enter_cons, namesOf_var here.1, namesOf_var here.2]
    simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append, lookup_cons]
    rcases related with ⟨rfl, rfl⟩ | ⟨ne, ne', related⟩
    · simp
    · rw [ite_eq_right ne, ite_eq_right ne']
      exact ih _ i j related

theorem boundDeps_bound {arguments : Context} {deps : Finset Nat} {k : Nat} (h : k ∈ boundDeps arguments deps) :
    ∃ s, arguments[k]? = some (.bound s) := ((mem_boundDeps_iff _ _ _).mp h).1

/-- **Expressions that differ in the names of bound variables have the same value.** -/
theorem alpha_eval (faithful : Faithful ctx κ) {ρ : List (Nat × Nat)} {e e' : Preterm}
    (alpha : AlphaEqUnder T ctx ρ e e') : DefinitionFree T.definitions e → DefinitionFree T.definitions e' →
      ∀ {L L' : Stack}, Paired ρ L L' →
        eval (symbolValue T.termSignature T.definitions) κ e [] L =
          eval (symbolValue T.termSignature T.definitions) κ e' [] L' := by
  induction alpha with
  | bvar hi hj related =>
    intro _ _ L L' paired
    simp only [eval, faithful.bound hi, faithful.bound hj]
    exact paired _ _ related
  | rvar hi related =>
    intro _ _ L L' paired
    exact faithful.regular hi fun y hy => paired y y (related y hy)
  | @term ρ f d as as' known len len' bound _ ih =>
    intro free free' L L' paired
    obtain ⟨none, each⟩ := (symbolsWithin_applyArgs _ _ _).mp free
    obtain ⟨_, each'⟩ := (symbolsWithin_applyArgs _ _ _).mp free'
    rw [eval_spine, eval_spine, symbolValue_primitive none, symbolValue_primitive none, argumentsOf_eq known]
    funext n
    refine congrArg (fun l => List.foldl Nameless.app (.symbol f) l) (List.map_congr_left fun u regular => ?_)
    obtain ⟨s, deps, regular⟩ := (mem_regularPositions_iff _ _).mp regular
    have inside := (List.getElem?_eq_some_iff.mp regular).1
    obtain ⟨pairs, extracted, names⟩ := extractBoundPairs_of_boundSlots (td := d) (args₁ := as) (args₂ := as')
      (fun p s h => by
        obtain ⟨x, x', hx, hx', _⟩ := bound p s h
        exact ⟨x, x', hx, hx'⟩) (ks := boundDeps d.arguments deps) fun k hk => boundDeps_bound hk
    have at_u : as[u]? = some (as[u]'(len.symm ▸ inside)) := List.getElem?_eq_getElem _
    have at_u' : as'[u]? = some (as'[u]'(len'.symm ▸ inside)) := List.getElem?_eq_getElem _
    refine congrArg (abstractions _) (congrFun ?_ _)
    rw [closures_at at_u, closures_at at_u', opened_eq, needs_regular regular]
    exact ih u s deps _ _ pairs regular at_u at_u' extracted (each _ (List.getElem_mem _))
      (each' _ (List.getElem_mem _)) (paired.enter names _)
end

/-! ## Typed expressions with the same value are renamed -/

/-- The stacks of two expressions below the binders `ρ`, which stand at the places `ls`. -/
def leftStack (ρ : List (Nat × Nat)) (ls : List Nat) : Stack := (ρ.zip ls).map fun p => (p.1.1, level p.2)
/-- The stack of the second expression. -/
def rightStack (ρ : List (Nat × Nat)) (ls : List Nat) : Stack := (ρ.zip ls).map fun p => (p.1.2, level p.2)

theorem lookup_among {l : Stack} {ls : List Nat} (values : ∀ p ∈ l, ∃ k ∈ ls, p.2 = level k) (x : Nat) :
    (∃ k ∈ ls, lookup x l = level k) ∨ lookup x l = fun _ => .name x := by
  induction l with
  | nil => exact .inr rfl
  | cons p l ih =>
    rw [lookup_cons]
    by_cases same : x = p.1
    · rw [ite_eq_left same]
      exact .inl (values p (List.mem_cons_self ..))
    · rw [ite_eq_right same]
      exact ih fun q hq => values q (List.mem_cons_of_mem _ hq)

theorem leftStack_among (ρ : List (Nat × Nat)) (ls : List Nat) : ∀ p ∈ leftStack ρ ls, ∃ k ∈ ls, p.2 = level k := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨q.2, (List.of_mem_zip hq).2, rfl⟩

theorem rightStack_among (ρ : List (Nat × Nat)) (ls : List Nat) :
    ∀ p ∈ rightStack ρ ls, ∃ k ∈ ls, p.2 = level k := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨q.2, (List.of_mem_zip hq).2, rfl⟩

theorem level_ne {n k l : Nat} (hk : k < n) (hl : l < n) (ne : k ≠ l) : level k n ≠ level l n := by
  simp only [level, ne_eq, Nameless.index.injEq]
  omega

/-- Variables that stand for the same are paired. -/
theorem paired_of_lookup {n : Nat} : ∀ {ρ : List (Nat × Nat)} {ls : List Nat}, ρ.length = ls.length → ls.Nodup →
    (∀ l ∈ ls, l < n) → ∀ {i j : Nat}, lookup i (leftStack ρ ls) n = lookup j (rightStack ρ ls) n → lookupPair ρ i j
  | [], [], _, _, _, i, j, same => by
    simpa [leftStack, rightStack, lookup, lookupPair] using same
  | (x, y) :: ρ, l :: ls, len, nodup, below, i, j, same => by
    rw [List.nodup_cons] at nodup
    have rest : ∀ k ∈ ls, k < n := fun k hk => below k (List.mem_cons_of_mem _ hk)
    have hl : l < n := below l (List.mem_cons_self ..)
    simp only [leftStack, rightStack, List.zip_cons_cons, List.map_cons, lookup_cons] at same
    by_cases hi : i = x
    · by_cases hj : j = y
      · exact .inl ⟨hi, hj⟩
      · rw [ite_eq_left hi, ite_eq_right hj] at same
        rcases lookup_among (rightStack_among ρ ls) j with ⟨k, hk, eq⟩ | eq
        · rw [rightStack] at eq
          rw [eq] at same
          exact absurd same (level_ne hl (rest k hk) fun h => nodup.1 (h ▸ hk))
        · rw [rightStack] at eq
          rw [eq] at same
          simp [level] at same
    · by_cases hj : j = y
      · rw [ite_eq_right hi, ite_eq_left hj] at same
        rcases lookup_among (leftStack_among ρ ls) i with ⟨k, hk, eq⟩ | eq
        · rw [leftStack] at eq
          rw [eq] at same
          exact absurd same (level_ne (rest k hk) hl fun h => nodup.1 (h ▸ hk))
        · rw [leftStack] at eq
          rw [eq] at same
          simp [level] at same
      · rw [ite_eq_right hi, ite_eq_right hj] at same
        exact .inr ⟨hi, hj, paired_of_lookup (by simpa using len) nodup.2 rest same⟩

theorem enter_new {as as' : List Preterm} {ks : List Nat} {pairs : List (Nat × Nat)}
    (names : NamesAt as as' ks pairs) (ρ : List (Nat × Nat)) (ls : List Nat) (n : Nat) :
    enter (namesOf as) (stackOf ks fun j => level (n + j)) ++ leftStack ρ ls =
        leftStack (pairs ++ ρ) (List.range' n ks.length ++ ls) ∧
      enter (namesOf as') (stackOf ks fun j => level (n + j)) ++ rightStack ρ ls =
        rightStack (pairs ++ ρ) (List.range' n ks.length ++ ls) := by
  induction names generalizing n with
  | nil => exact ⟨rfl, rfl⟩
  | @cons k p ks pairs here _ ih =>
    have shift : (stackOf ks fun j => level (n + (j + 1))) = stackOf ks fun j => level (n + 1 + j) :=
      stackOf_congr fun j _ => congrArg level (by omega)
    obtain ⟨left, right⟩ := ih (n + 1)
    constructor
    · rw [stackOf, enter_cons, namesOf_var here.1, shift, List.append_assoc, left]
      simp [leftStack, List.range'_succ]
    · rw [stackOf, enter_cons, namesOf_var here.2, shift, List.append_assoc, right]
      simp [rightStack, List.range'_succ]

section
variable {T : Theory} {ctx : Context} {us : List Nat}

/-- The regular variables `us` of a context as different names. -/
abbrev plainReading (ctx : Context) (us : List Nat) : Nat → Closure :=
  reading ctx us (distinctNames fun i : Fin us.length => us[i.val])

theorem head_regular {x s : Nat} {deps : Finset Nat} (known : ctx[x]? = some (.regular s deps)) (hu : x ∈ us)
    (L : Stack) (n : Nat) : unwind (plainReading ctx us x L n) [] =
      (.name x, (boundDeps ctx deps).map fun y => lookup y L n) := by
  rw [plainReading, reading_regular _ hu ((mem_regularPositions_iff _ _).mpr ⟨s, deps, known⟩),
    scopeOf_regular known, distinctNames, unwind_foldl]
  simp only [unwind, List.getElem_idxOf, List.append_nil, List.map_map, Function.comp_def]

theorem head_bound {l : Stack} {ls : List Nat} (among : ∀ p ∈ l, ∃ k ∈ ls, p.2 = level k) (x n : Nat) :
    (∃ i, unwind (lookup x l n) [] = (.index i, [])) ∨ unwind (lookup x l n) [] = (.name x, []) := by
  rcases lookup_among among x with ⟨k, _, eq⟩ | eq
  · exact .inl ⟨n - (k + 1), by rw [eq]; rfl⟩
  · exact .inr (by rw [eq]; rfl)

theorem head_term {f : Nat} {d : TermDecl} (none : T.definitions.lookup f = none)
    (known : T.termSignature f = some d) (κ : Nat → Closure) (as : List Preterm) (L : Stack) (n : Nat) :
    unwind (eval (symbolValue T.termSignature T.definitions) κ (applyArgs (.term f) as) [] L n) [] =
      (.symbol f, (regularPositions d.arguments).map
        (argumentValue d.arguments (closures (symbolValue T.termSignature T.definitions) κ as L) n)) := by
  rw [eval_spine, symbolValue_primitive none, argumentsOf_eq known, primitive, unwind_foldl]
  simp [unwind]

/-- **Typed expressions with the same value differ in the names of bound variables only.** -/
theorem alpha_of_eval (covered : ∀ x ∈ regularPositions ctx, x ∈ us) {e : Preterm} {s : Nat}
    (typed : HasType T.termSignature ctx e [] s) (free : DefinitionFree T.definitions e) {e' : Preterm}
    (typed' : HasType T.termSignature ctx e' [] s) (free' : DefinitionFree T.definitions e')
    {ρ : List (Nat × Nat)} {ls : List Nat} {n : Nat} (len : ρ.length = ls.length) (nodup : ls.Nodup)
    (below : ∀ l ∈ ls, l < n)
    (same : eval (symbolValue T.termSignature T.definitions) (plainReading ctx us) e [] (leftStack ρ ls) n =
      eval (symbolValue T.termSignature T.definitions) (plainReading ctx us) e' [] (rightStack ρ ls) n) :
    AlphaEqUnder T ctx ρ e e' := by
  refine typed_induction (motive := fun e s => ∀ (e' : Preterm) (ρ : List (Nat × Nat)) (ls : List Nat) (n : Nat),
    DefinitionFree T.definitions e → HasType T.termSignature ctx e' [] s → DefinitionFree T.definitions e' →
      ρ.length = ls.length → ls.Nodup → (∀ l ∈ ls, l < n) →
      eval (symbolValue T.termSignature T.definitions) (plainReading ctx us) e [] (leftStack ρ ls) n =
        eval (symbolValue T.termSignature T.definitions) (plainReading ctx us) e' [] (rightStack ρ ls) n →
      AlphaEqUnder T ctx ρ e e') ?_ ?_ typed e' ρ ls n free typed' free' len nodup below same
  · intro x b known e' ρ ls n _ typed' free' len nodup below same
    have heads := unwound same
    have regular_in : ∀ {x s deps}, ctx[x]? = some (.regular s deps) → x ∈ us := fun h =>
      covered _ ((mem_regularPositions_iff _ _).mpr ⟨_, _, h⟩)
    rcases typed_shape typed' with ⟨y, b', rfl, known', sorts⟩ | ⟨f, d, as, rfl, known', _, _⟩
    · cases b with
      | bound s =>
        have here := head_bound (leftStack_among ρ ls) x n
        simp only [eval] at heads same
        rw [plainReading, reading_bound known] at heads same
        cases b' with
        | bound s' =>
          rw [reading_bound known'] at same
          obtain rfl : s' = s := sorts
          exact .bvar known known' (paired_of_lookup len nodup below same)
        | regular s' deps =>
          rw [head_regular known' (regular_in known')] at heads
          rcases here with ⟨i, here⟩ | here <;> rw [here] at heads
          · simp at heads
          · simp only [Prod.mk.injEq, Nameless.name.injEq] at heads
            simp [heads.1, known'] at known
      | regular s deps =>
        simp only [eval] at heads same
        rw [head_regular known (regular_in known)] at heads
        cases b' with
        | bound s' =>
          have there := head_bound (rightStack_among ρ ls) y n
          rw [plainReading, reading_bound known'] at heads
          rcases there with ⟨i, there⟩ | there <;> rw [there] at heads
          · simp at heads
          · simp only [Prod.mk.injEq, Nameless.name.injEq] at heads
            simp [heads.1, known'] at known
        | regular s' deps' =>
          rw [head_regular known' (regular_in known')] at heads
          simp only [Prod.mk.injEq, Nameless.name.injEq] at heads
          obtain ⟨rfl, lists⟩ := heads
          rw [known] at known'
          obtain ⟨rfl, rfl⟩ := by simpa using known'
          exact .rvar known fun d hd => paired_of_lookup len nodup below (List.map_inj_left.mp lists d hd)
    · exfalso
      rw [head_term ((symbolsWithin_applyArgs _ _ _).mp free').1 known'] at heads
      simp only [eval] at heads
      cases b with
      | bound s =>
        rw [plainReading, reading_bound known] at heads
        rcases head_bound (leftStack_among ρ ls) x n with ⟨i, here⟩ | here <;> rw [here] at heads <;> simp at heads
      | regular s deps =>
        rw [head_regular known (regular_in known)] at heads
        simp at heads
  · intro f d as known fits ih e' ρ ls n free typed' free' len nodup below same
    obtain ⟨none, each⟩ := (symbolsWithin_applyArgs _ _ _).mp free
    have heads := unwound same
    rw [head_term none known] at heads
    rcases typed_shape typed' with ⟨y, b', rfl, known', sorts⟩ | ⟨g, d', as', rfl, known', _, fits'⟩
    · exfalso
      simp only [eval] at heads
      cases b' with
      | bound s =>
        rw [plainReading, reading_bound known'] at heads
        rcases head_bound (rightStack_among ρ ls) y n with ⟨i, here⟩ | here <;> rw [here] at heads <;> simp at heads
      | regular s deps =>
        rw [head_regular known' (covered _ ((mem_regularPositions_iff _ _).mpr ⟨_, _, known'⟩))] at heads
        simp at heads
    · obtain ⟨none', each'⟩ := (symbolsWithin_applyArgs _ _ _).mp free'
      rw [head_term none' known'] at heads
      simp only [Prod.mk.injEq, Nameless.symbol.injEq] at heads
      obtain ⟨rfl, lists⟩ := heads
      obtain rfl := Option.some.inj (known.symm.trans known')
      refine .term known fits.length_eq fits'.length_eq (fun p s bound => ?_) fun p s deps a a' pairs regular ha ha' h => ?_
      · obtain ⟨x, hx, _, bx⟩ := name_at_bound fits bound
        obtain ⟨x', hx', _, bx'⟩ := name_at_bound fits' bound
        exact ⟨x, x', hx, hx', bx, bx'⟩
      · obtain ⟨pairs', extracted, names⟩ := extractBoundPairs_of_boundSlots (td := d) (args₁ := as) (args₂ := as')
          (fun p s bound => by
            obtain ⟨x, hx, _, _⟩ := name_at_bound fits bound
            obtain ⟨x', hx', _, _⟩ := name_at_bound fits' bound
            exact ⟨x, x', hx, hx'⟩) (ks := boundDeps d.arguments deps) fun k hk => boundDeps_bound hk
        obtain rfl := Option.some.inj (extracted.symm.trans h)
        have here := abstractions_injective _
          (List.map_inj_left.mp lists p ((mem_regularPositions_iff _ _).mpr ⟨s, deps, regular⟩))
        rw [closures_at ha, closures_at ha', opened_eq, needs_regular regular,
          (enter_new names ρ ls n).1, (enter_new names ρ ls n).2] at here
        obtain ⟨b, hb, typed_a⟩ := regular_at fits regular
        obtain rfl := Option.some.inj (hb.symm.trans ha)
        obtain ⟨b', hb', typed_a'⟩ := regular_at fits' regular
        obtain rfl := Option.some.inj (hb'.symm.trans ha')
        refine ih p _ s deps ha regular _ _ _ _ (each _ (List.mem_of_getElem? ha)) typed_a'
          (each' _ (List.mem_of_getElem? ha')) ?_ ?_ ?_ here
        · simp [names.length_eq.symm, len]
        · refine List.nodup_append.mpr ⟨List.nodup_range', nodup, fun l hl k hk eq => ?_⟩
          have := (List.mem_range'_1.mp hl).1
          have := below k hk
          omega
        · intro l hl
          rcases List.mem_append.mp hl with hl | hl
          · exact (List.mem_range'_1.mp hl).2
          · exact Nat.lt_of_lt_of_le (below l hl) (Nat.le_add_right _ _)
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
