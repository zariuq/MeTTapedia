module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ClausesInWorlds
public import Mettapedia.OSLF.Syntax.SchemeMatching

/-!
# Equations between schemes

If two schemes have the same instance, something is known about the values of their unknowns. Two different operations
are never the same, the same operation has the same fields, and an unknown at distinct bound variables is determined.
This file computes with such equations.

* `Equation.examined`: what one equation says.
* `solve`: schemes for the unknowns that follow from equations, or that the equations hold for no values.
* `solve_right`: the schemes have the values of the unknowns, for all values for which the equations hold.

Not every equation can be used: an unknown at another term than a variable says too little about its value. So the
schemes need not be all that the equations say.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

/-! ## Schemes for the unknowns -/

theorem beq_other {m n : Nat} (other : m ≠ n) : Nat.beq m n = false :=
  Bool.eq_false_iff.mpr fun same => other (Nat.eq_of_beq_eq_true same)

/-- An unknown at its own variables. -/
def variablesFrom : Nat → Nat → Fields (HeadCode ⊕ Nat)
  | _, 0 => .nil
  | k, n + 1 => .cons 0 (.idx k) (variablesFrom (k + 1) n)

/-- Every unknown for itself. -/
def itself (us : List Arity) (n : Nat) : SchemeTree := .node (.inr n) (variablesFrom 0 (argumentsOf us n))

/-- The scheme `b` for the unknown `n`, and every other unknown for itself. -/
def onlyFor (us : List Arity) (n : Nat) (b : SchemeTree) (m : Nat) : SchemeTree :=
  bif Nat.beq m n then b else itself us m

/-- Schemes over the unknowns `vs` for the unknowns `us`, each of the sort of its unknown. -/
structure SchemesFor (A : HeadCode → Option (List Arity × SortCode)) (us vs : List Arity) (s : Nat → SchemeTree) :
    Prop where
  sorted : ∀ n a, us[n]? = some a → (s n).sorted (schemeArity A vs) a.1 a.2 = true
  conform : ∀ n, Term.conforms (bindings (SignatureIndexedABT.boundBy A) (argumentsOf vs)) (s n) = true

section Schemes
variable {A : HeadCode → Option (List Arity × SortCode)} {us vs ws : List Arity} {s : Nat → SchemeTree}

/-- **A scheme with schemes for its unknowns** has the same instance, if these have the values of the unknowns. -/
theorem SchemesFor.fill_eq (right : SchemesFor A us vs s) {ρ ρ' : Nat → Tree} (fits : Fits us ρ' ρ s) {t : SchemeTree}
    {Δ : List SortCode} {q : SortCode} (passes : t.sorted (schemeArity A us) Δ q = true) :
    fill id ρ' Δ.length (fill Sum.inl s Δ.length t) = fill id ρ Δ.length t := by
  rw [instance_twice ρ' right.conform rfl passes]
  refine instance_congr (fun n below => ?_) passes
  have found := List.getElem?_eq_getElem below
  rw [argumentsOf_eq found]
  exact fits n _ found

theorem SchemesFor.fill_sorted (right : SchemesFor A us vs s) {t : SchemeTree} {Δ : List SortCode} {q : SortCode}
    (passes : t.sorted (schemeArity A us) Δ q = true) :
    (fill Sum.inl s Δ.length t).sorted (schemeArity A vs) Δ q = true := by
  have law := sorted_fill (operation := (Sum.inl : HeadCode → HeadCode ⊕ Nat)) (arity' := schemeArity A vs)
    (fun _ _ found => found) (Γ := []) (fun n a found => by rw [List.append_nil]; exact right.sorted n a found) t Δ q
    passes
  rwa [List.append_nil] at law

theorem SchemesFor.trans (right : SchemesFor A us vs s) {s' : Nat → SchemeTree} (next : SchemesFor A vs ws s') :
    SchemesFor A us ws fun n => fill Sum.inl s' (argumentsOf us n) (s n) := by
  refine ⟨fun n a found => ?_, fun n => conforms_fill (fun _ => rfl) next.conform _ _ (right.conform n)⟩
  rw [argumentsOf_eq found]
  exact next.fill_sorted (right.sorted n a found)

theorem SchemesFor.fits (right : SchemesFor A us vs s) {s' : Nat → SchemeTree} (next : SchemesFor A vs ws s')
    {ρ ρ' ρ'' : Nat → Tree} (fits : Fits us ρ' ρ s) (fits' : Fits vs ρ'' ρ' s') :
    Fits us ρ'' ρ fun n => fill Sum.inl s' (argumentsOf us n) (s n) := by
  intro n a found
  change fill id ρ'' a.1.length (fill Sum.inl s' (argumentsOf us n) (s n)) = ρ n
  rw [argumentsOf_eq found, next.fill_eq fits' (right.sorted n a found)]
  exact fits n a found
end Schemes

section Itself
variable {A : HeadCode → Option (List Arity × SortCode)} {us : List Arity}

theorem variables_from : ∀ k n, variables? (variablesFrom k n) = some (List.range' k n)
  | _, 0 => rfl
  | k, n + 1 => by rw [variablesFrom, variables?, variables_from (k + 1) n]; rfl

theorem sorted_from {Δ : List SortCode} : ∀ (qs : List SortCode) (k : Nat),
    (∀ i q, qs[i]? = some q → Δ[k + i]? = some q) →
      (variablesFrom k qs.length).sorted (schemeArity A us) Δ (qs.map fun q => ([], q)) = true
  | [], _, _ => rfl
  | q :: qs, k, there => Fields.sorted_cons.mpr ⟨[], q, _, rfl, rfl, Term.sorted_idx.mpr (there 0 q rfl),
      sorted_from qs (k + 1) fun i p found => by
        rw [Nat.add_assoc, Nat.add_comm 1]
        exact there (i + 1) p found⟩

theorem conforms_from (signature : HeadCode ⊕ Nat → List Nat) : ∀ k n,
    Term.Fields.conforms signature (List.replicate n 0) (variablesFrom k n) = true
  | _, 0 => rfl
  | k, n + 1 => by
      rw [variablesFrom, List.replicate_succ]
      simp only [Term.Fields.conforms, Term.conforms_idx, conforms_from signature (k + 1) n, decide_true, Bool.and_true]

/-- Every unknown for itself: this changes nothing. -/
theorem itself_right : SchemesFor A us us (itself us) := by
  refine ⟨fun n a found => ?_, fun n => ?_⟩
  · refine Term.sorted_node.mpr ⟨a.1.map fun q => ([], q), ?_, ?_⟩
    · simp only [schemeArity, found]
    · rw [argumentsOf_eq found]
      exact sorted_from a.1 0 fun i q there => by rwa [Nat.zero_add]
  · rw [itself, Term.conforms]
    exact conforms_from _ 0 _

theorem itself_fits (ρ : Nat → Tree) : Fits us ρ ρ (itself us) := by
  intro n a found
  rw [itself, argumentsOf_eq found, fill, children_variables id ρ _ _ _ (variables_from 0 _), supplied_variables]
  refine Eq.trans (congrArg (Term.substituteMany · (ρ n)) (funext fun i => ?_)) (Term.substituteMany_ids _)
  congr 1
  rw [position, List.length_range']
  by_cases below : i < a.1.length
  · rw [List.getElem?_range' below, Option.getD_some, Nat.zero_add, Nat.one_mul]
  · rw [List.getElem?_eq_none (by rw [List.length_range']; omega), Option.getD_none]
    omega

/-- A scheme for one unknown. -/
theorem onlyFor_right {n : Nat} {b : SchemeTree} {a : Arity} (found : us[n]? = some a)
    (sorted : b.sorted (schemeArity A us) a.1 a.2 = true) : SchemesFor A us us (onlyFor us n b) := by
  refine ⟨fun m a' there => ?_, fun m => ?_⟩
  · by_cases same : m = n
    · subst same
      obtain rfl := Option.some.inj (there.symm.trans found)
      rwa [onlyFor, Nat.beq_refl, Bool.cond_true]
    · rw [onlyFor, beq_other same, Bool.cond_false]
      exact itself_right.sorted m a' there
  · by_cases same : m = n
    · subst same
      rw [onlyFor, Nat.beq_refl, Bool.cond_true]
      exact conforms_of_sorted sorted
    · rw [onlyFor, beq_other same, Bool.cond_false]
      exact itself_right.conform m

theorem onlyFor_fits {n : Nat} {b : SchemeTree} {a : Arity} (found : us[n]? = some a) {ρ : Nat → Tree}
    (is : fill id ρ a.1.length b = ρ n) : Fits us ρ ρ (onlyFor us n b) := by
  intro m a' there
  by_cases same : m = n
  · subst same
    obtain rfl := Option.some.inj (there.symm.trans found)
    rwa [onlyFor, Nat.beq_refl, Bool.cond_true]
  · rw [onlyFor, beq_other same, Bool.cond_false]
    exact itself_fits ρ m a' there
end Itself

/-! ## An unknown at distinct variables -/

/-- Whether no number stands twice in a list. -/
def apart : List Nat → Bool
  | [] => true
  | i :: is => !(is.any (Nat.beq i)) && apart is

theorem nodup_of_apart : ∀ {is : List Nat}, apart is = true → is.Nodup
  | [], _ => .nil
  | i :: is, passes => by
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp passes
      refine List.nodup_cons.mpr ⟨fun mem => ?_, nodup_of_apart rest⟩
      have found : is.any (Nat.beq i) = true := List.any_eq_true.mpr ⟨i, mem, Nat.beq_refl i⟩
      rw [found] at first
      cases first

/-- The arguments of an unknown, if they are distinct variables below `depth`. -/
def distinct? (depth : Nat) (fields : Fields (HeadCode ⊕ Nat)) : Option (List Nat) :=
  match variables? fields with
  | some is => bif is.all (fun i => Nat.blt i depth) && apart is then some is else none
  | none => none

theorem distinct_some {depth : Nat} {fields : Fields (HeadCode ⊕ Nat)} {is : List Nat}
    (found : distinct? depth fields = some is) :
    variables? fields = some is ∧ (∀ i ∈ is, i < depth) ∧ is.Nodup := by
  unfold distinct? at found
  split at found
  · rename_i js there
    rw [Bool.cond_eq_ite] at found
    split at found
    · rename_i passes
      obtain rfl := Option.some.inj found
      obtain ⟨below, nodup⟩ := Bool.and_eq_true_iff.mp passes
      exact ⟨there, fun i mem => Nat.le_of_ble_eq_true (List.all_eq_true.mp below i mem), nodup_of_apart nodup⟩
    · cases found
  · cases found

/-- The place of a variable among the arguments, counted from `k`, or where it stands behind them. -/
def placeAmong (depth : Nat) : Nat → List Nat → Nat → Nat
  | k, [], j => j - depth + k
  | k, i :: is, j => bif Nat.beq i j then k else placeAmong depth (k + 1) is j

/-- **The scheme that an unknown is**, if it is `t` at these arguments. -/
def valueAt? (A : HeadCode → Option (List Arity × SortCode)) (us : List Arity) (depth n : Nat)
    (fields : Fields (HeadCode ⊕ Nat)) (t : SchemeTree) : Option SchemeTree :=
  match distinct? depth fields, us[n]? with
  | some is, some a =>
      bif Nat.beq a.1.length is.length && ((t.renameMany (placeAmong depth 0 is)).sorted (schemeArity A us) a.1 a.2 &&
          ((t.renameMany (placeAmong depth 0 is)).renameMany (position depth is)).equal t) then
        some (t.renameMany (placeAmong depth 0 is)) else none
  | _, _ => none

/-- The instance of a scheme at other variables. -/
theorem fill_positions {operations : HeadCode → List Nat} {arity : Nat → Nat} (ρ : Nat → Tree) (depth : Nat)
    (is : List Nat) {b : SchemeTree} (conform : Term.conforms (bindings operations arity) b = true) :
    (fill id ρ depth (b.renameMany (position depth is)) : Tree) =
      (fill id ρ is.length b).renameMany (position depth is) := by
  rw [← Term.substituteMany_renaming, ← Term.substituteMany_renaming]
  refine fill_substitute id ρ is.length depth (fun i c => ?_) (fun i => ?_) b conform
  · rw [lift_idx, lift_idx, fill]
  · rw [position, List.getElem?_eq_none (by omega), Option.getD_none]
    congr 1
    omega

section Examined
variable {A : HeadCode → Option (List Arity × SortCode)} {us : List Arity} {ρ : Nat → Tree}

/-- **The scheme has the value of the unknown.** -/
theorem valueAt_right {depth n : Nat} {fields : Fields (HeadCode ⊕ Nat)} {t b : SchemeTree}
    (found : valueAt? A us depth n fields t = some b) : ∃ a, us[n]? = some a ∧
      b.sorted (schemeArity A us) a.1 a.2 = true ∧
        ((fill id ρ depth (.node (.inr n) fields) : Tree) = fill id ρ depth t → fill id ρ a.1.length b = ρ n) := by
  unfold valueAt? at found
  split at found
  · rename_i is a listed there
    rw [Bool.cond_eq_ite] at found
    split at found
    · rename_i passes
      obtain rfl := Option.some.inj found
      obtain ⟨count, rest⟩ := Bool.and_eq_true_iff.mp passes
      obtain ⟨sorted, back⟩ := Bool.and_eq_true_iff.mp rest
      obtain ⟨are, below, nodup⟩ := distinct_some listed
      refine ⟨a, there, sorted, fun same => ?_⟩
      rw [Nat.eq_of_beq_eq_true count]
      have back := (Term.equal_iff _ _).mp back
      rw [fill, children_variables id ρ depth fields is are, supplied_variables, Term.substituteMany_renaming] at same
      conv_rhs at same => rw [← back, fill_positions ρ depth is (conforms_of_sorted sorted)]
      exact ((Term.renameMany_leftInverse _ _ (Function.leftInverse_invFun
        (position_injective below nodup))).injective same).symm
    · cases found
  · cases found

/-! ## Equations -/

/-- An equation between two schemes below so many variables. -/
structure Equation where
  depth : Nat
  left : SchemeTree
  right : SchemeTree

namespace Equation

/-- Whether an equation holds for these values of the unknowns. -/
def Holds (ρ : Nat → Tree) (e : Equation) : Prop := fill id ρ e.depth e.left = (fill id ρ e.depth e.right : Tree)

/-- Both sides are of one sort. -/
def Sorted (A : HeadCode → Option (List Arity × SortCode)) (us : List Arity) (e : Equation) : Prop :=
  ∃ Δ q, Δ.length = e.depth ∧ e.left.sorted (schemeArity A us) Δ q = true ∧
    e.right.sorted (schemeArity A us) Δ q = true

/-- An equation with schemes for its unknowns. -/
def replaced (s : Nat → SchemeTree) (e : Equation) : Equation :=
  ⟨e.depth, fill Sum.inl s e.depth e.left, fill Sum.inl s e.depth e.right⟩

/-- The equations between the fields of one operation. -/
def between (depth : Nat) : Fields (HeadCode ⊕ Nat) → Fields (HeadCode ⊕ Nat) → List Equation
  | .cons b t fs, .cons _ u gs => ⟨depth + b, t, u⟩ :: between depth fs gs
  | _, _ => []

/-- What one equation says: that it holds for no values, that other equations hold, that an unknown is a scheme, or
nothing that could be used at once. -/
inductive Examined where
  | impossible
  | equations (es : List Equation)
  | value (n : Nat) (b : SchemeTree)
  | later

/-- What is said if an unknown is this scheme. -/
def said (n : Nat) : Option SchemeTree → Examined → Examined
  | some b, _ => .value n b
  | none, otherwise => otherwise

/-- **What an equation says.** If both sides are unknowns, the one with the greater number is taken first. -/
def examined (A : HeadCode → Option (List Arity × SortCode)) (us : List Arity) (e : Equation) : Examined :=
  match e.left, e.right with
  | .idx i, .idx j => bif Nat.beq i j then .equations [] else .impossible
  | .idx _, .node (.inl _) _ | .node (.inl _) _, .idx _ => .impossible
  | .node (.inl h) fs, .node (.inl k) gs => bif h.same k then .equations (between e.depth fs gs) else .impossible
  | .node (.inr n) fs, .node (.inr m) gs =>
      bif Nat.beq n m then .equations [] else bif Nat.blt n m then
        said m (valueAt? A us e.depth m gs e.left) (said n (valueAt? A us e.depth n fs e.right) .later)
      else said n (valueAt? A us e.depth n fs e.right) (said m (valueAt? A us e.depth m gs e.left) .later)
  | .node (.inr n) fs, .idx _ | .node (.inr n) fs, .node (.inl _) _ =>
      said n (valueAt? A us e.depth n fs e.right) .later
  | .idx _, .node (.inr m) gs | .node (.inl _) _, .node (.inr m) gs =>
      said m (valueAt? A us e.depth m gs e.left) .later

/-- What an equation has to say to be true for the values for which it holds. -/
def Says (A : HeadCode → Option (List Arity × SortCode)) (us : List Arity) (ρ : Nat → Tree) (e : Equation) :
    Examined → Prop
  | .impossible => ¬ e.Holds ρ
  | .equations es => (∀ e' ∈ es, e'.Sorted A us) ∧ (e.Holds ρ → ∀ e' ∈ es, e'.Holds ρ)
  | .value n b => ∃ a, us[n]? = some a ∧ b.sorted (schemeArity A us) a.1 a.2 = true ∧
      (e.Holds ρ → fill id ρ a.1.length b = ρ n)
  | .later => 0 = 0

theorem between_right {Δ : List SortCode} : ∀ {fs gs : Fields (HeadCode ⊕ Nat)} {as : List Arity},
    fs.sorted (schemeArity A us) Δ as = true → gs.sorted (schemeArity A us) Δ as = true →
      (∀ e ∈ between Δ.length fs gs, e.Sorted A us) ∧
        ((fillFields id ρ Δ.length fs : Fields HeadCode) = fillFields id ρ Δ.length gs →
          ∀ e ∈ between Δ.length fs gs, e.Holds ρ)
  | .nil, _, _, _, _ => ⟨fun _ no => (nomatch no), fun _ _ no => (nomatch no)⟩
  | .cons .., .nil, _, _, _ => ⟨fun _ no => (nomatch no), fun _ _ no => (nomatch no)⟩
  | .cons b t fs, .cons c u gs, as, first, second => by
      obtain ⟨bs, q, others, rfl, rfl, left, rest⟩ := Fields.sorted_cons.mp first
      obtain ⟨bs', q', others', same, rfl, right, rest'⟩ := Fields.sorted_cons.mp second
      obtain ⟨here, rfl⟩ := List.cons.inj same
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj here
      obtain ⟨sorts, hold⟩ := between_right rest rest'
      refine ⟨List.forall_mem_cons.mpr ⟨⟨bs ++ Δ, q, by rw [List.length_append, Nat.add_comm], left, right⟩, sorts⟩, ?_⟩
      intro equal
      obtain ⟨_, here, there⟩ := Fields.cons.inj equal
      exact List.forall_mem_cons.mpr ⟨here, hold there⟩

theorem said_right {e : Equation} {n : Nat} {found : Option SchemeTree} {otherwise : Examined}
    (first : ∀ b, found = some b → e.Says A us ρ (.value n b)) (second : e.Says A us ρ otherwise) :
    e.Says A us ρ (said n found otherwise) := by
  cases found with
  | none => exact second
  | some b => exact first b rfl

/-- **What an equation is said to say is true.** -/
theorem examined_right : ∀ (e : Equation), e.Sorted A us → e.Says A us ρ (e.examined A us)
  | ⟨depth, left, right⟩, ⟨Δ, q, count, first, second⟩ => by
      obtain rfl : Δ.length = depth := count
      have ways {n : Nat} {fs : Fields (HeadCode ⊕ Nat)} {t b : SchemeTree}
          (found : valueAt? A us Δ.length n fs t = some b) := valueAt_right (ρ := ρ) found
      match left, right with
      | .idx i, .idx j =>
          unfold examined
          by_cases same : i = j
          · subst same
            simp only [Nat.beq_refl, Bool.cond_true]
            exact ⟨fun _ no => (nomatch no), fun _ _ no => (nomatch no)⟩
          · simp only [beq_other same, Bool.cond_false]
            exact fun holds => same (Term.idx.inj holds)
      | .idx _, .node (.inl _) _ | .node (.inl _) _, .idx _ => exact fun holds => nomatch holds
      | .node (.inl h) fs, .node (.inl k) gs =>
          unfold examined
          by_cases same : h = k
          · subst same
            simp only [(HeadCode.same_iff h h).mpr rfl, Bool.cond_true]
            obtain ⟨as, found, inner⟩ := Term.sorted_node.mp first
            obtain ⟨as', found', inner'⟩ := Term.sorted_node.mp second
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (found.symm.trans found'))
            obtain ⟨sorts, hold⟩ := between_right (ρ := ρ) inner inner'
            exact ⟨sorts, fun holds => hold (Term.node.inj holds).2⟩
          · simp only [Bool.eq_false_iff.mpr fun yes => same ((HeadCode.same_iff h k).mp yes), Bool.cond_false]
            exact fun holds => same (Term.node.inj holds).1
      | .node (.inr n) fs, .node (.inr m) gs =>
          unfold examined
          by_cases same : n = m
          · simp only [same, Nat.beq_refl, Bool.cond_true]
            exact ⟨fun _ no => (nomatch no), fun _ _ no => (nomatch no)⟩
          · simp only [beq_other same, Bool.cond_false]
            have one : ∀ b, valueAt? A us Δ.length n fs (.node (.inr m) gs) = some b → Says A us ρ
                ⟨Δ.length, .node (.inr n) fs, .node (.inr m) gs⟩ (.value n b) := fun b found => ways found
            have two : ∀ b, valueAt? A us Δ.length m gs (.node (.inr n) fs) = some b → Says A us ρ
                ⟨Δ.length, .node (.inr n) fs, .node (.inr m) gs⟩ (.value m b) := fun b found => by
              obtain ⟨a, there, sorted, value⟩ := ways found
              exact ⟨a, there, sorted, fun holds => value holds.symm⟩
            cases Nat.blt n m with
            | true => exact said_right two (said_right one rfl)
            | false => exact said_right one (said_right two rfl)
      | .node (.inr n) fs, .idx _ | .node (.inr n) fs, .node (.inl _) _ =>
          exact said_right (fun b found => ways found) rfl
      | .idx _, .node (.inr m) gs | .node (.inl _) _, .node (.inr m) gs =>
          refine said_right (fun b found => ?_) rfl
          obtain ⟨a, there, sorted, value⟩ := ways found
          exact ⟨a, there, sorted, fun holds => value holds.symm⟩
end Equation
end Examined

/-! ## Solving -/

/-- **Schemes for the unknowns that follow from equations**, or nothing if the equations hold for no values. `s` has
the schemes that are known already, and an equation that says nothing yet is looked at again when more is known. After
`fuel` equations the rest is left out. -/
def solve (A : HeadCode → Option (List Arity × SortCode)) (us : List Arity) :
    Nat → List Equation → List Equation → (Nat → SchemeTree) → Option (Nat → SchemeTree)
  | 0, _, _, s | _ + 1, [], _, s => some s
  | fuel + 1, e :: es, waiting, s => match e.examined A us with
    | .impossible => none
    | .equations more => solve A us fuel (more ++ es) waiting s
    | .value n b => solve A us fuel ((waiting ++ es).map (·.replaced (onlyFor us n b))) []
        fun m => fill Sum.inl (onlyFor us n b) (argumentsOf us m) (s m)
    | .later => solve A us fuel es (e :: waiting) s

section Solve
variable {A : HeadCode → Option (List Arity × SortCode)} {us : List Arity}

theorem Equation.replaced_right {s : Nat → SchemeTree} (right : SchemesFor A us us s) {e : Equation}
    (sorted : e.Sorted A us) : (e.replaced s).Sorted A us ∧
      ∀ ρ, Fits us ρ ρ s → e.Holds ρ → (e.replaced s).Holds ρ := by
  obtain ⟨depth, left, right'⟩ := e
  obtain ⟨Δ, q, count, first, second⟩ := sorted
  obtain rfl : Δ.length = depth := count
  refine ⟨⟨Δ, q, rfl, right.fill_sorted first, right.fill_sorted second⟩, fun ρ fits holds => ?_⟩
  exact (right.fill_eq fits first).trans (holds.trans (right.fill_eq fits second).symm)

/-- **The schemes are right**: they have the sorts of the unknowns, and for all values for which the equations hold they
have the values of the unknowns. If there are none, the equations hold for no values. -/
theorem solve_right : ∀ (fuel : Nat) (es waiting : List Equation) (s : Nat → SchemeTree), SchemesFor A us us s →
    (∀ e ∈ es, e.Sorted A us) → (∀ e ∈ waiting, e.Sorted A us) →
      (∀ s', solve A us fuel es waiting s = some s' → SchemesFor A us us s') ∧
        ∀ ρ, Fits us ρ ρ s → (∀ e ∈ es, e.Holds ρ) → (∀ e ∈ waiting, e.Holds ρ) →
          ∃ s', solve A us fuel es waiting s = some s' ∧ Fits us ρ ρ s'
  | 0, _, _, s, right, _, _ => ⟨fun _ same => Option.some.inj same ▸ right, fun _ fits _ _ => ⟨s, rfl, fits⟩⟩
  | _ + 1, [], _, s, right, _, _ => ⟨fun _ same => Option.some.inj same ▸ right, fun _ fits _ _ => ⟨s, rfl, fits⟩⟩
  | fuel + 1, e :: es, waiting, s, right, sorted, sorted' => by
      have here := sorted e List.mem_cons_self
      have rest : ∀ e' ∈ es, e'.Sorted A us := fun e' mem => sorted e' (List.mem_cons_of_mem _ mem)
      have what (ρ : Nat → Tree) := Equation.examined_right (ρ := ρ) e here
      unfold solve
      cases said : e.examined A us with
      | impossible =>
          simp only [said, Equation.Says] at what ⊢
          exact ⟨fun _ no => (nomatch no), fun ρ _ hold _ => (what ρ (hold e List.mem_cons_self)).elim⟩
      | equations more =>
          simp only [said, Equation.Says] at what ⊢
          obtain ⟨first, second⟩ := solve_right fuel (more ++ es) waiting s right
            (List.forall_mem_append.mpr ⟨(what .idx).1, rest⟩) sorted'
          exact ⟨first, fun ρ fits hold hold' => second ρ fits (List.forall_mem_append.mpr
            ⟨(what ρ).2 (hold e List.mem_cons_self), fun e' mem => hold e' (List.mem_cons_of_mem _ mem)⟩) hold'⟩
      | later =>
          simp only
          obtain ⟨first, second⟩ := solve_right fuel es (e :: waiting) s right rest
            (List.forall_mem_cons.mpr ⟨here, sorted'⟩)
          exact ⟨first, fun ρ fits hold hold' => second ρ fits (fun e' mem => hold e' (List.mem_cons_of_mem _ mem))
            (List.forall_mem_cons.mpr ⟨hold e List.mem_cons_self, hold'⟩)⟩
      | value n b =>
          simp only [said, Equation.Says] at what ⊢
          obtain ⟨a, found, sorts, _⟩ := what .idx
          have only := onlyFor_right found sorts
          have all : ∀ e' ∈ waiting ++ es, e'.Sorted A us := List.forall_mem_append.mpr ⟨sorted', rest⟩
          obtain ⟨first, second⟩ := solve_right fuel ((waiting ++ es).map (·.replaced (onlyFor us n b))) [] _
            (right.trans only) (List.forall_mem_map.mpr fun e' mem => (Equation.replaced_right only (all e' mem)).1)
            fun _ no => nomatch no
          refine ⟨first, fun ρ fits hold hold' => ?_⟩
          obtain ⟨a', found', _, value⟩ := what ρ
          obtain rfl := Option.some.inj (found.symm.trans found')
          have fits' := onlyFor_fits found (value (hold e List.mem_cons_self))
          refine second ρ (right.fits only fits fits') (List.forall_mem_map.mpr fun e' mem =>
            (Equation.replaced_right only (all e' mem)).2 ρ fits' ?_) fun _ no => nomatch no
          rcases List.mem_append.mp mem with mem | mem
          · exact hold' e' mem
          · exact hold e' (List.mem_cons_of_mem _ mem)
end Solve

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
