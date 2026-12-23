module

public import Mettapedia.Languages.MeTTa.SubstitutionAlgebra
public import Mettapedia.Languages.MeTTa.FreshFrameOccursCheck
public import Mathlib.Logic.Relation
public import Mathlib.Order.RelClasses
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets

/-!
# Readback that a consumer does not need

A search machine keeps its bindings as a *store*: a variable may be bound to a term that
mentions further bound variables. *Materializing* a term under the store replaces each bound
variable by its value, recursively; that is first-order substitution by the store's
*resolution*. Many consumers observe only part of a term: whether it can still be a value,
its root, or a destination that is read again later. These laws say what such a consumer
observes without the materialization.

## The laws

* **Head invariance** (`head_invariance`, `root_subst_of_rigid`). Substitution keeps an
  expression an expression of the same length, and keeps the root of every element that is
  not a variable. Whether an evaluated argument is already a value (`ValueForms.immediate`) is
  decided by its head when the head is a symbol outside the forms' special symbols: such an
  expression is not a value under any substitution (`ValueForms.immediate_subst_eq_false`).
* **Idempotence** (`subst_subst_self_iff`, `materialize_idempotent`). Substituting twice by
  `ρ` is substituting once exactly when every value of `ρ` reads as itself (`Resolved`); by
  `subst_subst` this is `comp ρ ρ = ρ`. The resolution of an acyclic store (`Acyclic`,
  `resolution`) is resolved, since a materialized term mentions only unbound variables
  (`vars_materialize`); it is the only solution of the store's equations
  (`materialize_eq_of_solves`), and one pass of the store before it changes nothing
  (`materialize_subst_store`).
* **Root observation** (`materialize_observeRoot`, `root_materialize`,
  `materialize_eq_observeRoot`). Dereferencing, that is, following bound variables to the first
  term that is not one (`observeRoot`), reaches an unbound variable or a rigid term, and the materialization has the
  same root. When the observed root is an unbound variable or a ground term, it *is* the
  materialization.
* **Forwarding** (`materialize_forward`). Reading under a store that extends `σ` sees through
  `σ`'s materialization: a destination may be passed on unmaterialized and read later.

With finitely many bindings, acyclicity is the absence of a variable that reaches itself
(`acyclic_iff_noSelfReach`), the invariant `FreshFrameOccursCheck` keeps.

## Controls

* A variable head, a whole variable, and a special head with a variable argument can each
  change whether the term is a value (`Controls.variable_head_becomes_value`,
  `Controls.variable_becomes_call`, `Controls.special_head_argument_decides`).
* The cyclic store `$v ↦ (quote (f $v))` is not resolved and has no solution at all
  (`cyclic_insertion_not_resolved`, `cyclic_store_has_no_solution`, `cyclic_store_not_acyclic`).
* A store that rebinds a variable after dropping its binding does not extend the old store,
  and forwarding then reads a different value (`Controls.forward_needs_extension`).

## Realization

CeTTa's PeTTa search machine decides `petta_machine_immediate_value` on the materialized
argument; its value forms are headed by an internal tag (a grounded atom) or by one of the
symbols of the canonical lambda and the Prolog compound. Its stores track acyclicity
(`cycle_state`), `bindings_resolve_value_root` follows bound variables as `observeRoot` does,
and `bindings_apply_value` materializes. Relating these to `resolution` and `observeRoot` is a
realization obligation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.ReadbackElision

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra

/-! ## Head invariance -/

theorem substList_eq_map (σ : Subst) : ∀ atoms : List Atom,
    subst.substList σ atoms = atoms.map (subst σ)
  | [] => rfl
  | first :: rest => by rw [subst.substList, substList_eq_map σ rest, List.map_cons]

theorem subst_expression (σ : Subst) (atoms : List Atom) :
    subst σ (.expression atoms) = .expression (atoms.map (subst σ)) := by
  simp only [subst, substList_eq_map]

/-- What an observer of an atom's root sees without reading any element: the variable, the
symbol, the grounded value, or an expression and its length. -/
inductive Root where
  | var (name : Var)
  | symbol (name : String)
  | grounded (value : GroundedValue)
  | expression (length : Nat)
  deriving DecidableEq

/-- The root of an atom. -/
def root : Atom → Root
  | .var name => .var name
  | .symbol name => .symbol name
  | .grounded value => .grounded value
  | .expression atoms => .expression atoms.length

/-- An atom is rigid when it is not a variable: substitution does not replace it. -/
def Rigid (atom : Atom) : Prop := ∀ name, atom ≠ .var name

theorem rigid_symbol (name : String) : Rigid (.symbol name) := fun _ same => by cases same

theorem rigid_grounded (value : GroundedValue) : Rigid (.grounded value) :=
  fun _ same => by cases same

theorem rigid_expression (atoms : List Atom) : Rigid (.expression atoms) :=
  fun _ same => by cases same

/-- **Substitution keeps a rigid root.** -/
theorem root_subst_of_rigid (σ : Subst) {atom : Atom} (rigid : Rigid atom) :
    root (subst σ atom) = root atom := by
  cases atom with
  | var name => exact absurd rfl (rigid name)
  | symbol name => rfl
  | grounded value => rfl
  | expression atoms => simp [subst_expression, root]

theorem rigid_subst (σ : Subst) {atom : Atom} (rigid : Rigid atom) : Rigid (subst σ atom) := by
  cases atom with
  | var name => exact absurd rfl (rigid name)
  | symbol name => exact rigid_symbol name
  | grounded value => exact rigid_grounded value
  | expression atoms => rw [subst_expression]; exact rigid_expression _

/-- The first element of an expression. -/
def headOf : Atom → Option Atom
  | .expression (first :: _) => some first
  | _ => none

theorem headOf_subst_of_rigid (σ : Subst) {atom : Atom} (rigid : Rigid atom) :
    headOf (subst σ atom) = (headOf atom).map (subst σ) := by
  cases atom with
  | var name => exact absurd rfl (rigid name)
  | symbol name => rfl
  | grounded value => rfl
  | expression atoms => cases atoms <;> simp [subst_expression, headOf]

/-- **Head invariance.** Substitution keeps an expression an expression of the same length,
headed by the substituted head; a head that is not a variable keeps its root. -/
theorem head_invariance (σ : Subst) (first : Atom) (rest : List Atom) :
    root (subst σ (.expression (first :: rest))) = .expression (rest.length + 1) ∧
      headOf (subst σ (.expression (first :: rest))) = some (subst σ first) ∧
      (Rigid first → root (subst σ first) = root first) :=
  ⟨by simp [subst_expression, root], by simp [subst_expression, headOf],
    root_subst_of_rigid σ⟩

/-! ## Values recognized by their head -/

/-- The value representations a dialect recognizes by an expression's head. An expression
headed by a grounded tag is a value when `tagged` accepts it, and one headed by a symbol of
the special set when `specialForm` accepts it. Every other nonempty expression is a call. -/
structure ValueForms where
  /-- Which expressions headed by a grounded value are values. -/
  tagged : GroundedValue → List Atom → Bool
  /-- The symbols that can head a value. -/
  special : String → Bool
  /-- Which expressions headed by a special symbol are values. -/
  specialForm : String → List Atom → Bool

namespace ValueForms

/-- Whether an evaluated argument is already a value: an atom that is not a nonempty
expression, or a value form. -/
def immediate (forms : ValueForms) : Atom → Bool
  | .expression (.grounded tag :: rest) => forms.tagged tag rest
  | .expression (.symbol name :: rest) => forms.special name && forms.specialForm name rest
  | .expression (.var _ :: _) => false
  | .expression (.expression _ :: _) => false
  | .expression [] => true
  | .var _ => true
  | .symbol _ => true
  | .grounded _ => true

/-- Whether an occurrence's evaluated argument needs no further evaluation: its plan returns
the argument as it stands, or the argument is already a value. -/
def immediateAt (forms : ValueForms) (returnsValue : Bool) (atom : Atom) : Bool :=
  returnsValue || forms.immediate atom

/-- The test made before any readback: a nonempty expression headed by a symbol outside the
special set. -/
def headForbidsValue (forms : ValueForms) : Atom → Bool
  | .expression (.symbol name :: _) => !forms.special name
  | _ => false

theorem immediate_ordinary (forms : ValueForms) {name : String}
    (ordinary : forms.special name = false) (rest : List Atom) :
    forms.immediate (.expression (.symbol name :: rest)) = false := by
  simp [immediate, ordinary]

/-- **A call stays a call.** An expression whose head forbids a value is not a value, and no
substitution makes it one: the decision needs no readback. -/
theorem immediate_subst_eq_false (forms : ValueForms) {atom : Atom}
    (forbids : forms.headForbidsValue atom = true) (σ : Subst) :
    forms.immediate (subst σ atom) = false ∧ forms.immediate atom = false := by
  cases atom with
  | expression atoms =>
    cases atoms with
    | nil => simp [headForbidsValue] at forbids
    | cons first rest =>
      cases first with
      | symbol name =>
        have ordinary : forms.special name = false := by simpa [headForbidsValue] using forbids
        refine ⟨?_, immediate_ordinary forms ordinary rest⟩
        rw [subst_expression, List.map_cons]
        exact immediate_ordinary forms ordinary _
      | var _ => simp [headForbidsValue] at forbids
      | grounded _ => simp [headForbidsValue] at forbids
      | expression _ => simp [headForbidsValue] at forbids
  | var _ => simp [headForbidsValue] at forbids
  | symbol _ => simp [headForbidsValue] at forbids
  | grounded _ => simp [headForbidsValue] at forbids

/-- The same at an occurrence whose plan does not return its argument unevaluated. -/
theorem immediateAt_subst_eq_false (forms : ValueForms) {atom : Atom}
    (forbids : forms.headForbidsValue atom = true) (σ : Subst) :
    forms.immediateAt false (subst σ atom) = false := by
  simp [immediateAt, (immediate_subst_eq_false forms forbids σ).1]

end ValueForms

/-! ## Resolved substitutions -/

/-- A substitution is resolved when each value it offers reads as itself under it. -/
def Resolved (ρ : Subst) : Prop := ∀ name value, ρ name = some value → subst ρ value = value

theorem resolved_iff_comp_self (ρ : Subst) : Resolved ρ ↔ comp ρ ρ = ρ := by
  constructor
  · intro resolved
    funext name
    cases bound : ρ name with
    | none => simp [comp, bound]
    | some value => simp [comp, bound, resolved name value bound]
  · intro same name value bound
    have atName := congrFun same name
    simp only [comp, bound, Option.some.injEq] at atName
    exact atName

/-- **Idempotence.** Substituting twice by `ρ` is substituting once, for every term, exactly
when `ρ` is resolved. -/
theorem subst_subst_self_iff (ρ : Subst) :
    (∀ atom, subst ρ (subst ρ atom) = subst ρ atom) ↔ Resolved ρ := by
  constructor
  · intro idempotent name value bound
    have atName := idempotent (.var name)
    simpa [subst, bound] using atName
  · intro resolved atom
    rw [subst_subst, (resolved_iff_comp_self ρ).mp resolved]

/-- A substitution none of whose values mentions a bound variable is resolved. -/
theorem resolved_of_silent {ρ : Subst} (silent : ∀ name value, ρ name = some value → SilentOn ρ value) :
    Resolved ρ :=
  fun name value bound => subst_eq_self_of_silentOn ρ value (silent name value bound)

/-- **The cyclic insertion is not resolved**: `$v ↦ (quote (f $v))` read twice is not read
once. -/
theorem cyclic_insertion_not_resolved (name : Var) :
    ¬ Resolved (Insertion.single name (Insertion.wrap "quote" (Insertion.wrap "f" (.var name)))) :=
  fun resolved => Insertion.self_insertion_is_not_idempotent name
    ((subst_subst_self_iff _).mpr resolved (.var name))

/-! ## The resolution of an acyclic store -/

/-- `later` occurs in the value bound to `earlier`: dereferencing `earlier` reaches it. -/
def Dep (σ : Subst) (later earlier : Var) : Prop :=
  ∃ value, σ earlier = some value ∧ later ∈ vars value

/-- **Acyclicity.** Dereferencing through the store always ends: there is no infinite chain of
variables each occurring in the value bound to the one before. -/
abbrev Acyclic (σ : Subst) : Prop := WellFounded (Dep σ)

/-- A store is acyclic when a rank in a well-founded order decreases from each bound variable
to every variable of its value. -/
theorem acyclic_of_rank {σ : Subst} {α : Type*} [LT α] [WellFoundedLT α] (rank : Var → α)
    (decreases : ∀ name value later, σ name = some value → later ∈ vars value →
      rank later < rank name) : Acyclic σ :=
  Subrelation.wf (fun {later earlier} ⟨value, bound, occurs⟩ =>
    decreases earlier value later bound occurs) (InvImage.wf rank wellFounded_lt)

/-- A store of ground values is acyclic. -/
theorem acyclic_of_ground {σ : Subst} (ground : ∀ name value, σ name = some value → vars value = []) :
    Acyclic σ :=
  acyclic_of_rank (fun _ => 0) fun name value later bound occurs => by
    rw [ground name value bound] at occurs
    cases occurs

theorem acc_irrefl {α : Type} {r : α → α → Prop} {a : α} (access : Acc r a) : ¬ r a a := by
  induction access with
  | intro x _ ih => exact fun self => ih x self self

/-- No variable of an acyclic store reaches itself. -/
theorem Acyclic.not_transGen_self {σ : Subst} (acyclic : Acyclic σ) (name : Var) :
    ¬ Relation.TransGen (Dep σ) name name :=
  acc_irrefl ((WellFounded.transGen acyclic).apply name)

/-- The term a variable stands for in an acyclic store: itself when unbound, otherwise its
value with every variable resolved. -/
noncomputable def resolveVar (σ : Subst) (acyclic : Acyclic σ) : Var → Atom :=
  acyclic.fix fun name recurse =>
    match bound : σ name with
    | none => .var name
    | some value =>
        subst (fun other => if occurs : other ∈ vars value then
          some (recurse other ⟨value, bound, occurs⟩) else none) value

/-- **The resolution** of an acyclic store: each bound variable stands for its resolved term.
It binds exactly the variables the store binds. -/
noncomputable def resolution (σ : Subst) (acyclic : Acyclic σ) : Subst :=
  fun name => (σ name).map fun _ => resolveVar σ acyclic name

theorem resolveVar_of_none (σ : Subst) (acyclic : Acyclic σ) {name : Var}
    (unbound : σ name = none) : resolveVar σ acyclic name = .var name := by
  rw [resolveVar, WellFounded.fix_eq]
  split
  · rfl
  · next value bound => rw [unbound] at bound; cases bound

theorem subst_resolution_var (σ : Subst) (acyclic : Acyclic σ) (name : Var) :
    subst (resolution σ acyclic) (.var name) = resolveVar σ acyclic name := by
  cases bound : σ name with
  | none => simp [subst, resolution, bound, resolveVar_of_none σ acyclic bound]
  | some value => simp [subst, resolution, bound]

theorem resolution_eq_none_iff (σ : Subst) (acyclic : Acyclic σ) (name : Var) :
    resolution σ acyclic name = none ↔ σ name = none := by
  simp [resolution]

theorem resolveVar_of_some (σ : Subst) (acyclic : Acyclic σ) {name : Var} {value : Atom}
    (bound : σ name = some value) :
    resolveVar σ acyclic name = subst (resolution σ acyclic) value := by
  rw [resolveVar, WellFounded.fix_eq]
  split
  · next unbound => rw [bound] at unbound; cases unbound
  · next stored same =>
    rw [bound] at same
    cases same
    apply (subst_eq_iff_on_vars _ _ value).mpr
    intro other occurs
    rw [subst_resolution_var]
    simp only [subst, dite_eq_left occurs, Option.getD_some]
    rfl

/-- **The store's equations hold**: materializing a bound variable is materializing its
value. -/
theorem subst_resolution_of_bound (σ : Subst) (acyclic : Acyclic σ) {name : Var} {value : Atom}
    (bound : σ name = some value) :
    subst (resolution σ acyclic) (.var name) = subst (resolution σ acyclic) value := by
  rw [subst_resolution_var, resolveVar_of_some σ acyclic bound]

theorem subst_resolution_of_unbound (σ : Subst) (acyclic : Acyclic σ) {name : Var}
    (unbound : σ name = none) : subst (resolution σ acyclic) (.var name) = .var name := by
  rw [subst_resolution_var, resolveVar_of_none σ acyclic unbound]

/-- Every variable of a resolved term is unbound. -/
theorem vars_resolveVar (σ : Subst) (acyclic : Acyclic σ) (name : Var) :
    ∀ other ∈ vars (resolveVar σ acyclic name), σ other = none := by
  refine acyclic.induction
    (C := fun name => ∀ other ∈ vars (resolveVar σ acyclic name), σ other = none) name ?_
  intro name ih other member
  cases bound : σ name with
  | none =>
    rw [resolveVar_of_none σ acyclic bound] at member
    simp only [vars, List.mem_singleton] at member
    rw [member]
    exact bound
  | some value =>
    rw [resolveVar_of_some σ acyclic bound, vars_subst] at member
    obtain ⟨inner, occurs, member⟩ := List.mem_flatMap.mp member
    rw [subst_resolution_var] at member
    exact ih inner ⟨value, bound, occurs⟩ other member

/-- **A materialized term mentions only unbound variables.** -/
theorem vars_materialize (σ : Subst) (acyclic : Acyclic σ) (atom : Atom) :
    ∀ other ∈ vars (subst (resolution σ acyclic) atom), σ other = none := by
  intro other member
  rw [vars_subst] at member
  obtain ⟨name, _, member⟩ := List.mem_flatMap.mp member
  rw [subst_resolution_var] at member
  exact vars_resolveVar σ acyclic name other member

/-- The resolution of an acyclic store is resolved. -/
theorem resolution_resolved (σ : Subst) (acyclic : Acyclic σ) : Resolved (resolution σ acyclic) := by
  apply resolved_of_silent
  intro name value bound other occurs
  simp only [resolution, Option.map_eq_some_iff] at bound
  obtain ⟨_, _, rfl⟩ := bound
  exact (resolution_eq_none_iff σ acyclic other).mpr (vars_resolveVar σ acyclic name other occurs)

/-- **Readback is idempotent on an acyclic store**: materializing a materialized term changes
nothing. -/
theorem materialize_idempotent (σ : Subst) (acyclic : Acyclic σ) (atom : Atom) :
    subst (resolution σ acyclic) (subst (resolution σ acyclic) atom) =
      subst (resolution σ acyclic) atom :=
  (subst_subst_self_iff _).mpr (resolution_resolved σ acyclic) atom

/-- **The resolution is the store's only solution.** A substitution that leaves the unbound
variables alone and satisfies the store's equations materializes every term as the resolution
does. -/
theorem materialize_eq_of_solves (σ : Subst) (acyclic : Acyclic σ) (ρ : Subst)
    (unbound : ∀ name, σ name = none → subst ρ (.var name) = .var name)
    (solves : ∀ name value, σ name = some value → subst ρ (.var name) = subst ρ value)
    (atom : Atom) : subst ρ atom = subst (resolution σ acyclic) atom := by
  apply (subst_eq_iff_on_vars _ _ atom).mpr
  intro name _
  refine acyclic.induction
    (C := fun name => subst ρ (.var name) = subst (resolution σ acyclic) (.var name)) name ?_
  intro name ih
  cases bound : σ name with
  | none => rw [unbound name bound, subst_resolution_of_unbound σ acyclic bound]
  | some value =>
    rw [solves name value bound, subst_resolution_of_bound σ acyclic bound]
    exact (subst_eq_iff_on_vars _ _ value).mpr fun other occurs => ih other ⟨value, bound, occurs⟩

/-- **One pass of the store is absorbed by materialization**: replacing each variable once by
the value the store binds it to, then materializing, is materializing. -/
theorem materialize_subst_store (σ : Subst) (acyclic : Acyclic σ) (atom : Atom) :
    subst (resolution σ acyclic) (subst σ atom) = subst (resolution σ acyclic) atom := by
  rw [subst_subst]
  apply (subst_eq_iff_on_vars _ _ atom).mpr
  intro name _
  rw [← subst_subst]
  cases bound : σ name with
  | none => rw [show subst σ (.var name) = .var name by simp [subst, bound]]
  | some value =>
    rw [show subst σ (.var name) = value by simp [subst, bound],
      subst_resolution_of_bound σ acyclic bound]

/-- The cyclic store `$v ↦ (quote (f $v))` binds a variable that occurs in its own value. -/
theorem cyclic_store_not_acyclic (name : Var) :
    ¬ Acyclic (Insertion.single name (Insertion.wrap "quote" (Insertion.wrap "f" (.var name)))) :=
  fun acyclic => acyclic.not_transGen_self name
    (.single ⟨Insertion.wrap "quote" (Insertion.wrap "f" (.var name)), by simp [Insertion.single],
      by simp [Insertion.wrap, vars, vars.varsList]⟩)

/-- **The cyclic store has no materialization**: no substitution satisfies its equation. -/
theorem cyclic_store_has_no_solution (name : Var) (ρ : Subst) :
    subst ρ (.var name) ≠ subst ρ (Insertion.wrap "quote" (Insertion.wrap "f" (.var name))) :=
  Insertion.self_containing_quotation_has_no_finite_unifier ρ name

/-! ## Acyclicity is the occurs check's invariant -/

/-- A chain of dependencies is a path of `FreshFrameOccursCheck.Reaches`. -/
theorem reaches_of_transGen {σ : Subst} {later earlier : Var}
    (chain : Relation.TransGen (Dep σ) later earlier) :
    ∃ value, σ earlier = some value ∧ FreshFrameOccursCheck.Reaches σ value later := by
  induction chain with
  | single step =>
    obtain ⟨value, bound, occurs⟩ := step
    exact ⟨value, bound, .here occurs⟩
  | tail _ step ih =>
    obtain ⟨inner, innerBound, reach⟩ := ih
    obtain ⟨value, bound, occurs⟩ := step
    exact ⟨value, bound, .through occurs innerBound reach⟩

theorem transGen_of_reaches {σ : Subst} {term : Atom} {later : Var}
    (reach : FreshFrameOccursCheck.Reaches σ term later) :
    ∀ earlier, (∀ name ∈ vars term, Dep σ name earlier) →
      Relation.TransGen (Dep σ) later earlier := by
  induction reach with
  | here occurs => exact fun earlier deps => .single (deps _ occurs)
  | through occurs bound _ ih =>
    intro earlier deps
    exact .tail (ih _ fun name inner => ⟨_, bound, inner⟩) (deps _ occurs)

/-- The store binds only variables of `support`. -/
def BoundWithin (σ : Subst) (support : List Var) : Prop :=
  ∀ name value, σ name = some value → name ∈ support

/-- **With finitely many bindings, acyclicity is the occurs check's invariant**: no binding's
value reaches its own variable. -/
theorem acyclic_iff_noSelfReach {σ : Subst} {support : List Var} (within : BoundWithin σ support) :
    Acyclic σ ↔ FreshFrameOccursCheck.Acyclic σ := by
  constructor
  · intro acyclic name value bound reach
    exact acyclic.not_transGen_self name
      (transGen_of_reaches reach name fun other occurs => ⟨value, bound, occurs⟩)
  · intro noSelf
    have noCycle : ∀ name, ¬ Relation.TransGen (Dep σ) name name := fun name chain =>
      let ⟨value, bound, reach⟩ := reaches_of_transGen chain
      noSelf name value bound reach
    have target : ∀ {later earlier}, Dep σ later earlier → earlier ∈ support.toFinset :=
      fun ⟨value, bound, _⟩ => List.mem_toFinset.mpr (within _ value bound)
    let r : support.toFinset → support.toFinset → Prop := fun a b =>
      Relation.TransGen (Dep σ) a.1 b.1
    have : IsTrans support.toFinset r := ⟨fun _ _ _ first second => first.trans second⟩
    have : Std.Irrefl r := ⟨fun a self => noCycle a.1 self⟩
    have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
    have free : ∀ name, name ∉ support.toFinset → Acc (Dep σ) name := fun name outside =>
      Acc.intro name fun _ step => absurd (target step) outside
    have inside : ∀ a : support.toFinset, Acc (Dep σ) a.1 := fun a =>
      wf.induction (C := fun a : support.toFinset => Acc (Dep σ) a.1) a fun a ih =>
        Acc.intro a.1 fun later step =>
          if member : later ∈ support.toFinset then ih ⟨later, member⟩ (.single step)
          else free later member
    exact ⟨fun name => if member : name ∈ support.toFinset then inside ⟨name, member⟩
      else free name member⟩

/-! ## Root observation -/

/-- The root a store shows for a variable: its value, a variable value being followed in
turn, until a term that is not a bound variable. Nothing below the root is read. -/
noncomputable def chase (σ : Subst) (acyclic : Acyclic σ) : Var → Atom :=
  acyclic.fix fun name recurse =>
    match bound : σ name with
    | none => .var name
    | some (.var next) => recurse next ⟨.var next, bound, List.mem_singleton_self next⟩
    | some value => value

/-- The root a store shows for a term. -/
noncomputable def observeRoot (σ : Subst) (acyclic : Acyclic σ) : Atom → Atom
  | .var name => chase σ acyclic name
  | .symbol name => .symbol name
  | .grounded value => .grounded value
  | .expression atoms => .expression atoms

theorem chase_of_none {σ : Subst} (acyclic : Acyclic σ) {name : Var} (unbound : σ name = none) :
    chase σ acyclic name = .var name := by
  rw [chase, WellFounded.fix_eq]
  split
  · rfl
  · next next bound => rw [unbound] at bound; cases bound
  · next value _ same => rw [unbound] at same; cases same

theorem chase_of_var {σ : Subst} (acyclic : Acyclic σ) {name next : Var}
    (bound : σ name = some (.var next)) : chase σ acyclic name = chase σ acyclic next := by
  rw [chase, WellFounded.fix_eq]
  split
  · next unbound => rw [bound] at unbound; cases unbound
  · next next' same => rw [bound] at same; cases same; rfl
  · next value notVar same => rw [bound] at same; cases same; exact absurd rfl (notVar next)

theorem chase_of_rigid {σ : Subst} (acyclic : Acyclic σ) {name : Var} {value : Atom}
    (bound : σ name = some value) (rigid : Rigid value) : chase σ acyclic name = value := by
  rw [chase, WellFounded.fix_eq]
  split
  · next unbound => rw [bound] at unbound; cases unbound
  · next next same => rw [bound] at same; cases same; exact absurd rfl (rigid next)
  · next value' _ same => rw [bound] at same; cases same; rfl

/-- The chase ends at an unbound variable or at a rigid term. -/
theorem chase_spec {σ : Subst} (acyclic : Acyclic σ) (name : Var) :
    (∃ other, chase σ acyclic name = .var other ∧ σ other = none) ∨
      Rigid (chase σ acyclic name) := by
  refine acyclic.induction (C := fun name =>
    (∃ other, chase σ acyclic name = .var other ∧ σ other = none) ∨
      Rigid (chase σ acyclic name)) name ?_
  intro name ih
  cases bound : σ name with
  | none => exact .inl ⟨name, chase_of_none acyclic bound, bound⟩
  | some value =>
    by_cases isVar : ∃ next, value = .var next
    · obtain ⟨next, rfl⟩ := isVar
      rw [chase_of_var acyclic bound]
      exact ih next ⟨.var next, bound, List.mem_singleton_self next⟩
    · have rigid : Rigid value := fun next same => isVar ⟨next, same⟩
      rw [chase_of_rigid acyclic bound rigid]
      exact .inr rigid

theorem materialize_chase {σ : Subst} (acyclic : Acyclic σ) (name : Var) :
    subst (resolution σ acyclic) (chase σ acyclic name) =
      subst (resolution σ acyclic) (.var name) := by
  refine acyclic.induction (C := fun name =>
    subst (resolution σ acyclic) (chase σ acyclic name) =
      subst (resolution σ acyclic) (.var name)) name ?_
  intro name ih
  cases bound : σ name with
  | none => rw [chase_of_none acyclic bound]
  | some value =>
    by_cases isVar : ∃ next, value = .var next
    · obtain ⟨next, rfl⟩ := isVar
      rw [chase_of_var acyclic bound, ih next ⟨.var next, bound, List.mem_singleton_self next⟩,
        subst_resolution_of_bound σ acyclic bound]
    · rw [chase_of_rigid acyclic bound (fun next same => isVar ⟨next, same⟩),
        subst_resolution_of_bound σ acyclic bound]

/-- **The observed root materializes as the term.** -/
theorem materialize_observeRoot (σ : Subst) (acyclic : Acyclic σ) (atom : Atom) :
    subst (resolution σ acyclic) (observeRoot σ acyclic atom) = subst (resolution σ acyclic) atom := by
  cases atom with
  | var name => exact materialize_chase acyclic name
  | symbol name => rfl
  | grounded value => rfl
  | expression atoms => rfl

/-- The observed root is an unbound variable or rigid. -/
theorem observeRoot_spec (σ : Subst) (acyclic : Acyclic σ) (atom : Atom) :
    (∃ other, observeRoot σ acyclic atom = .var other ∧ σ other = none) ∨
      Rigid (observeRoot σ acyclic atom) := by
  cases atom with
  | var name => exact chase_spec acyclic name
  | symbol name => exact .inr (rigid_symbol name)
  | grounded value => exact .inr (rigid_grounded value)
  | expression atoms => exact .inr (rigid_expression atoms)

/-- An observed variable root is unbound and is the materialization. -/
theorem materialize_eq_of_observeRoot_var (σ : Subst) (acyclic : Acyclic σ) {atom : Atom}
    {other : Var} (same : observeRoot σ acyclic atom = .var other) :
    σ other = none ∧ subst (resolution σ acyclic) atom = .var other := by
  rcases observeRoot_spec σ acyclic atom with ⟨other', same', unbound⟩ | rigid
  · rw [same] at same'
    cases same'
    refine ⟨unbound, ?_⟩
    rw [← materialize_observeRoot σ acyclic atom, same,
      subst_resolution_of_unbound σ acyclic unbound]
  · exact absurd same (rigid other)

/-- **What the root shows is the root of the materialization.** -/
theorem root_materialize (σ : Subst) (acyclic : Acyclic σ) (atom : Atom) :
    root (subst (resolution σ acyclic) atom) = root (observeRoot σ acyclic atom) := by
  rcases observeRoot_spec σ acyclic atom with ⟨other, same, _⟩ | rigid
  · rw [(materialize_eq_of_observeRoot_var σ acyclic same).2, same]
  · rw [← materialize_observeRoot σ acyclic atom]
    exact root_subst_of_rigid _ rigid

/-- **Root observation.** When the root a store shows for a term is an unbound variable or a
ground term, that root is the term's materialization. -/
theorem materialize_eq_observeRoot (σ : Subst) (acyclic : Acyclic σ) (atom : Atom)
    (settled : (∃ other, observeRoot σ acyclic atom = .var other) ∨
      vars (observeRoot σ acyclic atom) = []) :
    subst (resolution σ acyclic) atom = observeRoot σ acyclic atom := by
  rcases settled with ⟨other, same⟩ | ground
  · rw [(materialize_eq_of_observeRoot_var σ acyclic same).2, same]
  · rw [← materialize_observeRoot σ acyclic atom]
    exact subst_of_vars_eq_nil _ _ ground

/-! ## Forwarding -/

/-- `τ` keeps every binding of `σ`: the store only grew. -/
def Extends (σ τ : Subst) : Prop := ∀ name value, σ name = some value → τ name = some value

/-- **Forwarding.** Reading under a store that extends `σ` sees through `σ`'s
materialization: a term may be passed on as it stands and read later. -/
theorem materialize_forward {σ τ : Subst} (acyclicσ : Acyclic σ) (acyclicτ : Acyclic τ)
    (grows : Extends σ τ) (atom : Atom) :
    subst (resolution τ acyclicτ) (subst (resolution σ acyclicσ) atom) =
      subst (resolution τ acyclicτ) atom := by
  have onVar : ∀ name, subst (resolution τ acyclicτ) (subst (resolution σ acyclicσ) (.var name)) =
      subst (resolution τ acyclicτ) (.var name) := by
    intro name
    refine acyclicσ.induction (C := fun name =>
      subst (resolution τ acyclicτ) (subst (resolution σ acyclicσ) (.var name)) =
        subst (resolution τ acyclicτ) (.var name)) name ?_
    intro name ih
    cases bound : σ name with
    | none => rw [subst_resolution_of_unbound σ acyclicσ bound]
    | some value =>
      rw [subst_resolution_of_bound σ acyclicσ bound,
        subst_resolution_of_bound τ acyclicτ (grows name value bound), subst_subst]
      apply (subst_eq_iff_on_vars _ _ value).mpr
      intro other occurs
      rw [← subst_subst]
      exact ih other ⟨value, bound, occurs⟩
  rw [subst_subst]
  apply (subst_eq_iff_on_vars _ _ atom).mpr
  intro name _
  rw [← subst_subst]
  exact onVar name

namespace Controls

/-! ### Value forms -/

/-- An internal tag: a grounded atom. -/
def tagValue (name : String) : GroundedValue := .custom "tag" name

/-- Forms of the controls: every expression headed by the list tag is a list, and
`(prolog:compound body)` is a value exactly when `body` is a compound term. -/
def forms : ValueForms where
  tagged value _ := decide (value = tagValue "list")
  special name := decide (name = "prolog:compound")
  specialForm _ rest := match rest with
    | [.expression (.symbol _ :: _)] => true
    | _ => false

def call (head : String) (arguments : List Atom) : Atom := .expression (.symbol head :: arguments)

/-- Binds `s` and `h` to lists and `f` to the list tag. -/
def bindings : Subst := fun name =>
  if name = "s" then some (.expression [.grounded (tagValue "list"), .symbol "a"])
  else if name = "h" then some (.expression [.grounded (tagValue "list")])
  else if name = "f" then some (.grounded (tagValue "list"))
  else if name = "b" then some (call "f" [.symbol "a"])
  else if name = "x" then some (call "foo" [.symbol "a"])
  else none

/-- Positive: `(op $s $h)` is a call, before and after its arguments are bound to lists. -/
theorem ordinary_head_stays_call :
    forms.headForbidsValue (call "op" [.var "s", .var "h"]) = true ∧
      forms.immediate (call "op" [.var "s", .var "h"]) = false ∧
      forms.immediate (subst bindings (call "op" [.var "s", .var "h"])) = false := by
  decide

/-- A variable head can become a value: `($f a)` is a call while `$f` is unbound and a list
once `$f` is the list tag. The test declines it. -/
theorem variable_head_becomes_value :
    forms.headForbidsValue (.expression [.var "f", .symbol "a"]) = false ∧
      forms.immediate (.expression [.var "f", .symbol "a"]) = false ∧
      forms.immediate (subst bindings (.expression [.var "f", .symbol "a"])) = true := by
  decide

/-- A special head with a variable argument: `(prolog:compound $b)` is not a value while `$b`
is unbound, and is one once `$b` is a compound term. The test declines it. -/
theorem special_head_argument_decides :
    forms.headForbidsValue (call "prolog:compound" [.var "b"]) = false ∧
      forms.immediate (call "prolog:compound" [.var "b"]) = false ∧
      forms.immediate (subst bindings (call "prolog:compound" [.var "b"])) = true := by
  decide

/-- A whole variable is a value as it stands and a call once bound to `(foo a)`: kind and
length are kept only by rigid terms. The test declines it. -/
theorem variable_becomes_call :
    forms.headForbidsValue (.var "x") = false ∧ forms.immediate (.var "x") = true ∧
      forms.immediate (subst bindings (.var "x")) = false := by
  decide

/-! ### Stores -/

/-- The store `$x ↦ (f $y)`, `$y ↦ $z`, `$z` unbound. -/
def chain : Subst := fun name =>
  if name = "x" then some (call "f" [.var "y"])
  else if name = "y" then some (.var "z")
  else none

theorem chain_acyclic : Acyclic chain :=
  acyclic_of_rank (fun name => if name = "x" then 2 else if name = "y" then 1 else 0)
    fun name value later bound occurs => by
      unfold chain at bound
      split_ifs at bound with isX isY
      · cases bound
        subst isX
        simp [call, vars, vars.varsList] at occurs
        subst occurs
        decide
      · cases bound
        subst isY
        simp [vars] at occurs
        subst occurs
        decide

/-- Positive: `(g $x)` materializes as `(g (f $z))`, and materializing that again changes
nothing. -/
theorem chain_materializes :
    subst (resolution chain chain_acyclic) (call "g" [.var "x"]) = call "g" [call "f" [.var "z"]] ∧
      subst (resolution chain chain_acyclic)
          (subst (resolution chain chain_acyclic) (call "g" [.var "x"])) =
        subst (resolution chain chain_acyclic) (call "g" [.var "x"]) := by
  have unboundZ : chain "z" = none := by decide
  have boundY : chain "y" = some (.var "z") := by decide
  have boundX : chain "x" = some (call "f" [.var "y"]) := by decide
  refine ⟨?_, materialize_idempotent _ _ _⟩
  have materializeX :
      subst (resolution chain chain_acyclic) (.var "x") = call "f" [.var "z"] := by
    rw [subst_resolution_of_bound chain chain_acyclic boundX]
    simp only [call]
    rw [subst_expression]
    simp only [List.map_cons, List.map_nil]
    rw [subst_resolution_of_bound chain chain_acyclic boundY,
      subst_resolution_of_unbound chain chain_acyclic unboundZ]
    rfl
  simp only [call] at materializeX ⊢
  rw [subst_expression]
  simp only [List.map_cons, List.map_nil, materializeX]
  rfl

/-- Positive: the root `$x` shows is `(f $y)`, read without materializing `$y`; the root `$y`
shows is the unbound `$z`, which is `$y`'s materialization. -/
theorem chain_roots :
    observeRoot chain chain_acyclic (.var "x") = call "f" [.var "y"] ∧
      root (subst (resolution chain chain_acyclic) (.var "x")) = .expression 2 ∧
      observeRoot chain chain_acyclic (.var "y") = .var "z" ∧
      subst (resolution chain chain_acyclic) (.var "y") = .var "z" := by
  have unboundZ : chain "z" = none := by decide
  have boundY : chain "y" = some (.var "z") := by decide
  have boundX : chain "x" = some (call "f" [.var "y"]) := by decide
  have rootX : observeRoot chain chain_acyclic (.var "x") = call "f" [.var "y"] :=
    chase_of_rigid chain_acyclic boundX (rigid_expression _)
  have rootY : observeRoot chain chain_acyclic (.var "y") = .var "z" := by
    show chase chain chain_acyclic "y" = .var "z"
    rw [chase_of_var chain_acyclic boundY, chase_of_none chain_acyclic unboundZ]
  refine ⟨rootX, ?_, rootY, (materialize_eq_of_observeRoot_var chain chain_acyclic rootY).2⟩
  rw [root_materialize, rootX]
  rfl

/-- **Forwarding needs an extension.** After `$x ↦ a` is dropped and `$x ↦ b` bound, the new
store does not extend the old one, and reading the old materialization of `$x` gives `a` where
reading `$x` gives `b`. -/
theorem forward_needs_extension :
    let before : Subst := fun name => if name = "x" then some (.symbol "a") else none
    let after : Subst := fun name => if name = "x" then some (.symbol "b") else none
    ∃ (acyclicBefore : Acyclic before) (acyclicAfter : Acyclic after),
      ¬ Extends before after ∧
        subst (resolution after acyclicAfter) (subst (resolution before acyclicBefore) (.var "x")) ≠
          subst (resolution after acyclicAfter) (.var "x") := by
  intro before after
  have groundBefore : ∀ name value, before name = some value → vars value = [] := by
    intro name value bound
    simp only [before] at bound
    split_ifs at bound
    cases bound
    rfl
  have groundAfter : ∀ name value, after name = some value → vars value = [] := by
    intro name value bound
    simp only [after] at bound
    split_ifs at bound
    cases bound
    rfl
  refine ⟨acyclic_of_ground groundBefore, acyclic_of_ground groundAfter, ?_, ?_⟩
  · intro grows
    have := grows "x" (.symbol "a") (by simp [before])
    simp [after] at this
  · rw [subst_resolution_of_bound before _ (show before "x" = some (.symbol "a") by simp [before]),
      subst_resolution_of_bound after _ (show after "x" = some (.symbol "b") by simp [after])]
    simp [subst]

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.ReadbackElision
