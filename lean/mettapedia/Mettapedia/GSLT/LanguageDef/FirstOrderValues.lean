module

public import Mettapedia.GSLT.LanguageDef.TermValues
public import Mettapedia.Logic.LP.ContextualGuardVariants
public import Mettapedia.Logic.LP.MutualInstantiation

/-!
# What the values of first-order terms show

For terms of first order, with substitutions as stores (`substitutionValues`), a term has one value
in each solution of the store, and what can be said about values can be read off the store itself.
This module proves that the three notions of `TermValues` that a machine has to test are then tests
that everybody would write down, neither weaker nor stricter.

## What is proved

* `substitution_reads_iff`: a term has in all solutions the values of a template over some parts, if
  and only if it looks like this in the store.
* `substitution_free_iff`: some terms are free beside others, if and only if they are unbound
  variables, no two the same, that occur in none of the others.
* `substitution_sameValues_iff`: two stores say the same about some terms, if and only if what each
  makes of them is an instance of what the other makes of them, by one substitution for all.
* `substitution_seen_iff`: whoever sees the values of some terms sees them up to the names of their
  variables, no more and no less.
* `TermValues.SameValues.read_eq`, `TermValues.SameValues.reads_value`: a function that reads its
  arguments through the store, and does not see the names of variables, comes out the same in two
  such stores, and what it gives says the same again.

## What is not covered

Functions that see names: an order of unbound variables, or their printed form. And terms that are
infinite: the unifier has the occurs check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DestinationPassing

open DefunctionalizedEquationBodies
open Mettapedia.Logic.LP
open CompiledTwoSidedHeadProgram
open UnificationRenaming (rename)
open VariantMatching (Occurs VariantBatch)

universe r

section Lists

variable {α β : Type*}

private theorem map_eq_self {f : α → α} {l : List α} : l.map f = l ↔ ∀ x ∈ l, f x = x := by
  conv_lhs => rhs; rw [← List.map_id l]
  exact List.map_inj_left

private theorem exists_map_of_forall {f : α → β} {l : List β} (all : ∀ y ∈ l, ∃ x, f x = y) :
    ∃ xs : List α, l = xs.map f := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons y l ih =>
      obtain ⟨x, rfl⟩ := all y (List.mem_cons_self ..)
      obtain ⟨xs, rfl⟩ := ih fun y member => all y (List.mem_cons_of_mem _ member)
      exact ⟨x :: xs, rfl⟩

private theorem exists_partner {R : α → β → Prop} {l : List α} {l' : List β}
    (paired : List.Forall₂ R l l') {x : α} (member : x ∈ l) : ∃ y ∈ l', R x y := by
  induction paired with
  | nil => cases member
  | cons first _ ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, List.mem_cons_self .., first⟩
      · obtain ⟨y, inside, related⟩ := ih member
        exact ⟨y, List.mem_cons_of_mem _ inside, related⟩

end Lists

/-! ## Substitutions -/

section Substitutions

variable {σ : LPSignature.{0, 0, r, 0}} [DecidableEq σ.vars] {θ θ' : Subst σ}

/-- A variable occurs in an instance of a template, if it occurs in what one of its slots stands
for. -/
theorem mem_freeVars_instantiate_iff {Slot : Type} [DecidableEq Slot] {frame : Slot → Term σ}
    {pattern : HeadPattern σ Slot} {x : σ.vars} : x ∈ (instantiate frame pattern).freeVars ↔
      ∃ i ∈ pattern.freeVars, x ∈ (frame i).freeVars := by
  induction pattern with
  | var slot =>
      constructor
      · exact fun member => ⟨slot, Term.mem_freeVars_var.mpr rfl, member⟩
      · rintro ⟨i, inside, member⟩
        obtain rfl := Term.mem_freeVars_var.mp inside
        exact member
  | const value =>
      constructor
      · exact fun member => absurd member Term.not_mem_freeVars_const
      · rintro ⟨i, inside, -⟩
        exact absurd inside Term.not_mem_freeVars_const
  | app function children ih =>
      constructor
      · intro member
        obtain ⟨j, inside⟩ := Term.mem_freeVars_app.mp member
        obtain ⟨i, occurs, there⟩ := (ih j).mp inside
        exact ⟨i, Term.mem_freeVars_app.mpr ⟨j, occurs⟩, there⟩
      · rintro ⟨i, inside, member⟩
        obtain ⟨j, occurs⟩ := Term.mem_freeVars_app.mp inside
        exact Term.mem_freeVars_app.mpr ⟨j, (ih j).mpr ⟨i, occurs, member⟩⟩

omit [DecidableEq σ.vars] in
theorem map_absorbs {δ : Subst σ} (absorbs : δ.Absorbs θ) (ts : List (Term σ)) :
    (ts.map θ.applyTerm).map δ.applyTerm = ts.map δ.applyTerm := by
  rw [List.map_map]
  exact List.map_congr_left fun t _ => absorbs.applyTerm t

omit [DecidableEq σ.vars] in
theorem map_comp (δ θ : Subst σ) (ts : List (Term σ)) :
    ts.map (δ ∘ₛ θ).applyTerm = (ts.map θ.applyTerm).map δ.applyTerm := by
  rw [List.map_map]
  exact List.map_congr_left fun t _ => Subst.applyTerm_comp δ θ t

omit [DecidableEq σ.vars] in
/-- A renaming is a substitution. -/
theorem exists_renaming (names : σ.vars → σ.vars) :
    ∃ ν : Subst σ, (∀ x, ν x = .var (names x)) ∧ ∀ t, rename names t = ν.applyTerm t :=
  ⟨fun x => .var (names x), fun _ => rfl, fun _ => rfl⟩

/-- Two lists of terms that are instances of each other are the same but for the names of the
variables. -/
theorem variantBatch_of_instances {ps qs : List (Term σ)} {forward backward : Subst σ}
    (advanced : ps.map forward.applyTerm = qs) (recovered : qs.map backward.applyTerm = ps) :
    VariantBatch ps qs := by
  subst advanced
  have undo : ∀ p ∈ ps, backward.applyTerm (forward.applyTerm p) = p := by
    rw [List.map_map] at recovered
    exact map_eq_self.mp recovered
  refine ⟨MutualInstantiation.variableImage forward, ?_, List.map_congr_left fun p member =>
    MutualInstantiation.rename_of_retraction forward backward p (undo p member)⟩
  rintro x ⟨p, inP, occursP⟩ y ⟨q, inQ, occursQ⟩ same
  have first := MutualInstantiation.variable_images_retract forward backward p (undo p inP) x occursP
  have second :=
    MutualInstantiation.variable_images_retract forward backward q (undo q inQ) y occursQ
  exact first.symm.trans
    ((congrArg (MutualInstantiation.variableImage backward) same).trans second)

/-- And the names can be changed back. -/
theorem instances_of_variantBatch {ps qs : List (Term σ)} (variant : VariantBatch ps qs) :
    (∃ forward : Subst σ, ps.map forward.applyTerm = qs) ∧
      ∃ backward : Subst σ, qs.map backward.applyTerm = ps := by
  classical
  obtain ⟨names, injective, rfl⟩ := variant
  obtain ⟨ν, images, renames⟩ := exists_renaming (σ := σ) names
  have forward : ps.map ν.applyTerm = ps.map (rename names) :=
    List.map_congr_left fun p _ => (renames p).symm
  obtain ⟨back, isBack⟩ : ∃ back : Subst σ, ∀ x, Occurs ps x → back (names x) = .var x := by
    refine ⟨fun y => if there : ∃ x, Occurs ps x ∧ names x = y then .var there.choose
      else .var y, fun x occurs => ?_⟩
    have there : ∃ x', Occurs ps x' ∧ names x' = names x := ⟨x, occurs, rfl⟩
    refine (dite_eq_left there).trans ?_
    exact congrArg Term.var (injective there.choose_spec.1 occurs there.choose_spec.2)
  refine ⟨⟨ν, forward⟩, back, ?_⟩
  rw [← forward, ← map_comp]
  refine map_eq_self.mpr fun p member => Subst.applyTerm_eq_self fun x occurs => ?_
  rw [Subst.comp_apply, images, Subst.applyTerm_var]
  exact isBack x ⟨p, member, occurs⟩

/-- Some variables, all different, can be given any values, and the others keep theirs. -/
theorem exists_override (δ : Subst σ) (xs : List σ.vars) (distinct : xs.Nodup) :
    ∀ l : List (Term σ), l.length = xs.length →
      ∃ δ' : Subst σ, (∀ y, y ∉ xs → δ' y = δ y) ∧ xs.map δ' = l := by
  induction xs with
  | nil =>
      intro l length
      obtain rfl := List.length_eq_zero_iff.mp length
      exact ⟨δ, fun _ _ => rfl, rfl⟩
  | cons x xs ih =>
      intro l length
      cases l with
      | nil => cases length
      | cons t l =>
          obtain ⟨new, others⟩ := List.nodup_cons.mp distinct
          obtain ⟨δ', same, values⟩ := ih others l (Nat.succ.inj length)
          obtain ⟨δ'', here, elsewhere⟩ : ∃ δ'' : Subst σ, δ'' x = t ∧ ∀ y, y ≠ x → δ'' y = δ' y :=
            ⟨fun y => if y = x then t else δ' y, ite_eq_left rfl, fun y other => ite_eq_right other⟩
          refine ⟨δ'', fun y away => ?_, ?_⟩
          · rw [List.mem_cons, not_or] at away
            exact (elsewhere y away.1).trans (same y away.2)
          · refine List.cons_eq_cons.mpr ⟨here, Eq.trans ?_ values⟩
            exact List.map_congr_left fun y inside => elsewhere y fun same => new (same ▸ inside)

/-- **Which terms may have any values together, whatever some others are**, among the instances of an
idempotent substitution: unbound variables, no two the same, that occur in none of the others. -/
theorem instances_free_iff {name : ℕ → σ.vars} (injective : Function.Injective name)
    (idempotent : θ.Absorbs θ) {outs : List (Term σ)} {others : Set (Term σ)} :
    (∀ δ : Subst σ, δ.Absorbs θ → ∀ l : List (Term σ), l.length = outs.length →
      ∃ δ' : Subst σ, δ'.Absorbs θ ∧ (∀ t ∈ others, δ'.applyTerm t = δ.applyTerm t) ∧
        outs.map δ'.applyTerm = l) ↔
      ∃ xs : List σ.vars, outs.map θ.applyTerm = xs.map Term.var ∧ xs.Nodup ∧
        ∀ t ∈ others, ∀ x ∈ xs, x ∉ (θ.applyTerm t).freeVars := by
  constructor
  · intro free
    -- One instance in which the terms are different variables shows what they are.
    obtain ⟨δ, absorbs, -, values⟩ := free θ idempotent
      ((List.range outs.length).map fun i => Term.var (name i))
      ((List.length_map ..).trans List.length_range)
    have unbound : ∀ t ∈ outs.map θ.applyTerm, ∃ x, Term.var x = t := by
      intro t member
      have image : δ.applyTerm t ∈ (List.range outs.length).map fun i => Term.var (name i) := by
        rw [← values, ← map_absorbs absorbs]
        exact List.mem_map_of_mem member
      obtain ⟨i, -, same⟩ := List.mem_map.mp image
      cases t with
      | var x => exact ⟨x, rfl⟩
      | const c => cases same
      | app f ts => cases same
    obtain ⟨xs, shape⟩ := exists_map_of_forall unbound
    have images : ∀ {δ : Subst σ} {l : List (Term σ)}, δ.Absorbs θ →
        outs.map δ.applyTerm = l → xs.map δ = l := fun absorbs values => by
      rw [← values, ← map_absorbs absorbs, shape, List.map_map]
      rfl
    refine ⟨xs, shape, ?_, fun t other x member occurs => ?_⟩
    · refine List.Nodup.of_map δ ?_
      rw [images absorbs values]
      exact List.Nodup.map (fun i j same => injective (Term.var.inj same)) List.nodup_range
    · -- Another instance, in which the variable `x` is something else, but `t` is as it was.
      obtain ⟨c, different⟩ : ∃ c : Term σ, c ≠ .var x := by
        by_cases first : name 0 = x
        · refine ⟨.var (name 1), fun same => ?_⟩
          exact absurd (injective ((Term.var.inj same).trans first.symm)) Nat.one_ne_zero
        · exact ⟨.var (name 0), fun same => first (Term.var.inj same)⟩
      obtain ⟨δ', absorbs', same, values'⟩ :=
        free θ idempotent (List.replicate outs.length c) List.length_replicate
      have fixed : δ' x = .var x := by
        refine Subst.var_fixed_of_applyTerm_eq_self (t := θ.applyTerm t) ?_ x occurs
        rw [absorbs'.applyTerm]
        exact same t other
      have image : δ' x ∈ List.replicate outs.length c := by
        rw [← images absorbs' values']
        exact List.mem_map_of_mem member
      exact different ((List.eq_of_mem_replicate image).symm.trans fixed)
  · rintro ⟨xs, shape, distinct, apart⟩ δ absorbs l length
    have lengths : l.length = xs.length := by
      rw [length, ← List.length_map (f := θ.applyTerm), shape, List.length_map]
    obtain ⟨δ', same, values⟩ := exists_override δ xs distinct l lengths
    refine ⟨δ' ∘ₛ θ, Subst.comp_absorbs idempotent, fun t other => ?_, ?_⟩
    · rw [Subst.applyTerm_comp, ← absorbs.applyTerm t]
      exact Subst.applyTerm_congr fun x occurs => same x fun member => apart t other x member occurs
    · rw [map_comp, shape, List.map_map]
      exact values

omit [DecidableEq σ.vars] in
/-- **The instances of two idempotent substitutions agree on some pairs of terms, if and only if
each makes of the terms an instance of what the other makes of them**, by one substitution for all
pairs. -/
theorem instances_agree_iff (idempotent : θ.Absorbs θ) (idempotent' : θ'.Absorbs θ')
    {pairs : Term σ → Term σ → Prop} :
    ((∀ δ : Subst σ, δ.Absorbs θ → ∃ δ' : Subst σ, δ'.Absorbs θ' ∧
        ∀ t t', pairs t t' → δ.applyTerm t = δ'.applyTerm t') ∧
      ∀ δ' : Subst σ, δ'.Absorbs θ' → ∃ δ : Subst σ, δ.Absorbs θ ∧
        ∀ t t', pairs t t' → δ.applyTerm t = δ'.applyTerm t') ↔
      (∃ ρ : Subst σ, ∀ t t', pairs t t' → ρ.applyTerm (θ.applyTerm t) = θ'.applyTerm t') ∧
        ∃ ρ : Subst σ, ∀ t t', pairs t t' → ρ.applyTerm (θ'.applyTerm t') = θ.applyTerm t := by
  constructor
  · rintro ⟨forth, back⟩
    obtain ⟨δ, absorbs, agree⟩ := back θ' idempotent'
    obtain ⟨δ', absorbs', agree'⟩ := forth θ idempotent
    exact ⟨⟨δ, fun t t' paired => (absorbs.applyTerm t).trans (agree t t' paired)⟩,
      δ', fun t t' paired => (absorbs'.applyTerm t').trans (agree' t t' paired).symm⟩
  · rintro ⟨⟨ρ, forward⟩, ρ', backward⟩
    constructor
    · intro δ absorbs
      refine ⟨(δ ∘ₛ ρ') ∘ₛ θ', Subst.comp_absorbs idempotent', fun t t' paired => ?_⟩
      rw [Subst.applyTerm_comp, Subst.applyTerm_comp, backward t t' paired, absorbs.applyTerm]
    · intro δ absorbs
      refine ⟨(δ ∘ₛ ρ) ∘ₛ θ, Subst.comp_absorbs idempotent, fun t t' paired => ?_⟩
      rw [Subst.applyTerm_comp, Subst.applyTerm_comp, forward t t' paired, absorbs.applyTerm]

/-- **Two idempotent substitutions have the same instances on some terms, if and only if they make
the same of them up to the names of variables.** -/
theorem instances_seen_iff (idempotent : θ.Absorbs θ) (idempotent' : θ'.Absorbs θ')
    {ts ts' : List (Term σ)} :
    ({l | ∃ δ : Subst σ, δ.Absorbs θ ∧ ts.map δ.applyTerm = l} =
      {l | ∃ δ : Subst σ, δ.Absorbs θ' ∧ ts'.map δ.applyTerm = l}) ↔
      VariantBatch (ts.map θ.applyTerm) (ts'.map θ'.applyTerm) := by
  constructor
  · intro same
    have here : ts.map θ.applyTerm ∈ {l | ∃ δ : Subst σ, δ.Absorbs θ ∧ ts.map δ.applyTerm = l} :=
      ⟨θ, idempotent, rfl⟩
    have there : ts'.map θ'.applyTerm ∈
        {l | ∃ δ : Subst σ, δ.Absorbs θ' ∧ ts'.map δ.applyTerm = l} := ⟨θ', idempotent', rfl⟩
    rw [same] at here
    rw [← same] at there
    obtain ⟨δ', absorbs', back⟩ := here
    obtain ⟨δ, absorbs, forth⟩ := there
    exact variantBatch_of_instances ((map_absorbs absorbs ts).trans forth)
      ((map_absorbs absorbs' ts').trans back)
  · intro variant
    obtain ⟨⟨ρ, forward⟩, ρ', backward⟩ := instances_of_variantBatch variant
    ext l
    constructor
    · rintro ⟨δ, absorbs, rfl⟩
      refine ⟨(δ ∘ₛ ρ') ∘ₛ θ', Subst.comp_absorbs idempotent', ?_⟩
      rw [map_comp, map_comp, backward, map_absorbs absorbs]
    · rintro ⟨δ, absorbs, rfl⟩
      refine ⟨(δ ∘ₛ ρ) ∘ₛ θ, Subst.comp_absorbs idempotent, ?_⟩
      rw [map_comp, map_comp, forward, map_absorbs absorbs]

end Substitutions

/-! ## What the store of substitutions shows -/

section SubstitutionStore

variable {σ : LPSignature.{0, 0, r, 0}}
variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable {name : ℕ → σ.vars} {Op : Type} {injective : Function.Injective name}
  {prim : Op → List (Term σ) → Subst σ × ℕ → Option (Term σ)}
  {test : Op → List (Term σ) → Subst σ × ℕ → Option Bool}

/-- **A term is read as the template `p` over the terms `parts`** in the store, if and only if it
has these values in all solutions. -/
theorem substitution_reads_iff {store : Subst σ × ℕ} (idempotent : store.1.Absorbs store.1)
    {t : Term σ} {k : ℕ} {p : HeadPattern σ (Fin k)} {parts : Fin k → Term σ} :
    (∀ δ ∈ (substitutionExact name prim test).solutions store,
      (substitutionValues prim test injective).value δ t =
        (substitutionValues prim test injective).inst p fun i =>
          (substitutionValues prim test injective).value δ (parts i)) ↔
      store.1.applyTerm t = store.1.applyTerm (instantiate parts p) := by
  have plain : (∀ δ : Subst σ, δ.Absorbs store.1 →
      δ.applyTerm t = δ.applyTerm (instantiate parts p)) ↔
        store.1.applyTerm t = store.1.applyTerm (instantiate parts p) := by
    constructor
    · exact fun same => same store.1 idempotent
    · intro same δ absorbs
      rw [← absorbs.applyTerm t, same, absorbs.applyTerm]
  refine Iff.trans (forall_congr' fun δ => imp_congr_right fun _ => ?_) plain
  exact ⟨fun same => same.trans (applyTerm_instantiate _ parts p).symm,
    fun same => same.trans (applyTerm_instantiate _ parts p)⟩

/-- **Which terms may still have any values**: unbound variables, no two the same, that occur in
none of the others. -/
theorem substitution_free_iff {store : Subst σ × ℕ} (idempotent : store.1.Absorbs store.1)
    {outs : List (Term σ)} {others : Set (Term σ)} :
    (substitutionValues prim test injective).Free store outs others ↔
      ∃ xs : List σ.vars, outs.map store.1.applyTerm = xs.map Term.var ∧ xs.Nodup ∧
        ∀ t ∈ others, ∀ x ∈ xs, x ∉ (store.1.applyTerm t).freeVars :=
  instances_free_iff injective idempotent

/-- **Two stores say the same about some terms, if and only if what they make of them differs only
in names**: each makes of them an instance of what the other makes of them, by one substitution for
all these terms. -/
theorem substitution_sameValues_iff {store store' : Subst σ × ℕ}
    (good : (substitutionValues prim test injective).Good store)
    (good' : (substitutionValues prim test injective).Good store')
    {pairs : Term σ → Term σ → Prop}
    (known : ∀ t t', pairs t t' → (substitutionValues prim test injective).Knows store t ∧
      (substitutionValues prim test injective).Knows store' t') :
    (substitutionValues prim test injective).SameValues store store' pairs ↔
      (∃ ρ : Subst σ, ∀ t t', pairs t t' →
        ρ.applyTerm (store.1.applyTerm t) = store'.1.applyTerm t') ∧
      ∃ ρ : Subst σ, ∀ t t', pairs t t' →
        ρ.applyTerm (store'.1.applyTerm t') = store.1.applyTerm t := by
  have plain := instances_agree_iff (pairs := pairs) good.1 good'.1
  constructor
  · intro same
    refine plain.mp ⟨fun δ absorbs => ?_, fun δ absorbs => ?_⟩
    · obtain ⟨δ', inside, agree⟩ := same.forth δ absorbs
      exact ⟨δ', inside, fun _ _ paired => agree paired⟩
    · obtain ⟨δ', inside, agree⟩ := same.back δ absorbs
      exact ⟨δ', inside, fun _ _ paired => agree paired⟩
  · intro both
    obtain ⟨forth, back⟩ := plain.mpr both
    refine ⟨good, good', fun paired => (known _ _ paired).1, fun paired => (known _ _ paired).2,
      fun δ absorbs => ?_, fun δ absorbs => ?_⟩
    · obtain ⟨δ', inside, agree⟩ := forth δ absorbs
      exact ⟨δ', inside, fun paired => agree _ _ paired⟩
    · obtain ⟨δ', inside, agree⟩ := back δ absorbs
      exact ⟨δ', inside, fun paired => agree _ _ paired⟩

/-- **Whoever sees the values of some terms sees them up to the names of their variables**, no more
and no less. -/
theorem substitution_seen_iff {store store' : Subst σ × ℕ} (idempotent : store.1.Absorbs store.1)
    (idempotent' : store'.1.Absorbs store'.1) {ts ts' : List (Term σ)} :
    (substitutionValues prim test injective).seen ts store =
        (substitutionValues prim test injective).seen ts' store' ↔
      VariantBatch (ts.map store.1.applyTerm) (ts'.map store'.1.applyTerm) :=
  instances_seen_iff idempotent idempotent'

/-! ## Functions that do not see names -/

section Readers

variable {store store' : Subst σ × ℕ} {pairs : Term σ → Term σ → Prop} {args args' : List (Term σ)}

/-- The arguments, read through the two stores, differ only in names. -/
theorem TermValues.SameValues.variant
    (same : (substitutionValues prim test injective).SameValues store store' pairs)
    (paired : List.Forall₂ pairs args args') :
    VariantBatch (args.map store.1.applyTerm) (args'.map store'.1.applyTerm) :=
  (substitution_seen_iff same.good.1 same.good'.1).mp (same.seen paired)

/-- **A function that reads its arguments through the store and does not see names** comes out the
same in two stores that say the same. -/
theorem TermValues.SameValues.read_eq {α : Type} {read : List (Term σ) → α}
    (blind : ∀ ps qs, VariantBatch ps qs → read ps = read qs)
    (same : (substitutionValues prim test injective).SameValues store store' pairs)
    (paired : List.Forall₂ pairs args args') :
    read (args.map store.1.applyTerm) = read (args'.map store'.1.applyTerm) :=
  blind _ _ (same.variant paired)

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
/-- Two instances that agree on some terms agree on every term that is made of the same
variables. -/
theorem agree_on_built {θ θ' δ δ' : Subst σ} (absorbs : δ.Absorbs θ) (absorbs' : δ'.Absorbs θ')
    (values : args.map δ.applyTerm = args'.map δ'.applyTerm) {names : σ.vars → σ.vars}
    (renamed : (args.map θ.applyTerm).map (rename names) = args'.map θ'.applyTerm) {t : Term σ}
    (old : ∀ x ∈ t.freeVars, Occurs (args.map θ.applyTerm) x) :
    δ.applyTerm t = δ'.applyTerm (rename names t) := by
  obtain ⟨ν, -, renames⟩ := exists_renaming (σ := σ) names
  rw [renames, ← Subst.applyTerm_comp]
  have equal : (args.map θ.applyTerm).map δ.applyTerm =
      (args.map θ.applyTerm).map (δ' ∘ₛ ν).applyTerm := by
    rw [map_absorbs absorbs, map_comp, values, ← map_absorbs absorbs', ← renamed]
    exact congrArg (List.map δ'.applyTerm) (List.map_congr_left fun p _ => renames p)
  refine Subst.applyTerm_congr fun x occurs => ?_
  obtain ⟨p, listed, inside⟩ := old x occurs
  exact ContextualGuardVariants.bindings_agree_of_term_agreement
    (List.map_inj_left.mp equal p listed) x inside

/-- **A function that gives a term**, reads its arguments through the store, does not see names, and
makes no new variables: what it gives in two stores that say the same says the same again. -/
theorem TermValues.SameValues.reads_value {read : List (Term σ) → Option (Term σ)}
    (blind : ∀ ps (names : σ.vars → σ.vars), Set.InjOn names {x | Occurs ps x} →
      read (ps.map (rename names)) = (read ps).map (rename names))
    (old : ∀ ps t, read ps = some t → ∀ x ∈ t.freeVars, Occurs ps x)
    (same : (substitutionValues prim test injective).SameValues store store' pairs)
    (paired : List.Forall₂ pairs args args') :
    Option.Rel (fun t t' => (substitutionValues prim test injective).SameValues store store'
      fun u u' => pairs u u' ∨ u = t ∧ u' = t') (read (args.map store.1.applyTerm))
        (read (args'.map store'.1.applyTerm)) := by
  obtain ⟨names, injectiveOn, renamed⟩ := same.variant paired
  have both := blind _ names injectiveOn
  rw [renamed] at both
  rw [both]
  cases result : read (args.map store.1.applyTerm) with
  | none => exact .none
  | some t =>
      have oldVars := old _ t result
      have equal : ∀ {δ δ' : Subst σ}, (∀ {u u'}, pairs u u' → δ.applyTerm u = δ'.applyTerm u') →
          args.map δ.applyTerm = args'.map δ'.applyTerm := fun values => by
        clear injectiveOn renamed both result oldVars
        induction paired with
        | nil => rfl
        | cons first _ ih => rw [List.map_cons, List.map_cons, values first, ih]
      refine .some ⟨same.good, same.good', ?_, ?_, fun δ member => ?_, fun δ' member => ?_⟩
      · rintro u u' (paired' | ⟨rfl, rfl⟩)
        · exact same.known paired'
        · intro x occurs
          obtain ⟨_, listed, inside⟩ := oldVars x occurs
          obtain ⟨a, member, rfl⟩ := List.mem_map.mp listed
          obtain ⟨a', -, paired'⟩ := exists_partner paired member
          exact (AvoidsSupply.applyTerm name same.good.2 (same.known paired')) x inside
      · rintro u u' (paired' | ⟨rfl, rfl⟩)
        · exact same.known' paired'
        · intro y occurs
          obtain ⟨ν, -, renames⟩ := exists_renaming (σ := σ) names
          rw [renames] at occurs
          obtain ⟨x, before, image⟩ := Subst.mem_freeVars_applyTerm.mp occurs
          obtain ⟨p, listed, inside⟩ := oldVars x before
          have listed' : rename names p ∈ args'.map store'.1.applyTerm := by
            rw [← renamed]
            exact List.mem_map_of_mem listed
          obtain ⟨a', member', shape⟩ := List.mem_map.mp listed'
          obtain ⟨a, -, paired'⟩ := exists_partner paired.flip member'
          refine (AvoidsSupply.applyTerm name same.good'.2 (same.known' paired')) y ?_
          rw [shape, renames]
          exact Subst.mem_freeVars_applyTerm.mpr ⟨x, inside, image⟩
      · obtain ⟨δ', inside, values⟩ := same.forth δ member
        refine ⟨δ', inside, ?_⟩
        rintro u u' (paired' | ⟨rfl, rfl⟩)
        · exact values paired'
        · exact agree_on_built member inside (equal values) renamed oldVars
      · obtain ⟨δ, inside, values⟩ := same.back δ' member
        refine ⟨δ, inside, ?_⟩
        rintro u u' (paired' | ⟨rfl, rfl⟩)
        · exact values paired'
        · exact agree_on_built inside member (equal values) renamed oldVars

end Readers

end SubstitutionStore

end Mettapedia.GSLT.LanguageDef.DestinationPassing

/-! ## Axioms -/

#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.substitution_reads_iff
#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.substitution_free_iff
#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.substitution_sameValues_iff
#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.substitution_seen_iff
#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.TermValues.SameValues.read_eq
#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.TermValues.SameValues.reads_value
