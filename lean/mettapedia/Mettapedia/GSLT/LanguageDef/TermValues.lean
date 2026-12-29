module

public import Mettapedia.GSLT.LanguageDef.DestinationPassingRefinement

/-!
# The values of terms in a store

A store of a unifying machine is known by its solutions (`ExactStore`): the valuations that solve
all equations made so far. This module adds what a solution does to a term, namely to give it a
value, and what follows from that for the terms that are in use.

## The idea

What the search has learnt about some terms is the set of values that they may have together. A
closed term has one value, a free variable may have any, and two variables that were unified have
the same one, whatever it is. How a store writes this down, which variable points to which, and
which variables it has given out meanwhile, cannot be seen by anybody who only knows the terms.

So a store is described by what it says (`TermValues.Says`): seen from an earlier store `σ₀`, with
every solution of `σ₀` a frame of new variables may have exactly the values that a condition `E`
allows. This is kept up to date by every operation of the machine: a new frame, a unification, and
a whole call, of which only the result is known.

## What is proved

* `TermValues.Says.unify`: a unification adds its equation to the condition, and fails exactly when
  no value is left.
* `TermValues.says_enter`: entering a clause leaves exactly the values of its variables for which
  the head is the call. It fails exactly when there are none.
* `TermValues.Says.within`: what is found out by a call that is run in between, and only seen from
  outside, adds up with what was known before.
* `TermValues.says_unifyAll`: a store that has to say something may be made by unifying terms, if
  the equations have the right solutions.
* `TermValues.SameValues`: two stores that say the same about some terms, which may be written
  differently, go on saying the same: unifications come out alike, and new variables are new in
  both. Two stores that say the same of an earlier one say the same about all that it knew
  (`TermValues.Says.sameValues`), however they were made.
* `TermValues.Free`: terms that may still have any values, whatever some others are. New variables
  are free beside everything (`free_new`), and stay so as long as nothing is found out about them
  (`Free.after`, `Free.withNew`), so no test is needed for them.
* `substitutionValues`: terms of first order, with substitutions as stores and the general unifier,
  have such values: a solution of a store is an instance of it, and the value of a term is the term
  under this instance.

## What is assumed

`TermValues.fresh_free`: new variables may have any values, whatever the other terms are. And every
term belongs to one store: `Knows` says that its variables are none that the store has yet to give
out.

## What is not covered

Primitives and tests, and goals that wait for a variable: these can see more of a store than the
values of its terms, and it has to be said for each of them what it sees.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DestinationPassing

open DefunctionalizedEquationBodies

/-- **The values of terms under the solutions of an exact store.** `Good` is what a store has to be
beside being well-formed. `Knows σ t` says that the variables of `t` are not among those that `σ`
will give out as new ones. -/
structure TermValues {Term Store Op : Type} (L : TemplateLanguage Term)
    {S : StoreAlgebra Term Store Op} (X : ExactStore S) where
  Value : Type
  value : X.Valuation → Term → Value
  inst : {k : ℕ} → L.Tmpl k → (Fin k → Value) → Value
  Good : Store → Prop
  Knows : Store → Term → Prop
  solves_iff : ∀ {v : X.Valuation} {t u : Term}, X.solves v t u ↔ value v t = value v u
  value_inst : ∀ (v : X.Valuation) {k : ℕ} (t : L.Tmpl k) (frame : Fin k → Term),
    value v (L.inst t frame) = inst t fun i => value v (frame i)
  wellFormed : ∀ {σ : Store}, Good σ → X.WellFormed σ
  knows_inst : ∀ {σ : Store} {k : ℕ} (t : L.Tmpl k) {frame : Fin k → Term},
    (∀ i, Knows σ (frame i)) → Knows σ (L.inst t frame)
  unify_good : ∀ {t u : Term} {σ σ' : Store}, Good σ → Knows σ t → Knows σ u →
    S.unify t u σ = some σ' → Good σ' ∧ ∀ s, Knows σ s → Knows σ' s
  fresh_good : ∀ {σ : Store} (k : ℕ), Good σ → Good (S.fresh σ k).2 ∧
    (∀ i, Knows (S.fresh σ k).2 ((S.fresh σ k).1 i)) ∧ ∀ s, Knows σ s → Knows (S.fresh σ k).2 s
  fresh_free : ∀ {σ : Store} (k : ℕ) {v : X.Valuation}, Good σ → v ∈ X.solutions σ →
    ∀ f : Fin k → Value, ∃ v' ∈ X.solutions σ, (∀ s, Knows σ s → value v' s = value v s) ∧
      ∀ i, value v' ((S.fresh σ k).1 i) = f i

namespace TermValues

variable {Term Store Op : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X)

/-- Two valuations that give the same values to all terms that the store knows. -/
def Alike (σ : Store) (v v' : X.Valuation) : Prop := ∀ t, V.Knows σ t → V.value v t = V.value v' t

variable {V}

theorem Alike.symm {σ : Store} {v v' : X.Valuation} (alike : V.Alike σ v v') : V.Alike σ v' v :=
  fun t known => (alike t known).symm

theorem Alike.trans {σ : Store} {v v' v'' : X.Valuation} (first : V.Alike σ v v')
    (second : V.Alike σ v' v'') : V.Alike σ v v'' :=
  fun t known => (first t known).trans (second t known)

theorem Alike.values {σ : Store} {v v' : X.Valuation} (alike : V.Alike σ v v') {ts : List Term}
    (known : ∀ t ∈ ts, V.Knows σ t) : ts.map (V.value v) = ts.map (V.value v') :=
  List.map_congr_left fun t member => alike t (known t member)

theorem mem_solvesAll {v : X.Valuation} {ps as : List Term} :
    v ∈ solvesAll X ps as ↔ ps.map (V.value v) = as.map (V.value v) := by
  induction ps generalizing as with
  | nil => cases as <;> simp [solvesAll]
  | cons p ps ih =>
      cases as with
      | nil => simp [solvesAll]
      | cons a as =>
          have tail := ih (as := as)
          simp only [solvesAll, Set.mem_ofPred_eq] at tail ⊢
          simp only [List.forall₂_cons, List.map_cons, List.cons.injEq, V.solves_iff, tail]

theorem values_inst (v : X.Valuation) {k : ℕ} (ts : List (L.Tmpl k)) (frame : Fin k → Term) :
    (instArgs L ts frame).map (V.value v) =
      ts.map fun t => V.inst t fun i => V.value v (frame i) := by
  simp only [instArgs, List.map_map]
  exact List.map_congr_left fun t _ => V.value_inst v t frame

theorem knows_instArgs {σ : Store} {k : ℕ} (ts : List (L.Tmpl k)) {frame : Fin k → Term}
    (known : ∀ i, V.Knows σ (frame i)) : ∀ t ∈ instArgs L ts frame, V.Knows σ t := by
  intro t member
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp member
  exact V.knows_inst p known

theorem unifyAll_good {ps as : List Term} {σ σ' : Store} (good : V.Good σ)
    (knownP : ∀ p ∈ ps, V.Knows σ p) (knownA : ∀ a ∈ as, V.Knows σ a)
    (unified : unifyAll S ps as σ = some σ') :
    V.Good σ' ∧ ∀ s, V.Knows σ s → V.Knows σ' s := by
  induction ps generalizing as σ with
  | nil =>
      cases as with
      | nil =>
          obtain rfl := Option.some.inj unified
          exact ⟨good, fun _ known => known⟩
      | cons a as => cases unified
  | cons p ps ih =>
      cases as with
      | nil => cases unified
      | cons a as =>
          obtain ⟨σ₁, one, rest⟩ := Option.bind_eq_some_iff.mp unified
          obtain ⟨good₁, keeps₁⟩ := V.unify_good good (knownP p (List.mem_cons_self ..))
            (knownA a (List.mem_cons_self ..)) one
          obtain ⟨good', keeps'⟩ := ih good₁
            (fun q member => keeps₁ q (knownP q (List.mem_cons_of_mem _ member)))
            (fun q member => keeps₁ q (knownA q (List.mem_cons_of_mem _ member))) rest
          exact ⟨good', fun s known => keeps' s (keeps₁ s known)⟩

/-! ## What a store says -/

variable (V) in
/-- **What the store `σ` says about the terms of `frame`, seen from the store `σ₀`**: with a
solution of `σ₀`, they may have exactly the values that `E` allows. The terms that `σ₀` knows keep
the values that they have in this solution. -/
structure Says (σ₀ : Store) {k : ℕ} (frame : Fin k → Term)
    (E : X.Valuation → (Fin k → V.Value) → Prop) (σ : Store) : Prop where
  good : V.Good σ
  keeps : ∀ t, V.Knows σ₀ t → V.Knows σ t
  knows : ∀ i, V.Knows σ (frame i)
  sound : ∀ v ∈ X.solutions σ, v ∈ X.solutions σ₀ ∧ E v fun i => V.value v (frame i)
  complete : ∀ v₀ ∈ X.solutions σ₀, ∀ f, E v₀ f →
    ∃ v ∈ X.solutions σ, V.Alike σ₀ v v₀ ∧ ∀ i, V.value v (frame i) = f i

section Says

variable {σ₀ σ : Store} {k : ℕ} {frame : Fin k → Term}
  {E E' : X.Valuation → (Fin k → V.Value) → Prop}

theorem Says.iff (told : V.Says σ₀ frame E σ)
    (same : ∀ v ∈ X.solutions σ₀, ∀ f, E v f ↔ E' v f) : V.Says σ₀ frame E' σ where
  good := told.good
  keeps := told.keeps
  knows := told.knows
  sound v member := ⟨(told.sound v member).1,
    (same v (told.sound v member).1 _).mp (told.sound v member).2⟩
  complete v₀ member f allowed := told.complete v₀ member f ((same v₀ member f).mpr allowed)

/-- **A unification adds its equation.** `left` and `right` are the values of the two terms, as they
depend on the values of the frame. If it fails, no values are left. -/
theorem Says.unify (told : V.Says σ₀ frame E σ) {t u : Term} (knownT : V.Knows σ t)
    (knownU : V.Knows σ u) {left right : (Fin k → V.Value) → V.Value}
    (valueT : ∀ v ∈ X.solutions σ, V.value v t = left fun i => V.value v (frame i))
    (valueU : ∀ v ∈ X.solutions σ, V.value v u = right fun i => V.value v (frame i)) :
    (∀ σ', S.unify t u σ = some σ' → V.Says σ₀ frame (fun v f => E v f ∧ left f = right f) σ') ∧
      (S.unify t u σ = none → ∀ v₀ ∈ X.solutions σ₀, ∀ f, E v₀ f → left f ≠ right f) := by
  have wellFormed := V.wellFormed told.good
  have solves : ∀ v ∈ X.solutions σ, X.solves v t u ↔
      left (fun i => V.value v (frame i)) = right fun i => V.value v (frame i) := fun v member => by
    rw [V.solves_iff, valueT v member, valueU v member]
  constructor
  · intro σ' unified
    obtain ⟨good, keeps⟩ := V.unify_good told.good knownT knownU unified
    have solutions := X.unify_some wellFormed unified
    refine ⟨good, fun s known => keeps s (told.keeps s known), fun i => keeps _ (told.knows i),
      fun v member => ?_, fun v₀ member f allowed => ?_⟩
    · rw [solutions] at member
      exact ⟨(told.sound v member.1).1, (told.sound v member.1).2,
        (solves v member.1).mp member.2⟩
    · obtain ⟨v, inside, alike, same⟩ := told.complete v₀ member f allowed.1
      refine ⟨v, ?_, alike, same⟩
      rw [solutions]
      refine ⟨inside, (solves v inside).mpr ?_⟩
      rw [funext same]
      exact allowed.2
  · intro failed v₀ member f allowed same'
    obtain ⟨v, inside, -, same⟩ := told.complete v₀ member f allowed
    have both : v ∈ X.solutions σ ∩ {v | X.solves v t u} := by
      refine ⟨inside, (solves v inside).mpr ?_⟩
      rw [funext same]
      exact same'
    rw [X.unify_none wellFormed failed] at both
    exact both

/-- **Entering a clause.** With a new frame, and the head unified with the call, the variables of
the clause may have exactly the values for which the head is the call. If the unification fails,
there are none. -/
theorem says_enter (good : V.Good σ) {args : List Term} (known : ∀ a ∈ args, V.Knows σ a)
    (params : List (L.Tmpl k)) :
    (∀ σ', unifyAll S (instArgs L params (S.fresh σ k).1) args (S.fresh σ k).2 = some σ' →
      V.Says σ (S.fresh σ k).1
        (fun v f => params.map (fun p => V.inst p f) = args.map (V.value v)) σ') ∧
    (unifyAll S (instArgs L params (S.fresh σ k).1) args (S.fresh σ k).2 = none →
      ∀ v₀ ∈ X.solutions σ, ∀ f : Fin k → V.Value,
        params.map (fun p => V.inst p f) ≠ args.map (V.value v₀)) := by
  obtain ⟨good₁, new, keeps₁⟩ := V.fresh_good k good
  have knownP := V.knows_instArgs (σ := (S.fresh σ k).2) params new
  have knownA : ∀ a ∈ args, V.Knows (S.fresh σ k).2 a := fun a member =>
    keeps₁ a (known a member)
  obtain ⟨accept, reject⟩ := unifyAll_exact X (instArgs L params (S.fresh σ k).1) args
    (S.fresh σ k).2 (V.wellFormed good₁)
  rw [X.fresh_solutions] at accept reject
  have solves : ∀ v, v ∈ solvesAll X (instArgs L params (S.fresh σ k).1) args ↔
      (params.map fun p => V.inst p fun i => V.value v ((S.fresh σ k).1 i)) =
        args.map (V.value v) := fun v => by
    rw [V.mem_solvesAll, V.values_inst]
  have reach : ∀ v₀ ∈ X.solutions σ, ∀ f : Fin k → V.Value,
      params.map (fun p => V.inst p f) = args.map (V.value v₀) →
        ∃ v ∈ X.solutions σ ∩ solvesAll X (instArgs L params (S.fresh σ k).1) args,
          V.Alike σ v v₀ ∧ ∀ i, V.value v ((S.fresh σ k).1 i) = f i := by
    intro v₀ member f allowed
    obtain ⟨v, inside, alike, same⟩ := V.fresh_free k good member f
    refine ⟨v, ⟨inside, (solves v).mpr ?_⟩, alike, same⟩
    rw [funext same, allowed]
    exact (Alike.values alike known).symm
  constructor
  · intro σ' unified
    obtain ⟨good', keeps'⟩ := V.unifyAll_good good₁ knownP knownA unified
    obtain ⟨solutions, -, -⟩ := accept σ' unified
    refine ⟨good', fun s known => keeps' s (keeps₁ s known), fun i => keeps' _ (new i),
      fun v member => ?_, fun v₀ member f allowed => ?_⟩
    · rw [solutions] at member
      exact ⟨member.1, (solves v).mp member.2⟩
    · rw [solutions]
      exact reach v₀ member f allowed
  · intro failed v₀ member f allowed
    obtain ⟨v, inside, -⟩ := reach v₀ member f allowed
    rw [reject failed] at inside
    exact inside

/-- **Equations say what is so in exactly their solutions.** If `C` holds in those solutions of the
store in which the terms `ts` have the values of `us`, and in no others, then the store in which
they are unified says `C`, and nothing else, of all that was known. The unification fails only if
`C` holds in no solution. -/
theorem says_unifyAll (good : V.Good σ) {ts us : List Term} (knownT : ∀ t ∈ ts, V.Knows σ t)
    (knownU : ∀ u ∈ us, V.Knows σ u) {C : X.Valuation → Prop}
    (same : ∀ v ∈ X.solutions σ, C v ↔ ts.map (V.value v) = us.map (V.value v))
    (empty : Fin 0 → Term) :
    (∀ σ', unifyAll S ts us σ = some σ' → V.Says σ empty (fun v _ => C v) σ') ∧
      (unifyAll S ts us σ = none → ∀ v ∈ X.solutions σ, ¬ C v) := by
  obtain ⟨accept, reject⟩ := unifyAll_exact X ts us σ (V.wellFormed good)
  constructor
  · intro σ' unified
    obtain ⟨good', keeps⟩ := V.unifyAll_good good knownT knownU unified
    obtain ⟨solutions, -, -⟩ := accept σ' unified
    refine ⟨good', keeps, fun i => i.elim0, fun v member => ?_, fun v₀ member f holds => ?_⟩
    · rw [solutions] at member
      exact ⟨member.1, (same v member.1).mpr (V.mem_solvesAll.mp member.2)⟩
    · refine ⟨v₀, ?_, fun _ _ => rfl, fun i => i.elim0⟩
      rw [solutions]
      exact ⟨member, V.mem_solvesAll.mpr ((same v₀ member).mp holds)⟩
  · intro failed v member holds
    have inside : v ∈ X.solutions σ ∩ solvesAll X ts us :=
      ⟨member, V.mem_solvesAll.mpr ((same v member).mp holds)⟩
    rw [reject failed] at inside
    exact inside

/-- **What a call finds out adds up with what was known.** From `σ` a call is run, and only what its
store `σ'` says about the terms that `σ` knows is used: `C` holds of its solutions, and every
solution of `σ` for which `C` holds is still there, but for the variables that the call has made. -/
theorem Says.within (told : V.Says σ₀ frame E σ) {σ' : Store} {empty : Fin 0 → Term}
    {C : X.Valuation → Prop} (call : V.Says σ empty (fun v _ => C v) σ')
    {E' : X.Valuation → (Fin k → V.Value) → Prop}
    (same : ∀ v ∈ X.solutions σ, E v (fun i => V.value v (frame i)) →
      (C v ↔ E' v fun i => V.value v (frame i)))
    (fewer : ∀ v ∈ X.solutions σ₀, ∀ f, E' v f → E v f)
    (stable : ∀ v v' f, V.Alike σ₀ v v' → (E' v f ↔ E' v' f)) :
    V.Says σ₀ frame E' σ' where
  good := call.good
  keeps t known := call.keeps t (told.keeps t known)
  knows i := call.keeps _ (told.knows i)
  sound v member := by
    obtain ⟨before, holds⟩ := call.sound v member
    obtain ⟨start, allowed⟩ := told.sound v before
    exact ⟨start, (same v before allowed).mp holds⟩
  complete v₀ member f allowed := by
    obtain ⟨v, inside, alike₀, fits⟩ := told.complete v₀ member f (fewer v₀ member f allowed)
    have here : E' v fun i => V.value v (frame i) := by
      rw [funext fits]
      exact (stable v v₀ f alike₀).mpr allowed
    obtain ⟨v', inside', alike', -⟩ := call.complete v inside (fun i => i.elim0)
      ((same v inside (told.sound v inside).2).mpr here)
    refine ⟨v', inside', fun t known => (alike' t (told.keeps t known)).trans (alike₀ t known),
      fun i => ?_⟩
    rw [alike' _ (told.knows i), fits i]

end Says

/-! ## Two stores that say the same -/

variable (V) in
/-- **Two stores say the same about some terms**, which may be written differently in the two: the
values that these terms may have together are the same in both. -/
structure SameValues (σ σ' : Store) (pairs : Term → Term → Prop) : Prop where
  good : V.Good σ
  good' : V.Good σ'
  known : ∀ {t t'}, pairs t t' → V.Knows σ t
  known' : ∀ {t t'}, pairs t t' → V.Knows σ' t'
  forth : ∀ v ∈ X.solutions σ, ∃ v' ∈ X.solutions σ', ∀ {t t'}, pairs t t' →
    V.value v t = V.value v' t'
  back : ∀ v' ∈ X.solutions σ', ∃ v ∈ X.solutions σ, ∀ {t t'}, pairs t t' →
    V.value v t = V.value v' t'

variable (V) in
/-- **What can be seen of a store by somebody who knows only the terms `ts`**: the values that these
may have together. -/
def seen (ts : List Term) (σ : Store) : Set (List V.Value) :=
  {l | ∃ v ∈ X.solutions σ, ts.map (V.value v) = l}

section SameValues

variable {σ σ' : Store} {pairs : Term → Term → Prop}

/-- A store says the same as itself about all that it knows. -/
theorem SameValues.refl (good : V.Good σ) :
    V.SameValues σ σ fun t t' => t = t' ∧ V.Knows σ t where
  good := good
  good' := good
  known := fun ⟨_, known⟩ => known
  known' := by
    rintro t _ ⟨rfl, known⟩
    exact known
  forth v member := ⟨v, member, by
    rintro t _ ⟨rfl, -⟩
    rfl⟩
  back v member := ⟨v, member, by
    rintro t _ ⟨rfl, -⟩
    rfl⟩

/-- Who knows the terms cannot tell the stores apart. -/
theorem SameValues.seen (same : V.SameValues σ σ' pairs) {ts ts' : List Term}
    (paired : List.Forall₂ pairs ts ts') : V.seen ts σ = V.seen ts' σ' := by
  have agree : ∀ {v v'}, (∀ {t t'}, pairs t t' → V.value v t = V.value v' t') →
      ts.map (V.value v) = ts'.map (V.value v') := fun values => by
    induction paired with
    | nil => rfl
    | cons first _ ih => rw [List.map_cons, List.map_cons, values first, ih]
  ext l
  constructor
  · rintro ⟨v, member, rfl⟩
    obtain ⟨v', inside, values⟩ := same.forth v member
    exact ⟨v', inside, (agree values).symm⟩
  · rintro ⟨v', member, rfl⟩
    obtain ⟨v, inside, values⟩ := same.back v' member
    exact ⟨v, inside, agree values⟩

theorem SameValues.symm (same : V.SameValues σ σ' pairs) :
    V.SameValues σ' σ fun t' t => pairs t t' where
  good := same.good'
  good' := same.good
  known := same.known'
  known' := same.known
  forth v' member :=
    let ⟨v, inside, agree⟩ := same.back v' member
    ⟨v, inside, fun paired => (agree paired).symm⟩
  back v member :=
    let ⟨v', inside, agree⟩ := same.forth v member
    ⟨v', inside, fun paired => (agree paired).symm⟩

/-- About fewer terms, and about terms that are built from these. -/
theorem SameValues.mono (same : V.SameValues σ σ' pairs) {pairs' : Term → Term → Prop}
    (known : ∀ {t t'}, pairs' t t' → V.Knows σ t ∧ V.Knows σ' t')
    (values : ∀ {v v'}, (∀ {t t'}, pairs t t' → V.value v t = V.value v' t') →
      ∀ {t t'}, pairs' t t' → V.value v t = V.value v' t') : V.SameValues σ σ' pairs' where
  good := same.good
  good' := same.good'
  known paired := (known paired).1
  known' paired := (known paired).2
  forth v member :=
    let ⟨v', inside, agree⟩ := same.forth v member
    ⟨v', inside, values agree⟩
  back v' member :=
    let ⟨v, inside, agree⟩ := same.back v' member
    ⟨v, inside, values agree⟩

/-- **A unification comes out alike.** -/
theorem SameValues.unify (same : V.SameValues σ σ' pairs) {t t' u u' : Term} (left : pairs t t')
    (right : pairs u u') : (S.unify t u σ = none ∧ S.unify t' u' σ' = none) ∨
      ∃ σ₁ σ₁', S.unify t u σ = some σ₁ ∧ S.unify t' u' σ' = some σ₁' ∧
        V.SameValues σ₁ σ₁' pairs := by
  have solves : ∀ {v v'}, (∀ {t t'}, pairs t t' → V.value v t = V.value v' t') →
      (X.solves v t u ↔ X.solves v' t' u') := fun agree => by
    rw [V.solves_iff, V.solves_iff, agree left, agree right]
  have wellFormed := V.wellFormed same.good
  have wellFormed' := V.wellFormed same.good'
  cases one : S.unify t u σ with
  | none =>
      cases other : S.unify t' u' σ' with
      | none => exact .inl ⟨rfl, rfl⟩
      | some σ₁' =>
          have empty := X.unify_none wellFormed one
          obtain ⟨v', inside⟩ := X.wellFormed_nonempty (X.unify_wellFormed wellFormed' other)
          rw [X.unify_some wellFormed' other] at inside
          obtain ⟨v, before, agree⟩ := same.back v' inside.1
          have both : v ∈ X.solutions σ ∩ {v | X.solves v t u} :=
            ⟨before, (solves agree).mpr inside.2⟩
          rw [empty] at both
          exact both.elim
  | some σ₁ =>
      cases other : S.unify t' u' σ' with
      | none =>
          have empty := X.unify_none wellFormed' other
          obtain ⟨v, inside⟩ := X.wellFormed_nonempty (X.unify_wellFormed wellFormed one)
          rw [X.unify_some wellFormed one] at inside
          obtain ⟨v', before, agree⟩ := same.forth v inside.1
          have both : v' ∈ X.solutions σ' ∩ {v | X.solves v t' u'} :=
            ⟨before, (solves agree).mp inside.2⟩
          rw [empty] at both
          exact both.elim
      | some σ₁' =>
          obtain ⟨good, keeps⟩ := V.unify_good same.good (same.known left) (same.known right) one
          obtain ⟨good', keeps'⟩ :=
            V.unify_good same.good' (same.known' left) (same.known' right) other
          refine .inr ⟨σ₁, σ₁', rfl, rfl, good, good', fun paired => keeps _ (same.known paired),
            fun paired => keeps' _ (same.known' paired), fun v member => ?_, fun v' member => ?_⟩
          · rw [X.unify_some wellFormed one] at member
            obtain ⟨v', before, agree⟩ := same.forth v member.1
            refine ⟨v', ?_, agree⟩
            rw [X.unify_some wellFormed' other]
            exact ⟨before, (solves agree).mp member.2⟩
          · rw [X.unify_some wellFormed' other] at member
            obtain ⟨v, before, agree⟩ := same.back v' member.1
            refine ⟨v, ?_, agree⟩
            rw [X.unify_some wellFormed one]
            exact ⟨before, (solves agree).mpr member.2⟩

theorem SameValues.unifyAll (same : V.SameValues σ σ' pairs) {ts ts' us us' : List Term}
    (left : List.Forall₂ pairs ts ts') (right : List.Forall₂ pairs us us') :
    (unifyAll S ts us σ = none ∧ unifyAll S ts' us' σ' = none) ∨
      ∃ σ₁ σ₁', unifyAll S ts us σ = some σ₁ ∧ unifyAll S ts' us' σ' = some σ₁' ∧
        V.SameValues σ₁ σ₁' pairs := by
  induction left generalizing us us' σ σ' with
  | nil =>
      cases right with
      | nil => exact .inr ⟨σ, σ', rfl, rfl, same⟩
      | cons _ _ => exact .inl ⟨rfl, rfl⟩
  | @cons t t' ts ts' first _ ih =>
      cases right with
      | nil => exact .inl ⟨rfl, rfl⟩
      | @cons u u' us us' second rest =>
          rcases same.unify first second with ⟨one, other⟩ | ⟨σ₁, σ₁', one, other, same₁⟩
          · exact .inl ⟨congrArg (Option.bind · _) one, congrArg (Option.bind · _) other⟩
          · rcases ih same₁ rest with ⟨none₁, none₂⟩ | ⟨σ₂, σ₂', some₁, some₂, same₂⟩
            · exact .inl ⟨(congrArg (Option.bind · _) one).trans none₁,
                (congrArg (Option.bind · _) other).trans none₂⟩
            · exact .inr ⟨σ₂, σ₂', (congrArg (Option.bind · _) one).trans some₁,
                (congrArg (Option.bind · _) other).trans some₂, same₂⟩

/-- **New variables are new in both.** -/
theorem SameValues.fresh (same : V.SameValues σ σ' pairs) (k : ℕ) :
    V.SameValues (S.fresh σ k).2 (S.fresh σ' k).2 fun t t' =>
      pairs t t' ∨ ∃ i, t = (S.fresh σ k).1 i ∧ t' = (S.fresh σ' k).1 i := by
  obtain ⟨good, new, keeps⟩ := V.fresh_good k same.good
  obtain ⟨good', new', keeps'⟩ := V.fresh_good k same.good'
  refine ⟨good, good', ?_, ?_, fun v member => ?_, fun v' member => ?_⟩
  · rintro t t' (paired | ⟨i, rfl, rfl⟩)
    · exact keeps _ (same.known paired)
    · exact new i
  · rintro t t' (paired | ⟨i, rfl, rfl⟩)
    · exact keeps' _ (same.known' paired)
    · exact new' i
  · rw [X.fresh_solutions] at member ⊢
    obtain ⟨v', inside, agree⟩ := same.forth v member
    obtain ⟨v'', inside', alike, values⟩ :=
      V.fresh_free k same.good' inside fun i => V.value v ((S.fresh σ k).1 i)
    refine ⟨v'', inside', ?_⟩
    rintro t t' (paired | ⟨i, rfl, rfl⟩)
    · exact (agree paired).trans (alike _ (same.known' paired)).symm
    · exact (values i).symm
  · rw [X.fresh_solutions] at member ⊢
    obtain ⟨v, inside, agree⟩ := same.back v' member
    obtain ⟨v'', inside', alike, values⟩ :=
      V.fresh_free k same.good inside fun i => V.value v' ((S.fresh σ' k).1 i)
    refine ⟨v'', inside', ?_⟩
    rintro t t' (paired | ⟨i, rfl, rfl⟩)
    · exact (alike _ (same.known paired)).trans (agree paired)
    · exact values i

/-- **Two stores that say the same of an earlier one say the same about all that it knew.** -/
theorem Says.sameValues {σ₀ : Store} {empty empty' : Fin 0 → Term} {C : X.Valuation → Prop}
    (told : V.Says σ₀ empty (fun v _ => C v) σ) (told' : V.Says σ₀ empty' (fun v _ => C v) σ') :
    V.SameValues σ σ' fun t t' => t = t' ∧ V.Knows σ₀ t where
  good := told.good
  good' := told'.good
  known := by
    rintro t _ ⟨rfl, known⟩
    exact told.keeps t known
  known' := by
    rintro t _ ⟨rfl, known⟩
    exact told'.keeps t known
  forth v member := by
    obtain ⟨before, holds⟩ := told.sound v member
    obtain ⟨v', inside, same, -⟩ := told'.complete v before (fun i => i.elim0) holds
    refine ⟨v', inside, ?_⟩
    rintro t _ ⟨rfl, known⟩
    exact (same t known).symm
  back v' member := by
    obtain ⟨before, holds⟩ := told'.sound v' member
    obtain ⟨v, inside, same, -⟩ := told.complete v' before (fun i => i.elim0) holds
    refine ⟨v, inside, ?_⟩
    rintro t _ ⟨rfl, known⟩
    exact same t known

end SameValues

/-! ## Terms that may still have any value -/

variable (V) in
/-- **The terms `outs` are free beside the terms in `others`**: whatever values these have, the terms
`outs` may have any values together. So nothing is known of them yet, no two of them have to do with
each other, and none of the others depends on them. -/
def Free (σ : Store) (outs : List Term) (others : Set Term) : Prop :=
  ∀ v ∈ X.solutions σ, ∀ l : List V.Value, l.length = outs.length →
    ∃ v' ∈ X.solutions σ, (∀ t ∈ others, V.value v' t = V.value v t) ∧ outs.map (V.value v') = l

section Free

variable {σ σ' : Store} {outs more : List Term} {others others' : Set Term}

theorem Free.mono (free : V.Free σ outs others) (fewer : ∀ t ∈ others', t ∈ others) :
    V.Free σ outs others' := fun v member l length =>
  let ⟨v', inside, same, values⟩ := free v member l length
  ⟨v', inside, fun t other => same t (fewer t other), values⟩

/-- They are free beside everything that is built from the others. -/
theorem Free.built (free : V.Free σ outs others) : V.Free σ outs {t | ∃ (k : ℕ) (p : L.Tmpl k)
    (frame : Fin k → Term), (∀ i, frame i ∈ others) ∧ t = L.inst p frame} := by
  intro v member l length
  obtain ⟨v', inside, same, values⟩ := free v member l length
  refine ⟨v', inside, ?_, values⟩
  rintro _ ⟨k, p, frame, all, rfl⟩
  rw [V.value_inst, V.value_inst]
  exact congrArg (V.inst p) (funext fun i => same _ (all i))

/-- **New variables are free**, beside all that the store knew. -/
theorem free_new (good : V.Good σ) (k : ℕ) :
    V.Free (S.fresh σ k).2 (List.ofFn (S.fresh σ k).1) {t | V.Knows σ t} := by
  intro v member l length
  rw [X.fresh_solutions] at member ⊢
  rw [List.length_ofFn] at length
  subst length
  obtain ⟨v', inside, same, values⟩ := V.fresh_free l.length good member l.get
  refine ⟨v', inside, same, ?_⟩
  rw [List.map_ofFn]
  exact (congrArg List.ofFn (funext values)).trans (List.ofFn_get l)

/-- Some of them may be used, and the rest is free beside these. -/
theorem Free.take (free : V.Free σ (outs ++ more) others) :
    V.Free σ outs {t | t ∈ others ∨ t ∈ more} := by
  intro v member l length
  obtain ⟨v', inside, same, values⟩ := free v member (l ++ more.map (V.value v))
    (by rw [List.length_append, List.length_append, List.length_map, length])
  rw [List.map_append] at values
  obtain ⟨first, second⟩ := List.append_inj values (by rw [List.length_map, length])
  refine ⟨v', inside, ?_, first⟩
  rintro t (other | used)
  · exact same t other
  · exact List.map_inj_left.mp second t used

/-- They stay free when new variables are made, and beside these. -/
theorem Free.withNew (free : V.Free σ outs others) (good : V.Good σ)
    (knownOuts : ∀ t ∈ outs, V.Knows σ t) (knownOthers : ∀ t ∈ others, V.Knows σ t) (k : ℕ) :
    V.Free (S.fresh σ k).2 outs {t | t ∈ others ∨ ∃ i, t = (S.fresh σ k).1 i} := by
  intro v member l length
  rw [X.fresh_solutions] at member ⊢
  obtain ⟨v₁, inside₁, same₁, values₁⟩ := free v member l length
  obtain ⟨v', inside, same, values⟩ :=
    V.fresh_free k good inside₁ fun i => V.value v ((S.fresh σ k).1 i)
  refine ⟨v', inside, ?_, ?_⟩
  · rintro t (other | ⟨i, rfl⟩)
    · exact (same t (knownOthers t other)).trans (same₁ t other)
    · exact values i
  · rw [← values₁]
    exact List.map_congr_left fun t member => same t (knownOuts t member)

/-- **What is found out about the others leaves them free.** `C` is what `σ'` says beside what `σ`
said, and it depends on nothing but the values of the others: one unification, for example, or a
whole call. -/
theorem Free.after (free : V.Free σ outs others) {empty : Fin 0 → Term} {C : X.Valuation → Prop}
    (told : V.Says σ empty (fun v _ => C v) σ')
    (about : ∀ v v', (∀ t ∈ others, V.value v' t = V.value v t) → C v → C v')
    (knownOuts : ∀ t ∈ outs, V.Knows σ t) (knownOthers : ∀ t ∈ others, V.Knows σ t) :
    V.Free σ' outs others := by
  intro v member l length
  obtain ⟨before, holds⟩ := told.sound v member
  obtain ⟨v₁, inside₁, same₁, values₁⟩ := free v before l length
  obtain ⟨v', inside, alike, -⟩ :=
    told.complete v₁ inside₁ (fun i => i.elim0) (about v v₁ same₁ holds)
  refine ⟨v', inside, fun t other => (alike t (knownOthers t other)).trans (same₁ t other), ?_⟩
  rw [← values₁]
  exact Alike.values alike knownOuts

end Free

end TermValues

/-! ## Terms of first order -/

section SubstitutionStore

open Mettapedia.Logic.LP
open CompiledTwoSidedHeadProgram

universe r

variable {σ : LPSignature.{0, 0, r, 0}}
variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem mem_freeVars_instantiate {Slot : Type} [DecidableEq Slot] {frame : Slot → Term σ}
    {pattern : HeadPattern σ Slot} {x : σ.vars}
    (member : x ∈ (instantiate frame pattern).freeVars) : ∃ i, x ∈ (frame i).freeVars := by
  induction pattern with
  | var slot => exact ⟨slot, member⟩
  | const value => exact absurd member Term.not_mem_freeVars_const
  | app function children ih =>
      obtain ⟨i, inside⟩ := Term.mem_freeVars_app.mp member
      exact ih i inside

variable {name : ℕ → σ.vars} {Op : Type}
  (prim : Op → List (Term σ) → Subst σ × ℕ → Option (Term σ))
  (test : Op → List (Term σ) → Subst σ × ℕ → Option Bool)

/-- Unification binds only variables of the two terms, so the store still avoids its supply. -/
theorem substitution_unify_avoids {t u : Term σ} {θ : Subst σ} {n : ℕ} {store : Subst σ × ℕ}
    (avoids : StoreAvoidsSupply name n θ) (knownT : AvoidsSupply name n t)
    (knownU : AvoidsSupply name n u)
    (accepted : (substitutionStore name prim test).unify t u (θ, n) = some store) :
    StoreAvoidsSupply name store.2 store.1 ∧ store.2 = n := by
  simp only [substitutionStore, Option.map_eq_some_iff] at accepted
  obtain ⟨μ, unified, rfl⟩ := accepted
  have relevant := unifyTotal_relevantIdempotent _ μ unified
  have outside : ∀ x ∈ eqVars [(θ.applyTerm t, θ.applyTerm u)], ¬ InSupply name n x := by
    intro x member
    simp only [eqVars, Finset.union_empty, Finset.mem_union] at member
    rcases member with inT | inU
    · exact knownT.applyTerm name avoids x inT
    · exact knownU.applyTerm name avoids x inU
  refine ⟨fun v => ⟨fun inSupply => ?_, fun notInSupply x member => ?_⟩, rfl⟩
  · change μ.applyTerm (θ v) = .var v
    rw [(avoids v).1 inSupply, Subst.applyTerm_var]
    exact relevant.fixes v fun member => outside v member inSupply
  · rcases Finset.mem_union.mp (relevant.freeVars_applyTerm_subset _ member) with old | new
    · exact (avoids v).2 notInSupply x old
    · exact outside x new

/-- **Terms of first order have values**: the value of a term under an instance of the store is the
term under this instance. The store has to be idempotent, and neither it nor the terms in use may
mention a variable that is still to be given out. -/
def substitutionValues (injective : Function.Injective name) :
    TermValues (headTemplates σ) (substitutionExact name prim test) where
  Value := Term σ
  value δ t := Subst.applyTerm δ t
  inst t f := instantiate f t
  Good store := store.1.Absorbs store.1 ∧ StoreAvoidsSupply name store.2 store.1
  Knows store t := AvoidsSupply name store.2 t
  solves_iff := Iff.rfl
  value_inst δ _ t frame := applyTerm_instantiate δ frame t
  wellFormed good := good.1
  knows_inst t := fun known x member => by
    obtain ⟨i, inside⟩ := mem_freeVars_instantiate member
    exact known i x inside
  unify_good {t u store store'} good knownT knownU accepted := by
    obtain ⟨θ, n⟩ := store
    obtain ⟨avoids, supply⟩ :=
      substitution_unify_avoids prim test good.2 knownT knownU accepted
    refine ⟨⟨(substitution_unify_some name prim test good.1 accepted).2.1, avoids⟩,
      fun s known => ?_⟩
    dsimp only at known ⊢
    rw [supply]
    exact known
  fresh_good {store} k good := by
    refine ⟨⟨good.1, good.2.mono name (Nat.le_add_right _ _)⟩, fun i x member => ?_,
      fun s known => known.mono name (Nat.le_add_right _ _)⟩
    obtain rfl := Term.mem_freeVars_var.mp member
    exact name_not_inSupply name injective (Nat.add_lt_add_left i.isLt _)
  fresh_free {store} k δ good absorbs f := by
    obtain ⟨δ', values, agree⟩ := exists_extension name injective δ store.2 k f
    exact ⟨δ', absorbs_of_agreeOffSupply name good.2 absorbs agree,
      fun s known => (agree.applyTerm name known).symm, values⟩

end SubstitutionStore

end Mettapedia.GSLT.LanguageDef.DestinationPassing

/-! ## Axioms -/

#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.TermValues.Says.unify
#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.TermValues.says_enter
#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.TermValues.Says.within
#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.TermValues.SameValues.unifyAll
#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.TermValues.SameValues.fresh
#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.TermValues.Says.sameValues
#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.TermValues.free_new
#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.TermValues.Free.after
#print axioms Mettapedia.GSLT.LanguageDef.DestinationPassing.substitutionValues
