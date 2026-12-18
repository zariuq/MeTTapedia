module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

/-!
# Observable effects in the sense of the fire triangle

Pédrot and Tabareau (*The Fire Triangle*, POPL 2020, §2.1, Definition 3) call a
type theory observably effectful when some closed boolean `t` and some
context `C` satisfy `C[true] ≡ true`, `C[false] ≡ true` and `C[t] ≡ false`,
where `≡` is definitional equality.  Their Theorem 1: an observably effectful
type theory with substitution and dependent elimination on booleans is
inconsistent.  An effect seen only by an external runtime, such as an event or
a branch, does not meet the definition: Non Example 1 names printing,
exceptions without handlers and non-termination.

* **Canonical booleans refute observable effects.**  Suppose closed booleans
  are convertible to `true` or `false`, plugging a term into a context
  respects conversion, and `false` is not convertible to `true`.  Then no
  context discriminates (`not_observablyEffectful_of_canonical`).
* **Exceptions.**  A handler that catches the exception discriminates it from
  both booleans (`Controls.handler_observes`).  Contexts that cannot catch it
  are monotone in it and never do (`Controls.unhandled_not_observable`).
* **Nondeterminism.**  A context that inspects the whole collection of results,
  as `collapse` does, discriminates a two-valued choice from both booleans
  (`Controls.collapse_observes`).  Contexts that act on each result separately
  never do (`Controls.pointwise_not_observable`).  So nondeterminism becomes
  observable in this sense exactly where such a context enters definitional
  equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.ObservableEffects

universe u v

/-- The definitional data Definition 3 refers to: terms, contexts with one
boolean hole, plugging, definitional equality, the closed booleans, and the
two boolean values. -/
structure DefinitionalTheory where
  Term : Type u
  Context : Type v
  plug : Context → Term → Term
  conv : Term → Term → Prop
  equivalence : Equivalence conv
  congruence : ∀ (C : Context) {t u : Term}, conv t u → conv (plug C t) (plug C u)
  ClosedBool : Term → Prop
  tt : Term
  ff : Term

/-- **Definition 3**: some closed boolean is discriminated from both boolean
values by a context, up to definitional equality. -/
def ObservablyEffectful (T : DefinitionalTheory.{u, v}) : Prop :=
  ∃ (t : T.Term) (C : T.Context), T.ClosedBool t ∧ T.conv (T.plug C T.tt) T.tt ∧
    T.conv (T.plug C T.ff) T.tt ∧ T.conv (T.plug C t) T.ff

/-- **Canonical booleans refute observable effects.** -/
theorem not_observablyEffectful_of_canonical (T : DefinitionalTheory.{u, v})
    (canonical : ∀ t, T.ClosedBool t → T.conv t T.tt ∨ T.conv t T.ff)
    (consistent : ¬ T.conv T.ff T.tt) : ¬ ObservablyEffectful T := by
  rintro ⟨t, C, closed, onTrue, onFalse, onT⟩
  rcases canonical t closed with same | same
  · exact consistent (T.equivalence.trans (T.equivalence.symm onT)
      (T.equivalence.trans (T.congruence C same) onTrue))
  · exact consistent (T.equivalence.trans (T.equivalence.symm onT)
      (T.equivalence.trans (T.congruence C same) onFalse))

namespace Controls

/-! ### Exceptions: `none` is the exception -/

/-- A context propagating an uncaught exception is monotone in the flat order:
at the exception it either fails or agrees with every other input. -/
def Propagating (f : Option Bool → Option Bool) : Prop := ∀ x, f none = none ∨ f none = f x

/-- Contexts that cannot catch the exception. -/
def unhandled : DefinitionalTheory.{0, 0} where
  Term := Option Bool
  Context := {f : Option Bool → Option Bool // Propagating f}
  plug C t := C.1 t
  conv := Eq
  equivalence := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  congruence := by
    intro _ _ _ same
    rw [same]
  ClosedBool _ := True
  tt := some true
  ff := some false

/-- Contexts that may catch it. -/
def handled : DefinitionalTheory.{0, 0} where
  Term := Option Bool
  Context := Option Bool → Option Bool
  plug C t := C t
  conv := Eq
  equivalence := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  congruence := by
    intro _ _ _ same
    rw [same]
  ClosedBool _ := True
  tt := some true
  ff := some false

/-- **An exception without a handler is not observable.** -/
theorem unhandled_not_observable : ¬ ObservablyEffectful unhandled := by
  rintro ⟨t, ⟨f, propagating⟩, _, onTrue, _, onT⟩
  change f (some true) = some true at onTrue
  change f t = some false at onT
  cases t with
  | none =>
      rcases propagating (some true) with stuck | agrees
      · rw [stuck] at onT
        cases onT
      · rw [agrees, onTrue] at onT
        cases onT
  | some b =>
      cases b
      · change f (some false) = some true at *
        simp_all
      · rw [onTrue] at onT
        cases onT

/-- **A handler observes the exception.** -/
theorem handler_observes : ObservablyEffectful handled :=
  ⟨none, fun x => if x = none then some false else some true, trivial, rfl, rfl, rfl⟩

/-! ### Nondeterminism: a term denotes the set of its results -/

/-- A context acting on each result separately, as a function from one
result to a set of results. -/
def pointwise : DefinitionalTheory.{0, 0} where
  Term := Finset Bool
  Context := Bool → Finset Bool
  plug C s := s.biUnion C
  conv := Eq
  equivalence := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  congruence := by
    intro _ _ _ same
    rw [same]
  ClosedBool _ := True
  tt := {true}
  ff := {false}

/-- Contexts that may also inspect the whole set of results, as `collapse` does. -/
def collapsing : DefinitionalTheory.{0, 0} where
  Term := Finset Bool
  Context := Finset Bool → Finset Bool
  plug C s := C s
  conv := Eq
  equivalence := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  congruence := by
    intro _ _ _ same
    rw [same]
  ClosedBool _ := True
  tt := {true}
  ff := {false}

/-- **Pointwise nondeterminism is not observable.** -/
theorem pointwise_not_observable : ¬ ObservablyEffectful pointwise := by
  rintro ⟨s, C, _, onTrue, onFalse, onS⟩
  change ({true} : Finset Bool).biUnion C = {true} at onTrue
  change ({false} : Finset Bool).biUnion C = {true} at onFalse
  change s.biUnion C = {false} at onS
  have atTrue : C true = {true} := Finset.singleton_biUnion.symm.trans onTrue
  have atFalse : C false = {true} := Finset.singleton_biUnion.symm.trans onFalse
  have member : false ∈ s.biUnion C := by
    rw [onS]
    exact Finset.mem_singleton_self false
  obtain ⟨b, _, inC⟩ := Finset.mem_biUnion.mp member
  cases b
  · rw [atFalse] at inC
    exact absurd (Finset.mem_singleton.mp inC) (by decide)
  · rw [atTrue] at inC
    exact absurd (Finset.mem_singleton.mp inC) (by decide)

/-- **A context that inspects the whole set observes a two-valued choice.** -/
theorem collapse_observes : ObservablyEffectful collapsing :=
  ⟨({true, false} : Finset Bool), fun s => if s.card = 1 then {true} else {false}, trivial, rfl, rfl,
    rfl⟩

end Controls

end Mettapedia.TypeTheory.ObservableEffects
