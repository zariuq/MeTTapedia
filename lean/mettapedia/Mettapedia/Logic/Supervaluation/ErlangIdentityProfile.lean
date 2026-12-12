module

public import Mettapedia.Logic.Supervaluation
public import Mettapedia.Languages.Erlang.Supervaluation

/-!
# Erlang's identity profile is a supervaluation

Erlang leaves the order of distinct pids, and the equality and order of closures, to the implementation. With no
information about the profile, every `Completion` is admissible. Data equality, the term order and matching are the
exact policies for their answers under a completion (`sameData_exact`, `compareData_exact`, `matchPattern_exact`):
the `_decided` theorems of `Erlang.Supervaluation` are soundness, and its `_required` theorems are the disagreeing
completions that `exact_iff` asks for.

The shape of the Erlang proofs is the general theory's:

* `sameBoth` is strong Kleene conjunction (`sameBoth_toOption`);
* it stays exact because the completion that equates all closures is a **top completion** for equality
  (`sameData_top`), so positive witnesses amalgamate (`sameData_amalgamates`), and `exact_and_iff` rederives the
  exactness of a compound equality from its parts (`sameBoth_exact`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Supervaluation.ErlangIdentityProfile

open Mettapedia.Logic.Supervaluation
open Mettapedia.Languages.Erlang

/-- With no information about the identity profile, every completion is admissible. -/
def anyCompletion (_ : Unit) (_ : Completion) : Prop := True

theorem anyCompletion_realizable : Realizable anyCompletion () := ⟨Completion.total, trivial⟩

theorem toOption_eq_some {ε γ : Type} {x : Except ε γ} {a : γ} : x.toOption = some a ↔ x = .ok a := by
  cases x <;> simp [Except.toOption]

theorem toOption_eq_none {ε γ : Type} {x : Except ε γ} : x.toOption = none ↔ ∃ e, x = .error e := by
  cases x <;> simp [Except.toOption]

/-- **Data equality is the exact policy** over completions of the identity profile. -/
theorem sameData_exact (v w : Value) :
    Exact anyCompletion (fun c => sameDataUnder c v w) fun _ => (sameData v w).toOption := by
  refine exact_iff.mpr ⟨fun _ b decided => ?_, fun _ _ waiting => ?_⟩
  · exact settles_iff.mpr fun c _ => sameData_decided c v w b (toOption_eq_some.mp decided)
  · obtain ⟨e, failed⟩ := toOption_eq_none.mp waiting
    obtain ⟨⟨c, separated⟩, total⟩ := sameData_required v w e failed
    exact ⟨c, Completion.total, trivial, trivial, by dsimp only; rw [separated, total]; decide⟩

/-- **The term order is the exact policy**: where it needs the profile, two completions order the pair both ways. -/
theorem compareData_exact (v w : Value) :
    Exact anyCompletion (fun c => compareDataUnder c v w) fun _ => (compareData v w).toOption := by
  refine exact_iff.mpr ⟨fun _ o decided => ?_, fun _ _ waiting => ?_⟩
  · exact settles_iff.mpr fun c _ => compareData_decided c v w o (toOption_eq_some.mp decided)
  · obtain ⟨e, failed⟩ := toOption_eq_none.mp waiting
    obtain ⟨below, above, lower, higher⟩ := compareData_required v w e failed
    exact ⟨below, above, trivial, trivial, by dsimp only; rw [lower, higher]; decide⟩

/-- **Matching is the exact policy**: where it needs the profile, nothing matches under one completion and the pattern
binds under the completion that equates all closures. -/
theorem matchPattern_exact (environment : Environment) (pattern : MatchPattern) (v : Value) :
    Exact anyCompletion (fun c => matchPatternUnder c environment pattern v)
      fun _ => (matchPattern environment pattern v).toOption := by
  refine exact_iff.mpr ⟨fun _ r decided => ?_, fun _ _ waiting => ?_⟩
  · exact settles_iff.mpr fun c _ =>
      matchPattern_decided c environment pattern v r (toOption_eq_some.mp decided)
  · obtain ⟨e, failed⟩ := toOption_eq_none.mp waiting
    obtain ⟨⟨c, none⟩, total⟩ := matchPattern_required environment pattern v e failed
    refine ⟨c, Completion.total, trivial, trivial, fun same => ?_⟩
    dsimp only at same
    rw [← same, none] at total
    cases total

/-- **`sameBoth` is strong Kleene conjunction** on decided-or-waiting truth values. -/
theorem sameBoth_toOption (x y : Except InternalError Bool) :
    (sameBoth x y).toOption = kleeneAnd x.toOption y.toOption := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> rfl

/-- **The total completion is a top completion for equality**: it equates every pair some completion equates. -/
theorem sameData_top (v w : Value) (some : ∃ c, anyCompletion () c ∧ sameDataUnder c v w = true) :
    sameDataUnder Completion.total v w = true := by
  obtain ⟨c, _, equal⟩ := some
  cases decided : sameData v w with
  | ok b =>
      have := sameData_decided c v w b decided
      rw [sameData_decided Completion.total v w b decided, ← this, equal]
  | error e => exact (sameData_required v w e decided).2

/-- Positive witnesses of any two equalities amalgamate at the total completion. -/
theorem sameData_amalgamates (v w v' w' : Value) :
    Amalgamates anyCompletion (fun c => sameDataUnder c v w) (fun c => sameDataUnder c v' w') () :=
  amalgamates_of_top Completion.total trivial (sameData_top v w) (sameData_top v' w')

/-- **A compound equality is exact because its parts are**: the general Kleene law rederives the exactness of
`sameBoth` from the exactness of the two parts and the top completion. -/
theorem sameBoth_exact (v w v' w' : Value) :
    Exact anyCompletion (fun c => sameDataUnder c v w && sameDataUnder c v' w')
      fun _ => (sameBoth (sameData v w) (sameData v' w')).toOption := by
  have := (exact_and_iff (sameData_exact v w) (sameData_exact v' w')).mpr
    fun s _ => by cases s; exact sameData_amalgamates v w v' w'
  exact this.congr_policy fun _ => (sameBoth_toOption _ _).symm

/-! ## Controls -/

namespace Controls

open SupervaluationControls

/-- `F == G` waits, and the two completions that witness it disagree. -/
example : (sameData f g).toOption = none ∧ sameDataUnder (Completion.first f) f g = false ∧
    sameDataUnder Completion.total f g = true := ⟨rfl, rfl, rfl⟩

/-- `[F|1] == [G|2]` is decided false although `F == G` waits: a false part wins in no order. -/
example : (sameBoth (sameData f g) (sameData one two)).toOption = some false := rfl

end Controls

end Mettapedia.Logic.Supervaluation.ErlangIdentityProfile
