module

public import Mettapedia.CategoryTheory.SelectionUnderSubstitution
public import Mettapedia.Languages.MeTTa.Relay.Handler

/-!
# The information needed for a future readiness decision

The policy chooses the right occurrence precisely for an immediate
return on the right, and otherwise chooses the left. The result is a
direction, not an assertion that the chosen computation will succeed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Readiness

open Handler Mettapedia.CategoryTheory.SelectionUnderSubstitution

variable {Q A B : Type} {R : Q → Type}

scoped instance : Monad (Program Q R) where
  pure := .ret
  bind p f := continueWith f p

scoped instance : LawfulMonad (Program Q R) :=
  LawfulMonad.mk'
    (id_map := by
      intro A p
      change continueWith .ret p = p
      induction p with
      | ret | fail => rfl
      | choose p q ip iq => simp [continueWith, ip, iq]
      | ask q k ih => simp [continueWith, ih])
    (pure_bind := by intros; rfl)
    (bind_assoc := by
      intro A B C p f g
      apply (representation R C).injective
      change lower (continueWith g (continueWith f p)) =
        lower (continueWith (fun x => continueWith g (f x)) p)
      simp only [lower_bind, Mettapedia.GSLT.Dynamics.ResumptionAlgebra.bind_assoc])

def ready : Program Q R A → Option A
  | .ret x => some x
  | _ => none

theorem ready_chain (f : A → Program Q R B) (p : Program Q R A) :
    ready (continueWith f p) = (ready p).bind (fun x => ready (f x)) := by
  cases p <;> rfl

/-- False denotes the right occurrence, as in Handler.lower. -/
def prefer : Selector (Program Q R) Bool Bool :=
  fun m => (ready (m false)).isNone

variable (m n : Bool → Program Q R A)

theorem prepared (f : A → Program Q R B) :
    prefer (extend m f) = ((ready (m false)).bind (fun x => ready (f x))).isNone := by
  change (ready (continueWith f (m false))).isNone = _
  rw [ready_chain]

theorem safe_iff (d : Bool) :
    Safe (@prefer Q R) m d ↔ ready (m false) = none ∧ d = true := by
  constructor
  · intro h
    have same := now (@prefer Q R) h
    have fails := h (fun _ => (Program.fail : Program Q R A))
    rw [prepared] at fails
    change (ready (m false)).isNone = d at same
    cases e : ready (m false) <;> rw [e] at same fails
    · exact ⟨rfl,same.symm⟩
    · exact Bool.noConfusion (same.trans fails.symm)
  · rintro ⟨eq,rfl⟩ B f
    simp [prepared, eq]

/-- Equality of decisions for *all* postprocessors, not just for
return relabelling. The only witnesses needed to separate two different
summaries either return immediately or fail. -/
theorem least :
    (∀ {X : Type} (f : A → Program Q R X),
        prefer (extend m f) = prefer (extend n f)) ↔
      ready (m false) = ready (n false) := by
  classical
  constructor
  · intro h
    have pureTest := h (Program.ret : A → Program Q R A)
    rw [prepared, prepared] at pureTest
    cases hm : ready (m false) <;> cases hn : ready (n false) <;>
      rw [hm, hn] at pureTest
    · exact Bool.noConfusion pureTest
    · exact Bool.noConfusion pureTest
    apply congrArg some
    rename_i a b
    have probe := h (fun x => if x = a then Program.ret a else Program.fail)
    rw [prepared, prepared, hm, hn] at probe
    by_contra ne
    simp [Ne.symm ne, ready] at probe
  · intro h X f
    rw [prepared, h, prepared]

end Mettapedia.Languages.MeTTa.Relay.Readiness
