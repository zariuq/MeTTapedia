module

public import Mettapedia.OSLF.Syntax.FieldSearch
public import Mettapedia.OSLF.Syntax.ContextualRootEvents

/-!
# When can an unconditional rule fire at all?

A rule needs a simultaneous assignment to every declared parameter.
An ordinary parameter sees the ambient context. A metavariable sees its
own ordered dependency prefix followed by that context. Unused parameters
still need values. The result of search includes an assignment, so it
determines an actual source, target and root event.

The question quantifies over both endpoints. It is different from finding
a match against one prescribed source.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ContextualRootEvents.Inhabitation

open FieldScopes FieldScopes.Inhabitation

variable {S : Signature} {M : List (MetaArity S)} {Γ Δ : Ctx S}

/-- Ordinary binding syntax retains the surrounding context at every field. -/
def inherited (S : Signature) : Policy S := fun _ _ => false

mutual
theorem check_inherited : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s),
    check (inherited S) full t = true
  | _, _, .var _ => rfl
  | _, _, .op _ xs => checkArgs_inherited xs

theorem checkArgs_inherited : ∀ {as : List (MetaArity S)} {Γ : Ctx S} (xs : Args S as Γ),
    checkArgs (inherited S) full (fun _ => false) xs = true
  | _, _, .nil => rfl
  | _, _, .cons head tail => by
    simp only [checkArgs, Bool.false_eq_true, ↓reduceIte, under_full, check_inherited head,
      checkArgs_inherited tail, Bool.and_self]
end

variable [DecidableEq S.Srt] (C : Catalogue S)

def term (Γ : Ctx S) (s : S.Srt) : Option (Term S Γ s) :=
  (supply C (inherited S) Γ s).map Subtype.val

theorem term_exact (Γ : Ctx S) (s : S.Srt) :
    (term C Γ s).isSome ↔ Nonempty (Term S Γ s) := by
  rw [term, Option.isSome_map, supply_exact]
  exact ⟨fun ⟨t⟩ => ⟨t.val⟩, fun ⟨t⟩ => ⟨⟨t, check_inherited t⟩⟩⟩

/-- Fill all ordinary parameters simultaneously, including repeated sorts. -/
def valuation (Δ Γ : Ctx S) : Option (Sub S Δ Γ) :=
  gather (fun a (_ : Var Δ a) => Term S Γ a) (fun a _ => term C Γ a)

theorem valuation_exact (Δ Γ : Ctx S) :
    (valuation C Δ Γ).isSome ↔ Nonempty (Sub S Δ Γ) := by
  constructor
  · intro yes
    obtain ⟨σ, _⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨σ⟩
  · rintro ⟨σ⟩
    exact gather_complete _ _ fun a i => (term_exact C Γ a).mpr ⟨σ a i⟩

/-- Each continuation is built in its own telescope. -/
def bodies (Γ : Ctx S) : (M : List (MetaArity S)) → Option (ContextualAssignment S M Γ)
  | [] => some fun i => nomatch i
  | a :: rest => do
    let body ← term C (a.1 ++ Γ) a.2
    let tail ← bodies Γ rest
    pure (fun i => by
      cases i using Fin.cases with
      | zero => exact body
      | succ j => exact tail j)

theorem bodies_exact (Γ : Ctx S) (M : List (MetaArity S)) :
    (bodies C Γ M).isSome ↔ Nonempty (ContextualAssignment S M Γ) := by
  constructor
  · intro yes
    obtain ⟨σ, _⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨σ⟩
  · rintro ⟨σ⟩
    induction M with
    | nil => rfl
    | cons a rest ih =>
      have first : Nonempty (Term S (a.1 ++ Γ) a.2) := ⟨σ 0⟩
      obtain ⟨_, hx⟩ := Option.isSome_iff_exists.mp ((term_exact C _ _).mpr first)
      obtain ⟨_, ht⟩ := Option.isSome_iff_exists.mp (ih (fun i => σ i.succ))
      simp only [bodies, hx, ht]
      rfl

variable (R : UnpositionedRewrite (withMetas S M))

def firing (Γ : Ctx S) : Option (Instance R Γ) := do
  let σ ← valuation C R.ctx Γ
  let ms ← bodies C Γ M
  pure ⟨ms, σ⟩

theorem firing_exact (Γ : Ctx S) :
    (firing C R Γ).isSome ↔ Nonempty (Instance R Γ) := by
  constructor
  · intro yes
    obtain ⟨f, _⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨f⟩
  · rintro ⟨f⟩
    obtain ⟨_, hσ⟩ := Option.isSome_iff_exists.mp ((valuation_exact C _ _).mpr ⟨f.close⟩)
    obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp ((bodies_exact C _ _).mpr ⟨f.body⟩)
    simp only [firing, hσ, hm]
    rfl

theorem event_exact (Γ : Ctx S) :
    (firing C R Γ).isSome ↔
      ∃ source target : Term S Γ R.sort, Nonempty (Event R source target) := by
  rw [firing_exact]
  exact ⟨fun ⟨f⟩ => ⟨f.source, f.target, ⟨⟨f, rfl, rfl⟩⟩⟩,
    fun ⟨_, _, ⟨e⟩⟩ => ⟨e.firing⟩⟩

theorem closed_exact :
    (firing C R []).isSome ↔ ∃ source target, R.RootStep source target := by
  simp only [event_exact, Event.closed_iff_rootStep]

/-- Availability is stable under every ambient substitution, including
weakening. The two searches may choose different witnesses. -/
theorem along (σ : Sub S Γ Δ) (yes : (firing C R Γ).isSome) :
    (firing C R Δ).isSome := by
  obtain ⟨f⟩ := (firing_exact C R Γ).mp yes
  exact (firing_exact C R Δ).mpr ⟨f.map σ⟩

end Mettapedia.OSLF.Binding.ContextualRootEvents.Inhabitation
