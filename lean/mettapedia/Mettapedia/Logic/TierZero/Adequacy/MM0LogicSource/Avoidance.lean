module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Soundness

/-!
# Expressions for what is supplied to an axiom

A term of a page in which certain variables do not occur is a term over the other variables (`avoiding`). So
what is supplied for a regular variable of an axiom can be printed as an expression of MM0 that does not
mention the bound variables on which the regular variable must not depend (`printed_supply`). The expression
can use new dummy variables, and it has the value of the term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (DummyAllowedVal GroundRegular)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding

/-! ## Terms without certain variables -/

section
variable {S : Signature}

/-- The variables without a property form a context. -/
theorem others_exist : ∀ (Δ : Ctx S) (bad : (s : S.Srt) → Var Δ s → Prop), ∃ (Δ₀ : Ctx S) (ρ : Ren S Δ₀ Δ),
    (∀ s v, ¬ bad s (ρ s v)) ∧ ∀ s v, ¬ bad s v → ∃ v₀, ρ s v₀ = v
  | [], _ => ⟨[], fun _ v => (nomatch v), fun _ v => (nomatch v), fun _ v => (nomatch v)⟩
  | b :: Δ, bad => by
    obtain ⟨Δ₀, ρ, never, every⟩ := others_exist Δ fun s v => bad s (.succ v)
    by_cases first : bad b .zero
    · refine ⟨Δ₀, fun s v => .succ (ρ s v), never, fun s v good => ?_⟩
      cases v with
      | zero => exact absurd first good
      | succ v =>
        obtain ⟨v₀, rfl⟩ := every s v good
        exact ⟨v₀, rfl⟩
    · refine ⟨b :: Δ₀, liftRen ρ [b], fun s v => ?_, fun s v good => ?_⟩
      · cases v with
        | zero => exact first
        | succ v => exact never s v
      · cases v with
        | zero => exact ⟨.zero, rfl⟩
        | succ v =>
          obtain ⟨v₀, rfl⟩ := every s v good
          exact ⟨.succ v₀, rfl⟩

/-- A variable below binders is one of the binders or an old one. -/
theorem lift_cases {Δ : Ctx S} {s : S.Srt} : ∀ (bs : List S.Srt) (v : Var (bs ++ Δ) s),
    (∀ {Δ₀ : Ctx S} (ρ : Ren S Δ₀ Δ), ∃ v₀, liftRen ρ bs s v₀ = v) ∨ ∃ v' : Var Δ s, v = weakenVar bs v'
  | [], v => .inr ⟨v, rfl⟩
  | _ :: _, .zero => .inl fun _ => ⟨.zero, rfl⟩
  | _ :: bs, .succ v => match lift_cases bs v with
    | .inl h => .inl fun ρ => (h ρ).elim fun v₀ eq => ⟨.succ v₀, congrArg Var.succ eq⟩
    | .inr ⟨v', eq⟩ => .inr ⟨v', congrArg Var.succ eq⟩

/-- The term comes from a context, along a renaming that reaches the variables that occur in it. -/
def Restricts {Δ : Ctx S} {s : S.Srt} (t : Term S Δ s) : Prop := ∀ (Δ₀ : Ctx S) (ρ : Ren S Δ₀ Δ),
  (∀ c (v : Var Δ c), countVar v t ≠ 0 → ∃ v₀, ρ c v₀ = v) → ∃ t₀, rename ρ t₀ = t

theorem restricts_arguments : ∀ {as : List (List S.Srt × S.Srt)} {Δ : Ctx S} (xs : Args S as Δ),
    EachArgument Restricts xs → ∀ (Δ₀ : Ctx S) (ρ : Ren S Δ₀ Δ),
      (∀ c (v : Var Δ c), countVarArgs v xs ≠ 0 → ∃ v₀, ρ c v₀ = v) → ∃ xs₀, renameArgs ρ xs₀ = xs
  | _, _, .nil, _, _, _, _ => ⟨.nil, rfl⟩
  | _, _, .cons (bs := bs) x xs, each, Δ₀, ρ, reach => by
    obtain ⟨x₀, hx⟩ := each.1 (bs ++ Δ₀) (liftRen ρ bs) fun c v occurs => by
      rcases lift_cases bs v with h | ⟨v', rfl⟩
      · exact h ρ
      · obtain ⟨v₀, rfl⟩ := reach c v' (by simp only [countVarArgs]; omega)
        exact ⟨weakenVar bs v₀, liftRen_weakenVar ρ v₀ bs⟩
    obtain ⟨xs₀, hxs⟩ := restricts_arguments xs each.2 Δ₀ ρ fun c v occurs =>
      reach c v (by simp only [countVarArgs]; omega)
    exact ⟨.cons x₀ xs₀, by rw [renameArgs, hx, hxs]⟩

theorem restricts {Δ : Ctx S} {s : S.Srt} (t : Term S Δ s) : Restricts t := by
  refine termInduction (P := Restricts) (fun v Δ₀ ρ reach => ?_) (fun o xs each Δ₀ ρ reach => ?_) t
  · obtain ⟨v₀, rfl⟩ := reach _ v (by simp [countVar, sameVar_self])
    exact ⟨.var v₀, rfl⟩
  · obtain ⟨xs₀, rfl⟩ := restricts_arguments xs each Δ₀ ρ reach
    exact ⟨.op o xs₀, rfl⟩

/-- **A term in which certain variables do not occur is a term over the others.** -/
theorem avoiding {Δ : Ctx S} {s : S.Srt} (t : Term S Δ s) (bad : (s : S.Srt) → Var Δ s → Prop)
    (absent : ∀ c v, bad c v → countVar v t = 0) : ∃ (Δ₀ : Ctx S) (ρ : Ren S Δ₀ Δ) (t₀ : Term S Δ₀ s),
      rename ρ t₀ = t ∧ ∀ c v, ¬ bad c (ρ c v) := by
  obtain ⟨Δ₀, ρ, never, every⟩ := others_exist Δ bad
  obtain ⟨t₀, eq⟩ := restricts t Δ₀ ρ fun c v occurs => every c v fun h => occurs (absent c v h)
  exact ⟨Δ₀, ρ, t₀, eq, never⟩
end

/-! ## Printing what is supplied -/

section
variable {H : Sorts} {V : Type} {T : Kernel.Theory} {cs : List (Scheme H Constructor)}
  {L : Layout T.termSignature cs V} {ctx : Context} {Ω : List (Ty H V)}

/-- What MM0 requires of the bound variables of its terms, for a page to express them: their sorts are allowed for
dummy variables. -/
def BinderSorts (T : Kernel.Theory) : Prop := ∀ {f d}, T.termSignature f = some d → ∀ {u s : Nat},
  d.arguments[u]? = some (.bound s) → DummyAllowedVal T s

/-- **A term of the page is the value of an expression**, which mentions only bound variables that occur in the term
and new dummy variables. Its value depends on the variables that occur only. -/
theorem printed_supply (defined : Defined T.termSignature T.definitions) (ground : GroundRegular ctx)
    (binders : BinderSorts T) {a : Ty H V} (p : Tm (contextNames L ctx) Ω a) {s : Nat} (sort : a = L.srt s)
    (bad : (a : Ty H V) → Var Ω a → Prop)
    (absent : ∀ a v, bad a v → countVar (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) v p = 0)
    {ctx' : Context} (ext : Extended (DummyAllowedVal T) ctx ctx') {w : (a : Ty H V) → Var Ω a → Nat}
    (known : ∀ s (v : Var Ω (L.srt s)), ctx'[w _ v]? = some (.bound s)) :
    ∃ ctx'', Extended (DummyAllowedVal T) ctx' ctx'' ∧ ∃ g, HasType T.termSignature ctx'' g [] s ∧
      (∀ (M : Stack) (ν : Valuation Ω), (∀ s (v : Var Ω (L.srt s)), ¬ bad _ v → ν _ v = lookup (w _ v) M) →
        eval (symbolValue T.termSignature T.definitions) (plainReading ctx (regularPositions ctx)) g [] M =
          meaning L ctx p ν) ∧
      ∀ z, HasVar ctx'' z g → ctx'.length ≤ z ∨ ∃ s, ∃ v : Var Ω (L.srt s), ¬ bad _ v ∧ w _ v = z := by
  obtain ⟨Ω₀, ρ, p₀, rfl, never⟩ := avoiding (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) p bad absent
  obtain ⟨Γ, μ, reach⟩ := L.reached Ω₀
  obtain ⟨t, same⟩ := L.purified defined p₀ s sort Γ μ reach
  have positions : ∀ x ∈ regularPositions ctx, ∃ s, ctx[x]? = some (.regular s ∅) := fun x hx => by
    obtain ⟨s, deps, h⟩ := (mem_regularPositions_iff _ _).mp hx
    exact ⟨s, h.trans (by rw [ground _ (List.mem_of_getElem? h) s deps rfl])⟩
  obtain ⟨ctx'', ext', g, prints⟩ := printed (regularPositions_nodup ctx) positions binders t ctx' ext
    (fun s v => w _ (ρ _ (μ s v))) fun s v => known s _
  refine ⟨ctx'', ext', g, prints.typed, fun M ν agree => ?_, fun z occurs => ?_⟩
  · refine (prints.same _ M).trans (Eq.trans ?_ ((same _ fun a v => ν a (ρ a v)).trans (value_rename _ ρ p₀ ν).symm))
    exact congrArg (value _ t) (funext fun s => funext fun v => (agree s _ (never _ _)).symm)
  · rcases prints.uses z occurs with h | ⟨s', v, eq⟩
    · exact .inl h
    · exact .inr ⟨s', ρ _ (μ s' v), never _ _, eq⟩
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
