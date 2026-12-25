module

public import Mettapedia.GSLT.Dedukti.LawsOfRuleTyping

/-!
# Leaving out a variable that does not occur

If computing is confluent and keeps types, then a variable of the context that occurs neither in a term nor in its type
can be left out (`StepsKeepTypes.strengthens`). The type of a term without the variable is computed until it does not
mention the variable either, and what is computed is still a type.

So this has to be true of every signature whose rewrite rules keep types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.StepsKeepTypes

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst subst0 Ctx ctxLookup)

variable {theory : Theory} (T : StepsKeepTypes theory theory)
include T

/-- What has a type after an insertion has a type before it, and the two types are convertible. -/
theorem typed_before (t : Term) : ∀ {σ : Nat → Term} {Δ Δ' : Ctx} {B : Term}, Inserted σ Δ Δ' →
    WellFormedCtx LFProfile.standardLF theory Δ → WellFormedCtx LFProfile.standardLF theory Δ' →
      LambdaPiModulo theory Δ' (inst σ t) B → ∃ A, LambdaPiModulo theory Δ t A ∧ Conv theory (inst σ A) B := by
  induction t with
  | srt s =>
    intro σ Δ Δ' B inserted _ _ typed
    obtain ⟨s', sorted, same⟩ := HasType.sort_inv (source := s) typed
    exact ⟨.srt s', .sort sorted, same⟩
  | con c =>
    intro σ Δ Δ' B inserted _ _ typed
    obtain ⟨A, found, same⟩ := HasType.con_inv (name := c) typed
    exact ⟨A, .con found, ((T.types _ _ found).inst σ).symm ▸ same⟩
  | var i =>
    intro σ Δ Δ' B inserted _ _ typed
    obtain ⟨j, here, there⟩ := inserted.moved.lookup i
    rw [inst_var, here] at typed
    obtain ⟨_, found, same⟩ := typed.var_inv
    rw [there] at found
    obtain ⟨A, before, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨A, .var before, same⟩
  | pi A B first second =>
    intro σ Δ Δ' C inserted formed formed' typed
    rw [inst_pi] at typed
    obtain ⟨_, s, _, domain, codomain, rule, same⟩ := typed.pi_inv
    obtain ⟨A₁, hA, sameA⟩ := first inserted formed formed' domain
    have hA := T.of_sort formed hA (Conv.of_inserted (b := .srt _) T.bodies inserted sameA)
    obtain ⟨B₁, hB, sameB⟩ := second (inserted.under A) (.cons formed hA) (.cons formed' domain) codomain
    have hB := T.of_sort (.cons formed hA) hB (Conv.of_inserted (b := .srt s) T.bodies (inserted.under A) sameB)
    exact ⟨.srt _, .pi hA hB rule, same⟩
  | lam A b first second =>
    intro σ Δ Δ' C inserted formed formed' typed
    rw [inst_lam] at typed
    obtain ⟨B, _, s, _, domain, codomain, rule, body, same⟩ := typed.lam_inv
    obtain ⟨A₁, hA, sameA⟩ := first inserted formed formed' domain
    have hA := T.of_sort formed hA (Conv.of_inserted (b := .srt _) T.bodies inserted sameA)
    obtain ⟨B₁, hb, sameB⟩ := second (inserted.under A) (.cons formed hA) (.cons formed' domain) body
    have sorted : ∃ s, LambdaPiModulo theory (A :: Δ) B₁ (.srt s) := by
      rcases hb.correct T.bodies T.types T.signature (.cons formed hA) with ⟨s, rfl, top⟩ | sorted
      · cases s with
        | type => cases top
        | kind => exact (T.not_kind (.cons formed' domain) codomain (.symm _ _ sameB)).elim
      · exact sorted
    obtain ⟨s, sorted⟩ := sorted
    obtain ⟨rfl, -⟩ := standardLF_product rule
    refine ⟨.pi A B₁, .lam hA sorted (standardLF_rule s) hb, ?_⟩
    rw [inst_pi]
    exact .trans _ _ _ (Conv.pi (.refl _) sameB) same
  | app f a first second =>
    intro σ Δ Δ' C inserted formed formed' typed
    obtain ⟨A, B, function, argument, same⟩ := HasType.app_inv (function := inst σ f) (argument := inst σ a) typed
    obtain ⟨P, hf, sameP⟩ := first inserted formed formed' function
    obtain ⟨_, left, right⟩ := (conv_iff_joinable T.confluent).mp sameP
    obtain ⟨A', B', rfl, domains, codomains⟩ := right.pi_inv T.headed
    obtain ⟨_, product, steps⟩ := Reduces.of_inserted T.bodies T.determined inserted left
    obtain ⟨A₀, B₀, rfl, rfl, rfl⟩ := inserted.renames.pi_of product
    have sorted : ∃ s, LambdaPiModulo theory Δ (.pi A₀ B₀) (.srt s) := by
      rcases hf.correct T.bodies T.types T.signature formed with ⟨s, rfl, _⟩ | ⟨s, sorted⟩
      · cases (srt_normal T.headed s).reflTransGen_eq steps
      · exact ⟨s, T.reduces formed sorted steps⟩
    obtain ⟨_, sorted⟩ := sorted
    obtain ⟨_, _, _, domain, _⟩ := sorted.pi_inv
    obtain ⟨A₁, ha, sameA⟩ := second inserted formed formed' argument
    have fits : Conv theory A₁ A₀ := Conv.of_inserted T.bodies inserted (.trans _ _ _ sameA domains.conv)
    refine ⟨subst0 a B₀, .app (.conv hf steps.conv sorted) (.conv ha fits domain), ?_⟩
    rw [inst_subst0]
    exact .trans _ _ _ (Conv.subst T.bodies (.symm _ _ codomains.conv) 0 (inst σ a)) same

/-- A context is well formed if it is so after an insertion. -/
theorem formed_before {σ : Nat → Term} {Δ Δ' : Ctx} (inserted : Inserted σ Δ Δ') :
    WellFormedCtx LFProfile.standardLF theory Δ' → WellFormedCtx LFProfile.standardLF theory Δ := by
  induction inserted with
  | here D Δ =>
    rintro (_ | ⟨formed, _⟩)
    exact formed
  | under A inserted ih =>
    rintro (_ | ⟨formed', sorted⟩)
    have formed := ih formed'
    obtain ⟨_, hA, same⟩ := T.typed_before A inserted formed formed' sorted
    exact .cons formed (T.of_sort formed hA (Conv.of_inserted (b := .srt _) T.bodies inserted same))

/-- **If computing keeps types, then a variable that does not occur can be left out.** -/
theorem strengthens : theory.Strengthens LFProfile.standardLF := by
  intro σ Δ Δ' t A inserted formed' typed
  have formed := T.formed_before inserted formed'
  obtain ⟨B, ht, same⟩ := T.typed_before t inserted formed formed' typed
  have same := Conv.of_inserted T.bodies inserted same
  rcases typed.correct T.bodies T.types T.signature formed' with ⟨s, sort, _⟩ | ⟨s, sorted⟩
  · obtain rfl := inserted.renames.srt_of sort.symm
    exact T.of_sort formed ht same
  · obtain ⟨_, hA, kind⟩ := T.typed_before A inserted formed formed' sorted
    exact .conv ht same (T.of_sort formed hA (Conv.of_inserted (b := .srt s) T.bodies inserted kind))

end Mettapedia.GSLT.Dedukti.StepsKeepTypes
