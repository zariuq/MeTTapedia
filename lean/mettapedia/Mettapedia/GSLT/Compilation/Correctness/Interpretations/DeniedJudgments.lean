module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PathImages
public import Mettapedia.GSLT.Compilation.Correctness.AbsentPremisesInFamilies

/-!
# What `not J(a)` says in a checked module

A module declares a judgment `not:J` with the inputs of `J` and no inference for it. By `Program.denial_iff` a claim
`not:J(a)` holds exactly when no claim `J(a, b)` holds, in the same context and under the same hypotheses. So a premise
`not J(a)`, or the same as a condition of a rewrite or an equation, says what is written.

The proof looks at the last inference for a judgment (`Program.rule_of_judgment`): it is an instance of a declared
inference, a hypothesis, an answer of a provider, or the same claim written in another way.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open DependentJudgments
open Motion (Query observe InstanceAt)
open Motion.Display (Related)

variable {P : Program} {n : ℕ} {Γ : Context n} {hs : List (Call P.root.judgments n)} {c : Call P.root.judgments n}

private theorem direct_judgment {D : Query P.root → Prop} {q : Query P.root} (go : Motion.Direct P.root D q)
    (form : q = ⟨n, Γ, hs, .judgment c⟩) : InstanceAt P.root D q ∨ c ∈ hs := by
  cases go with
  | source used => exact .inl used
  | assumption _ _ _ member =>
    cases form
    exact .inr member
  | structural _ different =>
    subst form
    cases different
  | conversion => cases form

/-- **The last inference for a judgment**: a declared inference, a hypothesis, an answer of a provider, or the same
claim in another spelling. -/
theorem rule_of_judgment {x : P.Claim} (form : x.val = ⟨n, Γ, hs, .judgment c⟩) {ps : List P.Claim}
    (rule : P.system.rule x ps) :
    InstanceAt P.root (· ∈ ps.map Subtype.val) x.val ∨ c ∈ hs ∨
      (∃ s ∈ P.services, (P.root.judgments.get c.index).header.name = s.name) ∨ ∃ r, ps = [r] ∧ Shows r x := by
  obtain ⟨q, typed⟩ := x
  obtain rfl : q = _ := form
  rcases rule with ordinary | ⟨use, granted, rfl⟩
  · have go := (Motion.Consequences.used_iff P.root (· ∈ ps.map Subtype.val) _).mpr ⟨_, ordinary, fun _ mem => mem⟩
    exact (direct_judgment go rfl).imp id .inl
  · rcases use with ⟨k, center, before, inner, after⟩ | (law | ⟨i, j, ps⟩) | ⟨fuel | i, r⟩
    · have part := P.central granted
      have here : (⟨⟨n, Γ, hs, .judgment c⟩, typed⟩ : P.Claim) = center := by
        have one := (Bool.and_eq_true_iff.mp granted).2
        split at one
        · exact of_decide_eq_true one
        · cases one
      subst here
      rcases k with j | j
      · obtain ⟨_, _, _, _, _, _, step⟩ := P.at_position part
        simp [Port.child] at step
      · obtain ⟨s, found, step⟩ := Option.bind_eq_some_iff.mp part
        refine .inr (.inr (.inl ⟨s, List.mem_of_getElem? found, ?_⟩))
        obtain ⟨_, named, _⟩ := Option.bind_eq_some_iff.mp step
        simpa [guard] using named
    · obtain ⟨_, _, _, seen, _⟩ := (P.conversion_iff .modulo _ law).mp granted
      cases seen
    · obtain ⟨s, found, supported⟩ := (P.provider_iff .modulo _ i j ps).mp granted
      refine .inr (.inr (.inl ⟨s, List.mem_of_getElem? found, ?_⟩))
      rcases s with ⟨name, _ | _ | _ | _⟩ <;> simp_all [Service.supports, Service.picks]
    · exact .inr (.inr (.inr ⟨r, rfl, fuel, display_iff.mp granted⟩))
    · obtain ⟨_, _, seen⟩ := (P.congruence_iff .modulo _ r i).mp granted
      simp [equationContext] at seen

/-- Two claims with the same judgment that display one another have arguments that display one another. -/
theorem shows_judgment {r x : P.Claim} (shown : Shows r x) (form : x.val = ⟨n, Γ, hs, .judgment c⟩) :
    ∃ (ks : List (Call P.root.judgments n)) (values : Assignment (P.root.judgments.get c.index).count n),
      r.val = ⟨n, Γ, ks, .judgment ⟨c.index, values⟩⟩ ∧ (∀ q, q ∈ ks ↔ q ∈ hs) ∧
        ∀ i, Related P.root (values i) (c.values i) := by
  obtain ⟨fuel, agrees⟩ := shown
  obtain ⟨⟨k, Δ, ks, g⟩, typed⟩ := r
  obtain ⟨h, hs', pairs, made, facts, written, related⟩ := Motion.Display.agrees_sound P.root agrees
  have now := made.trans form
  cases now
  cases g with
  | judgment d =>
    simp only [Motion.fields] at written
    split at written
    · rename_i index
      obtain ⟨j, values⟩ := d
      obtain ⟨j', values'⟩ := c
      cases index
      cases written
      refine ⟨ks, values, rfl, facts, fun i => ?_⟩
      have place : (values i, values' i) ∈ (forward values).zip (forward values') := by
        refine List.mem_iff_getElem.mpr ⟨i.rev.val, lt_of_lt_of_eq i.rev.isLt (by simp [forward]), ?_⟩
        simp only [forward, List.getElem_zip, List.getElem_ofFn, Fin.eta, Fin.rev_rev]
      exact related _ place
    · cases written
  | _ => cases written

/-- **What `not J(a)` says**: the claim holds exactly when no claim `J(a, b)` does. The judgment `not:J` has no
inference and no provider, and no hypothesis assumes it. -/
theorem denial_iff {table : List (Denial P.root.judgments)} {holds : Set P.Claim}
    (meaning : (P.negations table).theory.Meaning holds) {d : Denial P.root.judgments} (listed : d ∈ table)
    (undeclared : ∀ (i : P.root.Index) (c : Call P.root.judgments (P.root.atIndex i).size),
      (P.root.atIndex i).conclusion = .judgment c → c.index ≠ d.denial)
    (unprovided : ∀ s ∈ P.services, (P.root.judgments.get d.denial).header.name ≠ s.name)
    {asked : Assignment (P.root.judgments.get d.denial).count n} (unassumed : ∀ q ∈ hs, q.index ≠ d.denial)
    {x : P.Claim} (form : x.val = ⟨n, Γ, hs, .judgment ⟨d.denial, asked⟩⟩) :
    x ∈ holds ↔ ∀ y ∈ (P.negations table).denied x, y ∉ holds := by
  refine (P.negations table).denial_iff meaning ⟨d, listed, n, Γ, hs, asked, form⟩
    {y | ∃ ks values, y.val = ⟨n, Γ, ks, .judgment ⟨d.denial, values⟩⟩ ∧ (∀ q, q ∈ hs ↔ q ∈ ks) ∧
      ∀ i, Related P.root (asked i) (values i)}
    ⟨hs, asked, form, fun _ => Iff.rfl, fun _ => .same _⟩ ?_ ?_
  · rintro y ps ⟨ks, values, form, facts, related⟩ rule
    rcases rule_of_judgment form rule with ⟨i, k, Δ, js, σ, made, _⟩ | member | ⟨s, member, named⟩ | ⟨r, rfl, shown⟩
    · have now : Name.judgment d.denial = P.name (⟨k, Δ, js, (P.root.atIndex i).conclusion.atSub σ⟩ : Query P.root) :=
        congrArg P.name (form.symm.trans made)
      cases written : (P.root.atIndex i).conclusion with
      | judgment c =>
        rw [written] at now
        exact absurd (Name.judgment.inj now).symm (undeclared i c written)
      | _ =>
        rw [written] at now
        exact nomatch now
    · exact absurd rfl (unassumed _ ((facts _).mpr member))
    · exact absurd named (unprovided s member)
    · obtain ⟨ks', values', form', facts', related'⟩ := shows_judgment shown form
      exact ⟨r, List.mem_singleton_self r, ks', values', form', fun q => (facts q).trans (facts' q).symm,
        fun i => (related i).trans (related' i).symm⟩
  · rintro y ⟨ks, values, form', facts, related⟩ ⟨_, lacks⟩
    refine ⟨⟨d, listed, n, Γ, hs, asked, form⟩, ?_⟩
    rintro w ⟨e, member, k, Δ, js, js', asked', values', first, second, facts', related'⟩
    refine lacks w ?_
    have now := form.symm.trans first
    obtain ⟨j, i, input⟩ := e
    cases now
    exact ⟨⟨_, i, input⟩, member, n, Γ, ks, js', values, values', form', second,
      fun q => (facts q).symm.trans (facts' q), fun i => (related _).symm.trans (related' i)⟩

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
