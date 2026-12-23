module

public import Mettapedia.OSLF.Syntax.DefinedOperations
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputedStatements
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ProofSubstitution
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ValuesForUnknowns

/-!
# Equations that are decided by unfolding definitions

A proof for a computed checker leaves equations `l == r` (`ComputedStatements`). Whether they can be decided depends on
the page. This file decides them for a page whose equations define operations by terms.

* `Page.holds_of_derivable`: a condition on tests that the laws and the inferences hand on holds of every test that is
  derived from declared judgments. This is for every page.
* `SameUnfolding T n`: the claim is an equation between terms of one sort, and both sides become the same term when the
  definitions `T` are unfolded `n` times. The laws of equality hand this on (`sameUnfolding_laws`), and a function to
  the truth values computes it (`sameUnfolding_iff`).
* `Page.DefinedBy B T n`: the definitions `T` are equations of the page, and both sides of every equation of the page
  have the same unfolding. It is enough to know this of the inferences themselves (`Page.definedBy`).
* `Page.DefinedBy.equation_iff`: then an equation is derivable from declared judgments exactly when both sides have the
  same unfolding. `Page.DefinedBy.proved_equation_iff` says the same for the checker of the page.

Under an assumed equation this is false: `a == b` follows from the hypothesis `a == b` (`Page.assumed_test`).

For a language definition the condition is computed. `definitionsOf` finds the operations that are defined: those that
stand with their own arguments on the left side of an equation without premises. `equationsUnfold` compares the
unfoldings of both sides of every equation. If they agree, then the program that finds the statement of a proof also
decides the equations that the proof leaves out (`accepts_iff_approvesByUnfolding`, `checked_iff_approvesByUnfolding`).

Two kinds of equations do not pass this check. One is an equation that computes, such as the evaluation of a function at
an argument. Its left side is not an operation with its own arguments, and unfolding does not make both sides equal. The
other is an equation with sort parameters. Only equations without them are looked at.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act)
open Mettapedia.OSLF.Binding.DerivedSigMor (slots emptySub emptySub_unique)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities change atContext)
open GuardedPremises (Local Facts Query supply unit empty)
open ParametricDecode (Declarations)
open ParametricSource (objects ParameterTerms)
open SuppliedJudgments
open FamilyFormation (Reading Site DerivesWith derivesWith_closed)

variable {H : Sorts} {V : Type}

theorem tested_injective {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
    {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)} :
    ∀ {j j' : JudgmentAt (arities cs tests V) B Γ}, tested (decl := decl) j = tested j' → j = j'
  | ⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩, same => by cases same; rfl

/-! ## A condition on tests -/

section Condition
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation} (L : Page cs decl tests) [DecidableEq V]
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (C : GuardedPremises.Interpretation B)
  (E : Laws tests B)

/-- **What laws and inferences hand on holds of every derivable test.** Let a condition `M` on tests be handed on by
every law, and by every inference that concludes a test, from the tests that it asks for under declared judgments to the
one that it concludes. Then `M` holds of every test that is derived from declared judgments. -/
theorem Page.holds_of_derivable
    {M : ∀ ⦃Γ : List (Ty H V)⦄, JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Γ → Prop}
    (laws : ∀ {Γ ps j}, E Γ ps j → (∀ p ∈ ps, M p.2) → M j)
    (inferences : ∀ (s : L.Site) {Ω : List (Ty H V)} (σ : L.Parameters s → Ty H V) (θ : L.Values B Ω s σ)
      {j : JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Ω},
        (∀ c ∈ L.checks s, (∀ h ∈ c.hypotheses, Proved h) → M (read (rs := tests) σ θ _ c.judgment)) →
          answer (rs := table decl tests) σ θ (L.conclusion s) = tested j → M j)
    {q : Query (table decl tests) B} (derived : DerivesWith L.logic B C (E.instances decl) q)
    (given : ∀ h ∈ q.hypotheses, Proved h) {j} (test : q.conclusion = tested j) : M j := by
  have all : (∀ h ∈ q.hypotheses, Proved h) → ∀ {j}, q.conclusion = tested j → M j := by
    refine derived (fun q => (∀ h ∈ q.hypotheses, Proved h) → ∀ {j}, q.conclusion = tested j → M j)
      ((L.closed_logic B C _).mpr ⟨?_, ?_⟩) ?_
    · intro Γ hs i mem given j test
      have proved : Proved i := given i mem
      rw [show i = tested j from test] at proved
      cases proved
    · intro s Ω σ θ hs _ checks given j test
      refine inferences s σ θ (fun c mem own => checks c mem (fun h inside => ?_) rfl) test
      rcases List.mem_append.mp inside with inside | inside
      · obtain ⟨h, present, rfl⟩ := List.mem_map.mp inside
        exact own h present
      · obtain ⟨h, present, rfl⟩ := List.mem_map.mp inside
        exact given h present
    · intro ps q instanced all given j test
      obtain ⟨hs, law⟩ := instanced
      obtain rfl := tested_injective test
      refine laws law fun p mem => all _ (List.mem_map_of_mem mem) (fun h inside => ?_) rfl
      obtain ⟨h, present, rfl⟩ := List.mem_map.mp inside
      exact given h present
  exact all given test

/-- What is assumed is derivable. So under assumed tests the condition on the hypotheses cannot be left out. -/
theorem Page.assumed_test {Γ : List (Ty H V)} (j : JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Γ) :
    DerivesWith L.logic B C (E.instances decl) ⟨Γ, [tested j], tested j⟩ :=
  (derivesWith_closed L.logic B C (E.instances decl)).1.hypothesis (List.mem_singleton_self _)
end Condition

/-! ## Terms with the same unfolding -/

section Unfolding
variable {cs : Schemes H Constructor} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  (T : Definitions (Constructor.signature (CollectionSplices.extend cs) V)) (n : Nat) {Γ : List (Ty H V)}

/-- **The claim is an equation between terms of one sort with the same unfolding.** The definitions `T` are unfolded `n`
times. -/
def SameUnfolding ⦃Γ : List (Ty H V)⦄
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B Γ) : Prop :=
  ∃ (s : Ty H V) (l r : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s),
    j = equal l r ∧ (unfold T)^[n] l = (unfold T)^[n] r

theorem equal_injective {s : Ty H V} {l r l' r' : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s}
    (same : equal l r = equal l' r') : l = l' ∧ r = r' := by
  cases same
  exact ⟨rfl, rfl⟩

theorem sameUnfolding_equal {s : Ty H V} {l r : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s} :
    SameUnfolding T n (equal l r) ↔ (unfold T)^[n] l = (unfold T)^[n] r := by
  refine ⟨fun ⟨s', l', r', same, unfolded⟩ => ?_, fun same => ⟨s, l, r, rfl, same⟩⟩
  obtain rfl : s = s' := congrArg (fun j : JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B Γ =>
    (j.head.arguments : Parameter ["A", "B"] → Ty H V) ⟨"A", List.mem_cons_self⟩) same
  cases same
  exact unfolded

theorem unfoldArgs_of_places : ∀ {ps : List (List (Ty H V) × Ty H V)}
    (xs ys : Args (ParameterTerms (CollectionSplices.extend cs) B) ps Γ),
      (∀ p ∈ places xs ys, SameUnfolding T n p.2) → (unfoldArgs T)^[n] xs = (unfoldArgs T)^[n] ys
  | _, .nil, .nil, _ => rfl
  | _, .cons _ xs, .cons _ ys, all => by
      rw [iterate_unfoldArgs_cons, iterate_unfoldArgs_cons, (sameUnfolding_equal T n).mp (all _ List.mem_cons_self),
        unfoldArgs_of_places xs ys fun p mem => all p (List.mem_cons_of_mem _ mem)]

/-- **The laws of equality hand it on.** -/
theorem sameUnfolding_laws {ps} {j : JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B Γ}
    (law : equality (cs := cs) (B := B) Γ ps j) (all : ∀ p ∈ ps, SameUnfolding T n p.2) : SameUnfolding T n j := by
  cases law with
  | refl t => exact ⟨_, t, t, rfl, rfl⟩
  | symm l r =>
      exact (sameUnfolding_equal T n).mpr ((sameUnfolding_equal T n).mp (all _ (List.mem_singleton_self _))).symm
  | trans l m r =>
      have first := (sameUnfolding_equal T n).mp (all ⟨[], equal l m⟩ List.mem_cons_self)
      have second := (sameUnfolding_equal T n).mp (all ⟨[], equal m r⟩ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact (sameUnfolding_equal T n).mpr (first.trans second)
  | congr o xs ys =>
      exact (sameUnfolding_equal T n).mpr (iterate_unfold_op T n o xs ys (unfoldArgs_of_places T n xs ys all))

/-! ### It is computed -/

section Computed
variable [DecidableEq V] [DecidableEq cs.Site] [DecidableEq B.Names]

/-- Whether the claim is an equation between terms of one sort with the same unfolding. -/
def sameUnfolding : JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B Γ → Bool
  | ⟨⟨.holds .equation, τ⟩, .cons (bs := []) l (.cons (bs := []) r .nil)⟩ =>
      decide ((⟨⟨.holds .equation, τ⟩, .cons (bs := []) ((unfold T)^[n] l) (.cons (bs := []) ((unfold T)^[n] r) .nil)⟩ :
        JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B Γ) =
          equal ((unfold T)^[n] l) ((unfold T)^[n] l))
  | _ => false

theorem sameUnfolding_iff : ∀ {j : JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B Γ},
    sameUnfolding T n j = true ↔ SameUnfolding T n j
  | ⟨⟨.holds .equation, τ⟩, .cons (bs := []) l (.cons (bs := []) r .nil)⟩ => by
      refine ⟨fun computed => ?_, fun ⟨s, l', r', same, unfolded⟩ => ?_⟩
      · have same := of_decide_eq_true computed
        let sorts (j : JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B Γ) :
          Parameter ["A", "B"] → Ty H V := j.head.arguments
        obtain ⟨s, rfl⟩ : ∃ s, τ = fun _ => s := ⟨τ ⟨"A", List.mem_cons_self⟩, congrArg sorts same⟩
        exact ⟨s, l, r, rfl, (equal_injective (l := (unfold T)^[n] l) (r := (unfold T)^[n] r) same).2.symm⟩
      · cases same
        exact decide_eq_true (congrArg (equal (cs := cs) (B := B) ((unfold T)^[n] l')) unfolded).symm
  | ⟨⟨.holds .step, _⟩, _⟩ => ⟨fun none => Bool.noConfusion none, fun ⟨_, _, _, same, _⟩ => by cases same⟩
  | ⟨⟨.path, _⟩, _⟩ => ⟨fun none => Bool.noConfusion none, fun ⟨_, _, _, same, _⟩ => by cases same⟩
  | ⟨⟨.apart, _⟩, _⟩ => ⟨fun none => Bool.noConfusion none, fun ⟨_, _, _, same, _⟩ => by cases same⟩
end Computed

end Unfolding

/-! ## A page whose equations unfold definitions -/

section Decided
variable {cs : Schemes H Constructor} {decl : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  {T : Definitions (Constructor.signature (CollectionSplices.extend cs) V)} {n : Nat}

/-- **The equations of the page are the definitions `T`, and what follows from them.** An operation with a definition is
equal to it, for all arguments, by an inference without premises. And whenever an inference concludes a claim about
computation, then this is an equation between terms with the same unfolding. -/
structure Page.DefinedBy (L : Page cs decl (JudgmentsWithProofs.claims H))
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))
    (T : Definitions (Constructor.signature (CollectionSplices.extend cs) V)) (n : Nat) : Prop where
  defines : ∀ {s : Ty H V} (o : (Constructor.signature (CollectionSplices.extend cs) V).Op s) {t}, T o = some t →
    ∀ {Γ : List (Ty H V)} (xs : Args (ParameterTerms (CollectionSplices.extend cs) B)
      ((Constructor.signature (CollectionSplices.extend cs) V).arity o) Γ),
        ∃ (i : L.Site) (σ : L.Parameters i → Ty H V) (θ : L.Values B Γ i σ), L.asks i = [] ∧ L.checks i = [] ∧
          answer (rs := table decl (JudgmentsWithProofs.claims H)) σ θ (L.conclusion i) =
            tested (equal (.op (.inl o) xs) (withArguments xs t))
  equations : ∀ (i : L.Site) {Γ : List (Ty H V)} (σ : L.Parameters i → Ty H V) (θ : L.Values B Γ i σ) {j},
    answer (rs := table decl (JudgmentsWithProofs.claims H)) σ θ (L.conclusion i) = tested j → SameUnfolding T n j

mutual
/-- **Every term is equal to its unfolding**, if every operation is equal to its definition. -/
theorem equal_unfold {D : Query (table decl (claims H)) B → Prop} (equal_terms : Congruent D)
    (defined : ∀ {s : Ty H V} (o : (Constructor.signature (CollectionSplices.extend cs) V).Op s) {t}, T o = some t →
      ∀ {Γ : List (Ty H V)} (hs : Facts (table decl (claims H)) B Γ) xs,
        D ⟨Γ, hs, tested (equal (.op (.inl o) xs) (withArguments xs t))⟩) :
    ∀ {Γ : List (Ty H V)} {s : Ty H V} (hs : Facts (table decl (claims H)) B Γ)
      (t : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s), D ⟨Γ, hs, tested (equal t (unfold T t))⟩
  | _, _, hs, .var _ => equal_terms.refl hs _
  | _, _, hs, .op (.inl o) xs => by
      have inside := equal_terms.congr (.inl o) xs (unfoldArgs T xs) (equal_unfoldArgs equal_terms defined hs xs)
      change D ⟨_, hs, tested (equal _ (unfoldAt T o (unfoldArgs T xs)))⟩
      unfold unfoldAt
      split
      · exact equal_terms.trans inside (defined o ‹_› hs _)
      · exact inside
  | _, _, hs, .op (.inr i) xs => equal_terms.congr (.inr i) xs _ (equal_unfoldArgs equal_terms defined hs xs)

theorem equal_unfoldArgs {D : Query (table decl (claims H)) B → Prop} (equal_terms : Congruent D)
    (defined : ∀ {s : Ty H V} (o : (Constructor.signature (CollectionSplices.extend cs) V).Op s) {t}, T o = some t →
      ∀ {Γ : List (Ty H V)} (hs : Facts (table decl (claims H)) B Γ) xs,
        D ⟨Γ, hs, tested (equal (.op (.inl o) xs) (withArguments xs t))⟩) :
    ∀ {Γ : List (Ty H V)} {ps : List (List (Ty H V) × Ty H V)} (hs : Facts (table decl (claims H)) B Γ)
      (xs : Args (ParameterTerms (CollectionSplices.extend cs) B) ps Γ),
        ∀ p ∈ places xs (unfoldArgs T xs), D ⟨p.1 ++ Γ, hs.map (·.weaken p.1), tested p.2⟩
  | _, _, _, .nil => fun _ none => (List.not_mem_nil none).elim
  | _, _, hs, .cons x xs => List.forall_mem_cons.mpr
      ⟨equal_unfold equal_terms defined _ x, equal_unfoldArgs equal_terms defined hs xs⟩
end

theorem equal_iterate_unfold {D : Query (table decl (claims H)) B → Prop} (equal_terms : Congruent D)
    (defined : ∀ {s : Ty H V} (o : (Constructor.signature (CollectionSplices.extend cs) V).Op s) {t}, T o = some t →
      ∀ {Γ : List (Ty H V)} (hs : Facts (table decl (claims H)) B Γ) xs,
        D ⟨Γ, hs, tested (equal (.op (.inl o) xs) (withArguments xs t))⟩)
    {Γ : List (Ty H V)} {s : Ty H V} (hs : Facts (table decl (claims H)) B Γ)
    (t : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) :
    ∀ n, D ⟨Γ, hs, tested (equal t ((unfold T)^[n] t))⟩
  | 0 => equal_terms.refl hs t
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact equal_terms.trans (equal_iterate_unfold equal_terms defined hs t n) (equal_unfold equal_terms defined hs _)

section Theorem
variable [DecidableEq V] (L : Page cs decl (JudgmentsWithProofs.claims H)) (C : GuardedPremises.Interpretation B)

/-- What a page derives with the laws of equality is closed under these laws and under substitution. -/
theorem Page.congruent : Congruent (DerivesWith L.logic B C ((equality (cs := cs) (B := B)).instances decl)) :=
  ⟨(derivesWith_closed L.logic B C _).2, fun {_ Δ} δ {_ hs' _} derived given =>
    L.derivesWith_moved C equality equality_stable derived Δ δ hs' given⟩

variable {L}

/-- **An equation is derivable from declared judgments exactly when both sides have the same unfolding.** -/
theorem Page.DefinedBy.equation_iff (definitions : L.DefinedBy B T n) {Γ : List (Ty H V)}
    {hs : Facts (table decl (JudgmentsWithProofs.claims H)) B Γ} (given : ∀ h ∈ hs, Proved h) {j} :
    DerivesWith L.logic B C (equality.instances decl) ⟨Γ, hs, tested j⟩ ↔ SameUnfolding T n j := by
  constructor
  · exact fun derived => L.holds_of_derivable C equality (sameUnfolding_laws T n)
      (fun i _ σ θ _ _ same => definitions.equations i σ θ same) derived given rfl
  · rintro ⟨s, l, r, rfl, same⟩
    have rules := (L.closed_logic B C _).mp (derivesWith_closed L.logic B C (equality.instances decl)).1
    have terms := L.congruent C
    have unfolded (t : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) :=
      equal_iterate_unfold (T := T) terms (fun {s} o {t} is {Δ} hs xs => by
        obtain ⟨i, σ, θ, noAsks, noChecks, same⟩ := definitions.defines o is xs
        refine cast (congrArg (fun j => DerivesWith L.logic B C (equality.instances decl) ⟨Δ, hs, j⟩) same)
          (rules.rule i σ θ hs ?_ ?_)
        · rw [noAsks]
          exact fun _ none => (List.not_mem_nil none).elim
        · rw [noChecks]
          exact fun _ none => (List.not_mem_nil none).elim) hs t n
    exact terms.trans (unfolded l) (same ▸ terms.symm (unfolded r))

omit [DecidableEq V] in
/-- The page in which every declared judgment carries a proof has the same equations. -/
theorem Page.DefinedBy.checkingPage {P : ProofSort H} (definitions : L.DefinedBy B T n) (W : L.Proofs P) :
    (L.checkingPage W).DefinedBy B T n where
  defines o t is Γ xs := by
    obtain ⟨i, σ, θ, noAsks, noChecks, same⟩ := definitions.defines o is xs
    have none (k : Fin (L.asks i).length) : False := by
      rw [noAsks] at k
      exact k.elim0
    refine ⟨i, σ, L.values θ fun k => (none k).elim, List.ofFn_eq_nil_iff.mpr (congrArg List.length noAsks),
      congrArg (List.map _) noChecks, ?_⟩
    exact forget_eq_tested ((L.forget_conclusion W ⟨σ, θ⟩ _).trans same)
  equations i Γ σ θ j same := by
    have parts : θ = L.values (fun n => θ (.inl n)) fun k => θ (.inr k) := funext fun
      | .inl _ => rfl
      | .inr _ => rfl
    refine definitions.equations i σ (fun n => θ (.inl n)) ?_
    exact (L.forget_conclusion W ⟨σ, fun n => θ (.inl n)⟩ fun k => θ (.inr k)).symm.trans
      (congrArg forget ((congrArg (fun θ => answer σ θ (W.answer i)) parts).symm.trans same))

/-- **The same for the checker of the page**: under judgments with proofs an equation is derivable exactly when both
sides have the same unfolding. -/
theorem Page.DefinedBy.proved_equation_iff {P : ProofSort H} (definitions : L.DefinedBy B T n) (W : L.Proofs P)
    {Γ : List (Ty H V)} {hs : Facts (table (withProofs P decl) (JudgmentsWithProofs.claims H)) B Γ}
    (given : ∀ h ∈ hs, Proved h) {j} :
    L.Derivable W B C equality ⟨Γ, hs, tested j⟩ ↔ SameUnfolding T n j := by
  have here := (definitions.checkingPage W).equation_iff C given (j := j)
  rwa [L.logic_checkingPage W] at here
end Theorem

end Decided

/-! ## It is enough to look at the inferences themselves -/

section Schemes
variable {cs : Schemes H Constructor} {decl : Schemes H Relation}

section Supply
variable {F B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {Γ Δ Ξ : List (Ty H V)}
  (b : OpenAssignment F.arity B.arity Γ)

/-- **Instances of an equation with the same unfolding on both sides have it, too.** -/
theorem SameUnfolding.supplied {T : Definitions (Constructor.signature (CollectionSplices.extend cs) V)} {n : Nat}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) F Ξ} (same : SameUnfolding T n j)
    (ρ : Local B Γ Δ) (κ : Local B Ξ Δ) : SameUnfolding T n (supply b ρ κ j) := by
  obtain ⟨s, l, r, rfl, same⟩ := same
  refine ⟨s, act b ρ κ l, act b ρ κ r, supply_equal b ρ κ l r, ?_⟩
  exact (iterate_unfold_act T n b ρ κ l).trans ((congrArg (act _ _ _) same).trans (iterate_unfold_act T n b ρ κ r).symm)
end Supply

/-- The names of the arguments of an operation, each with the sorts of its place. -/
abbrev argumentNames {s : Ty H V} (o : (Constructor.signature (CollectionSplices.extend cs) V).Op s) :
    Frame (Constructor.signature (CollectionSplices.extend cs) V) :=
  ⟨Fin ((Constructor.signature (CollectionSplices.extend cs) V).arity o).length,
    ((Constructor.signature (CollectionSplices.extend cs) V).arity o).get⟩

/-- An operation with names for its arguments. -/
abbrev atNames {s : Ty H V} (o : (Constructor.signature (CollectionSplices.extend cs) V).Op s) :
    Term (ParameterTerms (CollectionSplices.extend cs) (argumentNames o)) [] s :=
  .op (.inl o) (ownArguments _ _)

/-- **An inference of the page defines `o` by the term `t`**: it has no premises, and for some values of its unknowns it
concludes the equation between `o`, with names for its arguments, and `t`. -/
def Page.Defines (L : Page cs decl (JudgmentsWithProofs.claims H)) {s : Ty H V}
    (o : (Constructor.signature (CollectionSplices.extend cs) V).Op s)
    (t : Term (ParameterTerms (CollectionSplices.extend cs) (argumentNames o)) [] s) : Prop :=
  ∃ (i : L.Site) (σ : L.Parameters i → Ty H V) (a : L.Values (argumentNames o) [] i σ), L.asks i = [] ∧
    L.checks i = [] ∧
      answer (rs := table decl (JudgmentsWithProofs.claims H)) σ a (L.conclusion i) = tested (equal (atNames o) t)

/-- **It is enough to look at the inferences themselves.** If every definition is an inference, and every equation that
an inference concludes has the same unfolding on both sides, then the same holds for all instances. -/
theorem Page.definedBy {L : Page cs decl (JudgmentsWithProofs.claims H)}
    {T : Definitions (Constructor.signature (CollectionSplices.extend cs) V)} {n : Nat}
    (defines : ∀ {s : Ty H V} (o : (Constructor.signature (CollectionSplices.extend cs) V).Op s) {t}, T o = some t →
      L.Defines o t)
    (equations : ∀ (i : L.Site) (σ : L.Parameters i → Ty H V) {j}, atContext σ (L.conclusion i) = tested j →
      SameUnfolding T n j)
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) : L.DefinedBy B T n where
  defines o t is Γ xs := by
    obtain ⟨i, σ, a, noAsks, noChecks, same⟩ := defines o is
    refine ⟨i, σ, OpenAssignment.filled (slots xs) (unit B) (empty B) a, noAsks, noChecks, ?_⟩
    refine (supply_answer (slots xs) σ a (unit B) (empty B) (L.conclusion i)).symm.trans
      ((congrArg (supply (slots xs) (unit B) (empty B)) same).trans ?_)
    refine congrArg tested ((supply_equal (slots xs) (unit B) (empty B) (atNames o) t).trans ?_)
    rw [emptySub_unique (empty B)]
    exact congrArg (fun l => equal l _) (withArguments_own o xs)
  equations i Γ σ θ j same := by
    have scheme {j} := equations i σ (j := j)
    change supply θ (unit B) (empty B) (atContext σ (L.conclusion i)) = tested j at same
    generalize atContext σ (L.conclusion i) = k at scheme same
    obtain ⟨⟨e, τ⟩, xs⟩ := k
    cases e with
    | inl e => cases same
    | inr e =>
      obtain rfl := tested_injective (j := supply θ (unit B) (empty B) ⟨⟨e, τ⟩, xs⟩) same
      exact (scheme rfl).supplied θ _ _

/-! ### The definitions are read off the page -/

section Computed
variable [DecidableEq V] [DecidableEq cs.Site] [DecidableEq decl.Site]

/-- The right side of an equation, if it has the sort `s`. -/
def rightSide {F : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {Γ : List (Ty H V)} (s : Ty H V) :
    JudgmentAt (arities (CollectionSplices.extend cs) (table decl (claims H)) V) F Γ →
      Option (Term (ParameterTerms (CollectionSplices.extend cs) F) Γ s)
  | ⟨⟨.inr (.holds .equation), τ⟩, .cons (bs := []) _ (.cons (bs := []) r .nil)⟩ =>
      if same : (Ty.param ParametricSource.after).subst τ = s then
        some (cast (congrArg (Term (ParameterTerms (CollectionSplices.extend cs) F) Γ) same) r)
      else none
  | _ => none

variable (L : Page cs decl (JudgmentsWithProofs.claims H)) [∀ i, DecidableEq (L.frame i).Names]
  {names : ∀ i, List (L.frame i).Names} (every : ∀ i n, n ∈ names i)

/-- **The term by which an inference defines the operation `o`**, if it does. The values of its unknowns are found by
comparing the left side of its equation with `o`. Then the whole equation is compared. -/
def Page.definitionAt (i : L.Site) (σ : L.Parameters i → Ty H V) {s : Ty H V}
    (o : (Constructor.signature (CollectionSplices.extend cs) V).Op s) :
    Option (Term (ParameterTerms (CollectionSplices.extend cs) (argumentNames o)) [] s) :=
  if (L.asks i).isEmpty && (L.checks i).isEmpty then
    (Found.all? (every i) (Found.proposed [] (L.conclusion i) (tested (equal (atNames o) (atNames o))))).bind fun a =>
      (rightSide s (answer σ a (L.conclusion i))).filter fun t =>
        decide (answer σ a (L.conclusion i) = tested (equal (atNames o) t))
  else none

theorem Page.defines_of_definitionAt {i : L.Site} {σ : L.Parameters i → Ty H V} {s : Ty H V}
    {o : (Constructor.signature (CollectionSplices.extend cs) V).Op s} {t}
    (found : L.definitionAt every i σ o = some t) : L.Defines o t := by
  unfold Page.definitionAt at found
  split at found
  · rename_i none
    obtain ⟨noAsks, noChecks⟩ := Bool.and_eq_true_iff.mp none
    obtain ⟨a, _, found⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨i, σ, a, List.isEmpty_iff.mp noAsks, List.isEmpty_iff.mp noChecks,
      of_decide_eq_true (Option.filter_eq_some_iff.mp found).2⟩
  · cases found

/-- **The definitions that a list of inferences gives.** Each inference stands there with its sort arguments. -/
def Page.definitionsFrom (sites : List (Σ i : L.Site, L.Parameters i → Ty H V)) :
    Definitions (Constructor.signature (CollectionSplices.extend cs) V) :=
  fun _ o => sites.findSome? fun p => L.definitionAt every p.1 p.2 o

theorem Page.defines_of_definitionsFrom {sites : List (Σ i : L.Site, L.Parameters i → Ty H V)} {s : Ty H V}
    {o : (Constructor.signature (CollectionSplices.extend cs) V).Op s} {t}
    (found : L.definitionsFrom every sites o = some t) : L.Defines o t :=
  have ⟨_, _, at_site⟩ := List.exists_of_findSome?_eq_some found
  L.defines_of_definitionAt every at_site

/-- Whether a judgment is declared, or an equation that has the same unfolding on both sides. -/
def declaredOrUnfolded (T : Definitions (Constructor.signature (CollectionSplices.extend cs) V)) (n : Nat)
    {F : Frame (Constructor.signature (CollectionSplices.extend cs) V)} [DecidableEq F.Names] {Γ : List (Ty H V)} :
    JudgmentAt (arities (CollectionSplices.extend cs) (table decl (claims H)) V) F Γ → Bool
  | ⟨⟨.inl _, _⟩, _⟩ => true
  | ⟨⟨.inr e, τ⟩, xs⟩ => sameUnfolding T n ⟨⟨e, τ⟩, xs⟩

omit [DecidableEq decl.Site] in
theorem of_declaredOrUnfolded {T : Definitions (Constructor.signature (CollectionSplices.extend cs) V)} {n : Nat}
    {F : Frame (Constructor.signature (CollectionSplices.extend cs) V)} [DecidableEq F.Names] {Γ : List (Ty H V)} :
    ∀ {k : JudgmentAt (arities (CollectionSplices.extend cs) (table decl (claims H)) V) F Γ} {j},
      declaredOrUnfolded T n k = true → k = tested j → SameUnfolding T n j
  | ⟨⟨.inl _, _⟩, _⟩, _, _, same => by cases same
  | ⟨⟨.inr _, _⟩, _⟩, _, computed, same => by
      cases same
      exact (sameUnfolding_iff T n).mp computed
end Computed

end Schemes

/-! ## For a definition -/

section Definition
-- the judgments of a definition are the table of the declared ones and the claims, by unfolding
set_option smartUnfolding false

variable {name : String} (d : Declarations H) (fresh : H name = none)

/-- The page of a definition, with the sorts and the operations of its checker. -/
abbrev checkerPage : Page ((pageOf d).vocabulary fresh (shownOf d) (spelling d))
    (weakened (extends_withSort fresh) (declared d.judgments)) (claims (withSort H name)) :=
  (pageOf d).enlarged fresh (shownOf d) (spelling d)

/-- For an inference without sort parameters no sort has to be chosen. -/
def noArguments {names : List String} (without : names = []) {K : Sorts} : Parameter names → Ty K V := fun x =>
  (List.not_mem_nil (without ▸ x.2 : x.1 ∈ [])).elim

/-- The inferences of a definition that conclude a claim about computation and have no sort parameters. -/
def equationsWithoutParameters (V : Type) :
    List (Σ s : Site d, Parameter (d.rules.get s.position).names → Ty (withSort H name) V) :=
  (List.finRange d.rules.length).filterMap fun i => match siteAt d i with
    | .ok s =>
        if s.reading.body.2.head.index.isRight then
          if without : (d.rules.get s.position).names = [] then some ⟨s, noArguments without⟩ else none
        else none
    | .error _ => none

/-- **The definitions that the equations of a page give to operations**, for the vocabulary of its checker. -/
def definitionsOf (V : Type) [DecidableEq V] : Definitions
    (Constructor.signature (CollectionSplices.extend ((pageOf d).vocabulary fresh (shownOf d) (spelling d))) V) :=
  (checkerPage d fresh).definitionsFrom mem_shownOf (equationsWithoutParameters d V)

/-- Whether an inference concludes a declared judgment, or an equation that has the same unfolding on both sides. An
equation with sort parameters does not count. -/
def unfolds (V : Type) [DecidableEq V] (n : Nat) (r : Reading d) : Bool :=
  r.body.2.head.index.isLeft ||
    if without : r.names = [] then
      declaredOrUnfolded (decl := weakened (extends_withSort fresh) (declared d.judgments)) (definitionsOf d fresh V) n
        (atContext (rs := table (weakened (extends_withSort fresh) (declared d.judgments)) (claims (withSort H name)))
          (noArguments without) (carried ((pageOf d).included fresh (shownOf d) (spelling d))
            (both (extends_withSort fresh) (declared d.judgments) (claims H)) [] r.body.2))
    else false

/-- **Whether the equations of a definition unfold definitions**: both sides of each of them become the same term when
the definitions that it gives are unfolded `n` times. -/
def equationsUnfold (V : Type) [DecidableEq V] (n : Nat) : Bool := everyReading d (unfolds d fresh V n)

variable {d} {V : Type} [DecidableEq V] {n : Nat}

/-- **What is computed from the page is right**: its equations are these definitions, and what follows from them. -/
theorem definedBy_definitionsOf (all : equationsUnfold d fresh V n = true)
    (B : Frame (Constructor.signature
      (CollectionSplices.extend ((pageOf d).vocabulary fresh (shownOf d) (spelling d))) V)) :
    (checkerPage d fresh).DefinedBy B (definitionsOf d fresh V) n := by
  refine Page.definedBy (L := checkerPage d fresh)
    (fun _ _ is => (checkerPage d fresh).defines_of_definitionsFrom mem_shownOf is) (fun i σ j same => ?_) B
  rcases Bool.or_eq_true_iff.mp (of_everyReading all i) with left | here
  · have right : i.reading.body.2.head.index.isLeft = false := congrArg (fun k => k.head.index.isLeft) same
    exact Bool.noConfusion (left.symm.trans right)
  · split at here
    · rename_i without
      obtain rfl : σ = noArguments without := funext fun x => (List.not_mem_nil (without ▸ x.2 : x.1 ∈ [])).elim
      exact of_declaredOrUnfolded here same
    · cases here

section Checker
variable {B : Frame (objects d V)} [DecidableEq B.Names]

/-- **An equation that is left under judgments with proofs is derivable exactly when both sides have the same
unfolding.** -/
theorem accepts_equation_iff (all : equationsUnfold d fresh V n = true)
    (C : GuardedPremises.Interpretation (checkerFrame d fresh B)) {test : Equation fresh B}
    (given : ∀ h ∈ test.hypotheses, Proved h) :
    Accepts d fresh C test.query ↔ sameUnfolding (definitionsOf d fresh V) n test.claim = true :=
  ((definedBy_definitionsOf fresh all _).proved_equation_iff C
    ((pageOf d).writing fresh (shownOf d) (spelling d)).proofs given).trans (sameUnfolding_iff _ n).symm

/-- **Whether `p` proves the sequent `q`, for a definition whose equations unfold definitions.** The equations that the
proof leaves out are decided by unfolding `n` times. -/
abbrev approvesByUnfolding (n : Nat) (q : Query (ParametricSource.relations d) B) (p : ProofIn fresh q) : Bool :=
  approves fresh q p fun test => sameUnfolding (definitionsOf d fresh V) n test.claim

variable (all : equationsUnfold d fresh V n = true) (none : assumesNoEquation d = true)
  (C : GuardedPremises.Interpretation (checkerFrame d fresh B))
include all none

/-- **On such a page it is computed whether a proof that leaves its equations out proves `j`**, under declared
judgments. -/
theorem accepts_iff_approvesByUnfolding {Γ : List (Ty H V)} {hs : Facts (ParametricSource.relations d) B Γ}
    (given : ∀ h ∈ hs, h.head.index.isLeft = true) (j : DeclaredAt d B Γ) (p : ProofIn fresh ⟨Γ, hs, stated j⟩) :
    Accepts d fresh C (proves d fresh hs p j) ↔ approvesByUnfolding fresh n ⟨Γ, hs, stated j⟩ p = true :=
  (accepts_iff_equations fresh C hs j p).trans ((exists_congr fun _ => and_congr_right fun left =>
    forall₂_congr fun test mem => accepts_equation_iff fresh all C
      (equationsOf_hypotheses fresh none given left test mem)).trans
        ((pageOf d).isProof_iff fresh (shownOf d) (spelling d) mem_shownOf).symm)

/-- **The checker that finds equalities itself accepts a sequent exactly when the program approves some proof of
it.** -/
theorem checked_iff_approvesByUnfolding (q : Query (ParametricSource.relations d) B)
    (declared : q.conclusion.head.index.isLeft = true) (given : ∀ h ∈ q.hypotheses, h.head.index.isLeft = true) :
    Checked d fresh C q ↔ ∃ p, approvesByUnfolding fresh n q p = true :=
  checked_iff_approves fresh C q declared fun _ _ left test mem =>
    (accepts_equation_iff fresh all C (equationsOf_hypotheses fresh none given left test mem)).symm
end Checker

end Definition

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
