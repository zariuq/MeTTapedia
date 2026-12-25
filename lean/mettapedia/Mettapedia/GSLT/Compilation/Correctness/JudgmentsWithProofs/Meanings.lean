module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.SubstitutionAndCut
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ValuesForUnknowns

/-!
# What further judgments mean

A page can be used beside a logic to find things out. It has judgments of its own, and what they say has to be true in
the logic. `Meaning D rs` says what they say: `D` is the set of the sequents that the logic derives, and the meaning
tells which of the judgments `rs` hold where some judgments of the logic are assumed. What holds has to stay true when
terms are put for the variables, and when the assumptions are derived from others.

A judgment can mean one judgment of the logic, or several, or that one of them is derivable for some term, or something
that is defined along the terms in it. A judgment that says nothing holds always (`Meaning.free`).

A sequent holds if its conclusion holds wherever its hypotheses do (`Meaning.Sequent`). An inference keeps the meaning
if its conclusion holds, under any judgments of the logic, when its premises do (`Page.Keeps`). If all inferences of a
page do, then the sequents that hold are closed under it (`Page.closed_of_keeps`). So the inferences can be looked at
one by one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (push)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query unit)
open ParametricSource (ParameterTerms)
open SuppliedJudgments

variable {H : Sorts} {V : Type}

/-! ## Meanings -/

section Meanings
variable {cs : Schemes H Constructor} {ls rs ts : Schemes H Relation} {B : Frame (Constructor.signature cs V)}

/-- Substituting below new variables, and then for them. -/
theorem moved_lift_weaken {Γ Δ Θ : List (Ty H V)} (δ : Local B Γ Δ) (bs : List (Ty H V)) (ε : Local B (bs ++ Δ) Θ)
    (j : JudgmentAt (arities cs rs V) B Γ) :
    moved (fun s v => bind ε (liftSub δ bs s v)) (j.weaken bs) =
      moved (fun s v => ε s (weakenVar (S := ParameterTerms cs B) bs v)) (moved δ j) := by
  rw [← moved_moved, moved_weaken, weaken_eq, moved_renamed]

/-- **A meaning of the judgments `rs` in the logic `D`**: which of them hold where the judgments `hs` of the logic are
assumed. What holds stays true after a substitution, where other assumptions derive the given ones. -/
structure Meaning (D : Query ls B → Prop) (rs : Schemes H Relation) where
  Holds : ∀ {Γ : List (Ty H V)}, Facts ls B Γ → JudgmentAt (arities cs rs V) B Γ → Prop
  preserved : ∀ {Γ Δ : List (Ty H V)} (δ : Local B Γ Δ) {hs : Facts ls B Γ} {hs' : Facts ls B Δ},
    (∀ h ∈ hs, D ⟨Δ, hs', moved δ h⟩) → ∀ {j : JudgmentAt (arities cs rs V) B Γ}, Holds hs j → Holds hs' (moved δ j)

namespace Meaning
variable {D : Query ls B → Prop}

/-- The judgments of the logic mean that they are derivable. -/
def itself (cut : Cut D) : Meaning D ls :=
  ⟨fun hs j => D ⟨_, hs, j⟩, fun δ _ _ given _ derived => cut δ derived given⟩

/-- Judgments that say nothing. -/
def free : Meaning D rs := ⟨fun _ _ => True, fun _ _ _ _ _ _ => trivial⟩

/-- Two tables of judgments, each with its meaning. -/
def both (M : Meaning D rs) (N : Meaning D ts) : Meaning D (table rs ts) where
  Holds hs j := match j with
    | ⟨⟨.inl i, τ⟩, xs⟩ => M.Holds hs ⟨⟨i, τ⟩, xs⟩
    | ⟨⟨.inr i, τ⟩, xs⟩ => N.Holds hs ⟨⟨i, τ⟩, xs⟩
  preserved δ _ _ given j holds := by
    obtain ⟨⟨i | i, τ⟩, xs⟩ := j
    · exact M.preserved δ given (j := ⟨⟨i, τ⟩, xs⟩) holds
    · exact N.preserved δ given (j := ⟨⟨i, τ⟩, xs⟩) holds

variable (M : Meaning D rs)

/-- **A sequent holds** if its conclusion holds wherever its hypotheses do. -/
def Sequent (q : Query rs B) : Prop :=
  ∀ (Δ : List (Ty H V)) (δ : Local B q.context Δ) (hs : Facts ls B Δ), (∀ h ∈ q.hypotheses, M.Holds hs (moved δ h)) →
    M.Holds hs (moved δ q.conclusion)

/-- **A premise holds where `hs` is assumed**: for all terms for its variables, and wherever `hs` can be derived, its
judgment holds if its hypotheses do. -/
def Under {Ω : List (Ty H V)} (hs : Facts ls B Ω) (bs : List (Ty H V)) (hyps : Facts rs B (bs ++ Ω))
    (j : JudgmentAt (arities cs rs V) B (bs ++ Ω)) : Prop :=
  ∀ (Δ : List (Ty H V)) (ε : Local B (bs ++ Ω) Δ) (hs' : Facts ls B Δ), (∀ h ∈ hs, D ⟨Δ, hs', moved ε (h.weaken bs)⟩) →
    (∀ h ∈ hyps, M.Holds hs' (moved ε h)) → M.Holds hs' (moved ε j)

variable {M}

/-- A sequent that holds, at its own variables. -/
theorem Sequent.here {q : Query rs B} (holds : M.Sequent q) (hs : Facts ls B q.context)
    (given : ∀ h ∈ q.hypotheses, M.Holds hs h) : M.Holds hs q.conclusion :=
  cast (congrArg (M.Holds hs) (moved_unit q.conclusion))
    (holds q.context (unit B) hs fun h mem => cast (congrArg (M.Holds hs) (moved_unit h).symm) (given h mem))

/-- A premise that holds, at its own variables. -/
theorem Under.here {Ω : List (Ty H V)} {hs : Facts ls B Ω} {bs : List (Ty H V)} {hyps : Facts rs B (bs ++ Ω)}
    {j : JudgmentAt (arities cs rs V) B (bs ++ Ω)} (under : M.Under hs bs hyps j) (hs' : Facts ls B (bs ++ Ω))
    (known : ∀ h ∈ hs, D ⟨bs ++ Ω, hs', h.weaken bs⟩) (given : ∀ h ∈ hyps, M.Holds hs' h) : M.Holds hs' j :=
  cast (congrArg (M.Holds hs') (moved_unit j)) (under _ (unit B) hs'
    (fun h mem => cast (congrArg (fun h => D ⟨bs ++ Ω, hs', h⟩) (moved_unit _).symm) (known h mem))
    fun h mem => cast (congrArg (M.Holds hs') (moved_unit h).symm) (given h mem))
end Meaning
end Meanings

/-! ## Pages that keep a meaning -/

section Pages
variable {cs : Schemes H Constructor} {ls own tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {D : Query ls B → Prop}

/-- The judgments of a page with their meaning, beside tests that say nothing. -/
abbrev Meaning.besideTests (M : Meaning D own) (tests : Schemes H Relation) : Meaning D (table own tests) :=
  M.both .free

/-- **An inference keeps the meaning**: for all values of its unknowns, and whatever judgments of the logic are assumed,
its conclusion holds if its premises do. -/
def Meaning.KeptBy (M : Meaning D own) {U : Type} (F : Frame (Constructor.signature (CollectionSplices.extend cs) U))
    (asks : List (Claim (CollectionSplices.extend cs) (table own tests) own F))
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) U) F []) : Prop :=
  ∀ {Ω : List (Ty H V)} (σ : U → Ty H V) (θ : RecordedProofs.Values (table own tests) F B Ω σ) (hs : Facts ls B Ω),
    (∀ a ∈ asks, (M.besideTests tests).Under hs (a.binders.map (Ty.subst σ))
      (a.hypotheses.map (read (rs := table own tests) σ θ a.binders)) (read σ θ a.binders (plain a.judgment))) →
      (M.besideTests tests).Holds hs (answer (rs := table own tests) σ θ j)

/-- The inference `s` of a page keeps the meaning. Its tests are of no use for this. -/
def Page.Keeps (K : Page cs own tests) (M : Meaning D own) (s : K.Site) : Prop :=
  M.KeptBy (tests := tests) (K.frame s) (K.asks s) (K.conclusion s)

/-- **If all inferences of a page keep the meaning, then the sequents that hold are closed under the page.** -/
theorem Page.closed_of_keeps (K : Page cs own tests) (M : Meaning D own) (keeps : ∀ s, K.Keeps M s) :
    K.Closed B (M.besideTests tests).Sequent where
  hypothesis mem := fun _ _ _ given => given _ mem
  rule s Ω σ θ hs asks _ := fun Δ δ hs₀ given => by
    refine answer_push (rs := table own tests) σ θ δ (K.conclusion s) ▸
      keeps s σ (push δ θ) hs₀ fun a mem Θ ε hs' known hyps => ?_
    have same (j : JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) (K.Parameters s)) (K.frame s)
        (a.binders ++ [])) : moved ε (read σ (push δ θ) a.binders j) =
          moved (fun s v => bind ε (liftSub δ (a.binders.map (Ty.subst σ)) s v)) (read σ θ a.binders j) :=
      (congrArg (moved ε) (read_push σ θ δ a.binders j)).trans (moved_moved _ ε _)
    refine same (plain a.judgment) ▸ asks a mem Θ (fun s v => bind ε (liftSub δ (a.binders.map (Ty.subst σ)) s v)) hs'
      fun h inside => ?_
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨k, there, rfl⟩ := List.mem_map.mp inside
      exact same k ▸ hyps _ (List.mem_map_of_mem there)
    · obtain ⟨k, there, rfl⟩ := List.mem_map.mp inside
      refine moved_lift_weaken δ _ ε k ▸ (M.besideTests tests).preserved _ (fun h₀ mem₀ => ?_) (given k there)
      have derived := known h₀ mem₀
      rwa [weaken_eq, moved_renamed] at derived
end Pages

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
