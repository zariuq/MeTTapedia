module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.IssuedNames

/-!
# Freshness relative to a protected region

Only writes inside a designated region have to be checked. For replay one
needs the stronger property that all inputs can be recovered from live
state, a retained interface, or the firing's own issue. A dead ledger
entry alone supplies no usable handle.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep

universe uO uT uH uOcc uS uF uN

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Interface.Frames Tm Hom} {O : Type uOcc} [DecidableEq O]
  {State : Type uS} {Firing : State → Type uF} {N : Type uN}
  {P : Interface.Step X O State Firing} {M : Mentions P N}

/-- Restrict both sides of the locality law to a region of atoms. -/
def region (M : Mentions P N) (R : Set N) : Mentions P N where
  state s := M.state s ∩ R
  firing f := M.firing f ∩ R
  result_subset := by
    intro s f a n h
    rcases M.result_subset f a h.1 with old | new
    · exact Or.inl ⟨old, h.2⟩
    · exact Or.inr ⟨new, h.2⟩

/-- Even when only a region is protected, each issue in that region is
fresh for the whole configuration and all previous issues. -/
theorem conditional_freshness {R : Set N} {D : Discipline State Firing N}
    (promise : ChecksUses (region M R) D) (fresh : IssuesFresh D)
    {σ : State × Set N} (start : M.state σ.1 ∩ R ⊆ σ.2) (r : (withLedger P D).Run σ) :
    ∀ x ∈ r.word, ∀ n ∈ x.2.2, n ∈ R → n ∉ M.state x.1.1 ∧ n ∉ x.1.2 := by
  intro x member n issued inside
  obtain ⟨new, before⟩ := issued_new_along promise fresh r start x member n issued
  exact ⟨fun old => new ⟨old, inside⟩, before⟩

/-- One step may write the atoms it holds, the retained interface and its new issues. -/
def WritesHeld (M : Mentions P N) (keep : Set N) : Discipline State Firing N :=
  fun s issued f fresh => fresh.Nodup ∧ (∀ n ∈ fresh, n ∉ issued) ∧
    M.firing f ⊆ M.state s ∪ keep ∪ {n | n ∈ fresh}

/-- The ledger accounts for every usable handle, including all external roots. -/
def Reserved (M : Mentions P N) (keep : Set N) (σ : State × Set N) : Prop :=
  M.state σ.1 ∪ keep ⊆ σ.2

variable {keep : Set N} {σ : State × Set N}

theorem held_issues (known : Reserved M keep σ) {f : Firing σ.1} {ns : List N}
    (ok : WritesHeld M keep σ.1 σ.2 f ns) : Issues M σ.1 σ.2 f ns :=
  ⟨ok.1, ok.2.1, fun _ h => (ok.2.2 h).imp_left (@known _)⟩

theorem reserved_result (known : Reserved M keep σ) (f : Firing σ.1 × List N)
    (ok : (withLedger P (WritesHeld M keep)).Admits (s := σ) f) :
    Reserved M keep ((withLedger P (WritesHeld M keep)).result f ok) := by
  have inv : Invariant M σ := fun _ h => known (Or.inl h)
  have next := invariant_result (issues_checksUses M) (σ := σ) f
    ⟨ok.1, held_issues known ok.2⟩ inv
  rintro n (live | kept)
  · exact next live
  · exact Or.inl (known (Or.inr kept))

theorem reserved_last (r : (withLedger P (WritesHeld M keep)).Run σ)
    (known : Reserved M keep σ) : Reserved M keep r.last := by
  induction r with
  | nil => exact known
  | cons f ok _ ih => exact ih (reserved_result known f ok)

#print axioms conditional_freshness
#print axioms held_issues
#print axioms reserved_last

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
