module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Refinement

/-!
# Substituting completed implementations in an arbitrary client

One can replace an exported judgment by an implementation exposing
the same finite observations, even if the internal pause points
differ. A useful sufficient test for the written scheduler is that
both implementations terminate with the same list on exported calls.
Neither the client nor its private subcomputations have to terminate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v w z

variable {Q : Type u} {V : Type v} {R : Type w} {L : Type z}

namespace Stream

open Producer

theorem Producer.Sees.below_report {r : Report V} {s : Producer V} (h : Sees r s) : r.Below s.report := by
  induction h with
  | stop => exact List.nil_prefix
  | nil => rfl
  | @offer x t r h ih =>
    rw [report]
    cases r with
    | done xs =>
      have eq : (t ()).report = .done xs := ih
      rw [eq]
      exact .refl _
    | more xs =>
      cases e : (t ()).report with
      | more ys | done ys =>
        rw [e] at ih
        exact List.cons_prefix_cons.mpr ⟨rfl,ih⟩

theorem below_completion {P : Equations Q V} {q : Q} {xs : List V} {r : Report V}
    (complete : P.runs .written q (.done xs)) (run : P.runs .written q r) :
    r.Below (.done xs) := by
  obtain ⟨n,both⟩ := (run_covers P q _ complete).both (run_covers P q _ run)
  obtain ⟨full,part⟩ := both n le_rfl
  exact full.complete ▸ part.below_report

end Stream

namespace Equations

theorem client_refinement (o : Order) (client : L → Code (R ⊕ L) V)
    {ρ σ : Replies R V} (le : ∀ q, Search.Refines (ρ q) (σ q)) (c : L) :
    Search.Refines (Reported (clientStep ρ client o) c) (Reported (clientStep σ client o) c) := by
  let target := Reported (clientStep σ client o)
  let Good : Replies L V := fun x r => ∃ s, target x s ∧ r.Below s
  suffices all : Reported (clientStep ρ client o) ≤ Good from all c
  apply Reported.least
  · intro x
    exact ⟨_,.stop _,.refl _⟩
  · intro τ ih x r step
    have sim : ∀ i, Search.Refines (Sum.elim ρ τ i) (Sum.elim σ target i) := by
      rintro (q | j)
      · exact le q
      · exact ih j
    obtain ⟨s,a,b⟩ := (client x).refines o sim _ step
    exact ⟨_,Reported.step (ρ := target) (fun _ _ h => h) a,b⟩

variable {Q' : Type*} (P : Equations Q V) (P' : Equations Q' V) (a : R → Q) (b : R → Q')

theorem replace_refining (o : Order) (sim : ∀ r, Search.Refines (P.runs o (a r)) (P'.runs o (b r)))
    (client : L → Code (R ⊕ L) V) (c : L) :
    Search.Refines ((P.link a client).runs o (.inr c)) ((P'.link b client).runs o (.inr c)) := by
  rw [link_iff,link_iff]
  exact client_refinement o client sim c

/-- A completed implementation suffices when it agrees on the ordered
answers at the public interface. This is stronger than equality of bags
but does not equate step counts or internal stopping points. -/
theorem replace_total (same : ∀ r, ∃ xs, P.runs .written (a r) (.done xs) ∧
        P'.runs .written (b r) (.done xs))
    (client : L → Code (R ⊕ L) V) (c : L) (out : Multiset V) :
    (P.link a client).Returns .written (.inr c) out ↔
      (P'.link b client).Returns .written (.inr c) out := by
  constructor
  · refine (replace_refining P P' a b .written ?_ client c).ends
    intro r s h
    obtain ⟨xs,l,u⟩ := same r
    exact ⟨_,u,Stream.below_completion l h⟩
  · refine (replace_refining P' P b a .written ?_ client c).ends
    intro r s h
    obtain ⟨xs,l,u⟩ := same r
    exact ⟨_,l,Stream.below_completion u h⟩

end Equations

end Mettapedia.GSLT.Compilation.AnswerSearch
