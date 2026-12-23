module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Step

/-!
# Mandatory obligations, preference and contention

The cut is nonempty. Every solution in it must satisfy the written
obligations. A policy may choose a narrower cut only by retaining a
witness there. Competition is a second operation on admitted occurrences.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Admission

open Interface (Frames Execution)
open GradedAdmission
open scoped Quantale

universe uO uE uSite
variable {Obj : Type uO} {T S : Type*} {O Q : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {E : Extensions.{uO,0,uE} Hom} {P : Program.{uO,0,uSite} Tm}
  (X : Frames Tm Hom) [CommMonoid Q] [CompleteLattice Q]

/-- At least one interpretation must support the rule. All supported
interpretations must validate the chosen obligations. -/
def Cut (support obligation : T → Prop) : Prop :=
  (∃ x, support x) ∧ ∀ x, support x → obligation x

theorem narrow {p q h : T → Prop} (subset : ∀ x, q x → p x)
    (live : ∃ x, q x) (ok : Cut p h) : Cut q h :=
  ⟨live,fun x hx => ok.2 x (subset x hx)⟩

def requiredAt (κ : Sameness Tm Q) (θ : Q) (s : State Tm O) (f : Firing O E P s.frame) :=
  Cut (fun σ : Frames.Solution Hom (E.target f.ext) =>
    θ ≤ storeDegree X κ σ.2 (f.information X s)) (fun σ => f.Holds X s σ.2)

variable [IsQuantale Q]

theorem cut_exact (κ : Sameness Tm Q) (unit : (1 : Q) = ⊤)
    (reflects : ∀ a x y, κ a x y = 1 ↔ X.E x y) {a b : Obj}
    (σ : Hom a b) (K : EquationStore (Tm a)) :
    1 ≤ storeDegree X κ σ K ↔ X.Models σ K := by
  induction K with
  | nil => simp [Frames.Models]
  | cons e es ih =>
    rw [storeDegree_cons]
    constructor
    · intro h
      have right : 1 ≤ storeDegree X κ σ es := by
        apply h.trans
        exact (mul_le_mul_left (show κ b (X.act σ e.1) (X.act σ e.2) ≤ 1 by rw [unit]; exact le_top)
          (storeDegree X κ σ es)).trans (one_mul _).le
      have left : 1 ≤ κ b (X.act σ e.1) (X.act σ e.2) := by
        apply h.trans
        exact (mul_le_mul_right (show storeDegree X κ σ es ≤ 1 by rw [unit]; exact le_top)
          _).trans (mul_one _).le
      intro q hq
      rcases List.mem_cons.mp hq with rfl | tail
      · exact (reflects ..).mp (le_antisymm (by rw [unit]; exact le_top) left)
      · exact ih.mp right q tail
    · intro h
      rw [(reflects ..).mpr (h e List.mem_cons_self),one_mul]
      exact ih.mpr fun q hq => h q (List.mem_cons_of_mem _ hq)

variable [DecidableEq O]

/-- At a faithful unit cut even an everywhere-positive kernel recovers
ordinary admission, including exact collect claims. -/
theorem faithful (κ : Sameness Tm Q) (unit : (1 : Q) = ⊤)
    (reflects : ∀ a x y, κ a x y = 1 ↔ X.E x y)
    (s : State Tm O) (f : Firing O E P s.frame) :
    (f.Shapes X s ∧ MeTTaCalculus.OccurrenceCommits.Enabled (fun _ : O => ())
      s.present (f.selection.commit (T := Unit)) ∧ requiredAt X κ 1 s f) ↔ f.Admits X s := by
  simp only [requiredAt,Cut,cut_exact X κ unit reflects,Firing.Admits]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact ⟨fun ⟨⟨⟨b,σ⟩,ok⟩,h⟩ => ⟨⟨b,σ,ok⟩,fun b σ => h ⟨b,σ⟩⟩,
    fun ⟨⟨b,σ,ok⟩,h⟩ => ⟨⟨⟨b,σ⟩,ok⟩,fun σ => h _ σ.2⟩⟩

section Competition

variable {X} {F : S → Type*} (A : Execution X O S F) {V : Type} [Preorder V]

def shared (s : S) (f g : F s) := ∃ i ∈ (A.select f).taken, i ∈ (A.select g).taken

def prefer (rival : (s : S) → F s → F s → Prop) (score : (s : S) → F s → V) :=
  A.restrict fun s f => ∀ g, A.allows g → rival s f g → ¬ score s f < score s g

theorem outside (score : (s : S) → F s → V) (s : S) (f : F s)
    (ok : A.allows f) (higher : ∀ g, A.allows g → score s f < score s g →
      Disjoint (A.select f).taken.toFinset (A.select g).taken.toFinset) :
    (prefer A (shared A) score).allows f := by
  refine ⟨ok,?_⟩
  rintro g valid ⟨i,hi,hg⟩ better
  exact Finset.disjoint_left.mp (higher g valid better)
    (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hg)

theorem local_iff (rival : (s : S) → F s → F s → Prop)
    (score : (s : S) → F s → V) (s : S) (f : F s) :
    (prefer A (fun _ _ _ => True) score).allows f ↔
      (prefer A rival score).allows f ∧
        ∀ g, A.allows g → ¬ rival s f g → ¬ score s f < score s g := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun g valid _ => h.2 g valid trivial⟩,fun g valid _ => h.2 g valid trivial⟩
  · rintro ⟨⟨ok,best⟩,apart⟩
    refine ⟨ok, fun g valid _ => ?_⟩
    by_cases h : rival s f g
    · exact best g valid h
    exact apart g valid h

end Competition
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Admission
