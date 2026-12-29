module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Bags
public import Mettapedia.GSLT.Compilation.AnswerSearch.Multiplicity

/-!
# Sharing a premise without changing answer multiplicity

The common producer must have a stable completed bag. The continuations
may overlap. For every occurrence each applicable continuation must
still contribute its whole bag. Complementary guards are one instance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Bags

open Search

universe u v
variable {Q : Type u} {V : Type v}

theorem ends_use (ρ : Replies Q V) (q : Q) (k : V → Clause Q V) (b : Multiset V) :
    ends ((Clause.use q k).read .written ρ) b ↔
      ∃ xs, ρ q (.done xs) ∧ Rows (fun x => (k x).read .written ρ) xs b := by
  constructor
  · rintro ⟨ys, h, rfl⟩
    obtain ⟨xs, step, rest⟩ := bind_done.mp h
    rcases step with bad | begun
    · cases bad
    · exact ⟨xs, begun, ys, rest, rfl⟩
  · rintro ⟨xs, begun, ys, rest, rfl⟩
    exact ⟨ys, bind_done.mpr ⟨xs, Or.inr begun, rest⟩, rfl⟩

theorem rows_pair {one two shared : V → Search V}
    (split : ∀ x b, ends (shared x) b ↔ ends (choice .written (one x) (two x)) b)
    (xs : List V) (m : Multiset V) :
    Rows shared xs m ↔ ∃ a b, Rows one xs a ∧ Rows two xs b ∧ a + b = m := by
  induction xs generalizing m with
  | nil => simp [rows_nil, eq_comm]
  | cons x xs ih =>
    simp only [rows_cons, split, ends_choice, ih]
    constructor
    · rintro ⟨_, _, ⟨a, b, ha, hb, rfl⟩, ⟨c, d, hc, hd, rfl⟩, rfl⟩
      exact ⟨_, _, ⟨a, c, ha, hc, rfl⟩, ⟨b, d, hb, hd, rfl⟩, add_add_add_comm _ _ _ _⟩
    · rintro ⟨_, _, ⟨a, b, ha, hb, rfl⟩, ⟨c, d, hc, hd, rfl⟩, rfl⟩
      exact ⟨_, _, ⟨a, c, ha, hc, rfl⟩, ⟨b, d, hb, hd, rfl⟩, add_add_add_comm _ _ _ _⟩

/-- Only the bag of the condition must be determinate. No requirement
is imposed on unselected arms. -/
def Stable (p : Search V) : Prop :=
  ∀ xs ys, p (.done xs) → p (.done ys) → xs.Perm ys

theorem ends_fail (ρ : Replies Q V) (b : Multiset V) :
    ends ((Clause.fail : Clause Q V).read .written ρ) b ↔ b = 0 := by
  constructor
  · rintro ⟨xs, bad | xs0, rfl⟩
    · cases bad
    · rw [show xs = [] from Report.done.inj xs0]
      rfl
  · rintro rfl
    exact ⟨[], Or.inr rfl, rfl⟩

theorem fuse (ρ : Replies Q V) (q : Q) (stable : Stable (ρ q))
    (l r k : V → Clause Q V)
    (split : ∀ x m, ends ((k x).read .written ρ) m ↔
      ends ((Clause.alt (l x) (r x)).read .written ρ) m) (m : Multiset V) :
    ends ((Clause.alt (.use q l) (.use q r)).read .written ρ) m ↔
      ends ((Clause.use q k).read .written ρ) m := by
  let two := fun v => (r v).read .written ρ
  have pair := rows_pair (one := fun v => (l v).read .written ρ)
    (two := two) (shared := fun v => (k v).read .written ρ) split
  rw [Clause.read,ends_choice]
  simp only [ends_use]
  constructor
  · rintro ⟨s, t, ⟨xs, hx, first⟩, ⟨ys, hy, second⟩, rfl⟩
    refine ⟨xs, hx, (pair xs _).mpr ⟨s, t, first, ?_, rfl⟩⟩
    exact (rows_perm two (stable xs ys hx hy) t).mpr second
  · rintro ⟨xs, hx, result⟩
    obtain ⟨s, t, hs, ht, rfl⟩ := (pair xs m).mp result
    exact ⟨s, t, ⟨xs, hx, hs⟩, ⟨xs, hx, ht⟩, rfl⟩

theorem safe_positive {c : Clause Q V} (h : Positive c) : UsesBags (translate c) := by
  induction h with
  | fail => exact .empty
  | give => exact .quote
  | alt _ _ a b => exact .alt a b
  | use _ each => exact .letE .call each

theorem lift_positive {ρ σ : Replies Q V} (below : ∀ q, Included (ρ q) (σ q))
    {c : Clause Q V} (positive : Positive c) :
    Included (c.read .written ρ) (c.read .written σ) := by
  rw [← translate_correct, ← translate_correct]
  exact respects (safe_positive positive) below .written .written

theorem refinement {a b : Definition Q V}
    (left : ∀ q, Positive (a q)) (right : ∀ q, Positive (b q))
    (localProof : ∀ ρ : Replies Q V, (∀ q, Stable (ρ q)) →
      ∀ q, Included ((a q).read .written ρ) ((b q).read .written ρ))
    (q : Q) (m : Multiset V) (h : a.Ends .written q m) : b.Ends .written q m := by
  let ρ := Reported (Definition.step b .written)
  have stable : ∀ q, Stable (ρ q) := fun q xs ys hx hy =>
    (enumerates right q xs hx).perm (enumerates right q ys hy)
  let good : Replies Q V := fun q r => ∀ xs, r = .done xs → ends (ρ q) xs
  have reached : Reported (Definition.step a .written) ≤ good := by
    refine Reported.least (fun _ _ bad => by cases bad) ?_
    intro σ children q r result xs eq
    subst r
    have each (q) : Included (σ q) (ρ q) := by
      rintro _ ⟨ys, hs, rfl⟩
      exact children q _ hs ys rfl
    have merged := lift_positive each (left q) xs ⟨xs, result, rfl⟩
    have actual := localProof ρ stable q xs merged
    rwa [show ρ q = (b q).read .written ρ from Definition.unfold_at ..]
  obtain ⟨xs, ha, rfl⟩ := h
  exact reached q _ ha xs rfl

/-- The transformation may be made at any set of mutually recursive
calls. In particular no condition proof is needed for an uncalled arm. -/
theorem optimize {a b : Definition Q V}
    (left : ∀ q, Positive (a q)) (right : ∀ q, Positive (b q))
    (law : ∀ ρ : Replies Q V, (∀ q, Stable (ρ q)) →
      ∀ q m, ends ((a q).read .written ρ) m ↔ ends ((b q).read .written ρ) m)
    (q : Q) (m : Multiset V) :
    Equations.Returns (compile a) .written q m ↔ Equations.Returns (compile b) .written q m := by
  rw [compile_iff,compile_iff]
  exact ⟨refinement left right (fun ρ stable x n => (law ρ stable x n).mp) q m,
    refinement right left (fun ρ stable x n => (law ρ stable x n).mpr) q m⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.Bags
