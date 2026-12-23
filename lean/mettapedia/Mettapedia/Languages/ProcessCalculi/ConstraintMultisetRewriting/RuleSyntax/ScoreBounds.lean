module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedGuards

/-!
# When an approximate score decides an exact firing

Intervals must enclose scores at the actual cut, including any feedback
through evidence in the state. If dependencies changed, old intervals
need revalidation. Missing evidence remains pending. Comparison requires
bounds for every competitor, while one better competitor refutes a
maximality claim.

A finite list is enough when it dominates every possible score. This
can be much smaller than the space of firings, for example when fresh
openings have the same weight. The accepted occurrence retains its
own identity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedAdmission

universe u v
variable {Q : Type u} [CompleteLattice Q] {F : Type v}

structure Bounds (score : F → Q) where
  lower : F → Q
  upper : F → Q
  below : ∀ i, lower i ≤ score i
  above : ∀ i, score i ≤ upper i

namespace Bounds

variable {score : F → Q} (b : Bounds score) (θ : Q) (i : F)

def test [DecidableLE Q] : Option Bool :=
  if θ ≤ b.lower i then some true else if θ ≤ b.upper i then none else some false

theorem test_sound [DecidableLE Q] {answer : Bool} (h : b.test θ i = some answer) :
    threshold θ score i ↔ answer = true := by
  unfold test at h
  split at h
  · rename_i ready
    cases h
    exact iff_of_true (ready.trans (b.below i)) rfl
  · split at h
    · contradiction
    · rename_i low
      cases h
      exact iff_of_false (fun ok => low (le_trans ok (b.above i))) (by decide)

theorem ambiguous [DecidableLE Q] (h : b.test θ i = none) :
    ¬ threshold θ b.lower i ∧ threshold θ b.upper i := by
  unfold test at h
  split at h
  · contradiction
  · split at h
    · exact ⟨by assumption,by assumption⟩
    · contradiction

/-- A competitor with an incompatible score need not lose:
maximality in a partial order is weaker than being greatest. -/
theorem certifies_best (positive : b.lower i ≠ ⊥)
    (competition : ∀ j, j ≠ i → ¬ b.lower i < b.upper j) :
    best score i := by
  refine ⟨fun h => positive (le_bot_iff.mp ((b.below i).trans h.le)), fun j more => ?_⟩
  have diff : j ≠ i := fun same => by subst j; exact lt_irrefl _ more
  exact competition j diff (lt_of_le_of_lt (b.below i) (lt_of_lt_of_le more (b.above j)))

theorem refutes_best (j : F) (better : b.upper i < b.lower j) : ¬ best score i :=
  fun ok => ok.2 j (lt_of_le_of_lt (b.above i) (lt_of_lt_of_le better (b.below j)))

end Bounds

/-- If every possible reference score is bounded by an observed one,
the finite comparison is complete, including ties. -/
def Dominates (d : F → Q) (pool : List F) := ∀ j, ∃ k ∈ pool, d j ≤ d k

def compare [DecidableLT Q] [DecidableEq Q] (d : F → Q) (pool : List F) (f : F) : Bool :=
  decide (d f ≠ ⊥) && pool.all fun g => decide (¬ d f < d g)

theorem compare_iff [DecidableLT Q] [DecidableEq Q]
    (d : F → Q) (pool : List F) (covers : Dominates d pool) (f : F) :
    compare d pool f = true ↔ best d f := by
  simp only [compare, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, best]
  apply and_congr_right
  intro _
  constructor
  · intro test j better
    obtain ⟨k,inside,high⟩ := covers j
    exact test k inside (lt_of_lt_of_le better high)
  · exact fun winner j _ => winner j

/-- No artificial tie-breaking. Keeping one representative for the score
comparison must not discard distinct equal-scoring witnesses. -/
theorem ties {d : F → Q} {i j : F} (ok : best d i) (eq : d i = d j) : best d j := by
  unfold best at *
  rwa [← eq]

section Applied

open Interface (Frames)
universe uO uT uH uOcc uE uSite

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {O : Type uOcc} [DecidableEq O] {E : Extensions.{uO, uH, uE} Hom}
  {P : Program.{uO, uT, uSite} Tm} [CommMonoid Q] [IsQuantale Q]
  (X : Frames Tm Hom) (weight : (s : State Tm O) → Firing O E P s.frame → Q)

/-- A bridge to a concrete enumerator. Only exact agreement of the
score calculation and coverage of the competition are required. -/
theorem decides_priority [DecidableLT Q] [DecidableEq Q] (proper : (1 : Q) ≠ ⊥)
    (s : State Tm O) (pool : List (Firing O E P s.frame))
    (d : Firing O E P s.frame → Q)
    (sound : ∀ g, g.Admits X s → d g = weight s g)
    (closed : ∀ g, ¬ g.Admits X s → d g = ⊥)
    (covers : Dominates d pool) (f : Firing O E P s.frame) :
    compare d pool f = true ↔ (priority X weight).Admits X s f := by
  classical
  rw [compare_iff d pool covers, priority_iff X proper]
  have same : d = eligible (fun g : Firing O E P s.frame => g.Admits X s) (weight s) := by
    funext g
    by_cases ok : g.Admits X s
    · simp [eligible,ok,sound g ok]
    · simp [eligible,ok,closed g ok]
  rw [same, eligible_best]

end Applied

#print axioms decides_priority
#print axioms Bounds.test_sound
#print axioms Bounds.certifies_best

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedAdmission
