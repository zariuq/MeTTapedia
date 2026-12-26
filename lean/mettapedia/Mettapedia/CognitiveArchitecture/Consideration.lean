module

public import Mathlib.Data.Finset.Max

/-!
# Which distinctions between possible moves matter?

Fix a situation. A generator has brought a finite set of descriptions to
mind. A description can admit several concrete actions. The criterion on
actions is external to this set, so that missing a good option is observable.

Appraisals give intervals on a common ordered scale. We allow all independent
completions and any tie break. This is a conservative model for correlated
uncertainty. There is no assumption about how a language model samples.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.Consideration

variable {M D S : Type} [LinearOrder S]

/-- M indexes the proposed moves, D the concrete actions. An executable
description must admit at least one action. -/
def Delivers (means : M → D → Prop) (good : D → Prop) (m : M) : Prop :=
  (∃ d, means m d) ∧ ∀ d, means m d → good d

def Top (menu : Finset M) (score : M → S) (m : M) : Prop :=
  m ∈ menu ∧ ∀ b ∈ menu, score b ≤ score m

/-- A usable menu is nonempty, has consistent score bounds, and delivers
an acceptable action for every completion of the scores and every tie break. -/
def Robust (menu : Finset M) (lo hi : M → S)
    (means : M → D → Prop) (good : D → Prop) : Prop :=
  menu.Nonempty ∧ (∀ m ∈ menu, lo m ≤ hi m) ∧
  ∀ score : M → S, (∀ m ∈ menu, lo m ≤ score m ∧ score m ≤ hi m) →
    ∀ m, Top menu score m → Delivers means good m

variable {menu : Finset M} {lo hi : M → S} {means : M → D → Prop} {good : D → Prop}

/-- Only descriptions that can reach the strongest lower bound matter.
The forward implication constructs a score assignment making each such
description a winner. In particular equality cannot be discarded. -/
theorem robust_iff (bounds : ∀ m ∈ menu, lo m ≤ hi m) :
    Robust menu lo hi means good ↔
      ∃ b ∈ menu, ∀ m ∈ menu, lo b ≤ hi m → Delivers means good m := by
  classical
  constructor
  · rintro ⟨hne, _, ok⟩
    obtain ⟨b, hb, best⟩ := menu.exists_max_image lo hne
    refine ⟨b, hb, fun m hm live => ?_⟩
    let s (i : M) := if i = m then hi i else lo i
    apply ok s
    · intro i h
      by_cases eq : i = m <;> simp [s, eq, bounds i h, bounds m hm]
    · refine ⟨hm, fun i h => ?_⟩
      by_cases eq : i = m
      · exact le_of_eq (congrArg s eq)
      · simpa [s, eq] using (best i h).trans live
  · rintro ⟨b, hb, all⟩
    refine ⟨⟨b, hb⟩, bounds, fun s valid m top => all m top.1 ?_⟩
    exact (valid b hb).1.trans ((top.2 b hb).trans (valid m top.1).2)

/-- Even exact ratings cannot repair a menu in which every description
either misses all acceptable actions or still permits an unacceptable one. -/
theorem no_safe_description
    (miss : ∀ m ∈ menu, ¬ Delivers means good m) :
    ¬ Robust menu lo hi means good := by
  intro ok
  obtain ⟨b, hb, all⟩ := (robust_iff ok.2.1).mp ok
  exact miss b hb (all b hb (ok.2.1 b hb))

/-- Narrower intervals and more precise descriptions preserve the
guarantee provided all descriptions remain executable. -/
theorem refine_preserves {lo' hi' : M → S} {means' : M → D → Prop}
    (ok : Robust menu lo hi means good)
    (bounds : ∀ m ∈ menu, lo m ≤ lo' m ∧ lo' m ≤ hi' m ∧ hi' m ≤ hi m)
    (narrow : ∀ m ∈ menu, ∀ d, means' m d → means m d)
    (real : ∀ m ∈ menu, ∃ d, means' m d) :
    Robust menu lo' hi' means' good := by
  refine ⟨ok.1, fun i hmem => (bounds i hmem).2.1, fun s h m top => ⟨real m top.1, fun d hd => ?_⟩⟩
  have valid : ∀ i ∈ menu, lo i ≤ s i ∧ s i ≤ hi i :=
    fun i hmem => ⟨(bounds i hmem).1.trans (h i hmem).1, (h i hmem).2.trans (bounds i hmem).2.2⟩
  exact (ok.2.2 s valid m top).2 d (narrow m top.1 d hd)

/-- Adding an inadequate option to a robust menu preserves the guarantee
exactly when an existing move strictly outranks it even at the extremes.
A tie suffices to break the guarantee. -/
theorem insert_iff [DecidableEq M] {m : M}
    (bounds : ∀ i ∈ insert m menu, lo i ≤ hi i)
    (ok : Robust menu lo hi means good) (bad : ¬ Delivers means good m) :
    Robust (insert m menu) lo hi means good ↔ ∃ b ∈ menu, hi m < lo b := by
  constructor
  · intro extended
    obtain ⟨b, hb, all⟩ := (robust_iff bounds).mp extended
    have low : hi m < lo b := lt_of_not_ge fun h => bad (all m (by simp) h)
    rcases Finset.mem_insert.mp hb with rfl | old
    · exact (low.not_ge (bounds _ (by simp))).elim
    · exact ⟨b, old, low⟩
  · rintro ⟨b, hb, strict⟩
    refine ⟨Finset.insert_nonempty _ _, bounds, fun s valid i top => ?_⟩
    have sub : menu ⊆ insert m menu := Finset.subset_insert _ _
    rcases Finset.mem_insert.mp top.1 with eq | inside
    · subst i
      exact (strict.not_ge (((valid b (sub hb)).1.trans (top.2 b (sub hb))).trans
        (valid m (by simp)).2)).elim
    · exact ok.2.2 s (fun j hj => valid j (sub hj)) i
        ⟨inside, fun j hj => top.2 j (sub hj)⟩

/-- A fixed move rated 6 satisfies the criterion. A second move with
unknown rating in [0,k] fails it. Filling the missing rating with zero
would incorrectly certify the menu whenever k ≥ 6. -/
example (k : ℕ) :
    Robust ({true, false} : Finset Bool) (fun b => if b then 6 else 0)
      (fun b => if b then 6 else k) Eq (fun b => b = true) ↔ k < 6 := by
  let lo : Bool → ℕ := fun b => if b then 6 else 0
  let hi : Bool → ℕ := fun b => if b then 6 else k
  have bounds : ∀ b ∈ ({true, false} : Finset Bool), lo b ≤ hi b := by
    intro b _
    cases b <;> simp [lo, hi]
  rw [robust_iff bounds]
  simp [lo, hi, Delivers]

end Mettapedia.CognitiveArchitecture.Consideration
