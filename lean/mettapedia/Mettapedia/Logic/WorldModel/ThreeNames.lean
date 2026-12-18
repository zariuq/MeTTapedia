module

public import Mettapedia.Logic.WorldModel.ReferenceAlignment
import Mathlib.Tactic.FinCases

/-!
# An exact cost for translating three names between any number of observers

A triangle with a different example on each edge suffices although
no edge determines its own translation. Share one vertex among triangles
and use two contacts for a possible unpaired observer. A hub restricted
to direct contacts with everyone else needs two examples per person.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.ThreeNames

open ReferenceAlignment

abbrev Name3 := Fin 3
abbrev Chart := Equiv.Perm Name3

theorem third (f : Chart) (x : Name3) {a b c : Name3}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (d₁ : x ≠ f a) (d₂ : x ≠ f b) : x = f c := by
  have full : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l ≠ i → l ≠ j → l = k := by
    intros
    omega
  exact full _ _ _ _ (f.injective.ne ab) (f.injective.ne ac) (f.injective.ne bc) d₁ d₂

theorem two {f g : Chart} (a : f 0 = g 0) (b : f 1 = g 1) : f = g := by
  have c : f 2 = g 2 := third g _ (by decide : (0 : Name3) ≠ 1) (by decide) (by decide)
    (a ▸ f.injective.ne (by decide : (2 : Name3) ≠ 0))
    (b ▸ f.injective.ne (by decide : (2 : Name3) ≠ 1))
  apply Equiv.ext
  intro i
  change Fin 3 at i
  have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases e with rfl|rfl|rfl <;> assumption

/-- Along two spokes only one translation is known on each.
    The third edge identifies their remaining common reference. -/
theorem triangle {a b c : Chart} (s : a 0 = b 0) (t : a 1 = c 1)
    (u : b 2 = c 2) : b = a ∧ c = a := by
  have v : b 2 = a 2 := by
    refine third a _ (a := 0) (b := 1) (by decide) (by decide) (by decide) ?_ ?_
    · rw [s]
      exact b.injective.ne (by decide)
    rw [u,t]
    exact c.injective.ne (by decide)
  have w := u.symm.trans v
  constructor
  · apply two s.symm
    apply third a _ (a := 0) (b := 2) (by decide) (by decide) (by decide)
    · rw [s]; exact b.injective.ne (by decide)
    rw [← v]; exact b.injective.ne (by decide)
  · refine two ?_ t.symm
    apply third a _ (a := 1) (b := 2) (by decide) (by decide) (by decide)
    · rw [t]; exact c.injective.ne (by decide)
    rw [← w]; exact c.injective.ne (by decide)

variable {D R I E : Type}

abbrev People (D R : Type) := Option ((D × Bool) ⊕ R)
abbrev Meetings (D R : Type) := (D × Fin 3) ⊕ (R × Bool)

def thirds (D R : Type) : Plan (People D R) Name3 (Meetings D R) where
  left
    | .inl (d,i) => if i = 2 then some (.inl (d,false)) else none
    | .inr _ => none
  right
    | .inl (d,i) => some (.inl (d,decide (i ≠ 0)))
    | .inr (r,_) => some (.inr r)
  exampleAt
    | .inl (_,i) => i
    | .inr (_,x) => if x then 1 else 0

theorem thirds_align : (thirds D R).aligns := by
  intro g h i j
  have all (r : People D R) : g r = g none := by
    rcases r with _|⟨⟨d,x⟩|r⟩
    · rfl
    · have eq : g (some (.inl (d,false))) = g none ∧ g (some (.inl (d,true))) = g none :=
        triangle (h (.inl (d,0))) (h (.inl (d,1))) (h (.inl (d,2)))
      cases x
      · exact eq.1
      exact eq.2
    exact (two (h (.inr (r,false))) (h (.inr (r,true)))).symm
  exact (all i).trans (all j).symm

def minimum (people : ℕ) := (3 * (people - 1) + 1) / 2

theorem lower [Fintype I] [Fintype E] {P : Plan I Name3 E}
    (base : I) (ok : P.aligns) : minimum (Fintype.card I) ≤ Fintype.card E := by
  have cost := P.cost base ok (by decide)
  rw [show Fintype.card Name3 = 3 from Fintype.card_fin 3] at cost
  unfold minimum
  omega

theorem optimum [Fintype D] [Fintype R] (single : Fintype.card R ≤ 1) :
    Fintype.card (Meetings D R) = minimum (Fintype.card (People D R)) := by
  simp only [Meetings,People,Fintype.card_prod,Fintype.card_sum,Fintype.card_option,
    Fintype.card_bool,Fintype.card_fin,minimum]
  omega

/-- A plan attaining the bound on arbitrary finite participant names.
    The meetings need no extra identity for the reference participant. -/
theorem exists_optimal [Fintype I] (base : I) :
    ∃ (E : Type) (_ : Fintype E) (P : Plan I Name3 E),
      P.aligns ∧ Fintype.card E = minimum (Fintype.card I) := by
  let n := Fintype.card I - 1
  let D := Fin (n/2)
  let R := Fin (n%2)
  have size : Fintype.card (People D R) = Fintype.card I := by
    have nonempty : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨base⟩
    simp only [People,D,R,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin,n]
    omega
  let e := Fintype.equivOfCardEq size
  let meeting := thirds D R
  let plan : Plan I Name3 (Meetings D R) :=
    ⟨e ∘ meeting.left,e ∘ meeting.right,meeting.exampleAt⟩
  refine ⟨Meetings D R,inferInstance,plan,?_,?_⟩
  · intro g fixed i j
    have agree := thirds_align (D := D) (R := R) (g ∘ e) fixed (e.symm i) (e.symm j)
    simpa using agree
  rw [← size]
  exact optimum (by simp only [R,Fintype.card_fin]; omega)

theorem strict_advantage [Fintype I] [Fintype E] {P : Plan I Name3 E}
    (root : I) (atLeast : 3 ≤ Fintype.card I) (star : P.hub root) (ok : P.aligns) :
    minimum (Fintype.card I) < Fintype.card E := by
  have required := P.hub_cost root star ok
  rw [show Fintype.card Name3 = 3 from Fintype.card_fin 3] at required
  unfold minimum
  omega

namespace Grid

/-- Agents along rows and columns each share a single reference
    at their meeting. Every two reference labels span all agents.
    There are still two mutually incompatible translations. -/
abbrev People6 := Fin 3 ⊕ Fin 3

def layout : Plan People6 (Fin 3) (Fin 3 × Fin 3) :=
  ⟨fun (i,_) => .inl i,fun (_,j) => .inr j,fun (i,j) => i+j⟩

def alternative : Dictionaries People6 (Fin 3)
  | .inl i => Equiv.subLeft (i+i)
  | .inr j => Equiv.subRight (j+j)

theorem agrees : layout.pins alternative := by
  rintro ⟨i,j⟩
  change (i+i)-(i+j) = i+j-(j+j)
  fin_cases i <;> fin_cases j <;> decide

theorem ambiguous : ¬ layout.aligns := by
  intro h
  have wrong := DFunLike.congr_fun (h _ agrees (.inl 0) (.inr 0)) 1
  exact (by decide : (2 : Fin 3) ≠ 1) wrong

theorem connected {a b : Fin 3} (diff : a ≠ b) : layout.connected a b := by
  intro c eq u v
  have edge (i j : Fin 3) (active : i+j = a ∨ i+j = b) : c (.inl i) = c (.inr j) :=
    eq (i,j) active
  have row (i : Fin 3) : c (.inl i) = c (.inl 0) := by
    have e : i = 0 ∨ i = a-b ∨ i = b-a := by
      fin_cases a <;> fin_cases b <;> fin_cases i <;> first | contradiction | decide
    rcases e with rfl|rfl|rfl
    · rfl
    · exact (edge _ b (.inl (sub_add_cancel ..))).trans (edge 0 b (.inr (zero_add b))).symm
    exact (edge _ a (.inr (sub_add_cancel ..))).trans (edge 0 a (.inl (zero_add a))).symm
  have all (r : People6) : c r = c (.inl 0) := by
    cases r with
    | inl i => exact row i
    | inr j => exact (edge (a-j) j (.inl (sub_add_cancel ..))).symm.trans (row _)
  exact (all u).trans (all v).symm

/-- Ask the row and column at the origin about a second name. -/
def repaired : Plan People6 (Fin 3) (Option (Fin 3 × Fin 3)) where
  left e := layout.left (e.getD (0,0))
  right e := layout.right (e.getD (0,0))
  exampleAt
    | none => 1
    | some e => layout.exampleAt e

theorem repaired_aligns : repaired.aligns := by
  intro g h i j
  let a := g (.inl 0)
  have origin : g (.inr 0) = a := (two (h (some (0,0))) (h none)).symm
  have l : g (.inl 1) 1 = a 1 :=
    (show g (.inl 1) 1 = g (.inr 0) 1 from h (some (1,0))).trans (by rw [origin])
  have r : g (.inr 2) 2 = a 2 := (h (some (0,2))).symm
  have cross : g (.inl 1) 0 = g (.inr 2) 0 := h (some (1,2))
  have left : g (.inl 1) = a := by
    refine two (third a _ (a := 1) (b := 2) (by decide) (by decide) (by decide) ?_ ?_) l
    · rw [← l]; exact (g _).injective.ne (by decide)
    rw [cross,← r]; exact (g _).injective.ne (by decide)
  have mid : g (.inr 1) = a := by
    have e₁ : g (.inr 1) 1 = a 1 := (h (some (0,1))).symm
    have e₂ : g (.inr 1) 2 = a 2 :=
      (show g (.inr 1) 2 = g (.inl 1) 2 from (h (some (1,1))).symm).trans (by rw [left])
    refine two (third a _ (a := 1) (b := 2) (by decide) (by decide) (by decide) ?_ ?_) e₁
    · rw [← e₁]; exact (g _).injective.ne (by decide)
    rw [← e₂]; exact (g _).injective.ne (by decide)
  have edge : g (.inr 2) = a := by
    have e : g (.inr 2) 0 = a 0 := cross.symm.trans (by rw [left])
    refine two e (third a _ (a := 0) (b := 2) (by decide) (by decide) (by decide) ?_ ?_)
    · rw [← e]; exact (g _).injective.ne (by decide)
    rw [← r]; exact (g _).injective.ne (by decide)
  have last : g (.inl 2) = a :=
    two ((show g (.inl 2) 0 = g (.inr 1) 0 from h (some (2,1))).trans (by rw [mid]))
      ((show g (.inl 2) 1 = g (.inr 2) 1 from h (some (2,2))).trans (by rw [edge]))
  have all (r : People6) : g r = a := by
    rcases r with x|x <;> fin_cases x <;> first | rfl | assumption
  exact (all i).trans (all j).symm

open Mettapedia.Logic.TheoryModel

variable (d : Dictionaries People6 (Fin 3))

def probe := repaired.record d none

/-- This particular next experiment is undecided in every presentation
    of the initial evidence. Neither side is vacuous. -/
theorem open_probe :
    let a := Satisfaction.answer ReferenceAlignment.agrees (layout.evidence d) (probe d)
    a.supporting.Nonempty ∧ a.refuting.Nonempty := by
  let counter : Dictionaries People6 (Fin 3) := fun i => (d i).trans (alternative i)
  have valid : counter ∈ models ReferenceAlignment.agrees (layout.evidence d) := by
    rw [layout.consistent d counter]
    intro e
    simpa [counter] using agrees e
  have yes : ReferenceAlignment.agrees d (probe d) := by
    simp [ReferenceAlignment.agrees,probe,Plan.record]
  have no : ¬ ReferenceAlignment.agrees counter (probe d) := by
    simp only [ReferenceAlignment.agrees,probe,Plan.record,counter,Equiv.trans_apply,
      Equiv.apply_symm_apply]
    exact (by decide : (2 : Fin 3) ≠ 1)
  exact ⟨⟨d,layout.possible d,yes⟩,⟨counter,valid,no⟩⟩

theorem revision :
    (Satisfaction.world ReferenceAlignment.agrees).revise (layout.evidence d) {probe d} =
      repaired.evidence d := by
  change layout.evidence d ∪ {probe d} = _
  ext q
  constructor
  · rintro (⟨e,rfl⟩|rfl)
    · exact ⟨some e,rfl⟩
    exact ⟨none,rfl⟩
  rintro ⟨_|e,rfl⟩
  · exact .inr rfl
  exact .inl ⟨e,rfl⟩

theorem one_more_decides (q : Query People6 (Fin 3)) :
    let wm := Satisfaction.world ReferenceAlignment.agrees
    (wm.extract (wm.revise (layout.evidence d) {probe d}) q).refuting = ∅ ↔
      ReferenceAlignment.agrees d q := by
  dsimp only
  rw [revision]
  exact repaired.answer_exact d repaired_aligns q

end Grid

end Mettapedia.Logic.WorldModel.ThreeNames
