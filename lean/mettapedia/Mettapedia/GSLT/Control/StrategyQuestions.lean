module

public import Mettapedia.GSLT.Control.StrategyInspection
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators

/-!
# How many binary answers identify a strategy program?

A finite menu of inequivalent modes can be encoded freely using Boolean
combinations of their separating formulas. The minimum concerns binary
answers, with no bound on formula size or on the cost of a question.
The same minimum is attainable under a depth limit precisely when
every two menu entries differ within that limit. The formula for one
bit only needs to separate pairs on opposite sides of the bit.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control.LocalStrategy.Core

open Mettapedia.GSLT.HennessyMilner (Formula)
open Mettapedia.GSLT.HennessyMilner.FiniteDepth

variable {T M F E : Type} (l : Language T M F E)

@[simp] theorem holds_out (m : M) (f : Question (T := T) (F := F)) :
    holds l f (classify l m).out ↔ holds l f m :=
  (class_iff l _ m).mp (Quotient.out_eq _) f

def reads (f : Question (T := T) (F := F)) (a : ModeClass l) := holds l f a.out

variable (menu : Finset (ModeClass l))

def Identifies {k : ℕ} (ask : Fin k → Question (T := T) (F := F)) :=
  ∀ a b : ↥menu, (∀ i, reads l (ask i) a.val ↔ reads l (ask i) b.val) → a = b

def Resolves (depth : ℕ) :=
  ∀ a b : ↥menu, a ≠ b → Difference l depth a.val.out b.val.out

private theorem different {a b : ↥menu} (ne : a ≠ b) :
    classify l a.val.out ≠ classify l b.val.out := fun h =>
  ne (Subtype.ext ((Quotient.out_eq a.val).symm.trans (h.trans (Quotient.out_eq b.val))))

theorem resolves_finite [Finite (ModeClass l)] :
    Resolves l menu (Nat.card (ModeClass l) - 2) :=
  fun _ _ h => (inspection_bound ..).mpr (different l menu h)

/-- Even when the controller has infinitely many classes, a finite
menu of them can be identified at a common finite depth. -/
theorem finite_depth : ∃ d, Resolves l menu d := by
  classical
  have pairs (v : ↥menu × ↥menu) : ∃ f, v.1 ≠ v.2 →
      reads l f v.1.val ∧ ¬ reads l f v.2.val := by
    by_cases ne : v.1 = v.2
    · exact ⟨.top,fun h => (h ne).elim⟩
    obtain ⟨f,ok⟩ := separator l (different l menu ne)
    exact ⟨f,fun _ => ok⟩
  choose ask ok using pairs
  refine ⟨Finset.univ.sup (fun v => (ask v).depth),fun a b ne => (difference_iff ..).mpr ?_⟩
  exact ⟨ask (a,b),Finset.le_sup (f := fun v => (ask v).depth) (Finset.mem_univ _),ok (a,b) ne⟩

/-- Select any subfamily without increasing the inspection depth. -/
theorem realizes_at {d : ℕ} (deep : Resolves l menu d) (pick : ↥menu → Prop) :
    ∃ f, f.depth ≤ d ∧ ∀ a : ↥menu, reads l f a.val ↔ pick a := by
  classical
  have separate (a : {a // pick a}) (b : {b // ¬ pick b}) :
      ∃ f, f.depth ≤ d ∧ reads l f a.val.val ∧ ¬ reads l f b.val.val := by
    have ne : a.val ≠ b.val := fun h => b.property (h ▸ a.property)
    exact (difference_iff ..).mp (deep _ _ ne)
  choose test good using separate
  refine ⟨.neg (finiteConjunction fun a => .neg (finiteConjunction (test a))),?_,?_⟩
  · apply finiteConjunction_depth
    intro a
    exact finiteConjunction_depth (test a) d fun b => (good a b).1
  · intro c
    let clauses := fun a => Formula.neg (finiteConjunction (test a))
    have perClause := finiteConjunction_satisfaction (system l) clauses c.val.out
    constructor
    · intro yes
      by_contra miss
      exact yes (perClause.mpr fun a row => (good a ⟨c,miss⟩).2.2
        ((finiteConjunction_satisfaction (system l) (test a) _).mp row _))
    · intro hit denied
      let a : {a // pick a} := ⟨c,hit⟩
      exact (perClause.mp denied a)
        ((finiteConjunction_satisfaction (system l) (test a) _).mpr fun b => (good a b).2.1)

theorem realizes (pick : ModeClass l → Prop) :
    ∃ f, ∀ a ∈ menu, reads l f a ↔ pick a := by
  obtain ⟨_,deep⟩ := finite_depth l menu
  obtain ⟨f,_,yes⟩ := realizes_at l menu deep (fun a => pick a.val)
  exact ⟨f,fun a h => yes ⟨a,h⟩⟩

theorem bits_depth_iff (k d : ℕ) :
    (∃ ask : Fin k → Question (T := T) (F := F),
      Identifies l menu ask ∧ ∀ i, (ask i).depth ≤ d) ↔
      menu.card ≤ 2 ^ k ∧ Resolves l menu d := by
  classical
  have size : Fintype.card ↥menu ≤ Fintype.card (Fin k → Bool) ↔ menu.card ≤ 2 ^ k := by
    simp
  constructor
  · rintro ⟨ask,exactKey,short⟩
    constructor
    · let bits (a : ↥menu) (i : Fin k) := decide (reads l (ask i) a.val)
      apply size.mp
      apply Fintype.card_le_of_injective bits
      intro a b eq
      exact exactKey a b fun i => by simpa [bits] using congrFun eq i
    · intro a b ne
      by_contra no
      have agree := rounds_of_no_difference l no
      exact ne (exactKey a b fun i => sat_iff_of_rounds _ _ d (short i) agree)
  · rintro ⟨enough,deep⟩
    obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le (size.mpr enough)
    choose ask good using fun i : Fin k => realizes_at l menu deep (fun a => encode a i = true)
    refine ⟨ask,?_,fun i => (good i).1⟩
    intro a b same
    apply encode.injective
    funext i
    exact Bool.eq_iff_iff.mpr (((good i).2 a).symm.trans ((same i).trans ((good i).2 b)))

theorem bits_iff (k : ℕ) :
    (∃ ask : Fin k → Question (T := T) (F := F), Identifies l menu ask) ↔
      menu.card ≤ 2 ^ k := by
  constructor
  · rintro ⟨ask,ok⟩
    exact ((bits_depth_iff l menu k _).mp
      ⟨ask,ok,fun i => Finset.le_sup (f := fun j => (ask j).depth) (Finset.mem_univ i)⟩).1
  · intro enough
    obtain ⟨d,deep⟩ := finite_depth l menu
    obtain ⟨ask,ok,_⟩ := (bits_depth_iff l menu k d).mpr ⟨enough,deep⟩
    exact ⟨ask,ok⟩

end Mettapedia.GSLT.Control.LocalStrategy.Core
