module

public import Mettapedia.Languages.MM0.LeanLogic.UniverseSoundness
import all Lean.Level

/-!
# Completeness of the universe proof producer

After splitting, each side is a maximum of numerals and shifted parameters.
A single summand on the left can be tested at one valuation. For a numeral
set all parameters to zero. For a shifted parameter set just that parameter
above the weight of the entire right side. Every summand on the right is
then either too small or at least as large as the distinguished parameter.
This supplies the choice of branch in the proof of a maximum inequality.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.Universe
open Lean4Lean

def summand : VLevel → Prop
  | .zero | .param _ => True
  | .succ a => summand a
  | _ => False

def normal : VLevel → Prop
  | .max a b => normal a ∧ normal b
  | x => summand x

theorem summand_normal {x : VLevel} (h : summand x) : normal x := by
  cases x <;> first | exact h | cases h

theorem raise_normal {x : VLevel} (h : normal x) : normal (raiseLevel x) := by
  induction x with
  | max _ _ f g => exact ⟨f h.1,g h.2⟩
  | _ => exact h

def test (ns : List Nat) (k : Nat) : VLevel → Prop
  | .zero => ∀ j, ns.getD j 0 = 0
  | .param i => k < ns.getD i 0 ∧ ∀ j, j ≠ i → ns.getD j 0 = 0
  | .succ a => test ns k a
  | _ => False

theorem test_exists {a : VLevel} (h : summand a) (k : Nat) : ∃ ns, test ns k a := by
  induction a with
  | zero => exact ⟨[],by simp [test]⟩
  | param i =>
    refine ⟨List.replicate i 0 ++ [k+1],?_⟩
    constructor
    · simp [List.getD]
    · intro j ne
      by_cases hj : j < i
      · simp [List.getD,List.getElem?_append,hj]
      · simp [List.getD,List.getElem?_eq_none (by simp; omega :
          (List.replicate i 0 ++ [k+1]).length ≤ j)]
  | succ a ih => exact ih h
  | max | imax => cases h

theorem test_bound {a : VLevel} {ns : List Nat} {k : Nat} (h : test ns k a) (j : Nat) :
    ns.getD j 0 ≤ a.eval ns := by
  induction a with
  | zero => rw [h j]; exact Nat.zero_le _
  | param i =>
    by_cases eq : j = i
    · subst j; exact le_rfl
    · rw [h.2 j eq]; exact Nat.zero_le _
  | succ a ih => exact Nat.le_succ_of_le (ih h)
  | max | imax => cases h

theorem smaller {ns : List Nat} {a : VLevel} {k l : Nat} (h : test ns k a) (le : l ≤ k) :
    test ns l a := by
  induction a with
  | zero => exact h
  | param i => exact ⟨lt_of_le_of_lt le h.1,h.2⟩
  | succ a ih => exact ih h
  | max | imax => cases h

theorem gap {ns : List Nat} {i k : Nat} (h : test ns k (.param i))
    (b : VLevel) (nb : normal b) :
    b.eval ns < weight b ∨ ns.getD i 0 ≤ b.eval ns := by
  induction b with
  | zero => exact .inl (Nat.zero_lt_succ 0)
  | param j =>
    by_cases e : j = i
    · subst j; exact .inr le_rfl
    · left; simp only [VLevel.eval,weight,h.2 _ e]; decide
  | succ b ih =>
    have := ih (summand_normal (x := b) nb)
    simp only [VLevel.eval,weight]
    omega
  | max a b ih ik =>
    rcases ih nb.1 with h | h
    · rcases ik nb.2 with k | k
      · exact .inl (max_lt (by simp only [weight]; omega) (by simp only [weight]; omega))
      · exact .inr (k.trans (Nat.le_max_right _ _))
    · exact .inr (h.trans (Nat.le_max_left _ _))
  | imax => cases nb

/-- A summand on the left has a single decisive test valuation. -/
theorem order_test (n : Nat) (a b : VLevel) (ns : List Nat)
    (room : weight a + weight b ≤ n) (ha : test ns (weight b) a)
    (hb : normal b) (le : a.eval ns ≤ b.eval ns) : (order n a b).isSome := by
  induction n generalizing a b with
  | zero =>
    have : 0 < weight a := by cases a <;> simp [weight]
    omega
  | succ n ih =>
    cases a with
    | zero => rfl
    | max | imax => cases ha
    | param i =>
      cases b with
      | zero =>
        have pos := ha.1
        simp only [weight,VLevel.eval] at pos le
        omega
      | param j =>
        by_cases e : j = i
        · subst j; simp [order]
        · have pos := ha.1
          simp only [VLevel.eval,ha.2 _ e] at le
          omega
      | succ b =>
        have nb : normal b := summand_normal (x := b) hb
        have high := ha.1
        have g := gap ha b nb
        simp only [weight,VLevel.eval] at high le room
        have ok := ih (.param i) b (by simp only [weight]; omega) (smaller ha (by simp [weight])) nb (by
          simp only [VLevel.eval]
          omega)
        simp [order,ok]
      | max b c =>
        simp only [weight] at room
        simp [VLevel.eval] at le
        simp [order]
        rcases le with h | h
        · exact .inl (ih (.param i) b (by simp only [weight]; omega) (smaller ha (by simp only [weight]; omega)) hb.1 h)
        · exact .inr (ih (.param i) c (by simp only [weight]; omega) (smaller ha (by simp only [weight]; omega)) hb.2 h)
      | imax => cases hb
    | succ a =>
      cases b with
      | zero => simp [VLevel.eval] at le
      | param j =>
        have := test_bound (a := a) ha j
        simp only [VLevel.eval] at le
        omega
      | succ b =>
        simp only [weight] at room
        simp only [VLevel.eval,Nat.add_le_add_iff_right] at le
        have ok := ih a b (by omega) (smaller (a := a) ha (by simp [weight]))
          (summand_normal (x := b) hb) le
        simp [order,ok]
      | max b c =>
        simp only [weight] at room
        change a.eval ns + 1 ≤ max (b.eval ns) (c.eval ns) at le
        simp [order]
        rcases le_max_iff.mp le with h | h
        · exact .inl (ih (.succ a) b (by simp only [weight]; omega)
            (smaller ha (by simp only [weight]; omega)) hb.1 h)
        · exact .inr (ih (.succ a) c (by simp only [weight]; omega)
            (smaller ha (by simp only [weight]; omega)) hb.2 h)
      | imax => cases hb

theorem order_summand (a b : VLevel) (ha : summand a) (hb : normal b)
    (le : ∀ ns, a.eval ns ≤ b.eval ns) (n : Nat) (room : weight a + weight b ≤ n) :
    (order n a b).isSome := by
  obtain ⟨ns,h⟩ := test_exists ha (weight b)
  exact order_test n a b ns room h hb (le ns)

theorem order_complete (a b : VLevel) (ha : normal a) (hb : normal b)
    (le : ∀ ns, a.eval ns ≤ b.eval ns) (n : Nat) (room : weight a + weight b ≤ n) :
    (order n a b).isSome := by
  induction a generalizing n with
  | max x y ih ik =>
    cases n with
    | zero => simp [weight] at room
    | succ n =>
      simp only [weight] at room
      have l := ih ha.1 (fun ns => le_trans (Nat.le_max_left _ _) (le ns)) n (by omega)
      have r := ik ha.2 (fun ns => le_trans (Nat.le_max_right _ _) (le ns)) n (by omega)
      rw [order]
      obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp l
      obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp r
      simp [hp,hq]
  | _ =>
    exact order_summand _ _ ha hb le n room

def assignment (m : List Bool) (ns : List Nat) : List Nat :=
  List.ofFn fun i : Fin m.length => if m.get i then ns.getD i.val 0 + 1 else 0

theorem assignment_at {m : List Bool} (ns : List Nat) {i : Nat} {b : Bool}
    (h : m[i]? = some b) :
    (assignment m ns).getD i 0 = if b then ns.getD i 0 + 1 else 0 := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  simp [assignment,List.getD,hi]

theorem bit_complete (m : List Bool) (i : Nat) (h : i < m.length) :
    ∃ b p, bit m i = some (b,p) := by
  induction m generalizing i with
  | nil => cases h
  | cons c m ih =>
    cases i with
    | zero => exact ⟨_,_,rfl⟩
    | succ i =>
      obtain ⟨b,p,e⟩ := ih i (Nat.lt_of_succ_lt_succ h)
      simp [bit,e]

/-- Every residual valuation gives a valuation of the original levels,
so semantic equality is preserved on each branch. -/
theorem branch_complete (m : List Bool) (a : VLevel) (h : a.WF m.length) :
    ∃ x, branch m a = some x ∧ normal x.result ∧
      ∀ ns, x.result.eval ns = a.eval (assignment m ns) ∧
        x.pos = decide (0 < a.eval (assignment m ns)) := by
  induction a with
  | zero =>
    refine ⟨_,rfl,?_,?_⟩
    · trivial
    · intro ns; exact ⟨rfl,rfl⟩
  | param i =>
    obtain ⟨b,p,found⟩ := bit_complete m i h
    have lookup := bit_sound found
    cases b <;> simp [branch,found,normal,summand,VLevel.eval,assignment_at _ lookup,-List.getD_eq_getElem?_getD]
  | succ a ih =>
    obtain ⟨x,hit,nx,sem⟩ := ih h
    simp only [branch,hit,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,
      exists_eq_left']
    exact ⟨raise_normal nx,fun ns => by simp [VLevel.eval,raise_eval,(sem ns).1]⟩
  | max a b ih ik =>
    obtain ⟨x,hit,nx,sx⟩ := ih h.1
    obtain ⟨y,hit',ny,sy⟩ := ik h.2
    simp only [branch,hit,hit',Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,
      exists_eq_left']
    refine ⟨⟨nx,ny⟩,fun ns => ?_⟩
    simp [combine,VLevel.eval,(sx ns).1,(sy ns).1,(sx ns).2,(sy ns).2]
  | imax a b ih ik =>
    obtain ⟨x,hit,nx,sx⟩ := ih h.1
    obtain ⟨y,hit',ny,sy⟩ := ik h.2
    simp only [branch,hit,hit',Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,
      exists_eq_left']
    split
    · rename_i pos
      refine ⟨⟨nx,ny⟩,fun ns => ?_⟩
      have nz : 0 < b.eval (assignment m ns) := of_decide_eq_true ((sy ns).2.symm.trans pos)
      simp [combine,VLevel.eval,Lean.Nat.imax,(sx ns).1,(sy ns).1,pos,Nat.ne_of_gt nz,nz]
    · rename_i neg
      refine ⟨by trivial,fun ns => ?_⟩
      have z : b.eval (assignment m ns) = 0 := by
        have := (sy ns).2
        simp [Bool.eq_false_iff.mpr neg] at this
        exact this
      simp [VLevel.eval,Lean.Nat.imax,z]

theorem split_complete (a b : VLevel) (eq : a ≈ b) (k : Nat) (m : List Bool)
    (ha : a.WF (k + m.length)) (hb : b.WF (k + m.length)) :
    (split a b k m).isSome := by
  induction k generalizing m with
  | zero =>
    rw [Nat.zero_add] at ha hb
    obtain ⟨x,ex,nx,sx⟩ := branch_complete m a ha
    obtain ⟨y,ey,ny,sy⟩ := branch_complete m b hb
    have same (ns : List Nat) : x.result.eval ns = y.result.eval ns := by
      rw [(sx ns).1,(sy ns).1,VLevel.equiv_def.mp eq]
    let n := 2 * (weight x.result + weight y.result)
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (order_complete _ _ nx ny
      (fun i => (same i).le) n (by unfold n; omega))
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp (order_complete _ _ ny nx
      (fun i => (same i).ge) n (by unfold n; omega))
    unfold n at hp hq
    simp [split,ex,ey,hp,hq]
  | succ k ih =>
    have both (c : Bool) : (split a b k (c::m)).isSome := by
      have size : k + (c::m).length = k+1 + m.length := by rw [List.length_cons]; omega
      exact ih _ (by rwa [size]) (by rwa [size])
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (both false)
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp (both true)
    simp [split,hp,hq]

/-- The witness generator succeeds exactly on well-formed, equivalent
levels. This concerns production, independently of target proof checking. -/
theorem prove_iff (n : Nat) (a b : VLevel) :
    (prove n a b).isSome = true ↔ a.WF n ∧ b.WF n ∧ a ≈ b := by
  refine ⟨prove_sound _ _ _,?_⟩
  rintro ⟨ha,hb,eq⟩
  unfold prove
  split
  · exact (reflexive_exists _ _).mpr ha
  · rw [Option.isSome_map]
    exact split_complete a b eq n [] ha hb

#print axioms prove_iff

end Mettapedia.Languages.MM0.LeanLogic.Universe
