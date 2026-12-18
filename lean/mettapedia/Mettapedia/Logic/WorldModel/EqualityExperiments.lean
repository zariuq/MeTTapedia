module

public import Mettapedia.Logic.WorldModel.PositiveQueryCost
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

/-!
# When do indirect equality tests answer a question?

A probe reports whether its two endpoints have equal labels. Some
equalities are known; others may be probed at a cost of one. The
hidden labelling remains fixed. For two labels the exact worst-case
cost is a shortest path, since inequalities also transport a bit.
With a third label a path need not suffice: even arbitrarily many
indirect probes can fail.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.EqualityExperiments

open Mettapedia.Logic.Metaphysics.Ultrainfinite DecisionTree
open PositiveQueryCost

variable {V A : Type*}

structure Tests (V : Type*) where
  given : V → V → Prop
  ask : ℕ → V × V
  allowed : Set ℕ
  start : V
  goal : V

namespace Tests

variable (T : Tests V)

def free := Relation.EqvGen T.given

def use (x y : V) :=
  x = y ∨ ∃ i ∈ T.allowed, T.ask i = (x,y) ∨ T.ask i = (y,x)

/-- At most n paid comparisons, with known equalities free before,
    after, and between them. -/
def layer : ℕ → V → Prop
  | 0, v => T.free T.start v
  | n+1, v => ∃ a b, layer n a ∧ T.use a b ∧ T.free b v

def legal (c : V → A) := ∀ x y, T.given x y → c x = c y

def reply [DecidableEq A] (c : V → A) (i : ℕ) :=
  decide (c (T.ask i).1 = c (T.ask i).2)

def success (A : Type*) [DecidableEq A] (n : ℕ) :=
  feasible {c | T.legal c} (fun c : V → A => c T.start = c T.goal)
    T.reply T.allowed n

variable {T} {a b : V} {n m : ℕ}

theorem legal_eq {c : V → A} (valid : T.legal c) (same : T.free a b) : c a = c b := by
  induction same with
  | rel x y g => exact valid x y g
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ l r => exact l.trans r

theorem layer_extend (inside : T.layer n a) (edge : T.free a b) : T.layer n b := by
  cases n with
  | zero => exact Relation.EqvGen.trans _ _ _ inside edge
  | succ k =>
    obtain ⟨x,y,h,r,e⟩ := inside
    exact ⟨x,y,h,r,Relation.EqvGen.trans _ _ _ e edge⟩

theorem later (le : n ≤ m) (inside : T.layer n a) : T.layer m a := by
  induction le with
  | refl => exact inside
  | step _ ih => exact ⟨a,a,ih,.inl rfl,Relation.EqvGen.refl _⟩

theorem at_start (T : Tests V) (n : ℕ) : T.layer n T.start :=
  later (Nat.zero_le n) (show T.layer 0 T.start from Relation.EqvGen.refl _)

open scoped Classical

noncomputable def cut (T : Tests V) (n : ℕ) (v : V) := decide (T.layer n v)

theorem cut_legal (T : Tests V) (n : ℕ) : T.legal (T.cut n) := by
  intro u v edge
  have act : T.free u v := Relation.EqvGen.rel _ _ edge
  have eq : T.layer n u ↔ T.layer n v :=
    ⟨fun h => layer_extend h act,fun h => layer_extend h (.symm _ _ act)⟩
  simp [cut,eq]

def crosses (T : Tests V) (n i : ℕ) :=
  T.cut n (T.ask i).1 ≠ T.cut n (T.ask i).2

theorem reached_next {i : ℕ} (allowed : i ∈ T.allowed) (boundary : T.crosses n i) :
    T.layer (n+1) (T.ask i).1 ∧ T.layer (n+1) (T.ask i).2 := by
  by_cases seen : T.layer n (T.ask i).1
  · exact ⟨later (Nat.le_succ _) seen,
      ⟨_,_,seen,.inr ⟨i,allowed,.inl rfl⟩,.refl _⟩⟩
  have other : T.layer n (T.ask i).2 := by
    by_contra absent
    exact boundary (by simp [cut,seen,absent])
  exact ⟨⟨_,_,other,.inr ⟨i,allowed,.inr rfl⟩,.refl _⟩,later (Nat.le_succ _) other⟩

theorem one_cut {i : ℕ} (allowed : i ∈ T.allowed)
    (first : T.crosses n i) (second : T.crosses m i) : n = m := by
  have earlier {x y : ℕ} (u : T.crosses x i) (v : T.crosses y i) : ¬ x < y := by
    intro lt
    obtain ⟨l,r⟩ := reached_next allowed u
    exact v (by simp [cut,later lt l,later lt r])
  exact Nat.le_antisymm (Nat.le_of_not_gt (earlier second first))
    (Nat.le_of_not_gt (earlier first second))

/-- Even an adaptive strategy has to cross every layer on its
    all-equal run. A single authorized probe can cross at most one. -/
theorem layers_needed (win : T.success Bool n) : T.layer n T.goal := by
  by_contra far
  obtain ⟨d,exactly⟩ := win
  let c : V → Bool := fun _ => true
  let tests := asked d (T.reply c)
  obtain ⟨eq,short,permitted⟩ := exactly c (fun _ _ _ => rfl)
  have hits (k : Fin (n+1)) : ∃ i ∈ tests, T.crosses k.val i := by
    by_contra! no
    have same : d.run (T.reply (T.cut k.val)) = d.run (T.reply c) := by
      apply replay
      intro i m
      have inside := not_not.mp (no i m)
      simp [reply,c,inside]
    have agrees := (exactly _ (cut_legal T k.val)).1.mp (same.trans (eq.mpr rfl))
    have absent : ¬ T.layer k.val T.goal := fun h =>
      far (later (Nat.le_of_lt_succ k.isLt) h)
    simp [cut,at_start,absent] at agrees
  choose select found crossesAt using hits
  let f : Fin (n+1) → (tests.toFinset : Finset ℕ) :=
    fun k => ⟨select k,List.mem_toFinset.mpr (found k)⟩
  have inj : Function.Injective f := by
    intro k j equal
    have e : select k = select j := congrArg Subtype.val equal
    exact Fin.ext (one_cut (permitted _ (found k)) (crossesAt k) (e.symm ▸ crossesAt j))
  have card := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at card
  exact Nat.not_succ_le_self n (card.trans ((List.toFinset_card_le tests).trans short))

def invert (d : DecisionTree Bool) := d.bind fun b => .answer (!b)

theorem inverse_path (d : DecisionTree Bool) (x) : asked (invert d) x = asked d x := by
  induction d with
  | answer => rfl
  | query i l r lIH rIH =>
    change asked (.query i (invert l) (invert r)) _ = _
    rw [asked_query,asked_query,lIH,rIH]

theorem test_edge {i : ℕ} (joins : T.ask i = (a,b) ∨ T.ask i = (b,a)) (c : V → Bool) :
    T.reply c i = true ↔ c a = c b := by
  rcases joins with h|h <;> simp [reply,h,eq_comm]

/-- Compose two binary comparisons with a shared endpoint. -/
private theorem binary_step (x y z value sensed : Bool)
    (one : value = true ↔ x = y) (two : sensed = true ↔ y = z) :
    (cond sensed value (!value)) = true ↔ x = z := by
  revert one two
  cases x <;> cases y <;> cases z <;> cases value <;> cases sensed <;> decide

theorem realize (path : T.layer n a) :
    feasible {c | T.legal c} (fun c : V → Bool => c T.start = c a) T.reply T.allowed n := by
  induction n generalizing a with
  | zero =>
    exact ⟨.answer true,fun c valid =>
      ⟨⟨fun _ => legal_eq valid path,fun _ => rfl⟩,le_rfl,by simp [asked,DecisionTree.trace]⟩⟩
  | succ n ih =>
    obtain ⟨u,v,before,step,last⟩ := path
    obtain ⟨d,works⟩ := ih before
    rcases step with rfl|⟨i,allowed,joins⟩
    · refine ⟨d,fun c valid => ?_⟩
      obtain ⟨ok,cost,scope⟩ := works c valid
      dsimp only
      rw [← legal_eq valid last]
      exact ⟨ok,cost.trans (Nat.le_succ _),scope⟩
    refine ⟨.query i (invert d) d,fun c valid => ?_⟩
    obtain ⟨ok,cost,scope⟩ := works c valid
    rw [asked_query,inverse_path,Bool.cond_eq_ite,ite_self,List.length_cons]
    refine ⟨?_,Nat.succ_le_succ cost,?_⟩
    · dsimp only
      rw [← legal_eq valid last,run,invert,run_bind]
      exact binary_step _ _ _ _ _ ok (test_edge joins c)
    simpa using And.intro allowed scope

theorem binary_iff : T.success Bool n ↔ T.layer n T.goal :=
  ⟨layers_needed,realize⟩

theorem relabel {B : Type*} [DecidableEq A] [DecidableEq B] {f : A → B}
    (inj : Function.Injective f) (p : T.success B n) : T.success A n := by
  obtain ⟨d,works⟩ := p
  refine ⟨d,?_⟩
  intro c valid
  have asB : T.legal (f ∘ c) := fun _ _ h => congrArg f (valid _ _ h)
  have read : T.reply (f ∘ c) = T.reply c := by
    funext j
    simp [reply,inj.eq_iff]
  obtain ⟨ok,cost,scope⟩ := works _ asB
  rw [read] at ok cost scope
  exact ⟨ok.trans inj.eq_iff,cost,scope⟩

theorem direct [DecidableEq A] (path : T.layer 1 T.goal) (n : ℕ) : T.success A (n+1) := by
  obtain ⟨u,v,before,h,after⟩ := path
  have pre : T.free T.start u := before
  rcases h with rfl|⟨i,allowed,joins⟩
  · exact ⟨.answer true,fun c valid => ⟨⟨fun _ =>
      (legal_eq valid pre).trans (legal_eq valid after),fun _ => rfl⟩,
      Nat.zero_le _,by simp [asked,DecisionTree.trace]⟩⟩
  refine ⟨.query i (.answer false) (.answer true), fun c valid => ?_⟩
  dsimp only
  rw [legal_eq valid pre, ← legal_eq valid after]
  rcases joins with e | e <;> simp [asked,DecisionTree.trace,reply,e,allowed,run,eq_comm]

/-- Colour the two known endpoint classes alike or differently.
    Everything outside them receives a third label. -/
noncomputable def marking (T : Tests V) (x y z : A) (v : V) :=
  if T.free T.start v then x else if T.free v T.goal then y else z

theorem marking_legal (x y z : A) : T.legal (T.marking x y z) := by
  intro u v edge
  have act : T.free u v := Relation.EqvGen.rel _ _ edge
  have right : T.free T.start u ↔ T.free T.start v :=
    ⟨fun h => .trans _ _ _ h act,fun h => .trans _ _ _ h (.symm _ _ act)⟩
  have left : T.free u T.goal ↔ T.free v T.goal :=
    ⟨fun h => .trans _ _ _ (.symm _ _ act) h, fun h => .trans _ _ _ act h⟩
  simp [marking,right,left]

variable [DecidableEq A]

theorem indistinguishable (x y z : A) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (far : ¬ T.layer 1 T.goal) :
    ∃ c d : V → A, T.legal c ∧ T.legal d ∧ c T.start = c T.goal ∧ d T.start ≠ d T.goal ∧
      ∀ i ∈ T.allowed, T.reply c i = T.reply d i := by
  have diff : ¬ T.free T.start T.goal := fun h =>
    far (later (n := 0) (by decide) h)
  have ss : T.free T.start T.start := .refl _
  have tt : T.free T.goal T.goal := .refl _
  refine ⟨T.marking x x z,T.marking x y z,marking_legal x x z,marking_legal x y z,
    by simp [marking,diff,ss,tt], by simp [marking,diff,ss,tt,xy],?_⟩
  intro i allowed
  let a := (T.ask i).1
  let b := (T.ask i).2
  have left : ¬ (T.free T.start a ∧ T.free b T.goal) :=
    fun h => far ⟨a,b,h.1,.inr ⟨i,allowed,.inl rfl⟩,h.2⟩
  have right : ¬ (T.free T.start b ∧ T.free a T.goal) :=
    fun h => far ⟨b,a,h.1,.inr ⟨i,allowed,.inr rfl⟩,h.2⟩
  change decide (T.marking x x z a = T.marking x x z b) =
    decide (T.marking x y z a = T.marking x y z b)
  by_cases a₀ : T.free T.start a <;> by_cases b₀ : T.free T.start b <;>
    by_cases a₁ : T.free a T.goal <;> by_cases b₁ : T.free b T.goal <;>
    simp_all [marking, Ne.symm xz, Ne.symm yz]

theorem ternary_iff {x y z : A} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    T.success A (n+1) ↔ T.layer 1 T.goal := by
  refine ⟨?_,fun h => direct h n⟩
  rintro ⟨program,ok⟩
  by_contra far
  obtain ⟨c,d,u,v,yes,no,matchAt⟩ := indistinguishable x y z xy xz yz far
  have result : program.run (T.reply d) = program.run (T.reply c) :=
    replay fun i m => (matchAt _ ((ok c u).2.2 i m)).symm
  exact no ((ok d v).1.mp (result.trans ((ok c u).1.mpr yes)))

theorem zero_iff [Nontrivial A] : T.success A 0 ↔ T.free T.start T.goal := by
  constructor
  · intro test
    obtain ⟨a,b,ne⟩ := exists_pair_ne A
    have inj : Function.Injective (fun c : Bool => if c then a else b) := by
      rintro (_|_) (_|_) h <;> simp_all
    exact layers_needed (relabel inj test)
  intro known
  exact ⟨.answer true,fun c h => ⟨⟨fun _ => legal_eq h known,fun _ => rfl⟩,
    le_rfl,by simp [asked,DecisionTree.trace]⟩⟩

end Tests

namespace Corridor

/-- Adjacent comparisons on 0,...,k+r. The first k edges
    are already known equal. -/
def line (k r : ℕ) : Tests ℕ where
  given i j := i < k ∧ j = i + 1
  ask i := (i,i+1)
  allowed := {i | i < k+r}
  start := 0
  goal := k + r

variable {k r n : ℕ}

theorem free_bound {a b : ℕ} (e : (line k r).free a b) :
    a = b ∨ (a ≤ k ∧ b ≤ k) := by
  induction e with
  | rel a b h =>
    change a < k ∧ b = a + 1 at h
    omega
  | refl => exact .inl rfl
  | symm _ _ _ ih => omega
  | trans _ _ _ _ _ p q => omega

theorem upper {a : ℕ} (h : (line k r).layer n a) : a ≤ k+n := by
  induction n generalizing a with
  | zero =>
    have e : (line k r).free 0 a := h
    have := free_bound e
    omega
  | succ n ih =>
    obtain ⟨x,y,p,link,e⟩ := h
    have := ih p
    have := free_bound e
    rcases link with rfl|⟨j,_,join⟩
    · omega
    simp [line] at join
    omega

theorem walk (k r : ℕ) : (line k r).layer r (k+r) := by
  have initialSteps (a : ℕ) (h : a ≤ k) : (line k r).free 0 a := by
    induction a with
    | zero => exact .refl _
    | succ a ih =>
      exact .trans _ _ _ (ih (by omega)) (.rel _ _ ⟨h,rfl⟩)
  suffices ∀ m ≤ r, (line k r).layer m (k+m) from this r le_rfl
  intro m le
  induction m with
  | zero => exact initialSteps _ le_rfl
  | succ m ih => exact ⟨_,_,ih (by omega),.inr ⟨k+m,by change k+m < k+r; omega,.inl rfl⟩,.refl _⟩

theorem binary : (line k r).success Bool n ↔ r ≤ n := by
  rw [Tests.binary_iff]
  exact ⟨fun h => Nat.le_of_add_le_add_left (upper h),fun le => Tests.later le (walk ..)⟩

theorem three : (line k r).success (Fin 3) (n+1) ↔ r ≤ 1 :=
  (Tests.ternary_iff (x := (0 : Fin 3)) (y := 1) (z := 2) (by decide)
    (by decide) (by decide)).trans (Tests.binary_iff.symm.trans binary)

end Corridor

end Mettapedia.Logic.WorldModel.EqualityExperiments
