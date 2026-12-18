module

public import Mettapedia.Logic.Metaphysics.ObservableTheories
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Topology.Instances.ZMod

/-!
# Choosing witnesses without hidden name preferences

A change of names may act on both states and submitted witnesses. A
finite client sees only reports. A single witness must pass throughout
the report fibre and be fixed by its stabilizer. On compact worlds and
for finite groups this pointwise condition also suffices.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.EquivariantReports

open DecisionTree

variable {X Y K : Type*} (G : Type*) [Group G] [MulAction G X] [MulAction G Y]

def Compatible (m : X → K) := ∀ g : G, ∀ x y, m x = m y → m (g • x) = m (g • y)

def Covariant (R : X → Y → Prop) := ∀ g : G, ∀ x a, R x a → R (g • x) (g • a)

def Fixed (m : X → K) (x : X) (a : Y) := ∀ g : G, m (g • x) = m x → g • a = a

variable {G} {k : X → K} {R : X → Y → Prop}

def orbit (rename : Compatible G k) : Setoid X where
  r x y := ∃ g : G, k (g • x) = k y
  iseqv := by
    refine ⟨fun x => ⟨1, by rw [one_smul]⟩, ?_, ?_⟩
    · rintro x y ⟨g, e⟩
      exact ⟨g⁻¹, by simpa only [inv_smul_smul] using (rename g⁻¹ _ _ e).symm⟩
    · rintro x y z ⟨g,e⟩ ⟨h,f⟩
      exact ⟨h*g, by rw [mul_smul]; exact (rename h _ _ e).trans f⟩

theorem unambiguous (rename : Compatible G k) {x : X} {a : Y}
    (fixed : Fixed G k x a) {g h : G} (same : k (g • x) = k (h • x)) :
    g • a = h • a := by
  have eq : k ((h⁻¹*g) • x) = k x := by
    simpa only [mul_smul, inv_smul_smul] using rename h⁻¹ _ _ same
  have transport := congrArg (h • ·) (fixed _ eq)
  simpa only [mul_smul, smul_inv_smul] using transport

/-- Select on each orbit and transport. The selected value descends
to keys, even though no representative of an orbit need be invariant. -/
theorem glue (rename : Compatible G k) (carry : Covariant G R) (seed : X → Y)
    (legal : ∀ x y, k y = k x → R y (seed x)) (fixed : ∀ x, Fixed G k x (seed x)) :
    ∃ f : X → Y, (∀ x, R x (f x)) ∧ ∀ (g : G) x y, k (g • x) = k y → g • f x = f y := by
  let root (x : X) := (Quotient.mk (orbit rename) x).out
  have fromRoot (x : X) : ∃ g : G, k (g • root x) = k x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (orbit rename) x))
  choose move reaches using fromRoot
  refine ⟨fun x => move x • seed (root x), ?_, ?_⟩
  · intro x
    have same : k ((move x)⁻¹ • x) = k (root x) := by
      simpa only [inv_smul_smul] using (rename (move x)⁻¹ _ _ (reaches x)).symm
    simpa only [smul_inv_smul] using carry (move x) _ _ (legal (root x) _ same)
  · intro g x y same
    have together : root x = root y := congrArg Quotient.out
      (Quotient.sound (s := orbit rename) (a := x) (b := y) ⟨g,same⟩)
    rw [← mul_smul, together]
    refine unambiguous rename (fixed _) ?_
    rw [reaches y, ← same, mul_smul, ← together]
    exact rename g _ _ (reaches x)

variable {m : X → ℕ → Bool}

def key (G : Type*) [Group G] [MulAction G X] (m : X → ℕ → Bool)
    (n : ℕ) (x : X) (g : G) := depth n (m (g • x))

theorem key_compatible (n : ℕ) : Compatible G (key G m n) := by
  intro g x y h
  funext k
  simp only [key, ← mul_smul]
  exact congrFun h (k*g)

theorem key_agrees {n : ℕ} {x y : X} (h : key G m n x = key G m n y) :
    depth n (m x) = depth n (m y) := by
  simpa only [key, one_smul] using congrFun h 1

/-- Each finite family of translated views is controlled by one finite
prefix of the original report, even when the group itself is infinite. -/
def UniformViews (G : Type*) [Group G] [MulAction G X] (m : X → ℕ → Bool) :=
  ∀ n, ∃ k, ∀ x y, depth k (m x) = depth k (m y) → key G m n x = key G m n y

/-- Under uniformity the exact condition is a common *finite* scale
of local witnesses fixed by their observable stabilizers. This direction
needs no topology or compactness on the original worlds. -/
theorem finite_scale_iff [Nonempty Y] (views : UniformViews G m) (carry : Covariant G R) :
    (∃ d : DecisionTree Y, (∀ x, R x (d.run (m x))) ∧
        ∀ (g : G) x, g • d.run (m x) = d.run (m (g • x))) ↔
      ∃ n, ∀ x, ∃ a, Fixed G (key G m n) x a ∧
        ∀ y, key G m n y = key G m n x → R y a := by
  constructor
  · rintro ⟨d, pass, equiv⟩
    have same (x y) (h : key G m d.reach x = key G m d.reach y) :
        d.run (m x) = d.run (m y) :=
      d.run_eq_of_agree (depth_eq_depth_iff.mp (key_agrees h))
    exact ⟨_, fun x => ⟨d.run (m x), fun g h => (equiv g x).trans (same _ _ h),
      fun y h => (same _ _ h) ▸ pass y⟩⟩
  · rintro ⟨n, possible⟩
    choose a fixed valid using possible
    obtain ⟨f, good, action⟩ := glue (key_compatible n) carry a valid fixed
    obtain ⟨k, menu⟩ := views n
    have constant (x y : X) (e : depth k (m x) = depth k (m y)) : f x = f y := by
      simpa only [one_smul] using action 1 x y (by rw [one_smul]; exact menu x y e)
    obtain ⟨tree, table⟩ := Reports.of_menu constant
    refine ⟨tree, fun x => (table x).symm ▸ good x, ?_⟩
    intro g x
    rw [table, table]
    exact action g x _ rfl

variable [TopologicalSpace X] [CompactSpace X]
variable (act : ∀ g : G, Continuous fun x : X => g • x)
  (hm : Continuous m) (rename : Compatible G m)

include act hm rename in
theorem finite_key [Finite G] (n : ℕ) :
    ∃ k, ∀ x y, depth k (m x) = depth k (m y) → key G m n x = key G m n y := by
  let _ := Fintype.ofFinite G
  have continuous : Continuous (key G m n) :=
    continuous_pi fun g => (continuous_depth _).comp (hm.comp (act g))
  exact Reports.finite_menu hm continuous fun _ _ h => funext fun g =>
    congrArg (depth n) (rename g _ _ h)

include act hm in
theorem finite_stabilizer [Finite G] (d : DecisionTree Y)
    (fixed : ∀ x, Fixed G m x (d.run (m x))) :
    ∃ n, ∀ x, Fixed G (key G m n) x (d.run (m x)) := by
  let _ := Fintype.ofFinite G
  let law (g : G) (x : X) (i : ℕ) := decide (m (g • x) i = m x i)
  have hc (g : G) : Continuous (law g) := by
    refine continuous_pi fun i => ?_
    have atBit := (continuous_apply i).comp hm
    exact (continuous_of_discreteTopology (f := fun b : Bool × Bool => decide (b.1 = b.2))).comp
      ((atBit.comp (act g)).prodMk atBit)
  have agrees (g : G) (x : X) (eq : Presentations.Holds (law g) x) :
      g • d.run (m x) = d.run (m x) :=
    fixed x g (funext fun i => of_decide_eq_true (eq i))
  choose cut enough using fun g =>
    Presentations.finite_support (hc g) (d.open_test hm (fun a => g • a = a)) (agrees g)
  refine ⟨Finset.univ.sup cut, fun x g h => enough g x ?_⟩
  have le : cut g ≤ Finset.univ.sup cut := Finset.le_sup (Finset.mem_univ _)
  exact fun i lt => decide_eq_true
    (depth_eq_depth_iff.mp (key_agrees h) i (lt_of_lt_of_le lt le))

omit [CompactSpace X] in
include act hm in
theorem fixed_open [Finite G] (a : Y) : IsOpen {x | Fixed G m x a} := by
  classical
  have eq : {x | Fixed G m x a} = ⋂ g : G, {x | m (g • x) = m x → g • a = a} :=
    Set.ext fun x => by simp only [Set.mem_ofPred, Fixed, Set.mem_iInter]
  rw [eq]
  apply isOpen_iInter_of_finite
  intro g
  by_cases same : g • a = a
  · simp [same]
  · simp only [same, imp_false]
    exact (isClosed_eq (hm.comp (act g)) hm).isOpen_compl

include act hm rename in
theorem selection_iff [Finite G] [Nonempty Y]
    (carry : Covariant G R) (check : ∀ a, IsOpen {x | R x a}) :
    (∃ d : DecisionTree Y, (∀ x, R x (d.run (m x))) ∧
        ∀ (g : G) x, g • d.run (m x) = d.run (m (g • x))) ↔
      ∀ x, ∃ a, Fixed G m x a ∧ ∀ y, m y = m x → R y a := by
  constructor
  · rintro ⟨d, pass, moves⟩ x
    exact ⟨_, fun g h => (moves g x).trans (congrArg d.run h),
      fun y h => h ▸ pass y⟩
  · intro possible
    let P (x : X) (a : Y) := R x a ∧ Fixed G m x a
    have op (a : Y) : IsOpen {x | P x a} :=
      (check a).inter (fixed_open act hm a)
    obtain ⟨d, hd⟩ := (Reports.selection_open_iff hm op).mpr (by
      intro x
      obtain ⟨a, fixed, works⟩ := possible x
      refine ⟨a, fun y e => ⟨works y e, fun g he => fixed g ?_⟩⟩
      exact (rename g _ _ e).symm.trans (he.trans e))
    obtain ⟨n, same⟩ := finite_stabilizer act hm d (fun x => (hd x).2)
    let N := max n d.reach
    have fixed (x : X) : Fixed G (key G m N) x (d.run (m x)) := by
      intro g h
      exact same x g (funext fun k =>
        congrArg (truncate (show n ≤ N from le_max_left ..)) (congrFun h k))
    have valid (x y : X) (e : key G m N y = key G m N x) : R y (d.run (m x)) := by
      have agree := d.run_eq_of_agree (depth_eq_depth_iff.mp
        (show depth d.reach (m y) = depth d.reach (m x) from
          congrArg (truncate (show d.reach ≤ N from le_max_right ..)) (key_agrees e)))
      exact agree ▸ (hd y).1
    exact (finite_scale_iff (finite_key act hm rename) carry).mpr
      ⟨N, fun x => ⟨_, fixed x, valid x⟩⟩

namespace Flips

abbrev Bit := ZMod 2
abbrev Tape := ℕ → Bit
abbrev Changes := ℕ →₀ Bit
abbrev FlipGroup := Multiplicative Changes
abbrev Answer := Bit × Bit

noncomputable def parity : Changes →+ Bit :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id Bit

/-- All finite bit flips act on the stream. The answer reports its
initial bit and carries one extra label, changed by the sign of a flip. -/
local instance onTape : MulAction FlipGroup Tape where
  smul g x := fun i => g.toAdd i + x i
  one_smul _ := funext fun _ => zero_add _
  mul_smul _ _ _ := funext fun _ => add_assoc _ _ _

noncomputable local instance onAnswer : MulAction FlipGroup Answer where
  smul g a := (g.toAdd 0 + a.1, parity g.toAdd + a.2)
  one_smul a := by
    change ((0 : Changes) 0 + a.1, parity 0 + a.2) = a
    simp
  mul_smul g h a := by
    change ((g.toAdd + h.toAdd) 0 + a.1, parity (g.toAdd + h.toAdd) + a.2) = _
    rw [map_add, Finsupp.add_apply, add_assoc, add_assoc]
    rfl

def report (x : Tape) (i : ℕ) := decide (x i = 0)
def Accepts (x : Tape) (a : Answer) := a.1 = x 0

theorem distinguishes : Function.Injective report := by
  intro x y he
  funext i
  have two : ∀ a b : Bit, decide (a = 0) = decide (b = 0) → a = b := by decide
  exact two _ _ (congrFun he i)

theorem action_continuous (g : FlipGroup) : Continuous fun x : Tape => g • x :=
  continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun b : Bit => g.toAdd i + b)).comp (continuous_apply i)

theorem report_continuous : Continuous report :=
  continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun b : Bit => decide (b = 0))).comp (continuous_apply i)

theorem locally_possible (x : Tape) :
    ∃ a : Answer, Fixed FlipGroup report x a ∧ ∀ y, report y = report x → Accepts y a := by
  refine ⟨(x 0,0), fun g h => ?_, fun y e => congrFun (distinguishes e).symm 0⟩
  have unchanged := distinguishes h
  have e : g.toAdd = 0 := by
    ext i
    exact add_right_cancel ((congrFun unchanged i).trans (zero_add _).symm)
  change (g.toAdd 0 + _, parity g.toAdd + _) = _
  rw [e]
  simp

theorem admissible : Covariant FlipGroup Accepts := by
  intro g x a h
  exact congrArg (g.toAdd 0 + ·) h

theorem menus_open (a : Answer) : IsOpen {x | Accepts x a} :=
  (isOpen_discrete {b : Bit | a.1 = b}).preimage
    (show Continuous (fun x : Tape => x 0) from continuous_apply _)

theorem obstructed (d : DecisionTree Answer) :
    ¬ ∀ (g : FlipGroup) (x : Tape), g • d.run (report x) = d.run (report (g • x)) := by
  intro all
  let g : FlipGroup := Multiplicative.ofAdd (Finsupp.single d.reach 1)
  let x : Tape := fun _ => 0
  have invisible : d.run (report (g • x)) = d.run (report x) := by
    refine d.run_eq_of_agree fun i lt => ?_
    have he : (g • x) i = x i := by
      change Finsupp.single d.reach (1 : Bit) i + x i = x i
      rw [Finsupp.single_eq_of_ne lt.ne, zero_add]
    rw [report, report, he]
  have fixed := (all g x).trans invisible
  have odd : parity g.toAdd = 1 := by
    change parity (Finsupp.single d.reach 1) = _
    rw [parity, Finsupp.liftAddHom_apply_single]
    rfl
  have bad : parity g.toAdd + (d.run (report x)).2 = (d.run (report x)).2 :=
    congrArg Prod.snd fixed
  rw [odd] at bad
  exact (by decide : (1 : Bit) ≠ 0) (add_right_cancel (bad.trans (zero_add _).symm))

def family : DecisionTree (Set Answer) :=
  .query 0 (.answer {a | a.1 = 1}) (.answer {a | a.1 = 0})

theorem family_exact (x : Tape) :
    family.run (report x) = {a | Accepts x a} := by
  have two : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  have different : (1 : Bit) ≠ 0 := by decide
  rcases two (x 0) with h | h <;> simp [family, report, run, h, Accepts, different]

theorem family_transports (g : FlipGroup) (x : Tape) :
    (fun a => g • a) '' family.run (report x) = family.run (report (g • x)) := by
  rw [family_exact, family_exact]
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact admissible g x b hb
  · intro ha
    exact ⟨g⁻¹ • a, by simpa only [Set.mem_ofPred, inv_smul_smul] using admissible g⁻¹ _ _ ha,
      smul_inv_smul _ _⟩

theorem uniform : UniformViews FlipGroup report := by
  intro n
  refine ⟨n, fun x y h => funext fun g => depth_eq_depth_iff.mpr fun i hi => ?_⟩
  have two : ∀ a b : Bit, decide (a = 0) = decide (b = 0) → a = b := by decide
  have same := two (x i) (y i) (depth_eq_depth_iff.mp h i hi)
  have he : (g • x) i = (g • y) i := congrArg (g.toAdd i + ·) same
  rw [report, report, he]

theorem many_changes : Infinite FlipGroup := by
  let change (i : ℕ) : FlipGroup := Multiplicative.ofAdd (Finsupp.single i 1)
  apply Infinite.of_injective change
  intro i j eq
  by_contra diff
  have he := congrArg (fun g : FlipGroup => g.toAdd i) eq
  change Finsupp.single i (1 : Bit) i = Finsupp.single j (1 : Bit) i at he
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne diff] at he
  exact (by decide : (1 : Bit) ≠ 0) he

end Flips

namespace NamedPair

abbrev Names := Equiv.Perm Bool
abbrev Order := Bool × Bool

/-- Either orientation of the pair is legal. -/
def Allowed (_ : Bool) (a : Order) := a.1 ≠ a.2

def hidden (_ : Bool) (_ : ℕ) := false
def named (x : Bool) (_ : ℕ) := x

theorem covariant : Covariant Names Allowed := by
  intro g _ _ h
  exact g.injective.ne h

theorem common : ∀ x, ∃ a, ∀ y, hidden y = hidden x → Allowed y a :=
  fun _ => ⟨(false,true), fun _ _ => Bool.false_ne_true⟩

theorem anonymous (d : DecisionTree Order) :
    ¬ ∀ (g : Names) x, g • d.run (hidden x) = d.run (hidden (g • x)) := by
  intro h
  have wrong : Equiv.swap false true (d.run (hidden false)).1 =
      (d.run (hidden false)).1 := congrArg Prod.fst (h (Equiv.swap false true) false)
  cases eq : (d.run (hidden false)).1 <;> simp [eq] at wrong

def order : DecisionTree Order := query 0 (answer (false,true)) (answer (true,false))

theorem seeded :
    (∀ x, Allowed x (order.run (named x))) ∧
    ∀ (g : Names) x, g • order.run (named x) = order.run (named (g • x)) := by
  have read (x : Bool) : order.run (named x) = (x, !x) := by cases x <;> rfl
  constructor
  · intro x
    rw [read]
    change x ≠ !x
    simp
  · intro g x
    rw [read, read]
    refine Prod.ext rfl ?_
    change g (!x) = !(g x)
    have ne := g.injective.ne (show x ≠ !x by simp)
    cases e : g x <;> cases f : g (!x) <;> simp_all

end NamedPair

end Mettapedia.Logic.Metaphysics.Ultrainfinite.EquivariantReports
