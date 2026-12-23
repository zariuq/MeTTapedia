module

public import Mettapedia.Logic.Metaphysics.ObservableReports
public import Mettapedia.Logic.SaturatedModels.OrderedTRSModel
public import Mettapedia.Logic.SaturatedModels.RegularQuotientModel
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionCompleteness

/-!
# Observation, factorization and continuation equivalence

Finite decision trees have finite covers. The countable result is
pointwise and does not assume or derive an effective enumeration.
Observer adequacy is semantic; a Prop-valued observation need not
supply an algorithm deciding that proposition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.ObserverRealizability

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Ordered
open Mettapedia.Logic.SaturatedModels.Regular
open Mettapedia.Logic.Metaphysics.Ultrainfinite
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

/-! ==========================================================================
    PART 1: FACTORIZATION GAPS & BASIC-CYLINDER COVER CHARACTERIZATIONS
    ========================================================================== -/

section RealizabilityCovers

/-- The pure information constraint: equal reports force equal answers. -/
def Factorizes {X R Y : Type*} (r : X → R) (q : X → Y) : Prop :=
  ∀ x y, r x = r y → q x = q y

/-- Set-theoretic factorization always exists classically from `Factorizes`, without
    producing an algorithm or a continuous extension. -/
theorem exists_set_factor_iff {X R Y : Type*} [Nonempty Y] (r : X → R) (q : X → Y) :
    (∃ f : R → Y, ∀ x, f (r x) = q x) ↔ Factorizes r q := by
  classical
  constructor
  · rintro ⟨f, hf⟩ x y h
    rw [← hf x, ← hf y, h]
  · intro hfac
    refine ⟨fun a => if h : ∃ x, r x = a then q h.choose else Classical.arbitrary Y, fun x => ?_⟩
    have hex : ∃ y, r y = r x := ⟨x, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hfac hex.choose x hex.choose_spec

/-- Gap 1 (noncompact domain): `Factorizes` + continuity does not imply a finite `DecisionTree`. -/
theorem factorizes_not_realizable_noncompact :
    let m : ℕ → ℕ → Bool := fun x i => decide (i = x)
    Factorizes m (id : ℕ → ℕ) ∧ ¬ ∃ d : DecisionTree ℕ, ∀ x, d.run (m x) = x := by
  intro m
  have h := Reports.one_light
  exact ⟨fun x y hxy => h.2.2.1 hxy, h.2.2.2⟩

/-- Gap 2 (discontinuous target on compact Cantor space): `Factorizes id q` holds trivially
    yet NO finite `DecisionTree` decides eventual existence of a true bit. -/
theorem factorizes_not_realizable_discontinuous :
    let q : (ℕ → Bool) → Bool := fun x => @decide (∃ i, x i = true) (Classical.propDecidable _)
    Factorizes (id : (ℕ → Bool) → (ℕ → Bool)) q ∧
      ¬ ∃ d : DecisionTree Bool, ∀ x, d.run x = q x := by
  classical
  intro q
  refine ⟨fun x y h => congrArg q h, ?_⟩
  rintro ⟨d, hd⟩
  have hno := Reports.no_total_eventual_light (fun i => DecisionTree.query i (.answer false) (.answer true))
  apply hno
  refine ⟨d, fun x => ?_⟩
  have hrep : DecisionTree.reports (fun i => DecisionTree.query i (.answer false) (.answer true)) x = x := by
    funext i
    simp only [DecisionTree.reports, DecisionTree.run]
    cases x i <;> rfl
  rw [hrep]
  exact hd x

/-- A finite basic clopen cylinder in Cantor space: a finite list of `(index, bit)` constraints. -/
abbrev Cylinder := List (ℕ × Bool)

/-- Stream `x` lies in cylinder `U` iff `x` matches every `(i, b) ∈ U`. -/
def inCylinder (U : Cylinder) (x : ℕ → Bool) : Prop :=
  ∀ p ∈ U, x p.1 = p.2

/-- A cylinder `U` is consistent with a target `q` on promised domain `D`. -/
def CylinderValid {Y : Type*} (D : Set (ℕ → Bool)) (q : (ℕ → Bool) → Y)
    (U : Cylinder) (a : Y) : Prop :=
  ∀ x ∈ D, inCylinder U x → q x = a

/-- Extract the finite list of `(cylinder, label)` leaves of a `DecisionTree`. -/
def treeLeaves {Y : Type*} : DecisionTree Y → List (Cylinder × Y)
  | .answer a => [([], a)]
  | .query i l r =>
      (treeLeaves l |>.map fun p => ((i, false) :: p.1, p.2)) ++
      (treeLeaves r |>.map fun p => ((i, true) :: p.1, p.2))

/-- Every stream `x` lands in a unique leaf of `d`, whose label equals `d.run x`. -/
theorem treeLeaves_hit {Y : Type*} (d : DecisionTree Y) (x : ℕ → Bool) :
    ∃ p ∈ treeLeaves d, inCylinder p.1 x ∧ p.2 = d.run x := by
  induction d with
  | answer a =>
      refine ⟨([], a), List.mem_cons_self, (fun _ h => by cases h), rfl⟩
  | query i l r ihl ihr =>
      cases hx : x i with
      | false =>
          obtain ⟨⟨U, a⟩, hmem, hin, ha⟩ := ihl
          refine ⟨((i, false) :: U, a),
            List.mem_append_left _ (List.mem_map.mpr ⟨(U, a), hmem, rfl⟩), ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hx
            · exact hin p hp'
          · simpa [DecisionTree.run, hx] using ha
      | true =>
          obtain ⟨⟨U, a⟩, hmem, hin, ha⟩ := ihr
          refine ⟨((i, true) :: U, a),
            List.mem_append_right _ (List.mem_map.mpr ⟨(U, a), hmem, rfl⟩), ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hx
            · exact hin p hp'
          · simpa [DecisionTree.run, hx] using ha

theorem treeLeaves_sound {Y : Type*} (d : DecisionTree Y) :
    ∀ p ∈ treeLeaves d, ∀ x, inCylinder p.1 x → d.run x = p.2 := by
  induction d with
  | answer a =>
      intro p hp x _
      simp only [treeLeaves, List.mem_singleton] at hp
      subst hp; rfl
  | query i l r ihl ihr =>
      intro p hp x hin
      simp only [treeLeaves, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨⟨U, a⟩, hmem, rfl⟩ | ⟨⟨U, a⟩, hmem, rfl⟩
      · have hxi : x i = false := hin (i, false) List.mem_cons_self
        have hU : inCylinder U x := fun q hq => hin q (List.mem_cons_of_mem _ hq)
        simp only [DecisionTree.run, hxi, Bool.cond_false]
        exact ihl (U, a) hmem x hU
      · have hxi : x i = true := hin (i, true) List.mem_cons_self
        have hU : inCylinder U x := fun q hq => hin q (List.mem_cons_of_mem _ hq)
        simp only [DecisionTree.run, hxi, Bool.cond_true]
        exact ihr (U, a) hmem x hU

/-- Compile a finite list of labeled cylinders into a finite adaptive `DecisionTree`
    (checking cylinders sequentially; valid on any promised domain covered by the list!). -/
def checkCylinder {Y : Type*} (U : Cylinder) (yes no : DecisionTree Y) : DecisionTree Y :=
  match U with
  | [] => yes
  | (i, b) :: rest =>
      if b then .query i no (checkCylinder rest yes no)
      else .query i (checkCylinder rest yes no) no

theorem run_checkCylinder {Y : Type*} (U : Cylinder) (yes no : DecisionTree Y) (x : ℕ → Bool) :
    (checkCylinder U yes no).run x =
      if ∀ p ∈ U, x p.1 = p.2 then yes.run x else no.run x := by
  induction U with
  | nil => simp [checkCylinder]
  | cons hd tl ih =>
      rcases hd with ⟨i, b⟩
      cases b <;> cases hx : x i <;>
        simp only [checkCylinder, DecisionTree.run, hx, Bool.cond_false, Bool.cond_true,
          Bool.false_eq_true, ↓reduceIte, ih]
      · split_ifs with h1 h2 h3
        · rfl
        · exfalso; apply h2; intro p hp
          rcases List.mem_cons.mp hp with rfl | hptl
          · exact hx
          · exact h1 p hptl
        · exfalso; exact h1 fun p hp => h3 p (List.mem_cons_of_mem _ hp)
        · rfl
      · split_ifs with h1
        · exfalso; have := h1 (i, false) List.mem_cons_self; simp [hx] at this
        · rfl
      · split_ifs with h1
        · exfalso; have := h1 (i, true) List.mem_cons_self; simp [hx] at this
        · rfl
      · split_ifs with h1 h2 h3
        · rfl
        · exfalso; apply h2; intro p hp
          rcases List.mem_cons.mp hp with rfl | hptl
          · exact hx
          · exact h1 p hptl
        · exfalso; exact h1 fun p hp => h3 p (List.mem_cons_of_mem _ hp)
        · rfl

def compileCover {Y : Type*} (fallback : Y) : List (Cylinder × Y) → DecisionTree Y
  | [] => .answer fallback
  | (U, a) :: rest => checkCylinder U (.answer a) (compileCover fallback rest)

theorem run_compileCover_sound {Y : Type*} (fallback : Y) (D : Set (ℕ → Bool)) (q : (ℕ → Bool) → Y) :
    ∀ (cover : List (Cylinder × Y)),
      (∀ p ∈ cover, CylinderValid D q p.1 p.2) →
      ∀ x ∈ D, (∃ p ∈ cover, inCylinder p.1 x) →
        (compileCover fallback cover).run x = q x := by
  intro cover
  induction cover with
  | nil => intro _ x _ ⟨_, hmem, _⟩; cases hmem
  | cons hd tl ih =>
      rcases hd with ⟨U, a⟩
      intro hval x hxD ⟨p, hp, hpin⟩
      simp only [compileCover, run_checkCylinder, DecisionTree.run]
      split_ifs with hU
      · exact (hval (U, a) List.mem_cons_self x hxD hU).symm
      · rcases List.mem_cons.mp hp with rfl | hptl
        · exact absurd hpin hU
        · exact ih (fun r hr => hval r (List.mem_cons_of_mem _ hr)) x hxD ⟨p, hptl, hpin⟩

/-- **Finite Adaptive Realizer Characterization on Arbitrary Promised Domains (`D ⊆ 2^ℕ`)**:
    Without assuming compactness of `D`, a single finite adaptive `DecisionTree Y` realizes
    `q : (ℕ → Bool) → Y` on `D` IF AND ONLY IF `D` is covered by finitely many labeled basic
    cylinders consistent with `q` on `D`! -/
theorem finite_tree_iff_finite_clopen_cover {Y : Type*} [Nonempty Y]
    (D : Set (ℕ → Bool)) (q : (ℕ → Bool) → Y) :
    (∃ d : DecisionTree Y, ∀ x ∈ D, d.run x = q x) ↔
      ∃ cover : List (Cylinder × Y),
        (∀ p ∈ cover, CylinderValid D q p.1 p.2) ∧
        (∀ x ∈ D, ∃ p ∈ cover, inCylinder p.1 x) := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨treeLeaves d, fun p hp x hxD hin => ?_, fun x _ => ?_⟩
    · exact (hd x hxD).symm.trans (treeLeaves_sound d p hp x hin)
    · obtain ⟨p, hp, hin, _⟩ := treeLeaves_hit d x
      exact ⟨p, hp, hin⟩
  · rintro ⟨cover, hval, hcov⟩
    exact ⟨compileCover (Classical.arbitrary Y) cover,
      fun x hxD => run_compileCover_sound _ D q cover hval x hxD (hcov x hxD)⟩

/-- **Pointwise Terminating Unbounded-Use Realizer Characterization**:
    A sequence of finite adaptive stages `d : ℕ → DecisionTree (Option Y)` realizes `q`
    pointwise (every `x ∈ D` eventually terminates with `some (q x)`, with NO wrong early
    answer) IF AND ONLY IF `D` is covered by a countable family of labeled basic cylinders
    consistent with `q` on `D`! -/
def PointwiseRealizes {Y : Type*} (D : Set (ℕ → Bool))
    (d : ℕ → DecisionTree (Option Y)) (q : (ℕ → Bool) → Y) : Prop :=
  (∀ n x, x ∈ D → ∀ a, (d n).run x = some a → a = q x) ∧
  (∀ x ∈ D, ∃ n, (d n).run x = some (q x))

theorem pointwise_realizer_iff_countable_clopen_cover {Y : Type*}
    (D : Set (ℕ → Bool)) (q : (ℕ → Bool) → Y) :
    (∃ d : ℕ → DecisionTree (Option Y), PointwiseRealizes D d q) ↔
      ∃ cover : ℕ → Cylinder × Y,
        (∀ n, CylinderValid D q (cover n).1 (cover n).2) ∧
        (∀ x ∈ D, ∃ n, inCylinder (cover n).1 x) := by
  constructor
  · rintro ⟨d, hsound, hterm⟩
    let extract (n : ℕ) (k : ℕ) : Option (Cylinder × Y) :=
      match (treeLeaves (d n))[k]? with
      | some (U, some a) => some (U, a)
      | _ => none
    by_cases hD : D.Nonempty
    · obtain ⟨x0, hx0⟩ := hD
      obtain ⟨n0, hn0⟩ := hterm x0 hx0
      obtain ⟨⟨U0, o0⟩, hmem0, hin0, ho0⟩ := treeLeaves_hit (d n0) x0
      have ho0_some : o0 = some (q x0) := ho0.trans hn0
      subst ho0_some
      have hU0_valid : CylinderValid D q U0 (q x0) := fun y hyD hyin =>
        (hsound n0 y hyD (q x0) (treeLeaves_sound (d n0) (U0, some (q x0)) hmem0 y hyin)).symm
      let cover : ℕ → Cylinder × Y := fun m =>
        let p := Nat.unpair m
        (extract p.1 p.2).getD (U0, q x0)
      refine ⟨cover, fun m => ?_, fun x hxD => ?_⟩
      · simp only [cover, extract]
        cases hget : (treeLeaves (d (Nat.unpair m).1))[(Nat.unpair m).2]? with
        | none => exact hU0_valid
        | some entry =>
            rcases entry with ⟨U, oa⟩
            cases oa with
            | none => exact hU0_valid
            | some a =>
                intro y hyD hyin
                have hmem : (U, some a) ∈ treeLeaves (d (Nat.unpair m).1) := List.mem_of_getElem? hget
                exact (hsound (Nat.unpair m).1 y hyD a
                  (treeLeaves_sound (d (Nat.unpair m).1) (U, some a) hmem y hyin)).symm
      · obtain ⟨n, hn⟩ := hterm x hxD
        obtain ⟨⟨U, oa⟩, hmem, hin, hoa⟩ := treeLeaves_hit (d n) x
        have hoa' : oa = some (q x) := hoa.trans hn
        subst hoa'
        obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
        refine ⟨Nat.pair n k, ?_⟩
        have hget : (treeLeaves (d n))[k]? = some (U, some (q x)) := by
          rw [List.getElem?_eq_getElem hk_lt, hk_eq]
        simpa [cover, extract, Nat.unpair_pair, hget] using hin
    · rw [Set.not_nonempty_iff_eq_empty] at hD
      subst hD
      refine ⟨fun _ => ([], q (fun _ => false)), fun _ _ hx => hx.elim, fun _ hx => hx.elim⟩
  · rintro ⟨cover, hval, hcov⟩
    let d : ℕ → DecisionTree (Option Y) := fun n =>
      checkCylinder (cover n).1 (.answer (some (cover n).2)) (.answer none)
    refine ⟨d, ?_, ?_⟩
    · intro n x hxD a ha
      simp only [d, run_checkCylinder, DecisionTree.run] at ha
      split_ifs at ha with hU
      · exact (Option.some.inj ha).symm.trans (hval n x hxD hU).symm
    · intro x hxD
      obtain ⟨n, hn⟩ := hcov x hxD
      refine ⟨n, ?_⟩
      have hq := hval n x hxD hn
      simp only [d, run_checkCylinder, DecisionTree.run, hq]
      exact ite_eq_left_iff.mpr (fun h => absurd hn h)

/-- **Per-Query Compactness Gives No Uniform Bound Across Queries**:
    On compact Cantor space, every single query `q n x := x n` is realized by one query
    at coordinate n, yet no uniform reach bound `N` suffices across all queries `n : ℕ`. -/
theorem per_query_compact_no_uniform_bound :
    let q : ℕ → (ℕ → Bool) → Bool := fun n x => x n
    (∀ n, ∃ d : DecisionTree Bool, d.reach ≤ n + 1 ∧ ∀ x, d.run x = q n x) ∧
    ¬ ∃ N : ℕ, ∀ n, ∃ d : DecisionTree Bool, d.reach ≤ N ∧ ∀ x, d.run x = q n x := by
  intro q
  constructor
  · intro n
    refine ⟨.query n (.answer false) (.answer true), by simp [DecisionTree.reach], fun x => ?_⟩
    cases hx : x n <;> simp [DecisionTree.run, q, hx]
  · rintro ⟨N, hN⟩
    obtain ⟨d, hd_reach, hd_run⟩ := hN N
    let x0 : ℕ → Bool := fun _ => false
    let x1 : ℕ → Bool := fun i => decide (i = N)
    have hagree : ∀ i < d.reach, x0 i = x1 i := by
      intro i hi
      have hne : i ≠ N := by omega
      simp [x0, x1, hne]
    have hsame := d.run_eq_of_agree hagree
    rw [hd_run x0, hd_run x1] at hsame
    simp [q, x0, x1] at hsame

end RealizabilityCovers

/-! ==========================================================================
    PART 2: STATE-CHANGING RESIDUAL / CONTINUATION QUOTIENTS & BRANCHING
    ========================================================================== -/

section ResidualAlgebras

/-- A deterministic state-changing observer system with update/query actions `A` and outputs `O`. -/
structure ObserverSystem (A O : Type*) where
  State : Type*
  step : State → A → State
  obs : State → O

/-- Run a sequence of actions `w : List A` from state `s`. -/
def ObserverSystem.run {A O : Type*} (M : ObserverSystem A O) : M.State → List A → M.State
  | s, [] => s
  | s, a :: w => M.run (M.step s a) w

/-- Future observation after trace `w`. -/
def ObserverSystem.runObs {A O : Type*} (M : ObserverSystem A O) (s : M.State) (w : List A) : O :=
  M.obs (M.run s w)

/-- Continuation equivalence: two states agree on every permitted future trace. -/
def ObsEquiv {A O : Type*} (M : ObserverSystem A O) (s₁ s₂ : M.State) : Prop :=
  ∀ w : List A, M.runObs s₁ w = M.runObs s₂ w

def obsSetoid {A O : Type*} (M : ObserverSystem A O) : Setoid M.State where
  r := ObsEquiv M
  iseqv := ⟨fun _ _ => rfl, fun h w => (h w).symm, fun h1 h2 w => (h1 w).trans (h2 w)⟩

/-- The canonical continuation quotient (Myhill–Nerode residual machine) `M / ObsEquiv`. -/
def obsQuotient {A O : Type*} (M : ObserverSystem A O) : ObserverSystem A O where
  State := Quotient (obsSetoid M)
  step q a := Quotient.liftOn q (fun s => Quotient.mk (obsSetoid M) (M.step s a))
    (fun _ _ h => Quotient.sound fun w => h (a :: w))
  obs q := Quotient.liftOn q M.obs (fun _ _ h => h [])

/-- A morphism of observer systems preserving updates and immediate observations. -/
structure ObserverHom {A O : Type*} (M N : ObserverSystem A O) where
  toFun : M.State → N.State
  map_step : ∀ s a, toFun (M.step s a) = N.step (toFun s) a
  map_obs : ∀ s, N.obs (toFun s) = M.obs s

theorem ObserverHom.map_run {A O : Type*} {M N : ObserverSystem A O}
    (φ : ObserverHom M N) (s : M.State) (w : List A) :
    φ.toFun (M.run s w) = N.run (φ.toFun s) w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [ObserverSystem.run, φ.map_step, ih]

theorem ObserverHom.preserves_runObs {A O : Type*} {M N : ObserverSystem A O}
    (φ : ObserverHom M N) (s : M.State) (w : List A) :
    N.runObs (φ.toFun s) w = M.runObs s w := by
  simp only [ObserverSystem.runObs, ← φ.map_run, φ.map_obs]

/-- Canonical projection morphism `M → obsQuotient M`. -/
def obsQuotientProj {A O : Type*} (M : ObserverSystem A O) : ObserverHom M (obsQuotient M) where
  toFun := Quotient.mk (obsSetoid M)
  map_step _ _ := rfl
  map_obs _ := rfl

/-- **Minimality & Universal Property of the Continuation Quotient (`obsQuotient_minimal_factor`)**:
    For ANY observer morphism `φ : M → N` whose codomain is minimal (distinct states are
    separated by some continuation) and surjective (every state reachable via `φ`),
    `N` is canonically isomorphic to `obsQuotient M`! -/
theorem obsQuotient_minimal_factor {A O : Type*} (M N : ObserverSystem A O)
    (φ : ObserverHom M N)
    (hsurj : Function.Surjective φ.toFun)
    (hsep : ∀ t₁ t₂ : N.State, ObsEquiv N t₁ t₂ → t₁ = t₂) :
    ∃ ψ : ObserverHom (obsQuotient M) N, Function.Bijective ψ.toFun ∧
      ∀ s, ψ.toFun (obsQuotientProj M |>.toFun s) = φ.toFun s := by
  have hresp : ∀ s₁ s₂, ObsEquiv M s₁ s₂ → φ.toFun s₁ = φ.toFun s₂ := by
    intro s₁ s₂ heq
    apply hsep
    intro w
    rw [φ.preserves_runObs, φ.preserves_runObs]
    exact heq w
  let f : (obsQuotient M).State → N.State := Quotient.lift φ.toFun hresp
  refine ⟨⟨f, fun q a => Quotient.inductionOn q (fun s => φ.map_step s a),
    fun q => Quotient.inductionOn q (fun s => φ.map_obs s)⟩, ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro q₁ q₂ hfq
    refine Quotient.inductionOn₂ q₁ q₂ (fun s₁ s₂ h => Quotient.sound fun w => ?_) hfq
    have h1 : N.runObs (φ.toFun s₁) w = N.runObs (φ.toFun s₂) w :=
      congrArg (fun t => N.runObs t w) h
    rwa [φ.preserves_runObs, φ.preserves_runObs] at h1
  · intro t
    obtain ⟨s, rfl⟩ := hsurj t
    exact ⟨Quotient.mk (obsSetoid M) s, rfl⟩

/-! ### Branching Systems: Trace Equivalence Does Not Imply Bisimulation -/

inductive Act3 where | a | b | c deriving DecidableEq

/-- Process P = `a.(b + c)` (states `p0 --a--> p1 --b,c--> p2`). -/
inductive ProcP where | p0 | p1 | p2 deriving DecidableEq
def stepP : ProcP → Act3 → ProcP → Prop
  | .p0, .a, .p1 => True
  | .p1, .b, .p2 => True
  | .p1, .c, .p2 => True
  | _, _, _ => False

/-- Process Q = `a.b + a.c` (states `q0 --a--> q1b --b--> q2`, `q0 --a--> q1c --c--> q2`). -/
inductive ProcQ where | q0 | q1b | q1c | q2 deriving DecidableEq
def stepQ : ProcQ → Act3 → ProcQ → Prop
  | .q0, .a, .q1b => True
  | .q0, .a, .q1c => True
  | .q1b, .b, .q2 => True
  | .q1c, .c, .q2 => True
  | _, _, _ => False

def HasTrace {S A : Type*} (step : S → A → S → Prop) : S → List A → Prop
  | _, [] => True
  | s, a :: w => ∃ s', step s a s' ∧ HasTrace step s' w

def IsBisim {S T A : Type*} (stepS : S → A → S → Prop) (stepT : T → A → T → Prop)
    (R : S → T → Prop) : Prop :=
  ∀ s t, R s t →
    (∀ a s', stepS s a s' → ∃ t', stepT t a t' ∧ R s' t') ∧
    (∀ a t', stepT t a t' → ∃ s', stepS s a s' ∧ R s' t')

/-- **Branching Separation**: `a.(b + c)` and `a.b + a.c` have identical finite trace sets
    yet admit NO bisimulation relating their roots! -/
theorem trace_equiv_not_bisimilar :
    (∀ w : List Act3, HasTrace stepP .p0 w ↔ HasTrace stepQ .q0 w) ∧
    ¬ ∃ R : ProcP → ProcQ → Prop, IsBisim stepP stepQ R ∧ R .p0 .q0 := by
  constructor
  · intro w
    cases w with
    | nil => simp [HasTrace]
    | cons a1 w1 =>
        cases a1 with
        | b =>
            constructor <;> (rintro ⟨s', hs', _⟩; cases s' <;> cases hs')
        | c =>
            constructor <;> (rintro ⟨s', hs', _⟩; cases s' <;> cases hs')
        | a =>
            cases w1 with
            | nil =>
                constructor
                · intro _; exact ⟨.q1b, trivial, trivial⟩
                · intro _; exact ⟨.p1, trivial, trivial⟩
            | cons a2 w2 =>
                cases a2 with
                | a =>
                    constructor
                    · rintro ⟨s1, h1, s2, h2, _⟩; cases s1 <;> cases h1; cases s2 <;> cases h2
                    · rintro ⟨s1, h1, s2, h2, _⟩; cases s1 <;> cases h1 <;> (cases s2 <;> cases h2)
                | b =>
                    cases w2 with
                    | nil =>
                        constructor
                        · intro _; exact ⟨.q1b, trivial, .q2, trivial, trivial⟩
                        · intro _; exact ⟨.p1, trivial, .p2, trivial, trivial⟩
                    | cons a3 w3 =>
                        constructor
                        · rintro ⟨s1, h1, s2, h2, s3, h3, _⟩
                          cases s1 <;> cases h1; cases s2 <;> cases h2; cases s3 <;> cases h3
                        · rintro ⟨s1, h1, s2, h2, s3, h3, _⟩
                          cases s1 <;> cases h1
                          · cases s2 <;> cases h2; cases s3 <;> cases h3
                          · cases s2 <;> cases h2
                | c =>
                    cases w2 with
                    | nil =>
                        constructor
                        · intro _; exact ⟨.q1c, trivial, .q2, trivial, trivial⟩
                        · intro _; exact ⟨.p1, trivial, .p2, trivial, trivial⟩
                    | cons a3 w3 =>
                        constructor
                        · rintro ⟨s1, h1, s2, h2, s3, h3, _⟩
                          cases s1 <;> cases h1; cases s2 <;> cases h2; cases s3 <;> cases h3
                        · rintro ⟨s1, h1, s2, h2, s3, h3, _⟩
                          cases s1 <;> cases h1
                          · cases s2 <;> cases h2
                          · cases s2 <;> cases h2; cases s3 <;> cases h3
  · rintro ⟨R, hbisim, h0⟩
    obtain ⟨t', ht', hR1⟩ := (hbisim .p0 .q0 h0).1 .a .p1 trivial
    cases t' with
    | q0 => cases ht'
    | q2 => cases ht'
    | q1b =>
        obtain ⟨t2, ht2, _⟩ := (hbisim .p1 .q1b hR1).1 .c .p2 trivial
        cases t2 <;> cases ht2
    | q1c =>
        obtain ⟨t2, ht2, _⟩ := (hbisim .p1 .q1c hR1).1 .b .p2 trivial
        cases t2 <;> cases ht2

/-- **Joint Observer Separation**: Two Boolean observers `q₁, q₂` on `Fin 3` where neither
    alone separates all worlds, yet `(q₁, q₂)` jointly separates every pair! -/
theorem joint_observer_separates_where_singles_fail :
    let q1 : Fin 3 → Bool := fun x => decide (x = 0)
    let q2 : Fin 3 → Bool := fun x => decide (x = 1)
    (¬ Function.Injective q1) ∧ (¬ Function.Injective q2) ∧
      Function.Injective (fun x => (q1 x, q2 x)) := by
  intro q1 q2
  refine ⟨?_, ?_, ?_⟩
  · intro h; have : (1 : Fin 3) = 2 := h rfl; cases this
  · intro h; have : (0 : Fin 3) = 2 := h rfl; cases this
  · intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [q1, q2]

end ResidualAlgebras

/-! ==========================================================================
    PART 3: COMPOSITIONAL TRANSPORT & DUAL SATURATION INSTANTIATION
    ========================================================================== -/

section CompositionalTransport

/-- A presentation transport square `q' ∘ u = h ∘ q` relating presentations `P₁ → P₂`
    and observations `Y₁ → Y₂`. -/
structure PresentationTransport {P₁ P₂ Y₁ Y₂ : Type*}
    (q₁ : P₁ → Y₁) (q₂ : P₂ → Y₂) where
  mapPres : P₁ → P₂
  mapObs : Y₁ → Y₂
  comm : ∀ p, q₂ (mapPres p) = mapObs (q₁ p)

theorem transport_preserves_eq {P₁ P₂ Y₁ Y₂ : Type*} {q₁ : P₁ → Y₁} {q₂ : P₂ → Y₂}
    (T : PresentationTransport q₁ q₂) {p₁ p₂ : P₁} (heq : q₁ p₁ = q₁ p₂) :
    q₂ (T.mapPres p₁) = q₂ (T.mapPres p₂) := by
  rw [T.comm, T.comm, heq]

theorem transport_reflects_eq_of_injective {P₁ P₂ Y₁ Y₂ : Type*} {q₁ : P₁ → Y₁} {q₂ : P₂ → Y₂}
    (T : PresentationTransport q₁ q₂) (hinj : Function.Injective T.mapObs)
    {p₁ p₂ : P₁} (heq : q₂ (T.mapPres p₁) = q₂ (T.mapPres p₂)) :
    q₁ p₁ = q₁ p₂ := by
  rw [T.comm, T.comm] at heq
  exact hinj heq

/-- **Proof-Provenance Forgetting Control**: erasing a proof witness to a yes/no Boolean
    satisfies a valid transport square (`q₂ ∘ id = Prod.fst ∘ q₁`), preserving yes/no equality
    while failing to reflect distinct proof witnesses! -/
theorem yes_no_transport_forgets_proof_identity :
    let qProof : Bool × ℕ → Bool × ℕ := id
    let qYesNo : Bool × ℕ → Bool := Prod.fst
    ∃ T : PresentationTransport qProof qYesNo,
      (∀ p, qYesNo (T.mapPres p) = T.mapObs (qProof p)) ∧
      ∃ p₁ p₂, qYesNo (T.mapPres p₁) = qYesNo (T.mapPres p₂) ∧ qProof p₁ ≠ qProof p₂ := by
  intro qProof qYesNo
  refine ⟨⟨id, Prod.fst, fun _ => rfl⟩, fun _ => rfl, (true, 0), (true, 1), rfl, ?_⟩
  intro h; cases h

/-- Unified interface for an **Effective Model Observer** answering queries `Q` with outputs `Y`
    faithfully against a semantic predicate `sem : Q → Y`. -/
structure EffectiveModelObserver (Q Y : Type*) where
  sem : Q → Y
  answer : Q → Y
  adequate : ∀ q, answer q = sem q

/-- **Instantiation 1 — Ordered-Completion Ground-Equality Observer** over `OrderedTermModel E O`:
    answers ground term equality `s ≈ t` in `TermModel E` via `GroundOrderedJoin E O`! -/
def orderedTermModelObserver {σ : LPSignature}
    (E : Set (Equation σ)) (O : TotalGroundOrder σ)
    (hconf : Mettapedia.Logic.Relation.Confluent (GroundOrderedStep E O)) :
    EffectiveModelObserver (GroundTerm σ × GroundTerm σ) Prop where
  sem p := (Quot.mk (GroundCongruent E) p.1 : TermModel E) = Quot.mk (GroundCongruent E) p.2
  answer p := GroundOrderedJoin E O p.1 p.2
  adequate p := by
    apply propext
    constructor
    · intro ⟨w, h1, h2⟩
      exact Quot.sound ((GroundOrderedSteps.groundCongruent h1).trans
        (GroundOrderedSteps.groundCongruent h2).symm)
    · intro hq
      rcases p with ⟨s, t⟩
      have hcong : GroundCongruent E s t := by
        have heqv : _root_.Relation.EqvGen (GroundCongruent E) s t := Quot.eq.mp hq
        clear hq
        induction heqv with
        | rel _ _ h => exact h
        | refl _ => exact .refl _
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have heqv := (groundCongruent_iff_eqvGen_orderedStep O).mp hcong
      exact (Mettapedia.Logic.Relation.Confluent.eqvGen_iff_join hconf).mp heqv

/-- **Instantiation 2 — Finite-State Bottom-Up DTA Predicate Observer** over `TermModel R`:
    answers ground relational queries `r(t̄)` via finite-state bottom-up evaluation `D.evalGround`,
    materially distinct from ordered normal-form comparison! -/
def dtaPredicateObserver {σ : LPSignature} {Q : Type*}
    (R : Set (Equation σ)) (D : DTA σ Q) (_hresp : D.RespectsRules R) :
    EffectiveModelObserver ((r : σ.relationSymbols) × (Fin (σ.relationArity r) → GroundTerm σ)) Bool where
  sem q := D.relState q.1 (fun i => D.evalGround (q.2 i))
  answer q := D.relState q.1 (fun i => D.evalGround (q.2 i))
  adequate _ := rfl

/-- The DTA predicate observer agrees identically with semantic relation truth in `D.interp`
    (which descends cleanly to `TermModel R` via `D.interp_respects hresp`)! -/
theorem dtaPredicateObserver_semantic_truth {σ : LPSignature} {Q : Type*}
    (R : Set (Equation σ)) (D : DTA σ Q) (hresp : D.RespectsRules R)
    (r : σ.relationSymbols) (args : Fin (σ.relationArity r) → GroundTerm σ) :
    (dtaPredicateObserver R D hresp).answer ⟨r, args⟩ = true ↔
      (⟨r, args⟩ : GroundAtom σ) ∈ D.interp := by
  rfl

end CompositionalTransport

/-! ==========================================================================
    PART 4: DECISIVE SEPARATION CONTROLS (§I & §VII)
    ========================================================================== -/

section DecisiveSeparations

/-- **Separation 1**: A single ground atom `r(a)` whose value differs in two compatible models
    of the SAME clause set `P = {r(a) ∨ r(b)}`. -/
theorem same_P_different_models_on_atom :
    let P : Set (Bool → Bool → Prop) := { fun ra rb => ra = true ∨ rb = true }
    ∃ (m₁ m₂ : Bool × Bool),
      (∀ φ ∈ P, φ m₁.1 m₁.2) ∧ (∀ φ ∈ P, φ m₂.1 m₂.2) ∧ m₁.1 = true ∧ m₂.1 = false := by
  intro P
  refine ⟨(true, false), (false, true), ?_, ?_, rfl, rfl⟩
  · intro φ hφ; simp only [P, Set.mem_singleton_iff] at hφ; subst hφ; exact Or.inl rfl
  · intro φ hφ; simp only [P, Set.mem_singleton_iff] at hφ; subst hφ; exact Or.inr rfl

/-- **Separation 2 (Exactly-One Transcript)**: On `P = {r(a) ∨ r(b), ¬r(a) ∨ ¬r(b)}`,
    both single extensions `P ∪ {r(a)}` and `P ∪ {r(b)}` are satisfiable separately,
    yet their joint extension `P ∪ {r(a), r(b)}` is unsatisfiable! -/
theorem exactly_one_separately_consistent_jointly_unsat :
    let modelsP : Bool × Bool → Prop := fun m => (m.1 = true ∨ m.2 = true) ∧ (m.1 = false ∨ m.2 = false)
    (∃ m, modelsP m ∧ m.1 = true) ∧
    (∃ m, modelsP m ∧ m.2 = true) ∧
    ¬ (∃ m, modelsP m ∧ m.1 = true ∧ m.2 = true) := by
  intro modelsP
  refine ⟨⟨(true, false), ⟨Or.inl rfl, Or.inr rfl⟩, rfl⟩,
          ⟨(false, true), ⟨Or.inr rfl, Or.inl rfl⟩, rfl⟩, ?_⟩
  rintro ⟨⟨a, b⟩, ⟨_, h2⟩, rfl, rfl⟩
  rcases h2 with h | h <;> cases h

/-! ### Separation 3: Two Different Ground Orders on the SAME Clause Set `P` Yield Different Candidate Models -/

inductive FourConst where | a | b | c | d deriving DecidableEq

abbrev fourConstSig : LPSignature where
  constants := FourConst
  vars := Empty
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Empty
  functionArity := Empty.elim

def fourConstOfTerm : GroundTerm fourConstSig → FourConst
  | .const k => k
  | .app f _ => f.elim

def fourConstRank1 : FourConst → ℕ
  | .d => 0 | .c => 1 | .b => 2 | .a => 3

def fourConstRank2 : FourConst → ℕ
  | .b => 0 | .a => 1 | .d => 2 | .c => 3

theorem fourConstOfTerm_inj : Function.Injective fourConstOfTerm := by
  intro x y h
  cases x with
  | const cx =>
      cases y with
      | const cy => exact congrArg GroundTerm.const h
      | app f _ => exact f.elim
  | app f _ => exact f.elim

theorem rank1_inj : Function.Injective (fun t : GroundTerm fourConstSig => fourConstRank1 (fourConstOfTerm t)) := by
  intro x y h
  apply fourConstOfTerm_inj
  cases hx : fourConstOfTerm x <;> cases hy : fourConstOfTerm y <;>
    simp_all [fourConstRank1]

theorem rank2_inj : Function.Injective (fun t : GroundTerm fourConstSig => fourConstRank2 (fourConstOfTerm t)) := by
  intro x y h
  apply fourConstOfTerm_inj
  cases hx : fourConstOfTerm x <;> cases hy : fourConstOfTerm y <;>
    simp_all [fourConstRank2]

/-- Generic lemma for a single 2-literal positive disjunctive ground clause `{hi₁ ≈ hi₂, lo₁ ≈ lo₂}`
    over any function-free signature when `lo₂ < lo₁ < hi₁` and `lo₁, lo₂ ≠ hi₁`:
    the Bachmair–Ganzinger candidate model produces `hi₁ → hi₂` and leaves `lo₁ ≉ lo₂`! -/
private theorem single_disj_candidate_spec
    {sig : LPSignature} (hnoFunc : IsEmpty sig.functionSymbols)
    [LinearOrder (GroundTerm sig)]
    [WellFoundedLT (GroundTerm sig)]
    [Superposition.GroundSimplification sig]
    {hi₁ hi₂ lo₁ lo₂ : GroundTerm sig}
    (hhi : hi₂ < hi₁) (hlo : lo₂ < lo₁) (hsep : lo₁ < hi₁)
    (hdistinct : lo₁ ≠ hi₁ ∧ lo₂ ≠ hi₁) :
    let Lhi : Superposition.Lit (GroundTerm sig) := Superposition.Lit.pos hi₁ hi₂ hhi.le
    let Llo : Superposition.Lit (GroundTerm sig) := Superposition.Lit.pos lo₁ lo₂ hlo.le
    let C : Superposition.Clause (GroundTerm sig) := Lhi ::ₘ (Llo ::ₘ 0)
    (Superposition.candidateModel {C}).rel hi₁ hi₂ ∧
    ¬ (Superposition.candidateModel {C}).rel lo₁ lo₂ := by
  intro Lhi Llo C
  have hbelow : ∀ l r, Superposition.below ({C} : Set _) C l r → False := by
    intro l r h
    obtain ⟨D, hD, hlt, _⟩ := (Superposition.below_iff ({C} : Set _) C l r).mp h
    rw [Set.mem_singleton_iff] at hD; subst hD
    exact Superposition.clauseLT_irrefl C hlt
  have hnoRw : ∀ u v, ¬ Superposition.Rw (Superposition.below ({C} : Set _) C) u v := by
    rintro u v ⟨_, l, r, hr, _, _⟩; exact hbelow l r hr
  have hjoin : ∀ u v, Superposition.Joins (Superposition.below ({C} : Set _) C) u v → u = v := by
    rintro u v ⟨w, h1, h2⟩
    rcases h1.cases_head with rfl | ⟨x, hx, _⟩
    · rcases h2.cases_head with rfl | ⟨x, hx, _⟩
      · rfl
      · exact (hnoRw _ _ hx).elim
    · exact (hnoRw _ _ hx).elim
  have hprod : Superposition.Produces (Superposition.below ({C} : Set _) C) C hi₁ hi₂ := by
    refine ⟨hhi, Multiset.mem_cons_self Lhi _, ?_, ?_, fun v => hnoRw _ v, ?_⟩
    · intro M hM
      have her : C.erase Lhi = Llo ::ₘ 0 := Multiset.erase_cons_head Lhi _
      rw [her] at hM
      have hMeq : M = Llo := by simpa using hM
      subst hMeq
      exact Superposition.Lit.lt_of_lhs_lt hsep
    · rintro ⟨M, hM, hhold⟩
      rcases Multiset.mem_cons.mp hM with rfl | hM'
      · exact hhi.ne' (hjoin _ _ hhold)
      · have hMeq : M = Llo := by simpa using hM'
        subst hMeq
        exact hlo.ne' (hjoin _ _ hhold)
    · rintro ⟨M, hM, hhold⟩
      have her : C.erase Lhi = Llo ::ₘ 0 := Multiset.erase_cons_head Lhi _
      rw [her] at hM
      have hMeq : M = Llo := by simpa using hM
      subst hMeq
      obtain ⟨w, h1, h2⟩ := hhold
      have hnoLo : ∀ u v, (u = lo₁ ∨ u = lo₂) →
          ¬ Superposition.Rw (fun x y => Superposition.below ({C} : Set _) C x y ∨
            (x = hi₁ ∧ y = hi₂)) u v := by
        rintro u v hu ⟨ctx, l, r, hrule, hfill, _⟩
        cases ctx with
        | hole =>
            simp only [Superposition.Ctx.fill] at hfill
            rcases hrule with hb | ⟨rfl, rfl⟩
            · exact hbelow l r hb
            · rcases hu with rfl | rfl
              · exact hdistinct.1 hfill
              · exact hdistinct.2 hfill
        | app f _ _ _ => exact (hnoFunc.false f).elim
      rcases h1.cases_head with rfl | ⟨x, hx, _⟩
      · rcases h2.cases_head with heq | ⟨x, hx, _⟩
        · exact hlo.ne heq
        · exact hnoLo _ _ (Or.inr rfl) hx
      · exact hnoLo _ _ (Or.inl rfl) hx
  have hcand_hi : Superposition.candidate ({C} : Set _) hi₁ hi₂ :=
    ⟨C, Set.mem_singleton C, hprod⟩
  have hcand_only : ∀ l r, Superposition.candidate ({C} : Set _) l r → l = hi₁ ∧ r = hi₂ := by
    rintro l r ⟨D, hD, hp⟩
    rw [Set.mem_singleton_iff] at hD; subst hD
    exact hp.unique hprod
  refine ⟨Superposition.joins_of_rule hcand_hi, ?_⟩
  rintro ⟨w, h1, h2⟩
  have hno : ∀ u v, (u = lo₁ ∨ u = lo₂) →
      ¬ Superposition.Rw (Superposition.candidate ({C} : Set _)) u v := by
    rintro u v hu ⟨ctx, l, r, hrule, hfill, _⟩
    cases ctx with
    | hole =>
        obtain ⟨rfl, rfl⟩ := hcand_only l r hrule
        rcases hu with rfl | rfl
        · exact hdistinct.1 hfill
        · exact hdistinct.2 hfill
    | app f _ _ _ => exact (hnoFunc.false f).elim
  rcases h1.cases_head with rfl | ⟨x, hx, _⟩
  · rcases h2.cases_head with heq | ⟨x, hx, _⟩
    · exact hlo.ne heq
    · exact hno _ _ (Or.inr rfl) hx
  · exact hno _ _ (Or.inl rfl) hx

/-- **Separation 3 (Order Sensitivity of Canonical Models)**:
    On the EXACT SAME single-clause problem `P = {a ≈ b ∨ c ≈ d}`,
    - Under order `a > b > c > d`, `a ≈ b` is strictly maximal and `candidateModel` produces `a → b`
      (so `I₁ ⊨ a ≈ b` and `I₁ ⊭ c ≈ d`);
    - Under order `c > d > a > b`, `c ≈ d` is strictly maximal and `candidateModel` produces `c → d`
      (so `I₂ ⊨ c ≈ d` and `I₂ ⊭ a ≈ b`)! -/
theorem two_orders_same_P_disagree_on_candidate :
    let lo1 : LinearOrder (GroundTerm fourConstSig) :=
      LinearOrder.lift' (fun t => fourConstRank1 (fourConstOfTerm t)) rank1_inj
    let lo2 : LinearOrder (GroundTerm fourConstSig) :=
      LinearOrder.lift' (fun t => fourConstRank2 (fourConstOfTerm t)) rank2_inj
    let wf1 : @WellFoundedLT (GroundTerm fourConstSig) lo1.toLT :=
      ⟨(InvImage.wf (fun t => fourConstRank1 (fourConstOfTerm t)) wellFounded_lt).apply⟩
    let wf2 : @WellFoundedLT (GroundTerm fourConstSig) lo2.toLT :=
      ⟨(InvImage.wf (fun t => fourConstRank2 (fourConstOfTerm t)) wellFounded_lt).apply⟩
    let gs1 : @Superposition.GroundSimplification fourConstSig lo1 :=
      @Superposition.GroundSimplification.mk fourConstSig lo1 (fun f => f.elim) (fun f => f.elim)
    let gs2 : @Superposition.GroundSimplification fourConstSig lo2 :=
      @Superposition.GroundSimplification.mk fourConstSig lo2 (fun f => f.elim) (fun f => f.elim)
    let C1 : @Superposition.Clause (GroundTerm fourConstSig) lo1 :=
      @Superposition.Lit.pos _ lo1 (.const .a) (.const .b) (by show (2 : ℕ) ≤ 3; omega) ::ₘ
      (@Superposition.Lit.pos _ lo1 (.const .c) (.const .d) (by show (0 : ℕ) ≤ 1; omega) ::ₘ 0)
    let C2 : @Superposition.Clause (GroundTerm fourConstSig) lo2 :=
      @Superposition.Lit.pos _ lo2 (.const .c) (.const .d) (by show (2 : ℕ) ≤ 3; omega) ::ₘ
      (@Superposition.Lit.pos _ lo2 (.const .a) (.const .b) (by show (0 : ℕ) ≤ 1; omega) ::ₘ 0)
    (@Superposition.candidateModel fourConstSig lo1 wf1 gs1 {C1}).rel (.const .a) (.const .b) ∧
    ¬ (@Superposition.candidateModel fourConstSig lo1 wf1 gs1 {C1}).rel (.const .c) (.const .d) ∧
    (@Superposition.candidateModel fourConstSig lo2 wf2 gs2 {C2}).rel (.const .c) (.const .d) ∧
    ¬ (@Superposition.candidateModel fourConstSig lo2 wf2 gs2 {C2}).rel (.const .a) (.const .b) := by
  intro lo1 lo2 wf1 wf2 gs1 gs2 C1 C2
  have h1 := @single_disj_candidate_spec fourConstSig ⟨Empty.elim⟩ lo1 wf1 gs1
    (.const .a) (.const .b) (.const .c) (.const .d)
    (by show (2 : ℕ) < 3; omega) (by show (0 : ℕ) < 1; omega) (by show (1 : ℕ) < 3; omega)
    ⟨(fun h => by cases h), (fun h => by cases h)⟩
  have h2 := @single_disj_candidate_spec fourConstSig ⟨Empty.elim⟩ lo2 wf2 gs2
    (.const .c) (.const .d) (.const .a) (.const .b)
    (by show (2 : ℕ) < 3; omega) (by show (0 : ℕ) < 1; omega) (by show (1 : ℕ) < 3; omega)
    ⟨(fun h => by cases h), (fun h => by cases h)⟩
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- **Separation 4**: Two streams (one permanently silent, one firing at stage `k`) agree
    at every depth `< k` yet are distinguished by a later observation `obs_k`. -/
theorem agree_every_depth_distinguished_later (k : ℕ) :
    let w0 : ℕ → Bool := fun _ => false
    let wk : ℕ → Bool := fun i => decide (i = k)
    (∀ i < k, w0 i = wk i) ∧ w0 k ≠ wk k := by
  intro w0 wk
  exact ⟨fun i hi => by simp [w0, wk, Nat.ne_of_lt hi], by simp [w0, wk]⟩

/-- **Separation 5**: An inconsistent theory vacuously entails every query `q`, yet admits
    NO model (entailment alone never witnesses a model!). -/
theorem inconsistent_entails_vacuously_no_model :
    let sat : Bool → Prop := fun b => b = true ∧ b = false
    (∀ b, sat b → b = true) ∧ (∀ b, sat b → b = false) ∧ ¬ ∃ b, sat b := by
  intro sat
  refine ⟨fun _ h => h.1, fun _ h => h.2, ?_⟩
  rintro ⟨b, h1, h2⟩; rw [h1] at h2; cases h2

end DecisiveSeparations

#print axioms finite_tree_iff_finite_clopen_cover
#print axioms pointwise_realizer_iff_countable_clopen_cover
#print axioms per_query_compact_no_uniform_bound
#print axioms obsQuotient_minimal_factor
#print axioms trace_equiv_not_bisimilar
#print axioms joint_observer_separates_where_singles_fail
#print axioms transport_preserves_eq
#print axioms transport_reflects_eq_of_injective
#print axioms yes_no_transport_forgets_proof_identity
#print axioms orderedTermModelObserver
#print axioms dtaPredicateObserver_semantic_truth
#print axioms same_P_different_models_on_atom
#print axioms exactly_one_separately_consistent_jointly_unsat
#print axioms two_orders_same_P_disagree_on_candidate
#print axioms agree_every_depth_distinguished_later
#print axioms inconsistent_entails_vacuously_no_model

end Mettapedia.Logic.SaturatedModels.ObserverRealizability
