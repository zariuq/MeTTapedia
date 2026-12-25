module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedModel
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.TreeSystems
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Basic

/-!
# Clocked theories of deterministic rule systems: finite, computable and arbitrary models

A `System` gives a clocked first-order theory: `step` applies its rules, `run t x` runs `x` for the
time shown by the clock `t`, the two output trees are sent to constants `h0`, `h1`, and three
clauses can be switched on: `h0 ≠ h1` (`dist`), `run t x = h0 → sep x` (`c1`) and
`run t x = h1 → ¬ sep x` (`c2`). For every deterministic system:

* the theory has a model, with primitive recursive functions (`data_theory_iff`, `primrec_data`);
* with both separator clauses it has a model with computable functions and computable `sep`
  **iff** the trees reaching the first output and those reaching the second are separated by a
  computable set (`computable_model_iff`); with at most one of them such a model always exists
  (`weak_computable_model`);
* with `dist` it has a finite model **iff** its equational core has one with `h0 ≠ h1`, whatever
  separator clauses are kept (`finite_model_iff`); and a finite model makes the output classes
  computably separable (`Core.separable_of_finite`);
* a ground instance `sep x` holds in all models iff `x` reaches the first output, `¬ sep x` iff it
  reaches the second, and otherwise two models with the same functions disagree on it
  (`entails_sep_iff`, `entails_not_sep_iff`, `independent_of_silent`).

`ComputableModel` fixes the notion of effective presentation used here: a coding of the carrier by
natural numbers with a primitive recursive range, computable operations, and a computable `sep`.
Equality of carrier elements is then decidable through the codes, so the atomic diagram is
decidable. Nothing is claimed about quantified sentences of such a model.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Relation

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine

/-- Which of the three clauses beyond the equations are kept. -/
structure Switches where
  dist : Bool
  c1 : Bool
  c2 : Bool
  deriving DecidableEq

section Theory

variable (S : System)

/-- The equations that do not mention clocks. -/
structure Core (I : Structure) : Prop where
  st0 : I.step I.h0 = I.h0
  st1 : I.step I.h1 = I.h1
  rule : ∀ r ∈ S.rules, ∀ ρ, I.step (pattern I ρ r.1) = pattern I ρ r.2
  halt0 : I.step (term I S.out0) = I.h0
  halt1 : I.step (term I S.out1) = I.h1

/-- The clocked theory with the chosen side clauses. -/
structure Theory (k : Switches) (I : Structure) : Prop extends Core S I where
  run0 : ∀ x, I.run I.z x = x
  runs : ∀ t x, I.run (I.s t) x = I.run t (I.step x)
  runh0 : ∀ t, I.run t I.h0 = I.h0
  runh1 : ∀ t, I.run t I.h1 = I.h1
  dist : k.dist = true → I.h0 ≠ I.h1
  c1 : k.c1 = true → ∀ t x, I.run t x = I.h0 → I.sep x
  c2 : k.c2 = true → ∀ t x, I.run t x = I.h1 → ¬ I.sep x

end Theory

variable {S : System} {I : Structure} {k : Switches}

/-! ## What holds in every model -/

theorem Core.step_term (h : Core S I) {x y : BTree} (hs : S.Step x y) :
    I.step (term I x) = term I y := by
  obtain ⟨r, hr, θ, rfl, rfl⟩ := hs
  rw [subst, subst, h.rule r hr]

theorem Core.iterate_term (h : Core S I) {x y : BTree} (hr : ReflTransGen S.Step x y) :
    ∃ n, I.step^[n] (term I x) = term I y := by
  induction hr using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hxy _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [Function.iterate_succ_apply, h.step_term hxy, hn]⟩

/-- Reaching an output in the rule system means hitting its constant in every model. The last tick
maps the output tree to the constant. -/
theorem Core.hits0 (h : Core S I) {x : BTree} (hr : S.Reach x S.out0) :
    ∃ n, I.step^[n] (term I x) = I.h0 := by
  obtain ⟨m, hm⟩ := hr
  obtain ⟨n, hn⟩ := h.iterate_term (hm ▸ System.run_of_iterate m x)
  exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn, h.halt0]⟩

theorem Core.hits1 (h : Core S I) {x : BTree} (hr : S.Reach x S.out1) :
    ∃ n, I.step^[n] (term I x) = I.h1 := by
  obtain ⟨m, hm⟩ := hr
  obtain ⟨n, hn⟩ := h.iterate_term (hm ▸ System.run_of_iterate m x)
  exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn, h.halt1]⟩

/-- The constants absorb: with `h0 ≠ h1` no orbit meets both. -/
theorem Core.not_both (h : Core S I) (hd : I.h0 ≠ I.h1) {a : I.D} {m n : ℕ}
    (h0 : I.step^[m] a = I.h0) (h1 : I.step^[n] a = I.h1) : False := by
  have e0 : I.step^[n + m] a = I.h0 := by
    rw [Function.iterate_add_apply, h0, System.iterate_fixed h.st0]
  have e1 : I.step^[m + n] a = I.h1 := by
    rw [Function.iterate_add_apply, h1, System.iterate_fixed h.st1]
  rw [Nat.add_comm] at e0
  exact hd (e0.symm.trans e1)

/-- Numeral clocks count steps in every model. Other elements may act as clocks in other ways. -/
theorem Theory.run_ticks (h : Theory S k I) (n : ℕ) (x : I.D) :
    I.run (I.s^[n] I.z) x = I.step^[n] x := by
  induction n generalizing x with
  | zero => exact h.run0 x
  | succ n ih => rw [Function.iterate_succ_apply', h.runs, ih, Function.iterate_succ_apply]

theorem Theory.sep_of_reach (h : Theory S k I) (hk : k.c1 = true) {x : BTree}
    (hr : S.Reach x S.out0) : I.sep (term I x) := by
  obtain ⟨n, hn⟩ := h.toCore.hits0 hr
  exact h.c1 hk (I.s^[n] I.z) _ ((h.run_ticks n _).trans hn)

theorem Theory.not_sep_of_reach (h : Theory S k I) (hk : k.c2 = true) {x : BTree}
    (hr : S.Reach x S.out1) : ¬ I.sep (term I x) := by
  obtain ⟨n, hn⟩ := h.toCore.hits1 hr
  exact h.c2 hk (I.s^[n] I.z) _ ((h.run_ticks n _).trans hn)

/-- The two separator clauses already force `h0 ≠ h1`: at the zero clock they would give opposite
answers for the common value. -/
theorem Theory.dist_of_separators (h : Theory S k I) (h1 : k.c1 = true) (h2 : k.c2 = true) :
    I.h0 ≠ I.h1 := fun e =>
  h.c2 h2 I.z I.h0 ((h.run0 _).trans e) (h.c1 h1 I.z I.h0 (h.run0 _))

/-- Deleting `h0 ≠ h1` does not change the class of models when both separator clauses stay. -/
theorem theory_dist_redundant (d : Bool) :
    Theory S ⟨d, true, true⟩ I ↔ Theory S ⟨true, true, true⟩ I :=
  ⟨fun h => { h with dist := fun _ => h.dist_of_separators rfl rfl, c1 := h.c1, c2 := h.c2 },
   fun h => { h with dist := fun _ => h.dist rfl, c1 := h.c1, c2 := h.c2 }⟩

/-! ## No computable answers -/

/-- No computable set of indices separates the two output classes along `q`. -/
def InseparableAlong (S : System) (q : ℕ → BTree) : Prop :=
  ¬ ∃ R : ℕ → Prop, ComputablePred R ∧ (∀ e, S.Reach (q e) S.out0 → R e) ∧
    ∀ e, S.Reach (q e) S.out1 → ¬ R e

/-- The output classes are separated by a computable set of trees. -/
def Separable (S : System) : Prop :=
  ∃ R : BTree → Prop, ComputablePred R ∧ (∀ x, S.Reach x S.out0 → R x) ∧
    ∀ x, S.Reach x S.out1 → ¬ R x

theorem InseparableAlong.not_separable {q : ℕ → BTree} (h : InseparableAlong S q)
    (hq : Computable q) : ¬ Separable S := by
  rintro ⟨R, hR, h0, h1⟩
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hR
  exact h ⟨_, ComputablePred.computable_iff.mpr ⟨_, hf.comp hq, rfl⟩, fun e => h0 (q e),
    fun e => h1 (q e)⟩

/-- **In every model the answers to one computable list of closed questions are not computable.**
The carrier need not be coded, countable, or free of junk. -/
theorem Theory.no_computable_answers {d : Bool} {q : ℕ → BTree} (hq : InseparableAlong S q)
    (h : Theory S ⟨d, true, true⟩ I) : ¬ ComputablePred fun e => I.sep (term I (q e)) :=
  fun hc => hq ⟨_, hc, fun _ => h.sep_of_reach rfl, fun _ => h.not_sep_of_reach rfl⟩

/-! ## Effective presentations -/

/-- Computable operations and a computable separator, in the given coding of the carrier. -/
structure ComputableModel (I : Structure) [Primcodable I.D] : Prop where
  p : Computable₂ I.p
  s : Computable I.s
  step : Computable I.step
  run : Computable₂ I.run
  sep : ComputablePred I.sep

theorem computable_term (I : Structure) [Primcodable I.D] (hp : Computable₂ I.p) :
    Computable (term I) :=
  computable_treeRec hp rfl fun _ _ => rfl

theorem Theory.separable {d : Bool} (h : Theory S ⟨d, true, true⟩ I) [Primcodable I.D]
    (hp : Computable₂ I.p) (hs : ComputablePred I.sep) : Separable S := by
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp hs
  refine ⟨fun x => I.sep (term I x), ComputablePred.computable_iff.mpr
    ⟨_, hf.comp (computable_term I hp), ?_⟩, fun _ => h.sep_of_reach rfl,
    fun _ => h.not_sep_of_reach rfl⟩
  funext x
  exact congrFun he _

/-! ## The data model -/

/-- Trees, the executed transition, and tree-shaped clocks; only `sep` is left open. -/
def data (S : System) (sep : BTree → Prop) : Structure where
  D := BTree
  l := .leaf
  p := .pair
  z := .leaf
  s t := .pair t .leaf
  h0 := S.out0
  h1 := S.out1
  step := S.next
  run := S.exec
  sep := sep

instance (S : System) (sep : BTree → Prop) : Primcodable (data S sep).D :=
  inferInstanceAs (Primcodable BTree)

theorem data_term (sep : BTree → Prop) (t : BTree) : term (data S sep) t = t := by
  induction t with
  | leaf => rfl
  | pair a b iha ihb => exact congrArg₂ BTree.pair iha ihb

theorem data_pattern (sep : BTree → Prop) (ρ : ℕ → BTree) (a : BPat) :
    pattern (data S sep) ρ a = a.subst ρ := by
  induction a with
  | var _ | leaf => rfl
  | pair _ _ iha ihb => exact congrArg₂ BTree.pair iha ihb

theorem data_core (hS : S.Deterministic) (sep : BTree → Prop) : Core S (data S sep) where
  st0 := System.next_of_stuck hS.final0
  st1 := System.next_of_stuck hS.final1
  rule r hr ρ := (congrArg S.next (data_pattern sep ρ r.1)).trans
    ((hS.next_of_step ⟨r, hr, ρ, rfl, rfl⟩).trans (data_pattern sep ρ r.2).symm)
  halt0 := by rw [data_term]; exact System.next_of_stuck hS.final0
  halt1 := by rw [data_term]; exact System.next_of_stuck hS.final1

theorem exec_clockTree (n : ℕ) (x : BTree) : S.exec (clockTree n) x = S.next^[n] x := by
  rw [System.exec, clockLen_clockTree]

/-- **The admissible separators form an interval**: with the functions fixed, `sep` must contain the
trees that reach the first output and avoid those that reach the second, and nothing else is
required. -/
theorem data_theory_iff (hS : S.Deterministic) (k : Switches) (sep : BTree → Prop) :
    Theory S k (data S sep) ↔
      (k.c1 = true → ∀ x, S.Reach x S.out0 → sep x) ∧
        (k.c2 = true → ∀ x, S.Reach x S.out1 → ¬ sep x) := by
  constructor
  · intro h
    exact ⟨fun h1 x ⟨n, hn⟩ => h.c1 h1 (clockTree n) x ((exec_clockTree n x).trans hn),
      fun h2 x ⟨n, hn⟩ => h.c2 h2 (clockTree n) x ((exec_clockTree n x).trans hn)⟩
  · rintro ⟨h1, h2⟩
    exact { data_core hS sep with
      run0 := fun _ => rfl
      runs := fun _ _ => rfl
      runh0 := fun _ => System.iterate_fixed (System.next_of_stuck hS.final0) _
      runh1 := fun _ => System.iterate_fixed (System.next_of_stuck hS.final1) _
      dist := fun _ => hS.ne
      c1 := fun hk t x hx => h1 hk x ⟨clockLen t, hx⟩
      c2 := fun hk t x hx => h2 hk x ⟨clockLen t, hx⟩ }

/-- All operations of the data model are primitive recursive. -/
theorem primrec_data (S : System) (sep : BTree → Prop) :
    Primrec₂ (data S sep).p ∧ Primrec (data S sep).s ∧ Primrec (data S sep).step ∧
      Primrec₂ (data S sep).run :=
  ⟨primrec_pair, primrec_pair.comp Primrec.id (Primrec.const _), S.primrec_next, S.primrec_exec⟩

theorem data_computable {sep : BTree → Prop} (h : ComputablePred sep) :
    ComputableModel (data S sep) :=
  ⟨(primrec_data S sep).1.to_comp, (primrec_data S sep).2.1.to_comp,
    (primrec_data S sep).2.2.1.to_comp, (primrec_data S sep).2.2.2.to_comp, h⟩

/-- **Every deterministic system has a model of the full theory.** -/
theorem exists_model (hS : S.Deterministic) (k : Switches) : ∃ I, Theory S k I :=
  ⟨data S fun x => S.Reach x S.out0, (data_theory_iff hS k _).mpr
    ⟨fun _ _ h => h, fun _ _ h1 h0 => hS.not_both h0 h1⟩⟩

/-- **The criterion for computable models.** With both separator clauses, a computable model exists
iff some computable set separates the two output classes. -/
theorem computable_model_iff (hS : S.Deterministic) (d : Bool) :
    (∃ (I : Structure) (_ : Primcodable I.D), Theory S ⟨d, true, true⟩ I ∧ ComputableModel I) ↔
      Separable S := by
  constructor
  · rintro ⟨I, _, h, hc⟩
    exact h.separable hc.p hc.sep
  · rintro ⟨R, hR, h0, h1⟩
    exact ⟨data S R, inferInstance, (data_theory_iff hS _ R).mpr ⟨fun _ => h0, fun _ => h1⟩,
      data_computable hR⟩

/-- Without one of the separator clauses a computable model always exists: a constant answer
satisfies the other. -/
theorem weak_computable_model (hS : S.Deterministic) {d c1 c2 : Bool}
    (h : ¬ (c1 = true ∧ c2 = true)) :
    ∃ (I : Structure) (_ : Primcodable I.D), Theory S ⟨d, c1, c2⟩ I ∧ ComputableModel I := by
  refine ⟨data S fun _ => c1 = true, inferInstance, (data_theory_iff hS _ _).mpr
    ⟨fun h1 _ _ => h1, fun h2 _ _ h1 => h ⟨h1, h2⟩⟩, data_computable ?_⟩
  exact ComputablePred.computable_iff.mpr ⟨fun _ => c1, Computable.const _, rfl⟩

/-! ## Which ground answers are forced -/

/-- `sep x` holds in every model exactly when `x` reaches the first output. -/
theorem entails_sep_iff (hS : S.Deterministic) {d c2 : Bool} (x : BTree) :
    (∀ I, Theory S ⟨d, true, c2⟩ I → I.sep (term I x)) ↔ S.Reach x S.out0 := by
  constructor
  · intro h
    have := h (data S fun x => S.Reach x S.out0) ((data_theory_iff hS _ _).mpr
      ⟨fun _ _ h => h, fun _ _ h1 h0 => hS.not_both h0 h1⟩)
    rwa [data_term] at this
  · intro hr I hI
    exact hI.sep_of_reach rfl hr

/-- `¬ sep x` holds in every model exactly when `x` reaches the second output. -/
theorem entails_not_sep_iff (hS : S.Deterministic) {d c1 : Bool} (x : BTree) :
    (∀ I, Theory S ⟨d, c1, true⟩ I → ¬ I.sep (term I x)) ↔ S.Reach x S.out1 := by
  constructor
  · intro h
    by_contra hx
    have := h (data S fun x => ¬ S.Reach x S.out1) ((data_theory_iff hS _ _).mpr
      ⟨fun _ _ h0 h1 => hS.not_both h0 h1, fun _ _ h1 hn => hn h1⟩)
    rw [data_term] at this
    exact this hx
  · intro hr I hI
    exact hI.not_sep_of_reach rfl hr

/-- If `x` reaches neither output, two models with the same carrier and the same functions, hence
the same bounded runs, disagree on `sep x`. -/
theorem independent_of_silent (hS : S.Deterministic) (k : Switches) {x : BTree}
    (h0 : ¬ S.Reach x S.out0) (h1 : ¬ S.Reach x S.out1) :
    ∃ sep sep' : BTree → Prop, Theory S k (data S sep) ∧ Theory S k (data S sep') ∧
      ¬ sep x ∧ sep' x :=
  ⟨fun x => S.Reach x S.out0, fun x => ¬ S.Reach x S.out1,
    (data_theory_iff hS k _).mpr ⟨fun _ _ h => h, fun _ _ h1 h0 => hS.not_both h0 h1⟩,
    (data_theory_iff hS k _).mpr ⟨fun _ _ h0 h1 => hS.not_both h0 h1, fun _ _ h1 hn => hn h1⟩,
    h0, h1⟩

/-! ## Bounded readouts -/

/-- What `n` steps show: the first output, the second, or nothing yet. -/
def readout (S : System) (n : ℕ) (x : BTree) : Option Bool :=
  if S.next^[n] x = S.out0 then some true
  else if S.next^[n] x = S.out1 then some false else none

theorem primrec_readout (S : System) : Primrec₂ (readout S) := by
  have hit : Primrec fun q : ℕ × BTree => S.next^[q.1] q.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (S.primrec_next.comp Primrec.snd).to₂
  exact Primrec.ite (Primrec.eq.comp hit (Primrec.const _)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp hit (Primrec.const _)) (Primrec.const _) (Primrec.const _))

/-- `b` is the answer to `sep x` in every model of the full theory. -/
def Forced (S : System) (x : BTree) (b : Bool) : Prop :=
  ∀ I, Theory S ⟨true, true, true⟩ I → (I.sep (term I x) ↔ b = true)

theorem forced_true_iff (hS : S.Deterministic) (x : BTree) :
    Forced S x true ↔ S.Reach x S.out0 := by
  rw [← entails_sep_iff hS (d := true) (c2 := true) x]
  simp [Forced]

theorem forced_false_iff (hS : S.Deterministic) (x : BTree) :
    Forced S x false ↔ S.Reach x S.out1 := by
  rw [← entails_not_sep_iff hS (d := true) (c1 := true) x]
  simp [Forced]

/-- **Bounded readouts are sound, and complete for forced answers.** -/
theorem readout_iff_forced (hS : S.Deterministic) (x : BTree) (b : Bool) :
    (∃ n, readout S n x = some b) ↔ Forced S x b := by
  cases b with
  | true =>
    rw [forced_true_iff hS]
    constructor
    · rintro ⟨n, hn⟩
      by_cases h : S.next^[n] x = S.out0
      · exact ⟨n, h⟩
      · by_cases h' : S.next^[n] x = S.out1
        · rw [readout, ite_eq_right h, ite_eq_left h'] at hn
          cases hn
        · rw [readout, ite_eq_right h, ite_eq_right h'] at hn
          cases hn
    · rintro ⟨n, hn⟩
      exact ⟨n, by simp [readout, hn]⟩
  | false =>
    rw [forced_false_iff hS]
    constructor
    · rintro ⟨n, hn⟩
      by_cases h : S.next^[n] x = S.out0
      · simp [readout, h] at hn
      · by_cases h' : S.next^[n] x = S.out1
        · exact ⟨n, h'⟩
        · simp [readout, h, h'] at hn
    · rintro ⟨n, hn⟩
      exact ⟨n, by simp [readout, hn, hS.ne.symm]⟩

theorem primrecPred_mem (l : List ℕ) : PrimrecPred fun e => e ∈ l := by
  induction l with
  | nil => exact (PrimrecPred.of_eq (p := fun _ => False)
      (by simpa using (Primrec.const false).primrecPred) (by simp))
  | cons a l ih =>
    exact (PrimrecPred.or (Primrec.eq.comp Primrec.id (Primrec.const a)) ih).of_eq (by simp)

/-- **A correct computable answer service must stay silent infinitely often.** The service may use
any algorithm; it only has to return forced answers. -/
theorem service_silent_infinitely_often (hS : S.Deterministic) {q : ℕ → BTree}
    (hq : InseparableAlong S q) {f : ℕ → Option Bool} (hf : Computable f)
    (sound : ∀ e b, f e = some b → Forced S (q e) b) : {e | f e = none}.Infinite := by
  classical
  intro hfin
  let F := (hfin.toFinset.filter fun e => S.Reach (q e) S.out0).toList
  have hF : ∀ e, e ∈ F ↔ f e = none ∧ S.Reach (q e) S.out0 := by simp [F]
  apply hq
  refine ⟨fun e => f e = some true ∨ e ∈ F, ?_, ?_, ?_⟩
  · have h1 : ComputablePred fun e => f e = some true := by
      refine ComputablePred.computable_iff.mpr
        ⟨fun e => decide (f e = some true), ?_, by funext e; simp⟩
      exact (Primrec.eq.comp Primrec.id (Primrec.const (some true))).decide.to_comp.comp hf
    obtain ⟨g, hg, hge⟩ := ComputablePred.computable_iff.mp h1
    refine ComputablePred.computable_iff.mpr ⟨fun e => g e || decide (e ∈ F), ?_, ?_⟩
    · exact Primrec.or.to_comp.comp hg (primrecPred_mem F).decide.to_comp
    · funext e
      have := congrFun hge e
      simp [this]
  · intro e he
    cases hfe : f e with
    | none => exact Or.inr ((hF e).mpr ⟨hfe, he⟩)
    | some b =>
      cases b with
      | true => exact Or.inl rfl
      | false => exact (hS.not_both he ((forced_false_iff hS _).mp (sound e false hfe))).elim
  · rintro e he (h | h)
    · exact hS.not_both ((forced_true_iff hS _).mp (sound e true h)) he
    · exact hS.not_both ((hF e).mp h).2 he

/-! ## Finite models -/

/-- A finite model of the core with `h0 ≠ h1` separates the output classes computably: evaluate the
tree in the finite carrier and look the answer up. -/
theorem Core.separable_of_finite (h : Core S I) (hd : I.h0 ≠ I.h1) [Finite I.D] : Separable S := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I.D
  let _ : Primcodable I.D := Primcodable.ofEquiv (Fin n) e
  have hp : Computable₂ I.p := by
    have : Primrec fun q : I.D × I.D => I.p q.1 q.2 := Primrec.dom_finite _
    exact this.to_comp
  let look : I.D → Bool := fun a => decide (∃ m, I.step^[m] a = I.h0)
  have hlook : Primrec look := Primrec.dom_finite look
  refine ⟨fun x => ∃ m, I.step^[m] (term I x) = I.h0, ComputablePred.computable_iff.mpr
    ⟨fun x => look (term I x), hlook.to_comp.comp (computable_term I hp),
      by funext x; simp [look]⟩,
    fun _ => h.hits0, ?_⟩
  rintro x h1 ⟨m, hm⟩
  obtain ⟨m', hm'⟩ := h.hits1 h1
  exact h.not_both hd hm hm'

/-- The finite iterates of the transition, with a separate mark for "no step yet". -/
abbrev Ticks (I : Structure) := Option {f : I.D → I.D // ∃ n, f = I.step^[n]}

/-- Forget clock marks; a mark used as data counts as the leaf. -/
def dataPart (I : Structure) : I.D ⊕ Ticks I → I.D
  | .inl a => a
  | .inr _ => I.l

/-- The clock shown by an element; data shows the zero clock. -/
def clockPart (I : Structure) : I.D ⊕ Ticks I → Ticks I
  | .inl _ => none
  | .inr c => c

def tick (I : Structure) : Ticks I → Ticks I
  | none => some ⟨I.step, 1, rfl⟩
  | some f => some ⟨fun x => f.1 (I.step x), f.2.choose + 1, by
      funext x
      rw [Function.iterate_succ_apply, ← f.2.choose_spec]⟩

/-- Add clocks and a separator to a model of the core. If the carrier is finite, it stays finite:
the clocks are the finitely many iterates of the transition. -/
def addClocks (I : Structure) : Structure where
  D := I.D ⊕ Ticks I
  l := .inl I.l
  p a b := .inl (I.p (dataPart I a) (dataPart I b))
  z := .inr none
  s t := .inr (tick I (clockPart I t))
  h0 := .inl I.h0
  h1 := .inl I.h1
  step x := .inl (I.step (dataPart I x))
  run t x := match clockPart I t with
    | none => x
    | some f => .inl (f.1 (dataPart I x))
  sep x := ∃ n, I.step^[n] (dataPart I x) = I.h0

theorem addClocks_pattern (I : Structure) (ρ : ℕ → (addClocks I).D) (a : BPat) :
    dataPart I (pattern (addClocks I) ρ a) = pattern I (fun n => dataPart I (ρ n)) a := by
  induction a with
  | var _ | leaf => rfl
  | pair _ _ iha ihb => exact congrArg₂ I.p iha ihb

theorem addClocks_term (I : Structure) (t : BTree) :
    dataPart I (term (addClocks I) t) = term I t := by
  induction t with
  | leaf => rfl
  | pair _ _ iha ihb => exact congrArg₂ I.p iha ihb

/-- Right sides must not be bare variables, so that `step` never has to return a clock mark. -/
def System.RhsBuilt (S : System) : Prop := ∀ r ∈ S.rules, ∀ n, r.2 ≠ .var n

theorem addClocks_theory (h : Core S I) (hd : I.h0 ≠ I.h1) (hR : S.RhsBuilt) (k : Switches) :
    Theory S k (addClocks I) where
  st0 := congrArg Sum.inl h.st0
  st1 := congrArg Sum.inl h.st1
  rule r hr ρ := by
    show Sum.inl (I.step (dataPart I (pattern (addClocks I) ρ r.1))) = _
    rw [addClocks_pattern, h.rule r hr, ← addClocks_pattern]
    cases hb : r.2 with
    | var n => exact absurd hb (hR r hr n)
    | leaf => rfl
    | pair a b => rfl
  halt0 := by
    show Sum.inl (I.step (dataPart I (term (addClocks I) S.out0))) = _
    rw [addClocks_term, h.halt0]; rfl
  halt1 := by
    show Sum.inl (I.step (dataPart I (term (addClocks I) S.out1))) = _
    rw [addClocks_term, h.halt1]; rfl
  run0 _ := rfl
  runs t x := by
    show (match tick I (clockPart I t) with
      | none => x | some f => .inl (f.1 (dataPart I x))) = match clockPart I t with
      | none => Sum.inl (I.step (dataPart I x)) | some f => .inl (f.1 (I.step (dataPart I x)))
    cases clockPart I t <;> rfl
  runh0 t := by
    show (match clockPart I t with | none => Sum.inl I.h0 | some f => .inl (f.1 I.h0)) = Sum.inl I.h0
    cases clockPart I t with
    | none => rfl
    | some f =>
      obtain ⟨n, hn⟩ := f.2
      exact congrArg Sum.inl (by rw [hn, System.iterate_fixed h.st0])
  runh1 t := by
    show (match clockPart I t with | none => Sum.inl I.h1 | some f => .inl (f.1 I.h1)) = Sum.inl I.h1
    cases clockPart I t with
    | none => rfl
    | some f =>
      obtain ⟨n, hn⟩ := f.2
      exact congrArg Sum.inl (by rw [hn, System.iterate_fixed h.st1])
  dist _ e := hd (Sum.inl.inj e)
  c1 _ t x hx := by
    change (match clockPart I t with | none => x | some f => .inl (f.1 (dataPart I x))) =
      Sum.inl I.h0 at hx
    show ∃ n, I.step^[n] (dataPart I x) = I.h0
    cases hc : clockPart I t with
    | none =>
      simp only [hc] at hx
      exact ⟨0, by rw [hx]; rfl⟩
    | some f =>
      simp only [hc] at hx
      obtain ⟨n, hn⟩ := f.2
      exact ⟨n, by rw [← hn]; exact Sum.inl.inj hx⟩
  c2 _ t x hx := by
    change (match clockPart I t with | none => x | some f => .inl (f.1 (dataPart I x))) =
      Sum.inl I.h1 at hx
    rintro ⟨m, hm⟩
    cases hc : clockPart I t with
    | none =>
      simp only [hc] at hx
      exact h.not_both hd hm (n := 0) (by rw [hx]; rfl)
    | some f =>
      simp only [hc] at hx
      obtain ⟨n, hn⟩ := f.2
      exact h.not_both hd hm (n := n) (by rw [← hn]; exact Sum.inl.inj hx)

/-- **Finite models are decided by the equational core.** With `h0 ≠ h1`, keeping or dropping the
separator clauses never changes whether a finite model exists. -/
theorem finite_model_iff (hR : S.RhsBuilt) (c1 c2 : Bool) :
    (∃ I : Structure, Finite I.D ∧ Theory S ⟨true, c1, c2⟩ I) ↔
      ∃ I : Structure, Finite I.D ∧ Core S I ∧ I.h0 ≠ I.h1 := by
  constructor
  · rintro ⟨I, hI, h⟩
    exact ⟨I, hI, h.toCore, h.dist rfl⟩
  · rintro ⟨I, hI, h, hd⟩
    have : Finite (addClocks I).D := inferInstanceAs (Finite (I.D ⊕ Ticks I))
    exact ⟨addClocks I, this, addClocks_theory h hd hR _⟩

/-- An inseparable system has no finite model of its core with `h0 ≠ h1`, so none of the clocked
theory with `dist`, whatever separator clauses are kept. -/
theorem no_finite_core (h : ¬ Separable S) (I : Structure) [Finite I.D] (hI : Core S I) :
    I.h0 = I.h1 := by
  by_contra hd
  exact h (hI.separable_of_finite hd)

/-! ## Without `h0 ≠ h1` -/

/-- One point. The answer is constant. -/
def onePoint (b : Prop) : Structure where
  D := Unit
  l := ()
  p _ _ := ()
  z := ()
  s _ := ()
  h0 := ()
  h1 := ()
  step _ := ()
  run _ _ := ()
  sep _ := b

theorem onePoint_theory (S : System) {c1 c2 : Bool} (h : ¬ (c1 = true ∧ c2 = true)) :
    Theory S ⟨false, c1, c2⟩ (onePoint (c1 = true)) where
  st0 := rfl
  st1 := rfl
  rule _ _ _ := rfl
  halt0 := rfl
  halt1 := rfl
  run0 _ := rfl
  runs _ _ := rfl
  runh0 _ := rfl
  runh1 _ := rfl
  dist h := by simp at h
  c1 h1 _ _ _ := h1
  c2 h2 _ _ _ h1 := h ⟨h1, h2⟩

/-- Two points: data built by `p`, the constants and all results of `step` are `false`; the leaf and
every successor clock are `true`. The zero clock acts as the identity, every other clock returns
the common output. -/
def twoPoint (b : Prop) : Structure where
  D := Bool
  l := true
  p _ _ := false
  z := false
  s _ := true
  h0 := false
  h1 := false
  step _ := false
  run t x := if t then false else x
  sep _ := b

/-- All right sides are pairs. -/
def System.RhsPairs (S : System) : Prop := ∀ r ∈ S.rules, ∃ a b, r.2 = .pair a b

theorem twoPoint_theory (hR : S.RhsPairs) {c1 c2 : Bool} (h : ¬ (c1 = true ∧ c2 = true)) :
    Theory S ⟨false, c1, c2⟩ (twoPoint (c1 = true)) where
  st0 := rfl
  st1 := rfl
  rule r hr ρ := by
    obtain ⟨a, b, hb⟩ := hR r hr
    rw [hb]
    rfl
  halt0 := rfl
  halt1 := rfl
  run0 _ := rfl
  runs _ x := by simp [twoPoint]
  runh0 t := by simp [twoPoint]
  runh1 t := by simp [twoPoint]
  dist h := by simp at h
  c1 h1 _ _ _ := h1
  c2 h2 _ _ _ h1 := h ⟨h1, h2⟩

/-- The two-point model tells the leaf from a pair, and no smaller carrier can. -/
theorem twoPoint_distinguishes (b : Prop) :
    (twoPoint b).l ≠ (twoPoint b).p (twoPoint b).l (twoPoint b).l := by
  simp [twoPoint]

theorem two_le_card_of_distinguishes (I : Structure) [Fintype I.D] (h : I.l ≠ I.p I.l I.l) :
    2 ≤ Fintype.card I.D :=
  Fintype.one_lt_card_iff.mpr ⟨_, _, h⟩

/-! ## Evidence from bounded runs -/

/-- Reaching the first output is recursively enumerable. -/
theorem reach_re (S : System) : REPred fun x => S.Reach x S.out0 := by
  have hdec : Primrec₂ fun (x : BTree) (n : ℕ) => decide (S.next^[n] x = S.out0) :=
    (Primrec.eq.comp (Primrec.nat_iterate Primrec.snd Primrec.fst
      (S.primrec_next.comp Primrec.snd).to₂) (Primrec.const _)).decide
  have hp : Partrec fun x => Nat.rfind fun n => Part.some (decide (S.next^[n] x = S.out0)) :=
    Partrec.rfind hdec.to_comp.partrec₂
  exact hp.dom_re.of_eq fun x => Nat.rfind_dom.trans (by simp [System.Reach])

/-- For an inseparable system the least separator is enumerable but not computable. This says
nothing about the degree of other separators. -/
theorem least_sep_not_computable (hS : S.Deterministic) {q : ℕ → BTree} (hq : InseparableAlong S q) :
    ¬ ComputablePred fun e => S.Reach (q e) S.out0 :=
  fun h => hq ⟨_, h, fun _ h => h, fun _ h1 h0 => hS.not_both h0 h1⟩

#print axioms computable_model_iff
#print axioms weak_computable_model
#print axioms Theory.no_computable_answers
#print axioms finite_model_iff
#print axioms Core.separable_of_finite
#print axioms data_theory_iff
#print axioms readout_iff_forced
#print axioms service_silent_infinitely_often
#print axioms twoPoint_theory
#print axioms reach_re

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine
