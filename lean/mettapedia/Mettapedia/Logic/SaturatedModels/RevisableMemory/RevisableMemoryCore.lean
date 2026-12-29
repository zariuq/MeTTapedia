module

public import Mettapedia.GSLT.Logic.TaskRelativeMemory
public import Mettapedia.PLN.WorldModel.ApproximateRetraction

/-!
# Sufficient Memory Relative to Future Edits and Accuracy Contracts

Extends `Mettapedia.GSLT.TaskRelativeMemory` and `Mettapedia.PLN.WorldModel.ApproximateRetraction`
with:
1. A typed world-edit protocol with explicit refusal for partially legal edits and strict
   separation between world edits and computation-budget steps;
2. Higher-order demand-indexed memory sufficiency and horizon transitions (`k + 1 → k`);
3. Exact separations: truth equivalence vs. returnable evidence equivalence, and trace
   equivalence vs. branching/adaptive opponent equivalence;
4. A choice-free effective finite Moore-equivalence decision procedure and distinguishing-word
   constructor (`mooreEquivBool`, `findDistinguishingWord`);
5. Guarded accuracy contracts forbidding false commits and zero-width abstention, a proof that
   pairwise compatibility does not imply a common choice (`{0,1}, {1,2}, {0,2}`), joint
   realizability with block update stability, and a counterexample showing greedy block merging
   is strictly suboptimal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RevisableMemory

open Mettapedia.GSLT.TaskRelativeMemory
open Mettapedia.PLN.WorldModel.ApproximateRetraction

universe u v w z m

/-! ## 1. Typed World-Edit Protocol with Explicit Enabledness and Budget Separation -/

/-- A typed edit language over a world presentation, keeping source edits distinct from
observation-demand switches, permission loss, and named occurrence queries. -/
inductive WorldEdit (Rule Id Obs Demand Occ : Type*) where
  | addRule (r : Rule)
  | deleteNamed (i : Id)
  | retract (i : Id)
  | restore (i : Id)
  | switchDemand (d : Demand)
  | changeObs (o : Obs)
  | reviseScoped (i : Id) (r : Rule)
  | focusOccurrence (occ : Occ)
  | revokeSourceAccess
  deriving DecidableEq

/-- Computation budget steps are typed distinctly from world edits. -/
inductive StepAction (Edit : Type*) where
  | worldEdit (e : Edit)
  | budgetStep (fuel : ℕ)
  deriving DecidableEq

/-- A partially-legal edit protocol wrapped into a total state space `Option S` so that
an edit legal in only one of two histories is explicitly distinguished via refusal (`none`). -/
def liftPartialStep {S E : Type*} (tryEdit : S → E → Option S) : Option S → E → Option S
  | none, _ => none
  | some s, e => tryEdit s e

/-- Observation of an `Option S` history distinguishes refusal (`none`) from any live answer. -/
def liftPartialObserve {S Q : Type*} {R : Q → Type*}
    (obs : (q : Q) → S → R q) (q : Q) : Option S → Option (R q)
  | none => none
  | some s => some (obs q s)

/-- If an edit `e` is legal in `s₁` (`tryEdit s₁ e = some s₁'`) and refused in `s₂`
(`tryEdit s₂ e = none`), then `some s₁` and `some s₂` are distinguished at horizon 1 in
`TaskRelativeMemory` (even when their present observations agree). -/
theorem enabled_diff_distinguishes {S E Q : Type*} {R : Q → Type*} [Nonempty Q]
    (tryEdit : S → E → Option S) (obs : (q : Q) → S → R q)
    {s₁ s₂ s₁' : S} {e : E}
    (h1 : tryEdit s₁ e = some s₁') (h2 : tryEdit s₂ e = none) :
    ¬ MooreEquivalent (liftPartialStep tryEdit) (liftPartialObserve obs) 1 (some s₁) (some s₂) := by
  intro heq
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  have h := heq [e] le_rfl q₀
  simp [liftPartialStep, liftPartialObserve, h1, h2] at h

/-- Budget-step invariance: if computation budget steps preserve the underlying world state
while world edits evolve it, any memory sufficient for world edits lifts directly to the
combined `StepAction` protocol. -/
def actionStep {S E : Type*} (wstep : S → E → S) (s : S) : StepAction E → S
  | .worldEdit e => wstep s e
  | .budgetStep _ => s

theorem worldEdit_memory_lifts_to_budget {S E Q : Type*} {R : Q → Type*}
    (wstep : S → E → S) (obs : (q : Q) → S → R q)
    {s₁ s₂ : S} (h : profile wstep obs s₁ = profile wstep obs s₂) :
    profile (actionStep wstep) obs s₁ = profile (actionStep wstep) obs s₂ := by
  funext word q
  suffices gen : ∀ (w : List (StepAction E)) (a b : S),
      profile wstep obs a = profile wstep obs b →
      obs q (w.foldl (actionStep wstep) a) = obs q (w.foldl (actionStep wstep) b) by
    exact gen word s₁ s₂ h
  intro w
  induction w with
  | nil =>
    intro a b hab
    exact congrFun (congrFun hab []) q
  | cons act rest ih =>
    intro a b hab
    cases act with
    | worldEdit e =>
      exact ih (wstep a e) (wstep b e) (profile_step wstep obs hab e)
    | budgetStep _ =>
      exact ih a b hab

/-! ## 2. Higher-Order Demand-Indexed Memory Sufficiency -/

/-- A higher-order observer maps a demand `d : Demand` to an observation function `S → Ans d`. -/
abbrev HOObserver (S Demand : Type*) (Ans : Demand → Type*) :=
  (d : Demand) → S → Ans d

/-- Sufficiency of a memory map for higher-order demands across all permitted continuations,
reusing `TaskRelativeMemory.MemoryQuotient` directly. -/
theorem ho_demand_memory_iff {S E Demand Mem : Type*} {Ans : Demand → Type*}
    [Nonempty S] (step : S → E → S) (hoObs : HOObserver S Demand Ans) (mem : S → Mem) :
    (futureFamily step hoObs).SupportsReadout mem ↔
      ∀ s₁ s₂, mem s₁ = mem s₂ → ∀ (w : List E) d, hoObs d (w.foldl step s₁) = hoObs d (w.foldl step s₂) := by
  rw [supports_iff_constant]
  constructor
  · intro h s₁ s₂ hm w d
    have hp := h s₁ s₂ hm
    exact congrFun (congrFun hp w) d
  · intro h s₁ s₂ hm
    funext w d
    exact h s₁ s₂ hm w d

/-- Horizon-bounded higher-order memory lower bound, reusing `TaskRelativeMemory.card_mooreSetoid_le_used`. -/
theorem ho_demand_horizon_card_le {S E Demand Mem : Type*} {Ans : Demand → Type*}
    (step : S → E → S) (hoObs : HOObserver S Demand Ans) (mem : S → Mem)
    [Finite (Set.range mem)] (k : ℕ)
    (hsuff : ∀ s₁ s₂, mem s₁ = mem s₂ → MooreEquivalent step hoObs k s₁ s₂) :
    Nat.card (Quotient (mooreSetoid step hoObs k)) ≤ Nat.card (Set.range mem) :=
  card_mooreSetoid_le_used step hoObs mem hsuff

/-- Horizon transition `k + 1 → k` on higher-order Moore memories (`TaskRelativeMemory.mooreStep`). -/
theorem ho_demand_horizon_step {S E Demand : Type*} {Ans : Demand → Type*}
    (step : S → E → S) (hoObs : HOObserver S Demand Ans) (k : ℕ) (s : S) (e : E) :
    mooreStep step hoObs (Quotient.mk (mooreSetoid step hoObs (k + 1)) s) e =
      Quotient.mk (mooreSetoid step hoObs k) (step s e) :=
  mooreStep_mk step hoObs s e

/-! ## 3. Separation: Truth Equivalence vs. Returnable Evidence Equivalence -/

/-- Two histories `Bool.false` and `Bool.true` with identical truth values (`true`) across all
continuations, but distinct returnable proof witnesses (`0` vs `1`). -/
theorem truth_eq_weaker_than_evidence_eq :
    ∃ (step : Bool → Unit → Bool)
      (truthObs : Unit → Bool → Bool)
      (evObs : Unit → Bool → Fin 2),
      Nat.card (MemoryQuotient step truthObs) = 1 ∧
      Nat.card (MemoryQuotient step evObs) = 2 ∧
      profile step truthObs false = profile step truthObs true ∧
      profile step evObs false ≠ profile step evObs true := by
  let step : Bool → Unit → Bool := fun s _ => s
  let truthObs : Unit → Bool → Bool := fun _ _ => true
  let evObs : Unit → Bool → Fin 2 := fun _ b => if b then 1 else 0
  refine ⟨step, truthObs, evObs, ?_, ?_, ?_, ?_⟩
  · have htriv : ∀ a b : Bool, profile step truthObs a = profile step truthObs b := by
      intro a b; funext w u; rfl
    have hsub : Subsingleton (MemoryQuotient step truthObs) :=
      ⟨fun x y => Quotient.inductionOn₂ x y fun a b => Quotient.sound (htriv a b)⟩
    have hne : Nonempty (MemoryQuotient step truthObs) := ⟨classify step truthObs false⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩
  · have hinj : Function.Injective (classify step evObs) := by
      intro a b hab
      have hp := (classify_eq_iff step evObs a b).mp hab
      have h0 : evObs () a = evObs () b := congrFun (congrFun hp []) ()
      cases a <;> cases b <;> simp [evObs] at h0 ⊢
    have hbij : Function.Bijective (classify step evObs) :=
      ⟨hinj, Quotient.mk_surjective⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
    simp
  · funext w u; rfl
  · intro h
    have h0 : evObs () false = evObs () true := congrFun (congrFun h []) ()
    simp [evObs] at h0

/-! ## 4. Separation: Trace Equivalence vs. Branching / Adaptive Equivalence -/

/-- Actions for the classic CCS branching-vs-trace counterexample `a.(b + c)` vs `a.b + a.c`. -/
inductive CCSAct | a | b | c deriving DecidableEq

/-- States for `p = a.(b + c)` (`p0 → p1 → done`) and `q = a.b + a.c` (`q0 → qB/qC → done`). -/
inductive CCSState | p0 | p1 | q0 | qB | qC | done deriving DecidableEq

def ccsStep : CCSState → CCSAct → CCSState → Prop
  | .p0, .a, .p1 => True
  | .p1, .b, .done => True
  | .p1, .c, .done => True
  | .q0, .a, .qB => True
  | .q0, .a, .qC => True
  | .qB, .b, .done => True
  | .qC, .c, .done => True
  | _, _, _ => False

inductive HasTrace (R : CCSState → CCSAct → CCSState → Prop) : CCSState → List CCSAct → Prop where
  | nil (s : CCSState) : HasTrace R s []
  | cons {s s' : CCSState} {act : CCSAct} {w : List CCSAct} :
      R s act s' → HasTrace R s' w → HasTrace R s (act :: w)

/-- Branching/refusal property: after every `a`-move, BOTH `b` and `c` remain enabled. -/
def afterABothBC (s : CCSState) : Prop :=
  ∀ s', ccsStep s .a s' → (∃ t, ccsStep s' .b t) ∧ (∃ t, ccsStep s' .c t)

/-- `p0 = a.(b + c)` and `q0 = a.b + a.c` have identical finite trace sets, yet `p0` satisfies
the branching obligation `afterABothBC` while `q0` fails it (opponent chooses `qB`, refusing `c`). -/
theorem trace_eq_weaker_than_branching_eq :
    (∀ w : List CCSAct, HasTrace ccsStep .p0 w ↔ HasTrace ccsStep .q0 w) ∧
    afterABothBC .p0 ∧ ¬ afterABothBC .q0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    constructor
    · intro hp
      cases hp with
      | nil => exact HasTrace.nil _
      | cons hstep hrest =>
        rename_i s' act w'
        cases act <;> cases s' <;> simp [ccsStep] at hstep
        cases hrest with
        | nil => exact HasTrace.cons (s' := .qB) trivial (HasTrace.nil _)
        | cons h2 hrest2 =>
          rename_i s2 act2 w2
          cases act2 <;> cases s2 <;> simp [ccsStep] at h2
          · cases hrest2 with
            | nil => exact HasTrace.cons (s' := .qB) trivial (HasTrace.cons (s' := .done) trivial (HasTrace.nil _))
            | cons h3 _ =>
              rename_i s3 act3 _
              cases act3 <;> cases s3 <;> simp [ccsStep] at h3
          · cases hrest2 with
            | nil => exact HasTrace.cons (s' := .qC) trivial (HasTrace.cons (s' := .done) trivial (HasTrace.nil _))
            | cons h3 _ =>
              rename_i s3 act3 _
              cases act3 <;> cases s3 <;> simp [ccsStep] at h3
    · intro hq
      cases hq with
      | nil => exact HasTrace.nil _
      | cons hstep hrest =>
        rename_i s' act w'
        cases act <;> cases s' <;> simp [ccsStep] at hstep
        · cases hrest with
          | nil => exact HasTrace.cons (s' := .p1) trivial (HasTrace.nil _)
          | cons h2 hrest2 =>
            rename_i s2 act2 w2
            cases act2 <;> cases s2 <;> simp [ccsStep] at h2
            cases hrest2 with
            | nil => exact HasTrace.cons (s' := .p1) trivial (HasTrace.cons (s' := .done) trivial (HasTrace.nil _))
            | cons h3 _ =>
              rename_i s3 act3 _
              cases act3 <;> cases s3 <;> simp [ccsStep] at h3
        · cases hrest with
          | nil => exact HasTrace.cons (s' := .p1) trivial (HasTrace.nil _)
          | cons h2 hrest2 =>
            rename_i s2 act2 w2
            cases act2 <;> cases s2 <;> simp [ccsStep] at h2
            cases hrest2 with
            | nil => exact HasTrace.cons (s' := .p1) trivial (HasTrace.cons (s' := .done) trivial (HasTrace.nil _))
            | cons h3 _ =>
              rename_i s3 act3 _
              cases act3 <;> cases s3 <;> simp [ccsStep] at h3
  · intro s' hstep
    cases s' <;> simp [ccsStep] at hstep
    exact ⟨⟨.done, trivial⟩, ⟨.done, trivial⟩⟩
  · intro hq
    have h := hq .qB trivial
    rcases h.2 with ⟨t, ht⟩
    cases t <;> cases ht

/-! ## 5. Choice-Free Effective Finite Moore Minimization & Distinguishing Word Finder -/

section EffectiveMoore

variable {n m q : ℕ} {Ans : Fin q → Type*} [∀ i, DecidableEq (Ans i)]

/-- Choice-free Boolean decision procedure for `MooreEquivalent` at horizon `k` over `Fin n`. -/
def mooreEquivBool (step : Fin n → Fin m → Fin n)
    (obs : (i : Fin q) → Fin n → Ans i) : ℕ → Fin n → Fin n → Bool
  | 0, s₁, s₂ => (List.finRange q).all fun i => decide (obs i s₁ = obs i s₂)
  | k + 1, s₁, s₂ =>
      mooreEquivBool step obs 0 s₁ s₂ &&
      (List.finRange m).all fun a => mooreEquivBool step obs k (step s₁ a) (step s₂ a)

/-- Exact soundness and completeness of `mooreEquivBool` against `TaskRelativeMemory.MooreEquivalent`. -/
theorem mooreEquivBool_iff_mooreEquivalent (step : Fin n → Fin m → Fin n)
    (obs : (i : Fin q) → Fin n → Ans i) (k : ℕ) (s₁ s₂ : Fin n) :
    mooreEquivBool step obs k s₁ s₂ = true ↔ MooreEquivalent step obs k s₁ s₂ := by
  induction k generalizing s₁ s₂ with
  | zero =>
    rw [mooreEquivBool, mooreEquivalent_zero, List.all_eq_true]
    simp [List.mem_finRange]
  | succ k ih =>
    rw [mooreEquivBool, Bool.and_eq_true, mooreEquivalent_succ]
    have h0 : mooreEquivBool step obs 0 s₁ s₂ = true ↔ ∀ i, obs i s₁ = obs i s₂ := by
      rw [mooreEquivBool, List.all_eq_true]
      simp [List.mem_finRange]
    rw [h0, List.all_eq_true]
    constructor
    · rintro ⟨hnow, hnext⟩
      refine ⟨hnow, fun a => (ih (step s₁ a) (step s₂ a)).mp (hnext a (List.mem_finRange a))⟩
    · rintro ⟨hnow, hnext⟩
      refine ⟨hnow, fun a _ => (ih (step s₁ a) (step s₂ a)).mpr (hnext a)⟩

/-- Choice-free effective distinguishing-word finder: returns `some (w, i)` with `w.length ≤ k`
and `obs i (w.foldl step s₁) ≠ obs i (w.foldl step s₂)` iff `s₁` and `s₂` are not `k`-Moore
equivalent. -/
def findFirstDiffQuery (obs : (i : Fin q) → Fin n → Ans i) (s₁ s₂ : Fin n) : Option (Fin q) :=
  (List.finRange q).find? fun i => decide (obs i s₁ ≠ obs i s₂)

def findDistinguishingWord (step : Fin n → Fin m → Fin n)
    (obs : (i : Fin q) → Fin n → Ans i) : ℕ → Fin n → Fin n → Option (List (Fin m) × Fin q)
  | 0, s₁, s₂ => (findFirstDiffQuery obs s₁ s₂).map fun i => ([], i)
  | k + 1, s₁, s₂ =>
      match findFirstDiffQuery obs s₁ s₂ with
      | some i => some ([], i)
      | none =>
          (List.finRange m).findSome? fun a =>
            (findDistinguishingWord step obs k (step s₁ a) (step s₂ a)).map fun (w, i) =>
              (a :: w, i)

theorem findFirstDiffQuery_some {obs : (i : Fin q) → Fin n → Ans i} {s₁ s₂ : Fin n} {i : Fin q}
    (h : findFirstDiffQuery obs s₁ s₂ = some i) : obs i s₁ ≠ obs i s₂ := by
  unfold findFirstDiffQuery at h
  have hp := List.find?_some h
  simpa using hp

theorem findFirstDiffQuery_none {obs : (i : Fin q) → Fin n → Ans i} {s₁ s₂ : Fin n}
    (h : findFirstDiffQuery obs s₁ s₂ = none) : ∀ i, obs i s₁ = obs i s₂ := by
  unfold findFirstDiffQuery at h
  intro i
  have hp := List.find?_eq_none.mp h i (List.mem_finRange i)
  simpa using hp

/-- Soundness of `findDistinguishingWord`: any returned `(w, i)` has length `≤ k` and genuinely
separates `s₁` from `s₂`. -/
theorem findDistinguishingWord_sound (step : Fin n → Fin m → Fin n)
    (obs : (i : Fin q) → Fin n → Ans i) (k : ℕ) (s₁ s₂ : Fin n)
    {w : List (Fin m)} {i : Fin q}
    (h : findDistinguishingWord step obs k s₁ s₂ = some (w, i)) :
    w.length ≤ k ∧ obs i (w.foldl step s₁) ≠ obs i (w.foldl step s₂) := by
  induction k generalizing s₁ s₂ w i with
  | zero =>
    unfold findDistinguishingWord at h
    cases hf : findFirstDiffQuery obs s₁ s₂ with
    | none => simp [hf] at h
    | some i₀ =>
      simp [hf] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨le_rfl, findFirstDiffQuery_some hf⟩
  | succ k ih =>
    unfold findDistinguishingWord at h
    cases hf : findFirstDiffQuery obs s₁ s₂ with
    | some i₀ =>
      simp [hf] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨Nat.zero_le _, findFirstDiffQuery_some hf⟩
    | none =>
      simp only [hf] at h
      rw [List.findSome?_eq_some_iff] at h
      rcases h with ⟨l₁, a, l₂, _, hmap, _⟩
      cases hrec : findDistinguishingWord step obs k (step s₁ a) (step s₂ a) with
      | none => simp [hrec] at hmap
      | some p =>
        simp [hrec] at hmap
        rcases p with ⟨w', i'⟩
        rcases hmap with ⟨rfl, rfl⟩
        obtain ⟨hlen, hneq⟩ := ih (step s₁ a) (step s₂ a) hrec
        exact ⟨Nat.succ_le_succ hlen, hneq⟩

/-- Completeness of `findDistinguishingWord`: whenever `s₁` and `s₂` are not `k`-Moore
equivalent, an explicit witness `(w, i)` is found. -/
theorem findDistinguishingWord_complete (step : Fin n → Fin m → Fin n)
    (obs : (i : Fin q) → Fin n → Ans i) (k : ℕ) (s₁ s₂ : Fin n)
    (hneq : ¬ MooreEquivalent step obs k s₁ s₂) :
    ∃ w i, findDistinguishingWord step obs k s₁ s₂ = some (w, i) := by
  induction k generalizing s₁ s₂ with
  | zero =>
    unfold findDistinguishingWord
    cases hf : findFirstDiffQuery obs s₁ s₂ with
    | some i => exact ⟨[], i, by simp⟩
    | none =>
      exfalso
      exact hneq ((mooreEquivalent_zero step obs).mpr (findFirstDiffQuery_none hf))
  | succ k ih =>
    unfold findDistinguishingWord
    cases hf : findFirstDiffQuery obs s₁ s₂ with
    | some i => exact ⟨[], i, by simp⟩
    | none =>
      have hnow := findFirstDiffQuery_none hf
      have hex : ∃ a : Fin m, ¬ MooreEquivalent step obs k (step s₁ a) (step s₂ a) := by
        by_contra hall
        push Not at hall
        exact hneq ((mooreEquivalent_succ step obs).mpr ⟨hnow, hall⟩)
      rcases hex with ⟨a₀, ha₀⟩
      obtain ⟨w₀, i₀, hw₀⟩ := ih (step s₁ a₀) (step s₂ a₀) ha₀
      have hne_none :
          (List.finRange m).findSome? (fun a =>
            (findDistinguishingWord step obs k (step s₁ a) (step s₂ a)).map fun (w, i) =>
              (a :: w, i)) ≠ none := by
        intro hnone
        have hmem := (List.findSome?_eq_none_iff.mp hnone) a₀ (List.mem_finRange a₀)
        simp [hw₀] at hmem
      cases hres : (List.finRange m).findSome? (fun a =>
          (findDistinguishingWord step obs k (step s₁ a) (step s₂ a)).map fun (w, i) =>
            (a :: w, i)) with
      | none => exact absurd hres hne_none
      | some p => exact ⟨p.1, p.2, by simp⟩

/-- Canonical minimal representative of `s : Fin n` in the `k`-Moore partition: the smallest
`j : Fin n` that is `k`-Moore equivalent to `s`. -/
def mooreCanonicalRep (step : Fin n → Fin m → Fin n)
    (obs : (i : Fin q) → Fin n → Ans i) (k : ℕ) (s : Fin n) : Fin n :=
  ((List.finRange n).find? fun j => mooreEquivBool step obs k s j).getD s

theorem mooreCanonicalRep_equiv (step : Fin n → Fin m → Fin n)
    (obs : (i : Fin q) → Fin n → Ans i) (k : ℕ) (s : Fin n) :
    MooreEquivalent step obs k s (mooreCanonicalRep step obs k s) := by
  unfold mooreCanonicalRep
  cases hf : (List.finRange n).find? (fun j => mooreEquivBool step obs k s j) with
  | none =>
    simp
    exact (mooreSetoid step obs k).refl s
  | some j =>
    simp only [Option.getD_some]
    exact (mooreEquivBool_iff_mooreEquivalent step obs k s j).mp (List.find?_some hf)

theorem mooreCanonicalRep_eq_iff (step : Fin n → Fin m → Fin n)
    (obs : (i : Fin q) → Fin n → Ans i) (k : ℕ) (s₁ s₂ : Fin n) :
    mooreCanonicalRep step obs k s₁ = mooreCanonicalRep step obs k s₂ ↔
      MooreEquivalent step obs k s₁ s₂ := by
  constructor
  · intro heq
    have h1 := mooreCanonicalRep_equiv step obs k s₁
    have h2 := mooreCanonicalRep_equiv step obs k s₂
    rw [heq] at h1
    exact (mooreSetoid step obs k).trans h1 ((mooreSetoid step obs k).symm h2)
  · intro heq
    unfold mooreCanonicalRep
    have hcongr : (fun j => mooreEquivBool step obs k s₁ j) =
        (fun j => mooreEquivBool step obs k s₂ j) := by
      funext j
      apply Bool.eq_iff_iff.mpr
      rw [mooreEquivBool_iff_mooreEquivalent, mooreEquivBool_iff_mooreEquivalent]
      exact ⟨fun h => (mooreSetoid step obs k).trans ((mooreSetoid step obs k).symm heq) h,
             fun h => (mooreSetoid step obs k).trans heq h⟩
    rw [hcongr]
    have hex : ∃ j ∈ List.finRange n, mooreEquivBool step obs k s₂ j = true :=
      ⟨s₂, List.mem_finRange s₂,
        (mooreEquivBool_iff_mooreEquivalent step obs k s₂ s₂).mpr ((mooreSetoid step obs k).refl s₂)⟩
    cases hf : (List.finRange n).find? (fun j => mooreEquivBool step obs k s₂ j) with
    | none =>
      rcases hex with ⟨j, hj, htrue⟩
      exact absurd htrue (by simpa using List.find?_eq_none.mp hf j hj)
    | some j => rfl

end EffectiveMoore

/-! ## 6. Accuracy Contracts, Guarded Evidence Acquisition, Non-Transitivity & Block Cover -/

/-- Consumer action built on `ApproximateRetraction.thresholdGuard`: commits only when certified
safe and requests more evidence when an enclosure straddles the decision threshold. -/
inductive GuardedAction where
  | commitAbove
  | commitBelow
  | acquireEvidence
  deriving DecidableEq

def guardedAction {α : Type*} [LinearOrder α] (θ lo hi : α) : GuardedAction :=
  match thresholdGuard θ lo hi with
  | .above => .commitAbove
  | .below => .commitBelow
  | .undecided => .acquireEvidence

/-- Soundness of `guardedAction`: false certification is strictly impossible. -/
theorem guardedAction_no_false_commit {α : Type*} [LinearOrder α] {θ lo hi x : α}
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    (guardedAction θ lo hi = .commitAbove → θ ≤ x) ∧
    (guardedAction θ lo hi = .commitBelow → x < θ) := by
  obtain ⟨hab, hbl⟩ := thresholdGuard_sound (θ := θ) hlo hhi
  unfold guardedAction
  cases hg : thresholdGuard θ lo hi with
  | above => exact ⟨(fun _ => hab hg), (fun h => by cases h)⟩
  | below => exact ⟨(fun h => by cases h), (fun _ => hbl hg)⟩
  | undecided => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- `guardedAction` requests more evidence iff the certified enclosure straddles `θ`. -/
theorem guardedAction_straddle_acquires {α : Type*} [LinearOrder α] {θ lo hi : α} :
    guardedAction θ lo hi = .acquireEvidence ↔ lo < θ ∧ θ ≤ hi := by
  rw [← thresholdGuard_undecided_iff]
  unfold guardedAction
  cases thresholdGuard θ lo hi <;> simp

/-- Zero-width exact readings NEVER abstain (`"always unknown"` cannot win on exact evidence). -/
theorem guardedAction_zero_width_no_abstention {α : Type*} [LinearOrder α] (θ x : α) :
    guardedAction θ x x ≠ .acquireEvidence := by
  intro h
  have hu := (guardedAction_straddle_acquires (θ := θ)).mp h
  exact lt_irrefl x (hu.1.trans_le hu.2)

/-- **Non-transitivity & pairwise compatibility failure:**
The three allowed-action sets `{0,1}`, `{1,2}`, `{0,2}` are pairwise compatible (every pair
shares a valid action), yet NO single action satisfies all three simultaneously! -/
theorem pairwise_compat_no_common_choice :
    let A : Finset (Fin 3) := {0, 1}
    let B : Finset (Fin 3) := {1, 2}
    let C : Finset (Fin 3) := {0, 2}
    (A ∩ B).Nonempty ∧ (B ∩ C).Nonempty ∧ (A ∩ C).Nonempty ∧ (A ∩ B ∩ C = ∅) := by
  decide

/-- A set-valued accuracy contract specifies, for each state `s`, the allowed actions `Allowed s`.
A block memory `block : S → B` is jointly realizable and update-stable when every block carries
a common allowed action and updates cleanly under every input. -/
structure JointRealizableBlockPolicy (S E B Act : Type*) (step : S → E → S)
    (Allowed : S → Set Act) where
  block : S → B
  upd : B → E → B
  choose : B → Act
  update_comm : ∀ s e, upd (block s) e = block (step s e)
  joint_valid : ∀ s, choose (block s) ∈ Allowed s

/-- Any jointly realizable, update-stable block policy picks an allowed action after EVERY
finite sequence of future inputs without consulting the source again. -/
theorem JointRealizableBlockPolicy.all_futures_valid {S E B Act : Type*}
    {step : S → E → S} {Allowed : S → Set Act}
    (P : JointRealizableBlockPolicy S E B Act step Allowed)
    (s : S) (w : List E) :
    P.choose (w.foldl P.upd (P.block s)) ∈ Allowed (w.foldl step s) := by
  have hfold : ∀ (w : List E) (x : S), w.foldl P.upd (P.block x) = P.block (w.foldl step x) := by
    intro w
    induction w with
    | nil => intro x; rfl
    | cons e rest ih =>
      intro x
      simp only [List.foldl_cons, P.update_comm]
      exact ih (step x e)
  rw [hfold]
  exact P.joint_valid (w.foldl step s)

/-- Decidable check for whether a partition `block : Fin n → Fin k` admits a joint action
choice `choose : Fin k → Fin a` satisfying `Allowed : Fin n → Finset (Fin a)`. -/
def isValidJointBlockCover {n k a : ℕ} (Allowed : Fin n → Finset (Fin a))
    (block : Fin n → Fin k) (choose : Fin k → Fin a) : Bool :=
  (List.finRange n).all fun s => decide (choose (block s) ∈ Allowed s)

theorem isValidJointBlockCover_iff {n k a : ℕ} (Allowed : Fin n → Finset (Fin a))
    (block : Fin n → Fin k) (choose : Fin k → Fin a) :
    isValidJointBlockCover Allowed block choose = true ↔
      ∀ s : Fin n, choose (block s) ∈ Allowed s := by
  rw [isValidJointBlockCover, List.all_eq_true]
  simp [List.mem_finRange]

/-- **Counterexample to greedy block merging:**
On 4 states with allowed action sets `S₀ = {0,1}`, `S₁ = {1,2}`, `S₂ = {0}`, `S₃ = {2}`:
1. A greedy merge combining `{0, 1}` first (valid via action `1`) makes it IMPOSSIBLE to cover
   all 4 states in 2 blocks (so greedy uses 3 blocks);
2. Yet an exact 2-block cover exists (`{0, 2} ↦ 0`, `{1, 3} ↦ 2`), and 1 block is impossible. -/
def greedyAllowed : Fin 4 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {0}
  | 3 => {2}

theorem greedy_merge_suboptimal_counterexample :
    -- 1. Any valid 2-block cover MUST put 0 and 1 in DIFFERENT blocks (so greedy merging {0,1} fails!)
    (∀ (block : Fin 4 → Fin 2) (choose : Fin 2 → Fin 3),
      isValidJointBlockCover greedyAllowed block choose = true → block 0 ≠ block 1) ∧
    -- 2. A valid 2-block cover exists ({0,2} and {1,3})
    (∃ (block : Fin 4 → Fin 2) (choose : Fin 2 → Fin 3),
      isValidJointBlockCover greedyAllowed block choose = true) ∧
    -- 3. No 1-block cover exists
    (∀ (block : Fin 4 → Fin 1) (choose : Fin 1 → Fin 3),
      isValidJointBlockCover greedyAllowed block choose = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro block choose hvalid h01
    rw [isValidJointBlockCover_iff] at hvalid
    have h0 := hvalid 0
    have h1 := hvalid 1
    have h2 := hvalid 2
    have h3 := hvalid 3
    rw [h01] at h0
    -- choose (block 1) ∈ {0,1} ∩ {1,2} = {1}
    have hc1 : choose (block 1) = 1 := by
      simp [greedyAllowed] at h0 h1
      omega
    have hc2 : choose (block 2) = 0 := by simpa [greedyAllowed] using h2
    have hc3 : choose (block 3) = 2 := by simpa [greedyAllowed] using h3
    -- Now block 1, block 2, block 3 must all be distinct in Fin 2 — contradiction!
    have h12 : block 1 ≠ block 2 := fun h => by rw [h, hc2] at hc1; cases hc1
    have h13 : block 1 ≠ block 3 := fun h => by rw [h, hc3] at hc1; cases hc1
    have h23 : block 2 ≠ block 3 := fun h => by rw [h, hc3] at hc2; cases hc2
    have h12 : (block 1).val ≠ (block 2).val := fun h => h12 (Fin.ext h)
    have h13 : (block 1).val ≠ (block 3).val := fun h => h13 (Fin.ext h)
    have h23 : (block 2).val ≠ (block 3).val := fun h => h23 (Fin.ext h)
    have hb1 := (block 1).isLt
    have hb2 := (block 2).isLt
    have hb3 := (block 3).isLt
    omega
  · refine ⟨fun i => if i = 0 ∨ i = 2 then 0 else 1, fun b => if b = 0 then 0 else 2, ?_⟩
    decide
  · intro block choose
    by_contra h
    have ht : isValidJointBlockCover greedyAllowed block choose = true := by
      cases hval : isValidJointBlockCover greedyAllowed block choose <;> simp_all
    rw [isValidJointBlockCover_iff] at ht
    have h2 := ht 2
    have h3 := ht 3
    have hb : block 2 = block 3 := Subsingleton.elim _ _
    rw [hb] at h2
    simp [greedyAllowed] at h2 h3
    omega

end Mettapedia.Logic.SaturatedModels.RevisableMemory
