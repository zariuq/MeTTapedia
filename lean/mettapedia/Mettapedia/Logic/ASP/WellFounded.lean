module

public import Mettapedia.Logic.ASP.Checker
public import Mettapedia.Logic.ASP.Approximation
public import Mettapedia.GSLT.OpenEnded.PrologContrasts

/-!
# Approximation fixpoint theory for normal programs

The generic algebra of `Approximation`, instantiated to a program `P` over the
lattice `Set A`.

## Fitting's four-valued operator

`Program.fitting P` sends a pair `(x, y)` (certainly true, possibly true) to
`(step P x y, step P y x)`: a head is certainly true when some rule's positive
body is certainly true and its negated atoms are certainly false, and possibly
true when some rule's body is possibly true. It is a symmetric approximator
(`fitting_symmetric`) of the two-valued operator `M ↦ step P M M`
(`fitting_approximates`). Its lower operator at `y` is the reduct operator
(`stableLower_fitting`), so:

* its exact fixpoints are the supported models (`fitting_exact_fixed_iff`);
* its exact stable fixpoints are the Gelfond–Lifschitz stable models of
  `Kernel` (`stable_iff_isStableFixpoint`);
* its Kripke–Kleene fixpoint approximates every supported model
  (`kripkeKleeneModel_approximates`), and is the least evidence state of
  `PrologContrasts.evidenceStep` with every definition complete
  (`leastEvidence_eq_kripkeKleeneModel`);
* its well-founded fixpoint approximates every stable model
  (`wellFoundedModel_approximates`). This is the solver's sound preprocessing:
  atoms below the lower bound can be set true and atoms outside the upper bound
  false without losing a stable model. Both fixpoints are consistent; an exact
  well-founded fixpoint is the unique stable model
  (`stable_iff_of_wellFoundedModel_eq`).

## The well-founded model by unfounded sets

Van Gelder, Ross and Schlipf define the well-founded model over partial
interpretations `(T, F)` (atoms true, atoms false), ordered by knowledge. A set
`U` is **unfounded** with respect to `(T, F)` when every rule for an atom of `U`
has a body false in `(T, F)` or a positive body atom in `U` (`Unfounded`).
Unfounded sets are closed under unions (`unfounded_sUnion`), so there is a
greatest one (`greatestUnfounded`). Their operator `W_P(T, F) = (T_P(T, F),
U_P(T, F))` is monotone (`vgrs`), and its least fixed point (`vgrsModel`) is the
well-founded fixpoint of Fitting's operator, read as true and false atoms
(`vgrsModel_eq`). The proof is two prefixed points: the well-founded fixpoint is
a prefixed point of `W_P`, and the least fixed point of `W_P` is a prefixed
point of the stable operator.

## Computed

`Program.kripkeKleeneFin` and `Program.wellFoundedFin` iterate the two operators
on pairs of finite sets, from `(∅, heads)`, `2 · |heads|` times; that many steps
reach the fixed point (a strictly increasing measure bounded by `2 · |heads|`),
and the results are the two fixpoints (`coe_kripkeKleeneFin`,
`coe_wellFoundedFin`).

Reference: Denecker, Marek and Truszczyński, "Approximations, stable operators,
well-founded fixpoints and applications in nonmonotonic reasoning" (2000);
Van Gelder, Ross and Schlipf, "The well-founded semantics for general logic
programs" (JACM 1991).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.ASP

open AFT AFT.Approx OrderDual

universe u

variable {A : Type u}

namespace Program

variable (P : Program A)

/-- **Fitting's four-valued immediate-consequence operator** on pairs (certainly true,
possibly true). -/
def fitting : Approx (Set A) →o Approx (Set A) where
  toFun p := mk (P.step p.lower p.upper) (P.step p.upper p.lower)
  monotone' _ _ h := ⟨P.step_mono h.1 h.2, P.step_mono h.2 h.1⟩

@[simp] theorem fitting_lower (p : Approx (Set A)) : (P.fitting p).lower = P.step p.lower p.upper := rfl
@[simp] theorem fitting_upper (p : Approx (Set A)) : (P.fitting p).upper = P.step p.upper p.lower := rfl

theorem fitting_symmetric : IsSymmetric P.fitting := fun _ _ => rfl

theorem fitting_approximates : Approximates P.fitting fun M => P.step M M := fun _ => rfl

theorem stableLower_fitting (y : Set A) : stableLower P.fitting y = P.glOp y := rfl

theorem stableUpper_fitting (x : Set A) : stableUpper P.fitting x = P.glOp x :=
  stableUpper_eq P.fitting_symmetric x

/-- The stable operator of Fitting's operator is the alternating Gelfond–Lifschitz operator. -/
theorem stableOp_fitting (p : Approx (Set A)) :
    stableOp P.fitting p = mk (P.glOp p.upper) (P.glOp p.lower) :=
  Approx.ext rfl (P.stableUpper_fitting _)

/-- Exact fixpoints of Fitting's operator are the supported models. -/
theorem fitting_exact_fixed_iff (M : Set A) : P.fitting (exact M) = exact M ↔ P.Supported M :=
  ⟨fun h => congrArg Approx.lower h, fun h => Approx.ext h h⟩

/-- **Exact stable fixpoints are the stable models.** -/
theorem stable_iff_isStableFixpoint (M : Set A) : P.Stable M ↔ IsStableFixpoint P.fitting (exact M) := by
  rw [isStableFixpoint_exact_iff_symm P.fitting_symmetric, stableLower_fitting, Stable, eq_comm]

/-- The Kripke–Kleene model: the least precise fixpoint of Fitting's operator. -/
def kripkeKleeneModel : Approx (Set A) := kripkeKleene P.fitting

/-- The well-founded model: the least precise fixpoint of the stable operator. -/
def wellFoundedModel : Approx (Set A) := wellFounded P.fitting

theorem kripkeKleeneModel_approximates {M : Set A} (h : P.Supported M) :
    P.kripkeKleeneModel.lower ⊆ M ∧ M ⊆ P.kripkeKleeneModel.upper :=
  le_exact_iff.mp (kripkeKleene_le_fixed ((P.fitting_exact_fixed_iff M).mpr h))

/-- **The well-founded model approximates every stable model.** -/
theorem wellFoundedModel_approximates {M : Set A} (h : P.Stable M) :
    P.wellFoundedModel.lower ⊆ M ∧ M ⊆ P.wellFoundedModel.upper :=
  le_exact_iff.mp (wellFounded_le ((P.stable_iff_isStableFixpoint M).mp h))

theorem kripkeKleeneModel_le_wellFoundedModel : P.kripkeKleeneModel ≤ P.wellFoundedModel :=
  kripkeKleene_le_wellFounded

theorem kripkeKleeneModel_consistent : P.kripkeKleeneModel.lower ⊆ P.kripkeKleeneModel.upper :=
  kripkeKleene_consistent P.fitting_symmetric

theorem wellFoundedModel_consistent : P.wellFoundedModel.lower ⊆ P.wellFoundedModel.upper :=
  wellFounded_consistent P.fitting_symmetric

/-- An exact well-founded model is the unique stable model. -/
theorem stable_iff_of_wellFoundedModel_eq {W : Set A} (h : P.wellFoundedModel = exact W) (M : Set A) :
    P.Stable M ↔ M = W := by
  rw [stable_iff_isStableFixpoint]
  exact exact_stable_iff_of_wellFounded_eq h M

/-- The bounds of the well-founded model are the Gelfond–Lifschitz revisions of each other. -/
theorem wellFoundedModel_lower : P.glOp P.wellFoundedModel.upper = P.wellFoundedModel.lower := by
  have := congrArg Approx.lower (wellFounded_isStableFixpoint (A := P.fitting))
  rw [stableOp_fitting] at this
  exact this

theorem wellFoundedModel_upper : P.glOp P.wellFoundedModel.lower = P.wellFoundedModel.upper := by
  have := congrArg Approx.upper (wellFounded_isStableFixpoint (A := P.fitting))
  rw [stableOp_fitting] at this
  exact this

/-- A change of representation may introduce auxiliary atoms. If every
reduct computes their values and agrees with the original reduct on
extended inputs, both well-founded bounds have those same extensions.
The range condition is on arbitrary inputs, including inconsistent
guesses about the auxiliaries. -/
theorem wellFoundedModel_extension {B : Type*} (Q : Program B)
    (e : Set A ↪o Set B) (commute : ∀ M, Q.glOp (e M) = e (P.glOp M))
    (cover : ∀ N, Q.glOp N ∈ Set.range e) :
    Q.wellFoundedModel =
      mk (e P.wellFoundedModel.lower) (e P.wellFoundedModel.upper) := by
  apply le_antisymm
  · apply OrderHom.lfp_le_fixed
    rw [stableOp_fitting, upper_mk, lower_mk, commute, commute,
      wellFoundedModel_lower, wellFoundedModel_upper]
  · obtain ⟨L, hL⟩ := cover Q.wellFoundedModel.upper
    obtain ⟨U, hU⟩ := cover Q.wellFoundedModel.lower
    rw [wellFoundedModel_lower] at hL
    rw [wellFoundedModel_upper] at hU
    have lu : P.glOp U = L := e.injective (by rw [← commute, hU, hL, wellFoundedModel_lower])
    have ul : P.glOp L = U := e.injective (by rw [← commute, hL, hU, wellFoundedModel_upper])
    have h : P.wellFoundedModel ≤ mk L U := by
      apply OrderHom.lfp_le_fixed
      rw [stableOp_fitting, upper_mk, lower_mk, lu, ul]
    rw [Approx.le_iff, lower_mk, upper_mk, ← hL, ← hU]
    exact ⟨e.monotone h.1, e.monotone (show U ≤ P.wellFoundedModel.upper from h.2)⟩

/-! ## Propagating certainty with a maintained support relation

Only the certain atoms have to grow. Given those atoms, the possible
ones are the least positive closure of the rules they have not defeated.
Adding certainties can only disable those rules. -/

/-- Take one positive step, allowing a negative premise only after
the entire support for its atom has been ruled out. -/
def supportedStep : Set A →o Set A where
  toFun T := P.step T (P.glOp T)
  monotone' _ _ h := P.step_mono h (P.glOp_anti h)

/-- The least fixed point on this single set recovers both bounds. -/
theorem supportedStep_lfp : P.supportedStep.lfp = P.wellFoundedModel.lower := by
  apply le_antisymm
  · apply OrderHom.lfp_le_fixed
    change P.step P.wellFoundedModel.lower (P.glOp P.wellFoundedModel.lower) = _
    rw [P.wellFoundedModel_upper, ← P.wellFoundedModel_lower]
    exact P.glOp_fixed _
  · let T := P.supportedStep.lfp
    have bound : P.wellFoundedModel ≤ mk T (P.glOp T) := by
      apply OrderHom.lfp_le
      rw [stableOp_fitting]
      refine ⟨?_, le_rfl⟩
      change P.glOp (P.glOp T) ⊆ T
      apply OrderHom.lfp_le_fixed
      exact P.supportedStep.map_lfp
    exact bound.1

/-- Any batch of enabled positive consequences is sound. A delayed
support update can overestimate the possible atoms without causing a
wrong conclusion. At quiescence we must use the exact support. -/
theorem supportedStep_batch {T U S : Set A} (safe : T ⊆ P.wellFoundedModel.lower)
    (cover : P.glOp T ⊆ U) (enabled : S ⊆ P.step T U) :
    T ∪ S ⊆ P.wellFoundedModel.lower ∧ P.glOp (T ∪ S) ⊆ U := by
  refine ⟨Set.union_subset safe ?_, (P.glOp_anti Set.subset_union_left).trans cover⟩
  rw [← P.supportedStep_lfp] at safe ⊢
  exact enabled.trans ((P.step_mono (Set.Subset.refl _) cover).trans
    (OrderHom.map_le_lfp P.supportedStep safe))

/-- When no rule can add a new certainty and support has caught up,
the remaining undecided atoms are exactly the well-founded gap. -/
theorem supportedStep_complete {T : Set A} (safe : T ⊆ P.wellFoundedModel.lower)
    (closed : P.step T (P.glOp T) ⊆ T) :
    T = P.wellFoundedModel.lower ∧ P.glOp T = P.wellFoundedModel.upper := by
  have eq : T = P.wellFoundedModel.lower := by
    rw [← P.supportedStep_lfp] at safe ⊢
    exact le_antisymm safe (OrderHom.lfp_le P.supportedStep closed)
  exact ⟨eq, eq.symm ▸ P.wellFoundedModel_upper⟩

/-! ## Completing a dependency-closed component

A component can be observed before its callers finish just when their
additional rules cannot alter the answers it reads. A sufficient
syntactic test is closure under both positive and negative premises.
The replacement theorem concerns the well-founded bounds, which carry
less information than a family of stable models.
-/

section Splitting

/-- All premises of rules defining members of the set stay in the set. -/
def Splitting (C : Set A) : Prop :=
  ∀ r ∈ P, r.head ∈ C → (∀ a ∈ r.pos, a ∈ C) ∧ (∀ a ∈ r.neg, a ∈ C)

/-- Retain all definitions of the selected atoms. -/
noncomputable def component (C : Set A) : Program A := by
  classical
  exact P.filter fun r => decide (r.head ∈ C)

theorem component_step (C I N : Set A) :
    (P.component C).step I N = P.step I N ∩ C := by
  classical
  ext a
  simp only [component, step, Set.mem_ofPred, List.mem_filter, decide_eq_true_eq, Set.mem_inter_iff]
  grind

variable {P} {C : Set A}

theorem Splitting.step (h : P.Splitting C) (I N : Set A) :
    (P.component C).step (I ∩ C) (N ∩ C) = P.step I N ∩ C := by
  rw [component_step]
  ext a
  constructor
  · rintro ⟨⟨r, hr, rfl, pos, neg⟩, inside⟩
    exact ⟨⟨r, hr, rfl, fun b hb => (pos b hb).1,
      fun b hb hn => neg b hb ⟨hn, (h r hr inside).2 b hb⟩⟩, inside⟩
  · rintro ⟨⟨r, hr, rfl, pos, neg⟩, inside⟩
    exact ⟨⟨r, hr, rfl, fun b hb => ⟨pos b hb, (h r hr inside).1 b hb⟩,
      fun b hb hn => neg b hb hn.1⟩, inside⟩

private theorem lfp_inter (f g : Set A →o Set A)
    (commute : ∀ X, g (X ∩ C) = f X ∩ C) : g.lfp = f.lfp ∩ C := by
  refine le_antisymm (OrderHom.lfp_le_fixed _ (by rw [commute, OrderHom.map_lfp])) ?_
  have subset : g.lfp ⊆ C := by
    have pre : g C ⊆ C := by
      simpa only [Set.univ_inter] using (commute Set.univ).subset.trans Set.inter_subset_right
    exact OrderHom.lfp_le _ pre
  have within : (g.lfp ∪ Cᶜ) ∩ C = g.lfp := by
    rw [Set.union_inter_distrib_right, Set.inter_eq_self_of_subset_left subset,
      Set.compl_inter_self, Set.union_empty]
  have pre : f.lfp ⊆ g.lfp ∪ Cᶜ := by
    apply OrderHom.lfp_le
    intro a ha
    by_cases hc : a ∈ C
    · left
      have inside : a ∈ f (g.lfp ∪ Cᶜ) ∩ C := ⟨ha, hc⟩
      rwa [← commute, within, OrderHom.map_lfp] at inside
    · exact Or.inr hc
  exact fun _ h => (pre h.1).resolve_right (fun out => out h.2)

theorem Splitting.glOp (h : P.Splitting C) (N : Set A) :
    (P.component C).glOp (N ∩ C) = P.glOp N ∩ C :=
  lfp_inter (P.reductOp N) ((P.component C).reductOp (N ∩ C)) (fun I => h.step I N)

theorem Splitting.wellFounded (h : P.Splitting C) :
    (P.component C).wellFoundedModel =
      mk (P.wellFoundedModel.lower ∩ C) (P.wellFoundedModel.upper ∩ C) := by
  have commute : ∀ X, (P.component C).supportedStep (X ∩ C) = P.supportedStep X ∩ C := by
    intro X
    change (P.component C).step (X ∩ C) ((P.component C).glOp (X ∩ C)) = _
    rw [h.glOp, h.step]
    rfl
  have lower := lfp_inter P.supportedStep (P.component C).supportedStep commute
  rw [supportedStep_lfp, supportedStep_lfp] at lower
  refine Approx.ext lower ?_
  rw [upper_mk, ← wellFoundedModel_upper, lower, h.glOp, wellFoundedModel_upper]

variable {Q : Program A}

/-- If two reducts agree inside the closed component and their rules
agree outside it, least support for the second is bounded by the first. -/
private theorem glOp_le_of_component (h : Q.Splitting C) (N : Set A)
    (outside : ∀ I, Q.step I N \ C ⊆ P.step I N \ C)
    (inside : P.glOp N ∩ C = Q.glOp N ∩ C) :
    Q.glOp N ⊆ P.glOp N := by
  apply OrderHom.lfp_le
  intro a ha
  by_cases hc : a ∈ C
  · have mem : a ∈ Q.step (P.glOp N) N ∩ C := ⟨ha, hc⟩
    rw [← h.step, inside, h.step, Q.glOp_fixed, ← inside] at mem
    exact mem.1
  · have mem := (outside _ ⟨ha, hc⟩).1
    rwa [P.glOp_fixed] at mem

private theorem glOp_eq_of_component (h : P.Splitting C) (h' : Q.Splitting C)
    (outside : ∀ I N, P.step I N \ C = Q.step I N \ C)
    (N : Set A) (inside : P.glOp N ∩ C = Q.glOp N ∩ C) :
    P.glOp N = Q.glOp N :=
  Set.Subset.antisymm
    (glOp_le_of_component h N (fun I => (outside I N).subset) inside.symm)
    (glOp_le_of_component h' N (fun I => (outside I N).symm.subset) inside)

private theorem wellFounded_le_of_component (h : P.Splitting C) (h' : Q.Splitting C)
    (outside : ∀ I N, P.step I N \ C = Q.step I N \ C)
    (same : (P.component C).wellFoundedModel = (Q.component C).wellFoundedModel) :
    P.wellFoundedModel ≤ Q.wellFoundedModel := by
  rw [h.wellFounded, h'.wellFounded] at same
  have lo : P.wellFoundedModel.lower ∩ C = Q.wellFoundedModel.lower ∩ C :=
    congrArg Approx.lower same
  have hi : P.wellFoundedModel.upper ∩ C = Q.wellFoundedModel.upper ∩ C :=
    congrArg Approx.upper same
  have fromLo := glOp_eq_of_component h h' outside Q.wellFoundedModel.lower (by
    rw [← h.glOp, ← lo, h.glOp, P.wellFoundedModel_upper, Q.wellFoundedModel_upper, hi])
  have fromHi := glOp_eq_of_component h h' outside Q.wellFoundedModel.upper (by
    rw [← h.glOp, ← hi, h.glOp, P.wellFoundedModel_lower, Q.wellFoundedModel_lower, lo])
  apply OrderHom.lfp_le_fixed
  rw [stableOp_fitting, fromLo, fromHi, Q.wellFoundedModel_lower, Q.wellFoundedModel_upper]
  rfl

/-- A caller observing well-founded truth can replace a closed component
by any other closed definition with the same two bounds. This includes
callers that use both positive and negative premises. -/
theorem Splitting.replace (h : P.Splitting C) (h' : Q.Splitting C)
    (outside : ∀ I N, P.step I N \ C = Q.step I N \ C)
    (same : (P.component C).wellFoundedModel = (Q.component C).wellFoundedModel) :
    P.wellFoundedModel = Q.wellFoundedModel :=
  le_antisymm (wellFounded_le_of_component h h' outside same)
    (wellFounded_le_of_component h' h (fun I N => (outside I N).symm) same.symm)

end Splitting

/-! ## Passing the undecided program to a stable model search

Keep rules whose heads are not yet certain and whose bodies are still
possible. Remove certain positive premises and impossible negative ones.
The translation commutes with the least model of each remaining reduct,
including when positive recursion has no external support.
-/

section Residual

/-- Eliminate decided literals, retaining the order of the remaining rules
and premises. -/
noncomputable def residual (T U : Set A) : Program A := by
  classical
  exact (P.filter fun r => decide (r.head ∉ T ∧ r.Holds U T)).map fun r =>
    { head := r.head, pos := r.pos.filter fun a => decide (a ∉ T),
      neg := r.neg.filter fun a => decide (a ∈ U) }

variable {T U : Set A}

/-- A rule retained by specialization can derive only an open atom when
the possible atoms are closed under the possible rules. -/
theorem residual_headSet (closed : P.step U T ⊆ U) :
    (P.residual T U).headSet ⊆ U \ T := by
  classical
  rintro a ⟨r, hr, rfl⟩
  simp only [residual, List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
  obtain ⟨s, ⟨hs, notTrue, holds⟩, rfl⟩ := hr
  exact ⟨closed ⟨s, hs, rfl, holds⟩, notTrue⟩

/-- Specializing a rule and then checking it gives precisely the open
consequences of checking it with the certain facts restored. -/
theorem residual_step (consistent : T ⊆ U) {I N : Set A} (pos : I ⊆ U) (neg : N ⊆ U) :
    (P.residual T U).step I N = P.step (T ∪ I) (T ∪ N) \ T := by
  classical
  ext a
  simp only [step, residual, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Set.mem_sdiff]
  constructor
  · rintro ⟨_, ⟨r, ⟨hr, notTrue, _, hn⟩, rfl⟩, rfl, hpos, hneg⟩
    refine ⟨⟨r, hr, rfl, ?_, ?_⟩, notTrue⟩
    · intro b hb
      by_cases h : b ∈ T
      · exact Or.inl h
      · exact Or.inr (hpos b (List.mem_filter.mpr ⟨hb, decide_eq_true h⟩))
    · rintro b hb (ht | hu)
      · exact hn b hb ht
      · exact hneg b (List.mem_filter.mpr ⟨hb, decide_eq_true (neg hu)⟩) hu
  · rintro ⟨⟨r, hr, rfl, holds⟩, notTrue⟩
    refine ⟨_, ⟨r, ⟨hr, notTrue, holds.mono (Set.union_subset consistent pos)
      Set.subset_union_left⟩, rfl⟩, rfl, ?_, ?_⟩
    · intro b hb
      obtain ⟨mem, outside⟩ := List.mem_filter.mp hb
      exact (holds.1 b mem).resolve_left (of_decide_eq_true outside)
    · intro b hb hn
      exact holds.2 b (List.mem_filter.mp hb).1 (Or.inr hn)

/-- For any consistent pair of mutually revising bounds, a reduct can be
solved exactly on the gap between them. The two inclusions use leastness,
not just the equations for a supported model. -/
theorem residual_glOp (consistent : T ⊆ U) (lower : P.glOp U = T) (upper : P.glOp T = U)
    {N : Set A} (possible : N ⊆ U) :
    (P.residual T U).glOp N = P.glOp (T ∪ N) \ T := by
  have above : T ⊆ P.glOp (T ∪ N) :=
    lower.ge.trans (P.glOp_anti (Set.union_subset consistent possible))
  have below : P.glOp (T ∪ N) ⊆ U := by
    exact (P.glOp_anti (show T ⊆ T ∪ N from Set.subset_union_left)).trans upper.le
  have left : (P.residual T U).glOp N ⊆ P.glOp (T ∪ N) \ T := by
    apply OrderHom.lfp_le
    rw [reductOp_apply, P.residual_step consistent (Set.sdiff_subset.trans below) possible,
      Set.union_sdiff_cancel above, P.glOp_fixed]
  have sub : (P.residual T U).glOp N ⊆ U := (left.trans Set.sdiff_subset).trans below
  have right : P.glOp (T ∪ N) ⊆ T ∪ (P.residual T U).glOp N := by
    apply OrderHom.lfp_le
    have eq := P.residual_step consistent sub possible
    rw [glOp_fixed] at eq
    intro a ha
    by_cases h : a ∈ T
    · exact Or.inl h
    · exact Or.inr (eq.symm.subset ⟨ha, h⟩)
  exact Set.Subset.antisymm left fun _ h => (right h.1).resolve_left h.2

/-- What is left after propagating well-founded consequences. -/
noncomputable def undecided : Program A :=
  P.residual P.wellFoundedModel.lower P.wellFoundedModel.upper

theorem undecided_headSet :
    P.undecided.headSet ⊆ P.wellFoundedModel.upper \ P.wellFoundedModel.lower := by
  apply P.residual_headSet
  exact (congrArg (fun U => P.step U P.wellFoundedModel.lower)
    P.wellFoundedModel_upper.symm).trans
      ((P.glOp_fixed _).trans P.wellFoundedModel_upper) |>.le

theorem undecided_glOp {N : Set A} (possible : N ⊆ P.wellFoundedModel.upper) :
    P.undecided.glOp N =
      P.glOp (P.wellFoundedModel.lower ∪ N) \ P.wellFoundedModel.lower :=
  P.residual_glOp P.wellFoundedModel_consistent P.wellFoundedModel_lower
    P.wellFoundedModel_upper possible

/-- Stable models correspond in both directions. Even a program with
no stable models can have some settled atoms. -/
theorem stable_iff_undecided (M : Set A) :
    P.Stable M ↔ ∃ N, P.undecided.Stable N ∧ M = P.wellFoundedModel.lower ∪ N := by
  constructor
  · intro h
    obtain ⟨lo, hi⟩ := P.wellFoundedModel_approximates h
    refine ⟨M \ P.wellFoundedModel.lower, ?_, (Set.union_sdiff_cancel lo).symm⟩
    rw [Stable, P.undecided_glOp (Set.sdiff_subset.trans hi), Set.union_sdiff_cancel lo, ← h]
  · rintro ⟨N, h, rfl⟩
    have sub := (Stable.subset_headSet _ h).trans P.undecided_headSet
    have hi := sub.trans Set.sdiff_subset
    have bound := P.glOp_anti (Set.union_subset P.wellFoundedModel_consistent hi)
    rw [P.wellFoundedModel_lower] at bound
    rw [Stable, P.undecided_glOp hi] at h
    exact (congrArg (fun S => P.wellFoundedModel.lower ∪ S) h).trans
      (Set.union_sdiff_cancel bound)

/-- Repeating the well-founded analysis on the residual settles no further
atom in the gap. -/
theorem undecided_bounds :
    P.undecided.wellFoundedModel.lower = ∅ ∧
    P.undecided.wellFoundedModel.upper =
      P.wellFoundedModel.upper \ P.wellFoundedModel.lower := by
  have upper := P.undecided_glOp (Set.empty_subset _)
  rw [Set.union_empty, P.wellFoundedModel_upper] at upper
  have lower := P.undecided_glOp (show P.wellFoundedModel.upper \ P.wellFoundedModel.lower
    ⊆ P.wellFoundedModel.upper from Set.sdiff_subset)
  rw [Set.union_sdiff_cancel P.wellFoundedModel_consistent, P.wellFoundedModel_lower,
      Set.sdiff_self] at lower
  have none : P.undecided.wellFoundedModel.lower = ∅ := by
    rw [← supportedStep_lfp]
    apply Set.eq_empty_of_subset_empty
    apply OrderHom.lfp_le
    change P.undecided.step ∅ (P.undecided.glOp ∅) ⊆ ∅
    rw [upper]
    have fixed := P.undecided.glOp_fixed (P.wellFoundedModel.upper \ P.wellFoundedModel.lower)
    rw [lower] at fixed
    exact fixed.le
  exact ⟨none, by rw [← wellFoundedModel_upper, none, upper]⟩

end Residual

/-! ## Unfounded sets and the operator of Van Gelder, Ross and Schlipf -/

/-- The body of `r` is true in the partial interpretation `(T, F)`. -/
def TrueIn (r : Rule A) (T F : Set A) : Prop := (∀ b ∈ r.pos, b ∈ T) ∧ ∀ b ∈ r.neg, b ∈ F

/-- The body of `r` is false in `(T, F)`: a positive atom is false or a negated atom is true. -/
def FalseIn (r : Rule A) (T F : Set A) : Prop := (∃ b ∈ r.pos, b ∈ F) ∨ ∃ b ∈ r.neg, b ∈ T

/-- **Unfounded set**: every rule for an atom of `U` has a body false in `(T, F)` or a positive
body atom in `U`. -/
def Unfounded (T F U : Set A) : Prop :=
  ∀ r ∈ P, r.head ∈ U → FalseIn r T F ∨ ∃ b ∈ r.pos, b ∈ U

theorem unfounded_sUnion {T F : Set A} {𝒰 : Set (Set A)} (h : ∀ U ∈ 𝒰, P.Unfounded T F U) :
    P.Unfounded T F (⋃₀ 𝒰) := by
  rintro r hr ⟨U, hU, head⟩
  rcases h U hU r hr head with false | ⟨b, hb, inU⟩
  · exact Or.inl false
  · exact Or.inr ⟨b, hb, U, hU, inU⟩

theorem unfounded_mono {T F T' F' U : Set A} (hT : T ⊆ T') (hF : F ⊆ F') (h : P.Unfounded T F U) :
    P.Unfounded T' F' U := by
  intro r hr head
  rcases h r hr head with (⟨b, hb, inF⟩ | ⟨b, hb, inT⟩) | inside
  · exact Or.inl (Or.inl ⟨b, hb, hF inF⟩)
  · exact Or.inl (Or.inr ⟨b, hb, hT inT⟩)
  · exact Or.inr inside

/-- The greatest unfounded set with respect to `(T, F)`. -/
def greatestUnfounded (T F : Set A) : Set A := ⋃₀ {U | P.Unfounded T F U}

theorem unfounded_greatestUnfounded (T F : Set A) : P.Unfounded T F (P.greatestUnfounded T F) :=
  P.unfounded_sUnion fun _ h => h

theorem subset_greatestUnfounded {T F U : Set A} (h : P.Unfounded T F U) : U ⊆ P.greatestUnfounded T F :=
  Set.subset_sUnion_of_mem h

/-- Heads of rules whose bodies are true in `(T, F)`. -/
def trueStep (T F : Set A) : Set A := {a | ∃ r ∈ P, r.head = a ∧ TrueIn r T F}

theorem trueStep_eq (T F : Set A) : P.trueStep T F = P.step T Fᶜ := by
  ext a
  simp only [trueStep, step, TrueIn, Rule.Holds, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]

/-- **The operator `W_P` of Van Gelder, Ross and Schlipf** on partial interpretations
(true atoms, false atoms), ordered by knowledge. -/
def vgrs : Set A × Set A →o Set A × Set A where
  toFun I := (P.trueStep I.1 I.2, P.greatestUnfounded I.1 I.2)
  monotone' I J h := by
    refine ⟨?_, ?_⟩
    · rintro a ⟨r, hr, head, pos, neg⟩
      exact ⟨r, hr, head, fun b hb => h.1 (pos b hb), fun b hb => h.2 (neg b hb)⟩
    · exact P.subset_greatestUnfounded (P.unfounded_mono h.1 h.2 (P.unfounded_greatestUnfounded _ _))

/-- The well-founded model of Van Gelder, Ross and Schlipf: true atoms and false atoms. -/
def vgrsModel : Set A × Set A := P.vgrs.lfp

/-- **The well-founded fixpoint is the well-founded model**: its lower bound is the set of true
atoms, and the complement of its upper bound is the greatest unfounded set reached. -/
theorem vgrsModel_eq : P.vgrsModel = (P.wellFoundedModel.lower, P.wellFoundedModel.upperᶜ) := by
  set W := P.wellFoundedModel
  rcases hTF : P.vgrsModel with ⟨T, F⟩
  have fixed : P.vgrs (T, F) = (T, F) := hTF ▸ OrderHom.map_lfp _
  have fixedT : P.trueStep T F = T := congrArg Prod.fst fixed
  have fixedF : P.greatestUnfounded T F = F := congrArg Prod.snd fixed
  -- The well-founded fixpoint, read as true and false atoms, is a prefixed point of `W_P`.
  have first : P.vgrsModel ≤ (W.lower, W.upperᶜ) := by
    apply OrderHom.lfp_le
    refine ⟨?_, ?_⟩
    · change P.trueStep W.lower W.upperᶜ ⊆ W.lower
      rw [trueStep_eq, compl_compl, ← P.wellFoundedModel_lower, P.glOp_fixed, P.wellFoundedModel_lower]
    · change P.greatestUnfounded W.lower W.upperᶜ ⊆ W.upperᶜ
      apply Set.sUnion_subset
      intro U unfounded
      have closed : P.glOp W.lower ⊆ P.glOp W.lower \ U := by
        apply OrderHom.lfp_le
        rintro a ⟨r, hr, rfl, pos, neg⟩
        refine ⟨P.glOp_fixed W.lower ▸ ⟨r, hr, rfl, fun b hb => (pos b hb).1, neg⟩, fun inU => ?_⟩
        rcases unfounded r hr inU with (⟨b, hb, outside⟩ | ⟨b, hb, inT⟩) | ⟨b, hb, inside⟩
        · rw [Set.mem_compl_iff, ← P.wellFoundedModel_upper] at outside
          exact outside (pos b hb).1
        · exact neg b hb inT
        · exact (pos b hb).2 inside
      intro a inU inUpper
      rw [← P.wellFoundedModel_upper] at inUpper
      exact (closed inUpper).2 inU
  -- The least fixed point of `W_P`, read as a pair of bounds, is a prefixed point of the
  -- stable operator.
  have second : W ≤ mk T Fᶜ := by
    apply OrderHom.lfp_le
    rw [stableOp_fitting]
    refine ⟨?_, ?_⟩
    · change P.glOp Fᶜ ⊆ T
      apply OrderHom.lfp_le_fixed
      rw [reductOp_apply, ← trueStep_eq, fixedT]
    · change Fᶜ ⊆ P.glOp T
      rw [Set.compl_subset_comm, ← fixedF]
      apply P.subset_greatestUnfounded
      intro r hr head
      by_contra neither
      simp only [not_or, FalseIn, not_exists, not_and] at neither
      obtain ⟨⟨_, notTrue⟩, notInside⟩ := neither
      apply head
      rw [← P.glOp_fixed T]
      refine ⟨r, hr, rfl, fun b hb => ?_, fun b hb inT => notTrue b hb inT⟩
      by_contra absent
      exact notInside b hb absent
  rw [hTF] at first
  have lowerEq : T = W.lower := le_antisymm first.1 second.1
  have upperEq : F = W.upperᶜ := le_antisymm first.2 (Set.compl_subset_comm.mp second.2)
  rw [lowerEq, upperEq]

/-! ## Fitting's operator is the evidence operator of `PrologContrasts` -/

/-- The rules of `P` as rules with sets of body atoms. -/
def ruleSet : Set (GSLT.OpenEnded.PrologContrasts.NormalRule A) :=
  {rule | ∃ r ∈ P, rule = ⟨r.head, {b | b ∈ r.pos}, {b | b ∈ r.neg}⟩}

/-- Pairs of bounds as (established, refuted) evidence: precision becomes knowledge. -/
def knowledgeIso : Approx (Set A) ≃o Set A × Set A where
  toFun p := (p.lower, p.upperᶜ)
  invFun q := mk q.1 q.2ᶜ
  left_inv p := Approx.ext rfl (compl_compl _)
  right_inv q := Prod.ext rfl (compl_compl _)
  map_rel_iff' := by
    intro p q
    change (p.lower ⊆ q.lower ∧ p.upperᶜ ⊆ q.upperᶜ) ↔ (p.lower ⊆ q.lower ∧ q.upper ⊆ p.upper)
    rw [Set.compl_subset_compl]

/-- **Kripke–Kleene is the least evidence state**: with every definition declared complete,
`PrologContrasts.leastEvidence` is the Kripke–Kleene model, read as established and refuted
atoms. -/
theorem leastEvidence_eq_kripkeKleeneModel :
    GSLT.OpenEnded.PrologContrasts.leastEvidence P.ruleSet Set.univ = knowledgeIso P.kripkeKleeneModel := by
  apply OrderIso.lfp_conj
  intro p
  apply Prod.ext
  · ext a
    simp only [GSLT.OpenEnded.PrologContrasts.evidenceStep, ruleSet, OrderHom.coe_mk, knowledgeIso,
      RelIso.coe_fn_mk, Equiv.coe_fn_mk, fitting_lower, step, Rule.Holds, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, head, pos, neg⟩
      exact ⟨r, hr, head, fun b hb => pos hb, fun b hb => neg hb⟩
    · rintro ⟨r, hr, head, pos, neg⟩
      exact ⟨_, ⟨r, hr, rfl⟩, head, fun b hb => pos b hb, fun b hb => neg b hb⟩
  · ext a
    change (a ∈ Set.univ ∧ ∀ rule ∈ P.ruleSet, rule.head = a →
        (∃ x ∈ rule.pos, x ∈ p.upperᶜ) ∨ ∃ x ∈ rule.neg, x ∈ p.lower) ↔ a ∈ (P.step p.upper p.lower)ᶜ
    constructor
    · rintro ⟨_, blocked⟩ ⟨r, hr, head, pos, neg⟩
      rcases blocked _ ⟨r, hr, rfl⟩ head with ⟨b, hb, outside⟩ | ⟨b, hb, inside⟩
      · exact outside (pos b hb)
      · exact neg b hb inside
    · intro unsupported
      refine ⟨Set.mem_univ a, ?_⟩
      rintro _ ⟨r, hr, rfl⟩ head
      by_contra neither
      simp only [not_or, not_exists, not_and] at neither
      exact unsupported ⟨r, hr, head, fun b hb => Classical.byContradiction fun out => neither.1 b hb out,
        fun b hb => neither.2 b hb⟩

/-! ## Computed Kripke–Kleene and well-founded models -/

section Computed

variable [DecidableEq A]

/-- Pairs of finite sets (certainly true, possibly true), ordered by precision. -/
abbrev FinApprox (A : Type u) := Finset A × (Finset A)ᵒᵈ

/-- The single-set iteration needs at most one strict increase per
distinct head. The last positive closure supplies the possible atoms. -/
theorem supportedStep_fin :
    let T := (fun I => P.stepFin I (P.lfpFin I))^[P.heads.card] ∅
    (↑T : Set A) = P.wellFoundedModel.lower ∧
      (↑(P.lfpFin T) : Set A) = P.wellFoundedModel.upper := by
  let f := fun I => P.stepFin I (P.lfpFin I)
  have comm (I : Finset A) : (↑(f I) : Set A) = P.supportedStep ↑I := by
    change (↑(P.stepFin I (P.lfpFin I)) : Set A) = P.step ↑I (P.glOp ↑I)
    rw [coe_stepFin, coe_lfpFin]
  have mono : Monotone f := by
    intro I J h
    rw [← Finset.coe_subset, comm, comm]
    exact P.supportedStep.monotone (Finset.coe_subset.mpr h)
  have fixed := Finset.iterate_card_fixed mono P.heads (fun I => P.stepFin_subset_heads I _)
  have lower := iterate_eq_lfp f P.supportedStep (fun I : Finset A => (↑I : Set A))
    comm (by simp) _ fixed
  rw [P.supportedStep_lfp] at lower
  change (↑(f^[P.heads.card] ∅) : Set A) = _ ∧ _
  refine ⟨lower, ?_⟩
  rw [coe_lfpFin, lower, P.wellFoundedModel_upper]

/-- The pair of sets of a finite pair. -/
def FinApprox.toApprox (q : FinApprox A) : Approx (Set A) := mk ↑q.1 ↑(ofDual q.2)

/-- One step of Fitting's operator, computed. -/
def fittingFin (q : FinApprox A) : FinApprox A :=
  (P.stepFin q.1 (ofDual q.2), toDual (P.stepFin (ofDual q.2) q.1))

/-- One step of the stable operator, computed: two least models of reducts. -/
def stableFin (q : FinApprox A) : FinApprox A := (P.lfpFin (ofDual q.2), toDual (P.lfpFin q.1))

/-- The least precise pair inside the head atoms. -/
def startFin : FinApprox A := (∅, toDual P.heads)

theorem fittingFin_mono : Monotone P.fittingFin := by
  intro p q h
  refine ⟨?_, ?_⟩
  · change P.stepFin p.1 (ofDual p.2) ⊆ P.stepFin q.1 (ofDual q.2)
    rw [← Finset.coe_subset, coe_stepFin, coe_stepFin]
    exact P.step_mono (Finset.coe_subset.mpr h.1) (Finset.coe_subset.mpr h.2)
  · change P.stepFin (ofDual q.2) q.1 ⊆ P.stepFin (ofDual p.2) p.1
    rw [← Finset.coe_subset, coe_stepFin, coe_stepFin]
    exact P.step_mono (Finset.coe_subset.mpr h.2) (Finset.coe_subset.mpr h.1)

theorem stableFin_mono : Monotone P.stableFin := by
  intro p q h
  refine ⟨?_, ?_⟩
  · change P.lfpFin (ofDual p.2) ⊆ P.lfpFin (ofDual q.2)
    rw [← Finset.coe_subset, coe_lfpFin, coe_lfpFin]
    exact P.glOp_anti (Finset.coe_subset.mpr h.2)
  · change P.lfpFin q.1 ⊆ P.lfpFin p.1
    rw [← Finset.coe_subset, coe_lfpFin, coe_lfpFin]
    exact P.glOp_anti (Finset.coe_subset.mpr h.1)

theorem toApprox_fittingFin (q : FinApprox A) : (P.fittingFin q).toApprox = P.fitting q.toApprox :=
  Approx.ext (P.coe_stepFin _ _) (P.coe_stepFin _ _)

theorem toApprox_stableFin (q : FinApprox A) :
    (P.stableFin q).toApprox = stableOp P.fitting q.toApprox := by
  rw [stableOp_fitting]
  exact Approx.ext (P.coe_lfpFin _) (P.coe_lfpFin _)

/-- The measure that strict precision steps inside the head atoms raise. -/
def measureFin (q : FinApprox A) : ℕ := q.1.card + (P.heads \ ofDual q.2).card

theorem measureFin_lt {p q : FinApprox A} (lt : p < q) (inside : ofDual p.2 ⊆ P.heads) :
    P.measureFin p < P.measureFin q := by
  obtain ⟨le, notGe⟩ := lt_iff_le_not_ge.mp lt
  have lower : p.1.card ≤ q.1.card := Finset.card_le_card le.1
  have upper : (P.heads \ ofDual p.2).card ≤ (P.heads \ ofDual q.2).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (subset_refl _) le.2)
  by_cases same : q.1 ⊆ p.1
  · have strict : ofDual q.2 ⊂ ofDual p.2 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨le.2, fun equal => notGe ⟨same, ?_⟩⟩
      change ofDual p.2 ⊆ ofDual q.2
      rw [equal]
    obtain ⟨a, inP, notQ⟩ := Finset.exists_of_ssubset strict
    have grows : (P.heads \ ofDual p.2).card < (P.heads \ ofDual q.2).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset_sdiff (subset_refl _) le.2, fun equal => ?_⟩
      have : a ∈ P.heads \ ofDual q.2 := Finset.mem_sdiff.mpr ⟨inside inP, notQ⟩
      rw [← equal] at this
      exact (Finset.mem_sdiff.mp this).2 inP
    unfold measureFin
    omega
  · have grows : p.1.card < q.1.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨le.1, fun equal => same (equal ▸ subset_refl _)⟩)
    unfold measureFin
    omega

theorem measureFin_le (q : FinApprox A) : P.measureFin q ≤ q.1.card + P.heads.card :=
  Nat.add_le_add_left (Finset.card_le_card Finset.sdiff_subset) _

/-- Iterating a monotone operator whose values lie in the head atoms, from `startFin`, reaches a
fixed point after `2 · |heads|` steps. -/
theorem iterate_startFin_fixed {f : FinApprox A → FinApprox A} (mono : Monotone f)
    (inside : ∀ q, (f q).1 ⊆ P.heads ∧ ofDual (f q).2 ⊆ P.heads)
    (start : P.startFin ≤ f P.startFin) :
    f (f^[2 * P.heads.card] P.startFin) = f^[2 * P.heads.card] P.startFin := by
  have within : ∀ k, (f^[k] P.startFin).1 ⊆ P.heads ∧ ofDual (f^[k] P.startFin).2 ⊆ P.heads := by
    intro k
    cases k with
    | zero => exact ⟨Finset.empty_subset _, subset_refl _⟩
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact inside _
  apply iterate_fixed_of_measure mono start P.measureFin
  · exact fun k lt => P.measureFin_lt lt (within k).2
  · intro k
    have := P.measureFin_le (f^[k] P.startFin)
    have := Finset.card_le_card (within k).1
    omega

/-- The Kripke–Kleene model, computed. -/
def kripkeKleeneFin : FinApprox A := P.fittingFin^[2 * P.heads.card] P.startFin

/-- The well-founded model, computed: the alternating fixpoint. -/
def wellFoundedFin : FinApprox A := P.stableFin^[2 * P.heads.card] P.startFin

theorem startFin_le_wellFoundedModel : P.startFin.toApprox ≤ P.wellFoundedModel := by
  refine ⟨fun a ha => by simp [FinApprox.toApprox, startFin, mk] at ha, ?_⟩
  change P.wellFoundedModel.upper ⊆ ↑P.heads
  rw [coe_heads, ← P.wellFoundedModel_upper]
  exact P.glOp_subset_headSet _

theorem startFin_le_kripkeKleeneModel : P.startFin.toApprox ≤ P.kripkeKleeneModel := by
  refine ⟨fun a ha => by simp [FinApprox.toApprox, startFin, mk] at ha, ?_⟩
  change P.kripkeKleeneModel.upper ⊆ ↑P.heads
  have fixed := congrArg Approx.upper (OrderHom.map_lfp P.fitting)
  change P.step P.kripkeKleeneModel.upper P.kripkeKleeneModel.lower = P.kripkeKleeneModel.upper at fixed
  rw [coe_heads, ← fixed]
  exact P.step_subset_headSet _ _

/-- **The computed well-founded model is the well-founded model.** -/
theorem coe_wellFoundedFin : P.wellFoundedFin.toApprox = P.wellFoundedModel := by
  apply iterate_eq_lfp P.stableFin (stableOp P.fitting) FinApprox.toApprox P.toApprox_stableFin
    P.startFin_le_wellFoundedModel
  apply P.iterate_startFin_fixed P.stableFin_mono
  · exact fun q => ⟨P.lfpFin_subset_heads _, P.lfpFin_subset_heads _⟩
  · exact ⟨Finset.empty_subset _, P.lfpFin_subset_heads _⟩

/-- **The computed Kripke–Kleene model is the Kripke–Kleene model.** -/
theorem coe_kripkeKleeneFin : P.kripkeKleeneFin.toApprox = P.kripkeKleeneModel := by
  apply iterate_eq_lfp P.fittingFin P.fitting FinApprox.toApprox P.toApprox_fittingFin
    P.startFin_le_kripkeKleeneModel
  apply P.iterate_startFin_fixed P.fittingFin_mono
  · exact fun q => ⟨P.stepFin_subset_heads _ _, P.stepFin_subset_heads _ _⟩
  · exact ⟨Finset.empty_subset _, P.stepFin_subset_heads _ _⟩

/-- **Sound preprocessing, computed**: every stable model contains the computed true atoms and is
contained in the computed possible atoms. -/
theorem wellFoundedFin_approximates {M : Set A} (h : P.Stable M) :
    ↑P.wellFoundedFin.1 ⊆ M ∧ M ⊆ ↑(ofDual P.wellFoundedFin.2) := by
  have := P.wellFoundedModel_approximates h
  rw [← coe_wellFoundedFin] at this
  exact this

end Computed

end Program

end Mettapedia.Logic.ASP
