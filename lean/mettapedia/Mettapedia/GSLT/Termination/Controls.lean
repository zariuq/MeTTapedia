module

public import Mettapedia.GSLT.Termination.Filtered
public import Mettapedia.GSLT.Termination.Unions

/-!
# Separating examples for termination under compilation and growth

* `Chain`: the chain `0 → 1 → ⋯ → n` at stage `n`. Every stage terminates; the realization has
  an infinite execution and no normal form at all. Each stage's last element is normal there and
  gains a step at the next stage.
* `Boundary`: the terminal source at every stage, implemented at stage `n` by `n` silent steps.
  Each stage has a strict natural-number rank, and inclusion into stage `n + 1` raises the
  remaining work of every old state by one. The induced correspondence of the realizations exists,
  yet it adds divergence and loses weak normalization. No compatible rank exists for any
  well-founded preorder, and every function below all representative ranks is zero, so the
  minimum over representatives does not fall along administrative steps.
* `Branching`: at stage `n` the start enters chains of length up to `n`. Administration of the
  realization terminates, so a compatible ordinal rank exists, but no compatible natural-number
  rank does.
* A source loop implemented by empty paths is the existing control
  `OperationalNormalizationControls.zeroBlockTicks`. The target terminates, the source neither
  terminates nor may terminate (`zeroBlockTicks_erases_loop`), and no measure licenses the empty
  blocks (`zeroBlockTicks_not_measured`); its path form is `PathTranslations.erased_loop`.
* `IdentityStages`, `LateSource` (in `Deferred.lean`): the identity at every stage of a looping
  language, and source steps that arrive later than their implementations. Both are exact; the
  first has no compatible administrative rank, the second no stage ranked readback.
* `AdministrativeLoop`: a target loop with no source step, beside a terminal source. Every block
  is nonempty, yet strong and weak normalization are not preserved and no rank exists. With an
  exit beside the loop (`Exit`), weak normalization is preserved and strong normalization is not.
* `Branches`: one branch normalizes, the other loops: weakly but not strongly normalizing.
* `Extension`: a single extension adds a loop at a normal form, destroying normality and weak
  and strong normalization at once. `Escape`: an extension can also create weak normalization,
  so stage maps neither preserve nor reflect it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination.Controls

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits
open Mettapedia.GSLT.Termination.Filtered
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Relation (TransGen ReflTransGen)

/-! ## The chain of stages -/

namespace Chain

/-- Stage `n`: the chain `0 → 1 → ⋯ → n` on the natural numbers. -/
def growing : Growing ℕ where
  step n x y := y = x + 1 ∧ x < n
  mono := by
    rintro n m le x y ⟨rfl, lt⟩
    exact ⟨rfl, lt_of_lt_of_le lt le⟩

theorem stage_stronglyNormalizing (n x : ℕ) :
    StronglyNormalizing (growing.diagram.obj n).theory x := by
  suffices key : ∀ d x, n - x = d → StronglyNormalizing (growing.diagram.obj n).theory x from
    key _ x rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      intro x atD
      refine Acc.intro x fun y step => ?_
      obtain ⟨rfl, lt⟩ := step
      exact ih (n - (x + 1)) (by omega) (x + 1) rfl

theorem stage_top_normal (n : ℕ) : (growing.diagram.obj n).theory.IsNormalForm n := by
  rintro ⟨y, _, lt⟩
  exact Nat.lt_irrefl n lt

theorem union_iff (x y : ℕ) : growing.union x y ↔ y = x + 1 :=
  ⟨fun ⟨_, same, _⟩ => same, fun same => ⟨x + 1, same, Nat.lt_succ_self x⟩⟩

theorem limit_diverges (x : ℕ) : Diverges growing.limit x :=
  ⟨fun i => x + i, Nat.add_zero x, fun i => (union_iff (x + i) (x + (i + 1))).mpr (by omega)⟩

theorem limit_not_normal (x : ℕ) : ¬ growing.limit.IsNormalForm x :=
  fun normal => normal ⟨x + 1, (union_iff _ _).mpr rfl⟩

theorem limit_not_weaklyNormalizing (x : ℕ) : ¬ WeaklyNormalizing growing.limit x := by
  rintro ⟨n, _, normal⟩
  exact limit_not_normal n normal

/-- **Stagewise termination with a divergent filtered realization.** Every stage is strongly
normalizing everywhere; every state of the realization diverges and none may terminate. -/
theorem stagewise_terminating_realization_diverges :
    (∀ n x, StronglyNormalizing (growing.diagram.obj n).theory x) ∧
      (∀ x, Diverges (theory growing.diagram) (growing.cls x)) ∧
      ∀ x, ¬ WeaklyNormalizing (theory growing.diagram) (growing.cls x) :=
  ⟨stage_stronglyNormalizing, fun x => (growing.diverges_iff x).mpr (limit_diverges x),
    fun x normalizing => limit_not_weaklyNormalizing x ((growing.weaklyNormalizing_iff x).mp normalizing)⟩

/-- **Each extension destroys the previous normal form.** -/
theorem extension_destroys_top (n : ℕ) :
    (growing.diagram.obj n).theory.IsNormalForm n ∧
      ¬ (theory growing.diagram).IsNormalForm (growing.cls n) :=
  ⟨stage_top_normal n, fun normal => limit_not_normal n ((growing.isNormalForm_iff n).mp normal)⟩

end Chain

/-! ## A terminal source -/

/-- The source with one state and no step, at every stage. -/
def terminal : Growing Unit where
  step _ _ _ := False
  mono := by
    intro _ _ _ _ _ impossible
    exact impossible

theorem terminal_stronglyNormalizing :
    StronglyNormalizing (theory terminal.diagram) (terminal.cls ()) :=
  (terminal.stronglyNormalizing_iff ()).mpr
    (stronglyNormalizing_of_isNormalForm fun ⟨_, _, impossible⟩ => impossible)

theorem terminal_isNormalForm : (theory terminal.diagram).IsNormalForm (terminal.cls ()) :=
  (terminal.isNormalForm_iff ()).mpr fun ⟨_, _, impossible⟩ => impossible

/-- Every target state stands for the one source state; every target step is silent. -/
def silent {T : GSLT} (n : ℕ) : OperationalCorrespondence (terminal.diagram.obj n).theory T where
  related _ _ := True
  readStep := fun _ _ => .inl trivial
  forward := fun _ impossible => False.elim impossible

/-- Implementations of the terminal source by a growing target. -/
def silentStages {X : Type} (G : Growing X) : StagewiseCorrespondence terminal.diagram G.diagram where
  stage n := silent n
  natural := by
    intro _ _ _ _ _ _
    trivial

theorem silentStages_related {X : Type} (G : Growing X) (x : X) :
    (silentStages G).Related (terminal.cls ()) (G.cls x) :=
  ⟨0, (), x, rfl, rfl, trivial⟩

/-! ## The boundary control: administration that grows with the stage -/

namespace Boundary

/-- Stage `n` implements the terminal source by the chain `0 → ⋯ → n` of silent steps. -/
abbrev target : Growing ℕ := Chain.growing

abbrev correspondence : StagewiseCorrespondence terminal.diagram target.diagram :=
  silentStages target

/-- The remaining silent work at stage `n`. -/
def remaining (n : ℕ) (_ : Unit) (k : ℕ) : ℕ := n - k

/-- At every stage the remaining work is a strict rank of administration. -/
theorem remaining_decreases (n : ℕ) {k k' : ℕ} (step : (target.diagram.obj n).theory.Step k k') :
    remaining n () k' < remaining n () k := by
  obtain ⟨rfl, lt⟩ := step
  unfold remaining
  omega

/-- **Inclusion into the next stage raises the remaining work of every old state.** -/
theorem transport_raises {n k : ℕ} (old : k ≤ n) :
    remaining (n + 1) () k = remaining n () k + 1 := by
  unfold remaining
  omega

/-- **The realization adds divergence.** Each stage terminates and the induced correspondence of
the realizations exists, yet the terminal source is related to a target state that diverges and
cannot terminate. -/
theorem realization_adds_divergence :
    (∀ n k, StronglyNormalizing (target.diagram.obj n).theory k) ∧
      StronglyNormalizing (theory terminal.diagram) (terminal.cls ()) ∧
      correspondence.Related (terminal.cls ()) (target.cls 0) ∧
      Diverges (theory target.diagram) (target.cls 0) ∧
      ¬ WeaklyNormalizing (theory target.diagram) (target.cls 0) :=
  ⟨Chain.stage_stronglyNormalizing, terminal_stronglyNormalizing, silentStages_related target 0,
    Chain.stagewise_terminating_realization_diverges.2.1 0,
    Chain.stagewise_terminating_realization_diverges.2.2 0⟩

/-- An infinite administrative run of the realization. -/
theorem administrative_step (k : ℕ) :
    Administrative correspondence.readback (terminal.cls ()) (target.cls k) (target.cls (k + 1)) :=
  ⟨silentStages_related target k, target.stage_step (k + 1) ⟨rfl, Nat.lt_succ_self k⟩,
    silentStages_related target (k + 1)⟩

/-- **No compatible rank exists**, with values in any well-founded preorder. -/
theorem no_compatible_rank (W : Type*) [Preorder W] [WellFoundedLT W] :
    IsEmpty (CompatibleRank correspondence W) := by
  refine ⟨fun rank => ?_⟩
  have accessible := rank.administration_terminates (silentStages_related target 0)
  exact (not_acc_iff_exists_descending_chain.mpr
    ⟨fun k => target.cls k, rfl, fun k => administrative_step k⟩) accessible

/-- **The minimum over representatives is not a rank here.** A function below the remaining work
of every representative vanishes at every related pair, while administrative steps remain. -/
theorem minimum_does_not_fall (m : Term terminal.diagram → Term target.diagram → ℕ)
    (below : ∀ n k, m (terminal.cls ()) (target.cls k) ≤ remaining n () k) :
    Administrative correspondence.readback (terminal.cls ()) (target.cls 0) (target.cls 1) ∧
      m (terminal.cls ()) (target.cls 1) = m (terminal.cls ()) (target.cls 0) := by
  have vanish (k : ℕ) : m (terminal.cls ()) (target.cls k) = 0 := by
    have bound := below k k
    unfold remaining at bound
    omega
  exact ⟨administrative_step 0, by rw [vanish, vanish]⟩

end Boundary

/-! ## Well-founded administration without a natural-number rank -/

namespace Branching

/-- At stage `n` the start enters a chain of any length up to `n`; chains advance one position. -/
inductive Step (n : ℕ) : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Prop
  | enter {m : ℕ} : m ≤ n → Step n none (some (m, 0))
  | advance {m i : ℕ} : i < m → Step n (some (m, i)) (some (m, i + 1))

def growing : Growing (Option (ℕ × ℕ)) where
  step := Step
  mono := by
    intro n n' le x y step
    cases step with
    | enter small => exact .enter (small.trans le)
    | advance lt => exact .advance lt

abbrev correspondence : StagewiseCorrespondence terminal.diagram growing.diagram :=
  silentStages growing

theorem position_stronglyNormalizing (m : ℕ) :
    ∀ d i, m - i = d → StronglyNormalizing growing.limit (some (m, i)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      intro i atD
      refine Acc.intro _ fun y ⟨n, step⟩ => ?_
      cases step with
      | advance lt => exact ih (m - (i + 1)) (by omega) (i + 1) rfl

theorem limit_stronglyNormalizing (x : Option (ℕ × ℕ)) : StronglyNormalizing growing.limit x := by
  cases x with
  | none =>
      refine Acc.intro _ fun y ⟨n, step⟩ => ?_
      cases step with
      | enter _ => exact position_stronglyNormalizing _ _ 0 rfl
  | some p =>
      obtain ⟨m, i⟩ := p
      exact position_stronglyNormalizing m _ i rfl

/-- **Administration of the realization terminates.** -/
theorem administration_terminates : TerminatingAdministration correspondence.readback := by
  intro x y _
  obtain ⟨t, rfl⟩ := growing.cls_surjective y
  exact administration_of_stronglyNormalizing _ _
    ((growing.stronglyNormalizing_iff t).mpr (limit_stronglyNormalizing t))

/-- **A compatible ordinal rank exists**, by necessity of ordinal ranks. -/
theorem ordinal_rank : Nonempty (CompatibleRank correspondence Ordinal.{0}) :=
  correspondence.terminatingAdministration_iff.mp administration_terminates

/-- At stage `n` the start lies `n + 1` administrative steps above the end of chain `n`. -/
theorem rank_bound (r : CompatibleRank correspondence ℕ) (n : ℕ) :
    n + 1 ≤ r.rank n () none := by
  have along : ∀ d i, i + d = n → d ≤ r.rank n () (some (n, i)) := by
    intro d
    induction d with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ d ih =>
        intro i sum
        have lower := r.decreases (j := n) (a := ()) (t := some (n, i)) (t' := some (n, i + 1))
          trivial (Step.advance (by omega)) trivial
        have previous := ih (i + 1) (by omega)
        omega
  have first := r.decreases (j := n) (a := ()) (t := none) (t' := some (n, 0))
    trivial (Step.enter le_rfl) trivial
  have chain := along n 0 (by omega)
  omega

/-- **No compatible natural-number rank exists**: transport cannot raise the rank of the start,
yet stage `n` needs at least `n + 1` there. -/
theorem no_natural_rank : IsEmpty (CompatibleRank correspondence ℕ) := by
  refine ⟨fun r => ?_⟩
  have bound := rank_bound r (r.rank 0 () none)
  have transported : r.rank (r.rank 0 () none) () none ≤ r.rank 0 () none :=
    r.transport (homOfLE (Nat.zero_le (r.rank 0 () none))) (a := ()) (t := none) trivial
  omega

end Branching

/-! ## One branch normalizes, the other loops -/

namespace Branches

/-- `false` steps to itself and to `true`; `true` is normal. -/
abbrev system : GSLT := equalityGSLT Bool (fun b _ => b = false)

theorem true_normal : system.IsNormalForm true := fun ⟨_, impossible⟩ => Bool.noConfusion impossible

theorem false_diverges : Diverges system false := ⟨fun _ => false, rfl, fun _ => rfl⟩

theorem weaklyNormalizing (b : Bool) : WeaklyNormalizing system b := by
  cases b with
  | false =>
      exact ⟨true, .step (show system.Step false true from rfl) (GSLT.MultiStep.refl (S := system) true),
        true_normal⟩
  | true => exact weaklyNormalizing_of_isNormalForm true_normal

/-- **A computation with a normalizing and a divergent branch.** -/
theorem weak_not_strong : WeaklyNormalizing system false ∧ ¬ StronglyNormalizing system false :=
  ⟨weaklyNormalizing false,
    fun normalizing =>
      (stronglyNormalizing_iff_not_diverges (S := system) false).mp normalizing false_diverges⟩

end Branches

/-! ## Administration without a source step -/

namespace AdministrativeLoop

abbrev quiet : GSLT := equalityGSLT Unit (fun _ _ => False)

abbrev spinning : GSLT := equalityGSLT Unit (fun _ _ => True)

/-- A target loop read back as silent. -/
def spin : OperationalCorrespondence quiet spinning where
  related _ _ := True
  readStep := fun _ _ => .inl trivial
  forward := fun _ impossible => False.elim impossible

/-- Blocks are nonempty, vacuously: the source has no step. -/
theorem positive : PositiveImplementation spin.related := fun _ impossible => False.elim impossible

theorem quiet_normal : quiet.IsNormalForm () := fun ⟨_, impossible⟩ => impossible

/-- **Administrative divergence with no corresponding source step.** -/
theorem adds_divergence :
    spin.related () () ∧ StronglyNormalizing quiet () ∧ WeaklyNormalizing quiet () ∧
      Diverges spinning () ∧ ¬ WeaklyNormalizing spinning () :=
  ⟨trivial, stronglyNormalizing_of_isNormalForm quiet_normal,
    weaklyNormalizing_of_isNormalForm quiet_normal, ⟨fun _ => (), rfl, fun _ => trivial⟩,
    fun ⟨_, _, normal⟩ => normal ⟨(), trivial⟩⟩

theorem not_terminating : ¬ TerminatingAdministration spin.toOperationalReadback := by
  intro terminating
  exact (not_acc_iff_exists_descending_chain.mpr ⟨fun _ => (), rfl, fun _ => ⟨trivial, trivial, trivial⟩⟩)
    (terminating (a := ()) (t := ()) trivial)

/-- No rank with irreflexive strict order makes the loop silent. -/
theorem no_rank {W : Type*} [Preorder W] (rank : Unit → Unit → W) :
    ¬ RankedReadback spin.toOperationalReadback rank := by
  intro ranked
  rcases ranked (a := ()) (t := ()) (t' := ()) trivial trivial with
      ⟨_, lower⟩ | ⟨_, impossible, _⟩
  · exact lt_irrefl _ lower
  · exact impossible

/-- Beside the loop, an exit to a normal form. -/
def spinOrExit : OperationalCorrespondence quiet Branches.system where
  related _ _ := True
  readStep := fun _ _ => .inl trivial
  forward := fun _ impossible => False.elim impossible

/-- **Weak normalization preserved, strong normalization not**: the target can always finish,
but need not. -/
theorem weak_without_strong :
    (∀ {a t}, spinOrExit.related a t → WeaklyNormalizing quiet a →
        WeaklyNormalizing Branches.system t) ∧
      ¬ ∀ {a t}, spinOrExit.related a t → StronglyNormalizing quiet a →
        StronglyNormalizing Branches.system t := by
  refine ⟨fun {_ t} _ _ => Branches.weaklyNormalizing t, fun preserved => ?_⟩
  exact Branches.weak_not_strong.2
    (preserved (a := ()) (t := false) trivial (stronglyNormalizing_of_isNormalForm quiet_normal))

end AdministrativeLoop

/-! ## Extensions -/

namespace Extension

/-- From stage one on, the only state steps to itself. -/
def growing : Growing Unit where
  step n _ _ := 0 < n
  mono := by
    intro _ _ le _ _ positive
    exact lt_of_lt_of_le positive le

theorem stage_zero_normal : (growing.diagram.obj 0).theory.IsNormalForm () :=
  fun ⟨_, impossible⟩ => Nat.lt_irrefl 0 impossible

theorem limit_diverges : Diverges growing.limit () :=
  ⟨fun _ => (), rfl, fun _ => ⟨1, Nat.one_pos⟩⟩

/-- **An increasingly powerful extension destroys normality**, and with it weak and strong
normalization, after one stage. -/
theorem destroys_normality :
    (growing.diagram.obj 0).theory.IsNormalForm () ∧
      StronglyNormalizing (growing.diagram.obj 0).theory () ∧
      WeaklyNormalizing (growing.diagram.obj 0).theory () ∧
      ¬ (theory growing.diagram).IsNormalForm (growing.cls ()) ∧
      Diverges (theory growing.diagram) (growing.cls ()) ∧
      ¬ WeaklyNormalizing (theory growing.diagram) (growing.cls ()) := by
  refine ⟨stage_zero_normal, stronglyNormalizing_of_isNormalForm stage_zero_normal,
    weaklyNormalizing_of_isNormalForm stage_zero_normal, fun normal => ?_,
    (growing.diverges_iff ()).mpr limit_diverges, fun normalizing => ?_⟩
  · exact ((growing.isNormalForm_iff ()).mp normal) ⟨(), 1, Nat.one_pos⟩
  · obtain ⟨_, _, normal⟩ := (growing.weaklyNormalizing_iff ()).mp normalizing
    exact normal ⟨(), 1, Nat.one_pos⟩

/-- At stage zero `false` only loops; later it may also exit to the normal form `true`. -/
def escape : Growing Bool where
  step n x y := x = false ∧ (y = false ∨ 0 < n)
  mono := by
    intro _ _ le _ _ step
    exact ⟨step.1, step.2.imp_right fun positive => lt_of_lt_of_le positive le⟩

theorem escape_stage_zero_stays {y : Bool}
    (path : (escape.diagram.obj 0).theory.MultiStep false y) : y = false := by
  have steps : ReflTransGen (escape.step 0) false y := reflTransGen_of_multiStep path
  clear path
  induction steps with
  | refl => rfl
  | tail _ step ih =>
      subst ih
      rcases step.2 with same | impossible
      · exact same
      · exact absurd impossible (Nat.lt_irrefl 0)

/-- **Growth can also create weak normalization**: stage maps neither preserve nor reflect it. -/
theorem escape_created :
    ¬ WeaklyNormalizing (escape.diagram.obj 0).theory false ∧
      WeaklyNormalizing (theory escape.diagram) (escape.cls false) := by
  refine ⟨fun ⟨n, path, normal⟩ => ?_, (escape.weaklyNormalizing_iff false).mpr ?_⟩
  · have same := escape_stage_zero_stays path
    subst same
    exact normal ⟨false, rfl, .inl rfl⟩
  · refine ⟨true, .step (show escape.limit.Step false true from ⟨1, rfl, .inr Nat.one_pos⟩) (.refl _), ?_⟩
    rintro ⟨_, _, impossible, _⟩
    exact Bool.noConfusion impossible

end Extension

#print axioms Chain.stagewise_terminating_realization_diverges
#print axioms Chain.extension_destroys_top
#print axioms Boundary.realization_adds_divergence
#print axioms Boundary.transport_raises
#print axioms Boundary.no_compatible_rank
#print axioms Boundary.minimum_does_not_fall
#print axioms Branching.administration_terminates
#print axioms Branching.ordinal_rank
#print axioms Branching.no_natural_rank
#print axioms Branches.weak_not_strong
#print axioms AdministrativeLoop.adds_divergence
#print axioms AdministrativeLoop.not_terminating
#print axioms AdministrativeLoop.no_rank
#print axioms AdministrativeLoop.weak_without_strong
#print axioms Extension.destroys_normality
#print axioms Extension.escape_created

end Mettapedia.GSLT.Termination.Controls
