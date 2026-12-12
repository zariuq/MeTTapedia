module

public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.Licence
public import Mettapedia.GSLT.Control.EvaluationStrategyNeed
public import Mettapedia.GSLT.Control.DeclaredFrames

/-!
# Declared frames on the addressed step

A language contracts its root rewrites at the root and inside the frames it declares
(`Control.Framed`). On encoded terms a frame set's argument frames are a policy (`framePolicy`):
contracting at a path the policy allows is exactly a framed step through those frames, and the
result is an encoded term (`context_framed_iff`). Every argument is the policy `anywhere`
(`framePolicy_arguments`), the unrestricted step (`context_anywhere_iff_compatible`).

An evaluation declaration contracts only a ready redex at a path its licence permits
(`context_iff_lowered`). Contraction at a path is monotone in the policy and in the contraction
(`contextStep_mono`). When the declaration's strict positions are frames, the licence is a
sub-policy of the frame set's and readiness only removes redexes, so every licensed contraction is
a framed one (`licensed_context_framed`): the declaration is a strategy of the framed step, and
whether it is needed transfers between terms and their encodings (`needed_results_framed`,
`needed_terminates_framed`).

A binder or a collection is a leaf of this encoding, so a path never enters one: this addressed step
has no port and no collection element (`framePolicy_argumentsOf`), and a framed step through a
port, as FullLambda's under `Lam`, has no counterpart here. The scoped encoding gives ports and
elements addresses (`ScopedFrames`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Control (Declaration TermView FrameSet Framed SortedFramed
  framed_arguments_iff_compatible eq_some_of_isSome)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
open Mettapedia.GSLT.Compilation.PositionedEvaluation (reaction)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Metagraph.RulePositions (Policy ContextStep anywhere)

/-- A root contraction on encoded terms, with no readiness guard. -/
def rootReaction (root : Pattern → Pattern → Prop) (a b : Tree) : Prop :=
  ∃ r u, a = tree r ∧ b = tree u ∧ root r u

/-- **Contraction at a path is monotone** in the policy and in the contraction. -/
theorem contextStep_mono {m m' : Policy} {R R' : Tree → Tree → Prop}
    (policy : ∀ tg xs i, m tg xs i = true → m' tg xs i = true) (redex : ∀ a b, R a b → R' a b)
    {t : Tree} {p : RuleSyntax.Metagraph.Path} {z : Tree} (step : ContextStep m R t p z) :
    ContextStep m' R' t p z := by
  induction step with
  | root contracts => exact .root (redex _ _ contracts)
  | child get allowed _ ih => exact .child get (policy _ _ _ allowed) ih

/-! ## The policy of a frame set -/

/-- **The addressed policy of a frame set**: a child of an encoded application is allowed when the
application's argument there is a frame. A node that encodes no application is not constrained. -/
def framePolicy (F : FrameSet) : Policy := fun tg xs i =>
  match name tg, terms? xs with
  | some c, some args => (F.argument () c args i).isSome
  | _, _ => true

theorem framePolicy_tree (F : FrameSet) (c : String) (args : List Pattern) (i : Nat) :
    framePolicy F (tag c) (args.map tree) i = (F.argument () c args i).isSome := by
  simp [framePolicy, ← trees_eq, terms_trees]

/-- **Every argument is the policy `anywhere`.** -/
theorem framePolicy_arguments : framePolicy FrameSet.arguments = anywhere := by
  funext tg xs i
  simp only [framePolicy, anywhere]
  split <;> rfl

/-- **The policy reads argument frames only**: a binder or a collection is a leaf of the encoding. -/
theorem framePolicy_argumentsOf (F : FrameSet) : framePolicy F.argumentsOf = framePolicy F := rfl

/-- A contraction a frame set's policy allows, on an encoded term, is a framed step through its
argument frames. -/
theorem framed_of_context (F : FrameSet) (root : Pattern → Pattern → Prop) {t : Tree}
    {p : RuleSyntax.Metagraph.Path} {z : Tree}
    (step : ContextStep (framePolicy F) (rootReaction root) t p z) :
    ∀ s : Pattern, t = tree s → ∃ v, Framed F.argumentsOf root s v ∧ tree v = z := by
  induction step with
  | root contracts =>
      rintro s rfl
      obtain ⟨r, u, same, rfl, rooted⟩ := contracts
      obtain rfl := tree_injective same
      exact ⟨u, .root rooted, rfl⟩
  | child get allowed _ ih =>
      intro s eq
      cases s with
      | apply c args =>
          rw [tree_apply] at eq
          obtain ⟨rfl, rfl⟩ := node_inj eq.symm
          rw [framePolicy_tree] at allowed
          rw [List.getElem?_map] at get
          obtain ⟨x, at', rfl⟩ := Option.map_eq_some_iff.mp get
          obtain ⟨y, moved, rfl⟩ := ih x rfl
          exact ⟨.apply c (args.set _ y), .argument (eq_some_of_isSome allowed) at' moved,
            by rw [tree_apply, List.map_set]⟩
      | bvar _ => simp [tree] at eq
      | fvar _ => simp [tree] at eq
      | lambda _ _ => simp [tree] at eq
      | multiLambda _ _ _ => simp [tree] at eq
      | subst _ _ => simp [tree] at eq
      | collection _ _ _ => simp [tree] at eq

/-- A framed step through argument frames is a contraction the policy allows on the encoded term. -/
theorem context_of_framed (F : FrameSet) (root : Pattern → Pattern → Prop) {u : Unit} {s v : Pattern}
    (step : SortedFramed F.argumentsOf (fun _ => root) u s v) :
    ∃ p, ContextStep (framePolicy F) (rootReaction root) (tree s) p (tree v) := by
  induction step with
  | root rooted => exact ⟨[], .root ⟨_, _, rfl, rfl, rooted⟩⟩
  | @argument u s' c args q x y frame argument _ ih =>
      obtain ⟨p, inner⟩ := ih
      refine ⟨q :: p, ?_⟩
      rw [tree_apply, tree_apply, List.map_set]
      have allowed : F.argument () c args q = some s' := frame
      exact .child (by rw [List.getElem?_map, argument]; rfl) (by rw [framePolicy_tree, allowed]; rfl) inner
  | port _ frame => cases frame
  | element frame => cases frame
  | keep frame => cases frame
  | group frame => cases frame
  | segment frame => cases frame

/-- **The addressed step of a frame set is its framed step through argument frames**: on an encoded
term, contracting at a path the frame set's policy allows is exactly such a framed step, and the
result is an encoded term. -/
theorem context_framed_iff (F : FrameSet) (root : Pattern → Pattern → Prop) (s : Pattern) (z : Tree) :
    (∃ p, ContextStep (framePolicy F) (rootReaction root) (tree s) p z) ↔
      ∃ v, Framed F.argumentsOf root s v ∧ tree v = z :=
  ⟨fun ⟨_, step⟩ => framed_of_context F root step s rfl,
    fun ⟨_, step, same⟩ => same ▸ context_of_framed F root step⟩

/-- **The policy `anywhere` is the unrestricted step**: every argument is a frame. -/
theorem context_anywhere_iff_compatible (root : Pattern → Pattern → Prop) (s : Pattern) (z : Tree) :
    (∃ p, ContextStep anywhere (rootReaction root) (tree s) p z) ↔
      ∃ v, Declaration.Compatible (V := TermView.ofPattern) root s v ∧ tree v = z := by
  rw [← framePolicy_arguments, context_framed_iff]
  exact exists_congr fun _ => and_congr_left' framed_arguments_iff_compatible

/-! ## A declaration is a strategy of the framed step -/

variable (d : Declaration TermView.ofPattern)

theorem reaches_mem {xs : List Tree} {q : Nat} :
    ∀ {order : List Nat}, reaches d xs q order = true → q ∈ order
  | [], reached => by cases reached
  | first :: later, reached => by
      simp only [reaches, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at reached
      rcases reached with rfl | ⟨-, reached⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (reaches_mem reached)

/-- **When its strict positions are frames, a declaration's licensed contraction is a framed
contraction**: the licence is then a sub-policy of the frame set's, and readiness only removes
redexes. -/
theorem licensed_context_framed {F : FrameSet}
    (strictFrames : ∀ c args q, q ∈ d.strict c → F.argument () c args q = some ())
    (root : Pattern → Pattern → Prop) {t : Tree} {p : RuleSyntax.Metagraph.Path} {z : Tree}
    (step : ContextStep (licence d) (reaction d root) t p z) :
    ContextStep (framePolicy F) (rootReaction root) t p z := by
  refine contextStep_mono (fun tg xs q allowed => ?_)
    (fun _ _ ⟨r, u, sameA, sameB, _, rooted⟩ => ⟨r, u, sameA, sameB, rooted⟩) step
  unfold licence at allowed
  unfold framePolicy
  split
  · next c args named _ =>
      rw [named] at allowed
      rw [strictFrames c args q (reaches_mem d allowed)]
      rfl
  · rfl

/-- **A declaration's licensed contraction is an unrestricted contraction.** -/
theorem licensed_context_anywhere (root : Pattern → Pattern → Prop) {t : Tree}
    {p : RuleSyntax.Metagraph.Path} {z : Tree} (step : ContextStep (licence d) (reaction d root) t p z) :
    ContextStep anywhere (rootReaction root) t p z :=
  framePolicy_arguments ▸ licensed_context_framed d (F := FrameSet.arguments) (fun _ _ _ _ => rfl) root step

/-! ## Whether a declaration is needed does not depend on the encoding -/

open Mettapedia.Logic.Relation.ObservationTransport (ExactEmbedding)
open Mettapedia.Logic.Relation.StrategyNeed (IsStrategy Needed results Terminates needed_results_embed
  needed_terminates_embed)

/-- The declaration's contraction on encoded terms, at a licensed path. -/
def Licensed (root : Pattern → Pattern → Prop) (t z : Tree) : Prop :=
  ∃ p, ContextStep (licence d) (reaction d root) t p z

/-- The framed contraction on encoded terms, at a path the frame set allows. -/
def FramedAddressed (F : FrameSet) (root : Pattern → Pattern → Prop) (t z : Tree) : Prop :=
  ∃ p, ContextStep (framePolicy F) (rootReaction root) t p z

/-- The unrestricted contraction on encoded terms: every argument is a frame. -/
abbrev Unrestricted (root : Pattern → Pattern → Prop) : Tree → Tree → Prop :=
  FramedAddressed FrameSet.arguments root

/-- The encoding embeds the declaration's step exactly into its licensed contraction. -/
def licensedEmbedding (root : Pattern → Pattern → Prop) : ExactEmbedding (d.Lowered root) (Licensed d root) :=
  ⟨tree, tree_injective, fun s z => context_iff_lowered d root s z⟩

/-- The encoding embeds the framed step through argument frames exactly into the framed
contraction. -/
def framedEmbedding (F : FrameSet) (root : Pattern → Pattern → Prop) :
    ExactEmbedding (Framed F.argumentsOf root) (FramedAddressed F root) :=
  ⟨tree, tree_injective, fun s z => context_framed_iff F root s z⟩

/-- **On the addressed step, a declaration whose strict positions are frames is a strategy of the
framed contraction.** -/
theorem licensed_isStrategy_framed {F : FrameSet}
    (strictFrames : ∀ c args q, q ∈ d.strict c → F.argument () c args q = some ())
    (root : Pattern → Pattern → Prop) : IsStrategy (Licensed d root) (FramedAddressed F root) :=
  fun ⟨p, step⟩ => ⟨p, licensed_context_framed d strictFrames root step⟩

/-- **A declaration needed for normal forms of terms is needed on the addressed step.** -/
theorem needed_results_framed {F : FrameSet} {root : Pattern → Pattern → Prop}
    (needed : Needed results (d.Lowered root) (Framed F.argumentsOf root)) :
    Needed results (Licensed d root) (FramedAddressed F root) :=
  needed_results_embed (licensedEmbedding d root) (framedEmbedding F root) rfl needed

/-- **A declaration needed for termination of terms is needed on the addressed step.** -/
theorem needed_terminates_framed {F : FrameSet} {root : Pattern → Pattern → Prop}
    (needed : Needed Terminates (d.Lowered root) (Framed F.argumentsOf root)) :
    Needed Terminates (Licensed d root) (FramedAddressed F root) :=
  needed_terminates_embed (licensedEmbedding d root) (framedEmbedding F root) rfl needed

/-! ## Axiom audit -/

#print axioms contextStep_mono
#print axioms framePolicy_arguments
#print axioms context_framed_iff
#print axioms context_anywhere_iff_compatible
#print axioms licensed_context_framed
#print axioms licensed_context_anywhere
#print axioms licensed_isStrategy_framed
#print axioms needed_results_framed
#print axioms needed_terminates_framed

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts
