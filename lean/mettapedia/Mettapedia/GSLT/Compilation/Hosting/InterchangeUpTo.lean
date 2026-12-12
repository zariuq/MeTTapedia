module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedFiringDiamond
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.InterchangeControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointConsistencyControl

/-!
# Interchange up to an equivalence, and the addressed step

`Measures.PreservesInterchange` reads interchange through a transport of the interface step: two independent
firings, each admitted after the other, whose results lie in one class. Its relational form needs only a step
relation on target states and an equivalence on them: a hosting **preserves the interchange of two source steps up
to `same`** at a target state (`PreservesInterchangeUpTo`) when the target steps from it to a state representing the
end of the first and to one representing the end of the second, and from those two it steps on to states that `same`
identifies.

On the addressed step (`RuleDomains.Fires` at `Source.parts`), the guarded diamond
(`RuleDomains.Interchange.diamond`) closes such a square for two firings ready at one state whose writes are at
separated addresses, each retaining what the other reads and anchors, with jointly solvable equations. The two
runs end at one data store; their equation knowledge differs only in the order of its equations. So the equivalence
the addressed step needs is `KnowledgeEquivalent`: the same frame, occurrences and labels, and knowledge with the
same solutions in every later frame. The order of told equations is not observed.

* `KnowledgeEquivalent` is an equivalence relation (`knowledgeEquivalent_equivalence`).
* `fires_extends`: a firing at a state with knowledge `k` reaches a state at the same frame whose knowledge is
  `k` followed by more equations, jointly solvable.
* `preservesInterchangeUpTo_of_diamond`: the diamond, read as the measure, for every hosting relation that
  relates the two source ends to the two one-firing states.
* Positive control `guarded_square_closes`: two firings that read and count one marker, write different children
  of one atom and tell different equations; the square closes, and the two equation lists are unequal
  (`Interchange.Examples.tested_both_orders`).
* Negative control `jointless_square_open`: two firings that write nothing and each fire alone, but whose
  equations have no common solution (`Interchange.JointControl`). No square closes from their two ends, even up to
  `KnowledgeEquivalent`: firings with disjoint writes are not thereby interchangeable.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.InterchangeUpTo

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Interchange
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RulePositions
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

universe uS uC

/-- **A hosting preserves the interchange of two source steps up to `same`** at a target state `c`: the target
steps from `c` to a state representing the end of the first and to one representing the end of the second, and from
each of those it steps on to two states that `same` identifies. It reads only the target step, the equivalence and
the hosting relation; which firings close the square is not recorded. -/
def PreservesInterchangeUpTo {S : Type uS} {C : Type uC} (step : C → C → Prop) (same : C → C → Prop)
    (related : S → C → Prop) (first second : S) (c : C) : Prop :=
  ∃ l r t t', step c l ∧ related first l ∧ step c r ∧ related second r ∧ step l t ∧ step r t' ∧ same t t'

variable {Obj O : Type} [DecidableEq O] {H : Obj → Obj → Type} (X : Frames (@Values Obj) H)

/-- **Two addressed states agree up to their knowledge**: the same frame, occurrences and labels, and equation
knowledge with the same solutions in every later frame (`Frames.Equivalent`). -/
def KnowledgeEquivalent (x y : State (@Values Obj) O) : Prop :=
  x.frame = y.frame ∧ x.present = y.present ∧ x.label = y.label ∧
    X.Equivalent (a := x.frame) x.knowledge y.knowledge

omit [DecidableEq O] in
theorem knowledgeEquivalent_equivalence : Equivalence (KnowledgeEquivalent (O := O) X) where
  refl _ := ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl⟩
  symm := by
    rintro ⟨a, k, p, l⟩ ⟨a', k', p', l'⟩ ⟨frame, present, label, equivalent⟩
    simp only at frame
    subst frame
    exact ⟨rfl, present.symm, label.symm, fun b σ => (equivalent b σ).symm⟩
  trans := by
    rintro ⟨a, k, p, l⟩ ⟨a', k', p', l'⟩ ⟨a'', k'', p'', l''⟩ ⟨frame, present, label, equivalent⟩
      ⟨frame', present', label', equivalent'⟩
    simp only at frame frame'
    subst frame frame'
    exact ⟨rfl, present.trans present', label.trans label',
      fun b σ => (equivalent b σ).trans (equivalent' b σ)⟩

/-- **A firing extends the knowledge**: from a state at frame `a` with knowledge `k`, the addressed step reaches a
state at `a` whose knowledge is `k` followed by more equations, and those are jointly solvable. -/
theorem fires_extends {a : Obj} {ds : Rules Obj} {m : Policy} {k : EquationStore Tree} {s : Store O}
    {y : State (@Values Obj) O} {can : Write O → Bool}
    (fired : Fires (E := Extensions.identity.{0,0,0,0} X) (.parts m ds) X (state a k s) y can) :
    y.frame = a ∧ ∃ more, y.knowledge = k ++ more ∧ X.Solvable (a := a) (k ++ more) := by
  obtain ⟨f, -, -, -, -, -, -, -, -, -, admitted, -, -, -, rfl⟩ := fired
  have solvable := admitted.2.2.1
  refine ⟨rfl, contribution X m s f, information_eq X m k s f, ?_⟩
  rw [← information_eq X m k s f]
  exact solvable

/-- **The guarded diamond as the measure**: two firings ready at one state, writing at separated addresses, each
retaining the other's reads and anchors, with jointly solvable equations, preserve the interchange of any two source
steps whose ends the hosting relates to their two one-firing states, up to `KnowledgeEquivalent`. -/
theorem preservesInterchangeUpTo_of_diamond {S : Type uS} (related : S → State (@Values Obj) O → Prop)
    {first second : S} {a : Obj} {ds : Rules Obj} {m : Policy} {k : EquationStore Tree} {s l r : Store O}
    (u v : Prepared X ds O a) (can : Write O → Bool) (uReady : Ready X m k s u) (vReady : Ready X m k s v)
    (uRun : Batch can s u.edits l) (vRun : Batch can s v.edits r)
    (apart : ∀ e ∈ u.edits, ∀ g ∈ v.edits, separated e.address g.address = true)
    {ut vt : Set (Slot O)}
    (uv : Retains X m k (contribution X m s u.event) s l v ut)
    (vu : Retains X m k (contribution X m s v.event) s r u vt)
    (joint : X.Solvable (a := a) ((k ++ contribution X m s u.event) ++ contribution X m s v.event))
    (endFirst : related first (state a (k ++ contribution X m s u.event) l))
    (endSecond : related second (state a (k ++ contribution X m s v.event) r)) :
    PreservesInterchangeUpTo (fun x y => Fires (E := Extensions.identity.{0,0,0,0} X) (.parts m ds) X x y can)
      (KnowledgeEquivalent X) related first second (state a k s) := by
  obtain ⟨t, -, -, one, two, three, four, -, equivalent⟩ :=
    diamond X u v can uReady vReady uRun vRun apart uv vu joint
  exact ⟨_, _, _, _, one, endFirst, three, endSecond, two, four, rfl, rfl, rfl, equivalent⟩

/-! ## Controls -/

/-- **Positive control**: two guarded firings on one shared parent preserve their interchange up to
`KnowledgeEquivalent`, although their two equation lists are unequal (`Examples.tested_both_orders`). -/
theorem guarded_square_closes :
    PreservesInterchangeUpTo
      (fun x y => Fires (E := Extensions.identity.{0,0,0,0} Controls.ground) (.parts anywhere Examples.rs)
        Controls.ground x y (fun _ => true))
      (KnowledgeEquivalent Controls.ground) (· = ·)
      (state () (contribution Controls.ground anywhere Examples.source (Examples.event true))
        (Examples.middle true))
      (state () (contribution Controls.ground anywhere Examples.source (Examples.event false))
        (Examples.middle false))
      Controls.start := by
  obtain ⟨out, -, -, one, two, three, four, -, equivalent⟩ := Examples.tested_both_orders
  exact ⟨_, _, _, _, one, rfl, three, rfl, two, four, rfl, rfl, rfl, equivalent⟩

/-- **Negative control**: two firings that write nothing each fire alone from one state, but no square closes from
their two ends, even up to `KnowledgeEquivalent`: every continuation keeps its own firing's equations, and the two
firings' equations have no common solution (`JointControl.no_joint_model`). -/
theorem jointless_square_open :
    ∃ (ds : Rules Unit) (c l r : State JointControl.T Nat),
      Fires (E := Extensions.identity.{0,0,0,0} JointControl.frames) (.parts top ds) JointControl.frames c l
          (fun _ => true) ∧
        Fires (E := Extensions.identity.{0,0,0,0} JointControl.frames) (.parts top ds) JointControl.frames c r
          (fun _ => true) ∧
        ¬ PreservesInterchangeUpTo
          (fun x y => Fires (E := Extensions.identity.{0,0,0,0} JointControl.frames) (.parts top ds)
            JointControl.frames x y (fun _ => true))
          (KnowledgeEquivalent JointControl.frames) (· = ·) l r c := by
  refine ⟨_, _, _, _, JointControl.separately_fire true, JointControl.separately_fire false, ?_⟩
  rintro ⟨_, _, t, t', -, rfl, -, rfl, onLeft, onRight, -, -, -, equivalent⟩
  obtain ⟨-, more, leftKnows, -⟩ := fires_extends JointControl.frames onLeft
  obtain ⟨-, more', rightKnows, b, σ, solves⟩ := fires_extends JointControl.frames onRight
  apply JointControl.no_joint_model
  refine ⟨b, σ, (Frames.models_append (X := JointControl.frames) (a := ()) (b := b) σ _ _).mpr ⟨?_, ?_⟩⟩
  · have onT : JointControl.frames.Models (a := ()) (b := b) σ t.knowledge := by
      refine (equivalent b σ).mpr ?_
      rw [rightKnows]
      exact solves
    rw [leftKnows] at onT
    exact ((Frames.models_append (X := JointControl.frames) (a := ()) (b := b) σ _ _).mp onT).1
  · exact ((Frames.models_append (X := JointControl.frames) (a := ()) (b := b) σ _ _).mp solves).1

end Mettapedia.GSLT.Compilation.Hosting.InterchangeUpTo

#print axioms Mettapedia.GSLT.Compilation.Hosting.InterchangeUpTo.preservesInterchangeUpTo_of_diamond
#print axioms Mettapedia.GSLT.Compilation.Hosting.InterchangeUpTo.guarded_square_closes
#print axioms Mettapedia.GSLT.Compilation.Hosting.InterchangeUpTo.jointless_square_open
