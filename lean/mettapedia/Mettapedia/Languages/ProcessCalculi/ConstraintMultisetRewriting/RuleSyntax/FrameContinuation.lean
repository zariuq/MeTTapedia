module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameReindex
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.LivePermutation

/-!
# Carry a continuation across a symbolic frame exchange

The comparison retains exact live labels and every equation occurrence
up to a permutation. A continuation follows the same authored firings
with the same selection and collect observations. Each new declaration
block is installed unchanged on both sides of the comparison.
-/


@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameContinuation

open Interface (Frames)
open Mettapedia.OSLF.Binding (Signature)
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment)
open Contextual (Terms declarations)
open Contextual.DeclarationExtension (lift liftIso)
open FrameReindex (Action Instantiates RuleFiring)

variable {S : Signature} {O : Type} {X : Action S} {P : Program (Terms S)}

structure LiveIso (X : Action S) (s t : State (Terms S) O) where
  frame : (Frames.contextual S).Iso s.frame t.frame
  present_eq : s.present = t.present
  equations : (X.applyStore frame.hom s.knowledge).Perm t.knowledge
  labels : ∀ o ∈ s.present, X.act frame.hom (s.label o) = t.label o

variable {s t : State (Terms S) O}

def LiveIso.symm (act : Instantiates X) (same : LiveIso X s t) : LiveIso X t s where
  frame := same.frame.symm
  present_eq := same.present_eq.symm
  equations := by
    have inverse : X.applyStore same.frame.inv (X.applyStore same.frame.hom s.knowledge) = s.knowledge := by
      simp only [Frames.applyStore,List.map_map,Function.comp_def,FrameReindex.exact_inverse act same.frame,Prod.eta]
      exact List.map_id _
    exact (same.equations.map _).symm.trans (List.Perm.of_eq inverse)
  labels := fun o live =>
    (congrArg (X.act same.frame.inv) (same.labels o (same.present_eq.symm ▸ live))).symm.trans
      (FrameReindex.exact_inverse act same.frame (s.label o))

/-- Symbolic comparisons compose without forgetting multiplicities
or turning identity-visible observations into value equality. -/
def LiveIso.trans (act : Instantiates X) {u : State (Terms S) O}
    (first : LiveIso X s t) (second : LiveIso X t u) : LiveIso X s u where
  frame := first.frame.trans second.frame
  present_eq := first.present_eq.trans second.present_eq
  equations := by
    change (X.applyStore (Assignment.compose second.frame.hom first.frame.hom) s.knowledge).Perm u.knowledge
    have sequential : X.applyStore (Assignment.compose second.frame.hom first.frame.hom) s.knowledge =
        X.applyStore second.frame.hom (X.applyStore first.frame.hom s.knowledge) := by
      simp only [Frames.applyStore,List.map_map,Function.comp_def,FrameReindex.exact_compose act]
    rw [sequential]
    exact (first.equations.map _).trans second.equations
  labels := fun o live =>
    (FrameReindex.exact_compose act first.frame.hom second.frame.hom (s.label o)).trans
      ((congrArg (X.act second.frame.hom) (first.labels o live)).trans
        (second.labels o (first.present_eq ▸ live)))

abbrev LiveIso.firing (same : LiveIso X s t) (f : RuleFiring O P s.frame) : RuleFiring O P t.frame :=
  FrameReindex.firing same.frame.hom f

private theorem LiveIso.reindexed (same : LiveIso X s t) :
    Equivalence.LivePermutation.At (FrameReindex.state X s same.frame.hom) t.knowledge t.label :=
  ⟨same.equations,same.labels⟩

variable [DecidableEq O]

theorem LiveIso.admits (act : Instantiates X) (same : LiveIso X s t)
    (f : RuleFiring O P s.frame) (ok : f.Admits X s) :
    (same.firing f).Admits X t := by
  cases t with
  | mk G K W ℓ =>
    have ids : W = s.present := same.present_eq.symm
    subst W
    exact (Equivalence.LivePermutation.step same.reindexed (same.firing f)
      (FrameReindex.admits act same.frame f ok)).1

theorem LiveIso.admits_iff (act : Instantiates X) (same : LiveIso X s t)
    (f : RuleFiring O P s.frame) : (same.firing f).Admits X t ↔ f.Admits X s := by
  refine ⟨?_,same.admits act f⟩
  intro allowed
  have returned := (same.symm act).admits act (same.firing f) allowed
  change (FrameReindex.firing same.frame.inv (FrameReindex.firing same.frame.hom f)).Admits X s at returned
  simpa only [FrameReindex.firing_inverse same.frame f] using returned

theorem LiveIso.compareResult (act : Instantiates X) (same : LiveIso X s t)
    (f : RuleFiring O P s.frame) (ok : f.Admits X s) :
    Equivalence.LivePermutation.At (FrameReindex.state X (f.result X s) (lift same.frame.hom f.ext))
      ((same.firing f).result X t).knowledge ((same.firing f).result X t).label := by
  cases t with
  | mk G K W ℓ =>
    have ids : W = s.present := same.present_eq.symm
    subst W
    have continued := (Equivalence.LivePermutation.step same.reindexed (same.firing f)
      (FrameReindex.admits act same.frame f ok)).2
    exact ⟨(List.Perm.of_eq (FrameReindex.information act same.frame.hom f).symm).trans continued.equations,
      fun o live => (FrameReindex.result_label act same.frame.hom f o).symm.trans (continued.labels_eq o live)⟩

def LiveIso.after (act : Instantiates X) (same : LiveIso X s t)
    (f : RuleFiring O P s.frame) (ok : f.Admits X s) :
    LiveIso X (f.result X s) ((same.firing f).result X t) where
  frame := liftIso same.frame f.ext
  present_eq := by
    change MeTTaCalculus.OccurrenceCommits.fire s.present (f.selection.commit (T:=Unit)) =
      MeTTaCalculus.OccurrenceCommits.fire t.present (f.selection.commit (T:=Unit))
    rw [same.present_eq]
  equations := (same.compareResult act f ok).equations
  labels := (same.compareResult act f ok).labels_eq

abbrev Machine (X : Action S) (O : Type) [DecidableEq O] (P : Program (Terms S)) :=
  (step X O (declarations S) P).toStep

/-- The order-sensitive part of the authored continuation word. The
opening itself is carried at its dependent frame by `LiveIso.firing`. -/
def selectionWord (r : (Machine X O P).Run s) :
    List (Rule (Terms S) × Interface.Frames.Frame S × Selection O × List (Finset O)) :=
  r.word.map fun item => (item.2.rule,item.2.ext,item.2.selection,item.2.seen)

structure Playback (r : (Machine X O P).Run s) (t : State (Terms S) O) where
  run : (Machine X O P).Run t
  ending : LiveIso X r.last run.last
  selected : selectionWord run = selectionWord r

/-- Replay the given dependent run, not a search for a different
run with equal results. This is available in both directions. -/
def follow (act : Instantiates X) :
    {s t : State (Terms S) O} → (r : (Machine X O P).Run s) → LiveIso X s t → Playback r t
  | _,t,.nil _,i => ⟨.nil t,i,rfl⟩
  | _,_,.cons f approved rest,i => by
    let tail := follow act rest (i.after act f approved)
    refine ⟨.cons (i.firing f) (i.admits act f approved) tail.run,tail.ending,?_⟩
    exact congrArg (List.cons _) tail.selected

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameContinuation
