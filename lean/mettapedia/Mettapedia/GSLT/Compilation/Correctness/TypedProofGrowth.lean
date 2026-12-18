module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofSystems
public import Mettapedia.GSLT.Core.FilteredEventComparisons

/-!
# Receiving typed proofs across changing languages

The full family describes precisely the typed source derivations
of the installed declarations, with any requested information about
their witnesses and formations. In a filtered diagram this comparison
remains exact on each proof fibre.

At an arbitrary ind-morphism one receiving cone accommodates all given
squares and overlaps. At the receiver a single source reading replays
the whole selected proof family. Each image is recovered from the
original witness by the composite interpretation to that receiver.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapTypeExpr mapTypeExpr_comp mapTypeExpr_id)
open LanguageDef.WellSorted (FreeTypeContext)
open ContextualReduction (Judgment)
open Control.OperatorTemplates (Action term compose applied unit)
open ReplacementInterpretations

open Mettapedia.CategoryTheory (IndDiagram)
open IndexedOperational (EventSpan)
open ProofRelevant (ExactTranslation)

noncomputable section

theorem full_source (A : Stage) (keep : ContextualReduction.Record A.entry.installation.receiver)
    (j : Judgment) (x y : Pattern) :
    ContextualReduction.sourceDerivation A.provider A.entry.installation.receiver A.entry.source keep j x y ↔
      ∃ p : (Family.full A).Replay, p.val.question = j ∧ p.val.before = x ∧ p.val.after = y ∧
        keep j p.val.proof p.val.sites ∧ ∃ n, ∀ k ≥ n, A.Offered k A.result ∧ p.val.verify k := by
  constructor
  · rintro ⟨w,tr,retains,seen⟩
    let p : A.Visit := ⟨j,x,w,y,(TypedFirings.visits tr).map
      (ModuleReplay.record A.entry.installation.receiver)⟩
    have accepted : p.observed := ⟨tr,retains,rfl⟩
    obtain ⟨k,ready⟩ := (A.joint (fun _ : Unit => p)).mp (fun _ => accepted)
    exact ⟨(Family.full A).issued ⟨p,accepted⟩,rfl,rfl,rfl,seen,k,
      fun n le => ⟨(ready n le).1,(ready n le).2 ()⟩⟩
  · rintro ⟨p,rfl,rfl,rfl,kept,n,ready⟩
    obtain ⟨tr,respects,same⟩ :=
      ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ (ready n le_rfl).2
    exact ⟨p.val.proof,tr,respects,by erw [same];exact kept⟩

def exactAt (X : IndDiagram Family) :
    ExactTranslation (original.realized X) (replay.realized X) :=
  original.comparison replay comparison correspondence (fun _ _ => rfl) X

variable {X Y : IndDiagram Family}

def entry {A : Family} (p : A.Replay) := A.entry p.val

theorem atStage {A : Family} {I : Type*} [Finite I] (p : I → A.Replay) :
    ∃ n, ∀ k ≥ n, A.stage.Offered k A.stage.result ∧ ∀ i, (entry (p i)).verify k :=
  (A.stage.joint (entry ∘ p)).mp (fun i => (A.issued.symm (p i)).property)

universe u v w z

variable {I : Type u} {H : Type v} [Fintype H] {P : Type w} [Finite P] {L : Type z} [Finite L]
    (atSite : I → X.I) (origin : P → I)
    (p : ∀ i, (X.F.obj (atSite (origin i))).Replay)
    (target : H → Y.I) (whereAt : I → H)
    (action : ∀ i, X.F.obj (atSite i) ⟶ Y.F.obj (target (whereAt i)))

def realizesAt (k : Y.I) (leg : ∀ i, target i ⟶ k) (reached : P → (Y.F.obj k).Replay) :=
  let B := Y.F.obj k
  ∃ maps : I → Interpretation,
    (∀ i, Acts (maps i) (action i ≫ Y.F.map (leg (whereAt i))).pick) ∧
    ∃ n, ∀ d ≥ n, B.stage.Offered d B.stage.result ∧
      ∀ v, (entry (reached v)).verify d ∧
        entry (reached v) ∈ Offers (maps (origin v)) B
          ((X.F.obj (atSite (origin v))).issued.symm (p v)) d

omit [Finite L] [Fintype H] in
theorem recover (k : Y.I) (leg : ∀ i, target i ⟶ k) :
    realizesAt atSite origin p target whereAt action k leg
      (replay.delivered atSite origin p target whereAt action k leg) := by
  let B := Y.F.obj k
  let movement (i) := action i ≫ Y.F.map (leg (whereAt i))
  let out := replay.delivered atSite origin p target whereAt action k leg
  choose maps known using fun i => (movement i).valid
  refine ⟨maps,known,?_⟩
  obtain ⟨m,ready⟩ := atStage (A := B) out
  let _ := Fintype.ofFinite P
  choose bounds found using fun v =>
    Readback.annotated _ _ _ _ _ (known (origin v) ((X.F.obj _).issued.symm (p v)))
  refine ⟨max m (Finset.univ.sup bounds),fun d le =>
    ⟨(ready d (le_trans (le_max_left ..) le)).1,fun v =>
      ⟨(ready d (le_trans (le_max_left ..) le)).2 v,found v d ?_⟩⟩⟩
  exact le_trans (Finset.le_sup (f := bounds) (Finset.mem_univ _))
    (le_trans (le_max_right ..) le)

theorem receive (f : X.value ⟶ Y.value)
    (rep : ∀ i, IndDiagram.Represents f (atSite i) (target (whereAt i)) (action i))
    (links : List (Σ i j : I, atSite i ⟶ atSite j))
    (others : List (Σ i j : H, target i ⟶ target j))
    (a b : L → P) (query : L → EventSpan.Test) :
    ∃ k, ∃ legs : ∀ i, target i ⟶ k, (∀ d ∈ others, d.2.2 ≫ legs d.2.1 = legs d.1) ∧
      (∀ d ∈ links, X.F.map d.2.2 ≫ action d.2.1 ≫ Y.F.map (legs (whereAt d.2.1)) =
        action d.1 ≫ Y.F.map (legs (whereAt d.1))) ∧
      ∀ l, ∀ h : k ⟶ l,
        let reached := replay.delivered atSite origin p target whereAt action l (fun i => legs i ≫ h)
        let actual := fun v => replay.carry f (replay.atStage X _ (p v))
        (∀ v, replay.atStage Y l (reached v) = actual v) ∧
        (∀ i, (query i).holds replay (actual (a i)) (actual (b i)) ↔
          (query i).here replay (reached (a i)) (reached (b i))) ∧
        realizesAt atSite origin p target whereAt action l (fun i => legs i ≫ h) reached := by
  obtain ⟨k,u,aligned,squares,seen⟩ :=
    replay.receive atSite origin p target whereAt action f rep links others a b query
  exact ⟨k,u,aligned,squares,fun l h => ⟨(seen l h).1,(seen l h).2,
    recover atSite origin p target whereAt action l (fun i => u i ≫ h)⟩⟩

#print axioms full_source
#print axioms exactAt
#print axioms receive

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
