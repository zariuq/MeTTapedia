module

public import Mettapedia.GSLT.Compilation.FiniteInference.RegularObservationLaw
public import Mettapedia.GSLT.Compilation.CommittedStopping

/-! # Positive probability and an actual compiled observation

A finite stochastic table gives a quantitative reading of an object
rewrite relation when its positive transitions cover exactly the object's
successors. The encoded region can sit inside a larger language. On that
region a finite word observer can accept along a physical Transform run
exactly when its stochastic observation has positive probability.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteInference.RegularSupportSemantics

open Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Hypercube
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel (markovSequenceMeasure)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open StoppingMonitor (Reading)
open ExactFirstPassage (Table Represents)
open RegularFirstPassage (rows goal start)
open scoped ENNReal

variable {n m : Nat} {A : Type}

/-- Read back a path through a successor-complete finite code. This
allows different codes to denote the same object. -/
private theorem paths {D : Type} {S : GSLT} (code : D → S.Term) (edge : D → D → Prop)
    (covers : ∀ d v, S.Step (code d) v ↔ ∃ e, edge d e ∧ code e = v) (d : D) (v : S.Term) :
    S.MultiStep (code d) v ↔ ∃ e, Relation.ReflTransGen edge d e ∧ code e = v := by
  constructor
  · intro path
    generalize h : code d = x at path
    induction path generalizing d with
    | refl x => exact ⟨d,.refl,h⟩
    | @step x u z first _ ih =>
      obtain ⟨c,one,eq⟩ := (covers d u).mp (h.symm ▸ first)
      obtain ⟨e,more,last⟩ := ih c eq
      exact ⟨e,more.head one,last⟩
  · rintro ⟨e,path,rfl⟩
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head head _ ih => exact .step ((covers _ _).mpr ⟨_,head,rfl⟩) ih

theorem positive_iff {S : GSLT} (code : Fin n → S.Term) (a : Table n) (K : Fin n → Prob (Fin n))
    (rep : Represents a K) (covers : ∀ x v, S.Step (code x) v ↔ ∃ y, 0 < a x y ∧ code y = v)
    (read : Reading S A) (automaton : DFA A (Fin m)) [DecidablePred (· ∈ automaton.accept)] (s : Fin n) :
    0 < markovSequenceMeasure (FirstPassagePathLaw.model K s)
      {ω | ∃ t, (ObserverPathMeasure.wordAt ω (t+1)).map (read.read ∘ code) ∈ automaton.accepts} ↔
    ∃ (t : S.Term) (p : IndexedOperational.ExecutionPath S (code s) t),
      read.read (code s) :: StoppingMonitor.letters read p ∈ automaton.accepts := by
  let δ := fun (q : Fin m) (x : Fin n) => automaton.step q (read.read (code x))
  let accept := fun q => decide (q ∈ automaton.accept)
  let sub := StopAtObservation.stopped (StoppingMonitor.goal read automaton)
  let lift (z : Fin (n*m)) : sub.Term := (code (finProdFinEquiv.symm z).1,(finProdFinEquiv.symm z).2)
  have coordsAt (x : Fin n) (q : Fin m) : lift (finProdFinEquiv (x,q)) = (code x,q) :=
    congrArg (fun z : Fin n × Fin m => (code z.1,z.2)) (finProdFinEquiv.symm_apply_apply (x,q))
  let E := QualitativeFirstPassage.Edge (rows K δ) (goal accept)
  have exactEdge (z : Fin (n*m)) (v : sub.Term) : sub.Step (lift z) v ↔ ∃ u, E z u ∧ lift u = v := by
    obtain ⟨⟨x,q⟩,rfl⟩ := finProdFinEquiv.surjective z
    obtain ⟨v,r⟩ := v
    rw [coordsAt]
    change (¬ q ∈ automaton.accept) ∧ S.Step (code x) v ∧ r = automaton.step q (read.read v) ↔ _
    constructor
    · rintro ⟨running,move,rfl⟩
      obtain ⟨y,pos,rfl⟩ := (covers x _).mp move
      refine ⟨finProdFinEquiv (y,δ q y),⟨?_,?_⟩,coordsAt y (δ q y)⟩
      · simpa [goal,accept] using running
      · rw [← RegularFirstPassage.represents a K rep δ,RegularFirstPassage.table_at,ite_eq_left rfl]
        exact_mod_cast pos
    · rintro ⟨u,⟨running,pos⟩,same⟩
      obtain ⟨⟨y,t⟩,rfl⟩ := finProdFinEquiv.surjective u
      have coords : code y = v ∧ t = r := by
        rw [coordsAt] at same
        exact ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩
      obtain ⟨rfl,rfl⟩ := coords
      rw [← RegularFirstPassage.represents a K rep δ,RegularFirstPassage.table_at] at pos
      split at pos
      · rename_i updates
        exact ⟨by simpa [goal,accept] using running,(covers x _).mpr ⟨y,by exact_mod_cast pos,rfl⟩,updates⟩
      · simp at pos
  have obsWord (w : List (Fin n)) (q : Fin m) : w.foldl δ q = automaton.evalFrom q (w.map (read.read ∘ code)) := by
    induction w generalizing q with
    | nil => rfl
    | cons x w ih => exact ih _
  have event := RegularObservationLaw.event K δ automaton.start s accept
  have eventEq : markovSequenceMeasure (FirstPassagePathLaw.model K s)
      {ω | ∃ t, (ObserverPathMeasure.wordAt ω (t+1)).map (read.read ∘ code) ∈ automaton.accepts} =
      markovSequenceMeasure (FirstPassagePathLaw.model (rows K δ) (start δ automaton.start s))
        {ω | ∃ t, goal accept (ω t) = true} := by
    simpa only [obsWord,accept,decide_eq_true_eq,DFA.mem_accepts,DFA.eval] using event.symm
  refine Iff.trans ?_ (StoppingMonitor.stopped_iff read automaton (code s))
  rw [eventEq,FirstPassagePathLaw.event_law,ENNReal.ofReal_pos,QualitativeFirstPassage.positive_iff]
  let initial := start δ automaton.start s
  have initialEq : lift initial = (code s,automaton.step automaton.start (read.read (code s))) := by
    exact coordsAt s (δ automaton.start s)
  constructor
  · rintro ⟨u,reaches,hit⟩
    refine ⟨lift u,initialEq ▸ (paths (S := sub) lift E exactEdge initial (lift u)).mpr ⟨u,reaches,rfl⟩,?_⟩
    exact of_decide_eq_true hit
  · rintro ⟨v,reaches,hit⟩
    obtain ⟨u,path,rfl⟩ := (paths (S := sub) lift E exactEdge initial v).mp (initialEq.symm ▸ reaches)
    exact ⟨u,path,decide_eq_true hit⟩

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Mettapedia.GSLT.Compilation.Uniform
open DemandTransformation (current runRules)
open CompiledMoveObservations.Language (objectSystem row)

/-- Two public compilations of the same query: an object run supplies a
witness, while arithmetic gives its probability. Strict positivity is
equivalent to the existence of such a physical witness. -/
theorem compiled {env : RelationEnv} {authored canonical : LanguageDef.Source} {type : TypeExpr} {supply : List String}
    (verified : CompiledGSLT.RunsAsSortedGSLT env authored canonical type supply)
    (bound : List TypeExpr) (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (code : Fin n → ObjectTerm canonical bound type) (a : Table n) (K : Fin n → Prob (Fin n))
    (rep : Represents a K) (covers : ∀ x v, TypedEquations.ObjectMove env canonical bound type (code x) v ↔
      ∃ y, 0 < a x y ∧ code y = v) (read : Expr → A) (monitor : DFA A (Fin m))
    [DecidablePred (· ∈ monitor.accept)] (s : Fin n) :
    ∃ program arithmetic, EquationRules.compile authored supply = .ok (runRules program EquationRules.moves) ∧
      RegularFirstPassage.compile? a (fun q x => monitor.step q (read (row canonical bound type (code x))))
        monitor.start s (fun q => decide (q ∈ monitor.accept)) = some arithmetic ∧
      ∀ (O : Type) [DecidableEq O] [Infinite O] (physical : SState O),
        let first := row canonical bound type (code s)
        ReadsBag physical {current first} → ∀ v : ℚ,
        Relation.ReflTransGen Transform.Firing {Transform.Fact.running arithmetic []} {.answer (.value v)} →
        (0 < v ↔ CommittedStopping.physicalAccepts (DemandRules.premiseRelations env canonical) program
          EquationRules.moves physical first read monitor) := by
  let encode := row canonical bound type
  let r := CompiledMoveObservations.reading (TypedEquations.ObjectMove env canonical bound type) (read ∘ encode)
  have pos := positive_iff (S := objectSystem env canonical bound type) code a K rep covers r monitor s
  have source := StoppingMonitor.stopped_iff r monitor (code s)
  obtain ⟨p,_,compiled,physicalEq⟩ := CommittedStopping.compiled_occurrences (A := A) (Q := Fin m) verified
  obtain ⟨ar,created,answer⟩ := RegularObservationLaw.dfa a K rep monitor (r.read ∘ code) s
  refine ⟨p,ar,compiled,created,?_⟩
  intro O dec inf physical
  dsimp only
  intro represented v run
  have value := (answer v).mp run
  rw [← Rat.cast_pos (K := ℝ),value]
  rw [ENNReal.toReal_pos_iff,and_iff_left (MeasureTheory.measure_lt_top _ _)]
  exact pos.trans (source.symm.trans (physicalEq bound legal (code s) O physical represented read monitor).symm)

end Mettapedia.GSLT.Compilation.FiniteInference.RegularSupportSemantics
