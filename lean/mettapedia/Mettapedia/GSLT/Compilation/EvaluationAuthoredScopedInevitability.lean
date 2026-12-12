module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedStutter
public import Mettapedia.GSLT.Core.InevitableObservation

/-! # Visible stuttering, exhaustive search and all-path value observation

The test compares the touched object and the physical label of its
occurrence. The frame theorem supplies equality for every other object
and label. Repetition preserves the data and grows the real equation log.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Control.AuthoredEvaluation (AnswerDemand)
open InevitableObservation (Inevitable)
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq
variable {p : Compiled}

def Session.repeats? (w : Session p) (o : Nat) (can : Write Nat → Bool) : Bool :=
  (w.advance o can).any fun (_,z) => decide (z.objects[o]? = w.objects[o]? ∧ z.store.label o = w.store.label o)

theorem Session.repeats_iff (w : Session p) (o : Nat) (can : Write Nat → Bool) :
    w.repeats? o can = true ↔ ∃ h k', (h,w.withLog k') ∈ w.advance o can := by
  constructor
  · intro test
    obtain ⟨⟨h,z⟩,used,same⟩ := List.any_eq_true.mp test
    obtain ⟨objectEq,labelEq⟩ := of_decide_eq_true same
    obtain ⟨tableEq,liveEq,others,_⟩ := Session.step_effect used
    have rows : z.objects = w.objects := List.ext_getElem? fun j => by
      by_cases eq : j = o
      · exact eq ▸ objectEq
      · exact (others j eq).2
    have labels : z.store.label = w.store.label := funext fun j => by
      by_cases eq : j = o
      · exact eq ▸ labelEq
      · exact (others j eq).1
    have physical : z.store = w.store := congrArg₂ Store.mk liveEq labels
    have state : z = w.withLog z.knowledge := by
      cases z; cases w; simp_all [Session.withLog]
    exact ⟨h,z.knowledge,state ▸ used⟩
  · rintro ⟨h,k,used⟩
    exact List.any_eq_true.mpr ⟨_,used,by simp [Session.withLog]⟩

private def logAt (k : EquationStore Tree) (a b : Tree) : Nat → EquationStore Tree
  | 0 => k
  | n+1 => logAt k a b n ++ [(a,a),(b,b)]

theorem Session.repeats_observations (w : Session p) (o : Nat) (can : Write Nat → Bool)
    (valid : consistent? w.knowledge = true) (check : w.repeats? o can = true) (silent : w.value? o = none) :
    (∀ n, (w.ask o can .all n).status = .pending) ∧
      ¬ Inevitable (Session.Edge o can) (fun z => (z.value? o).isSome) w := by
  obtain ⟨h,k',first⟩ := (Session.repeats_iff w o can).mp check
  refine ⟨Session.loop_pending first valid,?_⟩
  obtain ⟨_,_,_,a,b,record⟩ := Session.step_effect first
  change k' = w.knowledge ++ [(a,a),(b,b)] at record
  let ks := logAt w.knowledge a b
  have good (j : Nat) : consistent? (ks j) = true := by
    induction j with
    | zero => exact valid
    | succ j ih => simpa [ks,logAt,consistent?] using ih
  let stream := fun j => w.withLog (ks j)
  intro inevitable
  apply ((InevitableObservation.maximal_runs_iff w).mp inevitable).1
  refine ⟨stream,rfl,fun j => ⟨?_,?_⟩⟩
  · intro hit
    obtain ⟨v,published⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨sort,t,at_,value,typed,live,_,physical⟩ := (Session.published_iff _ _ _).mp published
    have atStart := (Session.published_iff w o v).mpr ⟨sort,t,at_,value,typed,live,valid,physical⟩
    rw [silent] at atStart; contradiction
  · have again := Session.replay first valid (ks j) (good j)
    change (_,w.withLog (ks j ++ k'.drop w.knowledge.length)) ∈ _ at again
    rw [record,List.drop_left] at again
    exact ⟨_,again⟩

#print axioms Session.repeats_observations
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
