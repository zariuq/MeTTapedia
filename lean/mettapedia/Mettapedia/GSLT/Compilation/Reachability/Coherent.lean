module

public import Mettapedia.GSLT.Compilation.Reachability.NormalForms

/-!
# Evaluation with coherent canonical forms

Enumerating every spelling is unnecessary when a language already has
a proof of coherence. Use its generated successor reader, retaining
the rule interpretation and typing discipline of that proof. A failed
lookup leaves the row open. The queue visits canonical states, while
the result predicate is interpreted at the original subject.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.Compilation.Correctness
open BottomUp.ReferenceSearch (Row Search)

open Relation

namespace CoherentSearch

variable {env : RelationEnv} {L : LanguageDef.Source} {fuel : ℕ}
    (F : CanonicalForms env L fuel) {s t : Pattern}

abbrev machine :=
  canonicalStructure env L F.canon F.domain F.reading

def edge (s t : Pattern) := (machine F).step s .any t

def read (s : Pattern) : Row Pattern :=
  match (ownSuccessors F).list .any s with
  | none => ⟨[],false⟩
  | some xs => ⟨(xs.filter F.domain).map F.canon, xs.all F.domain⟩

/-- Coherence supplies every required representative even if conversion
alone would have an infinite search space. -/
theorem valid (s : Pattern) : (read F s).Valid (edge F) s := by
  unfold read
  split
  · exact ⟨by simp,by simp⟩
  · next xs listed =>
    constructor
    · intro t seen
      obtain ⟨u,mem,rfl⟩ := List.mem_map.mp seen
      obtain ⟨hit,admitted⟩ := List.mem_filter.mp mem
      have step := (ownSuccessors F).sound listed u hit
      exact ⟨(referenceStructure_saturated env L F.reading).stepTarget
        (F.canonical.indistinct admitted) step,F.canonical.admitted_canon admitted,
        F.canonical.idempotent admitted⟩
    · rintro full t ⟨step,_,fixed⟩
      obtain ⟨u,mem,equiv⟩ := (ownSuccessors F).complete listed t step
      have admitted := List.all_eq_true.mp (show xs.all F.domain = true from full) u mem
      exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨mem,admitted⟩,
        (F.canonical.same admitted equiv).trans fixed⟩

def evaluate (visits : ℕ) (s : Pattern) :=
  Search.run (read F) visits (Search.beginAt (F.canon s))

theorem resume (before after : ℕ) (s : Pattern) :
    Search.run (read F) after (evaluate F before s) = evaluate F (before + after) s :=
  (Search.run_add _ _ _ _).symm

theorem canonical_iff (goal : F.domain t = true) :
    (machine F).sat Env.closed (normalForm t) s ↔
      ReflTransGen (edge F) s (F.canon t) ∧ ¬∃ y, edge F (F.canon t) y := by
  constructor
  · intro holds
    refine holds {x | ReflTransGen (edge F) x (F.canon t) ∧ ¬∃ y, edge F (F.canon t) y} ?_
    rintro x (⟨⟨_,_,eq⟩,stop⟩ | ⟨y,step,path,quiet⟩)
    · subst x
      exact ⟨.refl,fun ⟨y,e⟩ => stop y e⟩
    · exact ⟨.head step path,quiet⟩
  · rintro ⟨path,quiet⟩ closed prefixed
    induction path using ReflTransGen.head_induction_on with
    | refl =>
      exact prefixed _ (.inl ⟨⟨F.canonical.object goal,goal,rfl⟩,fun y step => quiet ⟨y,step⟩⟩)
    | head step _ ih => exact prefixed _ (.inr ⟨_,step,ih⟩)

/-- Conversion preserves each forward behavioural question on the
part of the language reached from the subject. -/
theorem behaviour
    (preserved : ∀ x, Reached env L F.reading s x → F.domain x = true)
    (formula : Formula 0) (forward : formula.behaviouralForward = true) :
    (referenceStructure env L F.reading).sat Env.closed formula s ↔
      (machine F).sat Env.closed formula (F.canon s) := by
  have direct := (reachableMorphism (relEnv := env) (language := L) (reading := F.reading) s).sat_iff
    formula forward (StepMorphism.envPreimage_closed _) ⟨s,.refl⟩
  have via := (canonMorphism F.canonical preserved).sat_iff formula forward
    (StepMorphism.envPreimage_closed _) ⟨s,.refl⟩
  exact direct.symm.trans via

theorem observation
    (preserved : ∀ x, Reached env L F.reading s x → F.domain x = true)
    (goal : F.domain t = true) :
    (referenceStructure env L F.reading).sat Env.closed (normalForm t) s ↔
      ReflTransGen (edge F) (F.canon s) (F.canon t) ∧ ¬∃ y, edge F (F.canon t) y :=
  (behaviour F preserved (normalForm t) rfl).trans (canonical_iff F goal)

theorem reported {visits : ℕ}
    (preserved : ∀ x, Reached env L F.reading s x → F.domain x = true)
    (goal : F.domain t = true) (seen : F.canon t ∈ (evaluate F visits s).forms) :
    (referenceStructure env L F.reading).sat Env.closed (normalForm t) s :=
  (observation F preserved goal).mpr
    ((Search.initial.run (start := F.canon s) (valid F) visits).form seen)

theorem decides {visits : ℕ} {runnable : Bool}
    (preserved : ∀ x, Reached env L F.reading s x → F.domain x = true)
    (done : status (evaluate F visits s) runnable = .complete) (goal : F.domain t = true) :
    F.canon t ∈ (evaluate F visits s).forms ↔
      (referenceStructure env L F.reading).sat Env.closed (normalForm t) s :=
  ((Search.initial.run (start := F.canon s) (valid F) visits).form_iff
    ((complete_iff _ _).mp done) _).trans (observation F preserved goal).symm

end CoherentSearch
end Mettapedia.GSLT.Compilation.Reachability
