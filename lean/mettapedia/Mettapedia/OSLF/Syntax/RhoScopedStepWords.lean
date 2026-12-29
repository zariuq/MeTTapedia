module

public import Mettapedia.OSLF.Syntax.RhoScopedClassCodec
public import Mettapedia.OSLF.Syntax.RhoScopedComputedSteps

/-!
# An effective labelled transition relation on finite words

A request contains the scope, the source class and the supplied partner.
Words for residuals also contain their own scope and sort. The comparison
is between the mathematical finite-alphabet relation and the original
source relation. It covers both directions on arbitrary words, including
rejection of malformed or noncanonical queries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RhoScopedSearch

open RhoSchema RhoQuotationClassFibres RhoEquationConstructorControls
open RhoSchema.IntrinsicEncoding RhoIntrinsicReadback RhoCanonicalNamePairs
open RhoIntrinsicCanonicalBag RhoScopedConstructorInventory
open RhoScopedReactionReadout RhoScopedParallelEvents RhoScopedParallelInventory
open MeTTaIL.Syntax

variable {Γ Δ : Ctx sig}

open RhoScopedParallelContexts RhoScopedParallelReactiveSystem
open Mettapedia.GSLT.RedexRelativeCongruence

local instance (Γ : Ctx sig) : DecidableEq (Process Γ) :=
  equationClassDecision Γ Srt.pr

local instance (Γ : Ctx sig) : DecidableEq (Name Γ) :=
  equationClassDecision Γ Srt.nm

attribute [local instance] readingEq

open WireCodec
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.ScopedNativeServices (sorts sourceTerm)

namespace Words

abbrev Query := Σ Γ : Ctx sig, Process Γ × Process Γ

def codec : Codec Query :=
  Codec.sigma (Codec.list sorts) fun Γ =>
    Codec.prod (classCodec Γ .pr) (classCodec Γ .pr)

def ask (x partner : Process Γ) : Word :=
  Binary.encodeWith codec ⟨Γ,x,partner⟩

def answer (t : Process Γ) : Word :=
  Binary.encodeWith packed ⟨Γ,Srt.pr,t⟩

theorem answer_injective (Γ : Ctx sig) :
    Function.Injective (answer (Γ := Γ)) := by
  intro t u e
  have eq := Binary.encodeWith_injective packed e
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj eq).2)).2

theorem ask_iff (x y p q : Process Γ) :
    ask x p = ask y q ↔ x = y ∧ p = q := by
  unfold ask
  rw [(Binary.encodeWith_injective codec).eq_iff]
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq]

variable (permit : SourceRule → Bool)

def run (query : Word) : Option (List Word) := do
  let ⟨_,x,label⟩ ← Binary.canonicalDecodeWith codec query
  return (successors permit x label).map answer

def Produces (query out : Word) : Prop := ∃ results, run permit query = some results ∧ out ∈ results

theorem run_ask (x label : Process Γ) :
    run permit (ask x label) = some ((successors permit x label).map answer) := by
  unfold run ask
  rw [Binary.canonicalDecodeWith_encodeWith]
  rfl

theorem accepts_iff (query : Word) :
    (run permit query).isSome ↔ ∃ (Γ : Ctx sig) (x p : Process Γ), query = ask x p := by
  constructor
  · intro h
    cases e : Binary.canonicalDecodeWith codec query with
    | none => simp [run, e] at h
    | some q =>
      obtain ⟨Γ,x,p⟩ := q
      exact ⟨Γ,x,p,((Binary.canonicalDecodeWith_exact _ _ _).mp e).symm⟩
  · rintro ⟨Γ,x,p,rfl⟩
    rw [run_ask]
    rfl

theorem trailing_refused (x p : Process Γ) (tail : Word) (h : tail.isEmpty = false) :
    run permit (ask x p ++ tail) = none := by
  unfold run ask
  rw [Binary.canonicalDecodeWith_trailing_refused _ _ _ h]
  rfl

theorem nodup (query : Word) {results : List Word} (h : run permit query = some results) :
    results.Nodup := by
  obtain ⟨Γ,x,p,rfl⟩ := (accepts_iff permit query).mp (by rw [h]; rfl)
  rw [run_ask] at h
  rw [← Option.some.inj h]
  exact (successors_nodup permit _ _).map (answer_injective Γ)

theorem one_iff (x p y : Process Γ) :
    Produces permit (ask x p) (answer y) ↔
      ActIPO (reactionRules sourceRules (allows permit)) (arrow p) (arrow x) (arrow y) := by
  rw [← successors_iff]
  constructor
  · rintro ⟨results,h,member⟩
    rw [run_ask] at h
    rw [← Option.some.inj h] at member
    obtain ⟨t, ht, eq⟩ := List.mem_map.mp member
    exact (answer_injective Γ eq) ▸ ht
  · intro h
    exact ⟨_,run_ask permit _ _,List.mem_map.mpr ⟨_,h,rfl⟩⟩

/-- Neither a spurious edge nor an edge at an unrequested scope can
arise from an accepted pair of words. -/
theorem arbitrary_iff (query out : Word) :
    Produces permit query out ↔
      ∃ (Γ : Ctx sig) (x p y : Process Γ), query = ask x p ∧ out = answer y ∧
        ActIPO (reactionRules sourceRules (allows permit)) (arrow p) (arrow x) (arrow y) := by
  constructor
  · rintro ⟨results,h,member⟩
    obtain ⟨Γ,x,p,rfl⟩ := (accepts_iff permit query).mp (by rw [h]; rfl)
    rw [run_ask] at h
    rw [← Option.some.inj h] at member
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp member
    exact ⟨Γ,x,p,y,rfl,rfl,(successors_iff permit _ _ _).mp hy⟩
  · rintro ⟨Γ,x,p,y,rfl,rfl,step⟩
    exact (one_iff _ _ _ _).mpr step

theorem step_iff (x y : Term sig Γ .pr) :
    Produces permit (ask (project x) (zero Γ)) (packedWord y) ↔
      RhoScopedParallelEvents.Step (rules := sourceRules) (admitted := allows permit)
        (project x) (project y) :=
  (one_iff _ _ _ _).trans (step_iff_actIPO_identity _ _).symm

theorem parallel_iff (x y : Term sig [] .pr) :
    Produces allRules (ask (project x) (zero [])) (packedWord y) ↔ ParallelStepModE x y := by
  rw [step_iff, RhoScopedParallelSourceAdequacy.parallelStepModE_iff_event]
  have eq : allows allRules = withReflection := funext fun _ => propext (iff_true_intro rfl)
  rw [eq]

end Words

end Mettapedia.OSLF.Binding.RhoScopedSearch

