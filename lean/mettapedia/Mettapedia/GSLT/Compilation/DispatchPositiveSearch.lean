module

public import Mettapedia.GSLT.Compilation.DispatchSourceResolution
public import Mettapedia.GSLT.Control.ApproximatingSearch

/-! # Fair positive search through authored guard and trial rules

Both the proof depth of each guest rewrite and the number of rewrites per
service grow with the query budget. Replies are combined along the declared
arm order. Each answer has a finite witness even if another execution of the
same guard, or an earlier private trial, can continue forever.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchPositiveSearch
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Correctness
open Control.FairOccurrenceEnumeration
open DeterministicSegments (firstReply)
open DispatchSourceResolution (Source Result Resolves)
open PrefixVerdicts (Verdict)
variable {A : Type}

def silentSteps (env : RelationEnv) (lang : LanguageDef.Source) (read : Pattern → Option A) (b : Nat) (x : Pattern) : List Pattern :=
  if (read x).isNone then (ScopedSearch.steps env lang b x).map Prod.snd else []

private theorem silent_exact (env : RelationEnv) (lang : LanguageDef.Source) (read : Pattern → Option A) (x : Pattern) :
    Enumerates (fun b => silentSteps env lang read b x) (fun y => (read x).isNone = true ∧ Step env lang x y) := by
  constructor
  · intro b y h
    unfold silentSteps at h
    split at h
    next quiet =>
      obtain ⟨⟨w,z⟩,member,rfl⟩ := List.mem_map.mp h
      exact ⟨quiet,w,ScopedSearch.steps_sound env lang member⟩
    next => contradiction
  · rintro y ⟨quiet,w,legal⟩
    have returned := (CallConversion.returns_iff_checked env lang .schematic x y w).mpr
      ((checkStep_eq_some_iff env lang w).mpr legal)
    obtain ⟨n,later⟩ := (ScopedSearch.answers_with ScopedSearch.unchanged_exact
      (ScopedPremiseCorrespondence.RequestInputs.translate .schematic env lang) [] (.inl x)).complete _ returned
    refine ⟨n,fun b hb => ?_⟩
    simp only [silentSteps,quiet,↓reduceIte,List.mem_map]
    exact ⟨(w,y),(ScopedSearch.mem_witnesses ..).mpr (later (2 * b) (by omega)),rfl⟩

def replies (env : RelationEnv) (lang : LanguageDef.Source) (read : Pattern → Option A) (x : Pattern) (b : Nat) :=
  (boundedEndpoints (silentSteps env lang read) b x).filterMap read

theorem replies_exact (env : RelationEnv) (lang : LanguageDef.Source) (read : Pattern → Option A) (x : Pattern) :
    Enumerates (replies env lang read x) (firstReply (Step env lang) read x) :=
  (endpoints_enumerate (silent_exact env lang read) x).filterMap read

def answers (s : Source) : List String → Pattern → Nat → List Result
  | [],w,_ => [(.exhausted,w)]
  | arm::rest,w,b =>
    (replies s.env s.language s.guardReply (s.guardTerm arm w) b).flatMap fun
      | .pending => [(.pending arm,w)]
      | .no => answers s rest w b
      | .yes => (replies s.env s.language s.trialReply (s.trialTerm arm w) b).flatMap fun
        | (none,v) => answers s rest (s.mode.isolation.afterFailure w v) b
        | (some a,v) => [(.commit arm a,s.mode.afterSuccess w v)]

/-- Every result that is present is sound, and every source result remains
    present at every sufficiently large budget. The latter is pointwise
    even when there are infinitely many distinct results. -/
theorem exact_answers (s : Source) (arms : List String) (w : Pattern) :
    Enumerates (answers s arms w) (Resolves s arms w) := by
  induction arms generalizing w with
  | nil => exact Enumerates.single _
  | cons arm rest ih =>
    apply (replies_exact s.env s.language s.guardReply (s.guardTerm arm w)).bind
    intro verdict _
    cases verdict with
    | pending => exact Enumerates.single _
    | no => exact ih w
    | yes =>
      apply (replies_exact s.env s.language s.trialReply (s.trialTerm arm w)).bind
      rintro ⟨value,v⟩ _
      cases value with
      | none => exact ih _
      | some a => exact Enumerates.single _

def ask (s : Source) (arms : List String) (w : Pattern) (accept : Result → Bool) (budget : Nat) : Verdict :=
  if (answers s arms w budget).any accept then .yes else .pending

theorem asks_eventually (s : Source) (arms : List String) (w : Pattern) (accept : Result → Bool) :
    (∃ r, Resolves s arms w r ∧ accept r = true) ↔ ∃ n, ∀ b ≥ n, ask s arms w accept b = .yes := by
  have hit (b : Nat) : ask s arms w accept b = .yes ↔ ∃ r ∈ answers s arms w b, accept r = true := by
    unfold ask
    split <;> simp_all
  constructor
  · rintro ⟨r,legal,h⟩
    obtain ⟨n,found⟩ := (exact_answers s arms w).complete r legal
    exact ⟨n,fun b hb => (hit b).mpr ⟨r,found b hb,h⟩⟩
  · rintro ⟨n,done_⟩
    obtain ⟨r,found,h⟩ := (hit n).mp (done_ n le_rfl)
    exact ⟨r,(exact_answers s arms w).sound n r found,h⟩

end Mettapedia.GSLT.Compilation.DispatchPositiveSearch
