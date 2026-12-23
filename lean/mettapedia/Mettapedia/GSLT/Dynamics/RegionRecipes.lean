module

public import Mettapedia.GSLT.Dynamics.RegionPortfolio
public import Mettapedia.GSLT.Contracts.OccurrenceObservers
public import Mettapedia.Machines.AnswerCardinality
public import Mettapedia.Machines.VersionedValidation.Versions

/-!
# Recipes for a versioned region

The candidate and its refusal condition are the existing regional portfolio.
A recipe additionally checks the requested observation, the shape and side
conditions, any needed occurrence grade, and the stamp of the reads that
produced its input. Effects and retained state are part of the report at
every demand. Read validation alone does not authorize a publication.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes

open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Result observe covers determines_iff)
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Machines.AnswerCardinality (Grade Allows)
open Mettapedia.Machines.VersionedValidation
open Mettapedia.Machines.ReadOnlyQuery (Program Observation run)

abbrev Report (A Retained : Type) (demand : Demand) := Result A demand × Retained
local notation "AnswerTrace" => Mettapedia.GSLT.Contracts.OccurrenceObservers.Trace

def summarize {A Retained : Type} (demand : Demand) (result : AnswerTrace A × Retained) :
    Report A Retained demand :=
  (observe demand result.1, result.2)

-- The retained state includes effects and completion. We only weaken the
-- answer observation, never these parts of the result.
def boundary {Input A Retained : Type} (source : Input → AnswerTrace A × Retained) (demand : Demand) :
    Boundary Input (AnswerTrace A × Retained) (Report A Retained demand) where
  source := source
  summarize := summarize demand
  future :=
    { Question := { other : Demand // covers demand other = true }
      Answer := fun other => Report A Retained other.val
      read := fun other => summarize other.val }
  sufficient := by
    intro left right same other
    have answers : observe demand left.1 = observe demand right.1 :=
      congrArg (fun report : Report A Retained demand => report.1) same
    have retained : left.2 = right.2 := congrArg (fun report : Report A Retained demand => report.2) same
    change summarize other.val left = summarize other.val right
    exact Prod.ext ((determines_iff demand other.val).mpr other.property _ _ answers) retained

variable {Input A Retained : Type} (source : Input → AnswerTrace A × Retained)

structure GradeGuard where
  infer : (input : Input) → Option { g : Grade // Allows g (source input).1.flatten.length }
  allowed : Grade → Bool

def GradeGuard.check (guard : GradeGuard source) (input : Input) : Bool :=
  match guard.infer input with
  | none => false
  | some guess => guard.allowed guess.val

theorem GradeGuard.checked (guard : GradeGuard source) (input : Input) (accepted : guard.check source input = true) :
    ∃ g, Allows g (source input).1.flatten.length ∧ guard.allowed g = true := by
  unfold GradeGuard.check at accepted
  split at accepted
  · cases accepted
  · rename_i guess _
    exact ⟨guess.val, guess.property, accepted⟩

structure Recipe (Regime : Type) where
  licence : Demand
  shape : Input → Bool
  side : Input → Bool
  grade : Option (GradeGuard source)
  candidate : (requested : Demand) → covers licence requested = true → Candidate (boundary source requested) Regime

variable {source} {Regime : Type}

/-- A successful read carries a checked report. An unsupported read
returns no artifact and leaves the entrance unchanged. -/
def candidateOfChecked (demand : Demand) (method : Regime)
    (read : (input : Input) → Option { report // report = (boundary source demand).reference input })
    (estimate : Input → Estimate) (ordinal : Nat) : Candidate (boundary source demand) Regime where
  region :=
    { regime := method
      Artifact := Report A Retained demand
      attempt := fun input => match read input with
        | none => .declined input
        | some report => .committed report.val
      decode := id
      restores := by
        intro input restored failed
        dsimp only at failed
        split at failed
        · cases failed; rfl
        · cases failed
      exact := by
        intro input artifact ran
        split at ran
        · cases ran
        · rename_i report _
          cases ran
          exact report.property }
  estimate := estimate
  ordinal := ordinal

def Recipe.eligible (recipe : Recipe source Regime) (input : Input) : Bool :=
  recipe.shape input && recipe.side input &&
    match recipe.grade with
    | none => true
    | some guard => guard.check source input

section Versioned

variable {Ticket Key Cell Class : Type} {steps : Nat} [DecidableEq Class]
  (read : Ticket → Program Key Cell Input) (history : History steps Key Cell)
  (classOf : Key → Class) (version : Cut steps → Class → Nat)

structure Prepared where
  ticket : Ticket
  entered : Cut steps
  saved : Decision Class Key Cell Input
  recorded : saved = record classOf version history (read ticket) entered

def prepare (ticket : Ticket) (entered : Cut steps) : Prepared read history classOf version :=
  ⟨ticket, entered, record classOf version history (read ticket) entered, rfl⟩

variable {read history classOf version}

namespace Prepared

def current (region : Prepared read history classOf version) (now : Cut steps) : Bool :=
  decide (region.entered ≤ now) && checkStamp version now region.saved.stamp

def input (region : Prepared read history classOf version) : Input := region.saved.observation.answer

def liveInput (region : Prepared read history classOf version) (now : Cut steps) : Input :=
  (run (history now) (read region.ticket)).answer

theorem input_eq_live (region : Prepared read history classOf version) (now : Cut steps)
    (law : IsVersioning history classOf version) (live : region.current now = true) :
    region.input = region.liveInput now := by
  obtain ⟨forward, same⟩ := Bool.and_eq_true_iff.mp
    (show (decide (region.entered ≤ now) && checkStamp version now region.saved.stamp) = true from live)
  have stored := (checkStamp_iff _ _ _).mp same
  rw [region.recorded] at stored
  change StampAgrees version now
    (takeStamp classOf version region.entered (run (history region.entered) (read region.ticket)).reads) at stored
  unfold input liveInput
  rw [region.recorded]
  exact (congrArg Observation.answer (reuse_sound law (of_decide_eq_true forward) (read region.ticket) stored)).symm

end Prepared

def Recipe.offer (recipe : Recipe source Regime) (region : Prepared read history classOf version)
    (now : Cut steps) (demand : Demand) : Option (Candidate (boundary source demand) Regime) :=
  if licence : covers recipe.licence demand = true then
    if region.current now && recipe.eligible region.input then some (recipe.candidate demand licence) else none
  else none

theorem Recipe.offered (recipe : Recipe source Regime) (region : Prepared read history classOf version)
    (now : Cut steps) (demand : Demand) (candidate : Candidate (boundary source demand) Regime)
    (selected : recipe.offer region now demand = some candidate) :
    region.current now = true ∧ covers recipe.licence demand = true ∧ recipe.eligible region.input = true := by
  unfold Recipe.offer at selected
  split at selected
  · rename_i licence
    split at selected
    · rename_i accepted
      obtain ⟨current, eligible⟩ := Bool.and_eq_true_iff.mp accepted
      exact ⟨current, licence, eligible⟩
    · cases selected
  · cases selected

theorem Recipe.offers_iff (recipe : Recipe source Regime) (region : Prepared read history classOf version)
    (now : Cut steps) (demand : Demand) :
    (∃ candidate, recipe.offer region now demand = some candidate) ↔
      region.current now = true ∧ covers recipe.licence demand = true ∧ recipe.eligible region.input = true := by
  constructor
  · rintro ⟨candidate, selected⟩
    exact recipe.offered region now demand candidate selected
  · rintro ⟨live, licensed, eligible⟩
    exact ⟨recipe.candidate demand licensed, by simp [Recipe.offer, live, licensed, eligible]⟩

theorem Recipe.offered_grade (recipe : Recipe source Regime) (region : Prepared read history classOf version)
    (now : Cut steps) (demand : Demand) (candidate : Candidate (boundary source demand) Regime)
    (selected : recipe.offer region now demand = some candidate) (guard : GradeGuard source)
    (graded : recipe.grade = some guard) :
    ∃ g, Allows g (source region.input).1.flatten.length ∧ guard.allowed g = true := by
  have eligible := (recipe.offered region now demand candidate selected).2.2
  simp only [Recipe.eligible, graded] at eligible
  exact guard.checked source region.input (Bool.and_eq_true_iff.mp eligible).2

theorem Recipe.commit_exact (recipe : Recipe source Regime) (region : Prepared read history classOf version)
    (now : Cut steps) (law : IsVersioning history classOf version) (demand : Demand)
    (candidate : Candidate (boundary source demand) Regime)
    (selected : recipe.offer region now demand = some candidate)
    (artifact : candidate.region.Artifact) (ran : candidate.region.attempt region.input = .committed artifact) :
    candidate.region.decode artifact = (boundary source demand).reference (region.liveInput now) := by
  rw [← region.input_eq_live now law (recipe.offered region now demand candidate selected).1]
  exact candidate.region.exact _ _ ran

def catalogue (recipes : List (Recipe source Regime)) (region : Prepared read history classOf version)
    (now : Cut steps) (demand : Demand) : List (Candidate (boundary source demand) Regime) :=
  RegionPortfolio.gather (recipes.map (fun recipe => recipe.offer region now demand))

theorem catalogue_current (recipes : List (Recipe source Regime)) (region : Prepared read history classOf version)
    (now : Cut steps) (demand : Demand) (candidate : Candidate (boundary source demand) Regime)
    (chosen : candidate ∈ catalogue recipes region now demand) :
    region.current now = true := by
  rw [catalogue, RegionPortfolio.mem_gather, List.mem_map] at chosen
  obtain ⟨recipe, _, offer⟩ := chosen
  exact (recipe.offered region now demand candidate offer).1

def execute (recipes : List (Recipe source Regime)) (region : Prepared read history classOf version)
    (now : Cut steps) (demand : Demand) : Report A Retained demand :=
  if region.current now then RegionPortfolio.execute region.input (catalogue recipes region now demand)
  else (boundary source demand).reference (region.liveInput now)

theorem execute_exact (recipes : List (Recipe source Regime)) (region : Prepared read history classOf version)
    (now : Cut steps) (law : IsVersioning history classOf version) (demand : Demand) :
    execute recipes region now demand = (boundary source demand).reference (region.liveInput now) := by
  unfold execute
  split
  · rename_i accepted
    rw [RegionPortfolio.execute_exact, region.input_eq_live now law accepted]
  · rfl

theorem either_recipe (region : Prepared read history classOf version) (now : Cut steps)
    (law : IsVersioning history classOf version) (demand : Demand)
    (first second : Recipe source Regime) (left right : Candidate (boundary source demand) Regime)
    (leftAdmitted : first.offer region now demand = some left)
    (rightAdmitted : second.offer region now demand = some right) :
    left.region.execute region.input = right.region.execute region.input ∧
      right.region.execute region.input = (boundary source demand).reference (region.liveInput now) := by
  have leftExact : left.region.execute region.input = (boundary source demand).reference (region.liveInput now) := by
    rw [left.region.execute_eq_reference, region.input_eq_live now law (first.offered region now demand left leftAdmitted).1]
  have rightExact : right.region.execute region.input = (boundary source demand).reference (region.liveInput now) := by
    rw [right.region.execute_eq_reference, region.input_eq_live now law (second.offered region now demand right rightAdmitted).1]
  exact ⟨leftExact.trans rightExact.symm, rightExact⟩

end Versioned

end Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes
