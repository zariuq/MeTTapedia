module

public import Mettapedia.GSLT.Compilation.Correctness.PathCitations
public import Mettapedia.GSLT.Compilation.Correctness.DeclarationSupport

/-!
# Exact declaration support of paths modulo conversion

A decomposition of a path is structural. A step at converted
endpoints uses its original rule. All the supporting equations are
entered separately. Restricting the rules thus checks each actual
declaration used in the run, including those for conversion proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Hosting.Premises CallReturn
open ReturnReplay (Reader Restriction Move)

namespace PathConversion

variable {Q T R K X : Type} [DecidableEq X] [DecidableEq Q]
  {P P' : Program Q Unit T R} (read : Q → PathPremises.Shape X)
  {base : Reader P K} {part : Reader P' K} {keep : K → Bool}

def keepCenter (keep : K → Bool) : Ticket Q K → Bool
  | .inl k | .inr (_,k) => keep k

theorem restricts (h : Restriction base part keep) :
    Restriction (reader read base) (reader read part) (keepCenter keep) := by
  refine ⟨?_,h.tests,rfl⟩
  intro q t
  cases t with
  | inl k => cases ok : keep k <;> simp [reader,keepCenter,h.clauses,ok]
  | inr pair =>
    obtain ⟨u,k⟩ := pair
    cases checked : aligned read q u <;> cases ok : keep k <;>
      simp [reader,keepCenter,h.clauses,ok,checked]

end PathConversion

namespace PathPremises

variable {Q T R K X : Type} [DecidableEq X] [DecidableEq Q]
  {P P' : Program Q Unit T R} (read : Q → Shape X)
  {base : Reader P K} {part : Reader P' K} {keep : K → Bool}

def keepEdge (keep : K → Bool) : K ⊕ List Q → Bool
  | .inl k => keep k
  | .inr _ => true

theorem restricts (h : Restriction base part keep) :
    Restriction (reader read base) (reader read part) (keepEdge keep) := by
  refine ⟨?_,h.tests,rfl⟩
  intro q t
  cases t with
  | inl k =>
    cases viewed : path read q <;> cases ok : keep k <;>
      simp [reader,keepEdge,h.clauses,ok,viewed]
  | inr _ => rfl

end PathPremises

namespace ModuleGrammar.PathSources

open LanguageDef.ModuleSource hiding Scope Origin
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open DeclarationComposition
open ParametricDecode (Context)
open ParametricJoins (Scope Origin)
open FamilyFormation hiding Scope Context Entry

variable {V : Type} (c : Context) (B : Frame (ParametricSource.objects c.signature V))

private theorem retained (keep : Replay.Ticket c.signature B → Bool) (moves : Paths.Record c.signature B) :
    (moves.filterMap Move.entry?).all (PathPremises.keepEdge (PathConversion.keepCenter keep)) =
      (entries moves).all keep := by
  induction moves with
  | nil => rfl
  | cons m ms ih =>
    cases m with
    | enter t =>
      rcases t with (k|⟨u,k⟩)|ks <;>
        simp only [entries,List.filterMap_cons,Move.entry?,List.all_cons,
          PathPremises.keepEdge,PathConversion.keepCenter,Bool.true_and,ih]
    | _ => exact ih

variable [DecidableEq V] [DecidableEq B.Names] (C : GuardedPremises.Interpretation B)

attribute [local instance] Paths.pointEq
local instance : DecidableEq (Request c.signature B) := PremiseValues.sourceRequestEq c.signature B

def replayAt (s : Scope) (keep : Origin → Bool) :=
  PathPremises.replay (Paths.observe c.signature B)
    (PathConversion.reader (Paths.observe c.signature B)
      (Replay.reader c.signature B C (fun site _ => Citations.active s keep site = true)))

theorem replay_support {s : Scope} (keep : Origin → Bool) (q : Request c.signature B)
    {moves : Paths.Record c.signature B} {refs} (written : citations s moves = some refs) :
    replayAt c B C s keep q moves =
      (refs.all (Citations.keeps keep) && Paths.replay c.signature B C q moves) := by
  let view := Paths.observe c.signature B
  have center := PathConversion.restricts view (Citations.restricts c B C s keep)
  have run := (PathPremises.restricts view center).run #[] (fun _ _ => 1)
    moves ⟨.call q,[]⟩
  unfold citations at written
  rw [retained,Citations.collected written] at run
  unfold replayAt Paths.replay Paths.source PathPremises.replay
  rw [run]
  cases refs.all (Citations.keeps keep) <;> rfl

theorem least {s : Scope} (q : Request c.signature B)
    {moves : Paths.Record c.signature B} {refs}
    (written : citations s moves = some refs) (valid : Paths.replay c.signature B C q moves)
    (keep : Origin → Bool) :
    replayAt c B C s keep q moves ↔ ∀ o ∈ Citations.support refs, keep o := by
  rw [replay_support c B C keep q written,valid,Bool.and_true,Citations.keeps_iff]

/-- A common stage for all rules and all conversion steps in one
proof. A stage need only supply the occurrences used by this run. -/
theorem at_one_stage {I : Type*} [Nonempty I] (stage : I → Origin → Bool)
    (directed : Directed (fun p q : Origin → Bool => ∀ o, p o → q o) stage)
    {s : Scope} (q : Request c.signature B) {moves : Paths.Record c.signature B} {refs}
    (written : citations s moves = some refs)
    (present : ∀ o ∈ Citations.support refs, ∃ i, stage i o) :
    Paths.replay c.signature B C q moves ↔ ∃ i, replayAt c B C s (stage i) q moves := by
  constructor
  · intro valid
    obtain ⟨i,covered⟩ := Citations.gathered stage directed _ present
    exact ⟨i,(least c B C q written valid (stage i)).mpr covered⟩
  · rintro ⟨i,accepted⟩
    rw [replay_support c B C (stage i) q written,Bool.and_eq_true] at accepted
    exact accepted.2

theorem selected_iff (s : Scope) (keep : Origin → Bool) (q : Request c.signature B) :
    (∃ moves, replayAt c B C s keep q moves) ↔
      PathConversion.AnswersTo (Paths.observe c.signature B)
        (FamilyFormation.selected c.signature B C (fun site _ => Citations.active s keep site = true)) q :=
  PathPremises.replay_iff (Paths.observe c.signature B) _
    (PathConversion.complete (Paths.observe c.signature B) _
      (Paths.checked c.signature B C (fun site _ => Citations.active s keep site = true))) q

/-- Under a directed covering of the declarations, both a path and
all of its supporting conversions already hold at a common stage.
The local hypotheses and types of the intermediate points stay fixed. -/
theorem directed_iff {I : Type*} [Nonempty I] (stage : I → Origin → Bool)
    (directed : Directed (fun p q : Origin → Bool => ∀ o, p o → q o) stage)
    {typed : String → Bool} {target : Target} {docs} (read : Selected typed target docs c) :
    ∃ deps e s, Citations.layout typed docs (fun src => choose src target) = some (deps,e,s) ∧
      ((∀ o ∈ s.rules.map (·.origin), ∃ i, stage i o) →
      ∀ q : Request c.signature B,
        PathConversion.AnswersTo (Paths.observe c.signature B) (program c.signature B C) q ↔
          ∃ i, PathConversion.AnswersTo (Paths.observe c.signature B)
            (FamilyFormation.selected c.signature B C
              (fun site _ => Citations.active s (stage i) site = true)) q) := by
  obtain ⟨deps,e,s,atTree,all⟩ := named typed target docs c B read
  refine ⟨deps,e,s,atTree,?_⟩
  intro coverage q
  rw [← Paths.executable]
  constructor
  · rintro ⟨moves,yes⟩
    obtain ⟨refs,observed⟩ := (all moves).1
    have issued : ∀ o ∈ Citations.support refs, o ∈ s.rules.map (·.origin) :=
      fun _ m => Citations.declaration c B (tickets := entries moves) observed m
    obtain ⟨i,visible⟩ := (at_one_stage c B C stage directed q observed
      (fun o m => coverage o (issued o m))).mp yes
    exact ⟨i,(selected_iff ..).mp ⟨moves,visible⟩⟩
  · rintro ⟨i,supported⟩
    obtain ⟨moves,yes⟩ := (selected_iff ..).mpr supported
    obtain ⟨refs,observed⟩ := (all moves).1
    rw [replay_support c B C (stage i) q observed,Bool.and_eq_true] at yes
    exact ⟨moves,yes.2⟩

#print axioms directed_iff
#print axioms selected_iff
#print axioms at_one_stage
#print axioms least
#print axioms replay_support

end ModuleGrammar.PathSources
end Mettapedia.GSLT.Compilation.Correctness
