module

public import Mettapedia.GSLT.Compilation.Correctness.LiveProgramQueue
public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionMachine
public import Mettapedia.GSLT.Compilation.Correctness.DerivedEventPaths

/-!
# Serving selected queries and equations in one live run

The log of a command determines both the primitive offers read in
order and the equality requests made along the way. These two lists
are the ports of a typed conversion receipt. For a finite batch,
a single finite depth bound suffices across all languages, as does
each larger bound. Commands which use the written representatives
only must still execute at depth zero. This statement concerns the recorded
calls. A particular proof of an equality needs its own certificate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
open Interface (Frames)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Selected)
open CallConversion (RequestAt)
open ScopedPremiseCorrespondence (answer Response)

open ConversionReads (Ports)
open TypedConversion (Recorded)
open Hosting.Premises.CallReturn (walk_iff)

structure Requirement (I : Type) where
  index : I
  first : Pattern
  proof : Witness
  last : Pattern
  ports : Ports

variable {I : Type} (system : I → FilteredExecution.Stage)

def RecordedAt (r : Requirement I) (T : Setoid Pattern) :=
  Recorded (system r.index).provider (system r.index).language T
    (.call (.inl r.first)) (answer (r.proof,r.last)) r.ports

def depthAt (i : I) (budget : ℕ) :=
  match (system i).reading with
  | .presentation => 0
  | .equational => budget

def Ready (r : Requirement I) :=
  match (system r.index).reading with
  | .presentation => RecordedAt system r (theory system (r.index,0))
  | .equational =>
    RecordedAt system r (equivalentSetoid (system r.index).provider (system r.index).language)

/-- All query and comparison indices are retained when passing to
a sufficiently high, shared layer. -/
theorem finite (r : Requirement I) : Ready system r ↔
    ∃ n : ℕ, ∀ m ≥ n, RecordedAt system r (theory system (r.index,depthAt system r.index m)) := by
  unfold Ready depthAt
  cases (system r.index).reading with
  | presentation => exact ⟨fun h => ⟨0,fun _ _ => h⟩,fun ⟨n,h⟩ => h n le_rfl⟩
  | equational =>
    dsimp only
    let L := (system r.index).language
    let E := (system r.index).provider
    have layer (m : ℕ) : theory system (r.index,m) = EquationClosure.level .schematic E L m :=
      ConditionalExecution.layer_eq E L .schematic m
    constructor
    · intro h
      obtain ⟨run,used,each⟩ := TypedConversion.Recorded.trace_iff.mp h
      obtain ⟨n,openings⟩ := EquationClosure.bounded .schematic E L _ each
      refine ⟨n,fun m le => ?_⟩
      rw [layer]
      exact TypedConversion.Recorded.trace_iff.mpr ⟨run,used,
        fun p hp => EquationClosure.later .schematic E L le _ _ (openings _ hp)⟩
    · rintro ⟨n,h⟩
      have replay := h n le_rfl
      rw [layer] at replay
      obtain ⟨run,used,each⟩ := TypedConversion.Recorded.trace_iff.mp replay
      exact TypedConversion.Recorded.trace_iff.mpr ⟨run,used,fun p hp => ⟨n,each p hp⟩⟩

theorem up (r : Requirement I) (n : ℕ)
    (h : RecordedAt system r (theory system (r.index,depthAt system r.index n))) : Ready system r := by
  unfold Ready
  unfold depthAt at h
  cases m : (system r.index).reading with
  | presentation => rw [m] at h; exact h
  | equational =>
    rw [m] at h
    obtain ⟨run,used,each⟩ := TypedConversion.Recorded.trace_iff.mp h
    refine TypedConversion.Recorded.trace_iff.mpr ⟨run,used,fun p hp => ⟨n,?_⟩⟩
    rw [← ConditionalExecution.layer_eq]
    exact each p hp

theorem common (rs : List (Requirement I)) (h : ∀ r ∈ rs, Ready system r) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ r ∈ rs, RecordedAt system r (theory system (r.index,depthAt system r.index m)) := by
  induction rs with
  | nil => exact ⟨0,fun _ _ _ a => nomatch a⟩
  | cons r rs ih =>
    obtain ⟨n,head⟩ := (finite system r).mp (h r List.mem_cons_self)
    obtain ⟨k,tail⟩ := ih (fun q mem => h q (List.mem_cons_of_mem _ mem))
    refine ⟨max n k,fun m le x mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl|u
    · exact head m (le_trans (Nat.le_max_left _ _) le)
    · exact tail m (le_trans (Nat.le_max_right _ _) le) x u

def observations {system : I → FilteredExecution.Stage} (p : Packet system) : Requirement I :=
  ⟨p.index,p.event.focus.first,p.event.focus.proof,p.event.focus.last,
    ⟨RelationReads.reads p.log.reverse, ConversionReads.changes p.log.reverse⟩⟩

universe u

variable [DecidableEq I] {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {G : Type} (X : Frames Tm Hom) (a : Obj) (prior : G)

theorem readback (p : Packet system) (h : p.delivers X a prior) :
    RecordedAt system (observations p) (theory system (p.index,p.depth)) := by
  refine ⟨p.log.reverse, (walk_iff _).mp ((history_iff system X a prior
    (p.index,p.depth) _ _ _).mp ?_),rfl,rfl⟩
  rw [List.reverse_reverse]
  exact h

def canonical (p : Packet system) :=
  p.event = Derived.root p.event.focus.first p.event.focus.proof p.event.focus.last

theorem packet (r : Requirement I) (n : ℕ)
    (h : RecordedAt system r (theory system (r.index,n))) :
    ∃ p : Packet system, observations p = r ∧ canonical system p ∧ p.depth = n ∧ p.delivers X a prior := by
  rcases r with ⟨i,x,w,y,⟨queries,pairs⟩⟩
  dsimp only [RecordedAt,Recorded] at h
  obtain ⟨log,trace,hq,hp⟩ := h
  refine ⟨⟨i,Derived.root x w y,n,log.reverse⟩,?_,rfl,rfl,(history_iff system X a prior _ _ _ _).mpr
    ((walk_iff _).mpr trace)⟩
  erw [observations,List.reverse_reverse,hq,hp]
  rfl

/-- At one depth bound for all entries, the public readout has no missing
or invented occurrences. A separate submission can request exact
conversion proof trees. -/
def serves (rs : List (Requirement I)) (n : ℕ) :=
  ∃ ps : List (Packet system), ps.map observations = rs ∧
    (∀ p ∈ ps, canonical system p ∧ p.depth = depthAt system p.index n) ∧ execute system X a prior ps

theorem serves_iff (rs : List (Requirement I)) (n : ℕ) :
    serves system X a prior rs n ↔
      ∀ r ∈ rs, RecordedAt system r (theory system (r.index,depthAt system r.index n)) := by
  constructor
  · rintro ⟨ps,rfl,depths,worked⟩ r hr
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hr
    have trace := readback system X a prior p ((execute_iff ..).mp worked p mem)
    rw [(depths p mem).2] at trace
    exact trace
  · induction rs with
    | nil => exact fun _ => ⟨[],rfl,by simp [execute_iff]⟩
    | cons r rs ih =>
      intro all
      obtain ⟨p,eq,shape,level,ran⟩ := packet system X a prior r (depthAt system r.index n) (all r List.mem_cons_self)
      obtain ⟨ps,tail,ok,more⟩ := ih (fun t h => all t (List.mem_cons_of_mem _ h))
      refine ⟨p :: ps,by rw [List.map_cons,eq,tail],?_⟩
      simp only [List.forall_mem_cons,execute_iff]
      have index : p.index = r.index := congrArg Requirement.index eq
      rw [← index] at level
      exact ⟨⟨⟨shape,level⟩,ok⟩,ran,(execute_iff ..).mp more⟩

theorem eventual (rs : List (Requirement I)) :
    (∃ n, ∀ m ≥ n, serves system X a prior rs m) ↔ ∀ r ∈ rs, Ready system r := by
  constructor
  · rintro ⟨n,h⟩ r mem
    exact up system r n ((serves_iff ..).mp (h n le_rfl) _ mem)
  · intro h
    obtain ⟨n,done⟩ := common system rs h
    exact ⟨n,fun m le => (serves_iff ..).mpr (done m le)⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live
