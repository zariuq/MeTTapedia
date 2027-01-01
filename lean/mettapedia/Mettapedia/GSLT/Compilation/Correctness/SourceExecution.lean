module

public import Mettapedia.GSLT.Compilation.Correctness.ConversionNames

/-!
# Asking a question of the supplied source files

One increasing level explores the parses, the possible scope and sort
assignments, and the executions of each resulting program. Every answer
retains its parse and the selected declarations. A missing answer at one
finite level has no negative force.

The default places are all compatible contexts. Reading just the
declared frames is a second observation of the same programs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.ModuleSource (ApplicationPolicy)
open Control (FrameSet)
open IndexedOperational.OperationalColimits (Test)
open AuthoredStages (Stage)
open ModuleGrammar (Files)

/-- Observation data, independent of the program to be compiled. -/
structure Question where
  provider : Engine.RelationEnv := .empty
  literals : List String := []
  supported : FreeNames.ProviderSupport provider literals
  reading : ScopedContexts.Reading := .equational
  select : Nat → Bool := fun _ => false
  positions : LanguageDef.Source → FrameSet := ContextualReduction.compatible
  natural : ∀ l, (positions l).Equivariant
  input : Pattern
  observation : Test

def Question.anywhere (s : Pattern) (what : Test) : Question where
  supported := FreeNames.provider_empty
  natural := fun _ => ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩
  input := s
  observation := what

def Question.declared (s : Pattern) (what : Test) : Question where
  positions := FrameSet.declared
  natural := Control.declared_equivariant
  supported := FreeNames.provider_empty
  input := s
  observation := what

namespace Question

variable (q : Question) (choices : Signatures) (text : String)
  (files : Files String) (pick : ApplicationPolicy)

abbrev Has (t : DeclaredImage) := ReadingOf choices q.provider text files pick t

def stage (t : DeclaredImage) (h : q.Has choices text files pick t) :=
  Stage.retain q.provider text files pick choices q.reading q.select q.positions t h

def guide (t : DeclaredImage) (h : q.Has choices text files pick t) :
    (q.stage choices text files pick t h).Guide :=
  FreeNames.fromProvider _ (q.natural _) q.literals q.supported

def answers (n : Nat) : Option (List (DeclaredImage × Pattern)) :=
  match done : atLevel choices q.provider text files pick n with
  | none => none
  | some batch =>
    some (batch.attach.flatMap fun t =>
      let plan := q.guide choices text files pick t.val (reading_of _ _ _ _ _ done t.property)
      (plan.answers n q.input q.observation).map (t.val, ·))

def Seen (t : DeclaredImage) (y : Pattern) (n : Nat) : Prop :=
  ∃ batch, q.answers choices text files pick n = some batch ∧ (t,y) ∈ batch

theorem seen_at (t : DeclaredImage) (y : Pattern) (n : Nat) :
    q.Seen choices text files pick t y n ↔
      (∃ batch, atLevel choices q.provider text files pick n = some batch ∧ t ∈ batch) ∧
        ∃ h : q.Has choices text files pick t,
          y ∈ (q.guide choices text files pick t h).answers n q.input q.observation := by
  unfold Seen answers
  split
  next failed => simp [failed]
  next batch found =>
    constructor
    · rintro ⟨out,eq,mem⟩
      cases eq
      obtain ⟨a,_,m⟩ := List.mem_flatMap.mp mem
      obtain ⟨b,included,eq⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨⟨batch,found,a.property⟩,_,included⟩
    · rintro ⟨⟨_,equal,member⟩,h,seen⟩
      cases Option.some.inj (equal.symm.trans found)
      exact ⟨_,rfl,List.mem_flatMap.mpr ⟨⟨t,member⟩,List.mem_attach _ _,List.mem_map.mpr ⟨y,seen,rfl⟩⟩⟩

def Allows (t : DeclaredImage) (y : Pattern) : Prop :=
  ∃ h : q.Has choices text files pick t,
    q.observation.holds (q.stage choices text files pick t h).source q.input y

theorem sound {t : DeclaredImage} {y : Pattern} {n : Nat} (ok : q.Seen choices text files pick t y n) :
    q.Allows choices text files pick t y := by
  obtain ⟨_,h,seen⟩ := (q.seen_at _ _ _ _ t y n).mp ok
  exact ⟨h,((q.guide _ _ _ _ t h).answers_exact _ _).sound n y seen⟩

theorem eventual {t : DeclaredImage} {y : Pattern} (yes : q.Allows choices text files pick t y) :
    ∃ n, ∀ k ≥ n, q.Seen choices text files pick t y k := by
  obtain ⟨h,holds⟩ := yes
  obtain ⟨i,read⟩ := cofinal choices q.provider text files pick h
  obtain ⟨j,run⟩ := ((q.guide _ _ _ _ t h).answers_exact _ _).complete y holds
  exact ⟨max i j,fun k le => (q.seen_at _ _ _ _ _ _ _).mpr
    ⟨read k (le_trans (le_max_left ..) le),h,run k (le_trans (le_max_right ..) le)⟩⟩

theorem answers_iff (t : DeclaredImage) (y : Pattern) :
    (∃ n, q.Seen choices text files pick t y n) ↔ q.Allows choices text files pick t y := by
  refine ⟨fun ⟨_,h⟩ => q.sound _ _ _ _ h,fun h => ?_⟩
  obtain ⟨n,ok⟩ := q.eventual _ _ _ _ h
  exact ⟨n,ok _ le_rfl⟩

/-- The selected image, including its declared equations, supplies the
evidence. The statement covers equality, conversion, a contraction,
a finite history and a history modulo conversion. -/
theorem evidence (t : DeclaredImage) (y : Pattern) :
    (∃ n, q.Seen choices text files pick t y n) ↔
      ∃ h : q.Has choices text files pick t, Nonempty
        ((q.stage choices text files pick t h).Evidence t q.input y q.observation) := by
  rw [q.answers_iff]
  apply exists_congr
  intro h
  have issued : (q.stage choices text files pick t h).result = t :=
    Stage.retained _ _ _ _ _ _ _ _ _ _
  have law := (q.stage choices text files pick t h).evidence_iff q.input y q.observation
  rw [issued] at law
  exact law

#print axioms eventual
#print axioms answers_iff
#print axioms evidence

end Question
end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation
