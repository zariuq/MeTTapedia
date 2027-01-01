module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleConstruction
public import Mettapedia.GSLT.Compilation.Correctness.ContextualReduction

/-!
# Compiling the readings of an authored module

A completed parse fixes the application and the origins of its
declarations. Each interpretation of their sorts and binding arguments
gives a presentation to the same higher-order compiler. A search
bound on syntax does not restrict the positions or firing order
available in any of the resulting programs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Control
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open EvaluationScopedValues (scope)
open ModuleGrammar ModuleGrammar.Notation
open ContextualReduction

variable {α : Type}

structure Image (language : α → LanguageDef.Source) where
  parse : Reader.Parse
  entry : α
  program : PathsModulo.Library (language entry).rewrites.length

variable (env : Engine.RelationEnv) (specification : String)
  (input : Files String) (pick : ApplicationPolicy)
  (language : α → LanguageDef.Source) (readings : Entry → List α)

def present (parse : Reader.Parse) (choice : α) : Image language :=
  ⟨parse,choice,ScopedContexts.compile env (language choice)⟩

/-- Each syntax reading contributes its own list of interpretations.
Repeated alternatives remain distinguishable by their formation data. -/
def images (entries : List (Reader.Parse × Entry)) : List (Image language) :=
  entries.flatMap fun (p,e) => (readings e).map (present env language p)

def interpretAt (height : Nat) : Option (List (Image language)) :=
  (readGrammar specification).map fun R =>
    images env language readings (R.entriesAt input pick height)

def Produced (t : Image language) : Prop :=
  ∃ n batch, interpretAt env specification input pick language readings n = some batch ∧ t ∈ batch

theorem produced_iff (t : Image language) :
    Produced env specification input pick language readings t ↔
      (∃ fmt e, readFormat specification = some fmt ∧
        fmt.parser.entry input pick t.parse = some e ∧ t.entry ∈ readings e) ∧
      t.program = ScopedContexts.compile env (language t.entry) := by
  constructor
  · rintro ⟨n,batch,h,member⟩
    obtain ⟨R,Rok,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨fmt,hf,rfl⟩ := (readGrammar_iff _ _).mp Rok
    obtain ⟨⟨p,e⟩,hp,here⟩ := List.mem_flatMap.mp member
    obtain ⟨a,choice,rfl⟩ := List.mem_map.mp here
    exact ⟨⟨fmt,e,hf,fmt.parser.entry_at input pick hp,choice⟩,rfl⟩
  · rintro ⟨⟨fmt,e,hf,hp,chosen⟩,eq⟩
    obtain ⟨n,occurs⟩ := fmt.parser.entry_eventually input pick hp
    refine ⟨n,_,Option.map_eq_some_iff.mpr ⟨fmt.parser,
      (readGrammar_iff _ _).mpr ⟨fmt,hf,rfl⟩,rfl⟩,?_⟩
    exact List.mem_flatMap.mpr ⟨(t.parse,e),occurs n le_rfl,
      List.mem_map.mpr ⟨t.entry,chosen,by simp [present,← eq]⟩⟩

theorem produced_eventually {t : Image language}
    (issued : Produced env specification input pick language readings t) :
    ∃ k, ∀ n ≥ k, ∃ batch, interpretAt env specification input pick language readings n = some batch ∧
      t ∈ batch := by
  obtain ⟨⟨fmt,e,hf,hp,chosen⟩,eq⟩ := (produced_iff _ _ _ _ _ _ _).mp issued
  obtain ⟨k,occurs⟩ := fmt.parser.entry_eventually input pick hp
  refine ⟨k,fun n h => ⟨_,Option.map_eq_some_iff.mpr ⟨fmt.parser,
    (readGrammar_iff _ _).mpr ⟨fmt,hf,rfl⟩,rfl⟩,?_⟩⟩
  exact List.mem_flatMap.mpr ⟨(t.parse,e),occurs n h,
    List.mem_map.mpr ⟨t.entry,chosen,by simp [present,← eq]⟩⟩

/-- A completed packed chart emits the same alternatives as searching
all finite syntax levels. Completion of the chart says nothing about
the termination of the computations those declarations describe. -/
def packedAt (rounds : Nat) : Option (List (Image language)) := do
  let R ← readGrammar specification
  return images env language readings (← R.entries rounds input pick)

theorem packed_at {rounds : Nat} {batch : List (Image language)}
    (done : packedAt env specification input pick language readings rounds = some batch)
    (t : Image language) :
    t ∈ batch ↔ Produced env specification input pick language readings t := by
  obtain ⟨R,read,parsed⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨items,finished,eq⟩ := Option.bind_eq_some_iff.mp parsed
  obtain rfl := Option.some.inj eq
  obtain ⟨fmt,hf,rfl⟩ := (readGrammar_iff _ _).mp read
  rw [produced_iff]
  constructor
  · intro member
    obtain ⟨⟨p,e⟩,hp,here⟩ := List.mem_flatMap.mp member
    obtain ⟨a,choice,rfl⟩ := List.mem_map.mp here
    exact ⟨⟨fmt,e,hf,(fmt.parser.entry_mem rounds finished p e).mp hp,choice⟩,rfl⟩
  · rintro ⟨⟨fmt',e,h',hp,chosen⟩,eq⟩
    have same := Option.some.inj (h'.symm.trans hf)
    subst fmt'
    exact List.mem_flatMap.mpr ⟨(t.parse,e),(fmt.parser.entry_mem rounds finished _ _).mpr hp,
      List.mem_map.mpr ⟨t.entry,chosen,by simp [present,← eq]⟩⟩

theorem produced_sites {t : Image language}
    (issued : Produced env specification input pick language readings t) :
    (∀ i, t.program.image.rules.get i =
      ScopedPremiseCorrespondence.RequestInputs.encode .schematic
        ((language t.entry).rewrites.get i)) ∧
    t.program.laws.length = (language t.entry).equations.length := by
  rw [((produced_iff _ _ _ _ _ _ _).mp issued).2]
  exact ⟨ScopedPremiseCorrespondence.RequestInputs.rule_at .schematic env _,
    List.length_map _⟩

def Admits (e : Entry) : Prop :=
  ∃ fmt, readFormat specification = some fmt ∧ fmt.parser.Selects input pick e

theorem at_choice (a : α) :
    (∃ t, Produced env specification input pick language readings t ∧ t.entry = a) ↔
      ∃ e, Admits specification input pick e ∧ a ∈ readings e := by
  constructor
  · rintro ⟨t,h,rfl⟩
    obtain ⟨⟨fmt,e,hf,hp,ok⟩,_⟩ := (produced_iff _ _ _ _ _ _ _).mp h
    exact ⟨e,⟨fmt,hf,(fmt.parser.entry_iff _ _ _).mp ⟨t.parse,hp⟩⟩,ok⟩
  · rintro ⟨e,⟨fmt,hf,ok⟩,chosen⟩
    obtain ⟨p,hp⟩ := (fmt.parser.entry_iff _ _ _).mpr ok
    exact ⟨present env language p a,
      (produced_iff _ _ _ _ _ _ _).mpr ⟨⟨fmt,e,hf,hp,chosen⟩,rfl⟩,rfl⟩

theorem produced_history (a : α) (m : ScopedContexts.Reading) (select : Nat → Bool)
    (frames : FrameSet) (events : List Observation) (s : Pattern) (z : Tree) :
    (∃ t, Produced env specification input pick language readings t ∧ t.entry = a ∧
      ContextualReduction.Trace (ContextualReduction.segment m select frames t.program) events (scope s) z) ↔
      (∃ e, Admits specification input pick e ∧ a ∈ readings e) ∧
      ∃ v, ContextualReduction.Trace (modulo env (language a) m frames) events s v ∧ scope v = z := by
  constructor
  · rintro ⟨t,h,rfl,run⟩
    rw [((produced_iff _ _ _ _ _ _ _).mp h).2] at run
    exact ⟨(at_choice _ _ _ _ _ _ _).mp ⟨t,h,rfl⟩,
      (trace_iff _ _ _ _ _ _ _ _).mp run⟩
  · rintro ⟨chosen,h⟩
    obtain ⟨t,issued,rfl⟩ := (at_choice env specification input pick language readings _).mpr chosen
    refine ⟨t,issued,rfl,?_⟩
    rw [((produced_iff _ _ _ _ _ _ _).mp issued).2]
    exact (trace_iff _ _ _ _ _ _ _ _).mpr h

/-- The selected presentation fixes the declarations in force during
replay. A typed observation additionally retains the requested part of
the derivation, including repeated uses. -/
def recorded {n : Nat} (program : PathsModulo.Library n) (select : Nat → Bool)
    (e : Entry) {l : LanguageDef.Source} (r : TypedOccurrenceReader.Reading l) (keep : Record r)
    (j : Judgment) (s t : Pattern) : Prop :=
  ∃ w data k, keep j w data ∧ ScopedContexts.fires .presentation select program s w t ∧
    ModuleReplay.verifySource r env j.free j.ambient j.input j.output s w t e data k = true

theorem recorded_at {l : LanguageDef.Source} (select : Nat → Bool) (e : Entry)
    (r : TypedOccurrenceReader.Reading l) (keep : Record r) :
    recorded env (ScopedContexts.compile env l) select e r keep = sourceDerivation env r e keep := by
  funext j x y
  apply propext
  rw [← checked_iff]
  constructor
  · rintro ⟨w,data,k,h,_,v⟩
    exact ⟨w,data,k,h,v⟩
  · rintro ⟨w,data,k,h,v⟩
    have replay := (Bool.and_eq_true_iff.mp v).2
    exact ⟨w,data,k,h,(ModuleReplay.replay_raw r env j.free j.ambient j.input j.output
      x w y select replay).1,v⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.produced_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.packed_at
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.produced_history
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.recorded_at
