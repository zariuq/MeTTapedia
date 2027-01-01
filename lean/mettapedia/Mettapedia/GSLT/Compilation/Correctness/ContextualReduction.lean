module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleSearch
public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedFrames

/-!
# Reduction at a chosen place

A declaration determines the contractions and their premises. A choice
of positions determines where to observe a contraction. Changing the
positions never changes a premise. The compatible closure allows all
ordinary arguments, binder bodies and collection elements. A cut still
requires a flattening law.

The same address is used before and after compilation, including through
fresh openings. A predicate on the contraction can retain its witness,
rule number and premises. A trace fixes the order of the addresses and
predicates. The typed observation additionally retains the actual
declaration visits of the formation derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualReduction

open Mettapedia.OSLF.MeTTaIL
open Syntax
open ReferenceStep (Witness Equivalent StepValid)
open Mettapedia.GSLT.Control
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)
open EvaluationScopedValues (scope scope_injective)
open Hosting.EvaluationContexts (ScopedFramed scoped_framedAt_iff)
open ModuleGrammar
open ScopedContexts (Reading compile policy fires fires_iff)
open ConditionalExecution (conversion conversion_iff)
open PathsModulo (Library)

/-- The extra observation opens ordinary places. A cut exists only
when the presentation gives the corresponding collection law. -/
def compatible (l : LanguageDef.Source) : FrameSet where
  argument _ _ _ _ := some ()
  port _ _ _ _ := some (fun _ => ())
  element _ _ _ _ _ := some ()
  group _ ct _ _ :=
    ((CollectionLaws.declared l).find? fun law => law.kind = ct).map (fun law => (law.unit,()))

theorem declared_sub (l : LanguageDef.Source) : (FrameSet.declared l).Sub (compatible l) := by
  constructor
  · intro _ _ _ _ u _; cases u; rfl
  · intro _ _ _ _ g _
    exact congrArg some (funext fun _ => Subsingleton.elim _ _)
  · intro _ _ _ _ _ u _; cases u; rfl
  · intro _ ct xs rest a h
    simp only [FrameSet.declared,FrameSet.cutUnit] at h
    split at h
    · simpa [compatible,Option.map_map,Function.comp_def] using h
    · contradiction

/-- Labels can retain any part of a derivation. They are tested on the
part at the hole, before reassembling the enclosing expression. -/
abbrev Event := Pattern → Witness → Pattern → Prop

def sourceRoot (env : Engine.RelationEnv) (l : LanguageDef.Source) (m : Reading)
    (event : Event) (s t : Pattern) : Prop :=
  ∃ w, event s w t ∧ StepValid env l s w t (policy env l m)

def reaction {n : Nat} (program : Library n) (m : Reading) (select : Nat → Bool)
    (event : Event) (s t : Pattern) : Prop :=
  ∃ w, event s w t ∧ fires m select program s w t

theorem root_eq (env : Engine.RelationEnv) (l : LanguageDef.Source) (m : Reading)
    (select : Nat → Bool) (event : Event) :
    reaction (compile env l) m select event = sourceRoot env l m event := by
  funext s t
  exact propext (exists_congr fun w => and_congr_right fun _ => fires_iff env l m select s w t)

structure Observation where
  address : Address
  event : Event

variable {n : Nat} (env : Engine.RelationEnv) (l : LanguageDef.Source) (m : Reading)
  (select : Nat → Bool) (frames : FrameSet)

def observed (a : Observation) (s t : Pattern) : Prop :=
  FramedAt frames (sourceRoot env l m a.event) s a.address t

def execute (program : Library n) (a : Observation) (x y : Tree) : Prop :=
  ScopedFramed frames (reaction program m select a.event) x a.address y

/-- The address, including each binder port and each member choice,
is fixed on both sides. The target need not be known to be an encoding. -/
theorem execute_iff (a : Observation) (s : Pattern) (z : Tree) :
    execute m select frames (compile env l) a (scope s) z ↔
      ∃ t, observed env l m frames a s t ∧ scope t = z := by
  rw [execute,root_eq]
  exact scoped_framedAt_iff _ _ _ _ _

/-- Reassemble the same chosen contraction between changes of
representative, once on terms and once on scoped trees. -/
def between (C : Pattern → Pattern → Prop) (step : Observation → Pattern → Pattern → Prop)
    (a : Observation) (s t : Pattern) : Prop :=
  ∃ x y, C s x ∧ step a x y ∧ C y t

def scopedBetween (C : Pattern → Pattern → Prop) (step : Observation → Tree → Tree → Prop)
    (a : Observation) (s t : Tree) : Prop :=
  ∃ x u y v, s = scope x ∧ C x u ∧ step a (scope u) (scope y) ∧ C y v ∧ t = scope v

theorem between_iff {C D : Pattern → Pattern → Prop}
    {source : Observation → Pattern → Pattern → Prop} {target : Observation → Tree → Tree → Prop}
    (reads : ∀ x y, D x y ↔ C x y)
    (one : ∀ a s z, target a (scope s) z ↔ ∃ t, source a s t ∧ scope t = z)
    (a : Observation) (s : Pattern) (z : Tree) :
    scopedBetween D target a (scope s) z ↔ ∃ t, between C source a s t ∧ scope t = z := by
  constructor
  · rintro ⟨x,u,y,t,h,pre,fire,post,rfl⟩
    obtain rfl := scope_injective h
    obtain ⟨v,atPlace,eq⟩ := (one a _ _).mp fire
    obtain rfl := scope_injective eq
    exact ⟨t,⟨u,v,(reads _ _).mp pre,atPlace,(reads _ _).mp post⟩,rfl⟩
  · rintro ⟨t,⟨u,v,pre,atPlace,post⟩,rfl⟩
    exact ⟨s,u,v,t,rfl,(reads _ _).mpr pre,(one a _ _).mpr ⟨v,atPlace,rfl⟩,
      (reads _ _).mpr post,rfl⟩

def modulo := between (Equivalent env l) (observed env l m frames)

def segment (program : Library n) :=
  scopedBetween (conversion program) (execute m select frames program)

theorem segment_iff (a : Observation) (s : Pattern) (z : Tree) :
    segment m select frames (compile env l) a (scope s) z ↔
      ∃ t, modulo env l m frames a s t ∧ scope t = z :=
  between_iff (conversion_iff env l .schematic) (execute_iff env l m select frames) a s z

inductive Trace {α : Type} (edge : Observation → α → α → Prop) :
    List Observation → α → α → Prop
  | nil (s : α) : Trace edge [] s s
  | cons {s t u a rest} : edge a s t → Trace edge rest t u → Trace edge (a :: rest) s u

theorem Trace.transport {α β : Type} {f : α → β}
    {source : Observation → α → α → Prop} {target : Observation → β → β → Prop}
    (one : ∀ a s z, target a (f s) z ↔ ∃ t, source a s t ∧ f t = z)
    (events : List Observation) (s : α) (z : β) :
    Trace target events (f s) z ↔ ∃ t, Trace source events s t ∧ f t = z := by
  induction events generalizing s z with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨_,.nil _,rfl⟩
    · rintro ⟨_,h,rfl⟩; cases h; exact .nil _
  | cons a rest ih =>
    constructor
    · intro h
      cases h with
      | cons first tail =>
        obtain ⟨u,seen,rfl⟩ := (one a _ _).mp first
        obtain ⟨t,last,eq⟩ := (ih _ _).mp tail
        exact ⟨t,.cons seen last,eq⟩
    · rintro ⟨t,h,rfl⟩
      cases h with
      | cons first tail =>
        exact .cons ((one a _ _).mpr ⟨_,first,rfl⟩)
          ((ih _ _).mpr ⟨_,tail,rfl⟩)

theorem trace_iff (events : List Observation) (s : Pattern) (z : Tree) :
    Trace (segment m select frames (compile env l)) events (scope s) z ↔
      ∃ t, Trace (modulo env l m frames) events s t ∧ scope t = z :=
  Trace.transport (segment_iff env l m select frames) events s z

/-- At the textual boundary, both the chosen reading of the module
and the entire history are preserved. No bound on parse ambiguity is
needed. -/
theorem authored_iff (R : Reader) (input : Files String) (pick : ApplicationPolicy) (e : Entry)
    (events : List Observation) (s t : Pattern) :
    (∃ i p, (p,e) ∈ R.entriesAt input pick i ∧
      Trace (segment m select frames (compile env e.language)) events (scope s) (scope t)) ↔
      R.Selects input pick e ∧ Trace (modulo env e.language m frames) events s t := by
  rw [exists_congr fun _ => exists_and_right,exists_and_right,Reader.entriesAt_iff,trace_iff]
  refine and_congr_right fun _ => ⟨?_,fun h => ⟨t,h,rfl⟩⟩
  rintro ⟨v,h,same⟩
  exact scope_injective same ▸ h

/-! ## Typed frames and certificates -/

section Typed

open ModuleReplay (Offer verify verify_iff record)
open TypedFirings (visits)

structure Judgment where
  free : FreeTypeContext
  ambient : List TypeExpr
  input : TypeExpr
  output : TypeExpr

variable {L : LanguageDef.Source} (r : TypedOccurrenceReader.Reading L)

/-- A signature for the observation can keep the whole derivation,
including all sort arguments, or just its rule indices. -/
abbrev Record := Judgment → Witness → List (Offer r) → Prop

def derivation (keep : Record r) (j : Judgment) (s t : Pattern) : Prop :=
  ∃ (w : Witness) (tr : TypedOccurrences.Trace env L r.sites j.free j.ambient j.input j.output s w t),
    keep j w ((visits tr).map (record r))

def accepted (keep : Record r) (j : Judgment) (s t : Pattern) : Prop :=
  ∃ w data k, keep j w data ∧ verify r env j.free j.ambient j.input j.output s w t data k = true

/-- All fresh openings can be considered independently. The finite
level is local to the receipt. No uniform bound over all names or all
admissible typing derivations is required. -/
theorem accepted_iff (keep : Record r) (j : Judgment) (s t : Pattern) :
    accepted env r keep j s t ↔ derivation env r keep j s t := by
  constructor
  · rintro ⟨w,data,k,h,ok⟩
    obtain ⟨tr,rfl⟩ := (verify_iff r env j.free j.ambient j.input j.output s w t data).mp ⟨k,ok⟩
    exact ⟨w,tr,h⟩
  · rintro ⟨w,tr,h⟩
    obtain ⟨k,ok⟩ := (verify_iff r env j.free j.ambient j.input j.output s w t
      ((visits tr).map (record r))).mpr ⟨tr,rfl⟩
    exact ⟨w,_,k,h,ok⟩

theorem typed (F : SortedFrameSet Judgment) (keep : Record r) (j : Judgment) (s t : Pattern) :
    SortedFramed F (accepted env r keep) j s t ↔
      SortedFramed F (derivation env r keep) j s t := by
  have same : accepted env r keep = derivation env r keep := by
    funext k x y
    exact propext (accepted_iff env r keep k x y)
  rw [same]

/-- A typed record of the authored module also fixes the collections
that the author named. An unnamed collection can have several readings. -/
def sourceDerivation (e : Entry) (keep : Record r) (j : Judgment) (s t : Pattern) : Prop :=
  ∃ (w : Witness) (tr : TypedOccurrences.Trace env L r.sites j.free j.ambient j.input j.output s w t),
    e.Respects r (visits tr) ∧ keep j w ((visits tr).map (record r))

def checked (e : Entry) (keep : Record r) (j : Judgment) (s t : Pattern) : Prop :=
  ∃ w data k, keep j w data ∧ ModuleReplay.verifySource r env j.free j.ambient j.input j.output
    s w t e data k = true

theorem checked_iff (e : Entry) (keep : Record r) (j : Judgment) (s t : Pattern) :
    checked env r e keep j s t ↔ sourceDerivation env r e keep j s t := by
  constructor
  · rintro ⟨w,data,k,h,ok⟩
    obtain ⟨tr,respects,rfl⟩ :=
      ModuleReplay.verifySource_sound r env j.free j.ambient j.input j.output s w t e ok
    exact ⟨w,tr,respects,h⟩
  · rintro ⟨w,tr,respects,h⟩
    obtain ⟨n,ok⟩ :=
      ModuleReplay.verifySource_complete r env j.free j.ambient j.input j.output s w t e tr respects
    exact ⟨w,_,n,h,ok n le_rfl⟩

theorem typed_entry (e : Entry) (F : SortedFrameSet Judgment) (keep : Record r) (j : Judgment) (s t : Pattern) :
    SortedFramed F (checked env r e keep) j s t ↔
      SortedFramed F (sourceDerivation env r e keep) j s t := by
  have same : checked env r e keep = sourceDerivation env r e keep := by
    funext k x y
    exact propext (checked_iff env r e keep k x y)
  rw [same]

/-- Every passage through the textual grammar retains the declared
judgment signature and the exact records at the visited contractions. -/
theorem typed_authored (R : Reader) (input : Files String) (pick : ApplicationPolicy)
    (e : Entry) (declared : List LogicRelationDecl) (reading : TypedOccurrenceReader.Reading e.language)
    (F : SortedFrameSet Judgment) (keep : Record reading) (j : Judgment) (s t : Pattern) :
    (∃ i p, (p,e) ∈ R.entriesAt input pick i ∧
      TypedOccurrenceReader.read e.language declared = .ok reading ∧
      SortedFramed F (checked env reading e keep) j s t) ↔
      R.Selects input pick e ∧ reading.standalone declared ∧
        SortedFramed F (sourceDerivation env reading e keep) j s t := by
  rw [exists_congr fun _ => exists_and_right,exists_and_right,Reader.entriesAt_iff,typed_entry,
    Entry.reading_iff ⟨e.language,declared⟩ reading]

theorem more_places {F G : SortedFrameSet Judgment} (more : F.Sub G) (keep : Record r)
    {j : Judgment} {s t : Pattern}
    (seen : SortedFramed F (accepted env r keep) j s t) :
    SortedFramed G (derivation env r keep) j s t :=
  sortedFramed_mono more (fun a x y => (accepted_iff env r keep a x y).mp) seen

#print axioms typed_authored
#print axioms more_places

end Typed

#print axioms declared_sub
#print axioms execute_iff
#print axioms trace_iff
#print axioms authored_iff

end Mettapedia.GSLT.Compilation.Correctness.ContextualReduction
