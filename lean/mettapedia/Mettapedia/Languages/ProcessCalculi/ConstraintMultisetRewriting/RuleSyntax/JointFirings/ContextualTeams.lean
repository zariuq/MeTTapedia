module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.ContextualPorts
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RootCommit

/-!
# A simultaneous selection with explicitly shared contextual names

We compare a source reading, with one substitution per role, and a
single scoped equation store with fresh private names. The chart of
occurrences is a proposed selection, not an assertion that search has
found every witness. The same initial store supplies positive reads,
takes and the test for an absent instantiated pattern.

The target worklist need not have terminated. An instance of its
residual frame is required, not just a successful return from the driver.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Ports

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open ContextualResidual ContextualFrameWorklist ContextualAnswerRefinement
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (fire)
open Metagraph

variable {S : Signature} {O : Type} {V : Type} {d : V → MetaArity S}

abbrev Closed (S : Signature) : Empty → MetaArity S := Empty.elim
abbrev Data (S : Signature) := Observation S (Closed S)

structure Store (S : Signature) (O : Type) where
  live : Finset O
  label : O → Data S

/-- Each slot already has a proposed physical occurrence. Taking two
equal values still requires two distinct occurrences. -/
structure Pick (d : V → MetaArity S) (O : Type) where
  take : List (O × Observation S d)
  read : List (O × Observation S d)
  absent : List (Observation S d)
  make : List (O × Observation S d)

def literal (d : V → MetaArity S) (value : Data S) : Observation S d :=
  instantiateObservation (source := Closed S) (fun i => nomatch i) value

theorem literal_fixed (f : Assignment d (Closed S)) (x : Data S) :
    instantiateObservation f (literal d x) = x := by
  rw [literal, instantiateObservation_comp]
  have same : Assignment.compose f (fun i : Empty => nomatch i) = generator (Closed S) := by
    funext i
    exact nomatch i
  rw [same, instantiateObservation_identity]

def Pick.problem (s : Store S O) (p : Pick d O) : Problem d :=
  (p.take ++ p.read).map fun slot => (slot.2, literal d (s.label slot.1))

def Pick.Matches (s : Store S O) (p : Pick d O) (f : Assignment d (Closed S)) : Prop :=
  (∀ a ∈ p.take, instantiateObservation f a.2 = s.label a.1) ∧
  (∀ a ∈ p.read, instantiateObservation f a.2 = s.label a.1)

theorem Pick.models_iff_matches (s : Store S O) (p : Pick d O) (f : Assignment d (Closed S)) :
    Models f (p.problem s) ↔ p.Matches s f := by
  simp only [Models, problem, List.forall_mem_map, literal_fixed, List.forall_mem_append, Matches]

def Pick.guarded (s : Store S O) (p : Pick d O) (f : Assignment d (Closed S)) : Prop :=
  ∀ x ∈ p.absent, ∀ o ∈ s.live, instantiateObservation f x ≠ s.label o

def Pick.outputs (p : Pick d O) (f : Assignment d (Closed S)) :=
  p.make.map fun item => (item.1, instantiateObservation f item.2)

variable {u : Ports S}

/-- Order names the output groups, not a serialization order. -/
structure Plan (u : Ports S) (O : Type) where
  order : List u.Role
  all : ∀ i, i ∈ order
  unique : order.Nodup
  picks : ∀ i, Pick (u.declaration i) O

namespace Plan

variable (p : Plan u O) (s : Store S O)

def selection : Selection O :=
  ⟨p.order.flatMap fun i => (p.picks i).take.map Prod.fst,
   p.order.flatMap fun i => (p.picks i).read.map Prod.fst,
   p.order.flatMap fun i => (p.picks i).make.map Prod.fst⟩

/-- Only takes compete with takes. Any positive number of readers
of the same occurrence is allowed provided nobody takes it. -/
def Room (canTake canMake : O → Bool) : Prop :=
  p.selection.taken.Nodup ∧ p.selection.made.Nodup ∧
  (∀ o ∈ p.selection.taken, o ∈ s.live ∧ canTake o) ∧
  (∀ o ∈ p.selection.read, o ∈ s.live ∧ o ∉ p.selection.taken) ∧
  (∀ o ∈ p.selection.made, o ∉ s.live ∧ canMake o)

variable [DecidableEq O]

def preflight (canTake canMake : O → Bool) : Option (Finset O) :=
  if p.selection.taken.Nodup ∧ p.selection.made.Nodup then
    RootCommit.batch? s.live p.selection canTake canMake
  else none

theorem preflight_iff (canTake canMake : O → Bool) (out : Finset O) :
    p.preflight s canTake canMake = some out ↔ p.Room s canTake canMake ∧
      out = (s.live \ p.selection.taken.toFinset) ∪ p.selection.made.toFinset := by
  rw [preflight, Room]
  split <;> rename_i shape
  · rw [RootCommit.batch_exact, ← RootCommit.validate_iff]
    simp only [RootCommit.validate, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      fire, Selection.commit]
    grind
  · simp only [reduceCtorEq, false_iff]
    grind

variable (p : Plan u O) (s : Store S O)

def positive := u.equations p.order fun i => (p.picks i).problem s

def output (f : u.Family (Closed S)) : List (u.Role × List (O × Data S)) :=
  p.order.map fun i => (i, (p.picks i).outputs (f i))

def writes (g : Assignment u.combined (Closed S)) : List (u.Role × List (O × Data S)) :=
  p.order.map fun i => (i, (p.picks i).make.map fun item =>
    (item.1, instantiateObservation g (instantiateObservation (u.opening i) item.2)))

def guards (g : Assignment u.combined (Closed S)) : Prop :=
  ∀ test ∈ p.order.flatMap (fun i => (p.picks i).absent.map (instantiateObservation (u.opening i))),
    ∀ o ∈ s.live, instantiateObservation g test ≠ s.label o

omit [DecidableEq O] in
theorem guards_iff (g : Assignment u.combined (Closed S)) :
    p.guards s g ↔ ∀ i, (p.picks i).guarded s (u.restrict g i) := by
  constructor
  · intro h i x mem o live
    have selected := h _ (List.mem_flatMap.mpr ⟨i,p.all i,List.mem_map.mpr ⟨x,mem,rfl⟩⟩) o live
    rw [instantiateObservation_comp] at selected
    exact selected
  · intro h test present o live
    obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp present
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp inside
    rw [instantiateObservation_comp]
    exact h i x mem o live

omit [DecidableEq O] in
theorem grouped (g : Assignment u.combined (Closed S)) :
    p.writes g = p.output (u.restrict g) := by
  unfold writes output Pick.outputs
  simp only [instantiateObservation_comp, restrict]

omit [DecidableEq O] in
theorem solved_iff (result : Result (p.positive s)) (g : Assignment u.combined (Closed S)) :
    Recovered result g ↔ ∀ i, (p.picks i).Matches s (u.restrict g i) := by
  rw [recovered_iff]
  unfold positive
  rw [models_iff]
  simp only [p.all, forall_const, Pick.models_iff_matches]

/-- Positions and labels travel together. Two equal labels do not
collapse two distinct outputs in this representation. -/
structure Effect (u : Ports S) (O : Type) where
  live : Finset O
  made : List (u.Role × List (O × Data S))

def Source (canTake canMake : O → Bool) (out : Effect u O) : Prop :=
  p.Room s canTake canMake ∧
  out.live = (s.live \ p.selection.taken.toFinset) ∪ p.selection.made.toFinset ∧
  ∃ f : u.Family (Closed S), u.Compatible f ∧
    (∀ i, (p.picks i).Matches s (f i) ∧ (p.picks i).guarded s (f i)) ∧
    out.made = p.output f

def Compiled (canTake canMake : O → Bool) (result : Result (p.positive s)) (out : Effect u O) : Prop :=
  p.preflight s canTake canMake = some out.live ∧
  ∃ g : Assignment u.combined (Closed S), Recovered result g ∧ p.guards s g ∧ out.made = p.writes g

/-- Forward realization and backward no-invention at a chosen physical
selection. A refuted result cannot supply a model. An unfinished result
may still have many models; this theorem does not choose between them. -/
theorem compiled_iff (canTake canMake : O → Bool)
    (result : Result (p.positive s)) (out : Effect u O) :
    p.Compiled s canTake canMake result out ↔ p.Source s canTake canMake out := by
  unfold Compiled Source
  rw [preflight_iff]
  constructor
  · rintro ⟨⟨room,live⟩,g,solved,neg,output⟩
    exact ⟨room,live,u.restrict g,u.compatible g,
      fun i => ⟨(p.solved_iff s result g).mp solved i,(p.guards_iff s g).mp neg i⟩,
      output.trans (p.grouped g)⟩
  · rintro ⟨room,live,f,agree,meets,output⟩
    refine ⟨⟨room,live⟩,u.glue f,?_,?_,?_⟩
    · rw [p.solved_iff, u.restrict_glue agree]
      exact fun i => (meets i).1
    · rw [guards_iff, u.restrict_glue agree]
      exact fun i => (meets i).2
    · rwa [grouped, u.restrict_glue agree]

def Effect.rows (out : Effect u O) : List (O × Data S) := out.made.flatMap Prod.snd

def Effect.apply (out : Effect u O) (before : Store S O) : Store S O :=
  ⟨out.live, RootCommit.overlay before.label (out.rows.map Prod.fst) (out.rows.map Prod.snd)⟩

omit [DecidableEq O] in
theorem output_ids (f : u.Family (Closed S)) :
    ((p.output f).flatMap Prod.snd).map Prod.fst = p.selection.made := by
  simp only [output, List.flatMap_map, List.map_flatMap, Function.comp_def,
    Pick.outputs, List.map_map, selection]

variable {p s} {canTake canMake : O → Bool} {out : Effect u O}

theorem Source.ids (source : p.Source s canTake canMake out) :
    out.rows.map Prod.fst = p.selection.made := by
  obtain ⟨_,_,_,_,_,made⟩ := source
  rw [Effect.rows, made, output_ids]

private theorem overlay_labels (xs : List (O × Data S)) (label : O → Data S) (o : O) :
    RootCommit.overlay label (xs.map Prod.fst) (xs.map Prod.snd) o =
      relabel (Tm := fun _ : Unit => Data S) (a := ()) label
        (xs.map Prod.fst) (xs.map Prod.snd) o := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases h : o = x.1
    · simp [RootCommit.overlay, relabel, h]
    · simp [RootCommit.overlay, relabel, h, ih]

theorem Source.labels (source : p.Source s canTake canMake out)
    (o : O) (value : Data S) :
    (o ∈ (out.apply s).live ∧ (out.apply s).label o = value) ↔
    (o ∈ s.live ∧ o ∉ p.selection.taken ∧ s.label o = value) ∨ (o,value) ∈ out.rows := by
  have ids := source.ids
  have distinct := source.1.2.1
  have fresh := source.1.2.2.2.2
  have present : o ∈ out.live ↔
      (o ∈ s.live ∧ o ∉ p.selection.taken) ∨ o ∈ p.selection.made := by
    rw [source.2.1]
    simp
  simp only [Effect.apply, overlay_labels, present]
  by_cases made : o ∈ p.selection.made
  · have old := (fresh o made).1
    obtain ⟨⟨_,v⟩,member,eq⟩ := List.mem_map.mp (ids.symm ▸ made : o ∈ out.rows.map Prod.fst)
    dsimp at eq
    subst o
    have read (x : O × Data S) (inside : x ∈ out.rows) :=
      Firing.relabel_zip (Tm := fun _ : Unit => Data S) (a := ()) s.label
        (out.rows.map Prod.fst) (out.rows.map Prod.snd) (by rwa [ids])
        (by simp) x (by
          have paired := List.zip_unzip out.rows
          rw [List.unzip_eq_map] at paired
          rwa [paired])
    simp only [old, false_and, false_or, made, true_and]
    exact ⟨fun same => by rw [← same, read _ member]; exact member,
      fun inside => read _ inside⟩
  · have new : (o,value) ∉ out.rows := by
      intro mem
      exact made (ids ▸ List.mem_map.mpr ⟨(o,value),mem,rfl⟩)
    rw [Firing.relabel_of_not_mem _ _ _ (by rwa [ids])]
    simp only [new, made, or_false, and_assoc]

end Plan

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Ports
