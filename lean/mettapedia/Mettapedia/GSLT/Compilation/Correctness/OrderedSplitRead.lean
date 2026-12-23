module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitFields

/-!
# A symbolic read of the split proof

The incoming term can be open at any ambient depth. The actual
native guards return the original assignment. The body occurrence
at depth one encloses two checks and two identical query rows. The
first receiving phase keeps both step calls and one query. The last
keeps only the slow step and the other query.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native (Image Layout Schedule)

open Native (Mark)
open Substitution (liftBVars liftBVars_zero)
open Batch.Phase (direct front back)

def answer (l : Leg) (u : Pattern) :=
  Mark.query 0 (rel l) [atom l] (initial l u) [⟨[atom l],[]⟩]

def trail (l : Leg) (u : Pattern) : List Mark :=
  match l with
  | .source => [.step (apart l),answer l u,answer l u]
  | .early => [.step (apart l),answer l u]
  | .late => [answer l u]

def record (l : Leg) (u : Pattern) : List (List Mark) :=
  [.step (single l u)] :: (trail l u).map fun m => [m]

def queryAt (l : Leg) (u : Pattern) (s : Frame) :=
  Native.one .rows (env l) entry.language s (initial l u) (test l) (.base (initial l u)) =
    some ([answer l u],initial l u)

variable (l : Leg) (u : Pattern)

theorem read_queries :
    queryAt .source u (schematic.next (schematic.next (frame .source))) ∧
    queryAt .source u (schematic.next (schematic.next (schematic.next (frame .source)))) ∧
    queryAt .early u (schematic.next (schematic.next (frame .early))) ∧
    queryAt .late u (schematic.next (frame .late)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> unfold queryAt
  · exact Batch.Uniform.answer (leg := none) (x := "y") (u := Batch.b) rfl rfl rfl
      (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact Batch.Uniform.answer (leg := none) (x := "y") (u := Batch.b) rfl rfl rfl
      (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact Batch.Uniform.answer (leg := some front) (x := "y") (u := Batch.sealedA) rfl rfl rfl
      (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact Batch.Uniform.answer (leg := some back) (x := "y") (u := Batch.sealedA) rfl rfl rfl
      (List.mem_cons_of_mem _ List.mem_cons_self)

theorem read_guards : Native.sequence .rows (env l) entry.language (schematic.next (frame l))
    (initial l u) (previous l) (guards l u) = some (trail l u,initial l u) := by
  obtain ⟨one,two,three,four⟩ := read_queries u
  unfold queryAt at one two three four
  cases l with
  | source => simp [previous,guards,Native.sequence,quick_seen,one,two,trail]
  | early => simp [previous,guards,Native.sequence,quick_seen,three,trail]
  | late => simp [previous,guards,Native.sequence,four,trail]

theorem read_branch : Native.read .rows (env l) entry.language (branch l u) =
    some (.step (single l u) :: trail l u) := by
  have site := (declared l).1
  have head : initial l u ∈ schematic.matchLeft (rule l) (branch l u).start := by
    rw [matched]
    exact List.mem_cons_self
  have endAt := reduced l u
  change Native.read _ _ _ ⟨1,(branch l u).start,
    .rule (rootIndex l) (initial l u) (step l u :: guards l u),(branch l u).finish⟩ = _
  have each : Native.sequence .rows (env l) entry.language (frame l)
      (initial l u) (rule l).premises (step l u :: guards l u) =
      some (.step (single l u) :: trail l u,initial l u) := by
    change Native.sequence _ _ _ _ _ (leafPremise l :: previous l) _ = _
    simp [Native.sequence,step_seen,read_guards]
  unfold frame at each
  simp [Native.read,site,head,each,endAt,guard]

theorem branch_panels :
    Native.panels .rows (env l) entry.language (branch l u) = some (rootIndex l,record l u) := by
  rw [Native.panels,read_branch]
  cases l <;> rfl

theorem single_panels :
    Native.panels .rows (env l) entry.language (single l u) = some (leafIndex l,[]) := by
  have head := single_matched l u
  have tail := single_reduced l u
  have site := (declared l).2.1
  change Native.panels _ _ _ ⟨0,(single l u).start,.rule (leafIndex l) [("x",u)] [],
    (single l u).finish⟩ = _
  have empty : (leafRule l).premises = [] := rfl
  simp [Native.panels,Native.read,site,head,tail,empty,Native.sequence,guard]
  rfl

theorem box_panels :
    Native.panels .rows (env l) entry.language (box l u) = some (0,[[.step (branch l u)]]) := by
  let c := branch l u
  have site := (declared l).2.2.2
  have condition : Native.one .rows (env l) entry.language body.frame
      (BindingField.initial c.start) BindingField.condition
      (BindingField.answer c.start c.finish c.proof) =
        some ([.step c],BindingField.final c.start c.finish) :=
    Batch.Uniform.observed (c := c) body.depth (body.request c.start c.finish)
      (body.matched c.start c.finish) (BindingField.Schema.resolved c.start c.finish)
  have each : Native.sequence .rows (env l) entry.language body.frame
      (BindingField.initial c.start) body.written.premises
      [BindingField.answer c.start c.finish c.proof] =
      some ([.step c],BindingField.final c.start c.finish) := by
    change Native.sequence _ _ _ _ _ [BindingField.condition] _ = _
    simp [Native.sequence,condition]
  unfold BindingField.Schema.frame at each
  change Native.panels _ _ _ ⟨0,body.wrap c.start,
    .rule 0 (BindingField.initial c.start) [BindingField.answer c.start c.finish c.proof],
    body.wrap c.finish⟩ = _
  simp [Native.panels,Native.read,site,body.head,each,body.reduct,guard]
  rfl

#print axioms branch_panels
#print axioms single_panels
#print axioms box_panels

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob
