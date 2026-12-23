module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyFields

/-!
# A uniform family of receiving paths with a duplicated child

The imported rules retain their installed ordinals. The two later
checks are thus available for every argument, while the copied
early rule consumes three child occurrences originating at only
two positions. The whole job still commits exactly twice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies.OpenJob

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)

open Split.OpenJob (initial single step fast test leafPremise checkPremise apart answer params
  branch branch_panels job applyEarly applyLate record InputsAt data)
open Substitution (liftBVars liftBVars_zero)

open Native.Copying.Interpretation (Sends)
open Split.OpenJob (box box_panels single_panels leaf_fits branch_fits Stable)

theorem retained {c : Call} {i : Nat} {xs : List (List Native.Mark)}
    (seen : Native.panels .rows Batch.target Split.entry.language c = some (i,xs)) :
    Native.panels .rows Batch.target receiver.definition c = some (i,xs) := by
  obtain ⟨depth,x,w,y⟩ := c
  have observed := Native.read_flatten seen
  cases w <;> try contradiction
  case rule j bs ws =>
    have here : ∃ r, Split.entry.language.rewrites[j]? = some r := by
      simp only [Native.read,Option.bind_eq_bind,Option.bind_eq_some_iff] at observed
      obtain ⟨_,site,_⟩ := observed
      exact ⟨_,site⟩
    obtain ⟨r,site⟩ := here
    have same : receiver.definition.rewrites[j]? = Split.entry.language.rewrites[j]? := by
      rw [Split.OpenJob.rules] at site
      rw [rules,Split.OpenJob.rules,extended,List.getElem?_append_left
        (List.getElem?_eq_some_iff.mp site).choose]
    rw [← seen]
    simp only [Native.panels,Native.read,same,
      Native.Copying.same_sequence .rows Batch.target receiver.definition Split.entry.language]

abbrev r := jobRoute true
abbrev b := Phase.fromLayout (Split.use .back 3)
abbrev carried (route : Native.Copying.Interpretation) :=
  Sends .rows route Batch.source Split.entry.language Batch.target receiver.definition

variable {u : Pattern}

theorem quick_case : carried (r.slot 3 1) (apart .source) := by
  have first : carried r Split.joint :=
    (transported true).child (box_panels .source Split.x) (n := 0)
      (ms := [.step Split.joint]) rfl List.mem_cons_self
  exact first.child (branch_panels .source Split.x) (n := 1)
    (ms := [.step (apart .source)]) rfl List.mem_cons_self

theorem leaf_case (ok : Stable u) : carried (r.slot 3 0) (Split.OpenJob.single .source u) := by
  refine Sends.node (single_panels .source u) ?_ (leaf_fits ok) ?_ ?_
  · intro d part
    change d ∈ [applied,b] at part
    rcases List.mem_cons.mp part with rfl | m
    · exact retained (single_panels .early _)
    · rw [List.mem_singleton.mp m]
      exact retained (single_panels .late _)
  · intro _ _ hit;contradiction
  · intro _ _ hit;contradiction

theorem supplied (ok : Stable u) :
    Native.Copying.Supplied .rows r Batch.source Split.entry.language Batch.target
      receiver.definition 3 (Split.OpenJob.record .source u) := by
  intro n ms atN c mem
  have lt : n < 4 := (List.getElem?_eq_some_iff.mp atN).choose
  interval_cases n
  · obtain rfl := Option.some.inj atN
    rw [List.mem_singleton.mp (show c ∈ [Split.OpenJob.single .source u] from mem)]
    exact leaf_case ok
  · obtain rfl := Option.some.inj atN
    rw [List.mem_singleton.mp (show c ∈ [apart .source] from mem)]
    exact quick_case
  · obtain rfl := Option.some.inj atN
    exact nomatch (show c ∈ ([] : List Call) from mem)
  · obtain rfl := Option.some.inj atN
    exact nomatch (show c ∈ ([] : List Call) from mem)

theorem geometry (c : Call) : r.Fits c ↔ Split.chosen.Fits c := by
  have two : r.steps c = [applied.send c,b.send c] := rfl
  have old : Split.chosen.steps c = [Split.OpenJob.f.send c,Split.OpenJob.g.send c] := rfl
  rw [Native.Copying.Interpretation.Fits,Native.Schedule.Fits,Native.Connects,Native.Connects,
    two,old]
  simp only [ne_eq,List.cons_ne_nil,not_false_eq_true,true_and,Native.follow]
  rfl

theorem sent_branch (ok : Stable u) : carried r (branch .source u) := by
  refine Sends.node (branch_panels .source u) ?_ ((geometry _).mpr (branch_fits ok)) ?_ (supplied ok)
  · intro d part
    change d ∈ [applied,b] at part
    rcases List.mem_cons.mp part with rfl | m
    · exact sent u
    · rw [List.mem_singleton.mp m]
      exact retained (branch_panels .late _)
  · intro n ms atN
    have lt : n < 4 := (List.getElem?_eq_some_iff.mp atN).choose
    interval_cases n
    · exact ⟨applied,List.mem_cons_self,by decide⟩
    · exact ⟨applied,List.mem_cons_self,by decide⟩
    · exact ⟨applied,List.mem_cons_self,by decide⟩
    · exact ⟨b,List.mem_cons_of_mem _ List.mem_cons_self,by decide⟩

theorem sent_box : carried r (box .source u) ↔ Stable u := by
  have fit : r.Fits (box .source u) ↔ Stable u := (geometry _).trans Split.OpenJob.box_fits
  refine ⟨fun h => fit.mp h.fits,fun ok => Sends.node (box_panels .source u) ?_ (fit.mpr ok) ?_ ?_⟩
  · intro d part
    change d ∈ [applied,b] at part
    rcases List.mem_cons.mp part with rfl | m
    · have act : applied.send (box .source u) = Batch.enclosed (output (applyEarly u)) := rfl
      rw [act]
      let c := output (applyEarly u)
      have condition : Native.one .rows Batch.target receiver.definition Split.OpenJob.body.frame
          (BindingField.initial c.start) BindingField.condition
          (BindingField.answer c.start c.finish c.proof) =
            some ([.step c],BindingField.final c.start c.finish) :=
        Batch.Uniform.observed (c := c) Split.OpenJob.body.depth
          (Split.OpenJob.body.request c.start c.finish) (Split.OpenJob.body.matched c.start c.finish)
          (BindingField.Schema.resolved c.start c.finish)
      have site : receiver.definition.rewrites[0]? = some Split.OpenJob.body.written := by rw [rules];rfl
      have each : Native.sequence .rows Batch.target receiver.definition Split.OpenJob.body.frame
          (BindingField.initial c.start) Split.OpenJob.body.written.premises
          [BindingField.answer c.start c.finish c.proof] =
          some ([.step c],BindingField.final c.start c.finish) := by
        change Native.sequence _ _ _ _ _ [BindingField.condition] _ = _
        simp [Native.sequence,condition]
      unfold BindingField.Schema.frame at each
      change Native.panels _ _ _ ⟨0,Split.OpenJob.body.wrap c.start,
        .rule 0 (BindingField.initial c.start) [BindingField.answer c.start c.finish c.proof],
        Split.OpenJob.body.wrap c.finish⟩ = _
      simp [Native.panels,Native.read,site,Split.OpenJob.body.head,each,Split.OpenJob.body.reduct,guard]
      rfl
    · rw [List.mem_singleton.mp m]
      exact retained (box_panels .late _)
  · exact fun _ _ _ => ⟨applied,List.mem_cons_self,Nat.zero_lt_succ _⟩
  · intro n ms atN c mem
    cases n with
    | zero =>
      obtain rfl := Option.some.inj atN
      rw [List.mem_singleton.mp (show c ∈ [branch .source u] from mem)]
      exact sent_branch ok
    | succ => contradiction

#print axioms supplied
#print axioms sent_branch
#print axioms sent_box

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies.OpenJob
