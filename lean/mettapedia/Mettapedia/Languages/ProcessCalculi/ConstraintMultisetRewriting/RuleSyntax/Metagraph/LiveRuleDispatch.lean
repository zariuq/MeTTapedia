module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDispatch

/-! # Rules are read from a chosen occurrence and part, at the step
The code source is an ordinary metagraph store. It may be another space
or the very space being rewritten. The catalogue is supplied explicitly:
an inert rule-shaped atom is never executed by loading it. The address
is part of a labelled step; forgetting it below preserves possible data
successors, not the number of proofs, grants, or selected occurrences. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveRuleDispatch
open Publication RulePositions RuleDomains RuleData
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {Obj O C : Type} [DecidableEq C] [DecidableEq O] {H : Obj → Obj → Type} {E : Extensions H}

def read? (frames : Codec Obj) (bank : Store C) (access : Address C → Bool) (at_ : Address C) : Option (Clause Obj) :=
  if access at_ then (bank.read at_).bind (clause frames).read else none

theorem read_exact (frames : Codec Obj) (bank : Store C) (access : Address C → Bool) (at_ : Address C) (c : Clause Obj) :
    read? frames bank access at_ = some c ↔ access at_ = true ∧ bank.read at_ = some ((clause frames).write c) := by
  cases h : access at_ <;> simp only [read?,h,ite_true,Bool.false_eq_true,ite_false,false_and,
    true_and,reduceCtorEq,iff_self]
  constructor
  · intro yes; obtain ⟨t,here,body⟩ := Option.bind_eq_some_iff.mp yes
    exact (clause_exact frames t c).mp body ▸ here
  · intro here; rw [here]; exact (clause frames).read_write c

def entries (frames : Codec Obj) (bank : Store C) (access : Address C → Bool) (sites : List (Address C)) :=
  sites.filterMap fun a => (read? frames bank access a).map (fun c => (a,c))

theorem entries_exact (frames : Codec Obj) (bank : Store C) (access : Address C → Bool) (sites : List (Address C))
    (a : Address C) (c : Clause Obj) :
    (a,c) ∈ entries frames bank access sites ↔ a ∈ sites ∧ access a = true ∧ bank.read a = some ((clause frames).write c) := by
  constructor
  · intro hit
    obtain ⟨i,inside,at_⟩ := List.mem_filterMap.mp hit
    obtain ⟨c',read,eq⟩ := Option.map_eq_some_iff.mp at_
    cases eq; exact ⟨inside,(read_exact ..).mp read⟩
  · rintro ⟨inside,allowed,found⟩
    exact List.mem_filterMap.mpr ⟨_,inside,by simp [(read_exact ..).mpr ⟨allowed,found⟩]⟩

/-- This definition describes the declarations directly from the atoms as
written. It doesn't call the interpreter. -/
def displayed (frames : Codec Obj) (sym : Option SymbolCodec) (bank : Store C) (access : Address C → Bool)
    (sites : List (Address C)) : Rules Obj :=
  ⟨{c | ∃ a ∈ sites, access a = true ∧ bank.read a = some ((clause frames).write c)},sym⟩

variable (X : Interface.Frames (@Values Obj) H)

def At (frames : Codec Obj) (bank : Store C) (access : Address C → Bool) (at_ : Address C) (m : Policy)
    (sym : Option SymbolCodec) (can : Write O → Bool) (s t : State (@Values Obj) O) : Prop :=
  match read? frames bank access at_ with
  | none => False
  | some c => RuleDispatch.Contract (E := E) X m sym can s t c

theorem labelled (frames : Codec Obj) (bank : Store C) (access : Address C → Bool) (a : Address C) (m : Policy)
    (sym : Option SymbolCodec) (can : Write O → Bool) (s t : State (@Values Obj) O) :
    At (E := E) X frames bank access a m sym can s t ↔
      ∃ c, access a = true ∧ bank.read a = some ((clause frames).write c) ∧ RuleDispatch.Contract (E := E) X m sym can s t c := by
  cases h : read? frames bank access a with
  | none =>
    simp only [At,h,false_iff,not_exists]
    rintro c ⟨allowed,here,_⟩
    rw [(read_exact ..).mpr ⟨allowed,here⟩] at h; contradiction
  | some c =>
    constructor
    · intro step; obtain ⟨allowed,read⟩ := (read_exact ..).mp h
      exact ⟨c,allowed,read,by simpa [At,h] using step⟩
    · rintro ⟨d,allowed,read,step⟩
      have eq := Option.some.inj (h.symm.trans ((read_exact ..).mpr ⟨allowed,read⟩))
      subst d; simpa [At,h] using step

theorem live_step (frames : Codec Obj) (bank : Store C) (access : Address C → Bool) (sites : List (Address C))
    (m : Policy) (sym : Option SymbolCodec) (can : Write O → Bool) (s t : State (@Values Obj) O) :
    (∃ a ∈ sites, At (E := E) X frames bank access a m sym can s t) ↔
      Fires (E := E) (.parts m (displayed frames sym bank access sites)) X s t can := by
  rw [RuleDispatch.clause_step_iff]
  constructor
  · rintro ⟨a,member,hit⟩
    obtain ⟨c,allowed,read,p,admitted,issue⟩ := (labelled ..).mp hit
    exact ⟨c,⟨a,member,allowed,read⟩,p,admitted,issue⟩
  · rintro ⟨c,⟨a,member,allowed,read⟩,p,ok,committed⟩
    exact ⟨a,member,(labelled ..).mpr ⟨c,allowed,read,p,ok,committed⟩⟩

/-- An unrelated publication need not invalidate a selected clause. If
read authority changes, this lemma cannot omit that change. -/
theorem stable_read (frames : Codec Obj) {bank next : Store C} {edits : List (Write C)}
    {grant : Write C → Bool} (commit : Batch grant bank edits next) (a : Address C) (auth auth' : Address C → Bool)
    (same : auth a = auth' a) (apart : ∀ e ∈ edits, separated e.address a = true) :
    read? frames bank auth a = read? frames next auth' a := by
  simp only [read?,same,read_batch commit a apart]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveRuleDispatch
