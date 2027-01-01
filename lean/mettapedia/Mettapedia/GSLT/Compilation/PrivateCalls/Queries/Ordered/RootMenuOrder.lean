module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseJoins
public import Mettapedia.GSLT.LanguageDef.LabeledTreeOrder
public import Mettapedia.GSLT.LanguageDef.MeTTaILFirstOrderRuleCompilation

/-! # Proof keys of closed first-order root menus

Declaration order is followed by the ordered proof choices at its
premise ports. Each ordinary pattern match supplies at most one
substitution. Consequently these proof trees distinguish source
occurrences even when their result is the same.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.RootMenuOrder

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep GeneralFirstOrderProjection
open LanguageDef.MeTTaILFirstOrderRuleCompilation
open LanguageDef.LabeledTreeOrder (LabeledTree)
open EvaluationPremiseMachine (Request Answers Frames replies resume Clause scan runAt run table row?)

def key : Witness → LabeledTree
  | .rule index _ premises => .node index (.node premises.length [] :: premises.attach.map (fun child => key child.val))
  | .premiseStep proof .. => key proof
  | _ => .node 0 []
termination_by w => sizeOf w
decreasing_by
  · have less := List.sizeOf_lt_of_mem child.property
    simp_wf
    omega
  · simp_wf
    omega

def before (a b : Witness × Pattern) : Prop := key a.1 < key b.1

private theorem single_match {pattern : Pattern} (ordinary : FirstOrder pattern) (term : Pattern) :
    ∃ choice : Option Bindings, matchPattern pattern term = choice.toList := by
  have possible : (compilePattern? pattern).isSome = true := by
    rw [compilePattern?_isSome_eq_isMatchCorrectAux]
    exact ordinary.isMatchCorrect
  obtain ⟨plan,compiled⟩ := Option.isSome_iff_exists.mp possible
  refine ⟨plan.match? term,?_⟩
  rw [PatternPlan.match?_toList,run_eq_matchPattern,erase_of_compilePattern? _ _ compiled]

theorem direct_singleton (arm : ClosedPremises.Arm) (direct : arm.qs = []) (ordinal : Nat)
    {subject : Pattern} {answer : Witness × Pattern} (probe call : Pattern → Answers)
    (known : answer ∈ (Clause.mk arm.rule arm.qs).fire ordinal probe subject) :
    (Clause.mk arm.rule arm.qs).fire ordinal call subject = [answer] := by
  have stable : (Clause.mk arm.rule arm.qs).fire ordinal probe subject =
      (Clause.mk arm.rule arm.qs).fire ordinal call subject := by
    simp only [Clause.fire,direct,resume]
  rw [stable] at known
  have onlyOne : ((Clause.mk arm.rule arm.qs).fire ordinal call subject).length ≤ 1 := by
    obtain ⟨choice,exactMatch⟩ := single_match arm.firstOrder subject
    simp only [Clause.fire,matchRule_eq_matchPattern arm.capture,exactMatch,direct,resume]
    cases choice with
    | none => simp
    | some bindings =>
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact List.length_filterMap_le _ _
  cases complete : (Clause.mk arm.rule arm.qs).fire ordinal call subject with
  | nil => simp [complete] at known
  | cons first later =>
    have empty : later = [] := by
      rw [complete,List.length_cons] at onlyOne
      apply List.length_eq_zero_iff.mp
      omega
    simp [complete,empty] at known
    simp [empty,known]

private theorem replies_ordered {call : Pattern → Answers}
    (sorted : ∀ s, (call s).Pairwise before) (bindings : Bindings) {q : Request}
    (ordinary : FirstOrder q.target) :
    (replies call bindings q).Pairwise (fun a b => key a.1 < key b.1) := by
  rw [replies,List.pairwise_flatMap]
  constructor
  · intro entry _
    obtain ⟨choice,exactMatch⟩ := single_match ordinary entry.2
    rw [exactMatch]
    cases choice with
    | none => exact .nil
    | some matched =>
      cases found : mergeBindings bindings matched <;> simp [found]
  · apply (sorted _).imp
    intro a b ordered first firstRead second secondRead
    obtain ⟨firstMatch,_,firstWritten⟩ := List.mem_filterMap.mp firstRead
    obtain ⟨secondMatch,_,secondWritten⟩ := List.mem_filterMap.mp secondRead
    obtain ⟨firstBindings,_,rfl⟩ := Option.map_eq_some_iff.mp firstWritten
    obtain ⟨secondBindings,_,rfl⟩ := Option.map_eq_some_iff.mp secondWritten
    simpa [key,before] using ordered

private def framesBefore (a b : List Witness × Bindings) : Prop :=
  LabeledTree.ListLt (a.1.map key) (b.1.map key)

private theorem resume_ordered {call : Pattern → Answers}
    (sorted : ∀ s, (call s).Pairwise before) (bindings : Bindings) (requests : List Request)
    (ordinary : ∀ q ∈ requests, FirstOrder q.target) :
    (resume call bindings requests).Pairwise framesBefore := by
  induction requests generalizing bindings with
  | nil => exact List.pairwise_singleton _ _
  | cons q qs ih =>
    rw [resume,List.pairwise_flatMap]
    constructor
    · intro reply _
      rw [List.pairwise_map]
      exact (ih reply.2 (fun r present => ordinary r (List.mem_cons_of_mem _ present))).imp
        fun {_ _} tails => LabeledTree.ListLt.tail tails
    · apply (replies_ordered sorted bindings (ordinary q List.mem_cons_self)).imp
      intro a b ordered first firstRead second secondRead
      obtain ⟨firstTail,_,rfl⟩ := List.mem_map.mp firstRead
      obtain ⟨secondTail,_,rfl⟩ := List.mem_map.mp secondRead
      exact LabeledTree.ListLt.head ordered

private theorem resume_length {call : Pattern → Answers} (bindings : Bindings) (requests : List Request)
    {result : List Witness × Bindings} (found : result ∈ resume call bindings requests) :
    result.1.length = requests.length := by
  induction requests generalizing bindings result with
  | nil => obtain rfl := List.mem_singleton.mp found; rfl
  | cons q qs ih =>
    obtain ⟨reply,_,found⟩ := List.mem_flatMap.mp found
    obtain ⟨rest,present,rfl⟩ := List.mem_map.mp found
    simp [ih reply.2 present]

private theorem fire_ordered {call : Pattern → Answers} (sorted : ∀ s, (call s).Pairwise before)
    (arm : ClosedPremises.Arm) (index : Nat) (subject : Pattern) :
    ((Clause.mk arm.rule arm.qs).fire index call subject).Pairwise before := by
  unfold Clause.fire
  rw [matchRule_eq_matchPattern arm.capture]
  obtain ⟨choice,exactMatch⟩ := single_match arm.firstOrder subject
  rw [exactMatch]
  cases choice with
  | none => exact .nil
  | some bindings =>
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [List.pairwise_filterMap]
    apply (resume_ordered sorted bindings arm.qs arm.targets).imp_of_mem
    intro left right readL readR ordered a addedA b addedB
    obtain ⟨targetA,_,rfl⟩ := Option.map_eq_some_iff.mp addedA
    obtain ⟨targetB,_,rfl⟩ := Option.map_eq_some_iff.mp addedB
    have same := (resume_length bindings arm.qs readL).trans (resume_length bindings arm.qs readR).symm
    change LabeledTree.TreeLt (key (.rule index bindings left.1)) (key (.rule index bindings right.1))
    have children : LabeledTree.ListLt (left.1.map key) (right.1.map key) := ordered
    simpa [key,same] using LabeledTree.TreeLt.children (label := index)
      (LabeledTree.ListLt.tail (head := .node right.1.length []) children)

private theorem fire_label {clause : Clause} {index : Nat} {call : Pattern → Answers}
    {subject : Pattern} {answer : Witness × Pattern} (found : answer ∈ clause.fire index call subject) :
    ∃ children, key answer.1 = .node index children := by
  obtain ⟨bindings,_,produced⟩ := List.mem_flatMap.mp found
  obtain ⟨⟨premises,final⟩,_,result⟩ := List.mem_filterMap.mp produced
  obtain ⟨target,_,rfl⟩ := Option.map_eq_some_iff.mp result
  exact ⟨.node premises.length [] :: premises.map key,by simp [key]⟩

theorem scan_ordered {l : LanguageDef.Source} (qualified : ClosedPremises.Program l) {call : Pattern → Answers}
    (sorted : ∀ s, (call s).Pairwise before) (subject : Pattern) :
    (scan (table l) call subject).Pairwise before := by
  have code : table l = qualified.arms.map (fun arm => some (Clause.mk arm.rule arm.qs)) := by
    simp only [table,← qualified.inventory,List.map_map]
    apply List.map_congr_left
    intro a _
    simp [row?,a.requests]
  simp only [scan,code,List.length_map,List.getElem?_map]
  rw [List.pairwise_flatMap]
  constructor
  · intro index _
    cases selected : qualified.arms[index]? with
    | none => simp
    | some arm => simpa [selected] using fire_ordered sorted arm index subject
  · apply List.pairwise_lt_range.imp
    intro i j order first earlier second later
    cases left : qualified.arms[i]? with
    | none => simp [left] at earlier
    | some a =>
      cases right : qualified.arms[j]? with
      | none => simp [right] at later
      | some b =>
        obtain ⟨xs,keyA⟩ := fire_label (show first ∈ (Clause.mk a.rule a.qs).fire i call subject by
          simpa [left] using earlier)
        obtain ⟨ys,keyB⟩ := fire_label (show second ∈ (Clause.mk b.rule b.qs).fire j call subject by
          simpa [right] using later)
        unfold before
        rw [keyA,keyB]
        exact LabeledTree.TreeLt.label order

/-- Every closed first-order menu is already in strict proof order. -/
theorem run_ordered {l : LanguageDef.Source} (qualified : ClosedPremises.Program l) (subject : Pattern) :
    (run (table l) subject).Pairwise before := by
  suffices all : ∀ height term, (runAt (table l) height term).Pairwise before by
    exact all _ _
  intro height
  induction height with
  | zero => intro term; exact .nil
  | succ height ih => intro term; exact scan_ordered qualified ih term

theorem run_keys_nodup {l : LanguageDef.Source} (qualified : ClosedPremises.Program l) (subject : Pattern) :
    ((run (table l) subject).map fun result => key result.1).Nodup := by
  apply List.pairwise_map.mpr
  exact (run_ordered qualified subject).imp (fun {_ _} ordered => ne_of_lt ordered)

theorem sorted_menu_exact {l : LanguageDef.Source} (qualified : ClosedPremises.Program l) (subject : Pattern)
    {assembled : Answers} (complete : assembled.Perm (run (table l) subject))
    (sorted : assembled.Pairwise before) : assembled = run (table l) subject := by
  apply List.Perm.eq_of_pairwise _ sorted (run_ordered qualified subject) complete
  intro _ _ _ _ first second
  exact (lt_asymm first second).elim

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.RootMenuOrder
