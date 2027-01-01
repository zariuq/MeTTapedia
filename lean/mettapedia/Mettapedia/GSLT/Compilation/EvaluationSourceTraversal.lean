module

public import Mettapedia.GSLT.Compilation.EvaluationSourceResumes
public import Mathlib.Data.List.Sigma
public import Init.Data.Nat.ToString

/-! # Source-only coverage of every generated traversal table

A frame's stage is a decimal suffix after its final underscore. Guest labels
may themselves contain underscores. The suffix recovers the stage, and
cancellation then recovers the entire guest label. Consequently every return
catalogue key is unique in a validated presentation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Spec Machine)
open Administration (rawRows)
open SortedExecution (argumentSort)

private def stageChars (s : String) := s.toList.reverse.takeWhile (fun c => c != '_')

private theorem frame_suffix_chars (n : Layout) (h : String) (i : Nat) :
    stageChars (n.frame h i) = (toString i).toList.reverse := by
  have digits : ∀ c ∈ (toString i).toList.reverse, (c != '_') = true := by
    intro c member
    apply bne_iff_ne.mpr
    rintro rfl
    apply Nat.underscore_not_in_toDigits (n := i)
    change '_' ∈ i.repr.toList.reverse at member
    simpa only [List.mem_reverse,Nat.toList_repr] using member
  unfold stageChars Layout.frame
  rw [String.toList_append,List.reverse_append,List.takeWhile_append_of_pos digits]
  simp [String.toList_append,List.reverse_append]

theorem frame_injective (n : Layout) {g h : String} {i j : Nat} (eq : n.frame g i = n.frame h j) :
    g = h ∧ i = j := by
  have suffixes := congrArg stageChars eq
  simp only [frame_suffix_chars,List.reverse_inj] at suffixes
  have stage : i = j := Nat.repr_injective (String.toList_inj.mp suffixes)
  subst j
  exact ⟨by simpa only [Layout.frame,String.append_left_inj,String.append_right_inj] using eq,rfl⟩

private theorem from_stage {n : Layout} {s : Spec} {g : GrammarRule} {ps : List OperandSlot} {key : String × String}
    (mem : key ∈ resumeKeys n s g ps) : ∃ j, key.2 = n.frame g.label j := by
  unfold resumeKeys at mem
  split at mem
  · cases mem
  · obtain ⟨⟨p,j⟩,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨j,rfl⟩

theorem return_keys_nodup (l : LanguageDef.Source) (s : Spec) (valid : l.validate = []) : (returnKeys l s).Nodup := by
  let n := layout l
  let resumes := fun g : GrammarRule => resumeKeys n s g (slots s g)
  let ends := fun t : String => (n.ret t,n.halt t)
  have names := LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil l valid
  have localKeys (g : GrammarRule) : (resumes g).Nodup := by
    unfold resumes resumeKeys
    split
    · exact List.nodup_nil
    · let ps := slots s g
      apply (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd ps))).mpr
      rintro ⟨p,i⟩ pi ⟨q,j⟩ qj eq
      obtain ⟨_,rfl⟩ := frame_injective n (congrArg Prod.snd eq)
      have a := List.mk_mem_zipIdx_iff_getElem?.mp pi
      have b := List.mk_mem_zipIdx_iff_getElem?.mp qj
      rw [Option.some.inj (a.symm.trans b)]
  have rows : (l.terms.flatMap resumes).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun g _ => localKeys g,?_⟩
    have sources : List.Pairwise (fun a b : GrammarRule => a.label ≠ b.label) l.terms := List.pairwise_map.mp names
    apply sources.imp
    intro g h diff
    apply List.disjoint_left.mpr
    intro k first second
    obtain ⟨i,gi⟩ := from_stage first
    obtain ⟨j,gj⟩ := from_stage second
    exact diff (frame_injective n (gi.symm.trans gj)).1
  have terminals : (l.typeNames.map ends).Nodup := by
    apply (LanguageDef.Source.typeNames_nodup_of_validate_eq_nil l valid).map
    intro x y he
    simpa only [ends,Layout.ret,String.append_right_inj] using congrArg Prod.fst he
  apply List.nodup_append.mpr
  refine ⟨rows,terminals,?_⟩
  intro k a other b same
  subst other
  obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp a
  obtain ⟨j,frame⟩ := from_stage ins
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp b
  exact frame_ne_halt n g.label j t frame.symm

/-- No target shape check appears in the hypotheses. The original source
validation supplies names, its well-formed strategy makes values lazy, and
a successful ordinary emitter supplies the legal base-typed slots. -/
theorem traversal_checked {m : Machine} {c : Code} (em : emit m = .ok c) {g : GrammarRule} (inLang : g ∈ m.language.terms) :
    SortedExecution.traversalChecks m (layout m.language) {m.language with «rewrites» := rawRows c} g g.category = true := by
  have source : emitFor m.language m.spec false = .ok c := em
  refine Bool.and_eq_true_iff.mpr ⟨enter_checked m.admitted.valid source inLang,List.all_eq_true.mpr ?_⟩
  rintro ⟨i,j⟩ pos
  have here := List.mk_mem_zipIdx_iff_getElem?.mp pos
  obtain ⟨nm,ty,param⟩ := ((emitFor_coverage m.language m.spec false).mp ⟨c,source⟩).1 g inLang i
    (List.mem_iff_getElem?.mpr ⟨j,here⟩)
  have active : g.label ∉ m.spec.values := by
    intro isValue
    have lazy := m.admitted.strategy.wellFormed.valuesLazy g.label isValue
    change m.spec.order g.label = [] at lazy
    rw [lazy] at here; simp at here
  have key : ((layout m.language).ret (argumentSort g i),(layout m.language).frame g.label j) ∈ returnKeys m.language m.spec := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨g,inLang,?_⟩
    simp only [resumeKeys,active,↓reduceIte]
    apply List.mem_map.mpr
    refine ⟨(⟨i,argumentSort g i⟩,j),List.mk_mem_zipIdx_iff_getElem?.mpr ?_,rfl⟩
    simp [slots,List.getElem?_map,here]
  refine Bool.and_eq_true_iff.mpr ⟨?_,resume_checked source inLang active here
    (List.count_eq_one_of_mem (return_keys_nodup m.language m.spec m.admitted.valid) key)⟩
  simp [StrictExecution.slotCheck,argumentSort,readSlot,param,Except.toOption]

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
