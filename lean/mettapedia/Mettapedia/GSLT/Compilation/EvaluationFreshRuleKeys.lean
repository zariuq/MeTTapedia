module

public import Mettapedia.GSLT.Compilation.EvaluationDeclarationKeys

/-! # Distinct rewrite headers for every stage and source occurrence -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.DeclarationKeys
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Spec)
open SourceInventory (slots rows wrappers)

def wrapperKeys (l : LanguageDef.Source) (ri : RewriteRule × Nat) : List RuleKey :=
  ((Uniform.WellFormedCheck.ruleSorts l ri.1).filterMap (fun | .base t => some t | _ => none)).map (.contract ri.2)

def ruleKeys (l : LanguageDef.Source) (s : Spec) :=
  l.terms.flatMap (controlKeys s) ++ l.typeNames.map RuleKey.returning ++ l.rewrites.zipIdx.flatMap (wrapperKeys l)

private theorem wrapped_names (n : Layout) (l : LanguageDef.Source) (ri : RewriteRule × Nat) :
    (wrappers n l ri).map RewriteRule.name = (wrapperKeys l ri).map (RuleKey.text n) := by
  simp [wrappers,wrapperKeys,List.map_map,Function.comp_def,contractionRule,wrapRule,RuleKey.text,RuleKey.data,
    name,Tag.text,contracted,String.append_assoc]
  congr 2

theorem rule_names (l : LanguageDef.Source) (s : Spec) :
    (rows l s false).map RewriteRule.name = (ruleKeys l s).map (RuleKey.text (layout l)) := by
  simp [rows,ruleKeys,List.map_flatMap,numbered_controls,wrapped_names,List.map_map,Function.comp_def,RuleKey.text,
    RuleKey.data,name,Tag.text,haltRule,controlRule,String.append_assoc]

private def RuleKey.owner : RuleKey → Option String
  | .value h | .ready h | .focus h | .resume h _ => some h
  | _ => none

private theorem controls_owned {k : RuleKey} {g : GrammarRule} {s : Spec} (member : k ∈ controlKeys s g) :
    k.owner = some g.label := by
  rcases List.mem_cons.mp member with rfl | rest
  · unfold front
    split <;> try rfl
    split <;> rfl
  · split at rest
    · cases rest
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp rest; rfl

private theorem keys_of_wrapper {k : RuleKey} {l : LanguageDef.Source} {ri : RewriteRule × Nat}
    (mem : k ∈ wrapperKeys l ri) : ∃ t, k = .contract ri.2 t := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨t,rfl⟩

private theorem control_unique (s : Spec) (g : GrammarRule) : (controlKeys s g).Nodup := by
  unfold controlKeys
  split
  · exact List.nodup_singleton _
  · rename_i active
    apply List.nodup_cons.mpr
    constructor
    · rintro elem
      obtain ⟨j,_,eq⟩ := List.mem_map.mp elem
      unfold front at eq
      simp only [active,↓reduceIte] at eq
      split at eq <;> contradiction
    · apply (List.nodup_range).map
      intro i j eq; exact (RuleKey.resume.inj eq).2

private theorem wrapped_unique (l : LanguageDef.Source) (ri : RewriteRule × Nat) : (wrapperKeys l ri).Nodup := by
  unfold wrapperKeys
  apply List.Nodup.map
  · intro x y h; exact (RuleKey.contract.inj h).2
  · apply List.Nodup.filterMap _ (LanguageDef.LanguageSortInference.nodup_eraseDups _)
    intro a b ty one two
    cases a <;> cases b <;> simp_all

theorem rule_keys_nodup (l : LanguageDef.Source) (s : Spec) (valid : l.validate = []) : (ruleKeys l s).Nodup := by
  have controls : (l.terms.flatMap (controlKeys s)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun g _ => control_unique s g,?_⟩
    have sources : List.Pairwise (fun a b : GrammarRule => a.label ≠ b.label) l.terms :=
      List.pairwise_map.mp (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil l valid)
    apply sources.imp
    intro g h diff
    apply List.disjoint_left.mpr
    intro k first second
    exact diff (Option.some.inj ((controls_owned first).symm.trans (controls_owned second)))
  have returns : (l.typeNames.map RuleKey.returning).Nodup :=
    (LanguageDef.Source.typeNames_nodup_of_validate_eq_nil l valid).map (fun _ _ h => RuleKey.returning.inj h)
  have opens : (l.terms.flatMap (controlKeys s) ++ l.typeNames.map RuleKey.returning).Nodup := by
    refine List.nodup_append.mpr ⟨controls,returns,?_⟩
    rintro a first b second rfl
    obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp first
    obtain ⟨t,_,eq⟩ := List.mem_map.mp second
    rw [←eq] at ins
    exact nomatch controls_owned ins
  have contracted : (l.rewrites.zipIdx.flatMap (wrapperKeys l)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun ri _ => wrapped_unique l ri,?_⟩
    have indices : List.Pairwise (fun x y : RewriteRule × Nat => x.2 ≠ y.2) l.rewrites.zipIdx :=
      List.pairwise_map.mp (List.nodup_zipIdx_map_snd l.rewrites)
    apply indices.imp
    intro ri rj diff
    apply List.disjoint_left.mpr
    intro k first second
    obtain ⟨t,h⟩ := keys_of_wrapper first
    obtain ⟨u,h'⟩ := keys_of_wrapper second
    exact diff (RuleKey.contract.inj (h.symm.trans h')).1
  refine List.nodup_append.mpr ⟨opens,contracted,?_⟩
  rintro a part b other rfl
  obtain ⟨ri,_,one⟩ := List.mem_flatMap.mp other
  obtain ⟨t,rfl⟩ := keys_of_wrapper one
  rcases List.mem_append.mp part with before | ret
  · obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp before; exact nomatch controls_owned ins
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp ret; cases eq

theorem distinct_rewrite_headers (l : LanguageDef.Source) (s : Spec) (valid : l.validate = []) :
    ((rows l s false).map RewriteRule.name).Nodup := by
  rw [rule_names]
  exact (rule_keys_nodup l s valid).map (RuleKey.text_injective _)

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.DeclarationKeys
