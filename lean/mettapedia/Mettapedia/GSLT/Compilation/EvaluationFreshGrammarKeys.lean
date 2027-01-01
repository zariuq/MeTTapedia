module

public import Mettapedia.GSLT.Compilation.EvaluationDeclarationKeys
public import Batteries.Tactic.OpenPrivate
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # Distinct grammar headers and their actual emitted field signatures -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.DeclarationKeys
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Spec)
open SourceInventory (slots frames)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

def allTypes (l : LanguageDef.Source) : List TypeDecl :=
  let n := layout l
  l.types ++ (n.state :: l.typeNames.map n.kont).map TypeDecl.plain

def allTerms (l : LanguageDef.Source) (s : Spec) : List GrammarRule :=
  let n := layout l
  l.terms ++ l.typeNames.flatMap (sortCtors n) ++ l.terms.flatMap (frames n s)

def fixedKeys (sort : String) : List (Tag × String) :=
  [(.eval,sort),(.apply,sort),(.reduce,sort),(.done,sort),(.halt,sort)]

def frameKeys (s : Spec) (g : GrammarRule) : List (Tag × String) :=
  (List.range (s.order g.label).length).map (fun i => (Tag.frame,staged g.label i))

def grammarKeys (l : LanguageDef.Source) (s : Spec) :=
  l.typeNames.flatMap fixedKeys ++ l.terms.flatMap (frameKeys s)

private theorem before (l : LanguageDef.Source) {x : String} (old : x ∈ l.terms.map GrammarRule.label ∨ x ∈ l.typeNames) (tail : String) :
    x ≠ (layout l).stem ++ tail := by
  apply layout_stem_fresh
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_append.mpr old.symm

private theorem fixed_in {k : Tag × String} {t : String} (member : k ∈ fixedKeys t) : k.2 = t ∧ k.1 ≠ .frame := by
  simp only [fixedKeys,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,fun e => nomatch e⟩

private theorem frame_in {k : Tag × String} {g : GrammarRule} {s : Spec} (member : k ∈ frameKeys s g) :
    ∃ i, k = (.frame,staged g.label i) := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member; exact ⟨i,rfl⟩

theorem grammarKeys_nodup (l : LanguageDef.Source) (s : Spec) (valid : l.validate = []) : (grammarKeys l s).Nodup := by
  have tnames := LanguageDef.Source.typeNames_nodup_of_validate_eq_nil l valid
  have fixed : (l.typeNames.flatMap fixedKeys).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun sort _ => by simp [fixedKeys],?_⟩
    apply tnames.imp
    intro x y diff; apply List.disjoint_left.mpr
    intro k first second; exact diff ((fixed_in first).1.symm.trans (fixed_in second).1)
  have fkeys : (l.terms.flatMap (frameKeys s)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro g _
      apply (List.nodup_range).map
      intro i j eq
      exact (staged_inj (congrArg Prod.snd eq)).2
    · have heads : List.Pairwise (fun a b : GrammarRule => a.label ≠ b.label) l.terms :=
        List.pairwise_map.mp (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil l valid)
      apply heads.imp
      intro a b diff; apply List.disjoint_left.mpr; intro key first second
      obtain ⟨i,rfl⟩ := frame_in first
      obtain ⟨j,eq⟩ := frame_in second
      exact diff (staged_inj (congrArg Prod.snd eq)).1
  refine List.nodup_append.mpr ⟨fixed,fkeys,?_⟩
  rintro a first b second rfl
  obtain ⟨ty,_,one⟩ := List.mem_flatMap.mp first
  obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp second
  obtain ⟨i,rfl⟩ := frame_in ins
  exact (fixed_in one).2 rfl

def renderKey (n : Layout) (k : Tag × String) := name n k.1 k.2

private theorem fixed_names (n : Layout) (ty : String) :
    (sortCtors n ty).map GrammarRule.label = (fixedKeys ty).map (renderKey n) := by
  simp [sortCtors,fixedKeys,renderKey,name,Tag.text,constructorRow,Layout.eval,Layout.ret,Layout.reduce,Layout.done_,Layout.halt,String.append_assoc]

private theorem frame_names (n : Layout) (s : Spec) (g : GrammarRule) :
    (frames n s g).map GrammarRule.label = (frameKeys s g).map (renderKey n) := by
  let f := fun j => n.frame g.label j
  change (((slots s g).zipIdx.map (fun (p,i) => frameCtor n g p i)).map GrammarRule.label) = _
  rw [List.map_map]
  change ((slots s g).zipIdx.map (fun x => f x.2)) = _
  rw [map_stages]
  simp [slots,frameKeys,renderKey,f,name,Layout.frame,Tag.text,staged,List.map_map,Function.comp_def,String.append_assoc]

theorem term_names (l : LanguageDef.Source) (s : Spec) :
    (allTerms l s).map GrammarRule.label = l.terms.map GrammarRule.label ++ (grammarKeys l s).map (renderKey (layout l)) := by
  simp [allTerms,grammarKeys,List.map_flatMap,fixed_names,frame_names,List.append_assoc]

theorem distinct_term_headers (l : LanguageDef.Source) (s : Spec) (valid : l.validate = []) :
    ((allTerms l s).map GrammarRule.label).Nodup := by
  rw [term_names]
  refine List.nodup_append.mpr ⟨LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil l valid,?_,?_⟩
  · apply (grammarKeys_nodup l s valid).map
    rintro ⟨k,x⟩ ⟨j,y⟩ eq
    exact Prod.ext (name_inj eq).1 (name_inj eq).2
  · rintro a old b added rfl
    obtain ⟨key,_,eq⟩ := List.mem_map.mp added
    exact before l (.inl old) _ (by simpa only [renderKey,name,String.append_assoc] using eq.symm)

theorem distinct_type_headers (l : LanguageDef.Source) (valid : l.validate = []) : ((allTypes l).map TypeDecl.name).Nodup := by
  let n := layout l
  have sources := LanguageDef.Source.typeNames_nodup_of_validate_eq_nil l valid
  have konts : (l.typeNames.map n.kont).Nodup :=
    sources.map (fun _ _ h => (String.append_right_inj _).mp h)
  have state : n.state ∉ l.typeNames.map n.kont := by
    intro member; obtain ⟨t,_,eq⟩ := List.mem_map.mp member
    have stripped : "Kont_" ++ t = "State" := (String.append_right_inj n.stem).mp (by simpa only [Layout.kont,Layout.state,String.append_assoc] using eq)
    have impossible := congrArg (fun s : String => s.toList.head?) stripped
    simp at impossible
  have target : (n.state :: l.typeNames.map n.kont).Nodup := List.nodup_cons.mpr ⟨state,konts⟩
  have h : (allTypes l).map TypeDecl.name = l.typeNames ++ n.state :: l.typeNames.map n.kont := by
    simp [allTypes,LanguageDef.Source.typeNames,n,TypeDecl.plain,List.map_map,Function.comp_def]
  rw [h]; refine List.nodup_append.mpr ⟨sources,target,?_⟩
  rintro x orig y added rfl
  rcases List.mem_cons.mp added with eq | more
  · exact before l (.inr orig) "State" eq
  · obtain ⟨t,_,eq⟩ := List.mem_map.mp more
    exact before l (.inr orig) ("Kont_" ++ t) (by simpa only [Layout.kont,n,String.append_assoc] using eq.symm)

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.DeclarationKeys
