module

public import Mettapedia.Validation.GSLT.OrdinaryRecord

/-!
# Evidence for ordinary signature records

Only an actual declaration can supply a constructor, a binder field
or a judgment mode. Structural collection carriers have no laws from
a similarly typed operation. Congruence checks inspect all sorts below
a binder or a collection argument as well as the result sort.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.OrdinaryRecord

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted (parameterType?)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open AuthoredCompilation (Family)
open ModuleGrammar
open ParametricDecode (heads)
open LbnfDecode (Decode)
open FormationLaws (Program Header)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (AlgebraRule)

variable (a : Family) (hs : List Header)

theorem profile_count : (profiles a hs).length = (written a).length := by
  simp [profiles,(operations a).length_eq]

theorem constructor_position (i : Fin (written a).length) :
    let r := (written a).get i
    ∃ t : Operation a,
      a.source.literals.terms[i.val]? = some (visible (labels a) r) ∧
      a.signature.terms[i.val]? = some (core r) ∧
      a.reading.source.signature.constructors[i.val]? = some t ∧
      CollectionViews.signatureOf (heads a.reading.source.families) (core r) = .ok t ∧
      (profiles a hs)[i.val]? = some (profile hs (labels a) i.val r t) := by
  have inside := i.isLt.trans_eq (operations a).length_eq
  refine ⟨_,?_,?_,List.getElem?_eq_getElem inside,(operations a).get i.isLt inside,?_⟩
  · rw [spelling,List.getElem?_map,List.getElem?_eq_getElem i.isLt]; rfl
  · rw [execution,List.getElem?_map,List.getElem?_eq_getElem i.isLt]; rfl
  · rw [List.getElem?_eq_getElem (i.isLt.trans_eq (profile_count a hs).symm)]
    simp only [profiles,List.getElem_map,List.getElem_zipIdx,List.getElem_zip,Nat.zero_add]
    rfl

theorem marked_iff (name : String) : marked hs name ↔ name ∈ hs.map Header.carrier := by
  simp [marked]

theorem congruence_iff (r : GrammarRule) (p : TermParam) :
    congruence hs r p ↔ CollectionViews.kind r = none ∧ r.category ∉ hs.map Header.carrier ∧
      ∀ x ∈ baseSorts p.typeExpr, x ∉ hs.map Header.carrier := by
  simp only [congruence,guarded,Option.isNone_iff_eq_none,Bool.and_eq_true,
    Bool.not_eq_true',and_assoc]
  simp only [← Bool.not_eq_true,List.any_eq_true,marked_iff,not_exists,not_and]

theorem telescope_iff (r : GrammarRule) :
    form hs r = "telescope" ↔ CollectionViews.kind r = none ∧
      ∃ x ∈ r.category :: r.params.flatMap (fun p => baseSorts p.typeExpr),
        x ∈ hs.map Header.carrier := by
  cases shape : CollectionViews.kind r with
  | none =>
    simp [form,shape,guarded,List.any_eq_true,marked_iff]
    grind
  | some k => simp [form,shape]

private theorem slot_types {H : Sorts} {xs : List (Ty H (Parameter []))} {ts : List TypeExpr}
    (read : ts.mapM (ParametricImports.ordinarySort H) = .ok xs) (start : Nat) :
    (ParametricDecode.judgment.slots start xs).map (fun f => f.body.expr) =
      ts.map SortExpr.ofTypeExpr := by
  have paired := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ read
  apply List.ext_getElem
  · simp [ParametricDecode.judgment.slots,paired.length_eq]
  · intro i left right
    have inSrc : i < ts.length := by simpa using right
    have inDst : i < xs.length := inSrc.trans_eq paired.length_eq
    have found := paired.get inSrc inDst
    simp only [List.get_eq_getElem,ParametricImports.ordinarySort] at found
    split at found
    · have eq := Except.ok.inj found
      simp only [ParametricDecode.judgment.slots,List.getElem_map,List.getElem_mapIdx,← eq]
    · contradiction

/-- All input and output domains keep their order and multiplicity.
The observation distinguishes an ordinary claim from a step or an
equation with the same argument types. -/
theorem judgment_fields {H : Sorts} {d : Judgments.Declaration}
    {s : Scheme H ParametricDecode.Judgment} (read : JudgmentFormation.declaration H d = .ok s) :
    s.body.form.label = d.name ∧ s.body.observation = d.observation ∧
      s.body.form.inputs.map (fun x => x.body.expr) = d.inputs.map SortExpr.ofTypeExpr ∧
      s.body.form.outputs.map (fun x => x.body.expr) = d.outputs.map SortExpr.ofTypeExpr := by
  obtain ⟨_,ins,next⟩ := Proofs.linked read
  obtain ⟨_,outs,out⟩ := Proofs.linked next
  obtain rfl := Except.ok.inj out
  exact ⟨rfl,rfl,slot_types ins _,slot_types outs _⟩

theorem judgment_position {docs : Files Proofs.Authored} {s : Proofs.Assembly}
    (selected : Proofs.Selected docs s)
    (i : Fin (FormationLaws.declarations s).length) :
    ∃ j, s.typed.context.signature.judgments[i.val]? = some j ∧
      JudgmentFormation.declaration (heads s.typed.context.families)
        ((FormationLaws.declarations s).get i) = .ok j ∧
      (modes s)[i.val]? = some (mode i.val j) := by
  have valid := i.isLt.trans_eq (judgment_schemes selected).length_eq
  refine ⟨_,List.getElem?_eq_getElem valid,(judgment_schemes selected).get i.isLt valid,?_⟩
  have inside : i.val < (modes s).length := by simpa [modes] using valid
  rw [List.getElem?_eq_getElem inside]
  simp only [modes,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]

theorem judgments_total {docs : Files Proofs.Authored} {s : Proofs.Assembly}
    (selected : Proofs.Selected docs s) (owner : String) :
    ∃ line, judgments owner s = .ok line := by
  simp [judgments,(judgment_schemes selected).length_eq]
  exact ⟨_,rfl⟩

theorem formation_headers {p : Program} (seen : annotations a (some p) = .ok hs) :
    p.input.proof.entry.language = a.source.language ∧
      hs.map (fun h => (h.carrier,h.declaration.name)) = FormationLaws.annotations p.input.proof ∧
      ∀ h ∈ hs, h.declaration ∈ FormationLaws.declarations p.input.proof ∧ h.valid := by
  rw [annotations] at seen
  split at seen
  · rename_i same
    have read := FormationLaws.headers_read (s := p.input.proof) seen
    exact ⟨(FormationLaws.source_agrees same).2.2.2,read.1,
      fun h mem => ⟨(read.2 h mem).1,(read.2 h mem).2.1⟩⟩
  · contradiction

/-- The selected syntax and the application used by execution agree on
the homogeneous carrier, flattening flag and meaning of each unit. -/
theorem collection_law {owner line : String} {proof : Option Program}
    (emitted : constructors owner a proof = .ok line) {r : GrammarRule}
    (present : r ∈ a.source.literals.terms) {b : CollectionAlgebra} (law : r.algebra? = some b) :
    ∃ k, CollectionViews.kind r = some k ∧ AlgebraRule a.source.literals r k b ∧
      AlgebraRule a.signature {r with collectionRepresentation := .wrapped} k b := by
  obtain ⟨_,_,accepted⟩ := Proofs.linked emitted
  dsimp only at accepted
  split at accepted
  swap
  · contradiction
  rename_i checked
  have allowed := List.all_eq_true.mp checked _ present
  rw [licensed,law,Option.any_eq_true] at allowed
  obtain ⟨k,shape,both⟩ := allowed
  obtain ⟨hom,unit⟩ := Bool.and_eq_true_iff.mp both
  have self := (CollectionSearch.carrier r k).sound 0 hom
  have authored := (CollectionSearch.declaredUnit a.source.literals r b).sound 0 unit
  have grammar : a.signature.terms =
      a.source.literals.terms.map fun d => {d with collectionRepresentation := .wrapped} :=
    a.source.execution a.checked
  refine ⟨k,shape,⟨present,law,self,authored⟩,⟨?_,law,self,?_⟩⟩
  · rw [grammar]
    exact List.mem_map.mpr ⟨r,present,rfl⟩
  · intro name chosen
    obtain ⟨u,mem,label,category,empty⟩ := authored _ chosen
    rw [grammar]
    exact ⟨_,List.mem_map.mpr ⟨u,mem,rfl⟩,label,category,empty⟩

#print axioms constructor_position
#print axioms judgment_position
#print axioms judgment_fields
#print axioms congruence_iff
#print axioms collection_law

end Mettapedia.Validation.GSLT.OrdinaryRecord
