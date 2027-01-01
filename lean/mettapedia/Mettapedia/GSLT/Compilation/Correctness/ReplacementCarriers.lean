module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementDeclarations

/-!
# The receiving grammar determines the collection representation

A successful replacement rechecks declaration collisions. Each resulting
constructor therefore owns a unique label and the carrier table has its
declared reading at that label. This discharges the representation check
in the typed interpretation on the actual source and receiving signatures.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.ModuleSource LanguageDef.WellSorted
open LanguageDef.ModuleSource.ReplacementTransport (Signature TermLabelsCoherent raw_term_member)
open CoreReduction (bareLabels)
open Control.OperatorTemplates (term)

def Unique (l : Syntax.LanguageDef.Source) := ∀ p ∈ l.terms, ∀ q ∈ l.terms, p.label = q.label → p = q

variable {l : Syntax.LanguageDef.Source} {g : GrammarRule} (unique : Unique l)

include unique in
theorem carrier_at (mem : g ∈ l.terms) {k} (seen : (bareLabels l).lookup g.label = some k) :
    ∃ name type, g.bareParams = [.simple name (.collection k type)] := by
  obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp seen
  have item : (g.label,k) ∈ bareLabels l := eq ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨op,present,hit⟩ := List.mem_filterMap.mp item
  split at hit
  · rename_i name kind type shape
    obtain ⟨label,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    exact ⟨name,type,unique op present g mem label ▸ shape⟩
  · contradiction

include unique in
theorem no_carrier (mem : g ∈ l.terms) (tagged : ¬ UsesBareCollection g) :
    (bareLabels l).lookup g.label = none := by
  cases h : (bareLabels l).lookup g.label with
  | none => rfl
  | some k =>
    obtain ⟨a,t,shape⟩ := carrier_at unique mem h
    exact (tagged ⟨a,k,t,shape⟩).elim

include unique in
theorem has_carrier (mem : g ∈ l.terms) {a k t}
    (shape : g.bareParams = [.simple a (.collection k t)]) :
    (bareLabels l).lookup g.label = some k := by
  cases found : (bareLabels l).lookup g.label with
  | none =>
    have inside : (g.label,k) ∈ bareLabels l :=
      List.mem_filterMap.mpr ⟨g,mem,by rw [shape]⟩
    have invalid := List.lookup_eq_none_iff.mp found _ inside
    simp at invalid
  | some current =>
    obtain ⟨_,_,other⟩ := carrier_at unique mem found
    rw [shape] at other
    cases other
    rfl

namespace Image

variable {old new : GrammarRule} (r : Image old new)

theorem coherent {value : Value} (h : TermLabelsCoherent value)
    {i : Item} (mem : i ∈ value.entries) (u : GrammarRule)
    (out : (r.entry i).body = .term u) : (r.entry i).label = (.term,u.label) := by
  unfold entry at out ⊢
  split at out <;> rename_i eq
  · cases out
    rw [ite_eq_left eq]
    rfl
  · rw [ite_eq_right eq]
    change r.declaration i.body = .term u at out
    cases site : i.body <;> rw [site,declaration] at out <;> try contradiction
    rename_i op
    cases out
    exact h i mem op site

theorem accepted_value {value result : Value}
    (h : TermLabelsCoherent value)
    (accepted : recheck (value.entries.map r.entry) = .ok result.entries) :
    TermLabelsCoherent result ∧ LanguageDef.ModuleAlgebra.Valid result.entries.toFinset := by
  unfold recheck at accepted
  cases checked : LanguageDef.ModuleAlgebra.orderedCheck? (value.entries.map r.entry) with
  | none => rw [checked] at accepted; contradiction
  | some entries =>
    rw [checked] at accepted
    have eq : entries = result.entries := Except.ok.inj accepted
    subst entries
    have same := LanguageDef.ModuleAlgebra.orderedCheck_toFinset _ _ checked
    have valid := (LanguageDef.ModuleAlgebra.orderedCheck_isSome_iff _).mp
      (Option.isSome_iff_exists.mpr ⟨_,checked⟩)
    have coherent : TermLabelsCoherent result := by
      intro i mem g body
      have prior : i ∈ value.entries.map r.entry :=
        List.mem_toFinset.mp (same ▸ List.mem_toFinset.mpr mem)
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp prior
      exact r.coherent h hj g body
    exact ⟨coherent,by rw [same]; exact valid⟩

theorem unique_after {value result : Value}
    (h : TermLabelsCoherent value)
    (accepted : recheck (value.entries.map r.entry) = .ok result.entries) (target : String) :
    Unique (flattenRaw target result) := by
  obtain ⟨coherent,valid⟩ := r.accepted_value h accepted
  intro p hp q hq label
  obtain ⟨i,hi,first⟩ := (raw_term_member target result p).mp hp
  obtain ⟨j,hj,second⟩ := (raw_term_member target result q).mp hq
  have eq : i.label = j.label := by rw [coherent i hi p first,coherent j hj q second,label]
  have ij := valid i (List.mem_toFinset.mpr hi) j (List.mem_toFinset.mpr hj) (.inr eq)
  subst j
  exact Decl.term.inj (first.symm.trans second)

include r in
theorem determined {source target : Syntax.LanguageDef.Source}
    (signature : Signature source target old new) (distinct : Unique target) :
    checks source target old new := by
  cases named : namedArguments? old new with
  | true => simp [checks,named]
  | false =>
    obtain ⟨a,t,k,shape,_⟩ := r.packed named
    simp only [checks,named,Bool.false_eq_true,↓reduceIte,shape]
    apply (BinaryCollectionLowering.checkRepresentation_iff ..).mpr
    constructor
    · split
      · rename_i bare
        exact has_carrier distinct signature.replaced
          ((GrammarRule.bareParams_cons_iff _ _ _).mpr ⟨bare,shape⟩)
      · rename_i wrapped
        apply no_carrier distinct signature.replaced
        rintro ⟨_,_,_,declared⟩
        exact wrapped ((GrammarRule.bareParams_cons_iff _ _ _).mp declared).1
    · intro p present different ordinary
      exact no_carrier (g := renameUnitReferences old.label new.label p) distinct
        (signature.retained p present different) ordinary

end Image

theorem replacement {value result : Value} {row : Replacement}
    (ok : elaborateReplacement value row = .ok result)
    (coherent : TermLabelsCoherent value)
    (valid : LanguageDef.ModuleAlgebra.Valid value.entries.toFinset) (before after : String) :
    ∃ (old : GrammarRule) (image : Image old row.rule), old.label = row.old ∧
      interpret value row = some (result,image.operation result) ∧
      recheck (value.entries.map image.entry) = .ok result.entries ∧
      value.entries.map (·.body.hasBindings) = (value.entries.map image.entry).map (·.body.hasBindings) ∧
      ∀ {F Γ x a}, HasType (flattenRaw before value) F Γ x a →
        term image.action x = image.sourceTerm x ∧
        HasType (flattenRaw after result) F Γ (image.apply (flattenRaw after result) x) a := by
  obtain ⟨old,i,name,selected,signature⟩ := issued ok coherent valid before after
  obtain ⟨items,bindings⟩ := i.compatible ok valid name signature
  have known := i.determined signature (i.unique_after coherent items after)
  exact ⟨old,i,name,selected,items,bindings,fun use =>
    ⟨i.agrees signature use,i.preserves signature known use⟩⟩

#print axioms Image.unique_after
#print axioms Image.determined
#print axioms replacement

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
