module

public import Mettapedia.GSLT.Compilation.Correctness.CoherentReplacementReading

/-!
# Readback for installed replacement maps

The receiving program can add constructors. In that case the arity
table of the replacement alone need not describe the whole receiver.
First perform the replacement, then include its result in the receiving
grammar using the receiver's own arity table. The independently defined
typed readback is common to the two comparisons.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.Replacement.Installed

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding (Term DerivedSigMor mapSorts_comp)
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open Mettapedia.GSLT.Control.OperatorTemplates (term)
open CompilationMorphisms (RealizesPattern)
open ReplacementInterpretations (ReplacementMap Carries Link)
open AuthoredStages (Stage)
open AuthoredStages.Structural (Event)
open AuthoredStages.Structural.Table (unrestricted)

variable {A B : Stage} (m : ReplacementMap A B)

theorem selected (i : Fin A.definition.terms.length) :
    (A.definition.terms.get i).label = m.old.label → A.definition.terms.get i = m.old :=
  m.checked.laws.signature.unique _ (List.get_mem _ i)

theorem present : (m.old.label, m.old.params.length) ∈ declaredArities A.definition.terms :=
  List.mem_map.mpr ⟨_,m.checked.laws.signature.selected,rfl⟩

theorem fresh (x : GrammarRule) (hx : x ∈ A.definition.terms) (same : x.label = m.new.label) :
    x.label = m.old.label :=
  same.trans (m.checked.free _ hx same).symm

theorem included : replaceRules A.definition.terms m.old m.new ⊆ B.definition.terms := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  simp only [beq_iff_eq]
  split
  · exact m.checked.laws.signature.replaced
  · exact m.checked.laws.signature.retained x hx (by assumption)

include m in
/-- Every unselected constructor retains its label and number of fields.
All selected constructors are the very declaration supplied by the map. -/
theorem source (table : consistent B.definition.terms) : consistent A.definition.terms := by
  simp only [consistent, List.all_eq_true, decide_eq_true_eq] at table ⊢
  intro x hx y hy same
  by_cases hit : y.label = m.old.label
  · rw [m.checked.laws.signature.unique x hx (same.trans hit),
      m.checked.laws.signature.unique y hy hit]
  · exact table (renameUnitInAlgebra m.old.label m.new.label x)
      (m.checked.laws.signature.retained x hx (fun h => hit (same.symm.trans h)))
      (renameUnitInAlgebra m.old.label m.new.label y) (m.checked.laws.signature.retained y hy hit) same

abbrev edit := SourceInterpretation.ofReplacement A.definition.terms m.old m.new m.image
  (selected m) (present m) (fresh m)

abbrev extend := (Layout.inclusion (included m)).toDerived

def typed : DerivedSigMor (typedSignature A.definition.terms) (typedSignature B.definition.terms) :=
  (edit m).typed.comp (extend m)

private theorem compare {r : List GrammarRule} {v : String → ValueSort} {Γ Δ : List ValueSort}
    {s : ValueSort} {x : Term (Scoped r v) Γ s} {y : Term (Scoped r v) Δ s}
    (ctx : Γ = Δ) (eq : HEq x y) : pattern x = pattern y := by
  subst Δ
  rw [eq_of_heq eq]

variable (table : consistent B.definition.terms)
  {v : String → ValueSort} {Γ Δ : List ValueSort} {s z : ValueSort}
  {x : Term (Scoped A.definition.terms v) Γ s}
  {y : Term (Scoped A.definition.terms v) Δ z}

include table

theorem atTerm (x : Term (Scoped A.definition.terms v) Γ s) :
    pattern (v := v) (act (typed m) x) = term m.image.action (pattern x) ∧
      (edit m).applyPattern (pattern x) = .ok (pattern (v := v) (act (typed m) x)) := by
  have target := consistent_iff.mp table
  have intermediate : Declares (replaceRules A.definition.terms m.old m.new)
      (declaredArities B.definition.terms) := fun _ hx => target _ (included m hx)
  have reindex := (Layout.reindex (included m) intermediate target).readback
    (RealizesPattern.ident _) (v := v) (act (edit m).typed x)
  have same : pattern (v := v) (act (typed m) x) = pattern (v := v) (act (edit m).typed x) :=
    (compare (mapSorts_comp (edit m).typed.sortMap (extend m).sortMap Γ)
      (act_comp (edit m).typed (extend m) x)).symm.trans reindex
  rw [same]
  exact readback m.image (selected m) (present m) (fresh m) (source m table) x

theorem emitted (cuts : m.rawFrames) (e : Firing (unrestricted A))
    (first : e.val.start = pattern x) (last : e.val.finish = pattern y) :
    ∃ out, m.link.send e.val = some out ∧ Event.program (unrestricted B) out ∧
      Carries m.image.action m.checked.rules.index e.val.focus.proof out.focus.proof ∧
      out.start = pattern (v := v) (act (typed m) x) ∧
      out.finish = pattern (v := v) (act (typed m) y) := by
  obtain ⟨out,found,ok,proof,left,right⟩ := m.link.computed (m.raw cuts) e.property
  rw [first] at left
  rw [last] at right
  exact ⟨out,found,ok,proof,left.trans (atTerm m table x).1.symm,
    right.trans (atTerm m table y).1.symm⟩

/-- The typed observation also covers changes to the name of a collection
unit, using the checked slice action at the chosen typed redex. -/
theorem typed_event {e : Event}
    (ok : Link.event (unrestricted A) (Link.TypedAt (unrestricted A)) e)
    (first : e.start = pattern x) (last : e.finish = pattern y) :
    ∃ out, m.link.send e = some out ∧
      Link.event (unrestricted B) (Link.TypedAt (unrestricted B)) out ∧
      Carries m.image.action m.checked.rules.index e.focus.proof out.focus.proof ∧
      out.start = pattern (v := v) (act (typed m) x) ∧
      out.finish = pattern (v := v) (act (typed m) y) := by
  obtain ⟨out,found,checked,proof⟩ := m.typed ok
  obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨_,found,checked,proof,?_,?_⟩
  · change term m.image.action e.start = _
    rw [first, (atTerm m table x).1]
  · change term m.image.action e.finish = _
    rw [last, (atTerm m table y).1]

#print axioms atTerm
#print axioms emitted
#print axioms typed_event

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.Replacement.Installed
