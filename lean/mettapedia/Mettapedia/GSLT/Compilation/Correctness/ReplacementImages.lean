module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementCongruence
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementFirings
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementSlices

/-!
# An interpretation from the actual replacement of a source signature

The receiver's declarations and their order are read from the result.
No map of witnesses or of conditional equations is supplied to the
construction. Every occurrence has a selected index in the target.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)


open LanguageDef.ModuleSource.ReplacementTransport (Signature TermLabelsCoherent raw_term_member)

def admitted (l : Syntax.LanguageDef.Source) := l.rewrites.all accepts && l.equations.all Program.eligible

theorem equation_member {name : String} {l : Value} {e : Equation} :
    e ∈ (flattenRaw name l).equations ↔ ∃ i ∈ l.entries, i.body = .equation e := by
  simp only [flattenRaw,List.mem_filterMap]
  constructor
  · rintro ⟨i,inside,seen⟩
    refine ⟨i,inside,?_⟩
    cases row : i.body <;> rw [row] at seen <;> first | contradiction | cases seen; rfl
  · rintro ⟨i,inside,seen⟩
    exact ⟨i,inside,by rw [seen]⟩

namespace Image

variable {v w : Value} {old new : GrammarRule} (r : Image old new)
    (l k : String) (coherent : TermLabelsCoherent v)
    (valid : LanguageDef.ModuleAlgebra.Valid v.entries.toFinset)
    (signature : Signature (flattenRaw l v) (flattenRaw k w) old new)
    (accepted : recheck (v.entries.map r.entry) = .ok w.entries)

include coherent valid signature

include accepted in
theorem unused : Unused old new (flattenRaw l v) := by
  intro g inside labelEq
  by_contra clash
  obtain ⟨i,hi,oldAt⟩ := (raw_term_member ..).mp signature.selected
  obtain ⟨j,hj,atG⟩ := (raw_term_member ..).mp inside
  have source := coherent _ hi _ oldAt
  have target := coherent _ hj _ atG
  have other : j.label ≠ (.term,old.label) := by
    rw [target,labelEq]
    exact fun eq => clash (Prod.mk.inj eq).2.symm
  have tag : (r.entry i).label = (r.entry j).label := by
    simp only [entry,source,other,ite_true,ite_false]
    rw [target,labelEq]
  have result := (r.accepted_value coherent accepted).2 (r.entry i)
    (List.mem_toFinset.mpr (retained accepted (List.mem_map_of_mem hi))) (r.entry j)
    (List.mem_toFinset.mpr (retained accepted (List.mem_map_of_mem hj))) (.inr tag)
  have origins := congrArg (fun p : Item => p.origin) result
  simp only [entry,source,other,ite_true,ite_false] at origins
  obtain rfl := valid i (List.mem_toFinset.mpr hi) j (List.mem_toFinset.mpr hj) (.inl origins)
  exact other source

include accepted in
theorem law_at (e : Equation) (here : e ∈ (flattenRaw l v).equations) :
    Program.equation r e ∈ (flattenRaw k w).equations := by
  obtain ⟨i,inside,body⟩ := equation_member.mp here
  obtain ⟨p,hp,termAt⟩ := (raw_term_member _ _ _).mp signature.selected
  have other : i.label ≠ (.term,old.label) := by
    intro same
    have eq := valid i (List.mem_toFinset.mpr inside) p (List.mem_toFinset.mpr hp)
      (.inr (same.trans (coherent _ hp _ termAt).symm))
    subst p
    rw [body] at termAt
    contradiction
  apply equation_member.mpr
  refine ⟨r.entry i,retained accepted (List.mem_map_of_mem inside),?_⟩
  simp [entry,other,body,declaration,Program.equation]

omit valid coherent in
theorem same {row : Replacement} (name : old.label = row.old)
    (ok : elaborateReplacement v row = .ok w) (selected : row.rule = new) : SameAlgebra old new := by
  obtain ⟨item,p,_,_,found,body,label,faithful,_,_,_,_,_⟩ :=
    InterpretationAgreement.elaborateReplacement_meets_spec v row ok
  have member := List.mem_of_find?_eq_some found
  obtain rfl := signature.unique p ((raw_term_member ..).mpr ⟨item,member,body⟩)
    (label.trans name.symm)
  subst new
  exact fun kind left right => checkFaithful_algebra kind left right faithful

def program (named : namedArguments? old new) (checked : (flattenRaw l v).rewrites.all accepts)
    (coherent : TermLabelsCoherent v)
    (valid : LanguageDef.ModuleAlgebra.Valid v.entries.toFinset)
    (signature : Signature (flattenRaw l v) (flattenRaw k w) old new)
    (accepted : recheck (v.entries.map r.entry) = .ok w.entries) :
    Program r (flattenRaw l v) (flattenRaw k w) where
  named := named
  checked := checked
  index i := ((r.routes (flattenRaw l v) (flattenRaw k w))[i]?).getD 0
  lookup i q h := by
    have arrived := r.member_at l k coherent valid signature accepted q (List.mem_of_getElem? h)
    have lt := List.idxOf_lt_length_of_mem arrived
    refine ⟨q.typeContext,DeclarationOrder.self _,?_⟩
    rw [routes,List.getElem?_map,h,Option.map_some,Option.getD_some,
      List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
    rfl

end Image

theorem interpreted {v w : Value} {row : Replacement} (ok : elaborateReplacement v row = .ok w)
    (coherent : TermLabelsCoherent v)
    (valid : LanguageDef.ModuleAlgebra.Valid v.entries.toFinset) (l k : String)
    (source : admitted (flattenRaw l v)) :
    ∃ (old : GrammarRule) (image : Image old row.rule), old.label = row.old ∧
      interpret v row = some (w,image.operation w) ∧
      (namedArguments? old row.rule →
        ∃ g : Program image (flattenRaw l v) (flattenRaw k w),
          (∀ i, g.index i = ((image.routes (flattenRaw l v) (flattenRaw k w))[i]?).getD 0) ∧
          Image.Unused old row.rule (flattenRaw l v) ∧
          Program.Laws image (flattenRaw l v) (flattenRaw k w)) := by
  obtain ⟨p,op,name,parsed,signature⟩ := issued ok coherent valid l k
  obtain ⟨items,_⟩ := op.compatible ok valid name signature
  obtain ⟨rules,equations⟩ := Bool.and_eq_true_iff.mp source
  refine ⟨p,op,name,parsed,fun named =>
    ⟨op.program l k named rules coherent valid signature items,fun _ => rfl,
      op.unused l k coherent valid signature items,signature,
      Image.same l k signature name ok rfl,equations,?_⟩⟩
  exact fun e present => ⟨e.typeContext,DeclarationOrder.self _,
    op.law_at l k coherent valid signature items e present⟩

#print axioms interpreted

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
