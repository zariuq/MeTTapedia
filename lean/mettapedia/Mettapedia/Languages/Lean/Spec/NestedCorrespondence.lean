module

public import Mettapedia.Languages.Lean.Spec.NestedSource
public import Mettapedia.Languages.Lean.Spec.NestedPreservation
public import Mettapedia.Languages.Lean.Spec.NestedObstruction

/-!
# Source-level correspondence for nested declarations

The public constants are the submitted families and constructors plus
one restored recursor per generated family. The equations are precisely
the restored computation rules. Each is typed before installation and
can be used in conversion after installation. Reserved temporary names
are never published.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Block

/-- The expected public telescope of constants, computed directly from
the source declarations and the ordinary mutual recursors. -/
def interface (src : InductDecl) (p : Expansion) : List (Name × Nat × Expr) :=
  src.typeConstants ++ src.ctorConstants ++ (List.range p.auxiliary.ntypes).map fun j =>
    (p.recursorName j,p.auxiliary.recUvars,restoreForall p (p.auxiliary.recType j))

namespace Checked

variable {E : Env} {eqs : Equation → Prop} {ext : Bool} {pg : ProjGuardPolicy}
  {fuel : Nat} {src : InductDecl} {p : Expansion} (h : Checked ext pg E eqs fuel src p)
include h

theorem correspondence :
    (restore p).typeConstants ++ (restore p).ctorConstants ++ (restore p).recConstants =
      interface src p ∧
    blockEqns (restore p) false = p.auxiliary.iotaRules.map (restoreEquation p) := by
  constructor
  · rw [interface,h.signature,InductDecl.recConstants,ntypes,h.layout.recUvars]
    apply congrArg ((src.typeConstants ++ src.ctorConstants) ++ ·)
    apply List.map_congr_left
    intro j hj
    rw [recursor,h.layout.recType (List.mem_range.mp hj)]
  · have recursive : recursiveB (restore p) := by rw [recursive_restore]; exact h.recursive
    rw [blockEqns_false,no_eta recursive,List.append_nil,h.layout.iotaRules h.mutualWF]

/-- Every expected public constant has its submitted or restored type,
both in storage and in the typing judgment. -/
theorem declaration {c : Name × Nat × Expr} (member : c ∈ interface src p) :
    (∃ ci, (published E (restore p)).lookup c.1 = some ci ∧ constAllowed .safe ci ∧
      ci.uvars = c.2.1 ∧ ci.type = c.2.2) ∧
    (typedJ ext pg (published E (restore p)) eqs .safe).IsType c.2.1 [] c.2.2 ∧
    ∀ {U : Nat} {ls : List VLevel}, (∀ l ∈ ls, l.WF U) → ls.length = c.2.1 →
      ∀ Γ, TypedHasType ext pg (published E (restore p)) (equations eqs (restore p))
        U .safe Γ (.const c.1 ls) (c.2.2.instL ls) := by
  rw [← h.correspondence.1] at member
  obtain ⟨ci,hi,name,arity,type⟩ := blockInfos_cover _ false c member
  refine ⟨(h.names.installed eqs).1 c member,?_,?_⟩
  · rw [← arity,← type]
    exact (h.output.records ci hi).2
  · intro U ls levels count Γ
    rw [← name,← type]
    exact h.constant levels Γ hi (count.trans arity.symm)

/-- Every ordinary computation rule yields a typed public rule, usable
at arbitrary universe instances and under arbitrary local binders. -/
theorem computation {df : Equation} (member : df ∈ p.auxiliary.iotaRules) :
    Rule (typedJ ext pg (published E (restore p)) eqs .safe) (restoreEquation p df) ∧
    ∀ {U : Nat} {ls : List VLevel}, (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
      ∀ Γ, TypedDefEq ext pg (published E (restore p)) (equations eqs (restore p)) U .safe Γ
        ((restoreLambda p df.lhs).instL ls) ((restoreLambda p df.rhs).instL ls)
        ((restoreForall p df.type).instL ls) := by
  have installed : restoreEquation p df ∈ blockEqns (restore p) false := by
    rw [h.correspondence.2]
    exact List.mem_map_of_mem member
  exact ⟨h.output.rules _ installed,fun levels count Γ =>
    h.equation levels Γ installed count⟩

private theorem type_name_clean {j : Nat} (original : j < p.originals) :
    reservedName (p.auxiliary.typeName j) = false := by
  have idx : j < src.ntypes := by rwa [← show p.originals = src.ntypes from h.shape.originals]
  obtain ⟨_, _, hg⟩ := h.generated
  obtain ⟨_,_,tr⟩ := expand_trace hg
  rw [InductDecl.typeName,← List.getElem?_map,tr.names,
    List.getElem?_append_left (by rw [List.length_map]; exact idx),
    List.getElem?_map,List.getElem?_eq_getElem idx]
  exact (tr.source.2.2.1 _ (List.getElem_mem _)).1

private theorem recursor_clean (j : Nat) : reservedName (p.recursorName j) = false := by
  rw [Expansion.recursorName]
  split
  · next original =>
    rw [recName,reservedName,h.type_name_clean original]
    rw [Bool.or_false,Bool.eq_false_iff]
    intro same
    have eq := nameEqB_iff.mp same
    exact (by decide : "rec" ≠ "_nested") (Lean.Name.str.inj eq).2
  · have first : 0 < p.originals := by rw [← originals]; exact h.layout.original_positive
    have ne : s!"rec_{j - p.originals + 1}" ≠ "_nested" := by
      intro eq
      have := congrArg (fun s : String => s.toList.head?) eq
      rw [show toString "rec_" = "rec_" from rfl] at this
      simp at this
    rw [reservedName,h.type_name_clean first]
    rw [Bool.or_false,Bool.eq_false_iff]
    intro same
    have eq := nameEqB_iff.mp same
    exact ne (Lean.Name.str.inj eq).2

theorem public_name {ci : ConstInfo} (member : ci ∈ blockInfos (restore p) false) :
    reservedName ci.name = false := by
  have key := blockInfos_consts _ false ci member
  rw [h.correspondence.1] at key
  simp only [interface,InductDecl.typeConstants,InductDecl.ctorConstants,
    List.mem_append,List.mem_map] at key
  rcases key with (⟨t,ht,eq⟩|⟨⟨i,c⟩,hc,eq⟩)|⟨i,_,eq⟩
  · rw [← (Prod.mk.inj eq).1]
    exact (h.shape.source.2.2.1 _ (List.mem_of_mem_take ht)).1
  · rw [← (Prod.mk.inj eq).1]
    exact (h.shape.source.2.2.2 _ (List.mem_filter.mp hc).1).2.1
  · rw [← (Prod.mk.inj eq).1]
    exact h.recursor_clean _

/-- Installing this declaration leaves the entire reserved namespace
unchanged, even if the base already used some of its names. -/
theorem reserved_lookup {n : Name} (privateName : reservedName n = true) :
    (published E (restore p)).lookup n = E.lookup n := by
  rw [published_eq]
  apply Env.lookup_foldl_extend_of_not_mem
  intro member
  obtain ⟨ci,hi,rfl⟩ := List.mem_map.mp member
  exact Bool.false_ne_true ((h.public_name hi).symm.trans privateName)

/-- A reserved name of the temporary block has no public record. -/
theorem hidden {ci : ConstInfo} (member : ci ∈ blockInfos p.auxiliary false)
    (privateName : reservedName ci.name = true) :
    (published E (restore p)).lookup ci.name = none := by
  rw [h.reserved_lookup privateName,h.temporary.unused _ member]

end Checked

#print axioms Checked.correspondence
#print axioms Checked.declaration
#print axioms Checked.computation
#print axioms Checked.hidden

end Mettapedia.Languages.Lean.Spec.Nested
