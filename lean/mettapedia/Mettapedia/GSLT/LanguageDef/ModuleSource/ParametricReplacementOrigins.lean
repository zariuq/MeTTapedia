module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclarationAgreement
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricBodies
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRelations

/-!
# Constructor and rule identities after an applied replacement

A replacement updates inherited slots in the scope selected by the
application graph. No new application owns those declarations. The
nominal rule keys are unchanged, so an already distinct list remains
distinct when the extension is admitted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricReplacements

open ParametricDecode (Rule Hypothesis)
open ParametricDeclarations (Written)
open ParametricJoins (issue assign ruleLabel RuleEntry)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open InterpretationAgreement (specPattern)

variable {s : ParametricJoins.Scope} {row : Replacement} (p : Checked s.spelling row)
  (i : Nat)

theorem constructor_origin {j : Nat} {u}
    (used : s.constructors[j]? = some u) :
    (issue i false s p.result).constructors[j]? =
      some ⟨u.origin,(p.operation u.body).body.label,p.operation u.body⟩ := by
  simp [issue,assign,Checked.result,ParametricJoins.Scope.spelling,List.getElem?_mapIdx,used]

theorem rule_origin {j : Nat} {u}
    (used : s.rules[j]? = some u) :
    (issue i false s p.result).rules[j]? =
      some ⟨u.origin,u.origin,transport p.plan u.body⟩ := by
  simp [issue,assign,Checked.result,ParametricJoins.Scope.spelling,List.getElem?_mapIdx,used]

theorem keys :
    (issue i false s p.result).rules.map ruleLabel = s.rules.map ruleLabel := by
  ext j
  rw [List.getElem?_map,List.getElem?_map]
  cases used : s.rules[j]? with
  | none => simp [issue,assign,Checked.result,ParametricJoins.Scope.spelling,List.getElem?_mapIdx,used]
  | some u =>
    rw [rule_origin p i used]
    cases e : u.body.body.goal <;> simp [ruleLabel,transport,rule,e,conclusion]

private theorem separated (t : ParametricJoins.Scope)
    (unique : (t.rules.map ruleLabel).Nodup) : ParametricJoins.identify t = .ok t := by
  have agree : ParametricJoins.Agrees t := by
    intro x hx y hy same
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hx
    obtain ⟨b,rfl⟩ := List.mem_iff_get.mp hy
    have eq := unique.injective_get
      (a₁ := ⟨a.val,by simp⟩) (a₂ := ⟨b.val,by simp⟩)
      (by simpa using same)
    have vals := congrArg Fin.val eq
    rw [show a = b from Fin.ext vals]
  rw [ParametricJoins.identify,ite_eq_left agree,ParametricJoins.distinct]
  have ok : ∀ z ∈ t.rules.zipIdx,
      ((t.rules.map ruleLabel).idxOf (ruleLabel z.1) == z.2) = true := by
    rintro ⟨x,n⟩ mem
    obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp mem)
    have h' : n < (t.rules.map ruleLabel).length := by simpa
    simpa using unique.idxOf_getElem n h'
  simp only [List.filter_eq_self.mpr ok,List.zipIdx_map_fst]

/-- At the actual application boundary, the owner in each inherited
column is the owner from the argument theory. -/
theorem received
    (prepared : prepare s.spelling row = .ok p) (unique : (s.rules.map ruleLabel).Nodup) :
    ParametricAssembly.receive i s (.own [.replace row]) = .ok (issue i false s p.result) := by
  have same := separated (issue i false s p.result) (by rwa [keys])
  simp [ParametricAssembly.receive,ParametricAssembly.grow,apply,prepared,Except.map,
    bind,Except.bind]
  exact same

theorem requires_scope (lib : ParametricBodies.Imports)
    (before after : List ParametricDeclarations.Batch) :
    ParametricBodies.layer? lib (.own (before ++ .replace row :: after)) = none := by
  simp [ParametricBodies.layer?,ParametricBodies.localBodies,List.all_append]

/-- The selected graph and the checked lexical actions determine the
same provider signatures for both readers. -/
theorem readers {tree : Atom} {target : ParametricAssembly.Entry ParametricDeclarations.Batch}
    (same : ParametricAssembly.spellTree tree = .ok target)
    (lib : List (String × ParametricAssembly.Dependency)) :
    (ParametricAssembly.read lib tree >>= fun offered => ParametricRelations.supply offered.declarations) =
    (ParametricDeclarations.read (ParametricAssembly.sources lib) target >>=
      fun offered => ParametricRelations.supply offered.declarations) := by
  rw [ParametricAssembly.readers same]

#print axioms constructor_origin
#print axioms rule_origin
#print axioms received
#print axioms readers

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricReplacements
