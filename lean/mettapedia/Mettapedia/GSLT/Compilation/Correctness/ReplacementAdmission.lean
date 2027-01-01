module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementEvents
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapReader

/-!
# Reading a permutation from two checked presentations

Inspection uses the installed declarations of both programs. An
admission supplies the actual action, a list of target rule indices,
the transport of the least equation theory and the frame data for
open typed observations. Distinct rule occurrences retain distinct
indices. Additional declarations are allowed in the receiver.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)


open AuthoredStages (Stage)
open AuthoredStages.Structural.Table (unrestricted)
open LanguageDef.ModuleSource.ReplacementTransport (Signature)
open Control.OperatorTemplates (Slices)

namespace Image

variable {old new : GrammarRule} (r : Image old new) {l k : Syntax.LanguageDef.Source}

def entryTest (old new : GrammarRule) (l k : Syntax.LanguageDef.Source) : Bool :=
  l.terms.contains old && k.terms.contains (renameUnitReferences old.label new.label new) &&
  l.terms.all fun g =>
    (if g.label = old.label then g == old
     else k.terms.contains (renameUnitReferences old.label new.label g)) &&
    decide (g.label = new.label → old.label = new.label)

theorem entry_iff :
    entryTest old new l k ↔ Signature l k old new ∧ Unused old new l := by
  simp only [entryTest,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨source,target⟩,ok⟩
    refine ⟨⟨source,?_,target,?_⟩,fun g present => (ok g present).2⟩
    · intro g present eq
      simpa only [ite_eq_left eq,beq_iff_eq] using (ok g present).1
    · intro g present different
      simpa only [ite_eq_right different,List.contains_iff_mem] using (ok g present).1
  · rintro ⟨decl,free⟩
    refine ⟨⟨decl.selected,decl.replaced⟩,fun g present => ⟨?_,free g present⟩⟩
    split
    · exact beq_iff_eq.mpr (decl.unique g present (by assumption))
    · exact List.contains_iff_mem.mpr (decl.retained g present (by assumption))

def destinations (l k : Syntax.LanguageDef.Source) : List Nat :=
  l.rewrites.map (fun q => k.rewrites.findIdx (DeclarationOrder.matchesRule (r.clause q)))

def verify (l k : Syntax.LanguageDef.Source) : Bool :=
  namedArguments? old new && admitted l && entryTest old new l k &&
  decide ((renameUnitReferences old.label new.label new).algebra? =
    (renameUnitReferences old.label new.label old).algebra?) &&
  l.equations.all (fun e => k.equations.any (DeclarationOrder.matchesLaw (Program.equation r e))) &&
  l.rewrites.all (fun q => k.rewrites.any (DeclarationOrder.matchesRule (r.clause q))) &&
  decide (r.destinations l k).Nodup && cuts old new l k

def pos (l k : Syntax.LanguageDef.Source) (i : Nat) := ((r.destinations l k)[i]?).getD 0

structure Checked (r : Image old new) (l k : Syntax.LanguageDef.Source) where
  rules : Program r l k
  whereAt : rules.index = r.pos l k
  laws : Program.Laws r l k
  free : Unused old new l
  unique : (r.destinations l k).Nodup
  groups : cuts old new l k

def verified (ok : r.verify l k) : Checked r l k := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,entry_iff,admitted] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨named,rules,laws⟩,signature,free⟩,algebra⟩,equations⟩,terms⟩,distinct⟩,groups⟩ := ok
  refine ⟨⟨named,rules,r.pos l k,?_⟩,rfl,
    ⟨signature,fun _ _ _ => algebra,laws,?_⟩,free,distinct,groups⟩
  · intro i q h
    rw [pos,destinations,List.getElem?_map,h,Option.map_some,Option.getD_some]
    exact DeclarationOrder.position (List.all_eq_true.mp terms q (List.mem_of_getElem? h))
  · exact fun e h => DeclarationOrder.written (List.all_eq_true.mp equations _ h)

def inspect (l k : Syntax.LanguageDef.Source) : Option (Checked r l k) :=
  if ok : r.verify l k then some (r.verified ok) else none

namespace Checked

variable {r} (h : Checked r l k)

include h in
theorem noCollapse {i j : Nat} {a b : RewriteRule} (hit : l.rewrites[i]? = some a)
    (other : l.rewrites[j]? = some b) (same : h.rules.index i = h.rules.index j) : i = j := by
  rw [h.whereAt] at same
  have inside (n : Nat) {q : RewriteRule} (seen : l.rewrites[n]? = some q) :
      n < (r.destinations l k).length := by
    rw [destinations,List.length_map]
    exact (List.getElem?_eq_some_iff.mp seen).choose
  have left := inside _ hit
  have right := inside _ other
  simp only [pos,List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,Option.getD_some] at same
  exact h.unique.getElem_inj_iff.mp same

def link (A B : Stage) (h : Checked r A.definition B.definition) :
    Link r (unrestricted A) (unrestricted B) :=
  ⟨h.rules,h.laws,.empty _ _,id⟩

theorem typed (A B : Stage) (h : Checked r A.definition B.definition)
    {e : AuthoredStages.Structural.Event}
    (ok : Link.event (unrestricted A) (Link.TypedAt (unrestricted A)) e) :
    ∃ d, Carries r.action h.rules.index e.focus.proof d ∧
      Link.event (unrestricted B) (Link.TypedAt (unrestricted B)) (Link.carry r e d) :=
  (h.link A B).typed h.free h.groups rfl rfl ok

end Checked

#print axioms verified
#print axioms Checked.noCollapse
#print axioms Checked.typed

end Image

structure ReplacementMap (A B : Stage) where
  old : GrammarRule
  new : GrammarRule
  image : Image old new
  checked : Image.Checked image A.definition B.definition

/-- The selected syntax is useful independently of which argument
establishes preservation of the corresponding rules. -/
structure Selection where
  old : GrammarRule
  new : GrammarRule
  image : Image old new

/-- Each constructor spelling is encoded once, at the lookup boundary. -/
def selection (A B : Stage) (before after : String) : Option Selection := do
  let old ← A.definition.terms.find? (·.label == Pattern.literalHead before)
  let new ← B.definition.terms.find? (·.label == Pattern.literalHead after)
  return ⟨old,new,← read old new⟩

theorem labels {A B : Stage} {before after : String} {m : Selection}
    (seen : selection A B before after = some m) :
    m.old.label = Pattern.literalHead before ∧ m.new.label = Pattern.literalHead after := by
  obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,last,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have left := List.find?_some first
  have right := List.find?_some last
  exact ⟨beq_iff_eq.mp left,beq_iff_eq.mp right⟩

def select (A B : Stage) (before after : String) : Option (ReplacementMap A B) := do
  let x ← selection A B before after
  return ⟨x.old,x.new,x.image,← x.image.inspect A.definition B.definition⟩

theorem selected {A B : Stage} {before after : String} {m : ReplacementMap A B}
    (seen : select A B before after = some m) :
    m.old.label = Pattern.literalHead before ∧ m.new.label = Pattern.literalHead after := by
  obtain ⟨x,atNames,rest⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact labels atNames

#print axioms labels
#print axioms selected

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
