module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyImports
public import Mettapedia.GSLT.Compilation.Correctness.FamilyEnumeration
public import Mettapedia.GSLT.LanguageDef.ModuleSource.SortReadback
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricBodies

/-!
# Composition of declarations in a many-sorted module

A typed module has an ordered family of sorts, operators, judgments
and rules. Quotation preserves the entire declaration at each position,
including all sort arguments, binders and conditional premises.
The same assembly reads local blocks and imported signatures.

A projection to object patterns, where one exists, is then determined
by the actual signatures selected by the importer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition

open Mettapedia.OSLF.MeTTaIL.Syntax (RewriteRule)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Block Scope
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ParametricDecode (Declarations Context Family Rule Judgment heads)
open ParametricDeclarations (Written Block Batch)
open ParametricAssembly (Layer Entry Dependency Contribution assemble provide)
open ParametricJoins (block contents append nil relabel relabelRule rename Scope)
open ParametricImports (link vocabulary labels moveJudgment moveRule)
open SortReadback (quoteScheme bind_ok)
open LbnfDecode (Decode)

variable {H K : Sorts}

abbrev Library := ParametricAssembly.Library

theorem append_assoc (a b c : Block) : append (append a b) c = append a (append b c) := by
  simp [append,List.append_assoc]

@[simp] theorem append_nil (a : Block) : append a nil = a := by
  simp [append,nil]

@[simp] theorem nil_append (a : Block) : append nil a = a := by
  simp [append,nil]

theorem term_weaken (h : Extends H K) (s : Scheme H Constructor) :
    quoteScheme Constructor.map (s.weaken h Constructor.map) = quoteScheme Constructor.map s := by
  simp only [quoteScheme,Scheme.weaken,Constructor.map,List.map_map,Function.comp_def,Field.map_comp]
  rfl

theorem judgment_weaken (h : Extends H K) (s : Scheme H Judgment) :
    quoteScheme moveJudgment (s.weaken h moveJudgment) = quoteScheme moveJudgment s := by
  simp only [quoteScheme,Scheme.weaken,moveJudgment,Relation.map,List.map_map,
    Function.comp_def,Field.map_comp]
  rfl

theorem rule_weaken (h : Extends H K) (s : Scheme H Rule) :
    quoteScheme moveRule (s.weaken h moveRule) = quoteScheme moveRule s := by
  simp only [quoteScheme,Scheme.weaken,FamilyImports.rule_comp]
  rfl

/-- Adding a block keeps inherited declarations before the local ones. -/
theorem one (base : Context) (fs : List Family) (ok : (labels (vocabulary [base] fs)).Nodup)
    (d : Declarations (heads (vocabulary [base] fs))) :
    contents (link [base] fs ok d) = append (contents base) (block fs d) := by
  simp [contents,append,block,link,ParametricImports.combine,ParametricImports.inherited,
    List.attach,ParametricImports.weaken,List.map_map,Function.comp_def,vocabulary]
  exact ⟨fun _ _ => term_weaken _ _,fun _ _ => judgment_weaken _ _,fun _ _ => rule_weaken _ _⟩

theorem two (a b : Context) (ok : (labels (vocabulary [a,b] [])).Nodup) :
    contents (link [a,b] [] ok {}) = append (contents a) (contents b) := by
  simp [contents,append,block,link,ParametricImports.combine,ParametricImports.inherited,
    List.attach,ParametricImports.weaken,List.map_map,Function.comp_def,vocabulary]
  refine ⟨congrArg₂ List.append ?_ ?_,congrArg₂ List.append ?_ ?_,congrArg₂ List.append ?_ ?_⟩
  all_goals
    apply List.map_congr_left
    intro x _
    first | exact term_weaken _ x | exact judgment_weaken _ x | exact rule_weaken _ x

theorem imported {a b out : Context} (read : ParametricAssembly.merge [a,b] [] = .ok out) :
    contents out = append (contents a) (contents b) := by
  obtain ⟨fs,ok,d,types,rows,rfl,_⟩ := (FamilyImports.assembly_iff ..).mp read
  have empty : fs = [] := (Except.ok.inj types).symm
  subst fs
  have noRows : d = {} := (Except.ok.inj rows).symm
  subst d
  exact two _ _ ok

theorem extended {base out : Context} {xs : Block}
    (read : ParametricDeclarations.extend base xs = .ok out) :
    contents out = append (contents base) xs := by
  unfold ParametricDeclarations.extend at read
  dsimp only at read
  split at read
  · rename_i ok
    obtain ⟨cs,hc,h⟩ := bind_ok read
    obtain ⟨js,hj,h⟩ := bind_ok h
    obtain ⟨rs,hr,seen⟩ := bind_ok h
    obtain ⟨rfl,_⟩ := (FamilyImports.valid_names ..).mp seen
    rw [one]
    simp only [block,(SortReadback.terms _).list hc,(SortReadback.judgments _).list hj,
      (SortReadback.rules _).list hr]
  · contradiction

/-- A local contribution from the module grammar is read solely in the
preceding sort signature, without importing operators or rules anew. -/
def slots (base : Block) : List (String × List Nat) :=
  base.constructors.map fun s => (s.body.label,s.body.fields.map (fun p => p.binders.length))

theorem slots_of (c : Context) : slots (contents c) = ParametricAssembly.slots [c] := by
  simp [slots,contents,block,quoteScheme,ParametricAssembly.slots,Constructor.map,
    Field.map,Function.comp_def]

def fromSyntax (base : Block) (bs : List Atom) : Decode Block := do
  let extra ← ParametricDecode.extend [] bs
  let declarations ← ParametricDecode.declarations (heads (base.sorts ++ extra)) bs (slots base)
  return block extra declarations

theorem syntax_read (base out : Context) (bs : List Atom)
    (read : ParametricAssembly.merge [base] bs = .ok out) :
    ∃ b, fromSyntax (contents base) bs = .ok b ∧ contents out = append (contents base) b := by
  obtain ⟨fs,ok,d,types,rows,rfl,_⟩ := (FamilyImports.assembly_iff [base] bs _).mp read
  exact ⟨block fs d,by
    unfold fromSyntax
    rw [types,slots_of]
    have same := congrArg
      (fun H => ParametricDecode.declarations H bs (ParametricAssembly.slots [base]) >>= fun ds => pure (block fs ds))
      (show heads (base.families ++ fs) = heads (vocabulary [base] fs) by simp [vocabulary])
    rw [rows] at same
    exact same,one _ _ _ _⟩

abbrev Sources := List (String × Decode Dependency)

theorem spelling_renamed (old target : String) (c : Context) (ok) :
    contents (ParametricExports.rename c old target ok) = rename old target (contents c) := by
  simp only [contents,block,ParametricExports.rename,ParametricExports.transport,rename,
    List.map_map,Function.comp_def,ParametricDeclarations.Block.mk.injEq,true_and]
  refine ⟨List.map_congr_left (fun s _ => ?_),List.map_congr_left (fun s _ => ?_),
    List.map_congr_left (fun s _ => ?_)⟩
  · simp only [quoteScheme,ParametricExports.move,relabel,Constructor.map,List.map_map,
      Function.comp_def,Field.map_comp]
    rfl
  · simp only [quoteScheme,ParametricExports.move,relabel,moveJudgment,Relation.map,List.map_map,
      Function.comp_def,Field.map_comp]
    rfl
  · simp only [quoteScheme,ParametricExports.move,ParametricExports.rule,relabel,relabelRule,
      moveRule,List.map_map,Function.comp_def,FamilyImports.hypothesis_comp]
    rfl

/-- Recover the complete spelled declaration at each position,
including the actions taken on its route through a diamond. -/
theorem linked {A : Type} {library : Library} {spell : List A → Decode (List Batch)}
    {e : Entry A} {out} (read : ParametricAssembly.assembleWith library spell e = .ok out) :
    out.target = e.target ∧ ∃ bs s, e.inputs.mapM (provide library spell) = .ok bs ∧
      assemble e.checks [] e.links bs = .ok s ∧ contents out.declarations = s.reading := by
  unfold ParametricAssembly.assembleWith at read
  obtain ⟨bs,used,h⟩ := bind_ok read
  obtain ⟨s,hist,h⟩ := bind_ok h
  obtain ⟨c,formed,ok⟩ := bind_ok h
  obtain rfl := Except.ok.inj ok
  have eq := extended formed
  rw [show contents ⟨[],{}⟩ = nil from rfl, nil_append] at eq
  exact ⟨rfl,bs,s,used,hist,eq⟩

/-- The selected grammar tree determines the same ordered spelling.
The parents of a theory are its own argument and base expressions. -/
theorem grammar {library : List (String × Dependency)} {tree out}
    (ok : ParametricAssembly.read library tree = .ok out) :
    ∃ source e bs s, ParametricAssembly.decompose tree = .ok source ∧
      ParametricAssembly.plan source = .ok e ∧ out.target = e.target ∧
      e.inputs.mapM (provide (fun f => (library.lookup f).map Except.ok)
        ParametricAssembly.syntaxBlocks) = .ok bs ∧
      assemble e.checks [] e.links bs = .ok s ∧ contents out.declarations = s.reading := by
  unfold ParametricAssembly.read at ok
  obtain ⟨source,hs,ok⟩ := bind_ok ok
  obtain ⟨e,he,done⟩ := bind_ok ok
  obtain ⟨target,bs,s,layers,joined,eq⟩ := linked done
  exact ⟨source,e,bs,s,hs,he,target,layers,joined,eq⟩

def supplied (library : Sources) :=
  provide (fun file => library.lookup file) (Except.ok : List Batch → Decode (List Batch))

theorem command {library : Sources} {e out}
    (ok : ParametricDeclarations.read library e = .ok out) :
    out.target = e.target ∧ ∃ bs s, e.inputs.mapM (supplied library) = .ok bs ∧
      assemble e.checks [] e.links bs = .ok s ∧ contents out.declarations = s.reading :=
  linked (library := fun f => library.lookup f) (spell := Except.ok) ok

theorem ordered {library : Sources} {e out}
    (ok : ParametricDeclarations.read library e = .ok out) :
    ∃ bs s, e.inputs.mapM (supplied library) = .ok bs ∧
      assemble e.checks [] e.links bs = .ok s ∧ contents out.declarations = s.reading :=
  (command ok).2

theorem position {library : Sources} {e out}
    (ok : ParametricDeclarations.read library e = .ok out)
    (i : FamilyFormation.Position out.declarations.signature) :
    ∃ bs view, e.inputs.mapM (supplied library) = .ok bs ∧
      assemble e.checks [] e.links bs = .ok view ∧
      view.reading.rules[i.val]? =
        some (quoteScheme moveRule (out.declarations.signature.rules.get i)) := by
  obtain ⟨bs,view,layers,join,eq⟩ := ordered ok
  refine ⟨bs,view,layers,join,?_⟩
  rw [← eq,contents,block,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

/-- The object-body projection only covers rewrites whose hypotheses
are steps or relation queries. It can be recovered solely from the
typed declarations of the selected library. -/
def bodies (c : Context) : Option (List RewriteRule) :=
  ParametricBodies.rewrites? (contents c).rules

theorem projection_iff {library : Sources} {e out}
    (ok : ParametricDeclarations.read library e = .ok out) (rs : List RewriteRule) :
    bodies out.declarations = some rs ↔ ∃ bs view,
      e.inputs.mapM (supplied library) = .ok bs ∧
      assemble e.checks [] e.links bs = .ok view ∧
      List.Forall₂ ParametricBodies.SameBody view.reading.rules rs := by
  obtain ⟨bs,view,layers,join,eq⟩ := ordered ok
  rw [bodies,eq,ParametricBodies.rewrites_iff]
  refine ⟨fun h => ⟨bs,view,layers,join,h⟩,?_⟩
  rintro ⟨other,v,ol,oj,h⟩
  obtain rfl := Except.ok.inj (layers.symm.trans ol)
  obtain rfl := Except.ok.inj (join.symm.trans oj)
  exact h

/-- Every checked formation compiles at the exact position of the
written occurrence. The signature may admit several different
formations of that very same occurrence. -/
theorem occurs {library : Sources} {e out}
    (ok : ParametricDeclarations.read library e = .ok out)
    (s : FamilyFormation.Site out.declarations.signature) :
    ∃ bs view, e.inputs.mapM (supplied library) = .ok bs ∧
      assemble e.checks [] e.links bs = .ok view ∧
      view.reading.rules[s.position.val]? =
        some (quoteScheme moveRule (out.declarations.signature.rules.get s.position)) ∧
      ∃ n, ∀ m ≥ n, s ∈ SortEnumeration.sites out.declarations.families
        out.declarations.signature s.position m := by
  obtain ⟨bs,view,layers,join,atSite⟩ := position ok s.position
  exact ⟨bs,view,layers,join,atSite,SortEnumeration.issued _ _ s⟩

/-- Ranging over all source positions requires one finite level for a
finite signature, with no choice of a principal reading. -/
theorem available {library : Sources} {e out}
    (ok : ParametricDeclarations.read library e = .ok out)
    (formed : FamilyFormation.Admissible out.declarations.signature) :
    ∃ bs view n, e.inputs.mapM (supplied library) = .ok bs ∧
      assemble e.checks [] e.links bs = .ok view ∧
      ∀ i : Fin view.reading.rules.length,
        ∃ j ∈ List.finRange out.declarations.signature.rules.length,
          ∃ s ∈ SortEnumeration.sites out.declarations.families out.declarations.signature j n,
            s.position = j ∧ j.val = i.val ∧ view.reading.rules.get i =
              quoteScheme moveRule (out.declarations.signature.rules.get s.position) := by
  obtain ⟨bs,view,layers,join,eq⟩ := ordered ok
  obtain ⟨n,complete⟩ := (SortEnumeration.admissible_iff _ _).mp formed
  refine ⟨bs,view,n,layers,join,?_⟩
  intro i
  have bound : i.val < out.declarations.signature.rules.length := by
    simpa [← eq,contents,block] using i.isLt
  let j : FamilyFormation.Position out.declarations.signature := ⟨i.val,bound⟩
  have seen := List.all_eq_true.mp complete j (List.mem_finRange _)
  obtain ⟨s,mem,here⟩ := List.any_eq_true.mp seen
  have same := of_decide_eq_true here
  refine ⟨j,List.mem_finRange _,s,mem,same,rfl,?_⟩
  have atSite := (List.getElem?_eq_getElem i.isLt).symm
  have placed : view.reading.rules[i.val]? =
      some (quoteScheme moveRule (out.declarations.signature.rules.get j)) := by
    refine (congrArg (fun b : Block => b.rules[i.val]?) eq).symm.trans ?_
    rw [contents,block,List.getElem?_map,List.getElem?_eq_getElem bound]
    rfl
  rw [same]
  exact Option.some.inj (atSite.trans placed)

end Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition

#print axioms Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.command
#print axioms Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.grammar
#print axioms Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.projection_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.available
