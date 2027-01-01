module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
public import Mettapedia.GSLT.LanguageDef.LanguageSortInference

/-!
# The vocabulary available to constructor fields

A constructor can introduce a category through its result. A bare
argument cannot introduce one. Gather all results before looking at
the fields, including the domains of binders and elements of collections.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource

open Mettapedia.OSLF.MeTTaIL.Syntax

/-- The categories of labelled BNF whose terms are tokens. -/
def tokenCategories : List String := ["Ident", "Integer", "Double", "String", "Char"]

namespace SortVocabulary

def introduced (known results tokens uses : List String) : List String :=
  (results ++ tokens ++ uses.filter tokenCategories.contains).eraseDups.filter
    fun t => !known.contains t

def additions (known results tokens uses : List String) : List TypeDecl :=
  (introduced known results tokens uses).map fun x =>
    ⟨x,if tokens.contains x || tokenCategories.contains x then .tokenRaw else .ast⟩

variable (known results tokens uses : List String)

theorem introduced_iff (x : String) :
    x ∈ introduced known results tokens uses ↔
      (x ∈ results ∨ x ∈ tokens ∨ x ∈ uses ∧ x ∈ tokenCategories) ∧ x ∉ known := by
  simp [introduced]

theorem fresh (x : String) (old : x ∈ known) :
    x ∉ introduced known results tokens uses := fun h =>
  ((introduced_iff ..).mp h).2 old

theorem distinct : (introduced known results tokens uses).Nodup :=
  (LanguageSortInference.nodup_eraseDups _).filter _

theorem names :
    (additions known results tokens uses).map TypeDecl.name = introduced known results tokens uses := by
  simp [additions,Function.comp_def]

/-- At each actual use, these are exactly the possible sources of
a global sort name. A lexical sort parameter is resolved beforehand. -/
theorem available {x : String} (used : x ∈ uses) :
    x ∈ known ++ (additions known results tokens uses).map TypeDecl.name ↔
      x ∈ known ∨ x ∈ results ∨ x ∈ tokens ∨ x ∈ tokenCategories := by
  rw [names,List.mem_append,introduced_iff]
  by_cases old : x ∈ known <;> simp [old,used]

theorem extend_unrelated (more : List String) {x : String} (used : x ∈ uses) (other : x ∉ more) :
    x ∈ (known ++ more) ++ (additions (known ++ more) results tokens uses).map TypeDecl.name ↔
      x ∈ known ++ (additions known results tokens uses).map TypeDecl.name := by
  rw [available _ _ _ _ used,available _ _ _ _ used]
  simp [other]

def references (rules : List GrammarRule) :=
  rules.flatMap fun r => r.params.flatMap (fun p => p.typeExpr.baseNames)

def inferred (lang : LanguageDef.Source) : List TypeDecl :=
  additions lang.typeNames (lang.terms.map GrammarRule.category) [] (references lang.terms)

def close (lang : LanguageDef.Source) : LanguageDef.Source :=
  {lang with «types» := lang.types ++ inferred lang}

theorem argument {l : LanguageDef.Source} {r : GrammarRule} (head : r ∈ l.terms)
    {p : TermParam} (field : p ∈ r.params) {x : String} (used : x ∈ p.typeExpr.baseNames) :
    x ∈ (close l).typeNames ↔
      x ∈ l.typeNames ∨ x ∈ l.terms.map GrammarRule.category ∨ x ∈ tokenCategories := by
  have mention : x ∈ references l.terms :=
    List.mem_flatMap.mpr ⟨r,head,List.mem_flatMap.mpr ⟨p,field,used⟩⟩
  simpa only [close,LanguageDef.Source.typeNames,List.map_append,inferred,List.not_mem_nil,false_or] using
    available l.typeNames (l.terms.map GrammarRule.category) [] _ mention

theorem close_iff (l : LanguageDef.Source) (x : String) :
    x ∈ (close l).typeNames ↔
      x ∈ l.typeNames ∨ x ∈ l.terms.map GrammarRule.category ∨
        x ∈ references l.terms ∧ x ∈ tokenCategories := by
  change x ∈ (l.types ++ inferred l).map TypeDecl.name ↔ _
  rw [List.map_append, inferred, names, List.mem_append, introduced_iff]
  change x ∈ l.typeNames ∨ _ ↔ _
  by_cases old : x ∈ l.typeNames <;> simp [old]

theorem close_distinct (l : LanguageDef.Source) (valid : l.typeNames.Nodup) :
    (close l).typeNames.Nodup := by
  change ((l.types ++ inferred l).map TypeDecl.name).Nodup
  rw [List.map_append,inferred,names]
  refine List.nodup_append.mpr ⟨valid,distinct ..,?_⟩
  rintro a old b added rfl
  exact fresh _ _ _ _ _ old added

#print axioms close_iff
#print axioms close_distinct
#print axioms available
#print axioms extend_unrelated
#print axioms argument

end SortVocabulary
end Mettapedia.GSLT.LanguageDef.ModuleSource
