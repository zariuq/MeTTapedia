module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionSymbols
public import Mettapedia.GSLT.Compilation.Correctness.FamilyMapReplay

/-!
# Typed maps of selected formation programs
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open _root_.CategoryTheory
open AuthoredCompilation (Family)
open Mettapedia.GSLT.LanguageDef (mapEquation)
open Mettapedia.GSLT.LanguageDef.SchematicTransport (PresentationMap)
open Judgments.Meaning (declIndex)

/-- Each literal inference names its exact scheme, including the
selected reading of collection literals. -/
structure Stage where
  program : Program
  literal : program.unchanged
  /-- All admitted readings in declaration order. Retaining them at
  selection avoids elaborating the source again for every proof node. -/
  selected : List Inference
  selected_eq : selected = program.original

namespace Stage

def ofLiteral (p : Program) (h : p.unchanged) : Stage :=
  ⟨p,h,p.original,rfl⟩

def check (p : Program) : Option Stage :=
  if h : p.unchanged then some (ofLiteral p h) else none

abbrev base (p : Stage) := Family.MapReplay.plain p.program.input.family
abbrev heads (p : Stage) := p.program.declarations
abbrev rules (p : Stage) := p.program.inferences
abbrev original (p : Stage) := p.program.original
abbrev promoted (p : Stage) := p.program.conversions

def selectedRules (p : Stage) := p.selected ++ p.promoted.map Record.inference

@[csimp] theorem original_eq : original = selected :=
  funext fun p => p.selected_eq.symm

@[csimp] theorem rules_eq : rules = selectedRules :=
  funext fun p => congrArg (· ++ p.promoted.map Record.inference) p.selected_eq.symm

#print axioms original_eq
#print axioms rules_eq

end Stage

def Operations (s : LanguageDefSymbolMap) := ∀ x,
  (s.constructor x = Pattern.zipHead ↔ x = Pattern.zipHead) ∧
  (s.constructor x = Pattern.mapHead ↔ x = Pattern.mapHead) ∧
  (s.constructor x = Pattern.evalHead ↔ x = Pattern.evalHead)

/-- Declaration positions, inference positions and equation positions
belong to distinct lists. None of the maps has to be injective. -/
structure Arrow (P Q : Stage) where
  base : P.base ⟶ Q.base
  operations : Operations base.syntaxMap.symbols
  structural : ∀ e ∈ (language P.program.rows).equations,
    mapEquation base.syntaxMap.symbols e ∈ (language Q.program.rows).equations
  head : Fin P.heads.length → Fin Q.heads.length
  declared : ∀ i, Q.heads.get (head i) =
    declaration base.syntaxMap.symbols (P.heads.get i)
  lookup : ∀ name i, declIndex P.heads name = some i →
    declIndex Q.heads (base.syntaxMap.symbols.relation name) = some (head i)
  index : Nat → Nat
  address : Nat → Nat
  original : ∀ i r, P.original[i]? = some r →
    Q.original[index i]? = some (inference base.syntaxMap.symbols r)
  promoted : ∀ i : Fin P.promoted.length, ∃ j : Fin Q.promoted.length,
    index (P.original.length + i.val) = Q.original.length + j.val ∧
      Q.promoted.get j = law base.syntaxMap.symbols address (P.promoted.get i)

variable {P Q R : Stage}

namespace Arrow

abbrev symbols (f : Arrow P Q) := f.base.syntaxMap.symbols
abbrev term (f : Arrow P Q) := mapPattern f.symbols
abbrev sort (f : Arrow P Q) := mapTypeExpr f.symbols

@[ext] theorem ext {f g : Arrow P Q} (b : f.base = g.base) (h : f.head = g.head)
    (i : f.index = g.index) (a : f.address = g.address) : f = g := by
  cases f
  cases g
  cases b
  cases h
  cases i
  cases a
  rfl

def identity (P : Stage) : Arrow P P where
  base := 𝟙 P.base
  operations _ := ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩
  structural e h := by change mapEquation .id e ∈ _; rwa [LanguageDef.mapEquation_id]
  head := id
  declared i := (declaration_id _).symm
  lookup _ _ h := h
  index := id
  address := id
  original i r h := by change P.original[i]? = some (inference .id r); rwa [inference_id]
  promoted i := ⟨i,rfl,(law_id _).symm⟩

def comp (f : Arrow P Q) (g : Arrow Q R) : Arrow P R where
  base := f.base ≫ g.base
  operations x := ⟨(g.operations _).1.trans (f.operations x).1,
    (g.operations _).2.1.trans (f.operations x).2.1,
    (g.operations _).2.2.trans (f.operations x).2.2⟩
  structural e h := by
    change mapEquation (f.symbols.comp g.symbols) e ∈ _
    rw [LanguageDef.mapEquation_comp]
    exact g.structural _ (f.structural _ h)
  head := g.head ∘ f.head
  declared i := by
    change R.heads.get (g.head (f.head i)) = declaration (f.symbols.comp g.symbols) _
    rw [g.declared,f.declared,declaration_comp]
  lookup _ _ h := g.lookup _ _ (f.lookup _ _ h)
  index := g.index ∘ f.index
  address := g.address ∘ f.address
  original i r h := by
    change R.original[g.index (f.index i)]? = some (inference (f.symbols.comp g.symbols) r)
    rw [inference_comp]
    exact g.original _ _ (f.original _ _ h)
  promoted i := by
    obtain ⟨j,atJ,rowJ⟩ := f.promoted i
    obtain ⟨k,atK,rowK⟩ := g.promoted j
    refine ⟨k,(congrArg g.index atJ).trans atK,?_⟩
    change R.promoted.get k = law (f.symbols.comp g.symbols) _ _
    rw [rowK,rowJ,law_comp]

def residual (f : Arrow P Q) : PresentationMap .empty .empty
    (language P.program.rows) (language Q.program.rows) where
  symbols := f.symbols
  rules := ⟨f.base.syntaxMap.rules.reserved,f.base.syntaxMap.rules.providers,
    f.base.syntaxMap.rules.index,f.base.syntaxMap.rules.lookup⟩
  types := f.base.syntaxMap.types
  terms := f.base.syntaxMap.terms
  equations := f.structural

theorem rule (f : Arrow P Q) {i : Nat} {r : Inference} (seen : P.rules[i]? = some r) :
    Q.rules[f.index i]? = some (inference f.symbols r) := by
  change (P.original ++ P.promoted.map Record.inference)[i]? = some r at seen
  change (Q.original ++ Q.promoted.map Record.inference)[f.index i]? = _
  by_cases first : i < P.original.length
  · rw [List.getElem?_append_left first] at seen
    have mapped := f.original _ _ seen
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp mapped
    rw [List.getElem?_append_left lt]
    exact mapped
  · rw [List.getElem?_append_right (Nat.le_of_not_lt first),List.getElem?_map] at seen
    obtain ⟨entry,atI,rfl⟩ := Option.map_eq_some_iff.mp seen
    obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp atI
    obtain ⟨j,atJ,moved⟩ := f.promoted ⟨i-P.original.length,bound⟩
    dsimp only at atJ
    rw [Nat.add_sub_cancel' (Nat.le_of_not_lt first)] at atJ
    rw [atJ,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem j.isLt]
    change some (Q.promoted.get j).inference = _
    rw [moved,law_inference]
    rfl

end Arrow

instance : Category.{0} Stage where
  Hom := Arrow
  id := Arrow.identity
  comp := Arrow.comp
  id_comp f := Arrow.ext (Category.id_comp f.base) rfl rfl rfl
  comp_id f := Arrow.ext (Category.comp_id f.base) rfl rfl rfl
  assoc f g h := Arrow.ext (Category.assoc f.base g.base h.base) rfl rfl rfl

def forget : Stage ⥤ Family.Stage where
  obj := Stage.base
  map f := f.base

#print axioms Arrow.rule
#print axioms Arrow.residual
#print axioms forget

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
