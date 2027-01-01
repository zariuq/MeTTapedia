module

public import Mettapedia.GSLT.LanguageDef.SchematicEquationTransport
public import Mettapedia.GSLT.LanguageDef.SchematicSignatureTransport
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations

/-!
# Structural transport through the least equation theory

The data of a presentation map are actions on the five symbol spaces
and on rewrite occurrences. Its premises concern declarations, the
distinguished operand constructor and available relation tuples.
Preservation of conversion and of a proof with its original order of
children follows by induction. Neither is required as input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep Engine
open EquationClosure (Theory equality level Edge)

structure PresentationMap (env other : RelationEnv) (l k : Syntax.LanguageDef.Source) where
  symbols : LanguageDefSymbolMap
  rules : Rules symbols env other l k
  types : ∀ t, List.Mem t l.types → List.Mem (mapTypeDecl symbols t) k.types
  terms : Terms symbols l k
  equations : ∀ e ∈ l.equations, mapEquation symbols e ∈ k.equations

namespace PresentationMap

variable {env other last : RelationEnv} {l k w : Syntax.LanguageDef.Source}

@[ext] theorem ext {f g : PresentationMap env other l k}
    (names : f.symbols = g.symbols) (numbering : f.rules.index = g.rules.index) : f = g := by
  obtain ⟨s,⟨_,_,a,_⟩,_,_,_⟩ := f
  obtain ⟨t,⟨_,_,b,_⟩,_,_,_⟩ := g
  change s = t at names
  change a = b at numbering
  subst t b
  rfl

def id (env l) : PresentationMap env env l l where
  symbols := .id
  rules := .id env l
  types _ h := by rwa [mapTypeDecl_id]
  terms _ h := by rwa [mapGrammarRule_id]
  equations _ h := by rwa [mapEquation_id]

variable (f : PresentationMap env other l k) (g : PresentationMap other last k w)

def comp : PresentationMap env last l w where
  symbols := f.symbols.comp g.symbols
  rules := f.rules.comp g.rules
  types t h := by rw [mapTypeDecl_comp]; exact g.types _ (f.types t h)
  terms t h := by rw [mapGrammarRule_comp]; exact g.terms _ (f.terms t h)
  equations e h := by rw [mapEquation_comp]; exact g.equations _ (f.equations e h)

abbrev term := mapPattern f.symbols

theorem term_comp (p : Pattern) : (f.comp g).term p = g.term (f.term p) :=
  mapPattern_comp _ _ _

theorem raw {x d y} (h : Inputs.StepValid .schematic env l x d y) :
    Inputs.StepValid .schematic other k (f.term x) (f.rules.carry d) (f.term y) := by
  have explicit := stepValid_equational_of_presentation (level .schematic env l 0) d h
  have same : Maps f.symbols (level .schematic env l 0) (level .schematic other k 0) :=
    fun {_ _} eq => congrArg f.term eq
  exact stepValid_presentation_of_equational
    (theory := level .schematic other k 0) (fun _ _ => Iff.rfl) _ (f.rules.step same _ explicit)

theorem generator {T U : Theory} (le : Maps f.symbols T U) {x y}
    (e : Edge .schematic env l T x y) :
    Edge .schematic other k U (f.term x) (f.term y) := by
  cases e with
  | apply c arg =>
    unfold term
    rw [← CIGSLT.mapOneHoleContext_fill,← CIGSLT.mapOneHoleContext_fill]
    refine .apply _ ?_
    rcases arg with h | ⟨e,member,dir,d,valid⟩
    · exact .inl (f.terms.structural h)
    · exact .inr ⟨_,f.equations e member,dir,d,f.rules.enabled le valid⟩

theorem stratum (n : Nat) :
    Maps f.symbols (level .schematic env l n) (level .schematic other k n) := by
  induction n with
  | zero => exact fun {_ _} eq => congrArg f.term eq
  | succ n ih =>
    intro x y h
    change Relation.EqvGen (Edge .schematic env l (level .schematic env l n)) x y at h
    induction h with
    | rel _ _ p => exact .rel _ _ (f.generator ih p)
    | refl => exact .refl _
    | symm _ _ _ a => exact .symm _ _ a
    | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

theorem conversion :
    Maps f.symbols (equality .schematic env l) (equality .schematic other k) := by
  rintro a b ⟨n,h⟩
  exact ⟨n,f.stratum n h⟩

theorem step {x d y} (h : StepValid env l x d y (declaredBoundaryPolicy env l)) :
    StepValid other k (f.term x) (f.rules.carry d) (f.term y)
      (declaredBoundaryPolicy other k) :=
  f.rules.step f.conversion d h

#print axioms raw
#print axioms stratum
#print axioms step

end PresentationMap
end Mettapedia.GSLT.LanguageDef.SchematicTransport
