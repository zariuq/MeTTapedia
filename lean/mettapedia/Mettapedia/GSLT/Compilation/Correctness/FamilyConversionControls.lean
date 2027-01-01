module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyConversionInd
public import Mettapedia.GSLT.Compilation.Correctness.HeadSeparation
import all Init.Data.Repr
import all Init.Data.String.Basic

/-!
# An additional law destroys reflection

Both families have the same object constructors. The second presentation
adds an equation. Its identity action on constructor names respects every
old equation, yet the receiving checker can identify terms distinguished
by a head predicate throughout the original family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.Conversion.Controls

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapGrammarRule_id mapTypeDecl_id mapPattern_id)
open Mettapedia.GSLT.LanguageDef.SchematicTransport (PresentationMap)
open Control (FrameRelation)
open ContextualReduction (Judgment)
open ModuleGrammar (Entry)

def a := Pattern.apply "A" []
def b := Pattern.apply "B" []
def c := Pattern.apply "C" []

def constant (name : String) : GrammarRule where
  label := name
  category := "Item"
  params := []
  syntaxPattern := []

def aliasLaw : Equation := ⟨"Alias",[],[],a,b,some ⟨[],[]⟩⟩
def oldLaw : Equation := ⟨"Old",[],[],a,c,some ⟨[],[]⟩⟩

def document (extra : Bool) : Document :=
  let blocks : List Block :=
    [.types [.plain "Item"],.terms [constant "A",constant "B",constant "C"],
      .equations (if extra then [aliasLaw,oldLaw] else [oldLaw])]
  Document.mk ⟨[],"Extension",[⟨"Terms",[],.extend none blocks⟩],some (["Terms"],[])⟩ []

def choose (extra : Bool) : Option Family := do
  let e ← Entry.choose ⟨[],document extra⟩ .nominal
  (Family.read e []).toOption

def before := (choose false).get (by decide +kernel)
def after := (choose true).get (by decide +kernel)

def written := {aliasLaw with name := "Alias@0"}
def old := {oldLaw with name := "Old@0"}

theorem named : before.signature.equations = [old] ∧ after.signature.equations = [written,old] :=
  by decide +kernel

def equation := (ResolvedEquations.accept after.source.literals after.reading
  ⟨⟨0,by decide +kernel⟩,{},[]⟩).get (by decide +kernel)

def first := (ResolvedEquations.accept before.source.literals before.reading
  ⟨⟨0,by decide +kernel⟩,{},[]⟩).get (by decide +kernel)

def later := (ResolvedEquations.accept after.source.literals after.reading
  ⟨⟨1,by decide +kernel⟩,{},[]⟩).get (by decide +kernel)

theorem read : first.law = old ∧ later.law = old ∧ equation.law = written := by decide +kernel

private theorem single {n : ℕ} (size : n = 1) (i j : Fin n) : i = j := by
  subst n
  exact Subsingleton.elim _ _

theorem all_laws (v : before.LawVisit) : v.law = old := by
  have zero : v.offer.position = first.offer.position := single (by decide +kernel) _ _
  have proof := v.choices.1
  have slots := (ResolvedEquations.resolved before.source.literals proof).choose_spec.1.offered
  have source : v.source = old := by
    unfold ResolvedEquations.Visit.source
    rw [zero]
    decide +kernel
  rw [source] at slots proof
  have noChoices :
      CollectionViews.choices before.source.literals
        (ResolvedCollections.body (ScopedEquationExecution.orientedRule old .forward)) = [[]] :=
    by decide +kernel
  erw [noChoices,List.mem_singleton] at slots
  rw [slots] at proof
  have actual := first.choices.1
  have fixed : first.source = old := by decide +kernel
  have empty : first.offer.annotations.collections = [] := by decide +kernel
  rw [fixed,empty,read.1] at actual
  exact Except.ok.inj (proof.symm.trans actual)

variable (F : FrameRelation Judgment)

def original : Stage := ⟨before,.empty,F⟩
def extended : Stage := ⟨after,.empty,F⟩

theorem emptyRules : before.signature.rewrites = [] := by decide +kernel

def inclusion : SyntaxMap (original F) (extended F) where
  symbols := .id
  rules :=
    { reserved := fun _ => rfl
      providers := .ident _
      index := id
      lookup := by
        intro i r h
        change before.signature.rewrites[i]? = some r at h
        simp [emptyRules] at h }
  types t h := by
    have eq : before.signature.types = after.signature.types := by decide +kernel
    rw [mapTypeDecl_id]
    change List.Mem t after.signature.types
    rw [← eq]
    exact h
  terms r h := by
    have eq : before.signature.terms = after.signature.terms := by decide +kernel
    rw [mapGrammarRule_id]
    change r ∈ after.signature.terms
    rw [← eq]
    exact h
  equations e h := by
    change e ∈ before.signature.equations at h
    rw [named.1,List.mem_singleton] at h
    change LanguageDef.mapEquation .id e ∈ after.signature.equations
    rw [LanguageDef.mapEquation_id,named.2,h]
    exact List.mem_cons_of_mem _ List.mem_cons_self

def grow : original F ⟶ extended F where
  syntaxMap := inclusion F
  frames := by
    change FrameRelation.Action .id (question .id) F F
    rw [show question .id = id from funext question_id]
    exact .ident _
  select _ := []
  legal xs := by
    cases xs with
    | nil => exact List.Forall₂.nil
    | cons h _ =>
      have no := h.offer.position.isLt.trans_eq (congrArg List.length emptyRules)
      exact (Nat.not_lt_zero _ no).elim

theorem old_source (i : Fin before.signature.equations.length) :
    later.source = before.signature.equations.get i := by
  have eq : i = first.offer.position := single (by decide +kernel) _ _
  rw [eq]
  decide +kernel

def route : Routing (grow F) where
  index _ := later.offer.position
  source i := (old_source i).trans (LanguageDef.mapEquation_id _).symm
  send _ := later
  position _ := rfl
  law v := (read.2.1.trans (all_laws v).symm).trans (LanguageDef.mapEquation_id _).symm

private theorem old_applies (E : Engine.RelationEnv) (l : LanguageDef.Source) (T : Setoid Pattern)
    (q : Equation) (eq : q = old) :
    EquationClosure.Instance .schematic E l T q .forward 0 a c := by
  subst q
  unfold EquationClosure.Instance
  dsimp only
  rw [ite_eq_left (by decide +kernel)]
  exact ⟨rfl,[],by decide +kernel,[],[],.equationalNil _,by decide +kernel⟩

def Delivers {A B : Stage} {f : A ⟶ B} (r : Routing f) (v : Law A) :=
  ∃ k, ∀ n ≥ k, (r.send v,ScopedEquationExecution.Orientation.forward,f.syntaxMap.term c) ∈
    ResolvedEquations.answers B.family.source.literals B.family.reading B.provider 0
      (f.syntaxMap.term a) n

private theorem carried {A B : Stage} {f : A ⟶ B} (r : Routing f) (v : Law A) (ok : v.law = old) :
    Delivers r v := by
  let D : Table A := ⟨[v],[]⟩
  have hit := r.uses D (v := v) (depth := 0) (s := a) (t := c) (side := .forward)
    ⟨List.mem_cons_self,old_applies _ _ _ _ ok⟩
  exact (ResolvedEquations.answers_exact _ _ _ _ _).complete _ ⟨_,hit⟩

theorem reindexed : first.offer.position.val = 0 ∧ later.offer.position.val = 1 := by decide +kernel

attribute [local irreducible] before after first later equation

/-- The old matcher changes source ordinal from zero to one. The
selected checked row of that very matcher recurs at the receiver. -/
theorem forwarded : Delivers (route F) first :=
  @carried (original F) (extended F) (grow F) (route F) first read.1

def seesB (name : String) := name == "B"

theorem separate :
    ¬ (ResolvedEquations.equality before.source.literals before.reading .empty).r a b :=
  HeadSeparation.separates seesB (by decide +kernel) .empty (by decide +kernel)

private theorem new_applies (l : LanguageDef.Source) (T : Setoid Pattern) :
    EquationClosure.Instance .schematic .empty l T written .forward 0 a b := by
  unfold EquationClosure.Instance
  dsimp only
  rw [ite_eq_left (by decide +kernel)]
  exact ⟨rfl,[],by decide +kernel,[],[],.equationalNil _,by decide +kernel⟩

private theorem new_equality {l base : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
    (v : ResolvedEquations.Visit base R) (ok : v.law = written) :
    (ResolvedEquations.equality base R .empty).r a b := by
  let newTable : ResolvedEquations.Tables base R := ⟨[v],[]⟩
  have applied := new_applies newTable.language (equivalentSetoid .empty newTable.language)
  have inside : written ∈ newTable.language.equations :=
    List.mem_map.mpr ⟨v,List.mem_cons_self,ok⟩
  refine ⟨newTable,?_⟩
  rw [← equivalent_fixed]
  exact .rel _ _ (.apply .hole (.inr ⟨written,inside,.forward,0,applied⟩))

theorem identified :
    (ResolvedEquations.equality after.source.literals after.reading .empty).r a b :=
  new_equality equation read.2.2

theorem no_reflection :
    supported (grow F) ∧
      (EqAt (extended F)).r ((grow F).syntaxMap.term a) ((grow F).syntaxMap.term b) ∧
      ¬ (EqAt (original F)).r a b := by
  refine ⟨(route F).admissible,?_,separate⟩
  change (EqAt (extended F)).r (LanguageDef.mapPattern .id a) (LanguageDef.mapPattern .id b)
  rw [mapPattern_id,mapPattern_id]
  exact identified

#print axioms route
#print axioms forwarded
#print axioms no_reflection

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.Conversion.Controls
