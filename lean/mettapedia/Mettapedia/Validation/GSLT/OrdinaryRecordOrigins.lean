module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawPrograms
public import Mettapedia.GSLT.Compilation.Correctness.CollectionSearch

/-!
# Ordinary declarations in a selected application

Keep the source parameter spelling, the collection notation of this
application and the checked core declaration at one position. In the
execution signature every operation has a head, including operations
which can be written as unqualified literals.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.OrdinaryRecord

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted (parameterType?)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open AuthoredCompilation (Family)
open ModuleGrammar
open ParametricDecode (heads)
open LbnfDecode (Decode)
open Mettapedia.Data.List (mapM_success_forall₂)

variable (a : Family)

def written := (presented a.source.name a.source.value).terms

def visible (labels : List String) (r : GrammarRule) :=
  CollectionViews.display labels (CoreReduction.canonicalGrammarRule r)

def core (r : GrammarRule) :=
  {CoreReduction.canonicalGrammarRule r with collectionRepresentation := .wrapped}

def labels := CollectionViews.literalLabels a.source.name a.source.value

theorem spelling : a.source.literals.terms = (written a).map (visible (labels a)) := by
  have kept := (ContextualApplications.preserves a.source.checked).constructors
  change a.source.language.terms = (written a).map CoreReduction.canonicalGrammarRule at kept
  simp only [ModuleGrammar.Entry.literals,kept,List.map_map]
  rfl

theorem execution : a.signature.terms = (written a).map core := by
  rw [AuthoredCompilation.Family.signature,a.source.execution a.checked]
  simp only [BareCollectionSpelling.wrappedGrammar,spelling,List.map_map]
  rfl

theorem parameters (r : GrammarRule) :
    (core r).params = r.params.map (fun p => (CoreReduction.canonicalParam p).1) := by
  simp [core,CoreReduction.canonicalGrammarRule_eq,Function.comp_def]

private theorem vocabulary {l : LanguageDef.Source} {c : ParametricDecode.Context}
    (read : CollectionViews.vocabulary l = .ok c) :
    l.terms.mapM (CollectionViews.signatureOf (heads c.families)) =
      .ok c.signature.constructors := by
  unfold CollectionViews.vocabulary at read
  dsimp only at read
  split at read
  · obtain ⟨_,cs,next⟩ := Proofs.linked read
    obtain ⟨_,_,next⟩ := Proofs.linked next
    obtain ⟨_,_,checked⟩ := Proofs.linked next
    rw [Proofs.names_checked checked]
    exact cs
  · contradiction

private theorem constructors_read {l : LanguageDef.Source} {rels} {c : ParametricDecode.Context}
    (read : TypedOccurrenceReader.signature l rels = .ok c) :
    l.terms.mapM (CollectionViews.signatureOf (heads c.families)) =
      .ok c.signature.constructors := by
  obtain ⟨ctx,formed,next⟩ := Proofs.linked read
  obtain ⟨_,_,checked⟩ := Proofs.linked next
  rw [Proofs.names_checked checked]
  exact vocabulary (c := ctx) formed

abbrev Operation := Scheme (heads a.reading.source.families) Constructor

theorem operations :
    List.Forall₂ (fun r t =>
      CollectionViews.signatureOf (heads a.reading.source.families) (core r) = .ok t)
        (written a) a.reading.source.signature.constructors := by
  have paired := mapM_success_forall₂ _ _ _ (constructors_read a.reading.accepted)
  rwa [execution,List.forall₂_map_left_iff] at paired

/-- Each paired declaration keeps the variables of the source.
The core may project a curried binder to its outermost name. -/
theorem fields {H : Sorts} {r : GrammarRule} {s : Scheme H Constructor}
    (read : CollectionViews.signatureOf H (core r) = .ok s) :
    s.names = [] ∧ s.body.label = r.label ∧ r.params.length = s.body.fields.length := by
  obtain ⟨_,ps,next⟩ := Proofs.linked read
  obtain ⟨_,_,out⟩ := Proofs.linked next
  obtain rfl := Except.ok.inj out
  have size := (mapM_success_forall₂ _ _ _ ps).length_eq
  rw [parameters,List.length_map] at size
  exact ⟨rfl,by rw [core,CoreReduction.canonicalGrammarRule_eq],size⟩

theorem judgment_schemes {docs : ModuleGrammar.Files Proofs.Authored} {s : Proofs.Assembly}
    (selected : Proofs.Selected docs s) :
    List.Forall₂ (fun j t =>
      JudgmentFormation.declaration (heads s.typed.context.families) j = .ok t)
      (FormationLaws.declarations s) s.typed.context.signature.judgments := by
  obtain ⟨_,_,_,_,_,read⟩ := selected
  unfold JudgmentFormation.read JudgmentFormation.readAt at read
  obtain ⟨_,_,next⟩ := Proofs.linked read
  obtain ⟨_,js,next⟩ := Proofs.linked next
  dsimp only at next
  obtain ⟨_,_,next⟩ := Proofs.linked next
  obtain ⟨_,_,next⟩ := Proofs.linked next
  obtain ⟨_,checked,out⟩ := Proofs.linked next
  have eq := Except.ok.inj out
  rw [← eq,Proofs.names_checked checked]
  exact mapM_success_forall₂ _ _ _ js

variable {H : Sorts} {V : Type}

abbrev Column (H : Sorts) (V : Type) := Mettapedia.GSLT.LanguageDef.Parametric.Field (Ty H V)

/-- Binder types reconstitute the argument domain, nearest one first. -/
def domain (p : Column H V) : Ty H V :=
  p.binders.foldl (fun tail slot => Ty.arrow slot.2 tail) p.body

private theorem typed_sort {t : TypeExpr} {u : Ty H (Parameter [])}
    (read : ParametricImports.ordinarySort H t = .ok u) :
    u.expr = SortExpr.ofTypeExpr t := by
  unfold ParametricImports.ordinarySort at read
  dsimp only at read
  split at read
  · cases read; rfl
  · contradiction

private theorem typed_param {p : TermParam} {u : Column H (Parameter [])}
    (read : CollectionViews.field H p = .ok u) :
    u.name = p.bodyName ∧ ∃ t, parameterType? p = some t ∧
      (domain u).expr = SortExpr.ofTypeExpr t := by
  cases p with
  | simple x t =>
    obtain ⟨_,ok,last⟩ := Proofs.linked read
    obtain rfl := Except.ok.inj last
    exact ⟨rfl,t,rfl,typed_sort ok⟩
  | abstractionNamed n x t =>
    cases t with
    | base b =>
      obtain ⟨_,ok,last⟩ := Proofs.linked read
      obtain rfl := Except.ok.inj last
      refine ⟨rfl,_,rfl,?_⟩
      simp [domain,Ty.arrow,typed_sort ok,SortExpr.ofTypeExpr]
    | arrow b c =>
      obtain ⟨_,left,next⟩ := Proofs.linked read
      obtain ⟨_,right,last⟩ := Proofs.linked next
      obtain rfl := Except.ok.inj last
      refine ⟨rfl,_,rfl,?_⟩
      simp [domain,Ty.arrow,typed_sort left,typed_sort right,SortExpr.ofTypeExpr]
    | _ => contradiction
  | multiAbstractionNamed ns x ty =>
    rw [CollectionViews.field] at read
    split at read
    · rename_i t shape
      obtain ⟨_,ok,last⟩ := Proofs.linked read
      obtain rfl := Except.ok.inj last
      exact ⟨rfl,t,shape,typed_sort ok⟩
    · contradiction

theorem typed_fields {r : GrammarRule} {s : Scheme H Constructor}
    (read : CollectionViews.signatureOf H (core r) = .ok s) :
    s.body.result.expr = SortExpr.ofTypeExpr (.base r.category) ∧
    List.Forall₂ (fun p f => f.name = p.bodyName ∧
      ∃ t, parameterType? (CoreReduction.canonicalParam p).1 = some t ∧
        (domain f).expr = SortExpr.ofTypeExpr t) r.params s.body.fields := by
  obtain ⟨_,ps,next⟩ := Proofs.linked read
  obtain ⟨_,known,out⟩ := Proofs.linked next
  obtain rfl := Except.ok.inj out
  have same : (core r).category = r.category := by
    rw [core,CoreReduction.canonicalGrammarRule_eq]
  have pairs := mapM_success_forall₂ _ _ _ ps
  rw [parameters,List.forall₂_map_left_iff] at pairs
  refine ⟨by rw [← same]; exact typed_sort known,pairs.imp ?_⟩
  intro p f found
  have keep : (CoreReduction.canonicalParam p).1.bodyName = p.bodyName := by
    cases p with
    | multiAbstractionNamed => rw [CoreReduction.canonicalParam]; split <;> rfl
    | _ => rfl
  exact ⟨(typed_param found).1.trans keep,(typed_param found).2⟩

#print axioms operations
#print axioms typed_fields
#print axioms judgment_schemes

end Mettapedia.Validation.GSLT.OrdinaryRecord
