module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredFormationSites
public import Mettapedia.GSLT.Compilation.Correctness.VisitComposition

/-!
# Resolving and transporting a list of rule occurrences

Each visit selects one checked reading of the written declaration.
The observable instruction consists of the source ordinal, the whole
formation and the resolved body. Two offers for that instruction may
differ in how they present their sort assignments. Each can replace
the other without changing a firing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family

open Mettapedia.OSLF.MeTTaIL Syntax Engine ReferenceStep
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapTypeExpr mapPattern mapRewriteRule)
open Mettapedia.GSLT.LanguageDef.SchematicTransport (PresentationMap Rules)
open FormationImages (types formation aligned)
open ContextualReduction (Judgment)
open TypedFirings (compile typing Fires visits exact_trace)
open AuthoredStages.RuleObservations (positions ordered)
open ResolvedCollections (Visit)

abbrev Use (a : Family) := Visit a.source.literals a.reading

structure Instruction where
  ordinal : Nat
  sorts : TypedOccurrences.Formation
  body : RewriteRule
  deriving DecidableEq

def instruction (a : Family) (i : a.Use) : Instruction :=
  ⟨i.offer.position.val,i.result.formation,i.result.source⟩

def word (a : Family) (xs : List a.Use) := xs.map a.instruction

variable (a : Family) (env : RelationEnv) (j : Judgment) (s : Pattern) (w : Witness)
  (t : Pattern) (xs : List a.Use)

def Declared :=
  ∃ tr : TypedOccurrences.Trace env a.signature a.sites j.free j.ambient j.input j.output s w t,
    visits tr = xs

def Issued :=
  ∃ n, (a.replay env j s w t (xs.map Visit.offer)).run n = true

theorem decoded {xs ys : List a.Use} :
    xs.map Visit.offer = ys.map Visit.offer ↔ xs = ys := by
  constructor
  · intro eq
    have l := (ResolvedCollections.decoded a.source.literals a.reading _ xs).mpr eq
    have r := (ResolvedCollections.decoded a.source.literals a.reading _ ys).mpr rfl
    exact Option.some.inj (l.symm.trans r)
  · exact fun h => congrArg (List.map Visit.offer) h

theorem firing_iff :
    a.Issued env j s w t xs ↔
      Fires (compile env a.sites) (typing a.signature j.free) j.ambient j.input j.output s w t xs := by
  unfold Issued
  rw [a.replay_iff,a.search_iff]
  constructor
  · rintro ⟨vs,fire,seen⟩
    obtain rfl := (a.decoded).mp seen
    exact fire
  · exact fun fire => ⟨xs,fire,rfl⟩

theorem issued_iff :
    a.Issued env j s w t xs ↔ a.Declared env j s w t xs :=
  (a.firing_iff env j s w t xs).trans exact_trace

/-- All supplied choices recur at a common bound in both the forward
search and the independent checker. -/
theorem cofinal :
    a.Declared env j s w t xs ↔
    ∃ k, ∀ n ≥ k, (w,t,xs.map Visit.offer) ∈ a.search env j s n ∧
      (a.replay env j s w t (xs.map Visit.offer)).run n = true := by
  constructor
  · rintro ⟨tr,rfl⟩
    obtain ⟨i,search⟩ := ResolvedCollections.complete a.source.literals a.reading env
      (OpenTypingSearch.typed a.signature j.free) j.ambient j.input j.output s w t tr
    obtain ⟨k,read⟩ := (a.replay env j s w t ((visits tr).map Visit.offer)).complete
      ⟨tr,(ResolvedCollections.decoded _ _ _ _).mpr rfl⟩
    exact ⟨max i k,fun n le => ⟨search n ((Nat.le_max_left _ _).trans le),
      read n ((Nat.le_max_right _ _).trans le)⟩⟩
  · rintro ⟨k,found⟩
    exact (a.issued_iff ..).mp ⟨k,(found k le_rfl).2⟩

theorem published (ok : a.Issued env j s w t xs) :
    (a.word xs).map Instruction.ordinal = positions w ∧
    (∀ i ∈ xs, ResolvedCollections.Reading a.source.literals a.reading
      (a.signature.rewrites.get i.offer.position) i.result i.offer.annotations.collections) ∧
    ∃ v, checkStep env {a.signature with rewrites := (a.word xs).map Instruction.body} s v = some t ∧
      v.mapRules (TypedFirings.origin a.sites xs) = w ∧ (positions v).mapM (fun i => xs[i]?) = some xs := by
  have fire := (a.firing_iff ..).mp ok
  obtain ⟨tr,order⟩ := exact_trace.mp fire
  refine ⟨?_,fun i _ => i.reading,?_⟩
  · rw [word,List.map_map]
    erw [← order]
    exact ordered tr
  · rw [word,List.map_map]
    exact fire.replays

private theorem pairwise {α β : Type} (r : α → β → Prop) (u : α → Instruction) (v : β → Instruction)
    (same : ∀ i j, u i = v j ↔ r i j) (is : List α) (js : List β) :
    is.map u = js.map v ↔ List.Forall₂ r is js := by
  rw [← List.forall₂_eq_eq_eq (α := Instruction),List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  exact ⟨fun h => h.imp (fun i j => (same i j).mp),fun h => h.imp (fun i j => (same i j).mpr)⟩

theorem word_iff (ys : List a.Use) :
    a.word xs = a.word ys ↔ List.Forall₂ (a.sites.agrees a.sites) xs ys := by
  refine pairwise (α := a.Use) (β := a.Use) _ a.instruction a.instruction ?_ xs ys
  intro i j
  simp only [instruction,Instruction.mk.injEq,TypedOccurrences.Sites.agrees,
    ResolvedCollections.sites,sites,Fin.ext_iff]

theorem reindex {ys : List a.Use} (same : a.word xs = a.word ys) :
    a.Issued env j s w t xs ↔ a.Issued env j s w t ys := by
  rw [a.firing_iff,a.firing_iff]
  exact ⟨fun h => h.reindex ((a.word_iff ..).mp same),
    fun h => h.reindex ((a.word_iff ..).mp same.symm)⟩

section Transport

variable {a env} {b c : Family} {next last : RelationEnv}
  (f : PresentationMap env next a.signature b.signature)
  (g : PresentationMap next last b.signature c.signature)

def question (u : LanguageDefSymbolMap) (q : Judgment) : Judgment :=
  ⟨q.free.map u,types u q.ambient,mapTypeExpr u q.input,mapTypeExpr u q.output⟩

theorem question_id (q : Judgment) : question .id q = q := by
  unfold question
  rw [LanguageDef.WellSorted.FreeTypeContext.map_id,FormationImages.types_id,
    LanguageDef.mapTypeExpr_id,LanguageDef.mapTypeExpr_id]

theorem question_comp (u v : LanguageDefSymbolMap) (q : Judgment) :
    question (u.comp v) q = question v (question u q) := by
  unfold question
  rw [LanguageDef.WellSorted.FreeTypeContext.map_comp,FormationImages.types_comp,
    LanguageDef.mapTypeExpr_comp,LanguageDef.mapTypeExpr_comp]

def image (d : Instruction) : Instruction :=
  ⟨f.rules.index d.ordinal,formation f.symbols d.sorts,mapRewriteRule f.symbols d.body⟩

theorem image_id (a : Family) (env : RelationEnv) (d : Instruction) :
    image (a := a) (b := a) (PresentationMap.id env a.signature) d = d := by
  unfold image
  simp only [PresentationMap.id,FormationImages.formation_id,LanguageDef.mapRewriteRule_id]
  rfl

theorem image_comp (d : Instruction) :
    image (f.comp g) d = image g (image f d) := by
  unfold image
  simp only [PresentationMap.comp,FormationImages.formation_comp,LanguageDef.mapRewriteRule_comp]
  rfl

variable (xs : List a.Use) (ys : List b.Use)

def Matches := List.Forall₂ (aligned f a.sites b.sites) xs ys

theorem matches_iff : Matches f xs ys ↔ b.word ys = (a.word xs).map (image f) := by
  rw [eq_comm,word,List.map_map]
  symm
  refine pairwise (α := a.Use) (β := b.Use) _ (image f ∘ a.instruction) b.instruction ?_ xs ys
  intro i j
  rw [eq_comm,Function.comp_apply,instruction,image,Instruction.mk.injEq]
  rfl

/-- Only the visited instructions need images. In particular adjacent
uses of the same ordinal may select different receiving bodies. -/
theorem transfer (matched : Matches f xs ys) (ok : a.Issued env j s w t xs) :
    b.Issued next (question f.symbols j) (f.term s) (f.rules.carry w) (f.term t) ys := by
  obtain ⟨tr,rfl⟩ := (a.issued_iff ..).mp ok
  exact (b.issued_iff ..).mpr (FormationImages.trace f tr matched)

theorem Matches.comp {zs : List c.Use} (first : Matches f xs ys) (second : Matches g ys zs) :
    Matches (f.comp g) xs zs := by
  rw [matches_iff,(matches_iff ..).mp second,(matches_iff ..).mp first,List.map_map]
  exact List.map_congr_left (fun d _ => (image_comp f g d).symm)

theorem self (a : Family) (env : RelationEnv) (xs : List a.Use) :
    Matches (PresentationMap.id env a.signature) xs xs := by
  rw [matches_iff]
  exact (List.map_id _).symm.trans (List.map_congr_left (fun d _ => (image_id a env d).symm))

/-- A target list can be found using the source ordinals, before
asking whether any particular value fires. -/
def candidates (n : Nat) :=
  let menu := ResolvedCollections.table b.source.literals b.reading n
  (xs.map (fun _ => menu)).sections.filter (FormationImages.pairs f a.sites b.sites xs)

theorem found {n : Nat} (h : ys ∈ candidates f xs n) : Matches f xs ys :=
  (FormationImages.pairs_iff ..).mp (List.mem_filter.mp h).2

theorem candidates_iff : Matches f xs ys ↔ ∃ k, ∀ n ≥ k, ys ∈ candidates f xs n := by
  constructor
  · intro h
    obtain ⟨k,ready⟩ := ResolvedCollections.all_visits b.source.literals b.reading ys
    refine ⟨k,fun n le => List.mem_filter.mpr ⟨?_,(FormationImages.pairs_iff ..).mpr h⟩⟩
    apply List.mem_sections.mpr
    apply List.forall₂_map_right_iff.mpr
    apply List.forall₂_of_length_eq_of_get h.length_eq.symm
    exact fun i hi _ => List.mem_flatMap.mpr ⟨_,List.mem_finRange _,
      ready n le _ (List.get_mem ys ⟨i,hi⟩)⟩
  · rintro ⟨k,ready⟩
    exact found f xs ys (ready k le_rfl)

/-- A retraction of the presentation map on syntax suffices to reflect
this firing. No inverse on chosen offers or on target derivations is
required. -/
theorem retract (back : PresentationMap next env b.signature a.signature)
    (split : f.comp back = PresentationMap.id env a.signature) (matched : Matches f xs ys) :
    a.Issued env j s w t xs ↔
      b.Issued next (question f.symbols j) (f.term s) (f.rules.carry w) (f.term t) ys := by
  refine ⟨transfer j s w t f xs ys matched,fun issued => ?_⟩
  have undo : Matches back ys xs := by
    rw [matches_iff,(matches_iff ..).mp matched,List.map_map]
    refine (List.map_id _).symm.trans (List.map_congr_left fun d _ => ?_)
    exact (image_id a env d).symm.trans (by rw [← split];exact image_comp f back d)
  have received := transfer _ _ _ _ back ys xs undo issued
  rw [← question_comp,← f.term_comp,← f.term_comp,f.rules.composition] at received
  change a.Issued env (question (f.comp back).symbols j) ((f.comp back).term s)
    ((f.comp back).rules.carry w) ((f.comp back).term t) xs at received
  rw [split] at received
  change a.Issued env (question .id j) (mapPattern .id s)
    ((Rules.id env a.signature).carry w) (mapPattern .id t) xs at received
  rwa [question_id,LanguageDef.mapPattern_id,Rules.identity,LanguageDef.mapPattern_id] at received

end Transport

#print axioms cofinal
#print axioms published
#print axioms reindex
#print axioms transfer
#print axioms candidates_iff
#print axioms retract

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family
