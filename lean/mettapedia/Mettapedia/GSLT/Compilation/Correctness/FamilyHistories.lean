module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyVisitStages
public import Mettapedia.GSLT.Core.FilteredEventHistories

/-!
# Reading formation choices along histories

An event has two ordered observations. One keeps the checked offers,
including the positions in the notation grammar. The other reads the
resolved instructions, including the term heads that execute. Changing
a presentation acts on these lists before taking their filtered colimit.

Reflection only requires lifting equalities between observations of
actual events. It may take further growth of the source for two such
observations to meet.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (canonical realize realizeIso ι_realize descend Represents)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open ModuleGrammar (Entry Files Reader)
open ResolvedCollections (Visit)
open IndexedOperational (EventSpan)

abbrev Checked (A : Stage) := (events .program).obj A

variable {A B : Stage}

/-- The root under the selected frame replays with its own local
judgment and the complete list of its children's formations. -/
theorem active (p : Checked A) :
    let d := p.val.focus
    A.family.Issued A.provider d.proof.ask d.first d.proof.proof d.last d.proof.uses := by
  obtain ⟨i,rfl,ok⟩ := p.property.2.2.actual
  exact ok

theorem origin (p : Checked A) (specification : String) (input : Files String)
    (pick : ApplicationPolicy) (relations : Entry → List LogicRelationDecl) (parse : Reader.Parse)
    (parsed : ∃ fmt, ModuleGrammar.Notation.readFormat specification = some fmt ∧
      fmt.parser.entry input pick parse = some A.family.source)
    (declared : A.family.reading.relations = relations A.family.source) :
    let d := p.val.focus
    let data := d.proof.uses.map Visit.offer
    (∃ h batch, familiesAt specification input pick relations h = some batch ∧
      (parse,A.family) ∈ batch) ∧
    ∃ k, ∀ n ≥ k,
      (d.proof.proof,d.last,data) ∈ A.family.search A.provider d.proof.ask d.first n ∧
      (A.family.replay A.provider d.proof.ask d.first d.proof.proof d.last data).run n := by
  have tr := (A.family.issued_iff ..).mp (active p)
  refine ⟨?_,(A.family.cofinal ..).mp tr⟩
  obtain ⟨proof,ordered⟩ := tr
  let d := p.val.focus
  obtain ⟨h,batch,listed,seen,_⟩ := (typed_from_source A.provider specification input pick
    relations parse A.family d.proof.ask d.first d.proof.proof d.last
    (d.proof.uses.map Visit.offer)).mpr
      ⟨parsed,declared,proof,congrArg (List.map Visit.offer) ordered⟩
  exact ⟨h,batch,listed,seen⟩

def choices : Stage ⥤ Type where
  obj A := List A.family.Use
  map f := TypeCat.ofHom f.select

def instructions : Stage ⥤ Type where
  obj _ := List Instruction
  map f := TypeCat.ofHom (List.map (image f.syntaxMap))
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro xs
    change List.map (image (Arrow.identity A).syntaxMap) xs = xs
    refine Eq.trans ?_ (List.map_id xs)
    exact List.map_congr_left (fun d _ => image_id A.family A.provider d)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro xs
    change List.map (image (f.syntaxMap.comp g.syntaxMap)) xs =
      (List.map (image f.syntaxMap) xs).map (image g.syntaxMap)
    rw [List.map_map]
    exact List.map_congr_left (fun d _ => image_comp f.syntaxMap g.syntaxMap d)

def resolve : choices ⟶ instructions where
  app A := TypeCat.ofHom A.family.word
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun xs =>
    (matches_iff ..).mp (f.legal xs)

def selected (side : Side) : events side ⟶ choices where
  app _ := TypeCat.ofHom fun p => p.val.focus.proof.uses
  naturality _ _ _ := rfl

def resolved (side : Side) : events side ⟶ instructions :=
  selected side ≫ resolve

/-- Every checked firing is an event at the root of any frame policy. -/
def atRoot (j : ContextualReduction.Judgment) (s : Pattern) (w : ReferenceStep.Witness)
    (t : Pattern) (xs : List A.family.Use) (h : A.family.Issued A.provider j s w t xs) :
    Checked A := by
  let e : Event A := ⟨j,s,[],⟨[],s,⟨j,w,xs⟩,t⟩,t⟩
  refine ⟨e,?_⟩
  obtain ⟨tr,_⟩ := (A.family.issued_iff ..).mp h
  have typed := TypedOccurrences.Step.typed (step := ⟨tr⟩)
  exact ⟨typed.1,typed.2,.root ⟨rfl,h⟩⟩

noncomputable section

variable {X Y : IndDiagram Stage} {side : Side} {D : Stage ⥤ Type}
  (read : events side ⟶ D)

def observe (X : IndDiagram Stage) : (span side).Event X → colimit (X.F ⋙ D) :=
  realize (canonical _) (canonical _) read X

theorem observe_at (i : X.I) (p : (events side).obj (X.F.obj i)) :
    observe read X ((span side).atStage X i p) =
      colimit.ι (X.F ⋙ D) i (read.app _ p) :=
  ConcreteCategory.congr_hom (ι_realize (canonical _) (canonical _) read X i) p

def sequence {x y} (p : (span side).History X x y) :=
  (p.sites _).map (observe read X)

def carry (D : Stage ⥤ Type) (f : X.value ⟶ Y.value) :
    colimit (X.F ⋙ D) → colimit (Y.F ⋙ D) := descend D (canonical _ X) (canonical _ Y) f

theorem natural (f : X.value ⟶ Y.value) (p : (span side).Event X) :
    observe read Y ((span side).carry f p) = carry D f (observe read X p) :=
  ConcreteCategory.congr_hom (IndDiagram.realize_natural (canonical _) (canonical _) read f) p

theorem chronology (f : X.value ⟶ Y.value) {x y} (p : (span side).History X x y) :
    sequence read ((span side).carryPath f p) = (sequence read p).map (carry D f) := by
  unfold sequence
  erw [EventSpan.sites_carryPath,List.map_map,List.map_map]
  exact List.map_congr_left (fun e _ => natural read f e)

theorem reindex_iff (e : X.value ≅ Y.value) {x y u v}
    (p : (span side).History X x y) (q : (span side).History X u v) :
    sequence read ((span side).carryPath e.hom p) = sequence read ((span side).carryPath e.hom q) ↔
      sequence read p = sequence read q := by
  rw [chronology,chronology]
  have inj := (IndDiagram.descendIso D (canonical _ X) (canonical _ Y) e).toEquiv.injective
  exact ⟨fun h => List.map_injective_iff.mpr inj h,congrArg _⟩

theorem equal_at {i : X.I} (p q : (events side).obj (X.F.obj i)) :
    observe read X ((span side).atStage X i p) = observe read X ((span side).atStage X i q) ↔
      ∃ k, ∃ u : i ⟶ k, read.app _ ((events side).map (X.F.map u) p) =
        read.app _ ((events side).map (X.F.map u) q) := by
  erw [observe_at,observe_at,Types.FilteredColimit.isColimit_eq_iff' (colimit.isColimit (X.F ⋙ D))]
  refine exists_congr fun k => exists_congr fun u => ?_
  exact iff_of_eq (congrArg₂ Eq
    (ConcreteCategory.congr_hom (read.naturality (X.F.map u)) p).symm
    (ConcreteCategory.congr_hom (read.naturality (X.F.map u)) q).symm)

/-- Test an ind-morphism on pairs of checked occurrences at a single
source stage. Every representative counts, including later ones. -/
def Reflects (f : X.value ⟶ Y.value) :=
  ∀ {i : X.I} {j : Y.I} {a : X.F.obj i ⟶ Y.F.obj j}, Represents f i j a →
    ∀ p q, read.app _ ((events side).map a p) = read.app _ ((events side).map a q) →
    ∃ k, ∃ u : i ⟶ k, read.app _ ((events side).map (X.F.map u) p) =
      read.app _ ((events side).map (X.F.map u) q)

theorem reflects_iff (f : X.value ⟶ Y.value) :
    Reflects read f ↔ ∀ p q,
      observe read Y ((span side).carry f p) = observe read Y ((span side).carry f q) →
        observe read X p = observe read X q := by
  constructor
  · intro test p q eq
    obtain ⟨i,a,rfl⟩ := (span side).representative X p
    obtain ⟨j,b,rfl⟩ := (span side).representative X q
    obtain ⟨k,u,v,_⟩ := IsFilteredOrEmpty.cocone_objs i j
    have rebase {i : X.I} (u : i ⟶ k) (p : (events side).obj (X.F.obj i)) :
        (span side).atStage X k ((events side).map (X.F.map u) p) = (span side).atStage X i p :=
      ConcreteCategory.congr_hom (colimit.w (X.F ⋙ events side) u) p
    erw [← rebase u a,← rebase v b] at eq ⊢
    obtain ⟨l,m,rep⟩ := IndDiagram.exists_rep f k
    erw [EventSpan.carry_at _ rep,EventSpan.carry_at _ rep,equal_at] at eq
    obtain ⟨n,w,hit⟩ := eq
    apply (equal_at read _ _).mpr
    apply test (rep.post w)
    rw [(events side).map_comp]
    exact hit
  · intro all i j a rep p q h
    apply (equal_at read _ _).mp
    apply all
    erw [EventSpan.carry_at _ rep,EventSpan.carry_at _ rep,observe_at,observe_at]
    exact congrArg (colimit.ι (Y.F ⋙ D) j) h

/-- Two histories may have different endpoints and proof trees. Only
the requested observation is compared in each position. -/
theorem histories_iff (f : X.value ⟶ Y.value) :
    Reflects read f ↔ ∀ x y u v (p : (span side).History X x y) (q : (span side).History X u v),
      sequence read ((span side).carryPath f p) = sequence read ((span side).carryPath f q) →
        sequence read p = sequence read q := by
  rw [reflects_iff]
  constructor
  · intro all x y u v p q same
    unfold sequence at *
    erw [EventSpan.sites_carryPath,EventSpan.sites_carryPath,List.map_map,List.map_map] at same
    generalize p.sites _ = xs at *
    generalize q.sites _ = ys at *
    clear p q
    induction xs generalizing ys with
    | nil => cases ys with
      | nil => rfl
      | cons => cases same
    | cons a xs ih =>
      cases ys with
      | nil => cases same
      | cons b ys =>
        obtain ⟨head,tail⟩ := List.cons.inj same
        exact congrArg₂ List.cons (all a b head) (ih ys tail)
  · intro all p q eq
    let single (e : (span side).Event X) : (span side).History X
        ((span side).boundary X e).1 ((span side).boundary X e).2 :=
      .cons (site := e) ⟨rfl⟩ (.nil _)
    have yes := all _ _ _ _ (single p) (single q)
    unfold sequence at yes
    erw [EventSpan.sites_carryPath,EventSpan.sites_carryPath] at yes
    exact (List.cons.inj (yes (congrArg (fun z => [z]) eq))).1

def compiledEvent (X : IndDiagram Stage) : (span .source).Event X ≃ (span .program).Event X :=
  (realizeIso (canonical _) (canonical _) comparison X).toEquiv

theorem same_reading (p : (span .source).Event X) (data : events .program ⟶ D) :
    observe data X (compiledEvent X p) = observe (comparison.hom ≫ data) X p := by
  obtain ⟨i,q,rfl⟩ := (span .source).representative X p
  have here : compiledEvent X ((span .source).atStage X i q) =
      (span .program).atStage X i (comparison.hom.app _ q) :=
    ConcreteCategory.congr_hom (ι_realize (canonical _) (canonical _) comparison.hom X i) q
  erw [here,observe_at,observe_at]
  rfl

def atEvent (p : Checked A) := A.family.word p.val.focus.proof.uses

theorem mapped (f : A ⟶ B) (p : Checked A) :
    atEvent ((events .program).map f p) = (atEvent p).map (image f.syntaxMap) :=
  (matches_iff ..).mp (f.legal _)

/-- This test checks the actual body and all formation fields at every
visit, including repeated uses of one ordinal. Only collisions caused by
receiving arrows matter. The sender may require a later stage to exhibit
the corresponding equality. -/
theorem instructions_iff (f : X.value ⟶ Y.value) :
    (∀ {i : X.I} {j : Y.I} {a : X.F.obj i ⟶ Y.F.obj j}, Represents f i j a →
      ∀ p q : Checked (X.F.obj i),
        (atEvent p).map (image a.syntaxMap) = (atEvent q).map (image a.syntaxMap) →
        ∃ k, ∃ u : i ⟶ k,
          (atEvent p).map (image (X.F.map u).syntaxMap) =
          (atEvent q).map (image (X.F.map u).syntaxMap)) ↔
    ∀ x y u v (p : (span .program).History X x y) (q : (span .program).History X u v),
      sequence (resolved .program) ((span .program).carryPath f p) =
        sequence (resolved .program) ((span .program).carryPath f q) →
      sequence (resolved .program) p = sequence (resolved .program) q := by
  rw [← histories_iff]
  have eq {A B : Stage} (a : A ⟶ B) (p : Checked A) :
      (resolved .program).app B ((events .program).map a p) =
        (atEvent p).map (image a.syntaxMap) := mapped a p
  unfold Reflects
  simp only [eq]
  exact Iff.rfl

#print axioms origin
#print axioms chronology
#print axioms reindex_iff
#print axioms histories_iff
#print axioms same_reading
#print axioms instructions_iff

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family
