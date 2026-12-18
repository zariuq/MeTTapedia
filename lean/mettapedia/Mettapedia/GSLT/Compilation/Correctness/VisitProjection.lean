module

public import Mettapedia.GSLT.Compilation.Correctness.VisitPolicies

/-!
# When the erased record is a raw executable occurrence

A typed observation always gives a record of the proof and endpoint
terms with the sort and formation choices forgotten. A raw program
can realize that record precisely when it can replay the transported
record at some stage of the same filtered presentation. This is a
positive test. A current inability to recover the carrier cannot
decide failure throughout the diagram.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed.Event

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (canonical realize ι_realize descend realize_natural)
open Structural.Event (executed)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Control (SortedSelection)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address Selector)

def ordinary := underlying ⋙ executed.events

def discard : ordinary ⟶ underlying ⋙ records where
  app _ := TypeCat.ofHom fun p => p.val
  naturality _ _ _ := rfl

noncomputable section

variable (X : IndDiagram System)

abbrev Ordinary := colimit (X.F ⋙ ordinary)

def certificate (i : X.I) (p : ordinary.obj (X.F.obj i)) : Ordinary X :=
  colimit.ι (X.F ⋙ ordinary) i p

def recordOf : Ordinary X → Raw X :=
  realize (canonical _) (canonical _) discard X

theorem certificate_at (i : X.I) (p : ordinary.obj (X.F.obj i)) :
    recordOf X (certificate X i p) =
      colimit.ι (X.F ⋙ underlying ⋙ records) i (discard.app _ p) :=
  ConcreteCategory.congr_hom (ι_realize (canonical _) (canonical _) discard X i) p

theorem injective : Function.Injective (recordOf X) := by
  intro u v
  obtain ⟨i,p,rfl⟩ : ∃ i p, certificate X i p = u :=
    Types.jointly_surjective _ (colimit.isColimit (X.F ⋙ ordinary)) u
  obtain ⟨j,q,rfl⟩ : ∃ j q, certificate X j q = v :=
    Types.jointly_surjective _ (colimit.isColimit (X.F ⋙ ordinary)) v
  rw [certificate_at,certificate_at,Types.FilteredColimit.colimit_eq_iff]
  rintro ⟨k,a,b,eq⟩
  exact (Types.FilteredColimit.colimit_eq_iff (X.F ⋙ ordinary)).mpr
    ⟨k,a,b,Subtype.ext eq⟩

def realizable (p : Checked X) := ∃ q, recordOf X q = projectRaw X p

theorem realizable_iff {i : X.I} (p : emitted.obj (X.F.obj i)) :
    realizable X (submitted X i p) ↔
      ∃ j, ∃ f : i ⟶ j, Structural.Event.program (X.F.obj j).stage
        (emitted.map (X.F.map f) p).val.raw := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨j,r,rfl⟩ : ∃ j r, certificate X j r = q :=
      Types.jointly_surjective _ (colimit.isColimit (X.F ⋙ ordinary)) q
    rw [certificate_at,raw_at,Types.FilteredColimit.colimit_eq_iff] at h
    obtain ⟨k,a,b,same⟩ := h
    refine ⟨k,b,?_⟩
    have eq : (ordinary.map (X.F.map a) r).val = (emitted.map (X.F.map b) p).val.raw := same
    rw [← eq]
    exact (ordinary.map (X.F.map a) r).property
  · rintro ⟨j,a,h⟩
    let r : ordinary.obj (X.F.obj j) := ⟨_,h⟩
    refine ⟨certificate X j r,?_⟩
    rw [certificate_at,raw_at,Types.FilteredColimit.colimit_eq_iff]
    refine ⟨j,𝟙 j,a,?_⟩
    rw [(X.F ⋙ underlying ⋙ records).map_id]
    rfl

variable {X} {Y : IndDiagram System}

theorem later_realizable (f : X.value ⟶ Y.value) (p : Checked X) (h : realizable X p) :
    realizable Y (move f p) := by
  obtain ⟨q,same⟩ := h
  refine ⟨descend ordinary (canonical _ X) (canonical _ Y) f q,?_⟩
  rw [raw_natural,← same]
  exact ConcreteCategory.congr_hom (realize_natural (canonical _) (canonical _) discard f) q

end

/-- These addresses never inspect a cut or its unit. -/
def withinMember (p : Address) : Bool :=
  p.all fun s => match s with
    | .group .. | .segment .. => false
    | .argument .. | .port .. | .consume .. | .keep .. => true

variable {A : Stage}

theorem shorter {s : Selector} {xs : Address} (h : withinMember (s :: xs)) : withinMember xs := by
  simp only [withinMember,List.all_cons,Bool.and_eq_true] at h
  exact h.2

theorem keep_member (full : A.places = ContextualReduction.compatible A.definition)
    {i x a y p} (seen : SortedSelection (frames A) (Label.stated (A := installed A)) i x a y p)
    (simple : withinMember a) :
    SortedSelection (retained A) Label.stated i x a y p := by
  induction seen with
  | root h => exact .root h
  | argument ok found _ ih =>
    exact .argument ⟨by rw [full]; rfl,ok⟩ found (ih (shorter simple))
  | port avoid names proofs ok found binder _ len unique fresh _ many ih =>
    have short := (shorter simple)
    exact .port avoid names proofs ⟨⟨_,by rw [full]; rfl⟩,ok⟩ found binder
      (fun ys n u away => many ys n u away short) len unique fresh (ih short)
  | consume ok found _ ih =>
    exact .consume ⟨by rw [full]; rfl,ok⟩ found (ih (shorter simple))
  | keep ok found _ ih =>
    exact .keep ⟨by rw [full]; rfl,ok⟩ found (ih (shorter simple))
  | group | segment => contradiction

theorem project_member (full : A.places = ContextualReduction.compatible A.definition)
    (e : Event (installed A)) (h : e.program) (simple : withinMember e.place) :
    Structural.Event.program A e.raw :=
  project_at A e (keep_member full ((replay_iff e).mp h) simple)

/-- A missing raw unit rules out this particular address, irrespective
of which root proof one might use. -/
theorem missing_carrier {F : System} (e : Event F) {k xs tail codes}
    (collection : e.start = .collection k xs tail) (group : e.place = [.group codes])
    (none : F.stage.places.group () k xs tail = Option.none) :
    ¬ Structural.Event.program F.stage e.raw := by
  intro h
  have observed := h.2.1.erasure
  unfold raw at observed
  dsimp only at observed
  rw [collection,group] at observed
  generalize e.finish = y at observed
  cases observed with
  | group yes => rw [none] at yes; contradiction

#print axioms injective
#print axioms realizable_iff
#print axioms later_realizable
#print axioms project_member
#print axioms missing_carrier

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed.Event
