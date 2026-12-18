module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyMapReplay
public import Mettapedia.GSLT.Compilation.Correctness.FamilyConversionInd

/-!
# Replaying intermediate proofs along a route

A composite translation can identify two terms that are still distinct
at the middle stage. Consequently a proof sent through two maps must
have an admissible intermediate image. Once it has one, the attainable
final records are exactly those of the direct composite.

Two representatives of an ind-morphism at one origin have a common
continuation. They then transport the supplied proof to the same set of
checked records, with one persistent image common to both searches.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.MapReplay

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.OSLF.MeTTaIL Syntax
open ContextualReduction (Judgment)
open ResolvedCollections (Visit)
open Conversion (Record Observed)

variable {A B C : Stage} (f : SyntaxMap A B) (g : SyntaxMap B C)
  (j : Judgment) (s : Pattern) (x : Record A)

def via (n : ℕ) :=
  (run f j s x n).flatMap fun y => run g (question f.symbols j) (f.term s) y n

theorem send_comp (ys : List B.family.Use) (zs : List C.family.Use) :
    send g (send f x ys) zs = send (f.comp g) x zs := by
  unfold send
  rw [f.term_comp,f.term_comp,f.term_comp,f.rules.composition]
  rfl

variable {f g j s x} {y : Record B} {z : Record C}

theorem Image.next_iff (previous : Image f j s x y) :
    Image g (question f.symbols j) (f.term s) y z ↔ Image (f.comp g) j s x z := by
  obtain ⟨xs,ys,read,aligned,rfl⟩ := previous.choices
  constructor
  · intro step
    obtain ⟨vs,zs,seen,matched,rfl⟩ := step.choices
    have order : vs.map Visit.offer = ys.map Visit.offer := seen
    obtain rfl := B.family.decoded.mp order
    refine ⟨previous.source,?_,?_,xs,zs,read,Matches.comp _ _ _ _ aligned matched,
      (send_comp ..).symm⟩
    · rw [f.term_comp,f.term_comp]
      exact step.before
    · rw [f.term_comp,f.term_comp]
      exact step.after
  · intro direct
    obtain ⟨us,zs,seen,matched,rfl⟩ := direct.choices
    obtain rfl := A.family.decoded.mp (read.trans seen.symm)
    have next : Matches g ys zs := by
      rw [matches_iff,(matches_iff ..).mp matched,(matches_iff ..).mp aligned,List.map_map]
      exact List.map_congr_left (fun d _ => image_comp f g d)
    refine ⟨previous.received,?_,?_,ys,zs,rfl,next,send_comp ..⟩
    · have h := direct.before
      rw [f.term_comp,f.term_comp] at h
      exact h
    · have h := direct.after
      rw [f.term_comp,f.term_comp] at h
      exact h

theorem via_iff :
    (∃ n, z ∈ via f g j s x n) ↔
      (∃ y, Image f j s x y) ∧ Image (f.comp g) j s x z := by
  constructor
  · rintro ⟨n,here⟩
    obtain ⟨y,h,k⟩ := List.mem_flatMap.mp here
    exact ⟨⟨y,sound h⟩,(sound h).next_iff.mp (sound k)⟩
  · rintro ⟨⟨y,h⟩,final⟩
    obtain ⟨m,left⟩ := h.eventually
    obtain ⟨n,right⟩ := (h.next_iff.mpr final).eventually
    exact ⟨max m n,List.mem_flatMap.mpr ⟨y,left _ (Nat.le_max_left ..),right _ (Nat.le_max_right ..)⟩⟩

theorem recurs (hit : ∃ n, z ∈ via f g j s x n) :
    ∃ k, ∀ n ≥ k, z ∈ via f g j s x n := by
  obtain ⟨⟨y,h⟩,final⟩ := via_iff.mp hit
  obtain ⟨m,left⟩ := h.eventually
  obtain ⟨n,right⟩ := (h.next_iff.mpr final).eventually
  exact ⟨max m n,fun t le => List.mem_flatMap.mpr
    ⟨y,left t ((Nat.le_max_left ..).trans le),right t ((Nat.le_max_right ..).trans le)⟩⟩

theorem through (a : A ⟶ B) (b : B ⟶ C) (safe : Conversion.supported a)
    (ok : Observed A j s x) :
    (∃ n, z ∈ via a.syntaxMap b.syntaxMap j s x n) ↔ Image (a ≫ b).syntaxMap j s x z := by
  obtain ⟨_,_,n,seen⟩ := selected a safe ok
  exact via_iff.trans (and_iff_right ⟨_,sound (seen n le_rfl)⟩)

/-- A local replay also appears in forward search. From one common
bound onward, the compiled tables execute that very record. -/
theorem Image.executes (ok : Image f j s x y) :
    let query := question f.symbols j
    let input := f.term s
    ∃ k, ∀ n ≥ k, y ∈ run f j s x n ∧ y ∈ Conversion.answers B query input n ∧
      (Conversion.replay B query input y).run n ∧
      Conversion.Executed B query input y
        (ResolvedEquations.level B.family.source.literals B.family.reading n) := by
  obtain ⟨h,visible⟩ := ok.eventually
  obtain ⟨D,support⟩ := Conversion.finite_support ok.received
  obtain ⟨l,large⟩ := ResolvedEquations.sufficient _ _ D
  obtain ⟨k,live⟩ := Conversion.observed_iff.mp ok.received
  refine ⟨max (max h l) k,fun n le => ?_⟩
  obtain ⟨found,seen⟩ := live n (by omega)
  exact ⟨visible n (by omega),found,seen,support _ (large n (by omega))⟩

section Diagram

open Conversion (Language Receipt confirmed ask)
open IndexedOperational.OperationalColimits (inject transport transport_inject)

variable {X Y : IndDiagram Language} {m : X.value ⟶ Y.value} {i : X.I} {u v : Y.I}
  {a : X.F.obj i ⟶ Y.F.obj u} {b : X.F.obj i ⟶ Y.F.obj v}

def along (a : X.F.obj i ⟶ Y.F.obj u) {k : Y.I} (g : u ⟶ k) :=
  via a.hom.syntaxMap (Y.F.map g).hom.syntaxMap

theorem at_leg {p q : Point (X.F.obj i).obj} (rep : Represents m i u a) (r : Receipt p q) :
    let start := point a.hom p
    let finish := point a.hom q
    (transport Conversion.program m).mapTerm (inject _ i p) = inject _ u start ∧
    (transport Conversion.program m).mapTerm (inject _ i q) = inject _ u finish ∧
    ∃ xs, decode _ r.record = some xs ∧
      let record := Conversion.translate a.hom r.record (a.hom.select xs)
      ∃ k, ∀ n ≥ k, record ∈ run a.hom.syntaxMap (ask p q) p.val.term r.record n ∧
        confirmed start finish record n := by
  obtain ⟨context,last,_,_,proof⟩ := r.persists r.bound le_rfl
  have source := ResolvedSteps.reflected _ _ _ _ _ _ _ _ proof
  obtain ⟨xs,read,h,visible⟩ := selected a.hom a.property source
  obtain ⟨k,checked⟩ := (sound (visible h le_rfl)).executes
  refine ⟨transport_inject Conversion.program rep p,transport_inject Conversion.program rep q,
    xs,read,k,fun n le => ?_⟩
  have sc : Conversion.scope (point a.hom p) (point a.hom q) :=
    ⟨congrArg (fun t => t.map a.hom.syntaxMap.symbols) context.1,
     congrArg (FormationImages.types a.hom.syntaxMap.symbols) context.2⟩
  obtain ⟨hit,found,seen,executes⟩ := checked n le
  exact ⟨hit,sc,congrArg a.hom.syntaxMap.term last,found,seen,executes⟩

/-- An arbitrary ind-morphism has a representative at which the
given receipt is eventually returned by the local checker. -/
theorem lifts (m : X.value ⟶ Y.value) {p q : Point (X.F.obj i).obj} (r : Receipt p q) :
    ∃ (u : Y.I) (a : X.F.obj i ⟶ Y.F.obj u), Represents m i u a ∧
      ∃ out : Receipt (point a.hom p) (point a.hom q),
        ∀ n ≥ out.bound, out.record ∈ run a.hom.syntaxMap (ask p q) p.val.term r.record n := by
  obtain ⟨u,a,rep⟩ := IndDiagram.exists_rep m i
  obtain ⟨_,_,_,_,k,yes⟩ := at_leg rep r
  exact ⟨u,a,rep,⟨_,k,fun n le => (yes n le).2⟩,fun n le => (yes n le).1⟩

theorem common_record (first : Represents m i u a) (second : Represents m i v b)
    {r : Record (X.F.obj i).obj} (ok : Observed (X.F.obj i).obj j s r) :
    ∃ (k : Y.I) (p : u ⟶ k) (q : v ⟶ k),
      a ≫ Y.F.map p = b ≫ Y.F.map q ∧
      (∀ z, (∃ n, z ∈ along (X := X) (Y := Y) a p j s r n) ↔
        ∃ n, z ∈ along (X := X) (Y := Y) b q j s r n) ∧
      ∃ z N, ∀ n ≥ N,
        z ∈ along (X := X) (Y := Y) a p j s r n ∧ z ∈ along (X := X) (Y := Y) b q j s r n := by
  obtain ⟨k,p,q,same⟩ := (IndDiagram.eq_iff Y a b).mp (first.trans second.symm)
  have left (z) := through (z := z) a.hom (Y.F.map p).hom a.property ok
  have right (z) := through (z := z) b.hom (Y.F.map q).hom b.property ok
  change ∀ z, _ ↔ Image (a ≫ Y.F.map p).hom.syntaxMap j s r z at left
  change ∀ z, _ ↔ Image (b ≫ Y.F.map q).hom.syntaxMap j s r z at right
  rw [same] at left
  refine ⟨k,p,q,same,fun z => (left z).trans (right z).symm,?_⟩
  obtain ⟨xs,_,n,hit⟩ := selected (b ≫ Y.F.map q).hom (b ≫ Y.F.map q).property ok
  have direct := sound (hit n le_rfl)
  obtain ⟨j1,one⟩ := recurs ((left _).mpr direct)
  obtain ⟨j2,two⟩ := recurs ((right _).mpr direct)
  exact ⟨_,max j1 j2,fun n le => ⟨one n ((Nat.le_max_left ..).trans le),
    two n ((Nat.le_max_right ..).trans le)⟩⟩

end Diagram

#print axioms via_iff
#print axioms Image.executes
#print axioms at_leg
#print axioms lifts
#print axioms common_record

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.MapReplay
