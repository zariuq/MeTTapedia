module

public import Mettapedia.GSLT.Compilation.Correctness.SignatureInterpretations

/-!
# Shared programs for arbitrary filtered changes of vocabulary

Recording the endpoints of a finite path is insufficient to know
whether that path is expressed in a language. Each intermediate
state must belong to its own declaration alphabet. A chain records
those states and every observed firing. Projection recovers a
history in the very same emitted program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open Control (Alphabet OperationSupport)
open IndexedOperational (OperationalTheory OperationalTranslation)
open PresentedRoutes (ArrowEquality DiagramReader)

open Control.FairOccurrenceEnumeration (Enumerates boundedEndpoints endpoints_enumerate)
open IndexedOperational.OperationalColimits (Test)


open AuthoredCompilation (DeclaredImage)
open IndexedOperational.OperationalColimits (inject theory simultaneous transport transport_inject inverse_term)
open Endpoint (here)

universe v w

variable (A : Stage) (t : DeclaredImage)

inductive Chain : Expression A → Expression A → Type where
  | stop (x) : Chain x x
  | step {x y z : Expression A} :
      (here A).Edge t x.val y.val → Chain y z → Chain x z

variable {A t}

def Chain.history {x y : Expression A} (p : Chain A t x y) :
    (here A).History t x.val y.val :=
  match p with
  | .stop _ => ⟨[],⟨.nil _⟩⟩
  | .step h tail =>
    let past := tail.history
    Sigma.mk (List.cons h.1 past.1) ⟨.cons h.2.down past.2.down⟩

theorem chain_iff (x y : Expression A) :
    (sourceView A).theory.MultiStep x y ↔ Nonempty (Chain A (here A).result x y) := by
  constructor
  · intro path
    refine GSLT.MultiStep.rec (S := (sourceView A).theory)
      (motive := fun x y _ => Nonempty (Chain A (here A).result x y)) ?_ ?_ path
    · exact fun _ => ⟨.stop _⟩
    · intro a b c step _ tail
      obtain ⟨event,edge⟩ := ((here A).fires_iff _ _).mpr step
      exact ⟨.step ⟨event,⟨edge⟩⟩ tail.some⟩
  · rintro ⟨p⟩
    induction p with
    | stop => exact .refl _
    | step h _ rest => exact .step (((here A).fires_iff _ _).mp ⟨_,h.2.down⟩) rest

def Record (A : Stage) (t : DeclaredImage) (x y : Expression A) : Test → Type
  | .reach => Chain A t x y
  | .modulo => Σ z : Expression A, Chain A t x z × Stage.Conversion t z.val y.val
  | q => (here A).Evidence t x.val y.val q

def forgetStates (x y : Expression A) (q : Test) (p : Record A t x y q) :
    (here A).Evidence t x.val y.val q := by
  cases q with
  | same | equivalent | contraction => exact p
  | reach => exact Chain.history p
  | modulo =>
    obtain ⟨z,h,e⟩ := p
    exact ⟨z.val,h.history,e⟩

theorem record_iff (x y : Expression A) (q : Test) :
    q.holds (sourceView A).theory x y ↔ Nonempty (Record A (here A).result x y q) := by
  cases q with
  | same =>
    exact Iff.trans ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩
      ((here A).evidence_iff x.val y.val .same)
  | equivalent => exact (here A).evidence_iff x.val y.val .equivalent
  | contraction => exact (here A).evidence_iff x.val y.val .contraction
  | reach => exact chain_iff x y
  | modulo =>
    constructor
    · rintro ⟨z,path,eq⟩
      obtain ⟨past⟩ := (chain_iff x z).mp path
      obtain ⟨proof⟩ := ((here A).evidence_iff _ y.val .equivalent).mp eq
      exact ⟨⟨z,past,proof⟩⟩
    · rintro ⟨⟨z,past,proof⟩⟩
      exact ⟨z,(chain_iff x z).mpr ⟨past⟩,((here A).evidence_iff _ y.val .equivalent).mpr ⟨proof⟩⟩

variable {E : Type w} (A) (first last : E → Expression A) (tests : E → Test)

def Library :=
  ∃ (t : DeclaredImage) (N : Nat), (∀ n ≥ N, (here A).Offered n t) ∧
    Nonempty (∀ e, Record A t (first e) (last e) (tests e))

theorem library_iff :
    Library A first last tests ↔
      ∀ e, (tests e).holds (sourceView A).theory (first e) (last e) := by
  constructor
  · rintro ⟨t,N,seen,⟨p⟩⟩
    obtain rfl := (here A).offered_eq (seen N le_rfl)
    exact fun e => (record_iff _ _ _).mpr ⟨p e⟩
  · intro h
    obtain ⟨N,high⟩ := AuthoredCompilation.cofinal _ _ _ _ _ (here A).issued
    refine ⟨(here A).result,N,?_,⟨fun e => Classical.choice ((record_iff _ _ _).mp (h e))⟩⟩
    intro n ge
    obtain ⟨batch,seen,member⟩ := high n ge
    exact ⟨batch,seen,member,rfl,rfl⟩

#print axioms chain_iff
#print axioms record_iff
#print axioms library_iff

theorem execution_iff :
    Library A first last tests ↔
      ∀ e, (tests e).holds (targetView A).theory (first e) (last e) := by
  refine (library_iff ..).trans ?_
  exact forall_congr' fun i =>
    ⟨(tests i).carry (agreement A).hom,(tests i).carry (agreement A).inv⟩

variable (X : IndDiagram Object) {V : Type v} [Finite V] [Finite E]
  (origin : V → X.I) (xs : ∀ i, Expression (X.F.obj (origin i)))
  (src dst : E → V)

/-- A finite family of observations has one set of receiving arrows.
Repeated origins share an arrow, regardless of parallel maps in the diagram. -/
def Together :=
  ∃ (j : X.I) (r : ∀ i ∈ Set.range origin, i ⟶ j), Library (X.F.obj j)
    (fun e => (X.F.map (r _ (Set.mem_range_self (src e)))).hom.mapTerm (xs (src e)))
    (fun e => (X.F.map (r _ (Set.mem_range_self (dst e)))).hom.mapTerm (xs (dst e))) tests

theorem issued_iff :
    (∀ e, (tests e).holds (theory (X.F ⋙ original))
      (inject _ (origin (src e)) (xs (src e))) (inject _ (origin (dst e)) (xs (dst e)))) ↔
      Together tests X origin xs src dst := by
  refine (simultaneous (X.F ⋙ original) origin xs src dst tests).trans ?_
  exact exists_congr fun j => exists_congr fun r => (library_iff _ _ _ _).symm

theorem compiled_iff :
    (∀ e, (tests e).holds (theory (X.F ⋙ emitted))
      (inject _ (origin (src e)) (xs (src e))) (inject _ (origin (dst e)) (xs (dst e)))) ↔
      Together tests X origin xs src dst := by
  refine (simultaneous (X.F ⋙ emitted) origin xs src dst tests).trans ?_
  exact exists_congr fun j => exists_congr fun r => (execution_iff _ _ _ _).symm

theorem cofinal_iff {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ X.I) [p.Final] (atSite : V → J)
    (ys : ∀ v, Expression (X.F.obj (p.obj (atSite v)))) :
    Together tests (X.reindex p) atSite ys src dst ↔
      Together tests X (p.obj ∘ atSite) ys src dst := by
  rw [← compiled_iff,← compiled_iff]
  let e := X.reindexIso p
  have arrived (i : V) :
      (transport emitted e.hom).mapTerm
        (inject ((X.reindex p).F ⋙ emitted) (atSite i) (ys i)) =
        inject (X.F ⋙ emitted) (p.obj (atSite i)) (ys i) := by
    have read := transport_inject emitted (X.reindex_rep p (atSite i)) (ys i)
    erw [emitted.map_id] at read
    exact read
  simp only [Function.comp_apply,← arrived]
  refine forall_congr' fun j => ⟨(tests j).carry (transport emitted e.hom),fun hit => ?_⟩
  have back := (tests j).carry (transport emitted e.inv) hit
  rw [inverse_term,inverse_term] at back
  exact back

#print axioms issued_iff
#print axioms compiled_iff
#print axioms cofinal_iff

/-- A receiving interpretation can use different representatives for
different occurrences, even two from one source. The chosen family
of target arrows is then common to the resulting finite support. -/
theorem Together.send {Y : IndDiagram Object}
    (source : Together tests X origin xs src dst)
    (f : X.value ⟶ Y.value) (whereAt : V → Y.I)
    (legs : ∀ i, X.F.obj (origin i) ⟶ Y.F.obj (whereAt i))
    (ok : ∀ i, IndDiagram.Represents f (origin i) (whereAt i) (legs i)) :
    Together tests Y whereAt (fun i => (legs i).hom.mapTerm (xs i)) src dst := by
  refine (compiled_iff _ _ _ _ _ _).mp fun i => ?_
  have edge := ((compiled_iff _ _ _ _ _ _).mpr source) i
  have sent := (tests i).carry (transport emitted f) edge
  erw [transport_inject emitted (ok _),transport_inject emitted (ok _)] at sent
  exact sent

#print axioms Together.send

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature
