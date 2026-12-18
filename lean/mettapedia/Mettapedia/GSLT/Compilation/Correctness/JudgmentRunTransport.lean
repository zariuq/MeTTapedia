module

public import Mettapedia.GSLT.Compilation.Correctness.PresentedJudgmentRun

/-!
# Transporting mixed queries along ind-morphisms

The source and target can have unrelated indexing categories. A caller
chooses one representative of the ind-morphism per origin in the request.
The resulting comparison, sequent and reduction queries are ordinary
inputs to the receiving search. All alternatives representing the same
map have the same verdict. An isomorphism also reflects success.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents mapDiagram mapHom mapHomIso)

namespace ContextualPresentation

open InferenceTheory (ambient inject transport transport_inject)

universe v

/-- An isomorphism can be inverted on an entire list of hypotheses
even if its individual representing arrows have no inverses. -/
theorem provable_iff {X Y : IndDiagram ContextualPresentation}
    (e : X.value ≅ Y.value) {V : Type v}
    (s : V → X.I) (t : V → Y.I) (a : ∀ v, X.F.obj (s v) ⟶ Y.F.obj (t v))
    (rep : ∀ v, Represents e.hom (s v) (t v) (a v))
    (facts : ∀ v, (X.F.obj (s v)).Fact) (ps : List V) (x : V) :
    Provable X s facts ps x ↔ Provable Y t (fun v => (a v).judgment (facts v)) ps x := by
  refine ⟨carries e.hom s t a rep facts ps x,?_⟩
  let d := mapHomIso source e
  let before := fun v => occurrence X (s v) (facts v)
  let after := fun v => occurrence Y (t v) ((a v).judgment (facts v))
  have undo (v) : (transport d.inv).map (after v) = before v := by
    have act : (transport d.hom).map (before v) = after v :=
      transport_inject ((rep v).map source) (facts v,())
    rw [← act]
    exact congrArg (fun g : ambient (X.F ⋙ source) ⟶ ambient (X.F ⋙ source) => g.map (before v))
      (IndDiagram.descendIso (𝟭 _) (InferenceTheory.realization (mapDiagram source X))
        (InferenceTheory.realization (mapDiagram source Y)) d).hom_inv_id
  intro valid
  have yes := FilteredSequents.map_hypotheses (transport d.inv) (ps.map after) valid
  have align : (ps.map after).map (transport d.inv).map = ps.map before := by
    erw [List.map_map,show (transport d.inv).map ∘ after = before from funext undo]
    rfl
  erw [align] at yes
  exact Eq.mp (congrArg ((ambient (X.F ⋙ source)).Derives (· ∈ ps.map before)) (undo x)) yes

end ContextualPresentation

namespace JudgmentReduction.Request

open JudgmentReduction.Realization (computation observation_iff)
open IndexedOperational.OperationalColimits (inject transport transport_inject inverse_term)
open ContextualPresentation (DecidableNames)

variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {F : I ⥤ JudgmentReduction} {G : J ⥤ JudgmentReduction}
  {S : Finset I} {T : Finset J} (q : Request F S)
  (atSite : S → T) (leg : ∀ s, F.obj s.val ⟶ G.obj (atSite s).val)

def moveTerm (x : LocalTerm F S) : LocalTerm G T :=
  ⟨atSite x.1,(leg x.1).value x.2⟩

def moveFact (x : LocalFact F S) : LocalFact G T :=
  ⟨atSite x.1,(leg x.1).hom.judgment x.2⟩

def map : Request G T where
  comparisons := q.comparisons
  pair i :=
    let b := q.pair i
    .mk b.domain (atSite b.left) (atSite b.right) (b.first ≫ leg b.left) (b.second ≫ leg b.right)
  basis := q.basis
  sequents := q.sequents
  hypotheses i := (q.hypotheses i).map (moveFact atSite leg)
  conclusion i := moveFact atSite leg (q.conclusion i)
  observations := q.observations
  first i := moveTerm atSite leg (q.first i)
  last i := moveTerm atSite leg (q.last i)
  query := q.query

variable [DecidableEq I] [DecidableEq J]
  (P : PresentedRoutes.Presentation I) (freeP : P.Free) (certP : P.Supported) (src : P.Respects F)
  (Q : PresentedRoutes.Presentation J) (freeQ : Q.Free) (certQ : Q.Supported) (dst : Q.Respects G)

local notation "X" => P.diagram freeP certP F src
local notation "Y" => Q.diagram freeQ certQ G dst

abbrev RepresentsAt (f : (X).value ⟶ (Y).value) :=
  ∀ s : S, Represents f (P.project.obj s.val) (Q.project.obj (atSite s).val) (leg s)

theorem carries (f : (X).value ⟶ (Y).value)
    (rep : RepresentsAt atSite leg P freeP certP src Q freeQ certQ dst f)
    (given : q.holds P freeP certP src) : (q.map atSite leg).holds Q freeQ certQ dst := by
  obtain ⟨same,proof,obs⟩ := given
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · have eq := congrArg (· ≫ f) (same i)
    unfold PresentedRoutes.Presentation.Pair.agrees at eq ⊢
    dsimp only [map]
    unfold RepresentsAt Represents at rep
    rw [Functor.map_comp,Functor.map_comp]
    erw [Category.assoc,Category.assoc,rep,rep]
    erw [Category.assoc,Category.assoc] at eq
    exact eq
  · let action := mapHom forgetReduction f
    let s (j : LocalFact F S) := P.project.obj j.1.val
    let t (j : LocalFact F S) := Q.project.obj (atSite j.1).val
    have yes := ContextualPresentation.carries action s t
      (fun j => (leg j.1).hom) (fun j => (rep j.1).map forgetReduction)
      (fun j => j.2) (q.hypotheses i) (q.conclusion i) (proof i)
    unfold ContextualPresentation.Provable at yes ⊢
    dsimp only [map]
    rw [List.map_map]
    exact yes
  · apply (observation_iff Y _ _ _).mpr
    have yes := (q.query i).carry (transport compiled f)
      ((observation_iff X _ _ _).mp (obs i))
    exact Eq.mp (congrArg₂ ((q.query i).holds (JudgmentReduction.Realization.output Y))
      (transport_inject compiled (rep (q.first i).1) (q.first i).2)
      (transport_inject compiled (rep (q.last i).1) (q.last i).2)) yes

/-- Reindexing through any isomorphism of ind-objects reflects
success, without requiring the chosen stage maps to be injective. -/
theorem iso_iff (e : (X).value ≅ (Y).value)
    (rep : RepresentsAt atSite leg P freeP certP src Q freeQ certQ dst e.hom) :
    q.holds P freeP certP src ↔ (q.map atSite leg).holds Q freeQ certQ dst := by
  refine ⟨q.carries atSite leg P freeP certP src Q freeQ certQ dst e.hom rep,?_⟩
  rintro ⟨same,proof,obs⟩
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · have eq := same i
    unfold PresentedRoutes.Presentation.Pair.agrees at eq ⊢
    dsimp only [map] at eq
    unfold RepresentsAt Represents at rep
    rw [Functor.map_comp,Functor.map_comp] at eq
    erw [Category.assoc,Category.assoc,rep,rep] at eq
    apply (cancel_mono e.hom).mp
    erw [Category.assoc,Category.assoc]
    exact eq
  · let action := mapHomIso forgetReduction e
    let s (j : LocalFact F S) := P.project.obj j.1.val
    let t (j : LocalFact F S) := Q.project.obj (atSite j.1).val
    apply (ContextualPresentation.provable_iff action s t
      (fun j => (leg j.1).hom) (fun j => (rep j.1).map forgetReduction)
      (fun j => j.2) (q.hypotheses i) (q.conclusion i)).mpr
    have result := proof i
    unfold ContextualPresentation.Provable at result ⊢
    dsimp only [map] at result
    rw [List.map_map] at result
    exact result
  · apply (observation_iff X _ _ _).mpr
    have yes := (q.query i).carry (transport compiled e.inv)
      ((observation_iff Y _ _ _).mp (obs i))
    have back (x : LocalTerm F S) :
        (transport compiled e.inv).mapTerm
          (inject (computation Y) (Q.project.obj (atSite x.1).val) ((leg x.1).value x.2)) =
        inject (computation X) (P.project.obj x.1.val) x.2 :=
      (congrArg (transport compiled e.inv).mapTerm
        (transport_inject compiled (rep x.1) x.2).symm).trans (inverse_term compiled e _)
    exact Eq.mp (congrArg₂ ((q.query i).holds (JudgmentReduction.Realization.output X))
      (back (q.first i)) (back (q.last i))) yes

variable (p : ∀ i, (F.obj i).Reader) (names : ∀ i, DecidableNames (F.obj i).language)
  (p' : ∀ j, (G.obj j).Reader) (names' : ∀ j, DecidableNames (G.obj j).language)
  (origins : List I) (ne : origins ≠ []) (gens : List Nat)
  (good : P.Inside origins.toFinset gens)
  (dest : List J) (nonempty : dest ≠ []) (edges : List Nat)
  (inside : Q.Inside dest.toFinset edges)
  (request : Request F origins.toFinset)
  (site : ↥origins.toFinset → ↥dest.toFinset)
  (image : ∀ s, F.obj s.val ⟶ G.obj (site s).val)

include good inside in
theorem search_iso (e : (X).value ≅ (Y).value)
    (rep : RepresentsAt site image P freeP certP src Q freeQ certQ dst e.hom) :
    (∃ n, search p names P origins ne gens request n = true) ↔
      ∃ n, search p' names' Q dest nonempty edges (request.map site image) n = true :=
  (colimit_iff p names P freeP certP src origins ne gens good request).trans
    ((request.iso_iff site image P freeP certP src Q freeQ certQ dst e rep).trans
      (colimit_iff p' names' Q freeQ certQ dst dest nonempty edges inside _).symm)

include inside in
theorem search_carries (f : (X).value ⟶ (Y).value)
    (rep : RepresentsAt site image P freeP certP src Q freeQ certQ dst f)
    (given : request.holds P freeP certP src) :
    ∃ n, search p' names' Q dest nonempty edges (request.map site image) n = true :=
  (colimit_iff p' names' Q freeQ certQ dst dest nonempty edges inside _).mpr
    (request.carries site image P freeP certP src Q freeQ certQ dst f rep given)

#print axioms search_carries
#print axioms search_iso

#print axioms carries

end JudgmentReduction.Request
end Mettapedia.GSLT.Compilation.Correctness
