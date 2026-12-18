module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSupport

/-!
# Open derivations along arbitrary ind-morphisms

All the selected source arrows can commute as actual interpretations
at the same stage as every requested open proof. The two indexing
categories may be unrelated. No listings of stages, arrows, terms or
rules are required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open FilteredSequents (atStage atLimit_iff continueStage)

universe u v w z

variable (Y : IndDiagram ContextualPresentation) {J : Type u} [Finite J]
  (t : J → Y.I) {V : Type v} {E : Type w} [Finite E]
  (origin : V → J) (fact : ∀ v, (Y.F.obj (t (origin v))).Fact)
  (ps : E → List V) (x : E → V)

/-- The target hypothesis list is transported position by position.
Equal images need not be contracted. -/
def EvidenceAt (k : Y.I) (legs : ∀ j, t j ⟶ k) : Prop :=
  let move (v : V) := (Y.F.map (legs (origin v))).judgment (fact v)
  ∀ e, Open.Witness (Y.F.obj k) ((ps e).map move) (move (x e))

theorem synchronized (goal : (k : Y.I) → (∀ j, t j ⟶ k) → Prop)
    (later : ∀ {k l} (u : ∀ j, t j ⟶ k) (p : k ⟶ l),
      goal k u → goal l (fun j => u j ≫ p)) :
    ((∃ k u, goal k u) ∧ ∀ e, Provable Y (t ∘ origin) fact (ps e) (x e)) ↔
      ∃ k u, goal k u ∧ EvidenceAt Y t origin fact ps x k u := by
  let _ := Fintype.ofFinite J
  let D := Y.F ⋙ source
  let labels : ∀ v, (D.obj (t (origin v))).Judgment := fun v => (fact v,())
  let Q : Option E → (k : Y.I) → (∀ j, t j ⟶ k) → Prop
    | none => goal
    | some e => atStage D t origin labels (ps e) (x e)
  have survives : ∀ e {k l} (u : ∀ j, t j ⟶ k) (p : k ⟶ l),
      Q e k u → Q e l (fun i => u i ≫ p) := by
    rintro (_|e) k l u p
    · exact later u p
    · exact continueStage D t origin labels (ps e) (x e) u p
  have trace (k : Y.I) (u : ∀ i, t i ⟶ k) :
      EvidenceAt Y t origin fact ps x k u ↔ ∀ e, Q (some e) k u := by
    refine forall_congr' fun e => ?_
    rw [Open.witness_iff]
    unfold Open.inputs
    rw [List.map_map]
    exact Iff.rfl
  constructor
  · rintro ⟨c,valid⟩
    have each : ∀ e, ∃ k u, Q e k u := by
      rintro (_|e)
      · exact c
      · exact (atLimit_iff D t origin labels (ps e) (x e)).mp (valid e)
    obtain ⟨k,u,ok⟩ := ListedRepresentatives.together t Q survives each
    exact ⟨k,u,ok none,(trace k u).mpr fun e => ok (some e)⟩
  · rintro ⟨k,u,c,run⟩
    exact ⟨⟨k,u,c⟩,fun e => (atLimit_iff D t origin labels (ps e) (x e)).mpr
      ⟨k,u,(trace k u).mp run e⟩⟩

theorem finite_open (edges : List (Σ i j : J, t i ⟶ t j)) :
    (∀ e, Provable Y (t ∘ origin) fact (ps e) (x e)) ↔
      ∃ (k : Y.I) (u : ∀ j, t j ⟶ k), (∀ e ∈ edges, e.2.2 ≫ u e.2.1 = u e.1) ∧
        EvidenceAt Y t origin fact ps x k u := by
  let _ := Fintype.ofFinite J
  have paths := IndDiagram.routes_for_fragment t edges
  refine (and_iff_right paths).symm.trans ?_
  exact synchronized Y t origin fact ps x (fun _ u => ∀ e ∈ edges, e.2.2 ≫ u e.2.1 = u e.1)
    (fun u p yes e mem => by rw [← Category.assoc,yes e mem])

/-- One actual ind-morphism, given by arbitrary representatives.
All displayed equations between composites are equations of typed
binding templates, judgment templates and caller assignments. -/
theorem mapped_open {X : IndDiagram ContextualPresentation} {I : Type z}
    (s : I → X.I) (atSource : V → I)
    (input : ∀ v, (X.F.obj (s (atSource v))).Fact)
    (valid : ∀ e, Provable X (s ∘ atSource) input (ps e) (x e))
    (f : X.value ⟶ Y.value)
    (target : I → J) (a : ∀ i, X.F.obj (s i) ⟶ Y.F.obj (t (target i)))
    (rep : ∀ i, Represents f (s i) (t (target i)) (a i))
    (arrows : List (Σ i j : I, s i ⟶ s j)) (links : List (Σ i j : J, t i ⟶ t j)) :
    ∃ (k : Y.I) (u : ∀ j, t j ⟶ k),
      ((∀ e ∈ links, e.2.2 ≫ u e.2.1 = u e.1) ∧
       ∀ e ∈ arrows, X.F.map e.2.2 ≫ a e.2.1 ≫ Y.F.map (u (target e.2.1)) =
         a e.1 ≫ Y.F.map (u (target e.1))) ∧
      EvidenceAt Y t (target ∘ atSource) (fun v => (a (atSource v)).judgment (input v)) ps x k u := by
  let _ := Fintype.ofFinite J
  let coherent (k : Y.I) (u : ∀ j, t j ⟶ k) :=
    (∀ e ∈ links, e.2.2 ≫ u e.2.1 = u e.1) ∧
    ∀ e ∈ arrows, X.F.map e.2.2 ≫ a e.2.1 ≫ Y.F.map (u (target e.2.1)) =
      a e.1 ≫ Y.F.map (u (target e.1))
  have later {k l} (u : ∀ j, t j ⟶ k) (p : k ⟶ l) (ok : coherent k u) :
      coherent l (fun i => u i ≫ p) := by
    constructor
    · intro e mem
      rw [← Category.assoc,ok.1 e mem]
    · intro e mem
      simpa only [Functor.map_comp,Category.assoc] using congrArg (· ≫ Y.F.map p) (ok.2 e mem)
  refine (synchronized Y t (target ∘ atSource)
    (fun v => (a (atSource v)).judgment (input v)) ps x coherent later).mp ?_
  refine ⟨IndDiagram.common_stage s t arrows links target a rep,?_⟩
  exact fun e => carries f (s ∘ atSource) (t ∘ target ∘ atSource)
    (fun v => a (atSource v)) (fun v => rep (atSource v)) input (ps e) (x e) (valid e)

#print axioms finite_open
#print axioms mapped_open

end Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation
