module

public import Mettapedia.GSLT.Compilation.Correctness.ListedRepresentatives
public import Mettapedia.GSLT.Compilation.Correctness.ScopedDiagrams

/-!
# Simultaneous evidence in a listed system of representatives

Finite square checks and finite observations can share one attempt.
The observations may request equality, conversion, contraction,
reachability or reachability modulo equations, possibly under binders.
For a map preserving individual contractions, evidence at the source
gives evidence at a jointly compatible destination. In the reverse
direction a successful visit proves the image observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ListedRepresentatives

open _root_.CategoryTheory
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.CategoryTheory (IndDiagram)
open Control.ListedStageRoutes (StageArrow listed)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ScopedMaps.Forward
open IndexedOperational IndexedOperational.OperationalColimits

universe u v

variable {V : Type u} {E : Type v} [Finite V] [Finite E]
    {m n : Nat} {X Y : IndDiagram Language}
    (t : Fin n → Y.I) (whereAt : V → Fin n)
    (value : V → Pattern) (src dst : E → V) (query : E → Test)

def Joint (k : Y.I) (u : ∀ i, t i ⟶ k) : Prop :=
  ∀ e, Nonempty (Evidence (Y.F.obj k)
    ((Y.F.map (u (whereAt (src e)))).hom.mapTerm (value (src e)))
    ((Y.F.map (u (whereAt (dst e)))).hom.mapTerm (value (dst e))) (query e))

omit [Finite V] [Finite E] in
theorem joint_later {k l} (u : ∀ i, t i ⟶ k) (p : k ⟶ l)
    (seen : Joint (Y := Y) t whereAt value src dst query k u) :
    Joint (Y := Y) t whereAt value src dst query l (fun i => u i ≫ p) := by
  intro e
  apply (evidence_iff _ _ _ _).mp
  have before := (evidence_iff _ _ _ _).mpr (seen e)
  rw [Y.F.map_comp,Y.F.map_comp]
  exact (query e).carry ((system Y).map p) before

/-- Some stages are included just to check coherence. Adjoining one
isolated vertex for each of them supplies the additional legs without
adding any observation. -/
theorem joint_in_system :
    (∀ e, (query e).holds (theory (system Y))
      (atStage Y (t (whereAt (src e))) (value (src e)))
      (atStage Y (t (whereAt (dst e))) (value (dst e)))) ↔
      ∃ k u, Joint (Y := Y) t whereAt value src dst query k u := by
  constructor
  · intro facts
    let stages : V ⊕ Fin n → Y.I := Sum.elim (fun v => t (whereAt v)) t
    let terms : V ⊕ Fin n → Pattern := Sum.elim value (fun _ => .fvar "")
    obtain ⟨k,leg,⟨seen⟩⟩ := (common_evidence Y stages terms (Sum.inl ∘ src)
      (Sum.inl ∘ dst) query).mp facts
    exact ⟨k,fun i => leg (t i) ⟨Sum.inr i,rfl⟩,fun e => ⟨seen e⟩⟩
  · rintro ⟨k,u,ok⟩
    intro e
    unfold atStage
    erw [inject_along (system Y) (u (whereAt (src e))),
        inject_along (system Y) (u (whereAt (dst e)))]
    exact (query e).carry (inclusion (system Y) k) ((evidence_iff _ _ _ _).mpr (ok e))


variable [DecidableEq Y.I] (s : Fin m → X.I)
  (edges : List (Σ i j : Fin m, s i ⟶ s j)) (links : List (Σ i j : Fin n, t i ⟶ t j))
  (target : Fin m → Fin n) (a : ∀ i, X.F.obj (s i) ⟶ Y.F.obj (t (target i)))
  (supplier : Listing X Y) {arrows : Nat → Option (StageArrow Y.I)}
  (generates : ∀ {i j : Y.I} (g : i ⟶ j), (listed arrows).multiplicativeClosure g)
  {f : X.value ⟶ Y.value} (rep : ∀ i, Represents f (s i) (t (target i)) (a i))
  (offered : ∀ i, ∃ q, ⟨t (target i),a i⟩ ∈ supplier (s i) q)
  (origin : V → Fin m)

include generates rep offered in
/-- Reachability, equality, conversion and one-step tests in the
receiving system are detected by the joint search. The common stage
can be beyond the stages at which the representatives were supplied. -/
theorem image_iff :
    (∀ e, (query e).holds (theory (system Y))
      ((action f).mapTerm (atStage X (s (origin (src e))) (value (src e))))
      ((action f).mapTerm (atStage X (s (origin (dst e))) (value (dst e))))) ↔
    ∃ rank k u, Trial s t edges links target a supplier arrows rank k u ∧
      Joint (Y := Y) t (target ∘ origin) (fun v => (a (origin v)).hom.mapTerm (value v))
        src dst query k u := by
  refine Iff.trans ?_ (joint_iff s t edges links target a supplier generates rep offered _
    (joint_later t (target ∘ origin) _ src dst query))
  refine Iff.trans ?_ (joint_in_system (Y := Y) t (target ∘ origin)
    (fun v => (a (origin v)).hom.mapTerm (value v)) src dst query)
  exact forall_congr' fun e => by
    erw [action_at (rep (origin (src e))), action_at (rep (origin (dst e)))]
    rfl

include generates rep offered in
/-- The witness at the source need not be rediscovered separately at
each destination. A single compatible family supports the whole image. -/
theorem image_of_source
    (valid : ∀ e, (query e).holds (theory (system X))
      (atStage X (s (origin (src e))) (value (src e)))
      (atStage X (s (origin (dst e))) (value (dst e)))) :
    ∃ rank k u, Trial s t edges links target a supplier arrows rank k u ∧
      Joint (Y := Y) t (target ∘ origin) (fun v => (a (origin v)).hom.mapTerm (value v))
        src dst query k u := by
  apply (image_iff t value src dst query s edges links target a supplier generates rep offered origin).mp
  intro e
  exact (query e).carry (action f) (valid e)


end Mettapedia.GSLT.Compilation.Correctness.ListedRepresentatives
