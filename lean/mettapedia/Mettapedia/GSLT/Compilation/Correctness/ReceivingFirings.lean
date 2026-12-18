module

public import Mettapedia.CategoryTheory.IndLaxRelActions
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredLayerTransport
public import Mettapedia.GSLT.Compilation.Correctness.IndFiringEvidence

/-!
# Receiving firings of shared stages

A compiled firing of a shared stage records its two formed endpoints, its
witness, the selected site at every visit and the supplied table entries. A
map of shared stages translates the endpoints, the witness and the entries.
It chooses one receiving site for each visit (`select`), but every receiving
site with the translated ordinal, formation and rule is aligned with the
visit (`SiteAligned`). Several receiving sites can carry the same three
images.

A receiving firing is admissible when its endpoints, witness and entries are
the translations and each of its sites is aligned with the corresponding visit.
The firing carried by the chosen sites (`Firing.map`) is admissible. These
relations form a lax functor into relations on shared stages.

Alignment is determined by the three images, so a site aligned along a
composite is aligned along the second map with any intermediate aligned site.
Every admissible image is therefore cocartesian, and composition is exact.
On a filtered diagram the chosen sites give a cocartesian presentation, so the
action of an ind-morphism on firings is computed by any stage firing and any
leg. When each visit has a single aligned receiving site, the relation is the
graph of the deterministic action. For the events of shared stages, which add
the reduction context to a firing, the action is the graph of
`EventSpan.carry` (`ReceivingEvidence.Ind.compiled_act_iff`).

Visits are compared one to one (`List.Forall₂`), so at the level of firings an
interpretation neither erases nor flattens occurrences. Copying, erasure and
flattening of occurrences are carried by the selection words of
`ReceivingWords` and the derivations of `LaxRelDerivations`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingFirings

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (LaxRelFunctor IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.GSLT.LanguageDef (mapRewriteRule_comp mapRewriteRule_id)
open Mettapedia.GSLT.LanguageDef.SchematicTransport (Rules)
open DependentGuardStageTransport DependentGuardStageTransport.SharedStage

variable {n : Nat} {A B C : SharedStage n}

/-- Alignment of sites along two maps gives alignment along their composite. -/
theorem aligned_comp (f : A ⟶ B) (g : B ⟶ C) {v : A.program.Visit} {v' : B.program.Visit}
    {v'' : C.program.Visit}
    (h₁ : SiteAligned f.symbols f.index A.program.sites B.program.sites v v')
    (h₂ : SiteAligned g.symbols g.index B.program.sites C.program.sites v' v'') :
    SiteAligned (f ≫ g).symbols (f ≫ g).index A.program.sites C.program.sites v v'' := by
  refine ⟨h₂.1.trans (congrArg g.index h₁.1), ?_, ?_⟩
  · rw [h₂.2.1, h₁.2.1]
    exact (Hom.formation_comp f.symbols g.symbols _).symm
  · rw [h₂.2.2, h₁.2.2]
    exact (mapRewriteRule_comp f.symbols g.symbols _).symm

/-- A site aligned along a composite is aligned along the second map with every intermediate site
aligned along the first map. -/
theorem aligned_cancel (f : A ⟶ B) (g : B ⟶ C) {v : A.program.Visit} {v' : B.program.Visit}
    {v'' : C.program.Visit}
    (h₁ : SiteAligned f.symbols f.index A.program.sites B.program.sites v v')
    (h : SiteAligned (f ≫ g).symbols (f ≫ g).index A.program.sites C.program.sites v v'') :
    SiteAligned g.symbols g.index B.program.sites C.program.sites v' v'' := by
  refine ⟨h.1.trans (congrArg g.index h₁.1.symm), ?_, ?_⟩
  · rw [h.2.1, h₁.2.1]
    exact Hom.formation_comp f.symbols g.symbols _
  · rw [h.2.2, h₁.2.2]
    exact mapRewriteRule_comp f.symbols g.symbols _

theorem aligned_comp_list (f : A ⟶ B) (g : B ⟶ C) :
    ∀ {xs : List A.program.Visit} {ys : List B.program.Visit} {zs : List C.program.Visit},
      List.Forall₂ (SiteAligned f.symbols f.index A.program.sites B.program.sites) xs ys →
      List.Forall₂ (SiteAligned g.symbols g.index B.program.sites C.program.sites) ys zs →
      List.Forall₂ (SiteAligned (f ≫ g).symbols (f ≫ g).index A.program.sites C.program.sites)
        xs zs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons k ks => .cons (aligned_comp f g h k) (aligned_comp_list f g hs ks)

theorem aligned_cancel_list (f : A ⟶ B) (g : B ⟶ C) :
    ∀ {xs : List A.program.Visit} {ys : List B.program.Visit} {zs : List C.program.Visit},
      List.Forall₂ (SiteAligned f.symbols f.index A.program.sites B.program.sites) xs ys →
      List.Forall₂ (SiteAligned (f ≫ g).symbols (f ≫ g).index A.program.sites C.program.sites)
        xs zs →
      List.Forall₂ (SiteAligned g.symbols g.index B.program.sites C.program.sites) ys zs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons k ks =>
      .cons (aligned_cancel f g h k) (aligned_cancel_list f g hs ks)

theorem aligned_select_list (f : A ⟶ B) :
    ∀ vs : List A.program.Visit,
      List.Forall₂ (SiteAligned f.symbols f.index A.program.sites B.program.sites) vs
        (vs.map f.select)
  | [] => .nil
  | v :: vs => .cons (f.aligned v) (aligned_select_list f vs)

theorem aligned_unique_list (f : A ⟶ B)
    (unique : ∀ (v : A.program.Visit) (w : B.program.Visit),
      SiteAligned f.symbols f.index A.program.sites B.program.sites v w → w = f.select v) :
    ∀ {xs : List A.program.Visit} {ys : List B.program.Visit},
      List.Forall₂ (SiteAligned f.symbols f.index A.program.sites B.program.sites) xs ys →
      ys = xs.map f.select
  | _, _, .nil => rfl
  | _, _, .cons h hs => congrArg₂ List.cons (unique _ _ h) (aligned_unique_list f unique hs)

theorem support_comp (f : A ⟶ B) (g : B ⟶ C) (us : List RelationReads.Use) :
    us.map (mapUse (f ≫ g).symbols) = (us.map (mapUse f.symbols)).map (mapUse g.symbols) := by
  rw [List.map_map]
  exact List.map_congr_left fun u _ => mapUse_comp _ _ _

/-- **Admissible receiving firings.** The endpoints, witness and supplied entries are the
translations, and every receiving site is aligned with the corresponding visit. -/
def Receives (f : A ⟶ B) (x : Firing A) (y : Firing B) : Prop :=
  y.source = f.mapState x.source ∧ y.target = f.mapState x.target ∧
    y.proof = f.carryWitness x.proof ∧
    List.Forall₂ (SiteAligned f.symbols f.index A.program.sites B.program.sites) x.visits y.visits ∧
    y.support = x.support.map (mapUse f.symbols)

/-- The firing carried by the chosen receiving sites is admissible. -/
theorem receives_map (f : A ⟶ B) (x : Firing A) : Receives f x (x.map f) :=
  ⟨rfl, rfl, rfl, aligned_select_list f x.visits, rfl⟩

/-- Admissible receiving firings form a lax functor into relations. -/
abbrev firingRel (n : Nat) : LaxRelFunctor.{0} (SharedStage n) where
  obj := Firing
  rel f x y := Receives f x y
  rel_id A x := by
    have h := receives_map (𝟙 A) x
    rwa [Firing.map_id] at h
  rel_comp := by
    intro A B C f g x y z l r
    obtain ⟨s₁, t₁, p₁, v₁, u₁⟩ := l
    obtain ⟨s₂, t₂, p₂, v₂, u₂⟩ := r
    refine ⟨?_, ?_, ?_, aligned_comp_list f g v₁ v₂, ?_⟩
    · rw [s₂, s₁]
      exact (Hom.mapState_comp f g _).symm
    · rw [t₂, t₁]
      exact (Hom.mapState_comp f g _).symm
    · rw [p₂, p₁]
      exact Rules.composition f.baseRules g.baseRules x.proof
    · rw [u₂, u₁]
      exact (support_comp f g _).symm

/-- **Every admissible image is cocartesian.** -/
theorem receives_cocartesian {f : A ⟶ B} {x : Firing A} {y : Firing B} (h : Receives f x y) :
    (firingRel n).Cocartesian f x y := by
  intro C g z hz
  obtain ⟨s, t, p, v, u⟩ := h
  obtain ⟨s', t', p', v', u'⟩ := hz
  refine ⟨?_, ?_, ?_, aligned_cancel_list f g v v', ?_⟩
  · rw [s', s]
    exact Hom.mapState_comp f g _
  · rw [t', t]
    exact Hom.mapState_comp f g _
  · rw [p', p]
    exact (Rules.composition f.baseRules g.baseRules x.proof).symm
  · rw [u', u]
    exact support_comp f g _

/-- **Composition of maps of shared stages is exact on firings.** Every firing related along a
composite passes through the firing carried by the chosen sites. -/
theorem firingRel_exact (f : A ⟶ B) (g : B ⟶ C) : (firingRel n).Exact f g :=
  (firingRel n).exact_of_cocartesian f g fun x => ⟨x.map f, receives_map f x,
    receives_cocartesian (receives_map f x)⟩

/-- The deterministic action of the chosen sites relates exactly when every visit has the chosen
site as its only aligned receiving site. -/
theorem receives_iff_map (f : A ⟶ B)
    (unique : ∀ (v : A.program.Visit) (w : B.program.Visit),
      SiteAligned f.symbols f.index A.program.sites B.program.sites v w → w = f.select v)
    (x : Firing A) (y : Firing B) : Receives f x y ↔ y = x.map f := by
  constructor
  · rintro ⟨s, t, p, v, u⟩
    apply Firing.ext
    · exact s
    · exact t
    · exact p
    · exact aligned_unique_list f unique v
    · exact u
  · rintro rfl
    exact receives_map f x

/-! ## Filtered diagrams of shared stages -/

/-- The chosen sites transport firings along the transitions of a diagram. -/
def chosen (X : IndDiagram (SharedStage n)) : (firingRel n).Presentation X where
  step u x := x.map (X.F.map u)
  step_id i x := by
    change x.map (X.F.map (𝟙 i)) = x
    rw [X.F.map_id]
    exact Firing.map_id x
  step_comp u w x := by
    change x.map (X.F.map (u ≫ w)) = (x.map (X.F.map u)).map (X.F.map w)
    rw [X.F.map_comp]
    exact Firing.map_comp x _ _
  rel_step u x := receives_map (X.F.map u) x

theorem chosen_cocartesian (X : IndDiagram (SharedStage n)) : (chosen X).Cocartesian :=
  fun u x => receives_cocartesian (receives_map (X.F.map u) x)

/-- **The action of an ind-morphism on firings.** Any stage firing and any leg compute it: the
classes of the admissible receiving firings along that leg at later stages. -/
theorem act_iff {X Y : IndDiagram (SharedStage n)} {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a) (x : Firing (X.F.obj i))
    (q : (chosen Y).Evidence) :
    LaxRelFunctor.Presentation.Act (chosen X) (chosen Y) f ((chosen X).ι i x) q ↔
      ∃ (l : Y.I) (u : j ⟶ l) (z : Firing (Y.F.obj l)),
        Receives (a ≫ Y.F.map u) x z ∧ (chosen Y).ι l z = q :=
  LaxRelFunctor.Presentation.act_iff _ _ (chosen_cocartesian X) ha x q

/-- The deterministic image is always among the images. -/
theorem act_map {X Y : IndDiagram (SharedStage n)} {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a) (x : Firing (X.F.obj i)) :
    LaxRelFunctor.Presentation.Act (chosen X) (chosen Y) f ((chosen X).ι i x)
      ((chosen Y).ι j (x.map a)) :=
  ⟨i, j, a, x, x.map a, ha, rfl, rfl, receives_map a x⟩

/-- **Composition of ind-morphisms is exact on firings.** -/
theorem act_comp_iff {X Y Z : IndDiagram (SharedStage n)} {f : X.value ⟶ Y.value}
    {g : Y.value ⟶ Z.value} (p : (chosen X).Evidence) (r : (chosen Z).Evidence) :
    LaxRelFunctor.Presentation.Act (chosen X) (chosen Z) (f ≫ g) p r ↔
      ∃ q, LaxRelFunctor.Presentation.Act (chosen X) (chosen Y) f p q ∧
        LaxRelFunctor.Presentation.Act (chosen Y) (chosen Z) g q r :=
  LaxRelFunctor.Presentation.act_comp_iff _ _ _ (chosen_cocartesian X) (chosen_cocartesian Y)
    (fun _ _ _ a b _ _ => firingRel_exact a b) p r

end Mettapedia.GSLT.Compilation.Correctness.ReceivingFirings

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidence.Ind

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (LaxRelFunctor IndDiagram)
open Mettapedia.CategoryTheory.LaxRelFunctor (graphPresentation)
open Mettapedia.CategoryTheory.LaxRelFunctor.Presentation (Act)
open DependentGuardStageTransport DependentGuardStageTransport.SharedStage
  DependentGuardStageTransport.SharedStage.Movement

/-- **The deterministic event action is the specialization to a functor.** For the compiled
events of shared stages, an ind-morphism relates exactly the events of `EventSpan.carry`. -/
theorem compiled_act_iff {n : Nat} {X Y : IndDiagram (SharedStage n)} (f : X.value ⟶ Y.value)
    (p : (span n).Event X) (q : (span n).Event Y) :
    Act (graphPresentation (span n).events X) (graphPresentation (span n).events Y) f p q ↔
      (span n).carry f p = q :=
  LaxRelFunctor.act_graph_iff (span n).events f p q

end Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidence.Ind
