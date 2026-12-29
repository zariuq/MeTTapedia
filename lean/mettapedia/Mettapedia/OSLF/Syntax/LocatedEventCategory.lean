module

public import Mathlib.CategoryTheory.Elements
public import Mettapedia.OSLF.Syntax.ContextualEquationClassEvents
public import Mettapedia.OSLF.Syntax.TransitionsAreEvents
public import Mettapedia.OSLF.Syntax.FireSparseness

/-!
# Placing a firing inside another context

Fix an ambient scope and a rule. The event at a root remembers the
assignment to every formal and the values of the rule variables.
Enclosing it in a linear context preserves that evidence. The two
endpoints are acted on by plugging. The category of elements of this
action has a canonical arrow out of the root occurrence of every event.

Refining a location *inside* the redex asks a different question.
The payload of a live output can itself be inert.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding

open CategoryTheory

variable {S : Signature} {Γ Δ : Ctx S} {a b c : S.Srt}
  {M : List (MetaArity S)} {r : UnpositionedRewrite (withMetas S M)}

/-- Substitution acts on every other field, including under binders.
It does not matter whether the enclosing frames were composed first. -/
theorem ContextualLinearSubstitution.map_nesting (σ : Sub S Γ Δ)
    (K : LinCtx S b Γ c) (L : LinCtx S a Γ b) :
    map σ (LinCtx.comp K L) = LinCtx.comp (map σ K) (map σ L) := by
  apply LinCtx.toTerm_injective
  rw [toTerm_map, LinCtx.toTerm_comp, LinCtx.toTerm_comp, toTerm_map, toTerm_map]
  unfold ContextCat.comp
  rw [bind_comp, bind_comp]
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ v =>
      simp only [ContextCat.holeSub, liftSub, bind, weaken, bind_rename]
      exact (bind_var_eq_rename (fun _ x => Var.succ x) (σ _ v)).symm

namespace ContextualLocatedEvents

namespace Instance

/-- Move a specified occurrence through a surrounding frame. -/
def place (e : Instance r Γ a) (K : LinCtx S a Γ b) : Instance r Γ b :=
  ⟨e.root, LinCtx.comp K e.context⟩

theorem place_hole (e : Instance r Γ a) : e.place .hole = e := by
  simp only [place, LinCtx.hole_comp]

theorem place_comp (e : Instance r Γ a) (K : LinCtx S a Γ b) (L : LinCtx S b Γ c) :
    e.place (LinCtx.comp L K) = (e.place K).place L := by
  simp only [place, LinCtx.comp_assoc]

theorem source_place (e : Instance r Γ a) (K : LinCtx S a Γ b) :
    (e.place K).source = inst K.toTerm e.source := by
  simp only [place, source, LinCtx.toTerm_comp, ContextCat.inst_comp]

theorem target_place (e : Instance r Γ a) (K : LinCtx S a Γ b) :
    (e.place K).target = inst K.toTerm e.target := by
  simp only [place, target, LinCtx.toTerm_comp, ContextCat.inst_comp]

theorem map_place (e : Instance r Γ a) (K : LinCtx S a Γ b) (σ : Sub S Γ Δ) :
    map σ (e.place K) = (map σ e).place (ContextualLinearSubstitution.map σ K) := by
  simp only [map, place, ContextualLinearSubstitution.map_nesting]

end Instance

/-- All shapes with a single occurrence, including holes under binders. -/
def placements (r : UnpositionedRewrite (withMetas S M)) (Γ : Ctx S) :
    LinCtx.Obj S Γ ⥤ Type where
  obj s := Instance r Γ s.sort
  map K := TypeCat.ofHom (fun e => e.place K)
  map_id s := by
    apply ConcreteCategory.hom_ext
    intro e
    exact e.place_hole
  map_comp K L := by
    apply ConcreteCategory.hom_ext
    intro e
    exact e.place_comp K L

def states (S : Signature) (Γ : Ctx S) : LinCtx.Obj S Γ ⥤ Type where
  obj s := Term S Γ s.sort
  map K := TypeCat.ofHom (inst (LinCtx.toTerm K))
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro t
    exact inst_hole t
  map_comp K L := by
    apply ConcreteCategory.hom_ext
    intro t
    exact (congrArg (fun k => inst k t) (LinCtx.toTerm_comp L K)).trans
      (ContextCat.inst_comp _ _ _)

/-- A root is the occurrence with empty surrounding context. -/
def atRoot (p : ContextualRootEvents.Instance r Γ) : Instance r Γ r.sort :=
  ⟨p, .hole⟩

theorem place_atRoot (e : Instance r Γ a) :
    (atRoot e.root).place e.context = e := by
  simp only [atRoot, Instance.place, LinCtx.comp_hole]

/-- Every context-respecting observation of located events is determined
by what it says about the actual root firings, with no extensionality
assumption about the endpoints of different firings. -/
def fromRoots (F : LinCtx.Obj S Γ ⥤ Type) :
    (ContextualRootEvents.Instance r Γ → F.obj ⟨r.sort⟩) ≃ (placements r Γ ⟶ F) where
  toFun read :=
    { app := fun s => TypeCat.ofHom fun e =>
        F.map (show (⟨r.sort⟩ : LinCtx.Obj S Γ) ⟶ s from e.context) (read e.root)
      naturality := by
        intro s t K
        apply ConcreteCategory.hom_ext
        intro e
        let u : (⟨r.sort⟩ : LinCtx.Obj S Γ) ⟶ s := e.context
        change F.map (u ≫ K) (read e.root) = F.map K (F.map u (read e.root))
        rw [Functor.map_comp]
        rfl }
  invFun α p := α.app ⟨r.sort⟩ (atRoot p)
  left_inv read := by
    funext p
    change F.map (𝟙 ⟨r.sort⟩) (read p) = read p
    rw [F.map_id]
    rfl
  right_inv α := by
    ext s e
    let u : (⟨r.sort⟩ : LinCtx.Obj S Γ) ⟶ s := e.context
    change F.map u (α.app _ (atRoot e.root)) = α.app s e
    exact (α.naturality_apply u (atRoot e.root)).symm.trans
      (congrArg (α.app s) (place_atRoot e))

def sources (r : UnpositionedRewrite (withMetas S M)) (Γ : Ctx S) :
    placements r Γ ⟶ states S Γ := fromRoots (states S Γ) ContextualRootEvents.Instance.source

def targets (r : UnpositionedRewrite (withMetas S M)) (Γ : Ctx S) :
    placements r Γ ⟶ states S Γ := fromRoots (states S Γ) ContextualRootEvents.Instance.target

/-- Morphisms remember which outer context was added. -/
abbrev Located (r : UnpositionedRewrite (withMetas S M)) (Γ : Ctx S) :=
  (placements r Γ).Elements

def point (e : Instance r Γ a) : Located r Γ := (placements r Γ).elementsMk ⟨a⟩ e

def enclose (e : Instance r Γ a) (K : LinCtx S a Γ b) : point e ⟶ point (e.place K) :=
  ⟨K, rfl⟩

theorem root_preserved {e : Instance r Γ a} {d : Instance r Γ b}
    (m : point e ⟶ point d) : e.root = d.root := by
  have act : e.place m.hom = d := m.map_val
  exact congrArg Instance.root act

/-- There is a unique target of a lift through any specified outer frame. -/
theorem unique_lift (e : Instance r Γ a) (K : LinCtx S a Γ b) :
    ∃! d : Instance r Γ b, ∃ f : point e ⟶ point d, f.hom = K := by
  refine ⟨e.place K, ⟨enclose e K, rfl⟩, ?_⟩
  rintro d ⟨f, hk⟩
  exact (congrArg (fun L => e.place L) hk.symm).trans
    (show e.place f.hom = d from f.map_val) |>.symm

def rootArrow (e : Instance r Γ a) : point (atRoot e.root) ⟶ point e :=
  ⟨e.context, place_atRoot e⟩

/-- Each arrow out of a root is determined by the actual occurrence
at its target. In particular two distinct root assignments cannot be
connected by an arrow merely because the endpoints coincide. -/
theorem unique_from_root (e : Instance r Γ a)
    (f : point (atRoot e.root) ⟶ point e) : f = rootArrow e := by
  apply Functor.Elements.Hom.ext
  have act : (atRoot e.root).place f.hom = e := f.map_val
  let K : LinCtx S r.sort Γ a := f.hom
  exact (LinCtx.comp_hole K).symm.trans (congrArg Instance.context act)

theorem from_root_iff (p : ContextualRootEvents.Instance r Γ) (e : Instance r Γ a) :
    Nonempty (point (atRoot p) ⟶ point e) ↔ p = e.root := by
  constructor
  · rintro ⟨m⟩
    exact root_preserved m
  · rintro rfl
    exact ⟨rootArrow e⟩

/-- Substituting for the ambient variables acts on frames while preserving
the hole, even if its path passes through additional declarations. -/
def reindex (σ : Sub S Γ Δ) : LinCtx.Obj S Γ ⥤ LinCtx.Obj S Δ where
  obj a := ⟨a.sort⟩
  map K := ContextualLinearSubstitution.map σ K
  map_id _ := rfl
  map_comp K L := ContextualLinearSubstitution.map_nesting σ L K

def substitute (r : UnpositionedRewrite (withMetas S M)) (σ : Sub S Γ Δ) :
    placements r Γ ⟶ reindex σ ⋙ placements r Δ where
  app _ := TypeCat.ofHom (Instance.map σ)
  naturality _ _ K := by
    apply ConcreteCategory.hom_ext
    intro e
    exact e.map_place K σ

/-- The occurrence records an actual cut, before forming any equation classes. -/
def Instance.focus (e : Instance r Γ a) : Splitting S Γ a :=
  ⟨r.sort, e.context.toTerm, e.root.source⟩

/-- Placing an inner firing is exactly refinement of the outer cut.
The redex remains the inner one and the residual retains the outer frame. -/
theorem refine_event (e : Instance r Γ a) (K : LinCtx S a Γ b) :
    (e.place K).focus =
      ContextCat.Splitting.refine ⟨a, K.toTerm, e.source⟩ e.focus ∧
    plug (e.place K).focus = inst K.toTerm e.source ∧
    (e.place K).target = inst K.toTerm e.target := by
  refine ⟨?_, e.source_place K, e.target_place K⟩
  simp only [Instance.focus, Instance.place, ContextCat.Splitting.refine, LinCtx.toTerm_comp]

variable {P : PositionedRewrite (withMetas S M)}

/-- Forgetting the evidence recovers precisely the enabled linear cuts. -/
theorem enabled_iff (P : PositionedRewrite (withMetas S M)) (sp : Splitting S [] a) :
    (holeCount sp.ctxt = 1 ∧ Fire P sp) ↔
      ∃ e : Instance P.unpositioned [] a, e.focus = sp := by
  constructor
  · cases sp with
    | mk sort K t =>
      rintro ⟨one, h, b, step⟩
      change sort = P.sort at h
      subst sort
      obtain ⟨L, rfl⟩ := LinCtx.exists_linCtx_of_holeCount K one
      obtain ⟨root⟩ := (ContextualRootEvents.Event.closed_iff_rootStep t b).mpr
        (P.rootStep_iff_unpositioned.mp step)
      refine ⟨⟨root.firing, L⟩, ?_⟩
      simp only [Instance.focus, root.source_eq]
      rfl
  · rintro ⟨e, rfl⟩
    refine ⟨LinCtx.holeCount_toTerm _, rfl, e.root.target,
      P.rootStep_iff_unpositioned.mpr ?_⟩
    exact (ContextualRootEvents.Event.closed_iff_rootStep _ _).mp ⟨⟨e.root, rfl, rfl⟩⟩

theorem step_iff (P : PositionedRewrite (withMetas S M)) (t u : Term S [] a) :
    Step P t u ↔ ∃ e : Instance P.unpositioned [] a, e.source = t ∧ e.target = u :=
  P.step_iff_unpositioned.trans (closed_endpoints_iff_step P.unpositioned a t u).symm

/-- Closing the endpoints under the equations does not manufacture an
event. A witness still contains the original firing and its position. -/
theorem stepModE_iff (P : PositionedRewrite (withMetas S M)) (E : List (EqAxiom S M))
    (t u : Term S [] a) :
    StepModE E P t u ↔ ∃ e : Instance P.unpositioned [] a,
      Quotient.mk (eqSetoid E [] a) e.source = Quotient.mk _ t ∧
      Quotient.mk (eqSetoid E [] a) e.target = Quotient.mk _ u :=
  (P.stepModE_iff_unpositioned E).trans
    (ContextualEquationClassEvents.closed_class_endpoints_iff_stepModE E _ _ _ _).symm

end ContextualLocatedEvents

namespace FireSparse

open NoCovering Collapsing

/-- A subcut of an enabled location need not be enabled, even when
both cuts are linear, have the same sort, and recover the same state. -/
theorem inward_failure :
    let inner := ContextCat.Splitting.refine liveCut deadCut
    holeCount liveCut.ctxt = 1 ∧ holeCount inner.ctxt = 1 ∧
      plug inner = plug liveCut ∧ Fire P4 liveCut ∧ ¬Fire P4 inner := by
  have exposed : ContextCat.Splitting.refine liveCut deadCut = deadCut := by
    change (⟨_, ContextCat.comp (Term.var .zero) deadCut.ctxt, deadCut.redex⟩ :
      Splitting sig3 [] Srt3.pr) = deadCut
    rw [ContextCat.hole_comp]
  dsimp only
  rw [exposed]
  exact ⟨by decide, by decide, fire_is_sparse.1.symm, liveCut_fires, deadCut_is_inert⟩

end FireSparse

end Mettapedia.OSLF.Binding
