module

public import Mettapedia.CategoryTheory.FilteredDetection
public import Mettapedia.GSLT.Compilation.Correctness.VisitRealization

/-!
# Simultaneous support for overlapping typed events

A finite family may ask if two proof records agree, if they agree
after forgetting types, or whether the output of one is the input
of another with its full type and ambient context. One continuation
per origin resolves all those comparisons and all specified parallel
routes together. Every selected firing is replayable in that stage at
a common bound. Inequality in this theorem refers to the colimit, not
to an unsuccessful finite search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef (mapTypeExpr mapTypeExpr_comp mapTypeExpr_id)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Structural.Event (executed)
open Event (emitted)

structure State where
  free : FreeTypeContext
  ambient : List TypeExpr
  sort : TypeExpr
  term : Pattern

namespace State

variable {A B C : System} (f : A ⟶ B) (g : B ⟶ C)

def act (p : State) : State :=
  let s := f.symbols.presentation.symbols
  State.mk (p.free.map s) (FormationImages.types s p.ambient) (mapTypeExpr s p.sort)
    (f.symbols.term p.term)

theorem identity (A : System) (p : State) : p.act (𝟙 A) = p := by
  change State.mk (p.free.map .id) (FormationImages.types .id p.ambient)
    (mapTypeExpr .id p.sort) ((SymbolMap.identity A.stage).term p.term) = p
  rw [FreeTypeContext.map_id,FormationImages.types_id,mapTypeExpr_id,SymbolMap.term_id]

theorem comp (p : State) : p.act (f ≫ g) = (p.act f).act g := by
  let s := f.symbols.presentation.symbols
  let t := g.symbols.presentation.symbols
  change State.mk (p.free.map (s.comp t)) (FormationImages.types (s.comp t) p.ambient)
    (mapTypeExpr (s.comp t) p.sort) ((f.symbols.comp g.symbols).term p.term) = _
  rw [FreeTypeContext.map_comp,FormationImages.types_comp,mapTypeExpr_comp,SymbolMap.term_comp]
  rfl

def states : System ⥤ Type where
  obj _ := State
  map f := TypeCat.ofHom (act f)
  map_id A := ConcreteCategory.hom_ext _ _ (identity A)
  map_comp f g := ConcreteCategory.hom_ext _ _ (comp f g)

end State

namespace Event

inductive End where
  | start
  | finish

def endpoint (side : End) : emitted ⟶ State.states where
  app _ := TypeCat.ofHom fun p =>
    let j := p.val.question
    match side with
    | .start => State.mk j.free j.ambient j.input p.val.start
    | .finish => State.mk j.free j.ambient j.output p.val.finish
  naturality _ _ _ := by cases side <;> rfl

inductive Comparison where
  | proof
  | raw
  | terms (left right : End)

namespace Comparison

def target : Comparison → System ⥤ Type
  | .proof => emitted
  | .raw => underlying ⋙ records
  | .terms .. => State.states

def left : (q : Comparison) → emitted ⟶ q.target
  | .proof => 𝟙 emitted
  | .raw => forget
  | .terms a _ => endpoint a

def right : (q : Comparison) → emitted ⟶ q.target
  | .proof => 𝟙 emitted
  | .raw => forget
  | .terms _ b => endpoint b

variable (q : Comparison)

def agrees {A : System} (p r : emitted.obj A) :=
  q.left.app A p = q.right.app A r

def atLimit (X : IndDiagram System) {i j : X.I}
    (p : emitted.obj (X.F.obj i)) (r : emitted.obj (X.F.obj j)) :=
  colimit.ι (X.F ⋙ q.target) i (q.left.app _ p) =
  colimit.ι (X.F ⋙ q.target) j (q.right.app _ r)

theorem raw_iff (X : IndDiagram System) {i j : X.I}
    (p : emitted.obj (X.F.obj i)) (r : emitted.obj (X.F.obj j)) :
    raw.atLimit X p r ↔ projectRaw X (submitted X i p) = projectRaw X (submitted X j r) := by
  rw [raw_at,raw_at]
  rfl

end Comparison

def active {A : System} (e : emitted.obj A) :=
  e.val.focus.proof.visit e.val.focus.first e.val.focus.last

theorem ready {A : System} (e : emitted.obj A) : (active e).observed := by
  obtain ⟨_,ok⟩ := e.property.2.actual
  exact ((Label.executes ..).mp ok).2

universe u v w

variable {S : Type u} [Fintype S] {V : Type v} [Finite V] {E : Type w} [Finite E]
  (X : IndDiagram System) (s : S → X.I)
  (atSite : V → S) (visits : ∀ v, emitted.obj (X.F.obj (s (atSite v))))

def later (k : X.I) (legs : ∀ i, s i ⟶ k) (v : V) :=
  emitted.map (X.F.map (legs (atSite v))) (visits v)

theorem together (links : List (Σ i j : S, s i ⟶ s j)) (a b : E → V) (q : E → Comparison) :
    ∃ k, ∃ legs : ∀ i, s i ⟶ k, (∀ d ∈ links, d.2.2 ≫ legs d.2.1 = legs d.1) ∧
      ∀ l, ∀ h : k ⟶ l,
        let reached := later X s atSite visits l (fun i => legs i ≫ h)
        let A := (X.F.obj l).stage
        (∀ e, (q e).atLimit X (visits (a e)) (visits (b e)) ↔
          (q e).agrees (reached (a e)) (reached (b e))) ∧
        ∃ n, ∀ m ≥ n, A.Offered m A.result ∧ ∀ v, (active (reached v)).verify m := by
  obtain ⟨k,u,aligned,all⟩ := IndDiagram.detects (fun e => X.F ⋙ (q e).target) s links
    (atSite ∘ a) (atSite ∘ b) (fun e => (q e).left.app _ (visits (a e)))
      (fun e => (q e).right.app _ (visits (b e)))
  refine ⟨k,u,aligned,fun l h => ⟨fun e => ?_,?_⟩⟩
  · have L := ConcreteCategory.congr_hom ((q e).left.naturality
      (X.F.map (u (atSite (a e)) ≫ h))) (visits (a e))
    have R := ConcreteCategory.congr_hom ((q e).right.naturality
      (X.F.map (u (atSite (b e)) ≫ h))) (visits (b e))
    apply Iff.trans (all e l h)
    exact iff_of_eq (congrArg₂ Eq L.symm R.symm)
  · exact ((X.F.obj l).stage.joint _).mp (fun _ => ready _)

#print axioms Comparison.raw_iff
#print axioms together

end Event
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed
