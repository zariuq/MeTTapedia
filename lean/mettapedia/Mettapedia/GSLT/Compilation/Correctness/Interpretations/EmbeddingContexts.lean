module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ColumnPermissions
public import Mettapedia.GSLT.Compilation.Correctness.FreshRuleInstances

/-!
# Renaming an entire question under additional binders

The outer context can gain variables when an interpretation puts a
hole beneath new binders. A proof may itself open local binders. Lift
the embedding below each such binder, leaving its newest variable
alone. The original hypotheses travel with their original multiplicity.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments
open Motion (Endpoint AtPoint Query observe Goal Point Sequent)
open FormationSensitive (ContextFormation)
open FamilyReading.Receiving
open PathPremises (Shape)

variable {n m k : Nat} {P : Program} {Γ : Context n} {Δ : Context m}

structure Embedding (P : Program) {n : Nat} (Γ : Context n) where
  size : Nat
  target : Context size
  names : Ren n size
  injective : Function.Injective names
  typed : FormationSensitive.CtxMor (rules P.root.entry) Γ target (renSub names)
  valid : ContextFormation (rules P.root.entry) Γ → ContextFormation (rules P.root.entry) target

namespace Embedding

variable (f : Embedding P Γ) {hs : List (Call P.root.judgments n)}

abbrev sub (f : Embedding P Γ) : Assignment n f.size := renSub f.names
abbrev assumptions (f : Embedding P Γ) (xs : List (Call P.root.judgments n)) :=
  xs.map (Call.atSub f.sub)

def stay (P : Program) (Γ : Context n) : Embedding P Γ where
  size := n
  target := Γ
  names := idRen
  injective := fun _ _ h => h
  typed i := by
    change FormationSensitive.Typing _ _ (.var i) (subst ids _)
    rw [subst_ids]
    exact .var i
  valid := id

def add {t : Term n} (typed : ContextFormation (rules P.root.entry) (Γ.snoc t)) :
    Embedding P Γ where
  size := n+1
  target := Γ.snoc t
  names := wk
  injective := Fin.succ_injective _
  typed i := by
    rw [subst_renSub]
    exact .var (Fin.succ i)
  valid _ := typed

def lift (f : Embedding P Γ) (t : Term n) : Embedding P (Γ.snoc t) where
  size := f.size+1
  target := f.target.snoc (subst f.sub t)
  names := liftRen f.names
  injective := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [liftRen,f.injective.eq_iff]
    intro h
    exact False.elim (Fin.succ_ne_zero _ h.symm)
  typed := by simpa only [sub,liftSub_renSub] using f.typed.lift t
  valid formed := Motion.formed_snoc formed (f.valid (by cases formed; assumption)) f.typed

theorem beneath (t : Term n) (xs : List (Call P.root.judgments n)) :
    (f.lift t).assumptions (xs.map Call.weaken) = (f.assumptions xs).map Call.weaken := by
  have act (c : Call P.root.judgments n) :
      Call.atSub (f.lift t).sub c.weaken = (Call.atSub f.sub c).weaken := by
    simp only [Call.weaken,Call.atSub,sub,lift,← liftSub_renSub,subst_liftSub_wk]
  simp only [assumptions,List.map_map,Function.comp_def,act]
  rfl

theorem facts (formed : ContextFormation (rules P.root.entry) Γ)
    (given : Valid P.root.entry (hs.flatMap (Call.requirements Γ))) :
    Valid P.root.entry ((f.assumptions hs).flatMap (Call.requirements f.target)) := by
  unfold Valid at given ⊢
  rw [List.forall_mem_flatMap]
  intro c mem
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  exact Motion.Goal.specialize (q := .judgment d)
    ((List.forall_mem_flatMap.mp given) d hd) (f.valid formed) f.typed

theorem frame {g : Goal P.root.judgments n} (ok : Valid P.root.entry (g.requirements Γ)) :
    ContextFormation (rules P.root.entry) Γ := by
  cases g with
  | judgment => exact ((slots_iff ..).mp ok).1
  | step a b | path a b | absent a b =>
    exact ((Endpoint.checked _ _ a).mp ((replay_iff ..).mpr (List.forall_mem_append.mp ok).1)).2.1
  | equation | apart =>
    have h := List.forall_mem_cons.mp ok
    exact (DependentFormation.answers_iff ..).mp (List.forall_mem_cons.mp h.2).1 |>.context

end Embedding

/-- Each source context has a chosen embedding. The choice need not
commute with extension. The lifted choice does so at the next binder. -/
structure Reopening (P : Program) where
  atContext : ∀ {n : Nat} (Γ : Context n), Embedding P Γ

namespace Reopening

variable (f : Reopening P)

def lift (f : Reopening P) : Reopening P where
  atContext Γ := match Γ with
    | .nil => .stay P .nil
    | .snoc Δ t => (f.atContext Δ).lift t

def sequent (q : Query P.root) : Query P.root :=
  let v := f.atContext q.context
  Sequent.mk _ v.target (v.assumptions q.assumptions) (q.goal.atSub v.sub)

def point (p : Point P.root.judgments) : Point P.root.judgments :=
  let v := f.atContext p.context
  Point.mk _ v.target (v.assumptions p.assumptions) (p.endpoint.atSub v.sub)

theorem typed {q : Query P.root} (ok : Motion.Typed P.root q) :
    Motion.Typed P.root (f.sequent q) := by
  obtain ⟨n,Γ,hs,g⟩ := q
  obtain ⟨facts,goal⟩ := List.forall_mem_append.mp ok
  have formed := Embedding.frame (P := P) (Γ := Γ) (g := g) goal
  exact List.forall_mem_append.mpr ⟨(f.atContext Γ).facts formed facts,
    g.specialize goal ((f.atContext Γ).valid formed) (f.atContext Γ).typed⟩

theorem atPoint {p : Point P.root.judgments} (h : AtPoint P.root p) :
    AtPoint P.root (f.point p) := by
  obtain ⟨n,Γ,hs,x⟩ := p
  have pair := (Motion.step_points P.root (x := ⟨_,Γ,hs,x⟩) (y := ⟨_,Γ,hs,x⟩)
    (q := ⟨_,Γ,hs,.step x x⟩) rfl).mpr ⟨h,h⟩
  exact ((Motion.step_points P.root (q := f.sequent ⟨_,Γ,hs,.step x x⟩) rfl).mp (f.typed pair)).1

def claim (q : P.Claim) : P.Claim := ⟨f.sequent q.val,f.typed q.property⟩
def state (x : P.State) : P.State := ⟨f.point x.val,f.atPoint x.property⟩

theorem shape (q : Query P.root) :
    observe (f.sequent q) = (observe q).map f.point := by
  rcases q with ⟨_,_,_,g⟩
  cases g <;> rfl

theorem separated {q : Query P.root} (yes : Motion.separated q) :
    Motion.separated (f.sequent q) := by
  obtain ⟨n,Γ,hs,g⟩ := q
  let v := f.atContext Γ
  exact (Motion.Openings.preserves_iff Γ v.target hs (v.assumptions hs) v.sub).mpr
    ⟨v.names,v.injective,fun _ => rfl⟩ g yes

#print axioms typed
#print axioms separated

end Reopening
end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
