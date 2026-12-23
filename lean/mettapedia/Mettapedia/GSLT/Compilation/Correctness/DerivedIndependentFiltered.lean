module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentProgram
public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineLive

/-!
# Assembling local readers through filtered growth

Check the term map and the complete alternatives for each individual
firing at a common refinement. When growth preserves all cuts and
pastings, this condition characterizes existence of one ind-morphism
realizing the stage programs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

variable {D E F : IndDiagram Language}

/-- The growth arrows preserve binary cuts and all pastings.
They may still erase a whole alternative by being undefined on it. -/
def Local (D : IndDiagram Language) :=
  ∀ {i j : D.I} (u : i ⟶ j), Factors (D.F.map u)

def AtOne {K L : Language} (a b : K ⟶ L) :=
  a.term = b.term ∧ ∀ (e : Firing K.stage) (q : History L.stage),
    a.carries (Exchange.unit e) q ↔ b.carries (Exchange.unit e) q

theorem at_one {K L : Language} {a b : K ⟶ L} (x : Factors a) (y : Factors b) :
    AtOne a b ↔ a = b := by
  constructor
  · rintro ⟨eq,h⟩
    refine Arrow.ext eq ?_
    funext p q
    exact propext (Factors.determine a b x y h p q)
  rintro rfl
  exact ⟨rfl,fun _ _ => Iff.rfl⟩

/-- Each source stage has its own destination and its own language of
receipts. There is no requirement of a functor between index categories. -/
structure Plans (D E : IndDiagram Language) where
  stage : D.I → E.I
  reader : ∀ i, Program (D.F.obj i) (E.F.obj (stage i))

namespace Plans

variable (p : Plans D E)

/-- The chosen arrows to the common stage must work simultaneously
for all input events. It is not enough to find them event by event. -/
def Consistent := ∀ {i j : D.I} (u : i ⟶ j),
  ∃ (l : E.I) (a : p.stage j ⟶ l) (b : p.stage i ⟶ l),
    AtOne ((D.F.map u ≫ (p.reader j).view) ≫ E.F.map a)
      ((p.reader i).view ≫ E.F.map b)

def Implements (t : D.value ⟶ E.value) :=
  ∀ i, Represents t i (p.stage i) (p.reader i).view

theorem necessary {t : D.value ⟶ E.value} (hit : p.Implements t) : p.Consistent := by
  let r := IndDiagram.Family.ofLegs t p.stage _ hit
  intro i j u
  obtain ⟨l,a,b,same⟩ := r.commutes u
  refine ⟨l,a,b,congrArg Arrow.term same,fun e q => ?_⟩
  exact (congrArg (fun w : D.F.obj i ⟶ E.F.obj l => w.carries (Exchange.unit e) q) same).to_iff

def assemble (d : Local D) (e : Local E) (ok : p.Consistent) : IndDiagram.Family D E where
  stage := p.stage
  leg i := (p.reader i).view
  commutes := by
    intro i j u
    obtain ⟨l,a,b,compare⟩ := ok u
    exact ⟨l,a,b,(at_one (((d u).compose (p.reader j).factors).compose (e a))
      ((p.reader i).factors.compose (e b))).mp compare⟩

theorem determined {t t' : D.value ⟶ E.value} (one : p.Implements t) (two : p.Implements t') :
    t = t' := IndDiagram.hom_ext (fun i => (one i).symm.trans (two i))

theorem exact (d : Local D) (e : Local E) :
    p.Consistent ↔ ∃! t, p.Implements t := by
  constructor
  · intro ok
    let r := p.assemble d e ok
    have correct : p.Implements r.hom := r.rep
    exact ⟨_,correct,fun _ h => p.determined h correct⟩
  rintro ⟨_,yes,_⟩
  exact p.necessary yes

def comp (q : Plans E F) : Plans D F where
  stage i := q.stage (p.stage i)
  reader i := (p.reader i).comp (q.reader (p.stage i))

theorem follows {t : D.value ⟶ E.value} {v : E.value ⟶ F.value}
    (q : Plans E F) (one : p.Implements t) (two : q.Implements v) :
    (p.comp q).Implements (t ≫ v) := by
  intro i
  rw [comp,Program.view_comp]
  exact (one i).comp (two (p.stage i))

theorem stagewise {t : D.value ⟶ E.value} (hit : p.Implements t) : Online.Stagewise t :=
  fun i => ⟨p.stage i,(p.reader i).view,hit i,(p.reader i).all_choices⟩

end Plans

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
