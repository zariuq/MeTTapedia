module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineService

/-!
# Online selection along maps of filtered presentations

Stagewise selection is insensitive to the choice of representative
after further growth by total sustainable arrows. All the source
histories at one stage use the same leg. This is a semantic property
of a presentation, with no effectiveness assumption on the diagram.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

variable {D E F : IndDiagram Language}

/-- At each source stage there is a representative realizing every
choice online. A single target stage must work for all histories of
that source stage. -/
def Stagewise (f : D.value ⟶ E.value) :=
  ∀ i, ∃ j, ∃ a : D.F.obj i ⟶ E.F.obj j, Represents f i j a ∧ Sustainable a

/-- All input histories are covered at that representative. -/
def Universal (f : D.value ⟶ E.value) :=
  ∀ i, ∃ j, ∃ a : D.F.obj i ⟶ E.F.obj j, Represents f i j a ∧ Service a

theorem universal_id (D : IndDiagram Language) : Universal (𝟙 D.value) :=
  fun i => ⟨i,𝟙 _,IndDiagram.represents_id D i,service_id _⟩

variable {f : D.value ⟶ E.value} {g : E.value ⟶ F.value}

theorem Universal.stagewise (h : Universal f) : Stagewise f := by
  intro i
  obtain ⟨j,a,rep,ok⟩ := h i
  exact ⟨j,a,rep,ok.exact⟩

theorem Universal.comp (l : Universal f) (r : Universal g) : Universal (f ≫ g) := by
  intro i
  obtain ⟨j,a,x,h⟩ := l i
  obtain ⟨k,b,y,s⟩ := r j
  exact ⟨k,a ≫ b,x.comp y,h.comp s⟩

theorem Stagewise.comp (l : Stagewise f) (r : Universal g) : Stagewise (f ≫ g) := by
  intro i
  obtain ⟨j,a,x,h⟩ := l i
  obtain ⟨k,b,y,s⟩ := r j
  exact ⟨k,a ≫ b,x.comp y,h.then_service s⟩

/-- A representative carries enough data to choose a later stage,
without selecting any particular element of a proof fibre. -/
theorem later {i : D.I} {j k : E.I} {a : D.F.obj i ⟶ E.F.obj j}
    (h : Represents f i j a) (u : j ⟶ k) :
    Represents f i k (a ≫ E.F.map u) := by
  exact (h.iff _).mpr ⟨k,𝟙 _,u,by rw [E.F.map_id,Category.comp_id]⟩

theorem Stagewise.eventually (grows : Transition E) (h : Stagewise f)
    {i : D.I} {j : E.I} {a : D.F.obj i ⟶ E.F.obj j} (rep : Represents f i j a) :
    ∃ k, ∃ u : j ⟶ k, ∀ l, ∀ v : k ⟶ l,
      Sustainable (a ≫ E.F.map (u ≫ v)) := by
  obtain ⟨k,b,witness,ok⟩ := h i
  obtain ⟨m,u,v,eq⟩ := (witness.iff a).mp rep
  refine ⟨m,u,?_⟩
  intro l w
  rw [E.F.map_comp,← Category.assoc,eq]
  exact (ok.then_service (grows v)).then_service (grows w)

theorem eventual_iff (grows : Transition E) (f : D.value ⟶ E.value) :
    Stagewise f ↔ ∀ i j (a : D.F.obj i ⟶ E.F.obj j), Represents f i j a →
      ∃ k, ∃ u : j ⟶ k, ∀ l, ∀ v : k ⟶ l, Sustainable (a ≫ E.F.map (u ≫ v)) := by
  constructor
  · exact fun h _ _ _ rep => h.eventually grows rep
  intro ready i
  obtain ⟨j,a,rep⟩ := IndDiagram.exists_rep f i
  obtain ⟨k,u,ok⟩ := ready i j a rep
  exact ⟨k,_,later rep (u ≫ 𝟙 k),ok k (𝟙 k)⟩

/-- Totality cannot be repaired by postcomposition. The ability to
make the choices as the input arrives sometimes can. -/
theorem Universal.covers (h : Universal f)
    {i : D.I} {j : E.I} {a : D.F.obj i ⟶ E.F.obj j} (rep : Represents f i j a)
    (serial : histories.Serial E) (p : History (D.F.obj i).stage) :
    ∃ q, a.carries p q := by
  obtain ⟨k,b,witness,ok⟩ := h i
  obtain ⟨m,u,v,same⟩ := (witness.iff a).mp rep
  obtain ⟨q,left⟩ := ok.total p
  obtain ⟨r,right⟩ := serial v q
  have route : (a ≫ E.F.map u).carries p r := by rw [same];exact ⟨q,left,right⟩
  obtain ⟨s,h,_⟩ := route
  exact ⟨s,h⟩

theorem universal_iff (grows : Transition E) (f : D.value ⟶ E.value) :
    Universal f ↔ Stagewise f ∧
      ∀ i j (a : D.F.obj i ⟶ E.F.obj j), Represents f i j a →
        ∀ p, ∃ q, a.carries p q := by
  constructor
  · intro h
    exact ⟨h.stagewise,fun _ _ _ r => h.covers r (fun v => (grows v).total)⟩
  rintro ⟨h,all⟩ i
  obtain ⟨j,a,rep,ok⟩ := h i
  exact ⟨j,a,rep,ok,all i j a rep⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
