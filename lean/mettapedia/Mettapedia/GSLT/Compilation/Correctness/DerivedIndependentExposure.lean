module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentFiltered

/-!
# Which ind-morphisms have stagewise independent proof readers?

One representative at each source stage must support binary cuts and
pastings. A supplied implementation gives the actual receiving live
scripts. Existence of an abstract predicate alone gives no algorithm
for finding the keys or for selecting the representatives.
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
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)
universe u

variable {K L : Language} {D E : IndDiagram Language}

/-- Interpret a requested row as a certificate. In the absence of a
decision procedure for the policy this construction is only a
mathematical representation. -/
noncomputable def proposed (r : Policy f) : Reader f (Row f) := by
  classical
  exact fun e row => if h : row.input = e ∧ r row then
    some (aligned row e ⟨rfl⟩ (congrArg Subtype.val h.1)) else none

theorem passes (r : Policy f) : Reader.permits (proposed r) = r := by
  funext row
  obtain ⟨e,b⟩ := row
  apply propext
  constructor
  · rintro ⟨⟨d,y⟩,ok⟩
    unfold proposed at ok
    split at ok
    · rename_i h
      have same : d = e := h.1
      subst d
      change some y = some b at ok
      cases ok
      exact h.2
    contradiction
  · intro h
    refine ⟨⟨e,b⟩,?_⟩
    unfold proposed
    rw [dite_eq_left (And.intro rfl h)]
    rfl

theorem represented (a : K ⟶ L) : Factors a ↔ ∃ p : Program K L, p.view = a := by
  constructor
  · intro h
    refine ⟨⟨Row a.term,a.term,proposed (restrict a)⟩,?_⟩
    change lift (Reader.permits (proposed (restrict a))) = a
    rw [passes]
    exact (recognized ..).mp h
  · rintro ⟨p,rfl⟩
    exact p.factors

theorem represented_ind (t : D.value ⟶ E.value) :
    (∀ i, ∃ j, ∃ a : D.F.obj i ⟶ E.F.obj j, Represents t i j a ∧ Factors a) ↔
      ∃ plans : Plans D E, plans.Implements t := by
  constructor
  · intro covered
    have stage (i : D.I) : ∃ j, ∃ p : Program (D.F.obj i) (E.F.obj j),
        Represents t i j p.view := by
      obtain ⟨j,a,rep,locality⟩ := covered i
      obtain ⟨p,rfl⟩ := (represented a).mp locality
      exact ⟨j,p,rep⟩
    choose j p ok using stage
    exact ⟨⟨j,p⟩,ok⟩
  · rintro ⟨plans,ok⟩ i
    exact ⟨_,_,ok i,(plans.reader i).factors⟩

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G)

def scripts (r : Program K L) (ps : Set (History K.stage)) :=
  {z : Live.Script X a prior L | ∃ p ∈ ps, ∃ ks q,
    r.run p ks = some q ∧ Live.encode X a prior L q = z}

theorem scripts_eq (r : Program K L) (ps : Set (History K.stage)) :
    scripts X a prior r ps = Online.outputs X a prior r.view ps := by
  rw [Online.output_iff _ _ _ _ r.all_choices]
  ext z
  constructor
  · rintro ⟨p,mem,ks,q,answer,rfl⟩
    exact ⟨q,⟨p,mem,(r.correct ..).mpr ⟨_,answer⟩⟩,rfl⟩
  · rintro ⟨q,⟨p,mem,sent⟩,rfl⟩
    obtain ⟨ks,answer⟩ := (r.correct ..).mp sent
    exact ⟨p,mem,ks,q,answer,rfl⟩

/-- On every source representative, the resulting supported set of
scripts is obtained by running exactly the supplied keyed reader. -/
theorem compiled {t : D.value ⟶ E.value} {plans : Plans D E}
    (ok : plans.Implements t) (i : D.I) (ps : Set (History (D.F.obj i).stage)) :
    (Live.strict X a prior).send t (Live.compile X a prior D (Derived.Growth.strict.pack D i ps)) =
      (Live.strict X a prior).pack E (plans.stage i) (scripts X a prior (plans.reader i) ps) := by
  rw [scripts_eq]
  exact Online.on_leg X a prior (ok i) (plans.reader i).all_choices ps

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
