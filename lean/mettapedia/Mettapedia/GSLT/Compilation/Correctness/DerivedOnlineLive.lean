module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineStages
public import Mettapedia.GSLT.Compilation.Correctness.LiveProgramInd

/-!
# Live execution of sustainable interpretations

Compare complete translated scripts with the scripts produced by
controllers that can continue online. This comparison descends to
supported sets of alternatives through filtered change.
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
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)
open Live (Script encode translates substitutes)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)
  {K L M : Language} {D E : IndDiagram Language}

/-- The controller used for the submitted script must itself be
prepared to continue on any required input, starting at its own
initial state. -/
def carries (b : K ⟶ L) (p : Script X a prior K) (q : Script X a prior L) :=
  q.start = b.term p.start ∧ q.finish = b.term p.finish ∧
    ∃ u : Controller K.stage L.stage b.term, Selects b.carries u ∧
      ∃ t, substitutes u u.initial p.commands t q.commands

theorem decoded (b : K ⟶ L) (p : History K.stage) (q : History L.stage) :
    carries X a prior b (encode X a prior K p) (encode X a prior L q) ↔
      admitted b.carries b.term p q := by
  constructor
  · rintro ⟨left,right,u,serves,run⟩
    exact ⟨u,serves,(Live.substitution ..).mp ⟨left,right,run⟩⟩
  · rintro ⟨u,serves,ok⟩
    obtain ⟨left,right,run⟩ := (Live.substitution ..).mpr ok
    exact ⟨left,right,u,serves,run⟩

theorem same_scripts (b : K ⟶ L) :
    Sustainable b ↔ ∀ p q, translates X a prior b p q ↔ carries X a prior b p q := by
  constructor
  · intro h p q
    obtain ⟨x,rfl⟩ := Live.commands_surjective X a prior K p
    obtain ⟨y,rfl⟩ := Live.commands_surjective X a prior L q
    unfold Sustainable at h
    rw [Live.transport,decoded,h]
  · intro h
    unfold Sustainable
    funext p q
    have same := h (encode X a prior K p) (encode X a prior L q)
    rw [Live.transport,decoded] at same
    exact propext same.symm

def outputs (b : K ⟶ L) (ps : Set (History K.stage)) :=
  {s : Script X a prior L | ∃ p ∈ ps, carries X a prior b (encode X a prior K p) s}

theorem output_iff (b : K ⟶ L) (ok : Sustainable b) (ps : Set (History K.stage)) :
    outputs X a prior b ps = encode X a prior L '' histories.direct b ps := by
  ext s
  obtain ⟨q,rfl⟩ := Live.commands_surjective X a prior L s
  constructor
  · rintro ⟨p,m,h⟩
    exact ⟨q,⟨p,m,(Live.transport ..).mp (((same_scripts X a prior b).mp ok _ _).mpr h)⟩,rfl⟩
  · rintro ⟨q',⟨p,mem,step⟩,eq⟩
    obtain rfl := Live.commands_injective X a prior L eq
    exact ⟨p,mem,((same_scripts X a prior b).mp ok _ _).mp ((Live.transport ..).mpr step)⟩

theorem on_leg {f : D.value ⟶ E.value} {i : D.I} {j : E.I}
    {b : D.F.obj i ⟶ E.F.obj j} (rep : Represents f i j b)
    (ok : Sustainable b) (ps : Set (History (D.F.obj i).stage)) :
    (Live.strict X a prior).send f (Live.compile X a prior D (Derived.Growth.strict.pack D i ps)) =
      (Live.strict X a prior).pack E j (outputs X a prior b ps) := by
  rw [output_iff X a prior b ok ps]
  exact Live.on_leg X a prior rep ps

/-- One later leg works for every set of submitted proof histories
from this source stage, and for every later transition beyond it. -/
theorem beyond {f : D.value ⟶ E.value} (serves : Stagewise f) (grows : Transition E)
    {i : D.I} {j : E.I} {b : D.F.obj i ⟶ E.F.obj j} (rep : Represents f i j b) :
    ∃ k, ∃ u : j ⟶ k, ∀ l, ∀ v : k ⟶ l, ∀ ps : Set (History (D.F.obj i).stage),
      (Live.strict X a prior).send f (Live.compile X a prior D (Derived.Growth.strict.pack D i ps)) =
        (Live.strict X a prior).pack E l (outputs X a prior (b ≫ E.F.map (u ≫ v)) ps) := by
  obtain ⟨k,u,ok⟩ := serves.eventually grows rep
  exact ⟨k,u,fun l v => on_leg X a prior (later rep (u ≫ v)) (ok l v)⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
