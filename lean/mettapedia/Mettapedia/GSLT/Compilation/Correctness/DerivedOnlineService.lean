module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineComposition
public import Mettapedia.GSLT.Compilation.Correctness.DerivedBranchingGrowth

/-!
# Which maps preserve all live choices?

Every partial function already realized by a family can be realized
online. A family of total actions gives a stronger service guarantee,
including for the exchange of two genuine binder proofs.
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

variable {K L M : Language}

/-- Every allowed pair has a controller covering the entire declared
domain. This domain may be proper or empty. -/
def Sustainable (a : K ⟶ L) := admitted a.carries a.term = a.carries

/-- A stronger property for growth, including all source histories. -/
structure Service (a : K ⟶ L) : Prop where
  exact : Sustainable a
  total : ∀ p, ∃ q, a.carries p q

theorem service_id (K : Language) : Service (𝟙 K) := by
  have functional : Single (𝟙 K : K ⟶ K).carries := by
    intro p q q' l r
    exact Option.some.inj (Eq.trans (Eq.symm l) r)
  have past := every (𝟙 K)
  exact ⟨(exact_past_future ..).mpr ⟨past,functional.closed past⟩,
    fun p => ⟨p,image_id p⟩⟩

theorem functional (a : K ⟶ L) (unique : Single a.carries) : Sustainable a :=
  (exact_past_future ..).mpr ⟨every a,unique.closed (every a)⟩

theorem Sustainable.comp {a : K ⟶ L} {b : L ⟶ M} (x : Sustainable a) (y : Sustainable b)
    (compatible : Compatible a.carries b.carries) : Sustainable (a ≫ b) :=
  full_composite (f := a.term) (g := b.term) compatible x y

theorem Sustainable.then_service {a : K ⟶ L} {b : L ⟶ M}
    (x : Sustainable a) (y : Service b) : Sustainable (a ≫ b) :=
  x.comp y.exact (total_compatible _ y.total)

theorem Service.comp {a : K ⟶ L} {b : L ⟶ M} (x : Service a) (y : Service b) :
    Service (a ≫ b) := by
  refine ⟨x.exact.then_service y,?_⟩
  intro p
  obtain ⟨q,left⟩ := x.total p
  obtain ⟨r,right⟩ := y.total q
  exact ⟨r,q,left,right⟩

theorem service_of_actions {f : State K.stage → State L.stage}
    {U : Set (Action K.stage L.stage f)} (inhabited : U.Nonempty) (all : ∀ u, @u ∈ U → Total u) :
    Service (Derived.choices (X := K) (Y := L) f U) := by
  have gives (u : Action K.stage L.stage f) (i : @u ∈ U) (p : History K.stage) :
      ∃ q, imageOf u p = some q :=
    Option.isSome_iff_exists.mp (Total.image (u := u) (all u i) p)
  constructor
  · unfold Sustainable
    funext p q
    apply propext
    refine ⟨(future _ _).allowed p q,?_⟩
    rintro ⟨u,i,ok⟩
    refine ⟨Controller.fixed u,⟨?_,?_⟩,(Controller.image_fixed u p).trans ok⟩
    · intro x y sent
      exact ⟨u,i,(Controller.image_fixed u x).symm.trans sent⟩
    · intro x _ _
      obtain ⟨z,hit⟩ := gives u i x
      exact ⟨z,(Controller.image_fixed u x).trans hit⟩
  · intro p
    obtain ⟨u,i⟩ := inhabited
    obtain ⟨q,ok⟩ := gives u i p
    exact ⟨q,u,i,ok⟩

theorem exchange (u : Exchange.Rule A) : Service (Exchange.arrow u) := by
  apply service_of_actions
  · exact ⟨Action.identity A,Or.inl rfl⟩
  rintro a (rfl|rfl)
  · intro _ _ e h; rfl
  · exact Exchange.total u

def Transition (D : IndDiagram Language) :=
  ∀ {i j : D.I} (v : i ⟶ j), Service (D.F.map v)

theorem exchanges (u : Exchange.Rule A)
    (J : Type) [PartialOrder J] [DecidableEq J] [IsFiltered J] :
    Transition (Exchange.stages u J) := by
  intro i j v
  change Service (if (i : J) = j then 𝟙 (⟨A⟩ : Language) else Exchange.arrow u)
  split
  · exact service_id _
  · exact exchange u

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
