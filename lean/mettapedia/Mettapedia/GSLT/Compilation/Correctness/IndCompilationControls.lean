module

public import Mathlib.CategoryTheory.SingleObj
public import Mettapedia.GSLT.Compilation.Correctness.IndCompilation

/-!
# Controls for filtered compilation

Two parallel arrows at a single stage have different actions. One of them
identifies two judgments, only one of which the stage proves. The compiled
colimit answers both and refuses a third judgment. This distinguishes the
semantics from a union indexed just by the objects of the diagram.

A separate example shows why closed admissibility does not compose as
a test on rules when the next stage can add premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompilation.Controls

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.Binding (Signature MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

namespace Identifications

inductive Head where
  | known
  | copy
  | separate

abbrev sig : Signature := ⟨Unit, fun _ => Empty, fun _ => []⟩
abbrev closed : Frame sig := ⟨Empty, Empty.elim⟩
abbrev arity : Head → List (MetaArity sig) := fun _ => []

def claim (h : Head) : Judgment arity closed := ⟨h, [], .nil⟩
def G : Presentation arity := ⟨Unit, fun _ => ⟨closed, [], claim .known⟩⟩
abbrev stage := Stage.ofPresentation G closed

theorem holds_iff (h : Head) : G.Holds (claim h) ↔ h = .known := by
  constructor
  · intro p
    have only {x : Judgment arity closed} (hx : G.Holds x) : x.head = .known := by
      cases hx
      rfl
    exact only p
  · rintro rfl
    exact .rule (G := G) (B := closed) () (fun x => Empty.elim x) (fun _ m => nomatch m)

def project (j : Judgment arity closed) : Judgment arity closed :=
  match j.head with
  | .separate => claim .separate
  | _ => claim .known

def collapse : stage ⟶ stage :=
  byInstances project (fun i σ Γ _ => primitive G i closed σ Γ (fun _ m => nomatch m))

theorem idempotent : collapse ≫ collapse = collapse := by
  apply InferenceTheory.Translation.ext
  funext x
  change (project (project x.1), ()) = (project x.1, ())
  unfold project
  cases x.1.head <;> rfl

theorem noninjective : ¬ Function.Injective collapse.map := by
  intro h
  have e : (claim .known, ()) = (claim .copy, ()) := h rfl
  cases e

/-- Zero equalizes every parallel pair. -/
local instance : IsFiltered (SingleObj ℕ) where
  cocone_objs _ _ := ⟨SingleObj.star _, (1 : ℕ), (1 : ℕ), trivial⟩
  cocone_maps _ _ f g := ⟨SingleObj.star _, (0 : ℕ), (Nat.zero_mul f).trans (Nat.zero_mul g).symm⟩

def action (n : ℕ) : stage ⟶ stage := if n = 0 then collapse else 𝟙 stage

lemma action_mul (f g : ℕ) : action (g * f) = action f ≫ action g := by
  by_cases hf : f = 0 <;> by_cases hg : g = 0 <;>
    simp [action, hf, hg, idempotent]

def actions : SingleObj ℕ ⥤ Stage where
  obj _ := stage
  map n := action n
  map_id _ := rfl
  map_comp f g := action_mul f g

abbrev diagram : IndDiagram Stage where
  I := SingleObj ℕ
  F := actions

abbrev base : diagram.I := SingleObj.star ℕ
abbrev zero : base ⟶ base := (0 : ℕ)

/-- Different endomorphisms represent the same map of ind-objects. -/
theorem parallel :
    (diagram.F.map zero ≠ diagram.F.map (𝟙 base)) ∧
    IndDiagram.Represents (𝟙 diagram.value) base base collapse ∧
    IndDiagram.Represents (𝟙 diagram.value) base base (𝟙 stage) := by
  refine ⟨?_, ?_, IndDiagram.represents_id _ _⟩
  · intro h
    change collapse = 𝟙 stage at h
    exact noninjective (by rw [h]; exact Function.injective_id)
  · unfold IndDiagram.Represents
    rw [Category.comp_id]
    exact diagram.ι_naturality zero

/-- Local failure of the copy, a genuine compiled witness in the colimit,
and rejection of an unrelated judgment even after collapse. -/
theorem answers :
    ¬ Runs stage (claim .copy, ()) ∧
      Answer diagram base (claim .copy, ()) ∧
      ¬ Answer diagram base (claim .separate, ()) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have p := (G.transform_iff_holds _ stage.covers _ _).mp h
    cases (holds_iff .copy).mp p
  · exact (answer_iff _ _ _).mpr ⟨base, zero, (holds_iff .known).mpr rfl⟩
  · intro a
    obtain ⟨j, f, h⟩ := (answer_iff _ _ _).mp a
    have impossible := (holds_iff .separate).mp
    have p : G.Holds (claim .separate) := by
      have stable (n : ℕ) : (action n).map (claim .separate, ()) = (claim .separate, ()) := by
        unfold action
        split <;> rfl
      change G.Holds ((action f).map (claim .separate, ())).1 at h
      erw [stable f] at h
      exact h
    cases impossible p

end Identifications

namespace Admissibility

def implication : InferenceTheory := ⟨Bool, fun x ps => x = false ∧ ps = [true]⟩
def empty : InferenceTheory := ⟨Bool, fun _ _ => False⟩
def premise : InferenceTheory := ⟨Bool, fun x ps => x = true ∧ ps = []⟩

theorem empty_unprovable (x : empty.Judgment) : ¬ empty.Holds x := by
  intro h
  cases h with
  | hyp h => exact False.elim h
  | infer r _ => exact False.elim r

def inclusion : empty ⟶ premise where
  map := id
  realize := by intro _ _ r; exact False.elim r

theorem admissible_in_empty :
    ∀ x ps, implication.rule x ps → (∀ p ∈ ps, empty.Holds p) → empty.Holds x := by
  rintro x ps ⟨_, rfl⟩ h
  exact False.elim (empty_unprovable true (h _ List.mem_cons_self))

theorem fails_after_extension :
    premise.Holds (inclusion.map true) ∧ ¬ premise.Holds (inclusion.map false) := by
  refine ⟨.infer (ps := []) ⟨rfl, rfl⟩ (by simp), ?_⟩
  intro h
  cases h with
  | hyp h => exact False.elim h
  | infer r _ => exact Bool.false_ne_true r.1

theorem no_relative_translation :
    ¬ ∃ f : implication ⟶ empty, ∀ x, f.map x = x := by
  rintro ⟨f, h⟩
  have transfer := (f ≫ inclusion).realize (x := false) (ps := [true])
    ⟨rfl, rfl⟩ (Γ := fun _ => False) (by
      intro p mem
      obtain rfl := List.mem_singleton.mp mem
      change premise.Holds (inclusion.map (f.map true))
      erw [h true]
      exact fails_after_extension.1)
  change premise.Holds (inclusion.map (f.map false)) at transfer
  erw [h false] at transfer
  exact fails_after_extension.2 transfer

end Admissibility

end Mettapedia.GSLT.Compilation.Correctness.IndCompilation.Controls
