module

public import Mathlib.Data.Set.Function
public import Mathlib.Data.List.Basic

/-!
# When a question can be omitted from a decision

At each live history an independently supplied law permits a set of
actions. A view is sufficient if every occupied fibre has a common
permitted action. A partial policy needs no inhabitant on unused views.

The choice sets can come from progress ranks, preservation of a fixed
observation, or a stricter combination of requirements. The theorem
does not authorize mixing independently winning policies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.UniformDecision

variable {H A V W : Type*}
variable (live : H → Prop) (view : H → V) (allow : H → A → Prop)

def Common (v : V) (a : A) : Prop :=
  ∀ h, live h → view h = v → allow h a

def Realizes (p : V → Option A) : Prop :=
  ∀ h, live h → ∃ a, p (view h) = some a ∧ allow h a

theorem sufficient_iff :
    (∃ p, Realizes live view allow p) ↔
      ∀ v, (∃ h, live h ∧ view h = v) → ∃ a, Common live view allow v a := by
  classical
  constructor
  · rintro ⟨p,hp⟩ _ ⟨h,lh,rfl⟩
    obtain ⟨a,choice,_⟩ := hp h lh
    refine ⟨a,fun k lk eq => ?_⟩
    obtain ⟨b,hb,hb'⟩ := hp k lk
    rw [eq,choice] at hb
    exact Option.some.inj hb ▸ hb'
  · intro all
    let p : V → Option A := fun v =>
      if h : ∃ a, Common live view allow v a then some h.choose else none
    refine ⟨p,fun h lh => ?_⟩
    have e := all (view h) ⟨h,lh,rfl⟩
    exact ⟨e.choose, by simp [p,e], e.choose_spec h lh rfl⟩

/-- Refusing to omit a question has a concrete obstruction. Each candidate
is ruled out somewhere in one occupied class. It need not be the same pair
of histories for all the candidates. -/
theorem obstruction_iff :
    (¬∃ p, Realizes live view allow p) ↔
      ∃ v, (∃ h, live h ∧ view h = v) ∧
        ∀ a, ∃ h, live h ∧ view h = v ∧ ¬allow h a := by
  rw [sufficient_iff]
  simp only [Common, not_forall, not_exists, exists_prop]

theorem refine (better : H → W) (forget : W → V)
    (agrees : ∀ h, live h → forget (better h) = view h) (p : V → Option A)
    (ok : Realizes live view allow p) : Realizes live better allow (p ∘ forget) := by
  intro h lh
  simpa only [Function.comp_apply, agrees h lh] using ok h lh

/-- When the action is specified uniquely, two histories suffice to witness
every failure. -/
theorem exact_iff (answer : H → A) :
    (∃ p, Realizes live view (fun h a => a = answer h) p) ↔
      ∀ h k, live h → live k → view h = view k → answer h = answer k := by
  rw [sufficient_iff]
  constructor
  · intro all h k lh lk e
    obtain ⟨a,ok⟩ := all (view k) ⟨k,lk,rfl⟩
    exact (ok h lh e).symm.trans (ok k lk rfl)
  · rintro same _ ⟨h,lh,rfl⟩
    exact ⟨answer h,fun k lk e => same h k lh lk e.symm⟩

/-- The first action valid on all the listed histories. -/
def select (histories : List H) (actions : List A) (test : H → A → Bool) : Option A :=
  actions.find? fun a => histories.all fun h => test h a

theorem select_sound {histories : List H} {actions : List A} {test : H → A → Bool} {a : A}
    (found : select histories actions test = some a) :
    a ∈ actions ∧ ∀ h ∈ histories, test h a = true := by
  unfold select at found
  have valid := List.find?_some found
  exact ⟨List.mem_of_find?_eq_some found, List.all_eq_true.mp valid⟩

theorem select_none_iff (histories : List H) (actions : List A) (test : H → A → Bool) :
    select histories actions test = none ↔
      ∀ a ∈ actions, ∃ h ∈ histories, test h a = false := by
  simp [select, List.find?_eq_none, List.all_eq_true]

/-- Every pair of menus has a common element. Their intersection is empty. -/
theorem pairwise_insufficient :
    (∀ i j : Fin 3, ∃ a : Fin 3, i ≠ a ∧ j ≠ a) ∧
    ¬∃ p, Realizes (fun _ : Fin 3 => True) (fun _ => ()) (fun h a => h ≠ a) p := by
  refine ⟨by decide, (obstruction_iff ..).mpr ?_⟩
  exact ⟨(), ⟨0,trivial,rfl⟩, fun a => ⟨a,trivial,rfl,not_not.mpr rfl⟩⟩

end Mettapedia.GSLT.Control.UniformDecision
