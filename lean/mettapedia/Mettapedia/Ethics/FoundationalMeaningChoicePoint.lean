module

public import Mettapedia.Ethics.ChoicePointParadigms
public import Mettapedia.GSLT.Causality.HistoryPolicy

/-! # Situated purposes and the choices they warrant

An interpretation supplies causal outcomes for each feasible action, the
authority to undertake it, and a purpose against which its outcomes are read.
All-outcomes success is one specific decision contract. A choice point
retains every qualifying alternative. Different interpretations may share
the same physical dynamics.

A set of possible histories represents the agent's current evidence. The
guaranteed actions and the histories compatible with a proposed menu form
an antitone Galois connection. Physical possibility and the agent's beliefs
about it can be read separately by choosing their respective models.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Ethics.FoundationalMeaningChoicePoint

variable {W A Y K : Type*}

structure Interpretation (W A Y : Type*) where
  feasible : W → A → Prop
  outcomes : W → A → Set Y
  authority : W → A → Prop
  purpose : W → A → Y → Prop

def warranted (m : Interpretation W A Y) (w : W) (a : A) : Prop :=
  m.feasible w a ∧ m.authority w a ∧ (m.outcomes w a).Nonempty ∧
    ∀ y ∈ m.outcomes w a, m.purpose w a y

/-- Turn any selected action family into the existing ethical choice-point
representation using the declared formula for doing each action. -/
def asChoicePoint {World : Type*} (doing : A → Formula World) (options : Set A) : ChoicePoint World :=
  doing '' options

/-- Common commitments for an information set under a specified contract. -/
def common (r : W → A → Prop) (cell : Set W) : Set A := {a | ∀ w ∈ cell, r w a}

def compatible (r : W → A → Prop) (menu : Set A) : Set W := {w | ∀ a ∈ menu, r w a}

/-- Ordering action menus by reverse inclusion gives the usual polarity
between information sets and the commitments warranted throughout them. -/
theorem choice_galois (r : W → A → Prop) :
    GaloisConnection (fun c : Set W => OrderDual.toDual (common r c))
      (fun m : (Set A)ᵒᵈ => compatible r (OrderDual.ofDual m)) := by
  intro c m
  exact ⟨fun h w hw a ha => h ha w hw, fun h a ha w hw => h hw a ha⟩

theorem common_image (r : W → A → Prop) (f : K → W) (c : Set K) :
    common (fun k => r (f k)) c = common r (f '' c) := by
  ext a
  exact ⟨fun h _ ⟨k,hk,e⟩ => e ▸ h k hk, fun h k hk => h _ ⟨k,hk,rfl⟩⟩

theorem common_union (r : W → A → Prop) (c d : Set W) :
    common r (c ∪ d) = common r c ∩ common r d := by
  ext a
  exact ⟨fun h => ⟨fun w hw => h w (.inl hw), fun w hw => h w (.inr hw)⟩,
    fun ⟨left,right⟩ w h => h.elim (left w) (right w)⟩

/-- An observation-only decision rule exists precisely when each reachable
observation admits at least one common commitment. No uniqueness is required. -/
theorem choose_through_observation (m : Interpretation W A Y) (view : W → K) :
    (∃ select : Set.range view → A, ∀ w, warranted m w (select ⟨view w,w,rfl⟩)) ↔
      ∀ k ∈ Set.range view, (common (warranted m) {w | view w = k}).Nonempty :=
  GSLT.Causality.HistoryPolicy.decision_exists_iff view (warranted m)

/-- If the cell contains the actual history, every common commitment is
physically feasible and authorized there. -/
theorem commitment_at_actual (m : Interpretation W A Y) {c : Set W} {w : W} {a : A}
    (actual : w ∈ c) (allowed : a ∈ common (warranted m) c) :
    m.feasible w a ∧ m.authority w a := ⟨(allowed w actual).1,(allowed w actual).2.1⟩

/-- Local decision policies paste precisely when they prescribe the same
action on the intersection of their *visible* images. Disjoint families of
underlying worlds can still share an observation. -/
theorem glue_choices_iff (view : W → K) (r : W → A → Prop) (c d : Set W)
    (left right : K → A) (hc : ∀ w ∈ c, r w (left (view w))) (hd : ∀ w ∈ d, r w (right (view w))) :
    (∃ f : K → A, Set.EqOn f left (view '' c) ∧ Set.EqOn f right (view '' d) ∧
      ∀ w ∈ c ∪ d, r w (f (view w))) ↔
      Set.EqOn left right ((view '' c) ∩ (view '' d)) := by
  constructor
  · rintro ⟨_,l,r',_⟩ k ⟨kc,kd⟩
    exact (l kc).symm.trans (r' kd)
  · intro agree
    classical
    let f := fun k => if k ∈ view '' c then left k else right k
    have l : Set.EqOn f left (view '' c) := fun _ h => ite_eq_left h
    have r' : Set.EqOn f right (view '' d) := by
      intro k kd
      by_cases kc : k ∈ view '' c
      · exact (l kc).trans (agree ⟨kc,kd⟩)
      · exact ite_eq_right kc
    refine ⟨f,l,r',?_⟩
    rintro w (wc | wd)
    · rw [l ⟨w,wc,rfl⟩]; exact hc w wc
    · rw [r' ⟨w,wd,rfl⟩]; exact hd w wd

open ChoicePointParadigms in
/-- Specializing the menu to the actual enabled actions of the authored
operational scene recovers its existing formal-ethics choice point. -/
theorem authored_menu (count : ℕ) (world : Mettapedia.OSLF.MeTTaIL.Syntax.Pattern) :
    asChoicePoint doing {a | a ∈ enabledActions count world} = choicePointOf count world := by
  ext φ
  exact ⟨fun ⟨a,ha,h⟩ => ⟨a,ha,h.symm⟩, fun ⟨a,ha,h⟩ => ⟨a,ha,h.symm⟩⟩

end Mettapedia.Ethics.FoundationalMeaningChoicePoint
