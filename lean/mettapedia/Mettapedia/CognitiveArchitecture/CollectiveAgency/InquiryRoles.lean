module

public import Mettapedia.Ethics.ContingentChoicePolicy
public import Mettapedia.CognitiveArchitecture.ChoiceInteraction
public import Mettapedia.CognitiveArchitecture.ReciprocalInteraction

/-!
# Who has to be present for a contingent plan?

A member provides access to an inquiry channel. Its presence does
not compel a reply, grant permission to commit, or license viewing
private state. We compute the channels needed under *reachable*
replies of each plan, including later inquiries after an intervention.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.InquiryRoles

open Mettapedia.Ethics.ContingentChoice

variable {W A Q B I : Type*} (p : Problem W A Q B)

def restrict (enabled : Q → Bool) : Problem W A Q B :=
  {p with mayAsk := fun w q => p.mayAsk w q && enabled q}

def needed : {n : ℕ} → Plan A Q B n → W → List Q
  | _, .suspend, _ => []
  | _, .commit _, _ => []
  | _, .ask q k, w => q :: (p.respond w q).flatMap
      fun out => needed (k out.1) out.2

theorem works_iff (enabled : Q → Bool) {n : ℕ} (plan : Plan A Q B n) (w : W) :
    (restrict p enabled).works plan w ↔
      p.works plan w ∧ ∀ q ∈ needed p plan w, enabled q = true := by
  induction plan generalizing w with
  | suspend => simp [Problem.works]
  | commit a => simp [Problem.works,restrict,needed]
  | ask q k ih =>
    simp only [restrict, Problem.works,Problem.usable,Bool.and_eq_true,needed,
      List.mem_cons,List.mem_flatMap]
    constructor
    · rintro ⟨listed,⟨⟨may,can⟩,nonempty⟩,kids⟩
      refine ⟨⟨listed,⟨may,nonempty⟩,fun out h => ((ih _ _).mp (kids out h)).1⟩,?_⟩
      rintro a (rfl|⟨out,h,mem⟩)
      · exact can
      exact ((ih _ _).mp (kids out h)).2 _ mem
    rintro ⟨⟨listed,⟨may,nonempty⟩,kids⟩,used⟩
    exact ⟨listed,⟨⟨may,used _ (.inl rfl)⟩,nonempty⟩,
      fun out h => (ih _ _).mpr ⟨kids out h,fun a m => used a (.inr ⟨out,h,m⟩)⟩⟩

theorem relax {enabled available : Q → Bool}
    (inc : ∀ q, enabled q = true → available q = true)
    {n : ℕ} {plan : Plan A Q B n} {w : W}
    (h : (restrict p enabled).works plan w) : (restrict p available).works plan w := by
  obtain ⟨ok,support⟩ := (works_iff ..).mp h
  exact (works_iff ..).mpr ⟨ok,fun q hq => inc q (support _ hq)⟩

theorem execution_uses {n : ℕ} {plan : Plan A Q B n} {w last : W}
    {log : List (Q × B)} {a : A} (run : p.Execution plan w log a last) :
    ∀ q ∈ log.map Prod.fst, q ∈ needed p plan w := by
  induction run with
  | commit => simp
  | @ask n q k w v last b log a step _ ih =>
    intro x h
    rw [List.map_cons,List.mem_cons] at h
    rw [needed,List.mem_cons]
    exact h.imp_right fun mem => List.mem_flatMap.mpr ⟨(b,v),step,ih _ mem⟩

/-- For a successful plan, no question was charged merely because
it occurs in an unreachable arm. -/
theorem used_iff {n : ℕ} (plan : Plan A Q B n) (w : W) (safe : p.works plan w) (q : Q) :
    q ∈ needed p plan w ↔
      ∃ log a last, p.Execution plan w log a last ∧ q ∈ log.map Prod.fst := by
  refine ⟨?_,fun ⟨_,_,_,run,mem⟩ => execution_uses p run _ mem⟩
  induction plan generalizing w with
  | suspend => exact safe.elim
  | commit => simp [needed]
  | ask a k ih =>
    intro used
    rw [needed,List.mem_cons] at used
    rcases used with rfl|sub
    · obtain ⟨_,_,_,run⟩ := p.works_has_execution _ w safe
      refine ⟨_,_,_,run,?_⟩
      cases run
      exact List.mem_cons_self
    obtain ⟨⟨b,v⟩,step,req⟩ := List.mem_flatMap.mp sub
    obtain ⟨_,_,_,run,later⟩ := ih b v (safe.2.2 _ step) req
    exact ⟨_,_,_,.ask step run,List.mem_cons_of_mem _ later⟩

variable (provides : I → Q → Bool) [DecidableEq B]

def enables (team : List I) (q : Q) := team.any fun i => provides i q

def covers {n : ℕ} (team : List I) (plan : Plan A Q B n) (initial : List W) :=
  ∀ w ∈ initial, ∀ q ∈ needed p plan w, ∃ i ∈ team, provides i q = true

theorem sufficient_iff (team : List I) (budget : ℕ) {initial : List W}
    (used : ∃ w, w ∈ initial) :
    (restrict p (enables provides team)).solvable budget initial = true ↔
      ∃ plan : Plan A Q B budget,
        (∀ w ∈ initial, p.works plan w) ∧ covers p provides team plan initial := by
  rw [Problem.solvable_iff _ _ _ used]
  apply exists_congr
  intro plan
  simp only [works_iff,enables,List.any_eq_true,covers]
  exact ⟨fun h => ⟨fun _ m => (h _ m).1,fun _ m => (h _ m).2⟩,
    fun h w m => ⟨h.1 w m,h.2 w m⟩⟩

theorem enlarge {small large : List I} (more : ∀ i ∈ small, i ∈ large)
    (budget : ℕ) {initial : List W}
    (can : (restrict p (enables provides small)).solvable budget initial = true) :
    (restrict p (enables provides large)).solvable budget initial = true := by
  by_cases used : ∃ w, w ∈ initial
  · rw [sufficient_iff p provides _ _ used] at can ⊢
    obtain ⟨plan,ok,avail⟩ := can
    refine ⟨plan,ok,fun w mem q req => ?_⟩
    obtain ⟨i,m,e⟩ := avail w mem q req
    exact ⟨i,more _ m,e⟩
  have empty : initial = [] := by cases initial <;> simp_all
  rw [empty,Problem.inconsistent_cell_unresolved] at can
  cases can

section Execution
open Mettapedia.GSLT.Dynamics.IndexedPolynomialProtocol

theorem progress {W A Q B : Type} [DecidableEq B] (plant : Problem W A Q B)
    (access : I → Q → Bool) (team : List I) (budget : ℕ) {initial : List W}
    (used : ∃ w, w ∈ initial) :
    (∃ t, (lts (ChoiceInteraction.protocol (restrict plant (enables access team)))).Step
      (.deliberating budget initial) t) ↔
    ∃ plan : Plan A Q B budget, (∀ w ∈ initial, plant.works plan w) ∧
      covers plant access team plan initial :=
  (ChoiceInteraction.progress_iff ..).trans (sufficient_iff plant access team budget used)

end Execution

/-- Extra budget need not be spent. -/
def slack (m : ℕ) : {n : ℕ} → Plan A Q B n → Plan A Q B (m+n)
  | _, .suspend => .suspend
  | _, .commit a => .commit a
  | _, .ask q k => .ask q (fun b => slack m (k b))

omit [DecidableEq B] in
theorem slack_works (m : ℕ) {n : ℕ} (plan : Plan A Q B n) (w : W) :
    p.works (slack m plan) w ↔ p.works plan w := by
  induction plan generalizing w with
  | suspend => rfl
  | commit => rfl
  | ask _ _ ih => simp only [slack,Problem.works,ih]

theorem more_time {n m : ℕ} {initial : List W} (le : n ≤ m)
    (can : p.solvable n initial = true) : p.solvable m initial = true := by
  by_cases used : ∃ w, w ∈ initial
  · obtain ⟨plan,ok⟩ := (p.solvable_iff n initial used).mp can
    rw [← Nat.sub_add_cancel le]
    exact (p.solvable_iff _ _ used).mpr
      ⟨slack _ plan,fun w h => (slack_works ..).mpr (ok w h)⟩
  have empty : initial = [] := by cases initial <;> simp_all
  rw [empty,Problem.inconsistent_cell_unresolved] at can
  cases can

/-- The order of restricting communication and coupling a participant
    with private memory has no effect on authorized moves. -/
theorem restrict_couple {W M A Q B : Type*} (p : Problem W A Q B)
    (peer : ReciprocalInteraction.Participant W M A Q B) (enabled : Q → Bool) :
    ReciprocalInteraction.couple (restrict p enabled) peer =
    restrict (ReciprocalInteraction.couple p peer) enabled := by
  simp only [restrict, ReciprocalInteraction.couple]
  congr 1
  funext x q
  exact Bool.and_right_comm ..

end Mettapedia.CognitiveArchitecture.CollectiveAgency.InquiryRoles
