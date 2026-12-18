module

public import Mettapedia.CognitiveArchitecture.CollectiveAgency.ResponseDiversity

/-!
# Certifying one reading per response group

The executable rule uses the arriving reports and their group labels.
It need not know which instruments are active, absent or mistaken.
A group is a unit of common error, not a proof of statistical independence.
Removing labels before grouping can change the result. Counting reports
does not by itself establish any participant's authorization.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.IndependentReadings

open TimelyControl ResponseDiversity

variable {I G A E : Type} [DecidableEq G] [DecidableEq A]

def backing (group : I → G) (incoming : List I) (read : I → Option A) (a : A) :=
  ((incoming.filter (fun i => read i == some a)).map group).toFinset

/-- Only an answer supported by more groups than the total error
    budget can be issued. No such certificate gives no verdict. -/
def decideSignal (group : I → G) (incoming : List I) (read : I → Option A) (wrong : ℕ) :=
  (incoming.filterMap read).find? (fun a => decide (wrong < (backing group incoming read a).card))

theorem backed (group : I → G) (incoming : List I) (read : I → Option A) (a : A) (g : G) :
    g ∈ backing group incoming read a ↔
      ∃ i ∈ incoming, read i = some a ∧ group i = g := by
  simp [backing,and_assoc]

theorem certified (env : Environment I G E) {silent wrong : ℕ}
    (w : Situation G E A silent wrong) (incoming : List I) {a : A}
    (large : wrong < (backing env.group incoming (observeAt (sense env silent wrong) w) a).card) :
    a = w.signal := by
  obtain ⟨g,m,ok⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt w.error_bound large)
  obtain ⟨i,_,reply,rfl⟩ := (backed ..).mp m
  unfold observeAt sense at reply
  dsimp only at reply
  split at reply
  · exact (Option.some.inj reply).symm
  cases reply

/-- Sound even when only some of the timely readings are used.
    Invalid raw inputs are outside this statement. -/
theorem sound (env : Environment I G E) {silent wrong : ℕ}
    (w : Situation G E A silent wrong) (incoming : List I) {a : A}
    (result : decideSignal env.group incoming (observeAt (sense env silent wrong) w) wrong =
      some a) : a = w.signal := by
  unfold decideSignal at result
  have check := List.find?_some result
  exact certified env w incoming (of_decide_eq_true check)

theorem present (group : I → G) (incoming : List I) (read : I → Option A)
    (a : A) (wrong : ℕ) (large : wrong < (backing group incoming read a).card) :
    ∃ r, decideSignal group incoming read wrong = some r := by
  obtain ⟨g,m⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) large)
  obtain ⟨i,arrived,reply,_⟩ := (backed ..).mp m
  cases eq : decideSignal group incoming read wrong with
  | none => exact ((List.find?_eq_none.mp eq) a (List.mem_filterMap.mpr ⟨i,arrived,reply⟩)
      (decide_eq_true large)).elim
  | some r => exact ⟨r,rfl⟩

theorem complete (env : Environment I G E) {silent wrong : ℕ}
    (w : Situation G E A silent wrong) (incoming : List I) (deadline : ℕ) (site : I)
    (received : ∀ i ∈ env.members, reaches env.edge deadline i site → i ∈ incoming)
    (enough : silent + 2 * wrong < (groups env deadline site w.regime).card) :
    decideSignal env.group incoming (observeAt (sense env silent wrong) w) wrong = some w.signal := by
  let gs := groups env deadline site w.regime
  let read := observeAt (sense env silent wrong) w
  have sub : gs \ (w.absent ∪ w.mistaken) ⊆ backing env.group incoming read w.signal := by
    intro g good
    obtain ⟨there,out⟩ := Finset.mem_sdiff.mp good
    obtain ⟨i,m,a,t,rfl⟩ := (member ..).mp there
    simp only [Finset.mem_union,not_or] at out
    have heard : i ∈ env.members ∧ env.active i w.regime ∧ env.group i ∉ w.absent := ⟨m,a,out.1⟩
    exact (backed ..).mpr ⟨i,received i m t,by simp [read,observeAt,sense,heard,out.2],rfl⟩
  have large : wrong < (backing env.group incoming read w.signal).card := by
    apply lt_of_lt_of_le _ (Finset.card_le_card sub)
    have one := Finset.card_union_le w.absent w.mistaken
    have two := Finset.le_card_sdiff (w.absent ∪ w.mistaken) gs
    have := w.silence_bound
    have := w.error_bound
    change silent + 2 * wrong < gs.card at enough
    omega
  obtain ⟨a,ok⟩ := present env.group incoming read _ wrong large
  exact ok.trans (congrArg some (sound env w incoming ok))

/-- The receiving client needs only distinct-group counts, not the
    groups' names. This is a statement on valid sensor histories. -/
theorem decided_iff (env : Environment I G E) {silent wrong : ℕ}
    (w : Situation G E A silent wrong) (incoming : List I) (a : A) :
    decideSignal env.group incoming (observeAt (sense env silent wrong) w) wrong = some a ↔
      wrong < (backing env.group incoming (observeAt (sense env silent wrong) w) a).card := by
  constructor
  · intro yes
    unfold decideSignal at yes
    have large := List.find?_some yes
    exact of_decide_eq_true large
  intro enough
  obtain ⟨b,ok⟩ := present _ _ _ a _ enough
  exact ok.trans (congrArg some
    ((sound env w incoming ok).trans (certified env w incoming enough).symm))

namespace Controls

/-- Five instruments. The first three report false, the last two true. -/
def readings (i : Fin 5) : Option Bool := some (decide (i.val ≥ 3))

def left (i : Fin 5) : Fin 3 := if i.val < 3 then 0 else if i.val = 3 then 1 else 2

def right (i : Fin 5) : Fin 3 := if i.val ≥ 3 then 0 else if i.val = 0 then 1 else 2

def allNodes : List (Fin 5) := [0,1,2,3,4]

theorem differential :
    decideSignal left allNodes readings 1 = some true ∧
    decideSignal right allNodes readings 1 = some false ∧
    decideSignal left [2,0,1,2,1,4,0] readings 1 = none ∧
    decideSignal left [3,0,1,2,1,4,0] readings 1 = some true ∧
    decideSignal id allNodes readings 1 = some false := by decide

abbrev Exposure := Finset (Fin 5)

def array (g : Fin 5 → Fin 3) : Environment (Fin 5) (Fin 3) Exposure where
  edge i j := i ≠ j
  members := Finset.univ
  active i exposure := i ∈ exposure
  group := g

def trial (v : Bool) : Situation (Fin 3) Exposure Bool 0 1 where
  regime := Finset.univ
  signal := v
  absent := ∅
  mistaken := {0}
  error _ := !v
  silence_bound := by decide
  error_bound := by decide

theorem same_readings :
    observeAt (sense (array left) 0 1) (trial true) = readings ∧
    observeAt (sense (array right) 0 1) (trial false) = readings := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [observeAt,sense,array,left,right,readings,trial]

theorem no_group_blind_solution :
    ¬ ∃ f : (Fin 5 → Option Bool) → Bool,
      f (observeAt (sense (array left) 0 1) (trial true)) = (trial true).signal ∧
      f (observeAt (sense (array right) 0 1) (trial false)) = (trial false).signal := by
  rintro ⟨f,x,y⟩
  rw [same_readings.1] at x
  rw [same_readings.2] at y
  cases x.symm.trans y

end Controls

end Mettapedia.CognitiveArchitecture.CollectiveAgency.IndependentReadings
