module

public import Mettapedia.GSLT.Core.InevitableListings
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Finite
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Inevitable

/-!
# Progress on an explored part of an open transition system

A round only consults witnessed successors. They may form a finite graph
inside an infinite or infinitely branching language. At an unfinished
state the graph may refute progress using only a known cycle, even if a
new exit can still be found. A finite answer says exactly what is forced
by the observations when the goal remains possible somewhere.

The partial goal can itself observe the surrounding system. Soundness
only asks for agreement of the decided goal tests, and exactness about
independent completions is kept separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic

open Mettapedia.GSLT.InevitableObservation

universe u

namespace Listed

variable {X : Type u}

/-- Materialize each approximation once. Positions of equal states may
be repeated in the region. All updates in a round use the previous set. -/
def collect (region : List X) (test : List X → X → Bool) : ℕ → List X
  | 0 => []
  | n+1 =>
    let previous := collect region test n
    region.filter (test previous)

/-- Local fixed-point evaluation. Outside the listed region no
enumeration, decidable predicate or closure property is needed. -/
theorem mem_collect_iff (region : List X) (test : List X → X → Bool) (F : Set X →o Set X)
    (locality : ∀ (xs : List X) (Z : Set X), (∀ x ∈ region, x ∈ xs ↔ x ∈ Z) →
      ∀ x ∈ region, test xs x = true ↔ x ∈ F Z)
    {x : X} (inside : x ∈ region) : x ∈ collect region test region.length ↔ x ∈ F.lfp := by
  classical
  let R := {z // z ∈ region}
  let support := fun p : R → Bool => {z | ∃ hz : z ∈ region, p ⟨z,hz⟩ = true}
  let op := fun (p : R → Bool) (z : R) => decide (z.val ∈ F (support p))
  have mono : ∀ p q, Le p q → Le (op p) (op q) := by
    intro p q le z h
    have incl : support p ⊆ support q := by
      rintro y ⟨m,hit⟩
      exact ⟨m,le _ hit⟩
    exact decide_eq_true (F.mono incl (of_decide_eq_true h))
  have eq (k : ℕ) : ∀ z ∈ region, z ∈ collect region test k ↔ z ∈ support (up op k) := by
    induction k with
    | zero => simp [collect,support,up]
    | succ k ih =>
      intro z m
      rw [collect,List.mem_filter,and_iff_right m,locality _ _ ih z m]
      simp only [support,Set.mem_ofPred_eq,up,op,decide_eq_true_eq,exists_prop,and_iff_right m]
  have stable : op (up op region.length) = up op region.length := by
    simpa only [List.length_attach] using up_stable mono (elements := region.attach) (List.mem_attach region)
  constructor
  · intro h
    obtain ⟨m,win⟩ := (eq _ x inside).mp h
    have safe : ∀ k, support (up op k) ⊆ F.lfp := by
      intro k
      induction k with
      | zero => simp [support,up]
      | succ k ih =>
        rintro z ⟨_,hit⟩
        exact F.map_le_lfp ih (of_decide_eq_true hit)
    exact safe _ ⟨m,win⟩
  · intro h
    let cover := {z | z ∈ region → z ∈ support (up op region.length)}
    have closed : F cover ⊆ cover := by
      intro z member m
      have agree : ∀ t ∈ region, t ∈ collect region test region.length ↔ t ∈ cover := by
        intro t ht
        exact (eq _ t ht).trans ⟨fun win _ => win, fun win => win ht⟩
      have recorded : z ∈ collect region test (region.length+1) :=
        List.mem_filter.mpr ⟨m,(locality _ _ agree z m).mpr member⟩
      have next := (eq _ z m).mp recorded
      rw [up,stable] at next
      exact next
    exact (eq _ x inside).mpr (F.lfp_le closed h inside)

end Listed

/-- The selected step may have any number of missing successors. Closed
lists need only cover the relation, so duplicates and order are immaterial. -/
structure ProgressSurvey (X : Type u) where
  next : X → List X
  complete : X → Bool
  test : X → Option Bool

namespace ProgressSurvey

variable {X : Type u} (L : ProgressSurvey X) {region : List X} {s : X}

def listing : Listing X where
  seen x y := y ∈ L.next x
  complete x := L.complete x = true
  test := L.test

/-- Only the witnessed graph has to fit in the region. -/
def Closed (region : List X) : Prop := ∀ x ∈ region, ∀ y ∈ L.next x, y ∈ region

/-- One unknown move is allowed to find a successful state. If such a
state is known impossible, use the whole-carrier check below. -/
def optimistic : Set X →o Set X where
  toFun Z := {x | L.test x ≠ some false ∨
    ((∃ y, y ∈ L.next x) ∨ L.complete x ≠ true) ∧ ∀ y ∈ L.next x, y ∈ Z}
  monotone' := by
    intro U V incl x h
    exact h.imp_right fun ⟨e,all⟩ => ⟨e,fun y a => incl (all y a)⟩

theorem feasible_le : L.listing.feasible.lfp ⊆ L.optimistic.lfp := by
  apply OrderHom.lfp.mono
  rintro Z x (ok | ⟨enabled,all⟩)
  · exact .inl ok
  · exact .inr ⟨enabled.imp_right And.left,all⟩

theorem optimistic_eq (candidate : ∃ t, L.test t ≠ some false) :
    L.optimistic.lfp = L.listing.feasible.lfp := by
  refine le_antisymm ?_ L.feasible_le
  apply OrderHom.lfp.mono
  rintro Z x (ok | ⟨enabled,all⟩)
  · exact .inl ok
  · exact .inr ⟨enabled.imp_right (fun e => ⟨e,candidate⟩),all⟩

variable [DecidableEq X]

def lowerStep (won : List X) (x : X) : Bool :=
  L.test x == some true ||
    (L.complete x && !(L.next x).isEmpty && (L.next x).all fun y => decide (y ∈ won))

def upperStep (won : List X) (x : X) : Bool :=
  L.test x != some false ||
    ((!(L.next x).isEmpty || !L.complete x) && (L.next x).all fun y => decide (y ∈ won))

omit [DecidableEq X] in
private theorem nonempty (xs : List X) : (!xs.isEmpty) = true ↔ ∃ y, y ∈ xs := by
  cases xs <;> simp

theorem lower_exact (closed : L.Closed region) (inside : s ∈ region) :
    s ∈ Listed.collect region L.lowerStep region.length ↔ s ∈ L.listing.guarantee.lfp := by
  refine Listed.mem_collect_iff _ _ _ ?_ inside
  intro xs Z agree x hx
  have hits : (∀ y ∈ L.next x, y ∈ xs) ↔ ∀ y ∈ L.next x, y ∈ Z :=
    forall_congr' fun y => forall_congr' fun hy => agree y (closed x hx y hy)
  simp only [lowerStep,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,nonempty,List.all_eq_true,
    decide_eq_true_eq,hits,and_assoc]
  rfl

theorem upper_exact (closed : L.Closed region) (inside : s ∈ region) :
    s ∈ Listed.collect region L.upperStep region.length ↔ s ∈ L.optimistic.lfp := by
  refine Listed.mem_collect_iff _ _ _ ?_ inside
  intro xs Z agree x hx
  have hits : (∀ y ∈ L.next x, y ∈ xs) ↔ ∀ y ∈ L.next x, y ∈ Z :=
    forall_congr' fun y => forall_congr' fun hy => agree y (closed x hx y hy)
  have missing : (!L.complete x) = true ↔ L.complete x ≠ true := by cases L.complete x <;> decide
  simp only [upperStep,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,nonempty,List.all_eq_true,
    decide_eq_true_eq,hits,missing]
  rfl

instance (L : ProgressSurvey X) (region : List X) : Decidable (L.Closed region) := by
  unfold Closed
  infer_instance

/-- A missing known endpoint suspends the local calculation. -/
def answer (region : List X) (x : X) : Option Bool :=
  if x ∈ region ∧ L.Closed region then
    if x ∈ Listed.collect region L.lowerStep region.length then some true
    else if x ∈ Listed.collect region L.upperStep region.length then none else some false
  else none

theorem lower_upper (closed : L.Closed region) (inside : s ∈ region) :
    s ∈ Listed.collect region L.lowerStep region.length →
      s ∈ Listed.collect region L.upperStep region.length := by
  rw [L.lower_exact closed inside,L.upper_exact closed inside,L.listing.guarantee_iff]
  exact fun h => L.feasible_le (L.listing.feasible_iff.mpr ⟨_,h L.listing.bounds.adverse⟩)

theorem established_iff (closed : L.Closed region) (inside : s ∈ region) :
    L.answer region s = some true ↔
      ∀ C : L.listing.bounds.Completion, Inevitable C.step C.goal s := by
  rw [answer,ite_eq_left ⟨inside,closed⟩,← L.listing.guarantee_iff,← L.lower_exact closed inside]
  split_ifs <;> simp_all

theorem refuted_iff (closed : L.Closed region) (inside : s ∈ region)
    (candidate : ∃ t, L.test t ≠ some false) :
    L.answer region s = some false ↔
      ∀ C : L.listing.bounds.Completion, ¬Inevitable C.step C.goal s := by
  rw [answer,ite_eq_left ⟨inside,closed⟩,← not_exists,← L.listing.feasible_iff,
    ← L.optimistic_eq candidate,← L.upper_exact closed inside]
  have sub := L.lower_upper closed inside
  split_ifs <;> simp_all

theorem open_iff (closed : L.Closed region) (inside : s ∈ region)
    (candidate : ∃ t, L.test t ≠ some false) :
    L.answer region s = none ↔
      ∃ win lose : L.listing.bounds.Completion,
        Inevitable win.step win.goal s ∧ ¬Inevitable lose.step lose.goal s := by
  have yes := L.established_iff closed inside
  have no := L.refuted_iff closed inside candidate
  constructor
  · intro h
    obtain ⟨win,ok⟩ := Classical.byContradiction (fun bad :
        ¬∃ C : L.listing.bounds.Completion, Inevitable C.step C.goal s => by
      have impossible := no.mpr fun C win => bad ⟨C,win⟩
      simp [h] at impossible)
    have miss : ¬∀ C : L.listing.bounds.Completion, Inevitable C.step C.goal s := by
      intro all
      have impossible := yes.mpr all
      simp [h] at impossible
    obtain ⟨lose,bad⟩ := not_forall.mp miss
    exact ⟨win,lose,ok,bad⟩
  · rintro ⟨win,lose,ok,bad⟩
    cases h : L.answer region s with
    | none => rfl
    | some b =>
      cases b
      · exact absurd ok (no.mp h win)
      · exact absurd (yes.mp h lose) bad

/-- Sound whatever dependencies link the missing transitions and tests.
A definite result also certifies that the region covers every seen edge. -/
theorem decided (C : L.listing.bounds.Completion) {b : Bool} (h : L.answer region s = some b) :
    Inevitable C.step C.goal s ↔ b = true := by
  unfold answer at h
  split at h
  · rename_i ok
    split at h
    · rename_i lower
      cases h
      exact iff_of_true ((L.listing.guarantee_iff.mp ((L.lower_exact ok.2 ok.1).mp lower)) C) rfl
    · split at h
      · contradiction
      · rename_i upper
        cases h
        exact iff_of_false (fun win => upper <| (L.upper_exact ok.2 ok.1).mpr <|
          L.feasible_le (L.listing.feasible_iff.mpr ⟨C,win⟩)) (by decide)
  · contradiction

/-- Complete enumeration of states can exclude even the hypothesis of a
successful state elsewhere. No enumeration of completions is needed. -/
def answerAll (region : List X) (_cover : ∀ x, x ∈ region) (x : X) : Option Bool :=
  if region.all (fun y => L.test y == some false) then some false else L.answer region x

theorem answerAll_iff (region : List X) (cover : ∀ x, x ∈ region) (x : X) (b : Bool) :
    L.answerAll region cover x = some b ↔
      ∀ C : L.listing.bounds.Completion, (Inevitable C.step C.goal x ↔ b = true) := by
  have closed : L.Closed region := fun _ _ z _ => cover z
  unfold answerAll
  split
  · rename_i all
    have impossible (C : L.listing.bounds.Completion) : ¬Inevitable C.step C.goal x := by
      intro h
      obtain ⟨y,_,hit⟩ := h.reaches
      exact C.negative hit (beq_iff_eq.mp (List.all_eq_true.mp all y (cover y)))
    cases b
    · exact ⟨fun _ C => iff_of_false (impossible C) (by decide),fun _ => rfl⟩
    · refine ⟨fun h => by contradiction,fun h => ?_⟩
      exact absurd ((h _).mpr rfl) (impossible L.listing.bounds.adverse)
  · rename_i missing
    have candidate : ∃ t, L.test t ≠ some false := by
      by_contra! h
      exact missing (List.all_eq_true.mpr fun y _ => beq_iff_eq.mpr (h y))
    cases b
    · simpa only [Bool.false_eq_true,iff_false] using L.refuted_iff closed (cover x) candidate
    · simpa only [iff_true] using L.established_iff closed (cover x)

/-- A survey of one label and an arbitrary generated goal. The goal can
depend on the same steps or on an enclosing fixed-point environment. -/
structure Agrees {n : ℕ} (S : NativeStructure X) (env : Env X n)
    (label : StepLabel) (goal : Formula n) : Prop where
  seen : ∀ {x y}, y ∈ L.next x → S.step x label y
  covers : ∀ {x y}, L.complete x = true → S.step x label y → y ∈ L.next x
  tests : ∀ {x b}, L.test x = some b → (S.sat env goal x ↔ b = true)

def completion {n : ℕ} {S : NativeStructure X} {env : Env X n}
    {label : StepLabel} {goal : Formula n} (agree : L.Agrees S env label goal) :
    L.listing.bounds.Completion where
  step x y := S.step x label y
  goal := S.sat env goal
  retains := agree.seen
  respects := fun e => or_iff_not_imp_right.mpr fun closed =>
    agree.covers (not_not.mp closed) e
  positive := fun ok => (agree.tests ok).mpr rfl
  negative := fun hit no => Bool.false_ne_true ((agree.tests no).mp hit)

theorem sat_iff_of_answer {n : ℕ} {S : NativeStructure X} {env : Env X n}
    {label : StepLabel} {goal : Formula n} (agree : L.Agrees S env label goal)
    {b : Bool} (answered : L.answer region s = some b) :
    S.sat env (.inevitable label goal) s ↔ b = true := by
  exact (S.sat_inevitable env label goal s).trans (L.decided (L.completion agree) answered)

end ProgressSurvey

namespace ProgressControls

/-- Only the gate and its one successful answer have been inspected.
Every natural number is an available state of this system. -/
def gate (edges : List ℕ) (finished : Bool) : ProgressSurvey ℕ where
  next s := if s=0 then edges else []
  complete s := s==0 && finished
  test
    | 0 => some false
    | 1 => some true
    | _ => none

theorem completed : (gate [1,1] true).answer [0,1] 0 = some true := by decide
theorem incomplete : (gate [1,1] false).answer [0,1] 0 = none := by decide
theorem missing_endpoint : (gate [1] true).answer [0] 0 = none := by decide
theorem unseen : (gate [] false).answer [0] 0 = none := by decide
theorem stuck : (gate [] true).answer [0] 0 = some false := by decide
theorem known_cycle : (gate [0,1] false).answer [0,1] 0 = some false := by decide

/-- Both possibilities really occur, although the two seen edges agree. -/
theorem incomplete_has_both :
    ∃ win lose : (gate [1,1] false).listing.bounds.Completion,
      Inevitable win.step win.goal 0 ∧ ¬Inevitable lose.step lose.goal 0 := by
  apply ((gate [1,1] false).open_iff (region := [0,1]) (by decide)
    (by decide) ⟨1,by decide⟩).mp incomplete

def noGoal : ProgressSurvey Bool where
  next _ := []
  complete _ := false
  test _ := some false

theorem unknown_without_coverage : noGoal.answer [true,false] false = none := by decide
theorem impossible_with_coverage :
    noGoal.answerAll [true,false] (by intro x; cases x <;> decide) false = some false := by decide

/-- At either gate a direct exit or passage to the other gate is permitted.
The optional moves individually connect states with successful futures.
Choosing both crossings at once introduces an infinite run. -/
inductive Point where | a | b | exit
  deriving DecidableEq

open Point

def choices : Bounds Point where
  required _ _ := False
  permitted x y := x ≠ exit ∧ x ≠ y
  certain x := x = exit
  possible x := x = exit
  allowed := False.elim
  consistent := id

theorem both_possible : a ∈ choices.upper.lfp ∧ b ∈ choices.upper.lfp := by
  have terminal : exit ∈ choices.upper.lfp := by
    rw [← choices.upper.map_lfp]
    exact .inl rfl
  constructor <;> rw [← choices.upper.map_lfp]
  · exact .inr ⟨⟨exit,by simp [choices],terminal⟩,fun _ e => False.elim e⟩
  · exact .inr ⟨⟨exit,by simp [choices],terminal⟩,fun _ e => False.elim e⟩

theorem all_moves_fail : ¬Inevitable choices.permitted choices.possible a := by
  intro win
  have avoid : ∀ x, Inevitable choices.permitted choices.possible x → x = exit := by
    intro x h
    induction h with
    | hit ok => exact ok
    | @progress x _ _ ih =>
      cases x
      · exact absurd (ih b (by simp [choices])) (by decide)
      · exact absurd (ih a (by simp [choices])) (by decide)
      · rfl
  exact absurd (avoid a win) (by decide)

theorem one_choice_for_both : ∃ C : choices.Completion,
    Inevitable C.step C.goal a ∧ Inevitable C.step C.goal b :=
  ⟨choices.favorable,choices.favorable_iff.mpr both_possible.1,choices.favorable_iff.mpr both_possible.2⟩

end ProgressControls

end Mettapedia.OSLF.NativeTypes.GeneratedLogic
