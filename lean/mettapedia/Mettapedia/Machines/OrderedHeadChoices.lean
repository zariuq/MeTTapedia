module

public import Mettapedia.Machines.OrderedHeadPlan
public import Mettapedia.Machines.ColumnPostingLayouts
public import Mettapedia.Machines.RejectingPrefixes

/-!
# Ordered head equations and visible retries

The admission mask belongs to a call's view of the clauses. It is
independent of how the remaining head equations are executed. A trial
may refuse the first body test at entry only when the local head work
is silent and the refusal survives every successful head refinement.
A client can observe the existence of a retry before running that trial.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.OrderedHeadChoices

open OrderedHeadPlan (Action)
open RejectingPrefixes (Probe rejects rejects_empty)
open OrderedGuardPipeline (refinements)

variable {S E A : Type}

abbrev Equation (S E : Type) := S → Action S E

def matchHead : List (Equation S E) → S → Action S E
  | [], s => .accepted s
  | step :: steps, s =>
    match step s with
    | .accepted t => matchHead steps t
    | other => other

/-- Only the coordinates selected by the call's index may discard a
row before the head is entered. -/
def admits (selected agrees : Nat → Bool) (fields : List Nat) : Bool :=
  fields.all fun i => !selected i || agrees i

theorem retained_iff (selected agrees : Nat → Bool) (fields : List Nat) :
    admits selected agrees fields = true ↔
      ∀ i ∈ fields, selected i = true → agrees i = true := by
  simp only [admits, List.all_eq_true]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  cases selected i <;> simp

theorem common_discriminator (selected known agrees : Nat → Bool) (fields : List Nat)
    (common : ∀ i, known i = true → selected i = true)
    (excluded : admits known agrees fields = false) :
    admits selected agrees fields = false := by
  cases h : admits selected agrees fields with
  | false => rfl
  | true =>
    have yes := (retained_iff known agrees fields).mpr fun i hi k =>
      (retained_iff selected agrees fields).mp h i hi (common i k)
    rw [yes] at excluded
    contradiction

/-- Silent work can change the local state. Failure rolls back that
state. Wakes and exceptions are outside this fragment. -/
def Silent (steps : List (Equation S E)) (inv : S → Prop) : Prop :=
  ∀ step ∈ steps, ∀ s, inv s → match step s with
    | .accepted t => inv t
    | .rejected _ => True
    | .fault _ _ => False

theorem silent_run (steps : List (Equation S E)) (inv : S → Prop)
    (quiet : Silent steps inv) (s : S) (start : inv s) :
    match matchHead steps s with
    | .accepted t => inv t
    | .rejected _ => True
    | .fault _ _ => False := by
  induction steps generalizing s with
  | nil => exact start
  | cons step steps ih =>
    have here := quiet step (by simp) s start
    have later : Silent steps inv :=
      fun x hx => quiet x (List.mem_cons_of_mem _ hx)
    cases h : step s with
    | accepted t =>
      simp only [h] at here
      simpa only [matchHead, h] using ih later t here
    | rejected t => simp [matchHead, h]
    | fault e t => simp [h] at here

/-- A delayed computation can return any number of answers in order.
A fault ends the search before later clauses. -/
abbrev Packet (E A : Type) := Except E (List A)

def enter (steps : List (Equation S E)) (tests : List (Probe S))
    (body : S → List A) (s : S) : Packet E A :=
  match matchHead steps s with
  | .accepted t => .ok ((refinements (tests.map Probe.actual) t).flatMap body)
  | .rejected _ => .ok []
  | .fault e _ => .error e

theorem silent_refusal (steps : List (Equation S E)) (tests : List (Probe S))
    (body : S → List A) (inv : S → Prop) (s : S)
    (quiet : Silent steps inv) (start : inv s)
    (reject : ∀ t, inv t → rejects tests t = true) :
    enter steps tests body s = .ok [] := by
  have valid := silent_run steps inv quiet s start
  unfold enter
  cases h : matchHead steps s with
  | accepted t =>
    simp only [h] at valid
    simp [rejects_empty tests t (reject t valid)]
  | rejected t => rfl
  | fault e t => simp [h] at valid

/-- The bit on each answer says whether another candidate or a further
answer remains. A terminal fault is separate from the preceding answers. -/
abbrev Observation (E A : Type) := List (A × Bool) × Option E

def mark (pending : Bool) : List A → List (A × Bool)
  | [] => []
  | x :: xs => (x, !xs.isEmpty || pending) :: mark pending xs

def expose : List (Packet E A) → Observation E A
  | [] => ([], none)
  | .error e :: _ => ([], some e)
  | .ok xs :: later =>
    let next := expose later
    (mark (!later.isEmpty) xs ++ next.1, next.2)

/-- The marker survives in the choice list until retry reaches it.
Arbitrary earlier packets include repeated answers and exceptions. -/
theorem marker_exact (earlier later : List (Packet E A))
    (steps : List (Equation S E)) (tests : List (Probe S))
    (body : S → List A) (inv : S → Prop) (s : S)
    (quiet : Silent steps inv) (start : inv s)
    (reject : ∀ t, inv t → rejects tests t = true) :
    expose (earlier ++ enter steps tests body s :: later) =
      expose (earlier ++ .ok [] :: later) := by
  rw [silent_refusal steps tests body inv s quiet start reject]

theorem resume_marker (later : List (Packet E A)) :
    expose (.ok [] :: later) = expose later := by
  simp [expose, mark]

theorem marker_observed (x : A) :
    expose (E := E) [.ok [x], .ok []] ≠ expose [.ok [x]] := by
  simp [expose, mark]

theorem repeated_answers (x : A) :
    expose (E := E) [.ok [x,x], .ok []] = ([(x,true),(x,true)],none) := by
  simp [expose, mark]

def alwaysFails : Probe Nat where
  actual _ := []
  inspect _ := some []
  covers := by simp

theorem head_fault_precedes_test (x : Nat) :
    enter [(fun s => .fault x s)] [alwaysFails] (fun n => [n]) 0 ≠ .ok [] := by
  simp [enter, matchHead]

theorem mismatch_after_fault (x : Nat) :
    matchHead [(fun s => .fault x s), (fun s => .rejected s)] 0 ≠
      matchHead [(fun s => .rejected s), (fun s => .fault x s)] 0 := by
  simp [matchHead]

/-- A compiler can first exclude rivals with a common discriminator.
The cursor's full test then sees precisely the original sequence,
including repeated occurrences. -/
theorem prefilter_exact {R : Type} (rows : List R) (fields : R → List Nat)
    (selected known : Nat → Bool) (agrees : R → Nat → Bool)
    (common : ∀ i, known i = true → selected i = true) :
    (rows.filter (fun r => admits known (agrees r) (fields r))).filter
        (fun r => admits selected (agrees r) (fields r)) =
      rows.filter (fun r => admits selected (agrees r) (fields r)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases h : admits known (agrees r) (fields r) with
    | false =>
      have no := common_discriminator selected known (agrees r) (fields r) common h
      simp only [List.filter_cons, h, no, Bool.false_eq_true, ite_false, ih]
    | true =>
      simp only [List.filter_cons, h, ite_true]
      cases ok : admits selected (agrees r) (fields r) <;> simp [ih]

/-- Count the visits for one probe per distinct key. Each wildcard
is visited by every probe, unlike a row with a fixed key. -/
theorem visits (counts : List Nat) (wild : Nat) :
    (counts.map (fun n => n + wild)).sum = counts.sum + counts.length * wild := by
  induction counts with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]
    omega

/-- A dispersion penalty can only make admission more conservative.
Passing a ratio test with that penalty implies the same strict bound
for actual visits over one probe per key. -/
theorem visit_bound (counts : List Nat) (wild penalty : Nat)
    (positive : 0 < counts.sum + wild)
    (admitted : 3 * (counts.sum + wild * counts.length) *
        (counts.sum + wild + penalty) <
      2 * counts.length * (counts.sum + wild) * (counts.sum + wild)) :
    3 * (counts.map (fun n => n + wild)).sum <
      2 * counts.length * (counts.sum + wild) := by
  rw [visits, Nat.mul_comm counts.length wild]
  apply (Nat.mul_lt_mul_right positive).mp
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) admitted

theorem excluded_late_coordinate :
    admits (fun i => i == 0) (fun i => i == 0) [0,1] = true ∧
      admits (fun _ => true) (fun i => i == 0) [0,1] = false := by
  decide

/-- The order and multiplicity of the posting itself, before taking
any quotient of the row identifiers. -/
theorem ordered_posting {R K : Type} [DecidableEq K] (key : R → Option K)
    (rows : List R) (q : K) :
    ColumnPostingLayouts.buildPostings key rows (some q) =
      rows.filter (fun r => decide (key r = some q)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : key r = some q
    · simp [ColumnPostingLayouts.buildPostings, ColumnPostingLayouts.insertPosting, h, ih]
    · simp [ColumnPostingLayouts.buildPostings, ColumnPostingLayouts.insertPosting,
        h, Ne.symm h, ih]

/-- With no wildcard, intersection with a generation and scope test
can follow the lookup. Neither retirement nor visibility can introduce
an additional candidate for an isolated key. -/
theorem isolated {R K : Type} [DecidableEq K] (key : R → Option K)
    (rows : List R) (q : K) (visible : R → Bool)
    (closed : ∀ r ∈ rows, key r ≠ none)
    (few : (ColumnPostingLayouts.buildPostings key rows (some q)).length ≤ 1) :
    let eligible := rows.filter fun r => visible r &&
        (key r).all (fun k => decide (k = q))
    (ColumnPostingLayouts.buildPostings key rows (some q)).filter visible = eligible ∧
        eligible.length ≤ 1 := by
  dsimp only
  suffices eq : (ColumnPostingLayouts.buildPostings key rows (some q)).filter visible =
      rows.filter (fun r => visible r && (key r).all (fun k => decide (k = q))) from
    ⟨eq, by rw [← eq]; exact Nat.le_trans (List.length_filter_le _ _) few⟩
  rw [ordered_posting, List.filter_filter]
  apply List.filter_congr
  intro r hr
  cases h : key r with
  | none => exact (closed r hr h).elim
  | some k => simp

theorem witnesses {R K : Type} [DecidableEq K] (key : R → Option K)
    (rows : List R) (visible : R → Bool) (x y : R) (a b : K)
    (hx : x ∈ rows) (hy : y ∈ rows) (vx : visible x) (vy : visible y)
    (ax : key x = some a) (byKey : key y = some b) (ab : a ≠ b) :
    2 ≤ ((rows.filter visible).filterMap key).toFinset.card := by
  have sub : ({a,b} : Finset K) ⊆ ((rows.filter visible).filterMap key).toFinset := by
    intro k hk
    simp only [List.mem_toFinset, List.mem_filterMap, List.mem_filter]
    rcases Finset.mem_insert.mp hk with rfl | hb
    · exact ⟨x, ⟨hx,vx⟩, ax⟩
    · rw [Finset.mem_singleton.mp hb]
      exact ⟨y, ⟨hy,vy⟩, byKey⟩
  simpa [ab] using Finset.card_le_card sub

theorem wildcard_matters :
    ColumnPostingLayouts.buildPostings id [none, some 1] (some 1) ≠
      [none, some 1].filter (fun r => r.all (fun k => decide (k = 1))) := by
  rw [ordered_posting]
  decide

end Mettapedia.Machines.OrderedHeadChoices
