module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaWorlds
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverRealizability

/-!
# Observer programs in a live, addressed theory

Use the existing tMeTTa interpretation of visible definitions, not an
extra evaluator. A region can hold a higher-order client. One explicit
aggregate asks whether an enabled read has an affirmative respondent.
It does not interpret absence of a witness as falsity of a goal.
The stronger evidence observation is the complete lookup at each
reached request, including misses, duplicates and occurrence keys.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverSpaces

open ContextualTransform.TMeTTa.Interpretation
open ObserverPrograms ObserverRealizability
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT.Observer
open Mettapedia.Logic.Metaphysics.Ultrainfinite DecisionTree
open Mettapedia.Machines.Cursor.StampedSnapshots (Store empty add remove)

variable {R : Type}

abbrev Read (R : Type) := Lookup R Client Bool Stream
abbrev Library (R : Type) := Environment R Client Bool Stream
abbrev Theory (R : Type) := World R Client Bool Stream

def affirms (r : Read R) : Bool :=
  r.declaration && r.entries.any (fun entry => (asks entry.2).run r.knowledge)

theorem affirms_iff (r : Read R) :
    affirms r = true ↔ r.declaration = true ∧
      ∃ origin p, (origin, p) ∈ r.entries ∧ Answers p r.knowledge 1 := by
  simp [affirms, List.any_eq_true, asks_iff]

variable (head : ℕ → String)

def feed (env : Library R) (i : ℕ) := affirms (env.lookup (head i))

def evidence (p : Client) (env : Library R) :=
  ((compile p).trace (feed head env)).map fun e => (e, env.lookup (head e.1))

theorem record_iff (p : Client) (before now : Library R) :
    evidence head p now = evidence head p before ↔
      ∀ e ∈ (compile p).trace (feed head before), now.lookup (head e.1) = before.lookup (head e.1) := by
  constructor
  · intro eq
    have same := congrArg (List.map Prod.fst) eq
    simp [evidence, Function.comp_def] at same
    unfold evidence at eq
    rw [same] at eq
    intro e mem
    exact (Prod.mk.inj (List.map_inj_left.mp eq e mem)).2
  · intro stable
    have agrees : Agrees (feed head now) ((compile p).trace (feed head before)) := by
      intro e mem
      exact (congrArg affirms (stable e mem)).trans ((trace_sound _ _).2 e mem)
    unfold evidence
    rw [(same_trace_iff ..).mpr agrees]
    exact List.map_congr_left (fun e mem => Prod.ext rfl (stable e mem))

theorem answers_of_record (p : Client) {before now : Library R}
    (same : evidence head p now = evidence head p before) (a : ℕ) :
    Answers p (feed head now) a ↔ Answers p (feed head before) a := by
  have stable := (record_iff ..).mp same
  have agrees : Agrees (feed head now) ((compile p).trace (feed head before)) := fun e mem =>
    (congrArg affirms (stable e mem)).trans ((trace_sound _ _).2 e mem)
  have read := ((trace_sound (compile p) (feed head before)).1.replay agrees).2
  rw [answers_iff, answers_iff, meaning, meaning, ← run_compile, ← run_compile, read]

variable {old fresh : Theory R}

/-- The retained environment works after edits to the same histories.
This is a read-only observation, not authority to commit. -/
theorem pinned (edits : Extends old fresh) (p : Client) :
    evidence head p (old.retain.read fresh.spaces) = evidence head p old.current :=
  read_only edits (evidence head p)

/-- Only the visited names need stable visibility and declarations, and
only regions visited under those names need stable clocks. -/
theorem live (edits : Extends old fresh) (p : Client)
    (knowledge : fresh.context.knowledge = old.context.knowledge)
    (footprint : ∀ e ∈ (compile p).trace (feed head old.current),
      let h := head e.1
      fresh.context.visible h = old.context.visible h ∧
      fresh.context.declarations h = old.context.declarations h ∧
      ∀ r ∈ old.context.visible h, (old.spaces r).clock = (fresh.spaces r).clock) :
    evidence head p fresh.current = evidence head p old.current := by
  apply (record_iff ..).mpr
  intro e mem
  obtain ⟨routes, decl, stable⟩ := footprint e mem
  exact lookup_stable _ edits routes decl knowledge stable

namespace Example

def name : ℕ → String
  | 0 => "gate"
  | _+1 => "detail"

def library (gate detail : Store Client) : Theory Bool :=
  ⟨⟨fun h => [decide (h = "detail")], fun _ => true, fun _ => true⟩,
    fun r => if r then detail else gate⟩

/-- A stored reporter and a client which only asks the second head if
the first one has a positive witness. -/
def report : Client := probe (numeral 0)
def client : Client := ifZero report (numeral 0) (probe (numeral 1))

def entry := add empty report
def replaced := add (remove entry 0) report
def off := library empty empty
def waiting := library entry empty
def ready := library entry entry

def decision (w : Theory Bool) := meaning client (feed name w.current)

def slots (w : Theory Bool) :=
  (evidence name client w.current).map (fun r => r.2.entries.map Prod.fst)

/-- Editing an unreached head is harmless even for the full record. -/
theorem skipped :
    Extends off (library empty entry) ∧
    evidence name client off.current = evidence name client (library empty entry).current ∧
    slots off = [[]] := by
  refine ⟨?_,rfl,rfl⟩
  intro r
  cases r
  · exact .start
  · exact .insert .start report

/-- An empty reached read matters; newly installing a reporter changes
a fresh answer but does not insert it into an earlier retained view. -/
theorem new_after_miss :
    Extends waiting ready ∧ slots waiting = [[(false,0)], []] ∧
    decision waiting = 0 ∧ decision ready = 1 ∧
    evidence name client (waiting.retain.read ready.spaces) =
      evidence name client waiting.current := by
  have e : Extends waiting ready := by
    intro r
    cases r
    · exact .start
    · exact .insert .start report
  exact ⟨e, rfl, rfl, rfl, pinned name e client⟩

/-- Project the visited keys before comparing stores. Once the gate
is open, the answer depends on the second reply alone. -/
theorem opened (w : Theory Bool) (atGate : feed name w.current 0 = true) :
    decision w = (feed name w.current 1).toNat ∧
    slots w = [((w.current.lookup "gate").entries.map Prod.fst),
      ((w.current.lookup "detail").entries.map Prod.fst)] := by
  let d : DecisionTree ℕ := query 0 (.answer 0) (.query 1 (.answer 0) (.answer 1))
  have compiled : compile client = d := rfl
  constructor
  · rw [decision, meaning, ← run_compile, compiled]
    cases reply : feed name w.current 1 <;> simp [d, run, atGate, reply]
  · rw [slots, evidence, compiled]
    cases reply : feed name w.current 1 <;> simp [d, trace, atGate, reply, name]

theorem affirmed (i : ℕ) (w : Theory Bool) (r : Bool) (key : ℕ)
    (h : w.current.lookup (name i) =
      (⟨true, fun _ => true, [((r,key),report)]⟩ : Read Bool)) :
    feed name w.current i = true := by
  rw [feed, h]
  rfl

def change (r : Bool) : Theory Bool :=
  if r then library entry replaced else library replaced entry

theorem same_value (r : Bool) :
    Extends ready (change r) ∧ decision (change r) = decision ready ∧
    evidence name client (change r).current ≠ evidence name client ready.current ∧
    evidence name client (ready.retain.read (change r).spaces) =
      evidence name client ready.current := by
  have e : Extends ready (change r) := by
    intro w
    have edits := (ContextualTransform.TMeTTa.LivePublication.equal_replacement report).1
    cases r <;> cases w <;> first | exact .start | exact edits
  have on := opened (change r) (affirmed 0 _ false (if r then 0 else 1) (by cases r <;> rfl))
  have detail := affirmed 1 (change r) true (if r then 1 else 0) (by cases r <;> rfl)
  refine ⟨e, ?_, ?_, pinned name e client⟩
  · rw [on.1, detail, new_after_miss.2.2.2.1]
    rfl
  have old : slots ready = [[(false,0)], [(true,0)]] := (opened ready rfl).2.trans rfl
  have new : slots (change r) =
      if r then [[(false,0)], [(true,1)]] else [[(false,1)], [(true,0)]] := by
    rw [on.2]
    cases r <;> rfl
  intro same
  have bad : slots (change r) = slots ready := by
    rw [slots, slots, same]
  cases r <;> simp [old, new] at bad

theorem repeated :
    let twice := library entry (add entry report)
    Extends ready twice ∧ decision twice = decision ready ∧
    slots twice = [[(false,0)], [(true,0), (true,1)]] := by
  intro twice
  have on := opened twice (affirmed 0 _ false 0 rfl)
  refine ⟨?_,?_,on.2.trans rfl⟩
  · intro w
    cases w
    · exact .start
    · exact .insert .start report
  · rw [on.1, new_after_miss.2.2.2.1]
    rfl

end Example

namespace Community

open Feedback
open Presentations (resolved exportAnswer Through exported)

/-- An enabled head asks whether any of its visible respondents vote yes.
A body receives the external stream and the proposed peer answers.
The order of visits still matters to observations of the dialogue. -/
def anyYes : List ((R × ℕ) × Client) → DecisionTree Bool
  | [] => .answer false
  | entry::tail => (asks entry.2).bind (fun yes =>
      if yes then .answer true else anyYes tail)

theorem anyYes_iff (entries : List ((R × ℕ) × Client)) (s : Stream) :
    (anyYes entries).run s = true ↔ ∃ origin p, (origin,p) ∈ entries ∧ Answers p s 1 := by
  induction entries with
  | nil => simp [anyYes, run]
  | cons entry tail ih =>
    rw [anyYes, run_bind]
    have split : (∃ o p, (o,p) ∈ entry::tail ∧ Answers p s 1) ↔
        Answers entry.2 s 1 ∨ (∃ o p, (o,p) ∈ tail ∧ Answers p s 1) := by
      constructor
      · rintro ⟨o,p,mem,yes⟩
        rcases List.mem_cons.mp mem with rfl | later
        · exact Or.inl yes
        · exact Or.inr ⟨_,_,later,yes⟩
      · rintro (yes|⟨o,p,mem,yes⟩)
        · exact ⟨_,_,List.mem_cons_self,yes⟩
        · exact ⟨_,_,List.mem_cons_of_mem _ mem,yes⟩
    rw [split, ← asks_iff, ← ih]
    cases (asks entry.2).run s <;> simp [run]

def responses (r : Read R) : DecisionTree Bool :=
  if r.declaration then anyYes r.entries else .answer false

def network (e : Library R) (i : ℕ) := responses (e.lookup (head i))

/-- The nonrecursive reading is recovered at the captured knowledge. -/
theorem captured (e : Library R) (i : ℕ) :
    (network head e i).run e.context.knowledge = feed head e i := by
  rw [Bool.eq_iff_iff, feed, affirms_iff, network, responses]
  split
  next h => exact (anyYes_iff ..).trans (and_iff_right h).symm
  next h => simp [h, run]

theorem equations (env : Library R) (x y : Stream) :
    Solves (network head env) x y ↔
      ∀ i, y i = true ↔ (env.lookup (head i)).declaration = true ∧
        ∃ o p, (o,p) ∈ (env.lookup (head i)).entries ∧ Answers p (pair x y) 1 := by
  rw [Solves, funext_iff]
  apply forall_congr'
  intro i
  rw [eq_comm, Bool.eq_iff_iff, update, reports, network, responses]
  split <;> simp_all only [anyYes_iff, run, true_and, false_and,
    Bool.false_eq_true]

def prepared (env : Library R) (q : DecisionTree Bool) (k : ℕ) :=
  encode (exportAnswer (law (network head env)) port q k)

/-- A finite logical footprint suffices for a changed theory. Compare
only the truth values of its consulted bodies on the particular new
solution. The old solution need not be unique or even retained. This
licenses the answer, not the occurrence evidence or a publication. -/
theorem reuse {before now : Library R} {q : DecisionTree Bool} {n : ℕ}
    (ready : resolved (law (network head before)) port q n = true) {x y : Stream}
    (model : Solves (network head now) x y)
    (same : ∀ i < n, (network head before i).run (pair x y) =
      (network head now i).run (pair x y)) :
    Answers (prepared head before q n) x 1 ↔ q.run (pair x y) = true := by
  have matchesOld : Through (reports (law (network head before))) n (pair x y) := by
    intro i hi
    apply (law_iff ..).mpr
    rw [inner_pair]
    exact (same i hi).trans (congrFun model i)
  have he := exported ready matchesOld
  rw [port_correct, outer_pair] at he
  rw [← asks_iff, prepared, asks_encode, he]

/-- Open a fresh view at the new world, preserving the consulted
declarations and visible occurrence lists. Unread regions may change. -/
theorem reuse_live (edits : Extends old fresh) {q : DecisionTree Bool} {n : ℕ}
    (ready : resolved (law (network head old.current)) port q n = true)
    (knowledge : fresh.context.knowledge = old.context.knowledge)
    (footprint : ∀ i < n, let h := head i
      fresh.context.visible h = old.context.visible h ∧
      fresh.context.declarations h = old.context.declarations h ∧
      ∀ r ∈ old.context.visible h, (old.spaces r).clock = (fresh.spaces r).clock)
    {x y : Stream} (model : Solves (network head fresh.current) x y) :
    Answers (prepared head old.current q n) x 1 ↔ q.run (pair x y) = true := by
  refine reuse head ready model ?_
  intro i hi
  obtain ⟨routes, decl, stable⟩ := footprint i hi
  simp only [network, lookup_stable _ edits routes decl knowledge stable]

theorem one_respondent (o : R × ℕ) (d : DecisionTree Bool) :
    anyYes [(o,encode d)] = d := by
  rw [anyYes, asks_encode]
  induction d with
  | answer b => cases b <;> rfl
  | query _ _ _ l r => exact congrArg₂ (DecisionTree.query _) l r

namespace Two

open Example (name library)

def first := add empty (encode (peer 0))
def second := add empty (encode (Contrast.system 1))
def before := library first second
def after := library first (add (remove second 0) (encode (peer 0)))

theorem edits : Extends before after := by
  intro r
  cases r
  · exact .start
  · exact .insert (.retire .start 0) _

theorem original : network name before.current = Contrast.system := by
  funext i
  cases i with
  | zero => exact one_respondent (false,0) (peer 0)
  | succ i => exact one_respondent (true,0) (Contrast.system 1)

theorem edited : network name after.current = (fun _ => peer 0) := by
  funext i
  cases i with
  | zero => exact one_respondent (false,0) (peer 0)
  | succ i => exact one_respondent (true,1) (peer 0)

theorem opposite (x y : Stream) (model : Solves (network name before.current) x y) :
    Contrast.apart.run (pair x y) = true := by
  rw [original] at model
  have one := congrFun model 1
  have eq : (!y 0) = y 1 := by
    simpa [update, reports, Contrast.system, run, peer_correct] using one
  simp [Contrast.apart, peer_correct, run, ← eq]

theorem agree (x : Stream) (b : Bool) :
    Solves (network name after.current) x (fun _ => b) ∧
    Contrast.apart.run (pair x (fun _ => b)) = false := by
  rw [edited]
  constructor
  · funext i
    simp [update, reports, peer_correct]
  · simp [Contrast.apart, run, peer_correct]

/-- Retiring the second program and installing agreement changes the
answer without changing the external stream. The retained library
still supports the original answer. -/
theorem invalidation (x : Stream) :
    let q := Contrast.apart
    let cached := prepared name before.current q 2
    let saved := before.retain.read after.spaces
    Answers cached x 1 ∧
    (∀ y, Solves (network name saved) x y → q.run (pair x y) = true) ∧
    ∃ y, Solves (network name after.current) x y ∧ q.run (pair x y) = false := by
  intro q cached saved
  have admitted : resolved (law (network name before.current)) port q 2 = true := by
    rw [original]
    exact Contrast.public_relation
  have existsOld : Solves (network name before.current) x (Swap.opposed false) := by
    rw [original]
    exact Contrast.both x false
  refine ⟨(reuse name admitted existsOld (fun _ _ => rfl)).mpr (opposite _ _ existsOld), ?_,
    _, (agree x false).1, (agree x false).2⟩
  have eq : saved = before.current := historical edits
  rw [eq]
  exact opposite x

end Two

end Community

end Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverSpaces
