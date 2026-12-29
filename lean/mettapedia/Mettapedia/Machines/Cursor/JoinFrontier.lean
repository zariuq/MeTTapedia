module

public import Mettapedia.Machines.Cursor.EntryQueryTree
public import Mettapedia.Machines.CallerCursorJoin

/-!
# An interruptible reader for one conjunction

An atomic read opens in the environment supplied by the preceding legs.
All legs consult the same entry view. The machine retains an unread row
suffix and a continuation at each level. It can stop after opening a key,
after a failed candidate or between two answers of the same candidate.

The specification uses the ordered list interpretation of query trees.
The read footprint includes empty lookups. A family of equality tests on
the reached lookups suffices for moving the query to another entry view.

Restricting each saved environment to the columns still in use commutes
with every cut of a scalar join. The plan and the observation specify
those columns. Determining them for a particular caller is separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.JoinFrontier

open EntryQueryTree

variable {K P R E : Type}

abbrev Leg (K P : Type) := K × P
abbrev Request (K P E : Type) := Leg K P × E

variable (meet : P → R → E → List E) (entry : K → List R)

/-- An ordered read can yield several bindings per stored occurrence. -/
def lookup (leg : Leg K P) (e : E) : List E :=
  (entry leg.1).flatMap fun row => meet leg.2 row e

def answers : List (Leg K P) → E → List E
  | [], e => [e]
  | leg :: rest, e => (lookup meet entry leg e).flatMap (answers rest)

def requests : List (Leg K P) → E → List (Request K P E)
  | [], _ => []
  | leg :: rest, e => (leg, e) :: (lookup meet entry leg e).flatMap (requests rest)

def tree (leg : Leg K P) : List (Leg K P) → Query K P
  | [] => .atom leg.1 leg.2
  | l :: ls => .seq (.atom leg.1 leg.2) (tree l ls)

theorem answers_tree (leg : Leg K P) (rest : List (Leg K P)) (e : E) :
    answers meet entry (leg :: rest) e = evaluate meet entry (tree leg rest) e := by
  induction rest generalizing e leg with
  | nil => simp [answers, tree, evaluate, lookup]
  | cons l ls ih =>
      rw [answers, tree, evaluate, show answers meet entry (l :: ls) = _ from funext (ih l)]
      rfl

/-- Only one row and one environment are entered in a transition.
Unvisited siblings stay in their original lists. -/
inductive Frame (K P R E : Type) where
  | inputs (rest : List (Leg K P)) (es : List E)
  | rows (rest : List (Leg K P)) (p : P) (e : E) (rs : List R)

abbrev Stack (K P R E : Type) := List (Frame K P R E)

structure Page (K P R E : Type) where
  asked : List (Request K P E)
  sent : List E
  pending : Stack K P R E

def start (plan : List (Leg K P)) (e : E) : Stack K P R E := [.inputs plan [e]]

def step : Stack K P R E → Page K P R E
  | [] => ⟨[], [], []⟩
  | .inputs _ [] :: tail | .rows _ _ _ [] :: tail => ⟨[], [], tail⟩
  | .inputs [] (e :: es) :: tail => ⟨[], [e], .inputs [] es :: tail⟩
  | .inputs (l :: ls) (e :: es) :: tail =>
      ⟨[(l, e)], [], .rows ls l.2 e (entry l.1) :: .inputs (l :: ls) es :: tail⟩
  | .rows ls p e (r :: rs) :: tail =>
      ⟨[], [], .inputs ls (meet p r e) :: .rows ls p e rs :: tail⟩

def run : Nat → Stack K P R E → Page K P R E
  | 0, q => ⟨[], [], q⟩
  | n+1, q =>
      let front := step meet entry q
      let later := run n front.pending
      ⟨front.asked ++ later.asked, front.sent ++ later.sent, later.pending⟩

/-- Two pages have exactly the sequence of questions, answers and
residual frames obtained with the combined allowance. -/
theorem resume (m n : Nat) (q : Stack K P R E) :
    let first := run meet entry m q
    let next := run meet entry n first.pending
    run meet entry (m+n) q =
      ⟨first.asked ++ next.asked, first.sent ++ next.sent, next.pending⟩ := by
  induction m generalizing q with
  | zero => simp [run]
  | succ m ih => simp only [Nat.succ_add, run, ih, List.append_assoc]

/-- Independently expand the remaining questions and answers from the
positions stored in a stack. -/
def observe {A : Type} (read : List (Leg K P) → E → List A) :
    Frame K P R E → List A
  | .inputs ls es => es.flatMap (read ls)
  | .rows ls p e rs => (rs.flatMap fun r => meet p r e).flatMap (read ls)

def pendingAnswers (q : Stack K P R E) := q.flatMap (observe meet (answers meet entry))
def pendingReads (q : Stack K P R E) := q.flatMap (observe meet (requests meet entry))

theorem step_exact (q : Stack K P R E) :
    let a := step meet entry q
    a.asked ++ pendingReads meet entry a.pending = pendingReads meet entry q ∧
    a.sent ++ pendingAnswers meet entry a.pending = pendingAnswers meet entry q := by
  match q with
  | [] | .inputs _ [] :: _ | .inputs [] (_ :: _) :: _
  | .inputs (_ :: _) (_ :: _) :: _ | .rows _ _ _ [] :: _ | .rows _ _ _ (_ :: _) :: _ =>
      simp [step, pendingReads, pendingAnswers, observe, requests, answers, lookup, List.append_assoc]

theorem cut (n : Nat) (q : Stack K P R E) :
    let a := run meet entry n q
    a.asked ++ pendingReads meet entry a.pending = pendingReads meet entry q ∧
    a.sent ++ pendingAnswers meet entry a.pending = pendingAnswers meet entry q := by
  induction n generalizing q with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      obtain ⟨h, k⟩ := ih (step meet entry q).pending
      simpa only [run, List.append_assoc, h, k] using step_exact meet entry q

/-- Every open list costs one final pop, in addition to visiting
each element. This price counts abstract transitions, not CPU work. -/
def batch {A : Type} (f : A → Nat) (xs : List A) : Nat := 1 + (xs.map f).sum

def price : List (Leg K P) → E → Nat
  | [], _ => 1
  | (key, p) :: ls, e =>
      1 + batch (fun r => 1 + batch (price ls) (meet p r e)) (entry key)

def charge : Frame K P R E → Nat
  | .inputs ls es => batch (price meet entry ls) es
  | .rows ls p e rs => batch (fun r => 1 + batch (price meet entry ls) (meet p r e)) rs

def work (q : Stack K P R E) : Nat := (q.map (charge meet entry)).sum

theorem work_step (t : Frame K P R E) (ts : Stack K P R E) :
    work meet entry (step meet entry (t :: ts)).pending + 1 = work meet entry (t :: ts) := by
  match t with
  | .inputs _ [] | .inputs [] (_ :: _) | .inputs ((_ , _) :: _) (_ :: _)
  | .rows _ _ _ [] | .rows _ _ _ (_ :: _) =>
      simp [work, charge, step, price, batch]
      omega

theorem work_run (n : Nat) (q : Stack K P R E) :
    work meet entry (run meet entry n q).pending = work meet entry q - n := by
  induction n generalizing q with
  | zero => simp [run]
  | succ n ih =>
      rw [run]
      dsimp only
      rw [ih]
      cases q with
      | nil => simp [step, work]
      | cons t ts =>
          have h := work_step meet entry t ts
          omega

theorem complete_iff (n : Nat) (q : Stack K P R E) :
    (run meet entry n q).pending = [] ↔ work meet entry q ≤ n := by
  rw [← Nat.sub_eq_zero_iff_le, ← work_run]
  cases (run meet entry n q).pending with
  | nil => simp [work]
  | cons t ts => cases t <;> simp [work, charge, batch]

/-- Every residual is a suffix of the ordered answer list. At the exact
completion price the observation is the full query tree evaluation. -/
theorem finish (leg : Leg K P) (ls : List (Leg K P)) (e : E) :
    let q := start (leg :: ls) e
    let a := run meet entry (work meet entry q) q
    a.asked = requests meet entry (leg :: ls) e ∧
    a.sent = evaluate meet entry (tree leg ls) e := by
  let q : Stack K P R E := start (leg :: ls) e
  have done := (complete_iff meet entry (work meet entry q) q).mpr (le_refl _)
  have both := cut meet entry (work meet entry q) q
  simp only [done, pendingReads, pendingAnswers, List.flatMap_nil, List.append_nil] at both
  rw [← answers_tree]
  simpa only [q, start, observe, List.flatMap_cons, List.flatMap_nil, List.append_nil] using both

/-- An input list with n legs left can open one row list and then
one input list with n - 1 legs. The siblings stay below them. -/
def height : Frame K P R E → Nat
  | .inputs ls _ => 2 * ls.length + 1
  | .rows ls _ _ _ => 2 * ls.length + 2

def ceiling : Stack K P R E → Nat
  | [] => 0
  | t :: ts => max (height t + ts.length) (ceiling ts)

theorem ceiling_step (q : Stack K P R E) :
    ceiling (step meet entry q).pending ≤ ceiling q := by
  match q with
  | [] | .inputs _ [] :: _ | .inputs [] (_ :: _) :: _
  | .inputs (_ :: _) (_ :: _) :: _ | .rows _ _ _ [] :: _ | .rows _ _ _ (_ :: _) :: _ =>
      simp only [step, ceiling, height, List.length_cons]
      omega

/-- The number of retained frames is independent of the number of paths.
This bound excludes the pinned store and the contents of each frame. -/
theorem frame_bound (plan : List (Leg K P)) (e : E) (n : Nat) :
    (run meet entry n (start plan e)).pending.length ≤ 2 * plan.length + 1 := by
  have all : ∀ (i : Nat) (q : Stack K P R E), (run meet entry i q).pending.length ≤ ceiling q := by
    intro i
    induction i with
    | zero =>
        intro q
        cases q with
        | nil => exact le_refl _
        | cons t ts => cases t <;> simp only [run, ceiling, height, List.length_cons] <;> omega
    | succ i ih => exact fun q => (ih _).trans (ceiling_step meet entry q)
  refine (all n (start plan e)).trans ?_
  simp only [start, ceiling, height, List.length_nil]
  omega


/-- Reversing each leg and the alternatives of each row presents the
same order as prepending all complete solutions, even at depth three. -/
theorem reversed (plan : List (Leg K P)) (e : E) :
    answers (fun p r a => (meet p r a).reverse) (fun k => (entry k).reverse) plan e =
      (answers meet entry plan e).reverse := by
  induction plan generalizing e with
  | nil => rfl
  | cons leg ls ih =>
      rw [answers, answers, List.reverse_flatMap]
      have h : lookup (fun p r a => (meet p r a).reverse) (fun k => (entry k).reverse) leg e =
          (lookup meet entry leg e).reverse := by
        simp only [lookup, List.reverse_flatMap, Function.comp_def]
      rw [h, show answers (fun p r a => (meet p r a).reverse)
            (fun k => (entry k).reverse) ls = _ from funext ih]
      rfl

private theorem same_on {A B : Type} {f g : A → List B} (xs : List A)
    (h : ∀ a ∈ xs, f a = g a) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- It suffices to compare the keys reached in the old view. This covers
a changed empty read, even when the join used to produce no final row. -/
theorem revalidate (changed : K → List R) (plan : List (Leg K P)) (e : E)
    (stable : ∀ leg a, (leg, a) ∈ requests meet entry plan e →
      lookup meet changed leg a = lookup meet entry leg a) :
    answers meet changed plan e = answers meet entry plan e ∧
    requests meet changed plan e = requests meet entry plan e := by
  induction plan generalizing e with
  | nil => exact ⟨rfl, rfl⟩
  | cons l ls ih =>
      rw [requests] at stable
      have head := stable l e (List.mem_cons_self ..)
      have rest := fun a (ha : a ∈ lookup meet entry l e) =>
        ih a fun k b hb => stable k b (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, ha, hb⟩))
      rw [answers, answers, requests, requests, head]
      exact ⟨same_on _ (fun a ha => (rest a ha).1),
        congrArg (List.cons _) (same_on _ (fun a ha => (rest a ha).2))⟩

/-- New rows need only miss the keys actually opened at the old entry.
Unopened keys may acquire arbitrary new results. -/
theorem append_misses (extra : K → List R) (plan : List (Leg K P)) (e : E)
    (miss : ∀ leg a, (leg, a) ∈ requests meet entry plan e →
      ∀ row ∈ extra leg.1, meet leg.2 row a = []) :
    let changed := fun k => entry k ++ extra k
    answers meet changed plan e = answers meet entry plan e ∧
    requests meet changed plan e = requests meet entry plan e := by
  apply revalidate
  intro leg a reached
  have empty : ((extra leg.1).flatMap fun row => meet leg.2 row a) = [] := by
    rw [same_on (g := fun _ => []) _ (miss leg a reached)]
    simp
  simp only [lookup, List.flatMap_append, empty, List.append_nil]

namespace Harbour

inductive Table where
  | route | fare
  deriving DecidableEq

open Table

def plan : List (Leg Table Unit) := [(route, ()), (fare, ())]

def matchAt (_ : Unit) (r : Nat × Nat) (key : Nat) : List Nat :=
  if r.1 = key then [r.2] else []

def before : Table → List (Nat × Nat)
  | route => [(0, 1), (0, 1), (0, 2)]
  | fare => [(1, 12)]

def after : Table → List (Nat × Nat)
  | route => before route
  | fare => [(1, 12), (2, 19)]

theorem missing_fare :
    answers matchAt before plan 0 = [12, 12] ∧
    ((fare, ()), 2) ∈ requests matchAt before plan 0 ∧
    answers matchAt after plan 0 = [12, 12, 19] := by
  exact ⟨rfl, by
    change ((fare, ()), 2) ∈ [((route, ()), 0), ((fare, ()), 1), ((fare, ()), 1), ((fare, ()), 2)]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    rfl⟩

/-- At this cut no answer has been delivered. Resuming the very same
stack against a new table changes the answer. -/
theorem keep_the_entry :
    let q := (run matchAt before 1 (start plan 0)).pending
    (run matchAt before 40 q).sent = [12, 12] ∧
    (run matchAt after 40 q).sent = [12, 12, 19] := by
  decide

end Harbour

section Narrow

variable {F : Type} (project : E → F) (smaller : P → R → F → List F)

/-- A later leg may still use the environment of any pending sibling.
Project the whole stack at the cut, keeping rows and program positions. -/
def mapFrame : Frame K P R E → Frame K P R F
  | .inputs ls es => .inputs ls (es.map project)
  | .rows ls p e rs => .rows ls p (project e) rs

def mapPage (a : Page K P R E) : Page K P R F :=
  ⟨a.asked.map (fun req => (req.1, project req.2)), a.sent.map project,
    a.pending.map (mapFrame project)⟩

variable (localMap : ∀ p r e, smaller p r (project e) = (meet p r e).map project)

include localMap in
theorem map_step (q : Stack K P R E) :
    step smaller entry (q.map (mapFrame project)) = mapPage project (step meet entry q) := by
  match q with
  | [] | .inputs _ [] :: _ | .inputs [] (_ :: _) :: _
  | .inputs (_ :: _) (_ :: _) :: _ | .rows _ _ _ [] :: _ | .rows _ _ _ (_ :: _) :: _ =>
      simp [step, mapPage, mapFrame, localMap]

include localMap in
theorem map_run (n : Nat) (q : Stack K P R E) :
    run smaller entry n (q.map (mapFrame project)) = mapPage project (run meet entry n q) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
      simp only [run, map_step meet entry project smaller localMap, mapPage,
        ih, List.map_append]

end Narrow

namespace Columns

open Mettapedia.Machines.CallerCursorJoin (Bindings put)
variable {Name Value : Type} [DecidableEq Name] [DecidableEq Value]
variable (needed : Name → Prop)

/-- The retained environment has a smaller domain. In a scoped
application, names include their activation identities. -/
def restrict (e : Bindings Name Value) : Bindings {x // needed x} Value :=
  fun k => e k.val

def full (key : {x // needed x}) (v : Value) (e : Bindings Name Value) :=
  (CallerCursorJoin.meet e key.val v).toList

def small (key : {x // needed x}) (v : Value) (e : Bindings {x // needed x} Value) :=
  (CallerCursorJoin.meet e key v).toList

theorem restrict_column (key : {x // needed x}) (v : Value) (e : Bindings Name Value) :
    small needed key v (restrict needed e) = (full needed key v e).map (restrict needed) := by
  have write : put (restrict needed e) key v = restrict needed (put e key.val v) := by
    funext j
    simp [put, restrict, Subtype.ext_iff]
  unfold small full CallerCursorJoin.meet
  change (match e key.val with
    | none => some (put (restrict needed e) key v)
    | some old => if old = v then some (restrict needed e) else none).toList = _
  cases value : e key.val with
  | none => simp [write]
  | some old => by_cases same : old = v <;> simp [same]

/-- Every residual pattern in this typed plan names a retained coordinate.
At any cut projection preserves the ordered replies and the locations of
failed lookups as observed on those coordinates. -/
theorem restrict_run (rows : K → List Value) (n : Nat)
    (q : Stack K {x // needed x} Value (Bindings Name Value)) :
    run (small needed) rows n (q.map (mapFrame (restrict needed))) =
      mapPage (restrict needed) (run (full needed) rows n q) :=
  map_run _ _ _ _ (restrict_column needed) n q

/-- A name used by a later match still constrains the result even if the
first body's value was discarded. Forgetting it admits an extra row. -/
theorem repeated_key :
    let read := fun (e : Bindings Unit Nat) => [7, 11].flatMap fun v =>
      (CallerCursorJoin.meet e () v).toList.map fun _ => v
    let blank : Bindings Unit Nat := fun _ => none
    read (put blank () 7) = [7] ∧ read blank = [7, 11] := by
  decide

end Columns

#print axioms cut
#print axioms resume
#print axioms finish
#print axioms complete_iff
#print axioms frame_bound
#print axioms reversed
#print axioms revalidate
#print axioms append_misses
#print axioms Harbour.missing_fare
#print axioms Harbour.keep_the_entry
#print axioms map_run
#print axioms Columns.restrict_run
#print axioms Columns.repeated_key

end Mettapedia.Machines.Cursor.JoinFrontier
