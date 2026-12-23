module

public import Mettapedia.Machines.Cursor.TermPathPosting
public import Mettapedia.GSLT.Dynamics.RegionPortfolio

/-!
# Whole rigid subtrees as keys for occurrence selection

A query and a stored occurrence need not use the same representation for
their numeric leaves. A partial labelling can still refute a match. When
both subtrees are resolved, agreement of their leaves implies agreement
of the labels. Open or unclassified parts require the ordinary matcher.

Selection preserves the order of every answer including repeated rows,
all witnesses supplied by the matcher and the order seen by a continuation.
The number of candidates inspected is a different observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.RigidPosting

open TermPathPosting (Term subst)
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability (available)

/-- The matcher determines which leaf labels it identifies. In particular
a floating representation may agree with an integer. -/
inductive Agrees (meets : Nat → Nat → Prop) : Term → Term → Prop
  | leaf {a b : Nat} : meets a b → Agrees meets (.key a) (.key b)
  | var (i : Nat) : Agrees meets (.var i) (.var i)
  | node {xs ys : List Term} : xs.length = ys.length →
      (∀ (i : Nat) a b, xs[i]? = some a → ys[i]? = some b → Agrees meets a b) →
      Agrees meets (.node xs) (.node ys)

def Matches (meets : Nat → Nat → Prop) (q r : Term) : Prop :=
  ∃ left right, Agrees meets (subst left q) (subst right r)

structure Projection where
  label : Nat → Option Nat
  bucket : Term → Nat
  path : List Nat

variable {meets : Nat → Nat → Prop} {p : Projection} {s t : Term}

def Admissible (meets : Nat → Nat → Prop) (p : Projection) :=
  ∀ {i j a b}, meets i j → p.label i = some a → p.label j = some b → a = b

/-- Only use a whole key when every leaf has a label. -/
def closed (f : Nat → Option Nat) : Term → Bool
  | .key n => (f n).isSome
  | .var _ => false
  | .node xs => xs.all (closed f)

def relabel (f : Nat → Option Nat) : Term → Term
  | .key n => .key ((f n).getD n)
  | .var i => .var i
  | .node xs => .node (xs.map (relabel f))

def part : Term → List Nat → Option Term
  | t, [] => some t
  | .node xs, i :: is => xs[i]?.bind (fun x => part x is)
  | _, _ :: _ => none

def key (p : Projection) (t : Term) : Option Nat := do
  let a ← part t p.path
  if closed p.label a then some (p.bucket (relabel p.label a)) else none

def candidate (p : Projection) (q r : Term) : Bool :=
  match key p q, key p r with
  | some a, some b => a == b
  | _, _ => true

theorem closed_subst (f : Nat → Option Nat) (env : Nat → Term) {t : Term}
    (fixed : closed f t = true) : subst env t = t := by
  cases equation : t with
  | key => simp [subst]
  | var => simp [equation, closed] at fixed
  | node xs =>
    rw [subst]
    congr 1
    rw [equation,closed] at fixed
    have ok : xs.map (subst env) = xs.map id := by
      apply List.map_congr_left
      intro x hx
      exact closed_subst f env (t := x) (List.all_eq_true.mp fixed _ hx)
    simpa using ok
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem hx
  rw [equation,Term.node.sizeOf_spec]
  omega

theorem part_subst (f : Nat → Option Nat) (env : Nat → Term)
    {path : List Nat} (found : part t path = some s)
    (fixed : closed f s = true) : part (subst env t) path = some s := by
  induction path generalizing t with
  | nil =>
    have eq : t = s := Option.some.inj found
    rw [eq, closed_subst f env fixed]
    rfl
  | cons i path ih =>
    cases t with
    | key | var => cases found
    | node xs =>
      simp only [part,Option.bind_eq_some_iff] at found
      obtain ⟨x,hx,use⟩ := found
      simpa only [subst,part,List.getElem?_map,hx,Option.map_some,Option.bind_some] using ih use

theorem Agrees.selected {x y : Term} (ok : Agrees meets s t) {path : List Nat}
    (a : part s path = some x) (b : part t path = some y) : Agrees meets x y := by
  induction path generalizing s t with
  | nil =>
    rw [← Option.some.inj (show some s = some x from a),
      ← Option.some.inj (show some t = some y from b)]
    exact ok
  | cons i path ih =>
    cases ok with
    | node _ children =>
      simp only [part, Option.bind_eq_some_iff] at a b
      obtain ⟨u,hu,rest⟩ := a
      obtain ⟨v,hv,more⟩ := b
      exact ih (children i u v hu hv) rest more
    | leaf | var => cases a

theorem Agrees.labels (licence : Admissible meets p) (ok : Agrees meets s t)
    (a : closed p.label s = true) (b : closed p.label t = true) :
    relabel p.label s = relabel p.label t := by
  induction ok with
  | @leaf i j same =>
    rw [closed] at a b
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (show (p.label i).isSome from a)
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (show (p.label j).isSome from b)
    simp [relabel,hx,hy,licence same hx hy]
  | var => rfl
  | @node xs ys len _ ih =>
    rw [closed] at a b
    simp only [relabel, Term.node.injEq]
    apply List.ext_getElem
    · simpa using len
    intro i hi hj
    simp only [List.length_map] at hi hj
    rw [List.getElem_map,List.getElem_map]
    exact ih i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
      (List.all_eq_true.mp a _ (List.getElem_mem hi))
      (List.all_eq_true.mp b _ (List.getElem_mem hj))

theorem reveal {v : Nat} (h : key p t = some v) :
    ∃ x, part t p.path = some x ∧ closed p.label x = true ∧ p.bucket (relabel p.label x) = v := by
  cases a : part t p.path with
  | none => simp [key,a] at h
  | some x =>
    cases b : closed p.label x with
    | false => simp [key,a,b] at h
    | true => exact ⟨x,rfl,b,by simpa [key,a,b] using h⟩

theorem matches_candidate (licence : Admissible meets p) (found : Matches meets s t) :
    candidate p s t = true := by
  obtain ⟨left,right,ok⟩ := found
  unfold candidate
  split
  · rename_i u v a b
    obtain ⟨x,hx,c,rfl⟩ := reveal a
    obtain ⟨y,hy,d,rfl⟩ := reveal b
    have same := ok.selected (part_subst _ left hx c) (part_subst _ right hy d)
    rw [same.labels licence c d,beq_self_eq_true]
  · rfl

/-- Processing an occurrence can produce any observable effects. Those
effects can include bindings, the rest of the continuation, output, or
an already completed search. Only impossible matches must be silent. -/
structure Read (State : Type) where
  query : Term
  rows : List (Nat × Term)
  first : State
  visit : State → Nat × Term → State

variable {State : Type}

def Silent (meets : Nat → Nat → Prop) (q : Read State) : Prop :=
  ∀ state row, ¬ Matches meets q.query row.2 → q.visit state row = state

def scan (q : Read State) := q.rows.foldl q.visit q.first

def run (p : Projection) (q : Read State) :=
  (q.rows.filter (fun row => candidate p q.query row.2)).foldl q.visit q.first

theorem ordered (licence : Admissible meets p) {q : Read State} (quiet : Silent meets q) :
    run p q = scan q := by
  suffices ∀ (rows : List (Nat × Term)) (start : State),
      (rows.filter (fun row => candidate p q.query row.2)).foldl q.visit start =
        rows.foldl q.visit start from this _ _
  intro rows
  induction rows with
  | nil => exact fun _ => rfl
  | cons row rest ih =>
    intro start
    cases selected : candidate p q.query row.2 with
    | true => simpa [selected] using ih (q.visit start row)
    | false =>
      have impossible : ¬ Matches meets q.query row.2 := by
        intro found
        cases selected.symm.trans (matches_candidate licence found)
      simpa [selected,quiet start row impossible] using ih start

/-- The same plans can be used after restricting the reachable reads or
forgetting parts of the final state. A visit counter on failed rows would
need a separate argument. -/
theorem applicable (obs : Mettapedia.GSLT.Dynamics.RegionObservations.Family.{0,0,0} State)
    (licence : Admissible meets p) :
    p ∈ available run scan obs {q : Read State | Silent meets q} := by
  intro q ok field
  rw [ordered licence ok]

/-- A position list and a trie can enumerate the same rows in different
orders. With at most one candidate that permutation is unobservable. -/
theorem one_position {α : Type} {xs ys : List α} (same : List.Perm xs ys)
    (few : xs.length ≤ 1) : xs = ys := by
  match xs with
  | [] => simpa using same.symm
  | [x] => exact same.singleton_eq
  | x :: y :: zs => simp at few

/-- A retained posting is a list of physical positions. Filtering out
deleted positions before reading their values avoids dereferencing dead
records. A conservative posting can still include a deleted position. -/
def live (keep : Nat → Bool) (xs : List (Nat × Term)) :=
  xs.filter (fun row => keep row.1)

theorem marked (licence : Admissible meets p) {q : Read State}
    (keep : Nat → Bool) (snapshot : List (Nat × Term))
    (inventory : List.Perm (live keep snapshot) q.rows)
    (few : (snapshot.filter (fun row => candidate p q.query row.2)).length ≤ 1)
    (quiet : Silent meets q) :
    (live keep (snapshot.filter (fun row => candidate p q.query row.2))).foldl
      q.visit q.first = scan q := by
  have commute : live keep (snapshot.filter (fun row => candidate p q.query row.2)) =
      (live keep snapshot).filter (fun row => candidate p q.query row.2) := by
    simp only [live,List.filter_filter]
    apply List.filter_congr
    intro x _
    exact Bool.and_comm _ _
  have positions := inventory.filter (fun row => candidate p q.query row.2)
  rw [← commute] at positions
  have single := one_position positions (le_trans (List.length_filter_le ..) few)
  rw [single]
  exact ordered licence quiet

/-- A published posting retains positions only. Its reader resolves a
position after consulting the snapshot, so no value is required at an
invisible position. An absent live position is an observable failure. -/
def resolve (keep : Nat → Bool) (atSlot : Nat → Option Term) (positions : List Nat) :=
  (positions.filter keep).mapM fun i => (atSlot i).map (i, ·)

theorem materialize (keep : Nat → Bool) (atSlot : Nat → Option Term)
    (xs : List (Nat × Term))
    (available : ∀ row ∈ xs, keep row.1 = true → atSlot row.1 = some row.2) :
    resolve keep atSlot (xs.map Prod.fst) = some (live keep xs) := by
  induction xs with
  | nil => simp [resolve,live]
  | cons row rest ih =>
    have tail := ih (fun r mem => available r (List.mem_cons_of_mem _ mem))
    unfold resolve live at *
    cases pending : keep row.1 with
    | false => simpa [pending] using tail
    | true => simp [pending,available row (by simp) pending,tail]

theorem read_marked (licence : Admissible meets p) {q : Read State}
    (keep : Nat → Bool) (atSlot : Nat → Option Term)
    (snapshot : List (Nat × Term))
    (inventory : List.Perm (live keep snapshot) q.rows)
    (present : ∀ row ∈ snapshot, keep row.1 = true → atSlot row.1 = some row.2)
    (few : (snapshot.filter (fun row => candidate p q.query row.2)).length ≤ 1)
    (quiet : Silent meets q) :
    let slots := (snapshot.filter (fun row => candidate p q.query row.2)).map Prod.fst
    (resolve keep atSlot slots).map (fun found => found.foldl q.visit q.first) =
      some (scan q) := by
  dsimp only
  rw [materialize keep atSlot _ (fun row mem => present _ (List.mem_filter.mp mem).1),
    Option.map_some, marked licence keep snapshot inventory few quiet]

end Mettapedia.Machines.Cursor.RigidPosting

