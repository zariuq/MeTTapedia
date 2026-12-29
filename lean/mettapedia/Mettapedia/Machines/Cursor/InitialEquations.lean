module

public import Mettapedia.Machines.Cursor.RigidPosting

/-!
# Reading initial equations of a clause

The reflected equations are put in head argument order, with
the variable first. Repeated names in the view may identify a
variable with itself. This affects the displayed syntax. At each
assignment the reflected conjunction has exactly the same solutions.

A call runs the continuation after matching the head. A rigid component of an
initial equation can rule out a candidate before execution, even when
the whole argument is needed later. The order of effects is not a
consequence of commutativity of pure equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.InitialEquations

open TermPathPosting (Term subst project rigid_subst)

abbrev Env := Nat → Term
abbrev Equation := Term × Term

def Holds (env : Env) (eq : Equation) := subst env eq.1 = subst env eq.2

def Solution (env : Env) (xs : List Equation) := ∀ x ∈ xs, Holds env x

def orient : Equation → Equation
  | (.var n, t) => (.var n, t)
  | (t, .var n) => (.var n, t)
  | other => other

theorem orient_exact (e : Env) (x : Equation) : Holds e (orient x) ↔ Holds e x := by
  obtain ⟨l,r⟩ := x
  cases l <;> cases r <;> simp [Holds, orient, eq_comm]

def tests (n : Nat) : Equation → Bool
  | (.var _, .var _) => false
  | (.var m, _) => n == m
  | _ => false

/-- Only the first constructor test of each argument is moved.
All remaining goals keep their order. -/
def takeFirst (n : Nat) : List Equation → List Equation × List Equation
  | [] => ([],[])
  | x :: xs =>
    if tests n x then ([x],xs) else
      let (picked,rest) := takeFirst n xs
      (picked,x :: rest)

theorem split_perm (n : Nat) (xs : List Equation) :
    ((takeFirst n xs).1 ++ (takeFirst n xs).2).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases found : tests n x with
    | true => simp [takeFirst,found]
    | false =>
      obtain ⟨yes,no,eq⟩ : ∃ yes no, takeFirst n xs = (yes,no) :=
        ⟨_,_,Prod.mk.eta.symm⟩
      simp only [eq] at ih
      simp only [takeFirst,found,Bool.false_eq_true,ite_false,eq]
      exact (List.perm_middle).trans (.cons x ih)

def inOrder : List Nat → List Equation → List Equation
  | [], xs => xs
  | n :: ns, xs => (takeFirst n xs).1 ++ inOrder ns (takeFirst n xs).2

theorem inOrder_perm (head : List Nat) (xs : List Equation) :
    (inOrder head xs).Perm xs := by
  induction head generalizing xs with
  | nil => exact .refl _
  | cons n ns ih =>
    rw [inOrder]
    exact ((ih _).append_left _).trans (split_perm n xs)

def showBody (head aliases : List Nat) (xs : List Equation) : List Equation :=
  inOrder head (xs.map orient ++ aliases.map (fun n => (Term.var n, Term.var n)))

theorem same_solutions (e : Env) (head aliases : List Nat) (xs : List Equation) :
    Solution e (showBody head aliases xs) ↔ Solution e xs := by
  unfold Solution showBody
  simp only [(inOrder_perm head _).mem_iff, List.mem_append, List.mem_map]
  constructor
  · intro h x member
    exact (orient_exact e x).mp (h _ (.inl ⟨x,member,rfl⟩))
  · intro h _ fromEither
    rcases fromEither with ⟨x,member,rfl⟩ | ⟨n,_,rfl⟩
    · exact (orient_exact e x).mpr (h x member)
    · rfl

/-- A position in the known input and the corresponding position
of a guard are rigid in every assignment. -/
theorem excluded {call guard : Term} {arg a b : Nat} {path : List Nat}
    (query : project call path = .key a) (shape : project guard path = .key b)
    (apart : a ≠ b) (e : Env) (supplied : e arg = subst e call) :
    ¬ Holds e (.var arg, guard) := by
  intro h
  have fits : e arg = subst e guard := by simpa only [Holds, subst] using h
  have same : subst e call = subst e guard := supplied.symm.trans fits
  have found := rigid_subst e call path a query
  rw [same, rigid_subst e guard path b shape] at found
  exact apart (TermPathPosting.Projection.key.inj found.symm)

/-- Disjoint leading keys settle alternatives without evaluating the
other body or running the chosen body's continuation twice. -/
theorem disjoint {q r : Term} {path : List Nat} {a b : Nat}
    (first : project q path = .key a) (second : project r path = .key b)
    (apart : a ≠ b) (l t : Env) : subst l q ≠ subst t r := by
  intro eq
  have one := rigid_subst l q path a first
  rw [eq, rigid_subst t r path b second] at one
  exact apart (TermPathPosting.Projection.key.inj one.symm)

theorem same_outer_key_is_inconclusive :
    let a := Term.node [.key 1,.key 2]
    let b := Term.node [.key 1,.key 3]
    project a [0] = project b [0] ∧ ∀ l t : Env, subst l a ≠ subst t b := by
  refine ⟨rfl, ?_⟩
  exact disjoint (path := [1]) (a := 2) (b := 3) rfl rfl (by decide)

theorem effects_cannot_be_permuted :
    let append (i : Nat) (xs : List Nat) := xs ++ [i]
    append 1 (append 2 []) ≠ append 2 (append 1 []) := by decide

/-- A name absent from a term is free to receive a private equation's
solution without changing any of the term's observations. -/
def avoids (i : Nat) : Term → Bool
  | .key _ => true
  | .var j => j != i
  | .node xs => xs.all (avoids i)

def change (e : Env) (i : Nat) (v : Term) : Env := fun j => if j = i then v else e j

theorem untouched (e : Env) (i : Nat) (v t : Term) (h : avoids i t) :
    subst (change e i v) t = subst e t := by
  cases equation : t with
  | key => simp [subst]
  | var j =>
    have neq : j ≠ i := by simpa [equation,avoids] using h
    simp [subst,change,neq]
  | node xs =>
    simp only [subst,Term.node.injEq]
    apply List.map_congr_left
    intro x hx
    rw [equation,avoids] at h
    exact untouched e i v x (List.all_eq_true.mp h _ hx)
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem hx
  rw [equation,Term.node.sizeOf_spec]
  omega

/-- Only the isolated name may be forgotten. The remaining equations
can include all the arguments of the call and all its visible results. -/
theorem project_private (e : Env) (i : Nat) (t : Term) (rest : List Equation)
    (fresh : avoids i t) (alone : ∀ x ∈ rest, avoids i x.1 ∧ avoids i x.2) :
    (∃ v, Solution (change e i v) ((.var i,t) :: rest)) ↔ Solution e rest := by
  have same (v : Term) (x : Equation) (hx : x ∈ rest) :
      Holds (change e i v) x ↔ Holds e x := by
    obtain ⟨hl,hr⟩ := alone x hx
    rw [Holds,Holds,untouched _ _ _ _ hl,untouched _ _ _ _ hr]
  constructor
  · rintro ⟨v,h⟩ x hx
    exact (same v x hx).mp (h x (List.mem_cons_of_mem _ hx))
  · intro h
    refine ⟨subst e t, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · change subst (change e i (subst e t)) (.var i) = subst (change e i (subst e t)) t
      rw [untouched _ _ _ _ fresh]
      simp [subst,change]
    · exact (same _ x hx).mpr (h x hx)

theorem shared_name_matters :
    ¬ ∃ e, Solution e [(.var 0,.key 1),(.var 0,.key 2)] := by
  rintro ⟨e,h⟩
  have a : e 0 = .key 1 := by simpa [Holds,subst] using h (.var 0,.key 1) (by simp)
  have b : e 0 = .key 2 := by simpa [Holds,subst] using h (.var 0,.key 2) (by simp)
  exact absurd (a.symm.trans b) (by simp)

/-! ## A head is a single observation boundary

The matcher supplies the next state and the ordered wakes, a mismatch
or an exception. Its state can carry a substitution and all private
work needed for the next argument. An observer receives the final
state, never a partial one.
-/

inductive Outcome (σ ω ε : Type)
  | mismatch
  | raised (reason : ε)
  | matched (state : σ) (wakes : List ω)
  deriving DecidableEq

variable {σ ω ε : Type}

def prepend (pending : List ω) : Outcome σ ω ε → Outcome σ ω ε
  | .matched s ws => .matched s (pending ++ ws)
  | .mismatch => .mismatch
  | .raised e => .raised e

/-- The semantics of a single head, in order of its arguments. -/
def matchAll (step : Equation → σ → Outcome σ ω ε) :
    List Equation → σ → Outcome σ ω ε
  | [], s => .matched s []
  | eq :: rest, s =>
    match step eq s with
    | .matched t ws => prepend ws (matchAll step rest t)
    | .mismatch => .mismatch
    | .raised e => .raised e

/-- Process the arguments from left to right with a stack of pending
wakes. A mismatch or exception discards the stack. -/
def enter (step : Equation → σ → Outcome σ ω ε) :
    List Equation → σ → List ω → Outcome σ ω ε
  | [], s, pending => .matched s pending.reverse
  | eq :: rest, s, pending =>
    match step eq s with
    | .matched t ws => enter step rest t (ws.reverse ++ pending)
    | .mismatch => .mismatch
    | .raised e => .raised e

theorem enter_pending (step : Equation → σ → Outcome σ ω ε)
    (xs : List Equation) (s : σ) (pending : List ω) :
    enter step xs s pending = prepend pending.reverse (matchAll step xs s) := by
  induction xs generalizing s pending with
  | nil => simp [enter,matchAll,prepend]
  | cons x xs ih =>
    cases h : step x s with
    | mismatch => simp [enter,matchAll,h,prepend]
    | raised e => simp [enter,matchAll,h,prepend]
    | matched t ws =>
      simp only [enter,matchAll,h,ih]
      cases matchAll step xs t <;> simp [prepend]

theorem one_boundary (step : Equation → σ → Outcome σ ω ε)
    (xs : List Equation) (s : σ) : enter step xs s [] = matchAll step xs s := by
  rw [enter_pending]
  cases matchAll step xs s <;> simp [prepend]

theorem later_failure (step : Equation → σ → Outcome σ ω ε)
    {xs : List Equation} {s : σ} (pending : List ω)
    (miss : matchAll step xs s = .mismatch) : enter step xs s pending = .mismatch := by
  rw [enter_pending,miss,prepend]

theorem later_exception (step : Equation → σ → Outcome σ ω ε)
    {xs : List Equation} {s : σ} {err : ε} (pending : List ω)
    (raised : matchAll step xs s = .raised err) : enter step xs s pending = .raised err := by
  rw [enter_pending,raised,prepend]

def observeKey : Equation → Nat → Outcome Nat Nat Nat
  | (.var k,.key n), s => .matched (s+n) [k]
  | (.key _,_), _ => .mismatch
  | _, _ => .raised 1

theorem both_visible :
    enter observeKey [(.var 1,.key 3),(.var 2,.key 4)] 0 [] = .matched 7 [1,2] := by decide

theorem releasing_early_changes_the_trace :
    enter observeKey [(.var 1,.key 3)] 0 [] = .matched 3 [1] ∧
    enter observeKey [(.var 1,.key 3),(.key 2,.key 4)] 0 [] = .mismatch := by decide

theorem order_of_failure_and_exception :
    enter observeKey [(.key 0,.key 1),(.var 1,.var 2)] 0 [] = .mismatch ∧
    enter observeKey [(.var 1,.var 2),(.key 0,.key 1)] 0 [] = .raised 1 := by decide

end Mettapedia.Machines.Cursor.InitialEquations
