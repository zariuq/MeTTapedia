module

public import Mettapedia.Languages.MeTTa.Relay.NamedSearch

/-!
# Reading a zero test and a decreasing call as primitive recursion

The source computes on signed integers with list-valued lookup and a
local environment. The target is a functional on a natural-number state.
A successful reading changes a call at the predecessor into use of the
induction hypothesis. The latter is a function of the new state.

Two signatures of the shared equation language are used here, a unary
function and a function with two additional arguments. The mathematical
comparison concerns the clauses before any evaluation of a ground call.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.NaturalRecursion

open ScopedSearch Kind

inductive Shape where
  | unary
  | pair (left right : String)

abbrev State : Shape → Type
  | .unary => Unit
  | .pair _ _ => Nat × Nat

abbrev Expr := Phrase String num
abbrev Env := String → Nat
abbrev Code (s : Shape) := Env → (State s → Nat) → Nat

def ask (f : String) (δ : Methods List) (n : Int) : (s : Shape) → State s → List Int
  | .unary, _ => invoke δ (.unary f) n
  | .pair _ _, (a,b) => invoke₃ δ (.loop f num) n a b

def prior (x : String) : Expr := .two .sub (.ref x) (.zero (.lit 1))

/-- The Boolean records whether the tested argument still denotes
the positive counter. A shadowing binder hides it only in its body. -/
inductive Reads (f x : String) : {s : Shape} → List String → Bool → Expr → Code s → Prop where
  | lit {s Γ b} (n : Nat) :
      Reads f x (s := s) Γ b (.zero (.lit n)) (fun _ _ => n)
  | field {s Γ b y} (h : y ∈ Γ) :
      Reads f x (s := s) Γ b (.ref y) (fun ρ _ => ρ y)
  | prev {s Γ} :
      Reads f x (s := s) Γ true (prior x) (fun ρ _ => ρ x - 1)
  | add {s Γ b e t} {u v : Code s} :
      Reads f x Γ b e u → Reads f x Γ b t v →
      Reads f x Γ b (.two .add e t) (fun ρ h => u ρ h + v ρ h)
  | mul {s Γ b e t} {u v : Code s} :
      Reads f x Γ b e u → Reads f x Γ b t v →
      Reads f x Γ b (.two .mul e t) (fun ρ h => u ρ h * v ρ h)
  | bind {s Γ b e t} {u v : Code s} (form : Spelling) (y : String) :
      Reads f x Γ b e u → Reads f x (y::Γ) (b && decide (y ≠ x)) t v →
      Reads f x Γ b (.localValue form y e t)
        (fun ρ h => v (Function.update ρ y (u ρ h)) h)
  | again {Γ} :
      Reads f x (s := .unary) Γ true (.one (.user (.unary f)) (prior x)) (fun _ h => h ())
  | move {a b Γ e t} {u v : Code (.pair a b)} :
      Reads f x Γ true e u → Reads f x Γ true t v →
      Reads f x Γ true (.three (.user (.loop f num)) (prior x) e t)
        (fun ρ h => h (u ρ h,v ρ h))

variable {f x : String} {Γ : List String} {s : Shape} {b : Bool}

def Bound (Γ : List String) (ρ : Env) (σ : Phrase.Store String List) : Prop :=
  ∀ y ∈ Γ, σ num y = [(ρ y : Int)]

def Earlier (f x : String) (s : Shape) (b : Bool) (ρ : Env)
    (σ : Phrase.Store String List) (δ : Methods List) (h : State s → Nat) : Prop :=
  b = true → ∃ k : Nat, σ num x = [((k+1 : Nat) : Int)] ∧ ρ x = k+1 ∧
    ∀ a, ask f δ k s a = [(h a : Int)]

theorem Bound.more {ρ : Env} {σ : Phrase.Store String List}
    (env : Bound Γ ρ σ) (y : String) (n : Nat) :
    Bound (y::Γ) (Function.update ρ y n) (Phrase.update lists σ y (a := num) n) := by
  intro z mem
  by_cases eq : z = y
  · subst z
    simp [Phrase.update, lists]
  · have old := env z ((List.mem_cons.mp mem).resolve_left eq)
    simp [Phrase.update, eq, old]

theorem Earlier.more {ρ : Env} {σ : Phrase.Store String List} {δ : Methods List}
    {h : State s → Nat} (ok : Earlier f x s b ρ σ δ h) (y : String) (n : Nat) :
    Earlier f x s (b && decide (y ≠ x)) (Function.update ρ y n)
      (Phrase.update lists σ y (a := num) n) δ h := by
  intro flag
  obtain ⟨step,diff⟩ := Bool.and_eq_true _ _ |>.mp flag
  have neq : x ≠ y := Ne.symm (of_decide_eq_true diff)
  simpa [Phrase.update,neq] using ok step

private theorem read_prior (δ : Methods List) (σ : Phrase.Store String List) (k : Nat)
    (pos : σ num x = [((k+1 : Nat) : Int)]) :
    Phrase.run lists δ σ (prior x) = [(k : Int)] := by
  simp [prior, Phrase.run, pos, link, lists]

/-- Every variable, arithmetic operand and recursive application has
a single result. In particular a pair of arguments cannot silently
drop a failing branch or create a Cartesian product of repeated ones. -/
theorem evaluates {t : Expr} {v : Code s} (read : Reads f x Γ b t v)
    (δ : Methods List) (ρ : Env) (σ : Phrase.Store String List) (h : State s → Nat)
    (env : Bound Γ ρ σ) (last : Earlier f x s b ρ σ δ h) :
    Phrase.run lists δ σ t = [(v ρ h : Int)] := by
  induction read generalizing ρ σ with
  | lit => rfl
  | field hy => exact env _ hy
  | prev =>
    obtain ⟨k,pos,atK,_⟩ := last rfl
    simp only [atK,Nat.add_sub_cancel]
    exact read_prior δ σ k pos
  | add _ _ l r =>
    rw [Phrase.run, l ρ σ h env last, r ρ σ h env last, Int.natCast_add]
    rfl
  | mul _ _ l r =>
    rw [Phrase.run, l ρ σ h env last, r ρ σ h env last, Int.natCast_mul]
    rfl
  | @bind _ _ _ _ _ u _ _ y _ _ val body =>
    rw [Phrase.run, val ρ σ h env last]
    simpa [lists] using body _ _ h (env.more y (u ρ h)) (last.more y (u ρ h))
  | again =>
    obtain ⟨k,pos,_,ih⟩ := last rfl
    rw [Phrase.run, read_prior δ σ k pos]
    simpa [ask, invoke, link, lists] using ih ()
  | @move _ _ _ _ _ u v _ _ l r =>
    obtain ⟨k,pos,_,ih⟩ := last rfl
    rw [Phrase.run, read_prior δ σ k pos, l ρ σ h env last, r ρ σ h env last]
    simpa [ask, invoke₃, link, lists] using ih (u ρ h, v ρ h)

def fields (x : String) : Shape → List String
  | .unary => [x]
  | .pair a b => [b,a,x]

def initial (x : String) (n : Nat) : (s : Shape) → State s → Env
  | .unary, _ => Function.update (fun _ => 0) x n
  | .pair a b, (u,v) =>
      Function.update (Function.update (Function.update (fun _ => 0) x n) a u) b v

def store (x : String) (n : Nat) : (s : Shape) → State s → Phrase.Store String List
  | .unary, _ => Phrase.update lists (fun _ _ => []) x (a := num) n
  | .pair a b, (u,v) =>
      Phrase.update lists (Phrase.update lists
        (Phrase.update lists (fun _ _ => []) x (a := num) n) a (a := num) u) b (a := num) v

theorem assigned (x : String) (n : Nat) (s : Shape) (v : State s) :
    Bound (fields x s) (initial x n s v) (store x n s v) := by
  have none : Bound [] (fun _ => 0) (fun _ _ => []) := by intro y h; cases h
  cases s with
  | unary => exact none.more x n
  | pair a b => exact ((none.more x n).more a v.1).more b v.2

theorem counter (distinct : (fields x s).Nodup) (n : Nat) (v : State s) :
    initial x n s v x = n ∧ store x n s v num x = [(n : Int)] := by
  cases s with
  | unary => simp [initial, store, Phrase.update, lists]
  | pair a b =>
    simp [fields] at distinct
    have ax := Ne.symm distinct.2
    have bx := Ne.symm distinct.1.2
    simp [initial, store, Phrase.update, lists, ax, bx]

/-- A single named equation with the zero test in its body. -/
def body (x : String) (base step : Expr) : Expr :=
  .branch (.two .eq (.ref x) (.zero (.lit 0))) base step

def source (f x : String) (s : Shape) (base step : Expr) : Phrase.Definitions String
  | _, _, .unary g => match s with
    | .unary => if g = f then [Phrase.row (.var x .done) (body x base step)] else []
    | _ => []
  | _, _, .loop g .num => match s with
    | .pair a b => if g = f then
        [Phrase.row (.var x (.var a (.var b .done))) (body x base step)] else []
    | _ => []
  | _, _, _ => []

def compute (f x : String) (s : Shape) (base step : Expr) (order : Order)
    (cut : Methods List) (depth n : Nat) (v : State s) :=
  ask f (Phrase.atDepth (source f x s base step) order cut depth) n s v

theorem one_more (base step : Expr) (order : Order) (cut : Methods List)
    (d n : Nat) (v : State s) :
    compute f x s base step order cut (d+1) n v =
      Phrase.run lists (Phrase.atDepth (source f x s base step) order cut d)
        (store x n s v) (body x base step) := by
  cases s with
  | unary =>
    cases order <;> simp only [compute, ask, invoke, Phrase.atDepth, source, ↓reduceIte,
      Phrase.executeRows, Order.arrange, List.reverse_singleton, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Phrase.Row.enter, Phrase.row, Phrase.Head.pattern, select,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil]
    all_goals rfl
  | pair a b =>
    cases order <;> simp only [compute, ask, invoke₃, Phrase.atDepth, source, ↓reduceIte,
      Phrase.executeRows, Order.arrange, List.reverse_singleton, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Phrase.Row.enter, Phrase.row, Phrase.Head.pattern, select,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil]
    all_goals rfl

/-- The state stays an argument of the induction hypothesis. -/
def iterate (x : String) (s : Shape) (first next : Code s) : Nat → State s → Nat
  | 0, v => first (initial x 0 s v) (fun _ => 0)
  | n+1, v => next (initial x (n+1) s v) (iterate x s first next n)


private theorem choose (δ : Methods List) (σ : Phrase.Store String List)
    (base step : Expr) (n : Nat) (atX : σ num x = [(n : Int)]) :
    Phrase.run lists δ σ (body x base step) =
      if n = 0 then Phrase.run lists δ σ base else Phrase.run lists δ σ step := by
  simp [body, Phrase.run, link, lists, atX]

/-- Adequacy at every nonnegative exact input, for either traversal
and any behavior of calls beyond the cut. The bound is nesting of
calls, independent of how many times the recursive result is used. -/
theorem adequate {base step : Expr} {first next : Code s}
    (distinct : (fields x s).Nodup)
    (atZero : Reads f x (fields x s) false base first)
    (atStep : Reads f x (fields x s) true step next)
    (order : Order) (cut : Methods List) (d n : Nat) (v : State s) (enough : n < d) :
    compute f x s base step order cut d n v = [(iterate x s first next n v : Int)] := by
  induction n generalizing d v with
  | zero =>
    cases d with
    | zero => omega
    | succ d =>
      rw [one_more, choose _ _ _ _ _ (counter distinct 0 v).2, ite_eq_left rfl, iterate]
      exact evaluates atZero _ _ _ _ (assigned x 0 s v) (by intro h; cases h)
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨index,value⟩ := counter distinct (k+1) v
      rw [one_more, choose _ _ _ _ _ value, ite_eq_right (Nat.succ_ne_zero _), iterate]
      exact evaluates atStep _ _ _ _ (assigned x _ s v)
        (fun _ => ⟨k,value,index,fun a => ih d a (by omega)⟩)

/-- The set interpretation is uniquely characterized by the two
recursive equations. This also distinguishes a proof at every input
from comparisons at any finite list of arguments. -/
theorem determined (x : String) (s : Shape) (first next : Code s)
    (g : Nat → State s → Nat)
    (start : ∀ v, g 0 v = first (initial x 0 s v) (fun _ => 0))
    (advance : ∀ i v, g (i+1) v = next (initial x (i+1) s v) (g i)) :
    g = iterate x s first next := by
  funext n
  induction n with
  | zero => exact funext (fun v => (start v).trans (iterate.eq_1 ..).symm)
  | succ k ih =>
    funext v
    rw [advance, ih, iterate]


/-- Two derivations of a reading need not be equal proof objects.
On every natural input their resulting functions nevertheless agree. -/
theorem canonical {base step : Expr} {z z' r r' : Code s}
    (distinct : (fields x s).Nodup)
    (a : Reads f x (fields x s) false base z) (b : Reads f x (fields x s) true step r)
    (c : Reads f x (fields x s) false base z') (d : Reads f x (fields x s) true step r') :
    iterate x s z r = iterate x s z' r' := by
  funext n v
  have one := adequate distinct a b .written (fun _ _ => []) (n+1) n v (by omega)
  have two := adequate distinct c d .written (fun _ _ => []) (n+1) n v (by omega)
  have eq := (List.cons.inj (one.symm.trans two)).1
  omega

/-- Setting the local counter to two and subtracting one calls the
same function at one forever. This holds for both binding forms. -/
def cycling (form : Spelling) : Expr :=
  .localValue form "n" (.zero (.lit 2)) (.one (.user (.unary "repeat")) (prior "n"))

theorem shadow_refused (form : Spelling) :
    ¬ ∃ v : Code .unary, Reads "repeat" "n" ["n"] true (cycling form) v := by
  rintro ⟨v,h⟩
  cases h with
  | bind _ _ _ inner => cases inner

theorem still_at_one (form : Spelling) (order : Order) (cut : Methods List) (depth : Nat) :
    compute "repeat" "n" .unary (.zero (.lit 0)) (cycling form) order cut depth 1 () =
      invoke cut (.unary "repeat") 1 := by
  induction depth with
  | zero => rfl
  | succ d ih =>
    rw [one_more]
    simpa [body, cycling, Phrase.run, prior, store, Phrase.update, lists, link, compute, ask, invoke] using ih

end Mettapedia.Languages.MeTTa.Relay.NaturalRecursion
