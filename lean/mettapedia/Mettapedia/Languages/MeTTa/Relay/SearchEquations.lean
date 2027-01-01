module

public import Mettapedia.Languages.MeTTa.Relay.ScopedSearch

/-!
# Ordered equations over integers, truth values and stacks

The syntax stores the bodies of the equations as binding terms. The
integer used to test a diagonal is signed. A stack pattern can bind a
head and tail or test the empty stack. A call to an ordinary user name
is interpreted by a supplied table. Cutting recursion means leaving
the remaining calls to an arbitrary table. Independence of that table
will justify a finite unfolding.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ScopedSearch

open Mettapedia.OSLF.Binding TypeModel
open Handler RequestPaths

inductive Kind where
  | num | flag | stack
  deriving DecidableEq

open Kind

abbrev Val : Kind → Type
  | num => Int
  | flag => Bool
  | stack => List Int

/-- User names have a signature, but no built-in interpretation. -/
inductive Name : List Kind → Kind → Type where
  | unary (word : String) : Name [num] num
  | scan (word : String) : Name [num, num, stack] flag
  | loop (word : String) (s : Kind) : Name [num, num, s] s

inductive Word : List Kind → Kind → Type where
  | lit (n : Int) : Word [] num
  | bool (b : Bool) : Word [] flag
  | nil : Word [] stack
  | cell : Word [num, stack] stack
  | eq : Word [num, num] flag
  | gt : Word [num, num] flag
  | le : Word [num, num] flag
  | add : Word [num, num] num
  | mul : Word [num, num] num
  | sub : Word [num, num] num
  | or : Word [flag, flag] flag
  | user {args s} (name : Name args s) : Word args s

abbrev lang : Vocabulary := ⟨Kind, flag, Word⟩
abbrev dataModel : Meaning lang := ⟨Val, fun b => b⟩
abbrev Body := Expr lang
abbrev Context := Valuation Val
abbrev Inputs := Values Val

variable {Γ Δ xs : List Kind} {s a b c : Kind} {F G : Type → Type}

def get (v : Var Γ s) : Body Γ s := .var v

def op₀ (f : Word [] s) : Body Γ s := call (L := lang) f .nil
def op₁ (f : Word [a] s) (x : Body Γ a) : Body Γ s :=
  call (L := lang) f (.cons x .nil)
def op₂ (f : Word [a,b] s) (x : Body Γ a) (y : Body Γ b) : Body Γ s :=
  call (L := lang) f (.cons x (.cons y .nil))
def op₃ (f : Word [a,b,c] s) (x : Body Γ a) (y : Body Γ b) (z : Body Γ c) : Body Γ s :=
  call (L := lang) f (.cons x (.cons y (.cons z .nil)))

def number (i : Int) : Body Γ num := op₀ (.lit i)

abbrev Methods (F : Type → Type) :=
  ∀ {xs s}, Name xs s → Inputs xs → F (Val s)

def link (E : Effects F) (δ : Methods F) : Calls dataModel F
  | _, _, .lit n, _ => E.ret n
  | _, _, .bool b, _ => E.ret b
  | _, _, .nil, _ => E.ret []
  | _, _, .cell, (x, xs, _) => E.ret (x :: xs)
  | _, _, .eq, (x, y, _) => E.ret (x == y)
  | _, _, .gt, (x, y, _) => E.ret (decide (x > y))
  | _, _, .le, (x, y, _) => E.ret (decide (x ≤ y))
  | _, _, .add, (x, y, _) => E.ret (x + y)
  | _, _, .mul, (x, y, _) => E.ret (x * y)
  | _, _, .sub, (x, y, _) => E.ret (x - y)
  | _, _, .or, (x, y, _) => E.ret (x || y)
  | _, _, .user f, args => δ f args

/-- Matching follows the arguments left to right. The most recently
bound name is nearest to the body, even when it came from a pattern. -/
inductive Pattern : List Kind → List Kind → Type where
  | done : Pattern [] []
  | var {xs Γ : List Kind} {s : Kind} : Pattern xs Γ → Pattern (s :: xs) (Γ ++ [s])
  | nil {xs Γ : List Kind} : Pattern xs Γ → Pattern (stack :: xs) Γ
  | cell {xs Γ : List Kind} : Pattern xs Γ → Pattern (stack :: xs) (Γ ++ [stack, num])

def select : {xs Γ : List Kind} → Pattern xs Γ → Inputs xs → List (Context Γ)
  | _, _, .done, _ => [.nil]
  | _, _, .var pat, (v, rest) =>
    (select pat rest).map fun ρ => ρ.append (.cons v .nil)
  | _, _, .nil pat, ([], rest) => select pat rest
  | _, _, .nil _, (_ :: _, _) => []
  | _, _, .cell _, ([], _) => []
  | _, _, .cell pat, (q :: tail, rest) =>
    (select pat rest).map fun ρ => ρ.append (.cons tail (.cons q .nil))

abbrev Equation (xs : List Kind) (s : Kind) := Clause lang (Pattern xs) s
abbrev Equations (xs : List Kind) (s : Kind) := List (Equation xs s)

def equation (p : Pattern xs Γ) (rhs : Body Γ s) : Equation xs s := ⟨Γ,p,rhs⟩

def run (δ : Methods List) (order : Order) (eqs : Equations xs s) (args : Inputs xs) :
    List (Val s) :=
  (instances lists (link lists δ) (select (xs := xs)) order eqs args).flatten

variable {Q : Type} {R : Q → Type}

def emit (δ : Methods (Program Q R)) (order : Order) (eqs : Equations xs s) (args : Inputs xs) :
    List (Program Q R (Val s)) :=
  instances (requests R) (link (requests R) δ) (select (xs := xs)) order eqs args

theorem ordered_calls (m : Menu R) (δ : Methods (Program Q R)) (ε : Methods List)
    (agree : ∀ {ps t} (f : Name ps t) (v : Inputs ps), execute m (δ f v) = ε f v)
    (order : Order) (eqs : Equations xs s) (args : Inputs xs) :
    ((emit δ order eqs args).flatMap (table m)).map Prod.snd = run ε order eqs args := by
  refine ordered (D := dataModel) (δ := link (requests R) δ) (ε := link lists ε) m ?_ (select (xs := xs)) order eqs args
  intro ps t op v
  cases op <;> first | rfl | exact agree _ v

/-- An equation table only. The table supplied at the cut can give
any answers at all, including repetitions, at every remaining call. -/
abbrev Source := ∀ {xs s}, Name xs s → Equations xs s

def unfoldCalls (source : Source) (order : Order) (cut : Methods List) : Nat → Methods List
  | 0 => cut
  | d + 1 => fun name args => run (unfoldCalls source order cut d) order (source name) args

/-- Constructor equations with the ordinary variable pattern. -/
def oneArg (body : Body [num] num) : Equation [num] num :=
  equation (.var .done) body

def loopArg (body : Body [s,num,num] s) : Equation [num,num,s] s :=
  equation (.var (.var (.var .done))) body

def invoke (δ : Methods F) (name : Name [a] s) (x : Val a) : F (Val s) :=
  δ name (x,.unit)

def invoke₃ (δ : Methods F) (name : Name [a,b,c] s)
    (x : Val a) (y : Val b) (z : Val c) : F (Val s) := δ name (x,y,z,.unit)

def localEnv (E : Effects F) (x : Val s) (y z : Int) : Env dataModel F [s,num,num] :=
  fun i v => E.ret ((Valuation.cons (value := Val) x (.cons (a := num) y (.cons (a := num) z .nil))) i v)

theorem one_loop (δ : Methods List) (order : Order)
    (t : Body [s,num,num] s) (k n : Int) (x : Val s) :
    run δ order [loopArg t] (k,n,x,.unit) =
      eval lists (link lists δ) t (localEnv lists x n k) := by
  cases order <;> simp [run, instances, Order.arrange, loopArg, equation, select, eval]
  all_goals change _ ++ [] = _; exact List.append_nil _

theorem emit_loop (δ : Methods (Program Q R)) (order : Order)
    (t : Body [s,num,num] s) (k n : Int) (x : Val s) :
    emit δ order [loopArg t] (k,n,x,.unit) =
      [eval (requests R) (link (requests R) δ) t (localEnv (requests R) x n k)] := by
  cases order <;> rfl

theorem eval_get (E : Effects F) (δ : Methods F) (ρ : Env dataModel F Γ)
    (v : Var Γ s) : eval E (link E δ) (get v) ρ = ρ _ v := rfl

theorem eval_branch (E : Effects F) (δ : Methods F) (ρ : Env dataModel F Γ)
    (test : Body Γ flag) (l r : Body Γ s) :
    eval E (link E δ) (branch test l r) ρ =
      E.feed (eval E (link E δ) test ρ) (fun b =>
        if b then eval E (link E δ) l ρ else eval E (link E δ) r ρ) := rfl

theorem eval_empty (E : Effects F) (δ : Methods F) (ρ : Env dataModel F Γ) :
    eval E (link E δ) (empty (s := s)) ρ = E.fail := rfl

theorem eval_const (E : Effects F) (δ : Methods F) (ρ : Env dataModel F Γ)
    (f : Word [] s) :
    eval E (link E δ) (op₀ f) ρ = link E δ f .unit := rfl

theorem eval_unary (E : Effects F) (δ : Methods F) (ρ : Env dataModel F Γ)
    (f : Word [a] s) (x : Body Γ a) :
    eval E (link E δ) (op₁ f x) ρ =
      E.feed (eval E (link E δ) x ρ) (fun i => link E δ f (i,.unit)) := rfl

theorem eval_binary (E : Effects F) (δ : Methods F) (ρ : Env dataModel F Γ)
    (f : Word [a,b] s) (x : Body Γ a) (y : Body Γ b) :
    eval E (link E δ) (op₂ f x y) ρ =
      E.feed (eval E (link E δ) x ρ) fun i =>
        E.feed (eval E (link E δ) y ρ) fun j => link E δ f (i,j,.unit) := rfl

theorem eval_ternary (E : Effects F) (δ : Methods F) (ρ : Env dataModel F Γ)
    (f : Word [a,b,c] s) (x : Body Γ a) (y : Body Γ b) (z : Body Γ c) :
    eval E (link E δ) (op₃ f x y z) ρ =
      E.feed (eval E (link E δ) x ρ) fun i =>
        E.feed (eval E (link E δ) y ρ) fun j =>
          E.feed (eval E (link E δ) z ρ) fun k => link E δ f (i,j,k,.unit) := rfl

/-- The nonrecursive and recursive clauses of a countdown producer.
A producer may contain repeated clauses. -/
inductive Offer where
  | current | increment | earlier
  deriving DecidableEq

namespace Offer

def body (name : String) : Offer → Body [num] num
  | .current => get .zero
  | .increment => op₂ .add (get .zero) (number 1)
  | .earlier => branch (op₂ .gt (get .zero) (number 1))
      (op₁ (.user (.unary name)) (op₂ .sub (get .zero) (number 1))) empty

def code (name : String) (clauses : List Offer) : Equations [num] num :=
  clauses.map (fun op => oneArg (body name op))

def layer (actions : List Offer) (n : Int) (prior : List Int) : List Int :=
  actions.flatMap fun
    | .current => [n]
    | .increment => [n+1]
    | .earlier => prior

def menu (actions : List Offer) : Nat → List Int
  | 0 => layer actions 0 []
  | 1 => layer actions 1 []
  | n+2 => layer actions (n+2 : Nat) (menu actions (n+1))

theorem run_layer (δ : Methods List) (name : String) (ops : List Offer) (n : Int) :
    run δ .written (code name ops) (n,.unit) =
      layer ops n (if n > 1 then invoke δ (.unary name) (n-1) else []) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    change eval lists (link lists δ) (body name op)
      (fun i v => lists.ret ((Valuation.cons (value := Val) (a := num) n .nil) i v)) ++
        run δ .written (code name ops) (n,.unit) = _
    rw [ih, layer, layer, List.flatMap_cons]
    apply congrArg (· ++ _)
    cases op with
    | current | increment => rfl
    | earlier =>
      simp only [body, number, eval_branch, eval_binary, eval_const, eval_unary,
        eval_get, eval_empty, link, lists, Valuation.cons, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, decide_eq_true_eq, invoke]

theorem arrange (order : Order) (name : String) (ops : List Offer) :
    order.arrange (code name ops) = code name (order.arrange ops) := by
  cases order <;> simp [Order.arrange, code]

theorem run_menu (source : Source) (name : String) (ops : List Offer)
    (read : source (.unary name) = code name ops) (order : Order) (cut : Methods List)
    (n depth : Nat) (enough : n < depth) :
    invoke (unfoldCalls source order cut depth) (.unary name) n =
      menu (order.arrange ops) n := by
  induction n using Nat.strong_induction_on generalizing depth with
  | ind n ih =>
    cases depth with
    | zero => omega
    | succ depth =>
      change run (unfoldCalls source order cut depth) order (source (.unary name)) ((n : Int),.unit) = _
      rw [read]
      change run (unfoldCalls source order cut depth) .written (order.arrange (code name ops)) ((n : Int),.unit) = _
      rw [arrange, run_layer]
      match n with
      | 0 => simp [menu]
      | 1 => simp [menu]
      | k+2 =>
        rw [menu, ite_eq_left (by omega), show ((k+2 : Nat) : Int)-1 = (k+1 : Nat) by omega]
        exact congrArg _ (ih (k+1) (by omega) depth (by omega))

theorem newest_reverse (ops : List Offer) (n : Nat) :
    menu ops.reverse n = (menu ops n).reverse := by
  have rev (n : Int) (prior : List Int) :
      layer ops.reverse n prior.reverse = (layer ops n prior).reverse := by
    simp only [layer, List.reverse_flatMap]
    apply List.flatMap_congr
    intro op _
    cases op <;> simp
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact rev 0 []
    | 1 => exact rev 1 []
    | k+2 => rw [menu, menu, ih (k+1) (by omega), rev]

end Offer

end Mettapedia.Languages.MeTTa.Relay.ScopedSearch
