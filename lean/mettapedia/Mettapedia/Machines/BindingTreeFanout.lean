module

public import Mettapedia.Machines.BindingTreeEntry

/-!
# Shared lambdas interleaved with application

The body combines all its variables. Each surrounding layer applies a
constant to a typed lambda, optionally using that same lambda as its
second argument too. The recursive call below the binder is shared.

The count charges one visit per variable, application and lambda.
The type and both constants are static. Every eager close revisits
its body, counting a shared child once per pass. The model excludes
lookup time, allocation policy, type checking and proof production.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Abstraction.Interleaved

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

inductive Op
  | app | lam | ty | mix | wrap

abbrev E := Syntax Op Nat

def constant (op : Op) : E := .node (.inl op) .nil

def app (f a : E) : E := .node (.inl .app) (.cons 0 f (.cons 0 a .nil))
def lam (b : E) : E := .node (.inl .lam) (.cons 0 (constant .ty) (.cons 1 b .nil))

def combine (x y : E) := app (app (constant .mix) x) y

def fan (shared : Bool) (body : E) : E :=
  let f := lam body
  let one := app (constant .wrap) f
  if shared then app one f else one

theorem close_app (xs : List Nat) (d : Nat) (f a : E) :
    close xs d (app f a) = app (close xs d f) (close xs d a) := rfl

theorem close_combine (xs : List Nat) (d : Nat) (x y : E) :
    close xs d (combine x y) = combine (close xs d x) (close xs d y) := rfl

theorem close_fan (xs : List Nat) (d : Nat) (shared : Bool) (b : E) :
    close xs d (fan shared b) = fan shared (close xs (d+1) b) := by
  cases shared <;> rfl

def cost (shared : Bool) := if shared then 3 else 2

/-- Count a shared lambda once. In particular both references in
the binary wrapper arise from a single subderivation. -/
inductive Weight : E → Nat → Prop
  | localName (x : Nat) : Weight (free x) 1
  | index (i : Nat) : Weight (.idx i) 1
  | mix {x y : E} {n m : Nat} :
      Weight x n → Weight y m → Weight (combine x y) (n+m+2)
  | wrap (shared : Bool) {b : E} {n : Nat} :
      Weight b n → Weight (fan shared b) (n + cost shared)

theorem Weight.close {e : E} {n : Nat} (h : Weight e n) (xs : List Nat) (d : Nat) :
    Weight (Abstraction.close xs d e) n := by
  induction h generalizing d with
  | localName k =>
    rw [free,Abstraction.close,resolve]
    cases find k xs
    · exact .localName _
    · exact .index _
  | index => exact .index _
  | mix _ _ ih jh => rw [close_combine]; exact .mix (ih d) (jh d)
  | wrap shared _ ih => rw [close_fan]; exact .wrap shared (ih (d+1))

structure Image where
  value : E
  width : Nat
  visits : Nat

def Image.join (a b : Image) : Image :=
  ⟨combine a.value b.value,a.width + b.width + 2,a.visits + b.visits + 2⟩

def Image.layer (shared : Bool) (b : Image) : Image :=
  ⟨fan shared b.value,b.width + cost shared,b.visits + cost shared⟩

def Image.abstract (x : Nat) (b : Image) : Image :=
  ⟨close [x] 0 b.value,b.width,b.visits+b.width⟩

structure Algebra (A : Type) where
  name : Nat → A
  join : A → A → A
  wrap : Bool → Nat → A → A

def eager : Algebra Image where
  name x := ⟨free x,1,1⟩
  join := Image.join
  wrap shared x b := Image.layer shared (b.abstract x)

abbrev Suspended := Frame Nat → Image

def delayed : Algebra Suspended where
  name x F := ⟨Builder.named x F,1,1⟩
  join a b F := (a F).join (b F)
  wrap shared x b F := Image.layer shared (b (F.push x))

variable {A : Type}

/-- The right endpoint is inclusive. -/
def chain (ops : Algebra A) : Nat → A
  | 0 => ops.name 0
  | n+1 => ops.join (chain ops n) (ops.name (n+1))

def layers (ops : Algebra A) (shared : Bool) (keys : List Nat) (e : A) :=
  keys.foldr (ops.wrap shared) e

def program (ops : Algebra A) (shared : Bool) (n : Nat) :=
  layers ops shared (List.range (n+1)) (chain ops n)

structure Corresponds (p : Suspended) (e : Image) : Prop where
  weight : Weight e.value e.width
  realize : Builder.Realizes (fun F => (p F).value) e.value
  count : ∀ F, (p F).visits = e.width

theorem name_ok (x : Nat) : Corresponds (delayed.name x) (eager.name x) :=
  ⟨.localName x,Builder.named_ok x,fun _ => rfl⟩

theorem join_ok {p q : Suspended} {x y : Image}
    (a : Corresponds p x) (b : Corresponds q y) :
    Corresponds (delayed.join p q) (eager.join x y) := by
  refine ⟨.mix a.weight b.weight,?_,?_⟩
  · intro F xs rep
    change combine (p F).value (q F).value = close xs 0 (combine x.value y.value)
    exact congrArg₂ combine (a.realize rep) (b.realize rep)
  · intro F
    change (p F).visits + (q F).visits + 2 = x.width + y.width + 2
    rw [a.count,b.count]

theorem wrap_ok {p : Suspended} {b : Image} (shared : Bool) (x : Nat)
    (a : Corresponds p b) :
    Corresponds (delayed.wrap shared x p) (eager.wrap shared x b) := by
  refine ⟨.wrap shared (a.weight.close [x] 0),?_,?_⟩
  · intro F xs rep
    change fan shared (p (F.push x)).value = close xs 0 (fan shared (close [x] 0 b.value))
    have same : (p (F.push x)).value = close (x::xs) 0 b.value := a.realize (rep.push x)
    rw [close_fan,same]
    exact congrArg (fan shared) (fuse [x] xs 0 b.value)
  · intro F
    change (p (F.push x)).visits + cost shared = b.width + cost shared
    rw [a.count]

theorem chain_ok (n : Nat) : Corresponds (chain delayed n) (chain eager n) := by
  induction n with
  | zero => exact name_ok 0
  | succ n ih => exact join_ok ih (name_ok _)

theorem program_ok (shared : Bool) (n : Nat) :
    Corresponds (program delayed shared n) (program eager shared n) := by
  unfold program
  induction List.range (n+1) with
  | nil => exact chain_ok n
  | cons key more ih => exact wrap_ok shared key ih

theorem mentions_chain (k n : Nat) :
    mentions k (chain eager n).value = true ↔ k ≤ n := by
  induction n with
  | zero => simp [chain,eager,free,mentions]
  | succ n ih =>
    change mentions k (combine (chain eager n).value (free (n+1))) = true ↔ _
    simp [combine,app,constant,mentions,mentionsFields,free,ih]
    omega

theorem chain_size (n : Nat) :
    (chain eager n).width = 3*n + 1 ∧ (chain eager n).visits = 3*n + 1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [chain]
    change (chain eager n).width + 1 + 2 = _ ∧ (chain eager n).visits + 1 + 2 = _
    omega

theorem layers_size (shared : Bool) (keys : List Nat) (e : Image) :
    let b := layers eager shared keys e
    b.width = e.width + keys.length * cost shared ∧
    2*b.visits = 2*e.visits + 2*keys.length*e.width + cost shared * keys.length*(keys.length+1) := by
  induction keys with
  | nil => simp [layers]
  | cons x keys ih =>
    dsimp only at ih ⊢
    change (layers eager shared keys e).width + cost shared = _ ∧
      2*((layers eager shared keys e).visits + (layers eager shared keys e).width + cost shared) = _
    rw [List.length_cons,ih.1,mul_add,mul_add,ih.2]
    constructor <;> ring

/-- At each depth both builders return exactly the same tree. The
first formula counts one emission of the final shared image. The
second includes the earlier passes over every intermediate body. -/
theorem counts (shared : Bool) (n : Nat) :
    let late := program delayed shared n .empty
    let early := program eager shared n
    late.value = early.value ∧
    late.visits = 3*n+1 + (n+1)*cost shared ∧
    2*early.visits = 2*(3*n+1) + 2*(n+1)*(3*n+1) + cost shared*(n+1)*(n+2) := by
  have ok := program_ok shared n
  have size := layers_size shared (List.range (n+1)) (chain eager n)
  dsimp only at size ⊢
  rw [List.length_range,(chain_size n).1,(chain_size n).2] at size
  exact ⟨ok.realize.read,(ok.count .empty).trans size.1,size.2⟩

theorem shared_four_thousand :
    (program delayed true 3999 .empty).visits = 23998 ∧
    (program eager true 3999).visits = 72009998 := by
  have facts := (counts true 3999).2
  rw [show cost true = 3 by rfl] at facts
  omega

end Mettapedia.Machines.Delayed.BindingTrees.Abstraction.Interleaved

