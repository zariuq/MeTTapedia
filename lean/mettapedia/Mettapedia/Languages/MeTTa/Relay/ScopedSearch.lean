module

public import Mettapedia.OSLF.Syntax.BindingTypeModel
public import Mettapedia.Languages.MeTTa.Relay.RequestPaths

/-!
# Scoped expressions in an ordered search

A vocabulary supplies the ordinary names at their argument and result
sorts. Empty answers, conditional selection and binding one occurrence are
part of the source grammar. The body of a let lives under a native binder.
A chain enters that very binder with the operands in the opposite order.

We can execute a source expression directly over ordered lists, or first
construct a request program which can stop at an unanswered guard.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ScopedSearch

open Mettapedia.OSLF.Binding
open TypeModel
open Handler RequestPaths

structure Vocabulary where
  Srt : Type
  flag : Srt
  Head : List Srt → Srt → Type

variable {L : Vocabulary}

inductive Form (L : Vocabulary) (s : L.Srt) where
  | call {xs} (name : L.Head xs s)
  | empty
  | branch
  | localValue (a : L.Srt)

def fields {I : Type} : List I → List (List I × I)
  | [] => []
  | i :: is => ([], i) :: fields is

abbrev syntaxOf (L : Vocabulary) : Signature where
  Srt := L.Srt
  Op := Form L
  arity := fun {s} op => match op with
    | .call (xs := xs) _ => fields xs
    | .empty => []
    | .branch => [([], L.flag), ([], s), ([], s)]
    | .localValue a => [([], a), ([a], s)]

abbrev Expr (L : Vocabulary) := Term (syntaxOf L)
abbrev Operands (L : Vocabulary) (xs : List L.Srt) := Args (syntaxOf L) (fields xs)

variable {Γ Δ : List L.Srt} {s a : L.Srt} {xs : List L.Srt}

def call (name : L.Head xs s) (args : Operands L xs Γ) : Expr L Γ s :=
  .op (.call name) args

def empty : Expr L Γ s := .op .empty .nil

def branch (condition : Expr L Γ L.flag) (yes no : Expr L Γ s) : Expr L Γ s :=
  .op .branch (.cons condition (.cons yes (.cons no .nil)))

def letE (producer : Expr L Γ a) (body : Expr L (a :: Γ) s) : Expr L Γ s :=
  .op (.localValue a) (.cons producer (.cons body .nil))

theorem substitute_let (σ : Sub (syntaxOf L) Γ Δ) (producer : Expr L Γ a)
    (body : Expr L (a :: Γ) s) :
    bind σ (letE producer body) =
      letE (bind σ producer) (bind (liftSub σ [a]) body) := by
  simp only [letE, OSLF.Binding.bind, bindArgs]
  rfl

/-- Only ordinary calls can introduce new requests. A conditional does
not bind the values of the branch it did not select. -/
structure Effects (F : Type → Type) where
  ret : {A : Type} → A → F A
  fail : {A : Type} → F A
  feed : {A B : Type} → F A → (A → F B) → F B

def lists : Effects List where
  ret x := [x]
  fail := []
  feed xs f := xs.flatMap f

def requests {Q : Type} (R : Q → Type) : Effects (Program Q R) where
  ret := .ret
  fail := .fail
  feed p f := continueWith f p

def Values {I : Type} (D : I → Type) : List I → Type
  | [] => PUnit
  | i :: is => D i × Values D is

structure Meaning (L : Vocabulary) where
  value : L.Srt → Type
  truth : value L.flag → Bool

variable {F G : Type → Type} {D : Meaning L}

abbrev Calls (D : Meaning L) (F : Type → Type) :=
  ∀ {xs s}, L.Head xs s → Values D.value xs → F (D.value s)

/-- Sequence the arguments once, in source order. -/
def enter (E : Effects F) {I : Type} {V : I → Type} {A : Type} :
    (xs : List I) → ArgumentValues (fun s => F (V s)) (fields xs) →
      (Values V xs → F A) → F A
  | [], _, k => k .unit
  | _ :: xs, vs, k => E.feed (vs.1 .nil) fun x =>
    enter E xs vs.2 fun tail => k (x, tail)

def reading (D : Meaning L) (E : Effects F) (δ : Calls D F) : TypeModel (syntaxOf L) where
  value s := F (D.value s)
  operation := fun {_s} op vs => match op with
    | .call (xs := xs) name => enter E xs vs (δ name)
    | .empty => E.fail
    | .branch => E.feed (vs.1 .nil) fun b =>
      if D.truth b then vs.2.1 .nil else vs.2.2.1 .nil
    | .localValue _ => E.feed (vs.1 .nil) fun x =>
      vs.2.1 (.cons (E.ret x) .nil)

abbrev Env (D : Meaning L) (F : Type → Type) := Valuation (fun s => F (D.value s))

def eval (E : Effects F) (δ : Calls D F) (e : Expr L Γ s) (ρ : Env D F Γ) :
    F (D.value s) := (reading D E δ).eval e ρ

theorem eval_let (E : Effects F) (δ : Calls D F) (ρ : Env D F Γ)
    (producer : Expr L Γ a) (body : Expr L (a :: Γ) s) :
    eval E δ (letE producer body) ρ = E.feed (eval E δ producer ρ)
      (fun x => eval E δ body (.cons (E.ret x) ρ)) := rfl

/-- An observation on computations, with the three laws needed by
the source forms. No commutation of adjacent effects is assumed. -/
structure Observation (E : Effects F) (H : Effects G) where
  read : {A : Type} → F A → G A
  value : ∀ {A : Type} (x : A), read (E.ret x) = H.ret x
  failed : ∀ {A : Type}, read (E.fail (A := A)) = H.fail
  feed : ∀ {A B : Type} (x : F A) (f : A → F B),
    read (E.feed x f) = H.feed (read x) (fun y => read (f y))

namespace Observation

variable {E : Effects F} {H : Effects G} (h : Observation E H)

def view {I : Type} {V : I → Type} {bs : List I} (ρ : Valuation (fun i => F (V i)) bs) :
    Valuation (fun i => G (V i)) bs := fun i v => h.read (ρ i v)

theorem view_nil {I : Type} {V : I → Type} :
    h.view (V := V) .nil = .nil := by funext i v; cases v

theorem view_cons {I : Type} {V : I → Type} {bs : List I} {i : I} (x : F (V i))
    (ρ : Valuation (fun j => F (V j)) bs) :
    h.view (V := V) (.cons x ρ) = .cons (h.read x) (h.view (V := V) ρ) := by
  funext _ v
  cases v <;> rfl

theorem view_append {I : Type} {V : I → Type} {γ : List I}
    (ρ : Valuation (fun i => F (V i)) γ) :
    ∀ {bs : List I} (β : Valuation (fun i => F (V i)) bs),
      h.view (V := V) (β.append ρ) =
        (h.view (V := V) β).append (h.view (V := V) ρ)
  | [], _ => rfl
  | _ :: _, β => by
    rw [Valuation.append, Valuation.append, h.view_cons, view_append]
    rfl

/-- Two fields agree at the matching values for every bound variable. -/
def Aligned {I : Type} (V : I → Type) : (ks : List (List I × I)) →
    ArgumentValues (fun i => F (V i)) ks → ArgumentValues (fun i => G (V i)) ks → Prop
  | [], l, r => l = r
  | (_,_) :: ks, l, r =>
    (∀ β, h.read (l.1 β) = r.1 (h.view (V := V) β)) ∧ Aligned V ks l.2 r.2

theorem enter_eq {I : Type} {V : I → Type} {A : Type} :
    ∀ (is : List I) (l : ArgumentValues (fun i => F (V i)) (fields is))
      (r : ArgumentValues (fun i => G (V i)) (fields is)),
      h.Aligned V (fields is) l r → ∀ (k : Values V is → F A),
        h.read (enter E is l k) = enter H is r (fun x => h.read (k x))
  | [], _, _, _, _ => rfl
  | i :: is, l, r, ok, k => by
    have first := ok.1 .nil
    rw [h.view_nil] at first
    rw [enter, enter, h.feed, first]
    apply congrArg
    funext x
    exact enter_eq is l.2 r.2 ok.2 (fun ys => k (x, ys))

variable {δ : Calls D F} {ε : Calls D G}

/-- A requirement only on the linked names of the vocabulary. -/
def Implements (δ : Calls D F) (ε : Calls D G) : Prop :=
  ∀ {xs s} (name : L.Head xs s) (args : Values D.value xs),
    h.read (δ name args) = ε name args

theorem operation (links : h.Implements δ ε) (op : Form L s)
    (l : ArgumentValues (fun i => F (D.value i)) ((syntaxOf L).arity op))
    (r : ArgumentValues (fun i => G (D.value i)) ((syntaxOf L).arity op))
    (ok : h.Aligned D.value _ l r) :
    h.read ((reading D E δ).operation op l) = (reading D H ε).operation op r := by
  cases op with
  | call name =>
    exact (h.enter_eq _ l r ok (δ name)).trans
      (congrArg (enter H _ r) (funext (links name)))
  | empty => exact h.failed
  | branch =>
    have test := ok.1 .nil
    have yes := ok.2.1 .nil
    have no := ok.2.2.1 .nil
    rw [h.view_nil] at test yes no
    simp only [reading, h.feed]
    refine congrArg₂ H.feed test ?_
    funext b
    split <;> assumption
  | localValue a =>
    have prod := ok.1 .nil
    rw [h.view_nil] at prod
    simp only [reading, h.feed]
    refine congrArg₂ H.feed prod ?_
    funext x
    have body := ok.2.1 (.cons (E.ret x) .nil)
    rwa [h.view_cons, h.value, h.view_nil] at body

mutual
/-- Commutation for every expression, including a let whose producer
has repeated values and whose continuation contains new requests. -/
theorem evaluation (links : h.Implements δ ε) :
    ∀ {Γ : List L.Srt} {s : L.Srt} (t : Expr L Γ s) (ρ : Env D F Γ),
      h.read (eval E δ t ρ) = eval H ε t (h.view (V := D.value) ρ)
  | _, _, .var _, _ => rfl
  | _, _, .op op as, ρ =>
    h.operation links op _ _ (arguments links as ρ)

theorem arguments (links : h.Implements δ ε) :
    ∀ {Γ : List L.Srt} {ks} (as : Args (syntaxOf L) ks Γ) (ρ : Env D F Γ),
      h.Aligned D.value ks ((reading D E δ).evalArgs as ρ)
        ((reading D H ε).evalArgs as (h.view (V := D.value) ρ))
  | _, _, .nil, _ => rfl
  | _, _, .cons t ts, ρ => by
    refine ⟨?_, arguments links ts ρ⟩
    intro β
    have step := evaluation links t (β.append ρ)
    rw [h.view_append] at step
    exact step
end

end Observation

variable {Q A B : Type} {R : Q → Type}

/-- Read every offered reply in order. Separate positions carrying
the same reply still contribute separate subcomputations. -/
def execute (m : Menu R) : Program Q R A → List A
  | .ret x => [x]
  | .fail => []
  | .choose p q => execute m p ++ execute m q
  | .ask q k => (m q).flatMap (fun x => execute m (k x))

theorem execute_table (m : Menu R) (p : Program Q R A) :
    execute m p = (table m p).map Prod.snd := by
  induction p with
  | ret | fail => rfl
  | choose p q ip iq => simp only [execute, table, List.map_append, ip, iq]
  | ask q k ih =>
    simp only [execute, table, List.map_flatMap, List.map_map, Function.comp_def, record, ih]

theorem execute_feed (m : Menu R) (p : Program Q R A) (f : A → Program Q R B) :
    execute m (continueWith f p) = (execute m p).flatMap (fun x => execute m (f x)) := by
  induction p with
  | ret | fail => simp [continueWith, execute]
  | choose p q ip iq => simp [continueWith, execute, ip, iq]
  | ask q k ih => simp [continueWith, execute, ih, List.flatMap_assoc]

def deliver (m : Menu R) : Observation (requests R) lists where
  read := execute m
  value _ := rfl
  failed := rfl
  feed := execute_feed m

/-- The order on the program is an observation parameter. It changes
which occurrences are offered first and never merges equal clauses. -/
inductive Order where
  | written
  | newest
  deriving DecidableEq

def Order.arrange (order : Order) (xs : List A) : List A :=
  match order with
  | .written => xs
  | .newest => xs.reverse

/-- A clause has one context shared between its pattern and its body.
The binder of a let in the body extends only that body position. -/
structure Clause (L : Vocabulary) (Pat : List L.Srt → Type) (s : L.Srt) where
  ctx : List L.Srt
  pattern : Pat ctx
  body : Expr L ctx s

variable {Pat : List L.Srt → Type}

/-- A pattern may supply several environments. No non-matching
clause is evaluated. This stage preserves the original nesting. -/
def instances (E : Effects F) (δ : Calls D F)
    (select : ∀ {Γ}, Pat Γ → A → List (Valuation D.value Γ))
    (order : Order) (code : List (Clause L Pat s)) (input : A) : List (F (D.value s)) :=
  (order.arrange code).flatMap fun c =>
    (select c.pattern input).map fun ρ => eval E δ c.body (fun i v => E.ret (ρ i v))

theorem instances_eq {E : Effects F} {H : Effects G} (h : Observation E H)
    {δ : Calls D F} {ε : Calls D G} (links : h.Implements δ ε)
    (select : ∀ {Γ}, Pat Γ → A → List (Valuation D.value Γ))
    (order : Order) (code : List (Clause L Pat s)) (input : A) :
    (instances E δ select order code input).map h.read = instances H ε select order code input := by
  simp only [instances, List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro c _
  apply List.map_congr_left
  intro ρ _
  rw [h.evaluation links]
  apply congrArg
  funext i v
  exact h.value (ρ i v)

/-- All returned positions, including repeated ones, in the direct
reading coincide with the projection of all request histories. -/
theorem ordered {δ : Calls D (Program Q R)} {ε : Calls D List} (m : Menu R)
    (links : (deliver m).Implements δ ε)
    (select : ∀ {Γ}, Pat Γ → A → List (Valuation D.value Γ))
    (order : Order) (code : List (Clause L Pat s)) (input : A) :
    ((instances (requests R) δ select order code input).flatMap (table m)).map Prod.snd =
      (instances lists ε select order code input).flatten := by
  rw [← instances_eq (deliver m) links, List.map_flatMap, ← List.flatMap_def]
  apply List.flatMap_congr
  intro p _
  exact (execute_table m p).symm

end Mettapedia.Languages.MeTTa.Relay.ScopedSearch
