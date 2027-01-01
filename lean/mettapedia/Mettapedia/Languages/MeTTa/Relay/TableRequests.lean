module

public import Mettapedia.Languages.MeTTa.Relay.PartialInterpretation
public import Mettapedia.Languages.MeTTa.Relay.ClauseArticle
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# Table lookup as a dependent request

A question is a constant, an application of an operation at a tuple of
domain elements, or a predicate at such a tuple. The first two receive
a domain element and the last receives a truth value. To ask for an
outer application we first have to know its arguments. A partial lookup
keeps the continuation at the first missing cell.

The operational evaluator below constructs a request program for each
literal. We compare it with the independent Tarskian semantics of
universal clauses with equality and unrestricted function symbols.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.TableRequests

open Mettapedia.Logic.LP ClauseModels
open Handler AllResults RetainedAnswers PartialInterpretation

abbrev Signature := LPSignature.{0,0,0,0}
variable {σ : Signature} {n : ℕ}

abbrev Cell (σ : Signature) (n : ℕ) :=
  σ.constants ⊕ ((Σ f, Fin (σ.functionArity f) → Fin n) ⊕
                 (Σ p, Fin (σ.relationArity p) → Fin n))

abbrev Reply : Cell σ n → Type
  | .inl _ => Fin n
  | .inr (.inl _) => Fin n
  | .inr (.inr _) => Bool

abbrev Total (σ : Signature) (n : ℕ) := World (@Reply σ n)
abbrev Partial (σ : Signature) (n : ℕ) := Known (@Reply σ n)
abbrev Request (σ : Signature) (n : ℕ) := Program (Cell σ n) Reply

def table : Total σ n ≃ Tables σ n where
  toFun w := ⟨fun c => w (.inl c), fun f v => w (.inr (.inl ⟨f,v⟩)),
    fun p v => w (.inr (.inr ⟨p,v⟩))⟩
  invFun t := fun
    | .inl c => t.constant c
    | .inr (.inl ⟨f,v⟩) => t.func f v
    | .inr (.inr ⟨p,v⟩) => t.pred p v
  left_inv := by
    intro w
    funext c
    rcases c with k | (⟨f,v⟩ | ⟨p,v⟩) <;> rfl
  right_inv _ := rfl

section Single
variable {Q A B : Type} {R : Q → Type} {w : Known R}
  {p : Program Q R A} {k : A → Program Q R B} {x : A} {y : B}

def Returns (w : Known R) (p : Program Q R A) (a : A) : Prop :=
  run w p = {.answer a}

def Blocked (w : Known R) (p : Program Q R A) : Prop :=
  ∃ q h, w q = none ∧ run w p = {.wait q h}

def Probe (p : Program Q R A) : Prop :=
  ∀ w, (∃ a, Returns w p a) ∨ Blocked w p

theorem Returns.bind (a : Returns w p x) (b : Returns w (k x) y) :
    Returns w (continueWith k p) y := by
  unfold Returns at *
  rw [run_continue, a, Multiset.singleton_bind, RetainedAnswers.sequence, b]

theorem Returns.refine {v : Known R} (a : Returns w p x) (more : Refines w v) :
    Returns v p x := by
  unfold Returns at *
  rw [← resume p (more.preserves p), a, Multiset.singleton_bind, wake]

theorem Returns.unique (a : Returns w p x) {z : A} (b : Returns w p z) : x = z := by
  simpa using a.symm.trans b

theorem Probe.bind (a : Probe p) (b : ∀ x, Probe (k x)) : Probe (continueWith k p) := by
  intro u
  rcases a u with ⟨x,h⟩ | ⟨q,f,miss,wait⟩
  · rcases b x u with ⟨y,e⟩ | ⟨q,f,miss,wait⟩
    · exact .inl ⟨y,h.bind (k := k) e⟩
    · right
      refine ⟨q,f,miss,?_⟩
      rw [run_continue, h, Multiset.singleton_bind, RetainedAnswers.sequence, wait]
  · right
    refine ⟨q,fun r => continueWith k (f r),miss,?_⟩
    rw [run_continue, wait, Multiset.singleton_bind, RetainedAnswers.sequence]

theorem ret_probe (a : A) : Probe (Program.ret (Q := Q) (R := R) a) :=
  fun _ => .inl ⟨a,rfl⟩

theorem cell_probe (q : Q) : Probe (Program.ask (R := R) q .ret) := by
  intro u
  cases h : u q with
  | none => exact .inr ⟨q,.ret,h,by rw [run,h]⟩
  | some a => exact .inl ⟨a,by simp [Returns,run,h]⟩

end Single

def gather : (k : ℕ) → (Fin k → Request σ n (Fin n)) → Request σ n (Fin k → Fin n)
  | 0, _ => .ret Fin.elim0
  | k+1, parts => continueWith (fun x =>
      continueWith (fun xs => .ret (Fin.cons x xs))
        (gather k (fun i => parts i.succ))) (parts 0)

def term (ρ : σ.vars → Fin n) : Term σ → Request σ n (Fin n)
  | .var x => .ret (ρ x)
  | .const c => .ask (.inl c) .ret
  | .app f args => continueWith (fun xs => .ask (.inr (.inl ⟨f,xs⟩)) .ret)
      (gather _ (fun i => term ρ (args i)))

def test (ρ : σ.vars → Fin n) : Test σ → Request σ n Bool
  | .inl atom => continueWith (fun xs => .ask (.inr (.inr ⟨atom.symbol,xs⟩)) .ret)
      (gather _ (fun i => term ρ (atom.args i)))
  | .inr (s,t) => continueWith (fun x =>
      continueWith (fun y => .ret (x == y)) (term ρ t)) (term ρ s)

def literal (ρ : σ.vars → Fin n) : Lit (Test σ) → Request σ n Bool
  | .pos p => test ρ p
  | .neg p => continueWith (fun b => .ret (!b)) (test ρ p)

theorem gather_probe (k : ℕ) (ps : Fin k → Request σ n (Fin n)) (all : ∀ i, Probe (ps i)) :
    Probe (gather k ps) := by
  induction k with
  | zero => exact ret_probe _
  | succ k ih => exact (all 0).bind fun _ => (ih _ (fun i => all i.succ)).bind fun _ => ret_probe _

theorem term_probe (ρ : σ.vars → Fin n) (t : Term σ) : Probe (term ρ t) := by
  induction t with
  | var => exact ret_probe _
  | const => exact cell_probe _
  | app f args ih => exact (gather_probe _ _ ih).bind fun _ => cell_probe _

theorem test_probe (ρ : σ.vars → Fin n) (p : Test σ) : Probe (test ρ p) := by
  rcases p with a | ⟨s,t⟩
  · exact (gather_probe _ _ (fun i => term_probe ρ (a.args i))).bind fun _ => cell_probe _
  · exact (term_probe ρ s).bind fun _ => (term_probe ρ t).bind fun _ => ret_probe _

theorem literal_probe (ρ : σ.vars → Fin n) (l : Lit (Test σ)) : Probe (literal ρ l) := by
  cases l with
  | pos => exact test_probe _ _
  | neg => exact (test_probe _ _).bind fun _ => ret_probe _


theorem gather_returns (w : Partial σ n) (k : ℕ) (ps : Fin k → Request σ n (Fin n))
    (xs : Fin k → Fin n) (all : ∀ i, Returns w (ps i) (xs i)) :
    Returns w (gather k ps) xs := by
  induction k with
  | zero =>
    have eq : xs = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [eq]
    rfl
  | succ k ih =>
    rw [gather]
    apply (all 0).bind
    apply (ih (fun i => ps i.succ) (fun i => xs i.succ) (fun i => all i.succ)).bind
    have eq : Fin.cons (α := fun _ => Fin n) (xs 0) (fun i => xs i.succ) = xs := by
      funext i
      cases i using Fin.cases <;> simp
    rw [eq]
    rfl

variable (u : Total σ n) (ρ : σ.vars → Fin n)

def full (u : Total σ n) : Partial σ n := fun i => some (u i)

theorem term_correct (t : Term σ) :
    Returns (full u) (term ρ t) (lookup (table u) ρ t) := by
  induction t with
  | var | const => rfl
  | app f args ih =>
    rw [term]
    apply (gather_returns _ _ _ _ ih).bind
    rfl

theorem test_correct (p : Test σ) :
    Returns (full u) (test ρ p) (evaluate (table u) ρ p) := by
  rcases p with a | ⟨s,t⟩
  · rw [test]
    apply (gather_returns _ _ _ _ (fun i => term_correct u ρ (a.args i))).bind
    rfl
  · rw [test]
    apply (term_correct u ρ s).bind
    apply (term_correct u ρ t).bind
    rfl

theorem literal_correct (l : Lit (Test σ)) :
    Returns (full u) (literal ρ l) (accepts (table u) ρ l) := by
  cases l with
  | pos p => exact test_correct _ _ p
  | neg p =>
    rw [literal]
    apply (test_correct u ρ p).bind
    rfl

/-- Solved literals have a uniform truth value throughout the region,
even when some of the table cells are still completely free. -/
theorem at_extension {w : Partial σ n} {l : Lit (Test σ)} {b : Bool}
    (fixes : Extends w u) (got : Returns w (literal ρ l) b) :
    b = true ↔ @TrueAt σ (Fin n) (table u).structureOf ρ l := by
  have more : Refines w (full u) := fun i v eq => congrArg some (fixes i v eq)
  rw [(got.refine more).unique (literal_correct u ρ l)]
  exact accepts_iff _ _ _

/-- A stopped request can be continued without repeating earlier
lookups. A change to an unvisited entry needs no agreement. -/
theorem wake_literal {w : Partial σ n} (l : Lit (Test σ))
    (ok : Preserves w (full u) (literal ρ l)) :
    (run w (literal ρ l)).bind (wake (full u)) = {.answer (accepts (table u) ρ l)} := by
  rw [resume _ ok]
  exact literal_correct _ _ _

end Mettapedia.Languages.MeTTa.Relay.TableRequests
