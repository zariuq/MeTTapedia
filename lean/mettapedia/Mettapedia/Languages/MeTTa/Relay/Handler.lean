module

public import Mettapedia.GSLT.Dynamics.ResumptionAlgebra
public import Mathlib.Data.Multiset.Bind

/-!
# Request-indexed computations in Relay

The four constructors in the authored effects library have two readings:
as a strictly positive family of programs and as a free resumption of a
signature with three operations. A computation need not be a value of
its result type. Only a reply in the fibre of the actual request can be
substituted into a request continuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Handler

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra

inductive Program (Q : Type) (R : Q → Type) (A : Type) where
  | ret : A → Program Q R A
  | fail : Program Q R A
  | choose : Program Q R A → Program Q R A → Program Q R A
  | ask : (q : Q) → (R q → Program Q R A) → Program Q R A

inductive Op (Q : Type) where
  | fail | choose | ask (q : Q)

variable {Q A B : Type} {R : Q → Type}

def ports (R : Q → Type) : Op Q → Type
  | .fail => Empty
  | .choose => Bool
  | .ask q => R q

abbrev Free (R : Q → Type) (A : Type) := Computation (Op Q) (ports R) A

def lower : Program Q R A → Free R A
  | .ret a => pure a
  | .fail => perform .fail Empty.elim
  | .choose p q => perform .choose fun (flag : Bool) => if flag then lower p else lower q
  | .ask q k => perform (.ask q) fun a => lower (k a)

def rebuildOp : (o : Op Q) → (ports R o → Program Q R A) → Program Q R A
  | .fail, _ => .fail
  | .choose, k => .choose (k true) (k false)
  | .ask q, k => .ask q k

def rebuild : Free R A → Program Q R A := fold .ret rebuildOp

@[simp] theorem rebuild_lower (p : Program Q R A) : rebuild (lower p) = p := by
  induction p with
  | ret | fail => rfl
  | choose p q ip iq =>
    change Program.choose (rebuild (lower p)) (rebuild (lower q)) = _
    rw [ip, iq]
  | ask q k ih =>
    exact congrArg (Program.ask q) (funext ih)

@[simp] theorem lower_rebuild (p : Free R A) : lower (rebuild p) = p := by
  induction p with
  | mk node k ih =>
    cases node with
    | inl a =>
      have h : k = PEmpty.elim := by funext x; exact x.elim
      subst k
      rfl
    | inr op =>
      cases op with
      | fail =>
        have h : k = Empty.elim := by funext x; exact Empty.elim x
        subst k
        rfl
      | choose =>
        change perform (Response := ports R) Op.choose (fun (b : Bool) =>
            if b then lower (rebuild (k true)) else lower (rebuild (k false))) =
          perform (Response := ports R) Op.choose k
        apply congrArg (perform (Response := ports R) (Answer := A) Op.choose)
        funext b
        change Bool at b
        cases b
        · exact ih false
        · exact ih true
      | ask q => exact congrArg (perform (Response := ports R) (Answer := A) (Op.ask q)) (funext ih)

def representation (R : Q → Type) (A : Type) : Program Q R A ≃ Free R A :=
  ⟨lower, rebuild, rebuild_lower, lower_rebuild⟩

def continueWith (h : A → Program Q R B) : Program Q R A → Program Q R B
  | .ret x => h x
  | .fail => .fail
  | .choose p q => .choose (continueWith h p) (continueWith h q)
  | .ask q k => .ask q fun r => continueWith h (k r)

theorem lower_bind (h : A → Program Q R B) (p : Program Q R A) :
    lower (continueWith h p) = bind (lower p) (fun x => lower (h x)) := by
  induction p with
  | ret => rfl
  | fail =>
    apply congrArg (perform (Response := ports R) (Answer := B) Op.fail)
    funext x
    exact Empty.elim x
  | choose p q ip iq =>
    apply congrArg (perform (Response := ports R) (Answer := B) Op.choose)
    funext b
    change Bool at b
    cases b
    · exact iq
    · exact ip
  | ask q k ih =>
    exact congrArg (perform (Response := ports R) (Answer := B) (Op.ask q)) (funext ih)

inductive Verdict (A : Type) where
  | ok (a : A)
  | bad
  | waiting
  deriving DecidableEq

abbrev Server (R : Q → Type) := (q : Q) → Multiset (Verdict (R q))

def dispatch (k : A → Multiset (Verdict B)) : Verdict A → Multiset (Verdict B)
  | .ok a => k a
  | .bad => {.bad}
  | .waiting => {.waiting}

def observe (serve : Server R) : Program Q R A → Multiset (Verdict A)
  | .ret x => {.ok x}
  | .fail => 0
  | .choose p q => observe serve p + observe serve q
  | .ask q k => (serve q).bind (dispatch fun r => observe serve (k r))

/-- Unresolved and rejected replies pass through unchanged. Only a
successful answer runs the consumer, once per answer occurrence. -/
theorem observe_bind (serve : Server R) (h : A → Program Q R B) (p : Program Q R A) :
    observe serve (continueWith h p) =
      (observe serve p).bind (dispatch fun x => observe serve (h x)) := by
  induction p with
  | ret | fail => simp [continueWith, observe, dispatch]
  | choose p q ip iq => simp only [continueWith, observe, Multiset.add_bind, ip, iq]
  | ask q k ih =>
    simp only [continueWith, observe, Multiset.bind_assoc]
    apply Multiset.bind_congr
    intro verdict _
    cases verdict with
    | ok x => exact ih x
    | bad | waiting => simp [dispatch]

theorem probe (serve : Server R) (q : Q) :
    observe serve (.ask q .ret) = serve q := by
  have law : dispatch (fun x : R q => observe serve (.ret x)) = fun x => {x} := by
    funext a
    cases a <;> rfl
  change (serve q).bind (dispatch (fun x : R q => observe serve (.ret x))) = _
  rw [law]
  change ((serve q).bind fun x => {id x}) = serve q
  rw [Multiset.bind_singleton, Multiset.map_id]

/-- At the observer exposing all verdicts and proof occurrences, testing
one direct request per fibre suffices for *every* typed program. -/
theorem indistinguishable_iff (left right : Server R) :
    (∀ (X : Type) (p : Program Q R X), observe left p = observe right p) ↔
      ∀ q, left q = right q := by
  constructor
  · intro eq q
    rw [← probe left q, ← probe right q]
    exact eq (R q) (.ask q .ret)
  · intro eq
    rw [funext eq]
    exact fun _ _ => rfl

/-- The consumer can need fewer distinctions than a universal observer. -/
theorem one_consumer (serve : Server R) (p q : Program Q R A)
    (same : observe serve p = observe serve q) (h : A → Program Q R B) :
    observe serve (continueWith h p) = observe serve (continueWith h q) := by
  rw [observe_bind, observe_bind, same]

def Evidence (n : ℕ) := Fin (n + 1)

def earliest : Server Evidence := fun _ => {.ok ⟨0, Nat.succ_pos _⟩}
def latest : Server Evidence := fun n => {.ok ⟨n, Nat.lt_succ_self _⟩}

theorem distinct_evidence :
    let report : Program ℕ Evidence ℕ := .ask 1 fun _ => .ret 1
    let explain : Program ℕ Evidence (Evidence 1) := .ask 1 .ret
    observe earliest report = observe latest report ∧
    observe earliest explain ≠ observe latest explain := by
  dsimp only
  constructor
  · simp [observe, earliest, latest, dispatch]
  · rw [probe, probe]
    intro h
    have pairs := Multiset.singleton_inj.mp h
    have h' := Verdict.ok.inj pairs
    have e := congrArg (fun x : Evidence 1 => Fin.val x) h'
    exact Nat.zero_ne_one e

end Mettapedia.Languages.MeTTa.Relay.Handler
