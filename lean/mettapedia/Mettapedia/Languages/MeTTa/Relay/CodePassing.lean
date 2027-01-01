module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ClosedCode

/-!
# Naming code in the dependent calculus

Represent a local name returned to the next caller by an actual lambda
application. Its type can itself be staged or depend on earlier names.
A consumer can mention the program in its result type. Show that arbitrarily
many such calls can be inserted or removed before this use, retaining the
original result type. The argument need not be a literal.

This concerns conversion and substitution in ClosedCode. The effect of
running a live program belongs to the operational semantics.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.CodePassing

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ClosedCode TypedEquality

variable {H : Type} {n m : Nat}

private theorem under_vars (ρ : Ren n m) :
    Term.under (H := H) (fun i => .var (ρ i)) = fun i => .var (liftRen ρ i) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem plug_vars (t : Term H n) (ρ : Ren n m) :
    t.plug (fun i => .var (ρ i)) = t.reindex ρ := by
  induction t generalizing m <;> simp_all only [Term.plug, Term.reindex, under_vars]

private theorem under_left_inverse {ρ : Ren n m} {σ : Term.Env H m n}
    (left : ∀ i, σ (ρ i) = .var i) :
    ∀ i, Term.under σ (liftRen ρ i) = .var i := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change (σ (ρ i)).reindex wk = _
    rw [left]
    rfl

theorem plug_after_rename (t : Term H n) (ρ : Ren n m) (σ : Term.Env H m n)
    (left : ∀ i, σ (ρ i) = .var i) :
    (t.reindex ρ).plug σ = t := by
  induction t generalizing m <;>
    simp only [Term.plug, Term.reindex, left] <;>
    congr 1 <;> solve_by_elim [under_left_inverse]

theorem open_weaken (t x : Term H n) : (t.reindex wk).openWith x = t :=
  plug_after_rename _ _ _ (by intro i; rfl)

variable {R : Rules H} {Γ : Context H n} {A a : Term H n} {u w : H}

theorem use_name {b B : Term H (n+1)}
    (body : Proof R (.has (.snoc Γ A) b B)) (arg : Proof R (.has Γ a A)) :
    Proof R (.has Γ (b.openWith a) (B.openWith a)) := by
  apply Proof.plug body
  intro i
  cases i using Fin.cases with
  | zero =>
    change Proof R (.has Γ a ((A.reindex wk).openWith a))
    rwa [open_weaken]
  | succ i =>
    change Proof R (.has Γ (.var i) (((Γ.lookup i).reindex wk).openWith a))
    rw [open_weaken]
    exact .slot i

/-- Each layer names the previous result and returns the newest variable. -/
def pass : Nat → Term H n → Term H n
  | 0, t => t
  | k+1, t => .app (.lam (.var 0)) (pass k t)

theorem pass_eq (formed : Proof R (.has Γ A (.head u)))
    (univ : R.isUniverse u) (join : R.join u u w) (target : R.isUniverse w)
    (arg : Proof R (.has Γ a A)) (k : Nat) :
    Proof R (.has Γ (pass k a) A) ∧ Proof R (.eqAt Γ (pass k a) a A) := by
  have weakened : Proof R (.has (.snoc Γ A) (A.reindex wk) (.head u)) := by
    have facts : ∀ i, Proof R (.has (.snoc Γ A) (.var (wk i))
        ((Γ.lookup i).plug (fun j => .var (wk j)))) := by
      intro i
      rw [plug_vars]
      exact .slot (wk i)
    simpa only [Term.plug, plug_vars] using Proof.plug formed facts
  have pi := Proof.pi formed univ weakened univ join
  have slot : Proof R (.has (.snoc Γ A) (.var 0) (A.reindex wk)) := .slot 0
  induction k with
  | zero => exact ⟨arg, .reflexive arg⟩
  | succ k ih =>
    have app := Proof.app (.lam pi target slot) ih.1
    have step := Proof.beta pi target slot ih.1
    rw [open_weaken] at app step
    exact ⟨app, .trans step ih.2⟩

/-- A dependent consumer may inspect the code, use it repeatedly, or run it.
Its output checks at the type written for the original argument. -/
theorem pass_code {q : Term H n} {b B : Term H (n+1)} {v : H}
    (formed : Proof R (.has Γ A (.head u)))
    (univ : R.isUniverse u) (join : R.join u u w) (target : R.isUniverse w)
    (arg : Proof R (.has Γ q (.code A)))
    (family : Proof R (.has (.snoc Γ (.code A)) B (.head v))) (sort : R.isUniverse v)
    (body : Proof R (.has (.snoc Γ (.code A)) b B)) (k : Nat) :
    Proof R (.has Γ (b.openWith (pass k q)) (B.openWith q)) := by
  obtain ⟨typed, eq⟩ := pass_eq (.code formed univ) univ join target arg k
  exact .convert (use_name body typed) (.family family sort typed eq) sort

/-- Being passed through callers does not use up an opening. -/
theorem run_pass_literal {t T : Term H 0}
    (formed : Proof R (.has .nil T (.head u))) (univ : R.isUniverse u)
    (join : R.join u u w) (target : R.isUniverse w)
    (checked : Proof R (.has .nil t T)) (k : Nat) :
    Proof R (.eqAt .nil (.run (pass k (.literal t))) t T) := by
  have literal := Proof.literal (Γ := .nil) checked
  have step := Proof.runLiteral (Γ := .nil) checked
  simp only [Term.reindex_closed] at literal step
  exact .trans (.runCong (pass_eq (.code formed univ) univ join target literal k).2) step

def wrap : Nat → Term H 0 → Term H 0
  | 0, t => t
  | k+1, t => .literal (wrap k t)

def stages : Nat → Term H 0 → Term H 0
  | 0, T => T
  | k+1, T => .code (stages k T)

theorem wrap_typed {t T : Term H 0} (checked : Proof R (.has .nil t T)) (d : Nat) :
    Proof R (.has .nil (wrap d t) (stages d T)) := by
  induction d with
  | zero => exact checked
  | succ d ih =>
    simpa only [wrap, stages, Term.reindex_closed] using Proof.literal (Γ := .nil) ih

/-- In contrast to adding names, one more quotation needs one more run.
This equality has a possibly staged type on both sides. -/
theorem run_one {t T : Term H 0}
    (formed : Proof R (.has .nil T (.head u))) (univ : R.isUniverse u)
    (join : R.join u u w) (target : R.isUniverse w)
    (checked : Proof R (.has .nil t T)) (names depth : Nat) :
    Proof R (.eqAt .nil (.run (pass names (wrap (depth+1) t)))
      (wrap depth t) (stages depth T)) := by
  have formation : Proof R (.has .nil (stages depth T) (.head u)) := by
    induction depth with
    | zero => exact formed
    | succ d ih => exact .code ih univ
  exact run_pass_literal formation univ join target (wrap_typed checked depth) names

def leadingQuotes : Term H 0 → Nat
  | .literal t => leadingQuotes t + 1
  | _ => 0

theorem wrap_observations (t T : Term H 0) (d : Nat) :
    (wrap d t).forget = t.forget ∧ (stages d T).forget = T.forget ∧
      leadingQuotes (wrap d t) = leadingQuotes t + d := by
  have closed (x : Tm H 0) : (liftClosed x : Tm H 0) = x := by
    have e : (Fin.elim0 : Ren 0 0) = idRen := by funext i; exact i.elim0
    rw [liftClosed, e, rename_id]
  induction d with
  | zero => simp [wrap, stages]
  | succ d ih => simp only [wrap, stages, Term.forget, leadingQuotes, closed, ih,
      Nat.add_succ, and_self]

/-- Even a reader given both the erased term and the erased type misses
some well-typed quotation depth. Any inhabited judgment supplies the family. -/
theorem no_depth_reader {t T : Term H 0} (seed : Proof R (.has .nil t T))
    (read : Tm H 0 → Tm H 0 → Nat) :
    ∃ q A, Proof R (.has .nil q A) ∧ read q.forget A.forget < leadingQuotes q := by
  let d := read t.forget T.forget + 1
  refine ⟨_, _, wrap_typed seed d, ?_⟩
  obtain ⟨term, type, count⟩ := wrap_observations t T d
  rw [term, type, count]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _)

end Mettapedia.Languages.MeTTa.Relay.CodePassing
