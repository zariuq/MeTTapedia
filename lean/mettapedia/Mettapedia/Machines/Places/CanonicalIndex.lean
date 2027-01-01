module

public import Mettapedia.Machines.Places.CanonicalSort

/-!
# The greatest uniform positive test at a bound index

The client can supply any application service and any reflexive
comparison of completed sorts. Only a successful shortcut is final.
To see that the region is largest, let the application service decline
its first call and observe exact equality of the resulting sort forms.
This also determines how many work units remain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Index

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Delayed.BindingTrees ImageAgreement

variable {N State : Type}

structure Question (N : Type) where
  context : List (Tree N)
  index : Nat
  args : List (Tree N)
  template : Tree N

namespace Question

def usual (q : Question N) (call : Apply N Nat) (same : Tree N → Tree N → Bool) (units : Nat) :=
  ordinary call same q.context q.index (fill q.args 0 q.template) units

def uniform (q : Question N) (units rest : Nat) :=
  ∀ (call : Apply N Nat) (same : Tree N → Tree N → Bool),
    (∀ x, same x x = true) → q.usual call same units = some (true,rest)

def eligible (q : Question N) :=
  quiet q.args 0 q.template = true ∧
    ∃ raw, q.context[q.index]? = some raw ∧
      Same (Term.lift 0 (q.index+1) raw) (fill q.args 0 q.template)

variable {q : Question N} {units rest : Nat}

theorem enough (ok : q.eligible) (n : Nat) : q.uniform (n+1) n := by
  obtain ⟨clean,raw,bound,terms⟩ := ok
  have known : hasCall raw = false := by
    rw [← lift_calls 0 (q.index+1), ← form_calls,terms.exact,form_calls]
    exact (quiet_iff ..).mp clean
  intro call same reflexive
  rw [usual,ordinary_quiet call same bound known clean n,terms.exact,reflexive]

variable [DecidableEq N]

theorem necessary (all : q.uniform units rest) : units = rest + 1 ∧ q.eligible := by
  have trial := all stop Images.same (fun t => (Images.same_iff t t).mpr rfl)
  have quietTerm : hasCall (fill q.args 0 q.template) = false := by
    by_contra active
    have active' := Bool.eq_true_of_not_eq_false active
    simp [usual,ordinary,compute,stop_call _ _ _ active'] at trial
  have ready := (quiet_iff ..).mpr quietTerm
  have expected := (both_keys stop 0 units _ quietTerm).1
  cases units with
  | zero => simp [usual,ordinary,expected] at trial
  | succ n =>
    cases h : q.context[q.index]? with
    | none => simp [usual,ordinary,expected,h] at trial
    | some raw =>
      have quietType : hasCall raw = false := by
        by_contra active
        have active' : hasCall (Term.lift 0 (q.index+1) raw) = true := by
          rw [lift_calls]
          exact Bool.eq_true_of_not_eq_false active
        simp only [usual,ordinary,expected,h] at trial
        simp [compute,stop_call _ _ _ active'] at trial
      rw [usual,ordinary_quiet _ _ h quietType ready] at trial
      obtain ⟨agrees,rfl⟩ := Prod.mk.inj (Option.some.inj trial)
      exact ⟨rfl,ready,raw,h,(form_iff ..).mp ((Images.same_iff ..).mp agrees)⟩

theorem uniform_iff : q.uniform units rest ↔ units = rest + 1 ∧ q.eligible := by
  refine ⟨necessary,?_⟩
  rintro ⟨rfl,ok⟩
  exact enough ok _

variable (cache : History (Canonical.Request N) State)
    (safe : cache.hits ⊆ Canonical.machine.earlyRegion)

def attempt (limit units : Nat) (q : Question N) : Option Nat :=
  match units, q.context[q.index]? with
  | n+1, some raw =>
    if quiet q.args 0 q.template &&
        Canonical.machine.attempt cache limit limit
          (true,weakened q.index raw) (true,domain q.args q.template)
    then some n else none
  | _, _ => none

include safe

theorem succeeds (limit : Nat) (hit : attempt cache limit units q = some rest) :
    q.uniform units rest := by
  unfold attempt at hit
  split at hit
  · rename_i n raw bound
    split at hit
    · rename_i both
      obtain ⟨clean,known⟩ := Bool.and_eq_true _ _ |>.mp both
      cases hit
      exact enough ⟨clean,raw,bound,(Canonical.compares cache safe _ _).mp ⟨limit,known⟩⟩ _
    · contradiction
  · contradiction

theorem greatest (q : Question N) (units rest : Nat) :
    (∃ limit, attempt cache limit units q = some rest) ↔ q.uniform units rest := by
  refine ⟨fun ⟨_,yes⟩ => succeeds cache safe _ yes,?_⟩
  intro all
  obtain ⟨rfl,clean,raw,bound,equal⟩ := necessary all
  obtain ⟨limit,yes⟩ := (Canonical.compares cache safe
    (weakened q.index raw) (domain q.args q.template)).mpr equal
  exact ⟨limit,by simp [attempt,bound,clean,yes]⟩

theorem extends_literal {Old : Type} (previous : History (Binders.View (Tree N)) Old)
    (correct : previous.hits ⊆ Images.machine.earlyRegion) {bound : Nat}
    (yes : direct previous bound q.context q.index q.args q.template units = some rest) :
    ∃ limit, attempt cache limit units q = some rest :=
  (greatest cache safe q units rest).mpr fun call same reflexive =>
    (units_exact previous correct call same reflexive yes).1

end Question
end Mettapedia.Machines.SortSpelling.Index
