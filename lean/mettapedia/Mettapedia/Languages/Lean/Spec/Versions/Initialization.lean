module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionReplay

/-!
# Requesting the quotient primitives twice

An initializer may be called more than once. Only the first installation
publishes declarations and a computation rule. Two copies of the package
in a declaration stream still conflict.

The online reader inspects the current environment at every request. Its
result, including failure, equals strict replay after a single syntactic
pass over the requests. A history justifies the bit used by the online
test. A flag supplied in an arbitrary environment would not suffice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Theory Layout Core

variable {p : AxiomPolicy} {t u : Theory} {eqs : List Equation} {catalog : List Request}
    {fuel : Nat} {xs : List Event}

private theorem previously_installed (g : Grows t u)
    (ih : t.revision.Installed t.env ∧ t.equations quotEqn) :
    u.revision.Installed u.env ∧ u.equations quotEqn :=
  ⟨by rw [← g.revision]; exact ih.1.mono g.names, g.laws ih.2⟩

/-- On every admitted branch the flag certifies all four signatures,
their equality prerequisite and an enabled quotient computation law. -/
theorem History.quotient_iff (prior : History p t) :
    t.env.quotInit = true ↔ t.revision.Installed t.env ∧ t.equations quotEqn := by
  refine ⟨?_,fun h => h.1.1⟩
  induction prior with
  | empty => intro h; cases h
  | @step t u earlier step ih =>
    obtain ⟨more,ok⟩ := step.preserves earlier.valid
    intro flag
    cases step with
    | quotient ready _ =>
      have registered : (addQuotient t).registered .quotient quotEqn :=
        .inr ⟨rfl,List.mem_cons_self⟩
      exact ⟨ready.installed, _, registered, ok.active registered⟩
    | @single ci _ _ _ =>
      change ([ci].foldl Env.extend t.env).quotInit = true at flag
      rw [Env.quotInit_foldl_extend] at flag
      exact previously_installed more (ih flag)
    | @mutualDefs U s defs h =>
      change ((mutualInfos U s defs).foldl Env.extend t.env).quotInit = true at flag
      rw [Env.quotInit_foldl_extend] at flag
      exact previously_installed more (ih flag)
    | @inductiveBlock r _ _ =>
      change (r.records.foldl Env.extend t.env).quotInit = true at flag
      rw [Env.quotInit_foldl_extend] at flag
      exact previously_installed more (ih flag)

namespace Initialization

def opens : Event → Bool
  | .quotient => true
  | _ => false

/-- The scan needs only one bit, supplied by the initial environment. -/
def publications : Bool → List Event → List Event
  | _, [] => []
  | set, e :: rest =>
    let tail := publications (set || opens e) rest
    if set && opens e then tail else e :: tail

theorem idempotent (set : Bool) (xs : List Event) :
    publications set (publications set xs) = publications set xs := by
  induction xs generalizing set with
  | nil => rfl
  | cons e rest ih =>
    cases set <;> cases e <;> simp [publications, opens, ih]

theorem next_flag (t : Theory) (e : Event) :
    (e.next t).env.quotInit = (t.env.quotInit || opens e) := by
  rw [Event.next_eq]
  cases e <;> simp only [Event.commit, opens, Bool.or_false, Bool.or_true,
    Theory.append, addFamily, signature, Request.after, Theory.contribute,
    Env.quotInit_foldl_extend]
  rfl

/-- A successful strict stream already contains only first installations.
No ordinary declaration, mutual block or inductive request is coalesced. -/
theorem strict (yes : replayFrom p fuel t eqs catalog xs) :
    publications t.env.quotInit xs = xs := by
  induction xs generalizing t eqs catalog with
  | nil => rfl
  | cons e rest ih =>
    rw [replayFrom,Bool.and_eq_true] at yes
    have later := ih yes.2
    rw [next_flag] at later
    have first : (t.env.quotInit && opens e) = false := by
      cases e with
      | quotient =>
        have ready := Core.ready_iff.mp (Bool.and_eq_true_iff.mp yes.1).1
        rw [ready.1]
        rfl
      | constant | simultaneous | family => exact Bool.and_false _
    simp only [publications,first,Bool.false_eq_true,ite_false,later]

abbrev Output := Theory × List Equation × List Request

/-- Each effective declaration has the same checking budget as in strict
replay. A failed check terminates the input, even if a later request
would repeat the initialization. -/
def read (p : AxiomPolicy) (fuel : Nat) :
    Theory → List Equation → List Request → List Event → Option Output
  | t, eqs, prior, [] => some (t,eqs,prior)
  | t, eqs, prior, e :: rest =>
    if t.env.quotInit && opens e then read p fuel t eqs prior rest
    else if e.check p t eqs fuel prior then
      read p fuel (e.next t) (e.rules t ++ eqs) (e.remember prior) rest
    else none

def families (prior : List Request) (xs : List Event) :=
  xs.foldl Event.remember prior

/-- Equality of the whole result. The ordered equation list and the
catalog of families are preserved even when interleaved with requests. -/
theorem read_eq (p : AxiomPolicy) (fuel : Nat) (t : Theory)
    (eqs : List Equation) (catalog : List Request) (xs : List Event) :
    let ys := publications t.env.quotInit xs
    read p fuel t eqs catalog xs =
      if replayFrom p fuel t eqs catalog ys then
        some (result t ys, rulesFrom t eqs ys, families catalog ys)
      else none := by
  induction xs generalizing t eqs catalog with
  | nil => rfl
  | cons e rest ih =>
    simp only [read, publications]
    split
    · next flag =>
      have set := (Bool.and_eq_true_iff.mp flag).1
      simpa only [set,Bool.true_or] using ih t eqs catalog
    · rw [replayFrom]
      cases check : e.check p t eqs fuel catalog
      · rfl
      · have tail := ih (e.next t) (e.rules t ++ eqs) (e.remember catalog)
        simp only [next_flag] at tail
        simpa only [Bool.true_and,ite_true,result,families,rulesFrom,List.foldl_cons] using tail

theorem read_sound (prior : History p t) (table : Complete t eqs)
    {out : Output} (yes : read p fuel t eqs catalog xs = some out) :
    History p out.1 ∧ Grows t out.1 ∧ Complete out.1 out.2.1 := by
  rw [read_eq] at yes
  split at yes
  · next valid =>
    cases yes
    exact replay_sound prior table valid
  · contradiction

end Initialization
end Mettapedia.Languages.Lean.Spec.Revision
