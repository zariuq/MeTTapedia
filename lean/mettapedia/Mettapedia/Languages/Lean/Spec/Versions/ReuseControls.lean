module

public import Mettapedia.Languages.Lean.Spec.Versions.HeadStability
public import Mettapedia.Languages.Lean.Spec.Versions.ReplayControls

/-!
# Editing the second definition on a delayed evaluation path

An alias opens a definition of type Type. Changing that definition
preserves the alias's signature and first step while changing the
final value. A prefix can be resumed against the edit. A complete
old run cannot be reused without inspecting the second body.

A separate example uses a missing constant in a discarded argument.
Its head reduction succeeds with no store reads. Typing the candidate
still demands the missing argument's type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.ReuseControls

open Theory Core Check Evidence

def kind := Expr.sort (.succ .zero)
def original := Expr.sort .zero
def changed := Expr.forallE original original
def leaf := Expr.const `Leaf []
def aliasTerm := Expr.const `Alias []

def entry (name : _root_.Lean.Name) (value : Expr) : Event :=
  .constant (.defnInfo name 0 kind value .safe)

def definitions (value : Expr) : List Event :=
  [entry `Leaf value,entry `Alias leaf]

def old := result Theory.empty (definitions original)
def edit := result Theory.empty (definitions changed)
def extra := result old [entry `Other changed]

theorem histories :
    replay AxiomPolicy.standard 16 Theory.empty [] (definitions original) = true ∧
    replay AxiomPolicy.standard 16 Theory.empty [] (definitions changed) = true ∧
    replay AxiomPolicy.standard 16 Theory.empty []
      (definitions original ++ [entry `Other changed]) = true := by decide +kernel

theorem old_history : History AxiomPolicy.standard old := (from_empty histories.1).1
theorem edit_history : History AxiomPolicy.standard edit := (from_empty histories.2.1).1
theorem extra_history : History AxiomPolicy.standard extra := (from_empty histories.2.2).1

def capture (n : Nat) := Head.observe old 0 .safe n (Head.begin aliasTerm)

theorem first_read :
    (capture 1).reads = [((`Alias,[]),.body leaf)] := rfl

theorem both_reads :
    (capture 3).reads = [((`Alias,[]),.body leaf),((`Leaf,[]),.body original)] := rfl

theorem validation :
    Head.validate edit 0 .safe (capture 1) = true ∧
    Head.validate edit 0 .safe (capture 3) = false ∧
    Head.validate extra 0 .safe (capture 3) = true := by decide +kernel

private theorem answer_direct (t : Theory) (x y : Expr)
    (ok : Head.answer t 0 .safe 3 (Head.begin x) =
      .ok (HeadMachine.Demand.answer (Mettapedia.Machines.Delayed.load y))) :
    Head.answer t 0 .safe 3 (Head.begin x) = .ok y := by
  rwa [HeadMachine.Demand.answer_eq,Mettapedia.Machines.Delayed.Language.read_load] at ok

theorem before : Head.answer old 0 .safe 3 (Head.begin aliasTerm) = .ok original := answer_direct _ _ _ rfl
theorem after : Head.answer edit 0 .safe 3 (Head.begin aliasTerm) = .ok changed := answer_direct _ _ _ rfl

theorem resume_on_edit :
    let before := (capture 1).answer
    let later := (Head.observe edit 0 .safe 2 before.1).answer
    Head.status 3 (later.1,before.2 + later.2) = .ok changed := by
  have move := Head.resume (t := old) (q := Head.begin aliasTerm) (n := 1) validation.1 2
  exact (congrArg (Head.status 3) move).symm.trans after

theorem exact_budget : Head.answer old 0 .safe 2 (Head.begin aliasTerm) = .out := rfl

theorem missing_before :
    Head.answer Theory.empty 0 .safe 1 (Head.begin aliasTerm) = .out ∧
    Head.answer Theory.empty 0 .safe 2 (Head.begin aliasTerm) = .no ∧
    Head.validate old 0 .safe
      (Head.observe Theory.empty 0 .safe 2 (Head.begin aliasTerm)) = false := by
  exact ⟨rfl,rfl,by decide +kernel⟩

theorem unrelated (n : Nat) (enough : 3 ≤ n) :
    Head.answer extra 0 .safe n (Head.begin aliasTerm) = .ok original :=
  (Head.stable (t := old) (q := Head.begin aliasTerm) (n := 3)
    validation.2.2 (by rw [before]; nofun) enough).trans before

def typeReads : List Need := [.signature `Leaf 0 kind]
def bodyReads : List Need := [.declaration `Leaf (.defnInfo `Leaf 0 kind original .safe)]

theorem distinct_demands :
    validate old [] .safe typeReads = true ∧ validate edit [] .safe typeReads = true ∧
    validate old [] .safe bodyReads = true ∧ validate edit [] .safe bodyReads = false := by
  decide +kernel

theorem preserved_type {t : Theory} {eqL : List Equation} (known : Core.Complete t eqL)
    (ok : validate t eqL .safe typeReads = true) :
    Derives t 0 .safe [] leaf leaf kind := by
  obtain ⟨ci,read,allowed,arity,type⟩ :=
    (validate_iff known).mp ok (.signature `Leaf 0 kind) List.mem_cons_self
  have checked := Derives.constDF (t := t) (U := 0) (Γ := []) (ls := []) (ls' := [])
    read allowed (by rw [type]; trivial) (by simp) (by simp) arity.symm .nil
  rw [type] at checked
  exact checked

def discarded := Expr.app (.lam kind original) (.const `Missing [])

theorem ignored :
    (Head.observe old 0 .safe 3 (Head.begin discarded)).reads = [] ∧
    Head.answer old 0 .safe 3 (Head.begin discarded) = .ok original := by
  refine ⟨rfl,?_⟩
  let state := Mettapedia.Machines.Delayed.residual original [Expr.const `Missing []]
  have result : Head.answer old 0 .safe 3 (Head.begin discarded) =
      .ok (HeadMachine.Demand.answer state) := rfl
  rw [result,HeadMachine.Demand.answer_eq]
  rfl

theorem rejected_argument : Head.checked old [] 0 .safe [] discarded kind 3 16 = .no := by
  rw [Head.checked,ignored.2,Res.bind,Conversion.ask_eq]
  rfl

theorem publish : Head.checked old [] 0 .safe [] aliasTerm kind 3 16 = .ok original := by
  rw [Head.checked,before,Res.bind,Conversion.ask_eq]
  rfl

theorem typed : Derives old 0 .safe [] aliasTerm original kind :=
  Head.sound (from_empty histories.1).2 publish

end Mettapedia.Languages.Lean.Spec.Revision.ReuseControls
