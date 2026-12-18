module

public import Mettapedia.Machines.ReadOnlyQuery
public import Mettapedia.GSLT.Dynamics.ContextualQuery

/-!
# Residual row checks for a compiled caller

The program can be read adaptively. It supplies the continuation and the
ordered list of relation uses. A use names a receiver whose interpretation
can change between calls. Every invocation resolves the names afresh in its
current observation window.

Only checks are contracted. The continuation receives all current
occurrences of every use, in source order. The contract does not permit
saving a previous answer, omitting a wildcard or inspecting a different
receiver from the one used by the guard.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.LiveQueryAdmission

open Mettapedia.GSLT.Contracts.ScopedTheoryImports.RuleView
open Mettapedia.GSLT.Dynamics.ContextualQuery
open ReadOnlyQuery (Program Observation run checkReads checkReads_iff run_eq_of_agrees)

variable {Name Head Row Key Val Body Result : Type}
variable [DecidableEq Head]

abbrev Use (Name Head : Type) := Name × Head
abbrev Reader (Name Head Row : Type) := Name → Option (List (Entry Head Row))

def scan (resolve : Reader Name Head Row) (uses : List (Use Name Head)) :=
  uses.map fun u => (resolve u.1).map (visible u.2)

def ready (closed : Row → Bool) (resolve : Reader Name Head Row)
    (u : Use Name Head) : Bool :=
  match resolve u.1 with
  | none => false
  | some es => (visible u.2 es).all fun e => closed e.body

def probe (closed : Row → Bool) (resolve : Reader Name Head Row)
    (u : Use Name Head) : Bool :=
  match resolve u.1 with
  | none => false
  | some es =>
    let bad := uncertifiedHeads closed es
    decide (none ∉ bad ∧ some u.2 ∉ bad)

theorem probe_correct (closed : Row → Bool) (resolve : Reader Name Head Row)
    (u : Use Name Head) : probe closed resolve u = ready closed resolve u := by
  unfold probe ready
  cases resolve u.1 with
  | none => rfl
  | some es =>
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.all_eq_true]
    exact head_check_iff u.2 closed es

variable [DecidableEq Name]

theorem contract_checks (closed : Row → Bool) (resolve : Reader Name Head Row)
    (uses : List (Use Name Head)) :
    uses.dedup.all (probe closed resolve) = uses.all (ready closed resolve) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_dedup, probe_correct]

abbrev Demands (Name Head Body : Type) := Body × List (Use Name Head)

variable (closed : Row → Bool)
  (resolve : Reader Name Head Row)
  (enter : Body → List (Option (List (Entry Head Row))) → Result)
  (ordinary : Result)

def inspect (d : Demands Name Head Body) : Result :=
  if d.2.all (ready closed resolve) then enter d.1 (scan resolve d.2)
  else ordinary

def resume (saved : Observation Key Val (Demands Name Head Body)) : Result :=
  if saved.answer.2.dedup.all (probe closed resolve) then
    enter saved.answer.1 (scan resolve saved.answer.2)
  else ordinary

/-- The receiving spaces need not be the same ones seen during
specialization. The program and its transitive reads have a separate
guard. The continuation can observe occurrence identities and order. -/
theorem valid (code : Program Key Val (Demands Name Head Body)) (old now : Key → Val)
    (guard : ReadOnlyQuery.Agrees now (run old code).reads) :
    resume closed resolve enter ordinary (run old code) =
      inspect closed resolve enter ordinary (run now code).answer := by
  unfold resume inspect
  rw [contract_checks, run_eq_of_agrees old now code guard]

def dispatch [DecidableEq Val] (code : Program Key Val (Demands Name Head Body))
    (now : Key → Val) (saved : Observation Key Val (Demands Name Head Body)) :=
  if checkReads now saved.reads then resume closed resolve enter ordinary saved
  else inspect closed resolve enter ordinary (run now code).answer

theorem dispatch_exact [DecidableEq Val] (code : Program Key Val (Demands Name Head Body))
    (old now : Key → Val) :
    dispatch closed resolve enter ordinary code now (run old code) =
      inspect closed resolve enter ordinary (run now code).answer := by
  unfold dispatch
  split
  · rename_i h
    exact valid closed resolve enter ordinary code old now ((checkReads_iff ..).mp h)
  · rfl

def repeated : Program Bool Bool (Demands Bool Bool Bool) :=
  .read false fun switch => .pure (switch, [(switch, true), (switch, true)])

def count (flip : Bool) (xs : List (Option (List (Entry Bool Bool)))) : Nat :=
  (if flip then 10 else 0) + (xs.map fun x => (x.getD []).length).sum

def rows (es : List (Entry Bool Bool)) : Reader Bool Bool Bool :=
  fun alternate => if alternate then some [] else some es

theorem occurrences_survive :
    let saved := run (fun _ => false) repeated
    let row := Entry.mk (some true) true
    resume id (rows [row]) count 99 saved = 2 ∧
    resume id (rows [row, row]) count 99 saved = 4 ∧
    resume id (rows []) count 99 saved = 0 := by decide

theorem negative_controls :
    let saved := run (fun _ => false) repeated
    let row := Entry.mk (some true) true
    resume id (rows [row, ⟨some false, false⟩]) count 99 saved = 2 ∧
    resume id (rows [row, ⟨none, false⟩]) count 99 saved = 99 ∧
    resume id (fun _ => none) count 99 saved = 99 ∧
    dispatch id (rows [row]) count 99 repeated (fun _ => true) saved = 10 := by decide

/-! ## Looking a captured receiver up by name

A direct reference in a program has an identity fixed before execution.
The registry may offer a convenient way to locate it, but a new binding
must not silently replace it. A late name uses the current binding. -/

variable {Id : Type} [DecidableEq Id]

inductive Route (Name Id : Type) where
  | named (key : Name)
  | captured (hint : Name) (owner : Id)
  deriving DecidableEq

def direct (names : Name → Option Id) (spaces : Reader Id Head Row) :
    Reader (Route Name Id) Head Row
  | .named key => (names key).bind spaces
  | .captured _ owner => spaces owner

def viaRegistry (names : Name → Option Id) (spaces : Reader Id Head Row) :
    Reader (Route Name Id) Head Row
  | .named key => (names key).bind spaces
  | .captured hint owner =>
    if names hint = some owner then (names hint).bind spaces else none

omit [DecidableEq Name] [DecidableEq Head] in
theorem live_identity (names : Name → Option Id) (spaces : Reader Id Head Row)
    (r : Route Name Id) (present : viaRegistry names spaces r ≠ none) :
    viaRegistry names spaces r = direct names spaces r := by
  cases r with
  | named => rfl
  | captured hint owner =>
    by_cases h : names hint = some owner
    · simp [viaRegistry, direct, h]
    · simp [viaRegistry, h] at present

/-- Ordinary admission is the fallback even when the captured space
is still readable but its registry hint stopped finding it. -/
theorem with_registry (names : Name → Option Id) (spaces : Reader Id Head Row)
    (d : Observation Key Val (Demands (Route Name Id) Head Body)) :
    let fallback := inspect closed (direct names spaces) enter ordinary d.answer
    resume closed (viaRegistry names spaces) enter fallback d = fallback := by
  intro fallback
  unfold resume
  rw [contract_checks]
  split
  · rename_i h
    have checks := List.all_eq_true.mp h
    have same : ∀ u ∈ d.answer.2, viaRegistry names spaces u.1 = direct names spaces u.1 := by
      intro u hu
      apply live_identity
      intro missing
      have ok := checks u hu
      simp [ready, missing] at ok
    have valid : d.answer.2.all (ready closed (direct names spaces)) = true := by
      apply List.all_eq_true.mpr
      intro u hu
      have ok := checks u hu
      unfold ready at ok ⊢
      rwa [same u hu] at ok
    unfold fallback inspect
    rw [ite_eq_left valid]
    apply congrArg (enter d.answer.1)
    exact List.map_congr_left fun u hu => by rw [same u hu]
  · rfl

theorem rebinding_separates :
    let names := fun _ : Bool => some true
    let spaces : Reader Bool Bool Nat := fun b => some [⟨some true, if b then 9 else 7⟩]
    let old := Route.captured false false
    direct names spaces old = some [⟨some true, 7⟩] ∧
    viaRegistry names spaces old = none ∧
    viaRegistry names spaces (.named false) = some [⟨some true, 9⟩] := by decide

end Mettapedia.Machines.Specialization.LiveQueryAdmission
