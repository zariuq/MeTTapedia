module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Live
public import Mettapedia.Machines.VersionedValidation.CombinedEpoch

/-!
# From a delayed validation to a call

A validator samples the dependencies that compilation actually used.
These reads can occur at different cuts. A carried word identifies the
bracket of this validation. On return the reader may save a new set of
epoch counters for later calls. The two sets of counters may even have
different granularity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

namespace Live

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut Discipline)
open Mettapedia.Machines.VersionedValidation
open Mettapedia.Machines.VersionedValidation.CombinedEpoch (WindowCheck)
open Mettapedia.Machines.ReadOnlyQuery (Program Reads checkReads_iff)
open Stack (Env Memory)

variable {K D A C B : Type*} [DecidableEq C] [DecidableEq D] [Fintype B]
    {n m : Nat} {compiled checked now : Cut n} {store : History n K D}
    {group : K → C} {revision : Cut n → C → Nat}
    {support : K → Set B} {epoch : Cut n → B → Nat} {first last : B → Cut n}

/-- Each saved pair has been seen at a cut within this validation.
A dependency can be a previously absent equation. -/
def Seen (store : History n K D) (support : K → Set B)
    (first : B → Cut n) (checked : Cut n) (reads : Reads K D) : Prop :=
  ∀ e ∈ reads, ∃ t, t ≤ checked ∧ (∀ i ∈ support e.1, first i ≤ t) ∧ store t e.1 = e.2

theorem install (query : Program K D A)
    (observed : Seen store support first checked (read (store compiled) query).reads)
    (clock : Discipline store support epoch)
    (ticket : WindowCheck epoch first last checked m)
    (retained : checkStamp revision now (takeStamp group revision checked
      (read (store compiled) query).reads)) :
    held query compiled checked store group revision now := by
  exact Bool.and_eq_true_iff.mpr ⟨(checkReads_iff ..).mpr (ticket.rechecked clock observed),retained⟩

/-- A later call can execute the linked group. The answer is exactly
the answer of the current equations with the same aggregate budget. -/
theorem revalidated_iff {F : Type} [DecidableEq F] {sig : Signature F}
    (query : Program K D (Option (Definitions sig))) {source : Definitions sig}
    (issued : (read (store compiled) query).answer = some source)
    {code : Family sig} (linked : ∀ f, link sig f (source f) = some (code f))
    (observed : Seen store support first checked (read (store compiled) query).reads)
    (clock : Discipline store support epoch)
    (ticket : WindowCheck epoch first last checked m)
    (later : checked ≤ now) (versions : IsVersioning store group revision)
    (retained : checkStamp revision now (takeStamp group revision checked
      (read (store compiled) query).reads))
    {table : Table code} {limit : Nat} {grants : List Nat} {c : Call sig}
    {unused : Env (width sig)} {scratch : Memory}
    (space : run table limit grants c unused scratch ≠ .full) (v : Word) :
    run table limit grants c unused scratch = .answer v ↔
      Answers (store now) query c grants.sum v :=
  installed_iff query issued linked versions later
    (install query observed clock ticket retained) space v

end Live

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
