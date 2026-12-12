module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportAddressAction
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportConsumption

/-! # Current reads and writes in stores related by one allocation permutation
The occurrence, child path and object-binder context do not move. Values in
read replies do. An adaptive query can use such a reply to choose its next
address; its ordered read word, including failed lookups, is transported. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedEncoding (Scope)
open ScopedTransfers.Live (Q Key Trace Reply observed)
open Mettapedia.Machines.ReadOnlyQuery (Program run)
open Activation (decl)
open Publication (Address)
variable {S : Signature} {L C O : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "E" => Ext S (decl locals captures)
local notation "R" => ScopedOccurrences.Roots (S:=Ext S (decl locals captures)) outer

def roots (π : Equiv.Perm Nat) (r : R) : R := fun o => (r o).map (instantiate (action π))
def reply (π : Equiv.Perm Nat) (x : Reply E) : Reply E :=
  x.map fun t => ⟨t.1,instantiate (action π) t.2⟩
def reads (π : Equiv.Perm Nat) (xs : Trace E O) : Trace E O := xs.map fun k => (k.1,reply π k.2)

theorem reply_inv (π : Equiv.Perm Nat) (x : Reply E) : reply π.symm (reply π x) = x := by
  cases x with
  | none => rfl
  | some t => rcases t with ⟨h,t⟩; simp [reply,inverse]

variable [DecidableEq S.Srt]
local instance observationSortEq : DecidableEq (Ext S (decl locals captures)).Srt := inferInstanceAs (DecidableEq S.Srt)

theorem root_read (π : Equiv.Perm Nat) (r : R) (a : Address O) (h : Scope E) :
    ScopedOccurrences.read (roots π r) a h = (ScopedOccurrences.read r a h).map (instantiate (action π)) := by
  unfold ScopedOccurrences.read roots
  cases v : r a.1 with
  | none => rfl
  | some t => exact read_action π t a.2 h

theorem root_write [DecidableEq O] (π : Equiv.Perm Nat) (r : R) (a : Address O) (h : Scope E) (v : ScopedAddress.At h) :
    ScopedOccurrences.write (roots π r) a h (instantiate (action π) v) =
      (ScopedOccurrences.write r a h v).map (roots π) := by
  unfold ScopedOccurrences.write
  rw [show roots π r a.1 = (r a.1).map (instantiate (action π)) from rfl]
  cases entry : r a.1 with
  | none => rfl
  | some t =>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,put_action π]
    cases after : ScopedAddress.put t a.2 h v with
    | none => rfl
    | some out =>
      apply congrArg some
      funext o
      by_cases this : o=a.1
      · subst o; simp [roots]
      · simp [roots,Function.update_of_ne this]

theorem observe_action (π : Equiv.Perm Nat) (r : R) (k : Key E O) :
    observed (roots π r) k = reply π (observed r k) := by
  unfold observed; rw [root_read]
  cases ScopedOccurrences.read r k.1 k.2 <;> rfl

/-- Transport a query, not permission to pretend that a raw-key-sensitive
query is invariant. The transported query issues exactly one original
read per instruction. -/
def query {A : Type} (π : Equiv.Perm Nat) : Q E O A → Q E O A
  | .pure a => .pure a
  | .read k next => .read k (fun v => query π (next (reply π.symm v)))

theorem run_query {A : Type} (π : Equiv.Perm Nat) (r : R) (q : Q E O A) :
    run (observed (roots π r)) (query π q) =
      ⟨(run (observed r) q).answer,reads π (run (observed r) q).reads⟩ := by
  induction q with
  | pure _ => rfl
  | read k next ih =>
    simp only [query,run,observe_action π,reply_inv,ih,reads,List.map_cons]

/-- Presence and absence do not depend on allocation names; even their
negative observations retain the consulted address. -/
def present (k : Key E O) : Q E O Bool := .read k (fun v => .pure v.isSome)

omit [DecidableEq S.Srt] in
theorem present_invariant (π : Equiv.Perm Nat) (k : Key E O) : query π (present k) = present k := by
  unfold present query
  congr 1; funext v
  cases v <;> rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
