module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpeningExchange
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualFreshening
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualScopeSupport
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualActivationScopes

/-! # Allocating an existing rule-local scope for a contextual firing
The reserved caller interface and previously issued scopes are separate
from names used by this match. A safe proposal is kept, even in a gap.
An unsafe proposal falls back to the existing fresh-scope allocator.
No scope analysis of a held operand is needed when demand refuses. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Activation
open Mettapedia.OSLF.Binding
open Mettapedia.Logic.LP (ScopedVar)
open ScopedEncoding (Scope)
open ScopedTransfers (Live.Entry)
open Mettapedia.Machines.ReadOnlyQuery (run)
variable {S : Signature} {L C O I : Type}
variable {locals : L → MetaArity S} {captures : C → MetaArity S}
abbrev Names (L C : Type) := ScopedVar L ⊕ C
abbrev decl (locals : L → MetaArity S) (captures : C → MetaArity S) := ContextualFreshening.scopedDeclarations locals captures
local notation "D" => decl locals captures
abbrev key (scope : Nat) (k : L) : Names L C := .inl (ScopedVar.at scope k)
variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq O]
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "R" => ScopedOccurrences.Roots (S:=Ext S (decl locals captures)) outer

structure Program (locals : L → MetaArity S) (captures : C → MetaArity S) (O I : Type) where
  localOf : I → L
  schema : (i : I) → Schema (decl locals captures) O (locals (localOf i))

def used (captureScopes : C → Finset Nat) (reserved : Finset Nat) (r : R) {k : L} (p : Schema D O (locals k)) :=
  reserved ∪ ContextualScopeSupport.names (ContextualScopeSupport.activeScopes captureScopes) (mentions r p)

def choose (unavailable : Finset Nat) (offer : Nat) :=
  if offer ∈ unavailable then ContextualActivationScopes.start unavailable else offer

theorem choose_free (unavailable : Finset Nat) (offer : Nat) : choose unavailable offer ∉ unavailable := by
  unfold choose
  split
  · intro member; exact (Nat.lt_irrefl _ (ContextualActivationScopes.occupied_lt_start _ member))
  · assumption

omit [DecidableEq L] [DecidableEq C] [DecidableEq O] in
theorem not_mentioned (captureScopes : C → Finset Nat) (reserved : Finset Nat) (r : R) (k : L)
    (p : Schema D O (locals k)) (n : Nat) (fresh : n ∉ used captureScopes reserved r p) :
    key n k ∉ mentions r p := by
  intro hit
  apply fresh
  apply Finset.mem_union_right
  exact (ContextualScopeSupport.mem_names _ _ _).mpr ⟨key n k,hit,Finset.mem_singleton_self _⟩

/-- Delay the choice until demand actually succeeds. The concrete event is
the original named entry, including its whole assignment, not a reconstruction
from its returned body. -/
def issue (r : R) (k : L) (p : Schema D O (locals k)) (pick : Unit → Nat) :
    Option (Nat × ScopedTransfers.Live.Entry S D O × R) := do
  let gate := run (ScopedTransfers.Live.observed r) p.demand
  if !gate.answer then none else
    let n := pick ()
    let rule := openRule (key n k) p
    let a ← ScopedTransfers.capture r rule.request
    let auth := run (ScopedTransfers.Live.observed r) (rule.writer a)
    if !auth.answer then none else
      let issued ← ScopedTransfers.Live.publish r rule ⟨a,gate.reads,auth.reads⟩
      return (n,issued)

/-- No second execution of demand, of the writer, or of a guest body. -/
theorem original (r : R) (k : L) (p : Schema D O (locals k)) (pick : Unit → Nat) :
    issue r k p pick =
      (ScopedTransfers.Live.attempt r (openRule (key (pick ()) k) p)).map (fun en => (pick (),en)) := by
  unfold issue ScopedTransfers.Live.attempt ScopedTransfers.Live.prepare ScopedTransfers.Live.prepareWith
  rw [show p.demand = (openRule (key (pick ()) k) p).demand from rfl]
  generalize eqRule : openRule (key (pick ()) k) p = rule
  cases h : run (ScopedTransfers.Live.observed r) rule.demand with
  | mk ok ds =>
    cases ok with
    | false => rfl
    | true =>
      simp only [Bool.not_true,Bool.false_eq_true,ite_false,eqRule]
      cases c : ScopedTransfers.capture r rule.request with
      | none => rfl
      | some a =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases w : run (ScopedTransfers.Live.observed r) (rule.writer a) with
        | mk allow ws =>
          cases allow with
          | false => rfl
          | true =>
            change (ScopedTransfers.Live.publish r rule ⟨a,ds,ws⟩).bind (fun z => some (pick (),z)) =
              (ScopedTransfers.Live.publish r rule ⟨a,ds,ws⟩).map (fun z => (pick (),z))
            cases ScopedTransfers.Live.publish r rule ⟨a,ds,ws⟩ <;> rfl

theorem issued_exact (r : R) (k : L) (p : Schema D O (locals k)) (pick : Unit → Nat)
    (fresh : key (pick ()) k ∉ mentions r p) :
    (issue r k p pick).map (fun z => (readback (key z.1 k) z.2.1,z.2.2)) = direct r p := by
  rw [original,Option.map_map]
  exact private_exact r (key (pick ()) k) p fresh

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Activation
