module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportObservations

/-! # A producing or consuming application, with a value-sensitive writer
The use spine is authored once and opened at the selected activation.
Capturing a previously exported unknown is an ordinary contextual match.
The writer receives both the recovered body and the actual proposed value.
Its own decisions are never inferred from equality of final stores. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualFreshening (declarations)
open Activation (decl key)
open ScopedEncoding (Scope)
open Publication (Address)
open PartTransfer (Spine)
open ScopedTransfers.Live (Q observed)
open Mettapedia.Machines.ReadOnlyQuery (run)
variable {S : Signature} {L C O : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "E" => Ext S (decl locals captures)
local notation "T" => declarations locals captures
local notation "R" => ScopedOccurrences.Roots (S:=Ext S (decl locals captures)) outer

structure Recipe (locals : L → MetaArity S) (captures : C → MetaArity S) (O : Type) (k : L) where
  from_ : Address O
  to_ : Address O
  atSource : Ctx S
  atDest : Ctx S
  cs : Spine (Ext S (decl locals captures)) (locals k).1 atSource
  us : Spine (Ext S (declarations locals captures)) (locals k).1 atDest
  demand : Q (Ext S (decl locals captures)) O Bool
  writer : Body (decl locals captures) (locals k) → Term (Ext S (decl locals captures)) atDest (locals k).2 →
    Q (Ext S (decl locals captures)) O Bool

variable {k : L}

def specialize (p : Recipe locals captures O k) (n : Nat) : Schema D O (locals k) :=
  ⟨p.from_,p.to_,p.atSource,p.atDest,p.cs,opened n p.us,p.demand,
   fun b => p.writer b (bind (argsToSub (opened n p.us)) b)⟩

def transport (π : Equiv.Perm Nat) (p : Recipe locals captures O k) : Recipe locals captures O k :=
  { p with
    demand := query π p.demand
    writer := fun b v => query π (p.writer (instantiate (action π.symm) b) (instantiate (action π.symm) v)) }

def record {ar : MetaArity S} (π : Equiv.Perm Nat) (e : Receipt D O ar) : Receipt D O ar :=
  ⟨instantiate (action π) e.body, reads π e.demandReads, reads π e.writerReads⟩

variable [DecidableEq S.Srt] [DecidableEq O]
local instance rulesSortEq : DecidableEq (Ext S (decl locals captures)).Srt := inferInstanceAs (DecidableEq S.Srt)

set_option backward.isDefEq.respectTransparency false in
theorem direct_action (π : Equiv.Perm Nat) (p : Recipe locals captures O k) (n : Nat) (r : R) :
    direct (roots π r) (specialize (transport π p) (π n)) =
      (direct r (specialize p n)).map (fun en => (record π en.1,roots π en.2)) := by
  unfold direct parts
  simp only [specialize,transport,run_query π,root_read π]
  by_cases gate : (run (observed r) p.demand).answer = true
  ·
      simp only [gate,Bool.not_true,Bool.false_eq_true,ite_false]
      cases at_ : ScopedOccurrences.read r p.from_ (p.atSource,(locals k).2) with
      | none => rfl
      | some v =>
        simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,recover_action π]
        cases solved : recover p.cs v with
        | none => rfl
        | some body =>
          have use := apply_args π (opened n p.us) body
          rw [opened_action] at use
          simp only [Option.map_some,Option.bind_some,← use,inverse,root_write π]
          by_cases authority : (run (observed r) (p.writer body (bind (argsToSub (opened n p.us)) body))).answer = true
          · simp only [authority,Bool.not_true,Bool.false_eq_true,ite_false]
            cases ScopedOccurrences.write r p.to_ (p.atDest,(locals k).2) (bind (argsToSub (opened n p.us)) body) <;> rfl
          · simp [Bool.eq_false_iff.mpr authority]
  · simp [Bool.eq_false_iff.mpr gate]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
