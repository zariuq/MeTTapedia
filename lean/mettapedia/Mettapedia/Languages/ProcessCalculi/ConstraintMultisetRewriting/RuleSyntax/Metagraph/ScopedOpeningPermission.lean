module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpeningBody

/-! # Opening a transfer without exposing its private formal to a writer
The writer sees the actual recovered body, including its caller identities.
It may branch on that value and read other current parts. Numbering a local
variable is an implementation choice only for this observer. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedTransfers (Request)
open ScopedTransfers.Live (Q Trace observed)
open Mettapedia.Machines.ReadOnlyQuery (run)
open ScopedEncoding (Scope)
open Publication (Address)
open PartTransfer (Spine)
variable {S : Signature} {V O : Type} {d : V → MetaArity S} {ar : MetaArity S}
variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O] {outer : O → Scope (Ext S d)}
local instance : DecidableEq (Ext S d).Srt := inferInstanceAs (DecidableEq S.Srt)
local notation "R" => ScopedOccurrences.Roots (S:=Ext S d) outer

structure Schema (d : V → MetaArity S) (O : Type) (ar : MetaArity S) where
  source : Address O
  dest : Address O
  captureCtx : Ctx S
  useCtx : Ctx S
  cs : Spine (Ext S d) ar.1 captureCtx
  us : Spine (Ext S d) ar.1 useCtx
  demand : Q (Ext S d) O Bool
  writer : Body d ar → Q (Ext S d) O Bool

structure Receipt (d : V → MetaArity S) (O : Type) (ar : MetaArity S) where
  body : Body d ar
  demandReads : Trace (Ext S d) O
  writerReads : Trace (Ext S d) O

def parts (r : R) (p : Schema d O ar) := ScopedOccurrences.read r p.source (p.captureCtx,ar.2)

/-- The locally relevant support, not all names in the world. A runtime
with escaping locals must separately reserve its outstanding names. -/
def mentions (r : R) (p : Schema d O ar) : List V :=
  ((parts r p).map support).getD [] ++ supportArgs p.us

def openRule (x : V) (p : Schema d O (d x)) : ScopedTransfers.Live.Rule S d O :=
  ⟨⟨x,p.source,p.dest,p.captureCtx,p.useCtx,p.cs,p.us⟩,p.demand,fun a => p.writer (a x)⟩

def readback (x : V) (e : ScopedTransfers.Live.Entry S d O) : Receipt d O (d x) :=
  ⟨e.answer x,e.demandReads,e.writerReads⟩

/-- A direct reference that does not allocate or compare a private name. -/
def direct (r : R) (p : Schema d O ar) : Option (Receipt d O ar × R) := do
  let gate := run (observed r) p.demand
  if !gate.answer then none else
    let v ← parts r p
    let body ← recover p.cs v
    let auth := run (observed r) (p.writer body)
    if !auth.answer then none else
      let out ← ScopedOccurrences.write r p.dest (p.useCtx,ar.2) (bind (argsToSub p.us) body)
      return (⟨body,gate.reads,auth.reads⟩,out)

def named (r : R) (x : V) (p : Schema d O (d x)) :=
  (ScopedTransfers.Live.attempt r (openRule x p)).map fun en => (readback x en.1,en.2)

theorem private_exact (r : R) (x : V) (p : Schema d O (d x)) (free : x ∉ mentions r p) :
    named r x p = direct r p := by
  obtain ⟨src,use⟩ : x ∉ ((parts r p).map support).getD [] ∧ x ∉ supportArgs p.us := by
    simpa [mentions,not_or] using free
  unfold named direct
  simp only [ScopedTransfers.Live.attempt,ScopedTransfers.Live.prepare,ScopedTransfers.Live.prepareWith,
    ScopedTransfers.Live.publish,ScopedTransfers.capture,ScopedTransfers.install,ScopedTransfers.instanceAt,openRule]
  change ((do
    let gate := run (observed r) p.demand
    if !gate.answer then none else
      let a ← (parts r p).bind (ScopedRuleUse.match? x p.cs)
      let auth := run (observed r) (p.writer (a x))
      if !auth.answer then none else return (⟨a,gate.reads,auth.reads⟩ : ScopedTransfers.Live.Entry S d O)).bind
      (fun e => (ScopedOccurrences.write r p.dest (p.useCtx,(d x).2)
        (instantiate e.answer (.op (.inr (.mk x)) p.us))).map fun next => (e,next))).map _ = _
  cases g : run (observed r) p.demand with
  | mk on ds =>
    cases on with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true,ite_false]
      cases at_ : parts r p with
      | none => rfl
      | some v =>
        have clean : x ∉ support v := by simpa [at_] using src
        simp only [Option.bind_eq_bind,Option.bind_some,named_capture x p.cs v clean]
        cases cp : recover p.cs v with
        | none => rfl
        | some body =>
          simp only [Option.map_some,Option.bind_some,ContextualBinding.answer_same]
          cases auth : run (observed r) (p.writer body) with
          | mk allow ws =>
            cases allow with
            | false => rfl
            | true =>
              simp only [Bool.not_true,Bool.false_eq_true,ite_false]
              cases w : ScopedOccurrences.write r p.dest (p.useCtx,(d x).2) (bind (argsToSub p.us) body) <;>
                simp [readback,ContextualBinding.answer_same,named_use x body p.us use,w]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening
