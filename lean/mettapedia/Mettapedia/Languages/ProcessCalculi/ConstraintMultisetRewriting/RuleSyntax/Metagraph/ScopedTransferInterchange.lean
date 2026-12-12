module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOccurrenceEdits
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRuleUse

/-! # Interchange of two selected contextual pattern transfers
Both original matches and both original instantiations survive an admitted
exchange. The two captures may read the same part. A writer must stay away
from the other capture and destination. This test concerns pure scoped
transfers; externally consulted permissions or effects require their own
checks. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedEncoding (Scope)
open PartTransfer (Spine atAs?)
open Publication (Address separated)
open ScopedOccurrences (Roots)
variable {S : Signature} {V O : Type} {d : V → MetaArity S}

structure Request (S : Signature) {V : Type} (d : V → MetaArity S) (O : Type) where
  formal : V
  source : Address O
  dest : Address O
  captureCtx : Ctx S
  useCtx : Ctx S
  captureArgs : Spine (ScopedRuleUse.Ext S d) (d formal).1 captureCtx
  useArgs : Spine (ScopedRuleUse.Ext S d) (d formal).1 useCtx

variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O] {outer : O → Scope (ScopedRuleUse.Ext S d)}
local instance : DecidableEq (ScopedRuleUse.Ext S d).Srt := inferInstanceAs (DecidableEq S.Srt)

def capture (r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (q : Request S d O) : Option (Assignment d d) := do
  let v ← ScopedOccurrences.read r q.source (q.captureCtx,(d q.formal).2)
  ScopedRuleUse.match? q.formal q.captureArgs v

def instanceAt (q : Request S d O) (a : Assignment d d) :=
  instantiate a (.op (.inr (.mk q.formal)) q.useArgs)

def install (r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (q : Request S d O) (a : Assignment d d) :=
  ScopedOccurrences.write r q.dest (q.useCtx,(d q.formal).2) (instanceAt q a)

def fire (r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (q : Request S d O) : Option (Assignment d d × ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) := do
  let a ← capture r q
  let next ← install r q a
  return (a,next)

theorem fire_iff (r next : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (q : Request S d O) (a : Assignment d d) :
    fire r q = some (a,next) ↔ capture r q = some a ∧ install r q a = some next := by
  cases h : capture r q with
  | none => simp [fire,h]
  | some other =>
    cases t : install r q other with
    | none => by_cases same : other=a <;> simp_all [fire]
    | some out => by_cases same : other=a <;> simp_all [fire]

/-- Comparison with the independently defined locator/matcher and its
original returned pair. Missing roots and free-variable escape do not
acquire a default value. -/
theorem original (r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (q : Request S d O)
    {src dst} (source : r q.source.1 = some src) (target : r q.dest.1 = some dst) :
    fire r q = (ScopedRuleUse.run? q.formal src q.source.2 dst q.dest.2 q.captureArgs q.useArgs).map
      (fun (a,result) => (a,Function.update r q.dest.1 (some result))) := by
  unfold fire capture install ScopedOccurrences.read ScopedOccurrences.write ScopedAddress.read ScopedAddress.put ScopedRuleUse.run?
  simp only [source,target,Option.bind_eq_bind,Option.bind_some]
  cases rd : atAs? src q.source.2 (q.captureCtx,(d q.formal).2) with
  | none => rfl
  | some xy =>
    rcases xy with ⟨ctx,value⟩
    cases wt : atAs? dst q.dest.2 (q.useCtx,(d q.formal).2) with
    | none => cases m : ScopedRuleUse.match? q.formal q.captureArgs value <;> simp [m]
    | some box =>
      rcases box with ⟨wr,old⟩
      cases m : ScopedRuleUse.match? q.formal q.captureArgs value <;> simp [m,instanceAt]

omit [DecidableEq O] in
theorem capture_principal {r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer} {q : Request S d O} {a : Assignment d d}
    (ok : capture r q = some a) :
    ∃ value, ScopedOccurrences.read r q.source (q.captureCtx,(d q.formal).2) = some value ∧
      (ContextualFamilies.action d q.captureCtx (d q.formal).2).Principal
        [(.op (.inr (.mk q.formal)) q.captureArgs,value)] a := by
  obtain ⟨val,rd,m⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨val,rd,ScopedRuleUse.principal q.formal q.captureArgs val m⟩

def independent (a b : Request S d O) :=
  separated a.dest b.dest && separated a.dest b.source && separated b.dest a.source

theorem capture_after {r next : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer} {a b : Request S d O} {x : Assignment d d}
    (write : install r a x = some next) (apart : separated a.dest b.source = true) :
    capture next b = capture r b := by
  unfold capture
  rw [ScopedOccurrences.read_after apart write]

theorem square {r left right : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer} {a b : Request S d O} {x y : Assignment d d}
    (ok : independent a b = true) (first : fire r a = some (x,left)) (second : fire r b = some (y,right)) :
    ∃ common, fire left b = some (y,common) ∧ fire right a = some (x,common) := by
  obtain ⟨⟨ww,wr⟩,rw_⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  obtain ⟨capA,wA⟩ := (fire_iff ..).mp first
  obtain ⟨capB,wB⟩ := (fire_iff ..).mp second
  obtain ⟨common,l,r'⟩ := ScopedOccurrences.write_square ww wA wB
  exact ⟨common,(fire_iff ..).mpr ⟨(capture_after wA wr).trans capB,l⟩,
    (fire_iff ..).mpr ⟨(capture_after wB rw_).trans capA,r'⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers
