module

public import Mettapedia.Languages.Lean.KernelModule.Interpretation
public import Mettapedia.Languages.Lean.KernelModule.Shape
meta import Lean

/-!
# Coverage of the kernel's complete source

The tactic walks the actual concatenated rule list. Each label selects a proof.
The singleton lemma requires a proof of the whole rule at that position, including
its premises and result. The kernel checks the concatenation against the original
list. Neither membership nor coverage relies on the spelling of a label.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.OSLF.MeTTaIL.Syntax (RewriteRule)

@[expose] public section

def Covered (h : Host) (rs : List RewriteRule) : Prop :=
  ∀ r ∈ rs, ValSoundW (specs h) (hostRelations h) r

theorem single (h : Host) (r : RewriteRule) (hr : ValSoundW (specs h) (hostRelations h) r) :
    Covered h [r] := by
  intro r' hr'
  rwa [List.mem_singleton.mp hr']

theorem joinCovered (h : Host) (a b : List RewriteRule) (ha : Covered h a) (hb : Covered h b) :
    Covered h (a ++ b) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (ha r) (hb r)

end

public meta section
open _root_.Lean Meta Elab Tactic

private def specialize (h : Expr) (label : String) : MetaM Expr := do
  let name := Name.str `Mettapedia.Languages.Lean.KernelModule.Rows label
  let mut result := mkConst name
  let mut ty := (← getConstInfo name).type
  while ty.isForall do
    let arg ← if ty.binderInfo.isInstImplicit then synthInstance ty.bindingDomain!
      else match ty.bindingName! with
        | `S => pure (mkApp (mkConst ``specs) h)
        | `H => pure (mkApp (mkConst ``hostRelations) h)
        | `F => pure (mkApp (mkConst ``formers) h)
        | `h => pure h
        | other => throwError "unexpected parameter {other} in {name}"
    result := mkApp result arg
    ty := ty.bindingBody!.instantiate1 arg
  return result

/-- Pair adjacent pieces so the proof has logarithmic depth. -/
private partial def combine (h : Expr) (entries : Array (Expr × Expr)) : MetaM Expr := do
  if entries.isEmpty then throwError "no source rules"
  if entries.size == 1 then return entries[0]!.2
  let mut next := #[]
  for i in [0:entries.size:2] do
    if i+1 == entries.size then
      next := next.push entries[i]!
    else
      let (a, pa) := entries[i]!
      let (b, pb) := entries[i+1]!
      let both := mkApp3 (mkConst ``List.append [.zero]) (mkConst ``RewriteRule) a b
      let proof := mkApp5 (mkConst ``joinCovered) h a b pa pb
      next := next.push (both, proof)
  combine h next

elab "cover_kernel_rules" : tactic => withMainContext do
  let goal ← getMainGoal
  let_expr Covered h rs := ← goal.getType | throwError "expected a coverage goal"
  let mut pending := rs
  let mut entries := #[]
  repeat
    let l ← whnf pending
    if l.isAppOf ``List.nil then break
    let_expr List.cons _ hd tl := l | throwError "expected a rule list"
    let r ← whnf hd
    let .lit (.strVal label) := ← whnf r.getAppArgs[0]! | throwError "expected a rule name"
    let proof ← specialize h label
    let singleton ← mkListLit (mkConst ``RewriteRule) [hd]
    entries := entries.push (singleton, mkApp3 (mkConst ``single) h hd proof)
    pending := tl
  goal.assign (← combine h entries)
  replaceMainGoal []

end

@[expose] public section

theorem covered (h : Host) : Covered h rows := by cover_kernel_rules

theorem source_sound (h : Host) {rel : Set (FAtom (Fin rows.length))}
    (host : HostOK (hostRelations h) rel) {call result : FTerm (Fin rows.length)}
    (derivation : Derives (rowRule rows) rel call result) :
    CallSound kEval (strictHS (specs h)) call result :=
  derives_sound_of_rows
    (rowSound_of_written host source_shape source_restricted (covered h)) derivation

#print axioms source_sound

end
end Mettapedia.Languages.Lean.KernelModule
