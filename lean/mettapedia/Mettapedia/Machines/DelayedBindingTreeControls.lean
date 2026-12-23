module

public import Mettapedia.Machines.DelayedBindingTrees

/-!
# Controls for delayed Transform applications

The application, abstraction and substitution fields have binding
arities (0,0), (1) and (0,1). A data pair is deliberately inert.
None of the tests assumes the arguments terminate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Controls

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open ScopedApplication

inductive Op
  | app | lam | letE | pair | value | left | right

def sig : Signature Op where
  role
    | .app => .application
    | .lam => .abstraction
    | .letE => .definition
    | .pair | .value | .left | .right => .other
  app := .app
  uniqueApp := by intro h; cases h <;> simp

abbrev T := Term Op

def app (f x : T) := sig.apply f x
def lam (b : T) : T := .node .lam (.cons 1 b .nil)
def bind (x b : T) : T := .node .letE (.cons 0 x (.cons 1 b .nil))
def pair (x y : T) : T := .node .pair (.cons 0 x (.cons 0 y .nil))
def value : T := .node .value .nil

def self : T := lam (app (.idx 0) (.idx 0))
def loop := app self self
def keep := lam (lam (.idx 1))

theorem loop_step : sig.language.next loop = some loop := by
  rw [Language.next]
  rfl

theorem loop_forced (fuel : Nat) : run sig.inspect fuel (load loop) = none := by
  cases h : run sig.inspect fuel (load loop) with
  | none => rfl
  | some t =>
    obtain ⟨red,normal⟩ := (run_iff sig.language loop (sig.language.readback t)).mp ⟨_,_,h,rfl⟩
    have same : ∀ {y}, sig.language.Reduces loop y → y = loop := by
      intro y path
      induction path with
      | refl => rfl
      | tail _ step ih =>
        rw [ih,loop_step] at step
        exact (Option.some.inj step).symm
    rw [same red,loop_step] at normal
    contradiction

/-- K applied to a value and a divergent term reaches the value
after four spine transitions and one variable lookup. -/
theorem discarded :
    run sig.inspect 6 (load (app (app keep value) loop)) = some (load value) := rfl

theorem exhausted :
    run sig.inspect 5 (load (app (app keep value) loop)) = none := rfl

/-- Two occurrences point at a single slot. The result presented
to a client still has both occurrences. -/
theorem sharing (x : T) :
    let b := pair (.idx 0) (.idx 0)
    let out : State T := ⟨.save b [pack x],[]⟩
    run sig.inspect 3 (load (app (lam b) x)) = some out ∧
      sig.language.readback out = pair x x := by
  refine ⟨rfl,?_⟩
  change sig.language.readback (residual (pair (.idx 0) (.idx 0)) [x]) = _
  rw [Language.residual_read]
  change fill [x] 0 (pair _ _) = _
  open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns in
    simp [pair,fill,substitute_node,substitute_fields_cons,substitute_fields_nil,slots]

/-- Passing an outer variable to K keeps it free under the remaining
binder. The corresponding captured answer is observably different. -/
theorem no_capture :
    ∃ out, run sig.inspect 3 (load (app keep (.idx 0))) = some out ∧
      sig.language.readback out = lam (.idx 1) ∧ sig.language.readback out ≠ lam (.idx 0) := by
  refine ⟨residual (lam (.idx 1)) [.idx 0],rfl,?_⟩
  rw [Language.residual_read]
  change fill [.idx 0] 0 (lam (.idx 1)) = _ ∧ fill [.idx 0] 0 (lam (.idx 1)) ≠ _
  open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns in
    simp [lam,fill,substitute_node,substitute_fields_cons,substitute_fields_nil,
      underBinders_eq,slots,Term.lift]

/-- A variable outside the saved environment is a residual open term.
The discarded argument must not be used as a fallback for a miss. -/
theorem miss :
    ∃ out, run sig.inspect 2 (load (bind loop (.idx 1))) = some out ∧
      sig.language.readback out = .idx 0 := by
  refine ⟨residual (.idx 1) [loop],rfl,?_⟩
  rw [Language.residual_read]
  change fill [loop] 0 (.idx 1) = _
  open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns in
    simp [fill,slots]

theorem reversed_slots (x y : T) :
    ∃ out, advance sig.inspect 4 (load (app (app (lam (lam (pair (.idx 0) (.idx 1)))) y) x)) =
      some out ∧ graft 2 [x,y] (pair (.idx 0) (.idx 1)) = some (sig.language.readback out) :=
  sig.graft_at_body (lam := .lam) rfl [x,y] _ rfl

/-- Permuting the two abstracted parameters of `pair x y` and
then applying to Left and Right gives the reversed pair. This is
the application in the higher-order Transform `permute` rule. -/
theorem permute :
    let left : T := .node .left .nil
    let right : T := .node .right .nil
    let body : T := pair (.idx 0) (.idx 1)
    let e := app (app (lam (lam body)) left) right
    ∃ out, run sig.inspect 5 (load e) = some out ∧
      sig.language.readback out = pair right left ∧
      sig.language.readback out ≠ pair left right := by
  intro left right body _
  refine ⟨residual body [left,right],rfl,?_⟩
  rw [Language.residual_read]
  change fill [right,left] 0 body = _ ∧ fill [right,left] 0 body ≠ _
  open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns in
    simp [body,left,right,pair,fill,substitute_node,substitute_fields_cons,substitute_fields_nil,slots]

/-- A substitution with no declared inputs cannot export the body
of the pair as a closed result, even though open readback can retain it. -/
theorem escape : graft 0 [] (pair (.idx 1) (.idx 0)) = none := rfl

theorem malformed_arity : sig.inspect (.node .lam (.cons 0 (.idx 0) .nil)) = .other := rfl

end Mettapedia.Machines.Delayed.BindingTrees.Controls
