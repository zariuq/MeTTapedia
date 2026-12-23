module

public import Mettapedia.Languages.MeTTa.PeTTa.OperandSupport
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Compose
public import Mettapedia.Machines.BindingTreeImages

/-!
# Comparing quoted PeTTa values by inspection

Quotation opens only the caller's bindings. It does not evaluate the
result even when the head is callable. The two sides can have different
free names and different numbers of captured variables. A bounded walk
can discharge their equality without building both substituted trees.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.BoundOperands

open OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Machines.ImageAgreement
open Mettapedia.Machines.Delayed.BindingTrees
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

deriving instance DecidableEq for Head

def quoted (σ : Subst) (a : Atom) :=
  Binders.start (abstractOver (support a) a) (values (capture σ (support a))).reverse.toArray

theorem content (σ : Subst) (a : Atom) :
    Images.read (quoted σ a) = datum (applySubst σ a) := by
  have exactAt := applied (capture σ (support a)) a
  rw [capture_names,projected] at exactAt
  simp only [quoted,Binders.start,List.reverse_reverse,Images.read,fill,
    underBinders_zero]
  exact exactAt

def equalQuoted (limit : Nat) (σ τ : Subst) (a b : Atom) :=
  if Images.machine.agrees limit (quoted σ a) (quoted τ b) then true
  else applySubst σ a == applySubst τ b

theorem equalQuoted_eq (limit : Nat) (σ τ : Subst) (a b : Atom) :
    equalQuoted limit σ τ a b = (applySubst σ a == applySubst τ b) := by
  rw [equalQuoted]
  split
  · rename_i hit
    have same : Images.read (quoted σ a) = Images.read (quoted τ b) := Images.machine.sound hit
    rw [content,content] at same
    rw [datum_injective same,beq_self_eq_true]
  · rfl

theorem exact_call (p : SpaceSemantics.Program) (s : Effects.State) (env : Subst) (a b : Atom)
    (limit : Nat) :
    Serial.Returns p s env (Serial.form "==" [Serial.quoteAtom a,Serial.quoteAtom b])
      s [Effects.boolean (equalQuoted limit env env a b)] := by
  have quoted_value (x : Atom) :
      Serial.Returns p s env (Serial.quoteAtom x) s [applySubst env x] :=
    ⟨Eval.quote_returns _ _ _ _,fun _ _ => .next .quote_enter⟩
  rw [equalQuoted_eq]
  exact Serial.Returns.equal (quoted_value a) (quoted_value b)

theorem open_data :
    let a := Serial.form "empty" [.var "x",.var "x"]
    let b := Serial.form "empty" [.var "y",.var "y"]
    let env : Subst := [("x",.var "y"),("x",.symbol "late"),("y",.symbol "local")]
    Images.machine.agrees 8 (quoted env a) (quoted [] b) = true ∧
    equalQuoted 8 env env a b = false ∧ equalQuoted 0 env [] a b = true := by
  decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.BoundOperands
