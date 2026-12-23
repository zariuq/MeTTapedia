module

public import Mettapedia.Languages.MeTTa.PeTTa.BoundOperands

/-!
# Executing a PeTTa operand by native binder opening

The code depends on a telescope of names. The payloads are ordinary
arguments, supplied from the outermost binder to the innermost. The
machine enters the body by saving arguments and extending its environment.
Readback at that point returns data even when the data has a callable head.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.BoundOperands

open OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Machines.Delayed
open Mettapedia.Machines.Delayed.BindingTrees
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

def signature : Signature Head where
  role
    | .call => .application
    | .bind _ => .abstraction
    | _ => .other
  app := .call
  uniqueApp := by intro h; cases h <;> simp

def enclose : List String → SyntaxTree → SyntaxTree
  | [], body => body
  | x :: xs, body => .node (.bind x) (.cons 1 (enclose xs body) .nil)

theorem opens (xs : List String) (body : SyntaxTree) :
    Opens signature.inspect xs.length (enclose xs body) body := by
  induction xs with
  | nil => exact .body _
  | cons x xs ih => exact .binder (by rw [enclose]; rfl) ih

theorem scope_check (xs : List String) (n : Nat) (body : SyntaxTree) :
    Term.supportedAt n (enclose xs body) = Term.supportedAt (n+xs.length) body := by
  induction xs generalizing n with
  | nil => simp [enclose]
  | cons x xs ih =>
    rw [enclose,Term.supportedAt,Term.Fields.supportedAt,Term.Fields.supportedAt,ih]
    simp [Nat.add_comm, Nat.add_left_comm]

/-- An argument is saved as a value before the body is opened. -/
def compile (locals : List String) (body : Atom) :=
  enclose locals.reverse (abstractOver locals body)

theorem compiled_closed (locals : List String) (body : Atom) :
    Term.supportedAt 0 (compile locals body) = true := by
  simp [compile,scope_check,supported]

def start (σ : Subst) (a : Atom) :=
  load (signature.language.spine (compile (names σ) a) (values σ).reverse)

def enter (σ : Subst) (a : Atom) :=
  advance signature.inspect (σ.length + σ.length) (start σ a)

theorem complete (σ : Subst) (a : Atom) :
    enter σ a = some (residual (abstractOver (names σ) a) (values σ).reverse) := by
  have abstraction := opens (names σ).reverse (abstractOver (names σ) a)
  have length : (names σ).reverse.length = (values σ).reverse.length := by simp [names,values]
  rw [length] at abstraction
  have steps := signature.language.telescope (values σ).reverse abstraction
  rw [show (values σ).reverse.length = σ.length by simp [values]] at steps
  exact steps

theorem correct (σ : Subst) (a : Atom) :
    (enter σ a).map signature.language.readback = some (datum (applySubst σ a)) := by
  rw [complete,Option.map_some,Language.residual_read,List.reverse_reverse]
  change some (fill (values σ) 0 (abstractOver (names σ) a)) = _
  rw [fill,underBinders_zero,applied]

def run (σ : Subst) (a : Atom) :=
  (enter σ a).bind fun final => read (signature.language.readback final)

theorem run_eq (σ : Subst) (a : Atom) : run σ a = some (applySubst σ a) := by
  have result := correct σ a
  rw [complete,Option.map_some] at result
  rw [run,complete,Option.bind_some,Option.some.inj result,read_datum]

/-- Opening a list of simultaneous slots is also a single contextual
graft, including when a name occurs several times. -/
theorem graft_eq (σ : Subst) (a : Atom) :
    ScopedApplication.graft (names σ).length (values σ) (abstractOver (names σ) a) =
      some (datum (applySubst σ a)) := by
  have arity : (names σ).length = (values σ).length := by simp [names,values]
  rw [arity,fill_graft _ _ (by rw [← arity]; exact supported _ _)]
  rw [fill,underBinders_zero,applied]

end Mettapedia.Languages.MeTTa.PeTTa.BoundOperands
