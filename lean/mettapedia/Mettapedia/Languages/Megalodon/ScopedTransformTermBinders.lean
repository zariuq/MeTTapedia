module

public import Mettapedia.Languages.Megalodon.ScopedTransformPremises
import Mettapedia.Tools.KernelReflexivity

/-!
# Megalodon term binders use the source's term context

Unlike the proof-level rule, term-level type abstraction retains the
outer term context after lifting every type. The scope judgment uses
that actual context, so a carried term cannot silently refer to the
new type variable in place of its original one.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ScopedTransformTermBinders

open MathdataKernel
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
open Mettapedia.Machines.VersionedValidation.Publication (Owner)

structure Context where
  depth : Nat
  terms : List Tp
  deriving DecidableEq

def Context.underTerm (ctx : Context) (type : Tp) : Context := ⟨ctx.depth, type :: ctx.terms⟩
def Context.underType (ctx : Context) : Context := ⟨ctx.depth + 1, ctx.terms.map (Tp.shift 0 1)⟩

def Typed (env : Environment) (ctx : Context) (term : Tm) :=
  {type : Tp // inferTerm env ctx.depth ctx.terms term = some type}

abbrev judgments (env : Environment) : Judgments where
  Context := Context
  Claim _ := Tm
  Witness {Γ} term := Typed env Γ term

variable {env : Environment} {ctx : Context} {term : Tm}

theorem type_lambda_native {result : Tp} :
    inferTerm env ctx.depth ctx.terms (.typeLam term) = some (.all result) ↔
      inferTerm env ctx.underType.depth ctx.underType.terms term = some result := by
  simp only [inferTerm, Context.underType]
  cases inferTerm env (ctx.depth + 1) (ctx.terms.map (Tp.shift 0 1)) term <;> simp

def typeLambda (owner : Owner) (checked : Typed env ctx.underType term) :
    Agenda (judgments env) (Typed env ctx (.typeLam term)) :=
  .use (Γ := ctx.underType) (claim := term) owner checked (fun earlier =>
    .finish ⟨.all earlier.val, type_lambda_native.mpr earlier.property⟩)

def termLambda (owner : Owner) (type : Tp) (formed : type.plainWellFormed ctx.depth = true)
    (checked : Typed env (ctx.underTerm type) term) :
    Agenda (judgments env) (Typed env ctx (.lam type term)) :=
  .use (Γ := ctx.underTerm type) (claim := term) owner checked (fun earlier =>
    .finish ⟨.arr type earlier.val, by
      have inner := earlier.property
      simp only [Context.underTerm] at inner
      simp [inferTerm, formed, inner]⟩)

namespace Controls

def outer : Context := ⟨1, [.var 0]⟩
def typedBody : Typed ({} : Environment) outer.underType (.db 0) := ⟨.var 1, rfl⟩
def opening : Scope Context := (Openings.empty : Openings Context).opened 1 outer.underType
def live : Openings Context := Openings.empty.enter 1 outer.underType
def waiting := typeLambda opening.owner typedBody

theorem type_lambda_uses_outer_type_variable :
    (waiting.conclusion.val = .all (.var 1)) ∧
      run live.read 1 ⟨[], waiting⟩ = .finished waiting.conclusion := by
  refine ⟨rfl, ?_⟩
  kernel_reflexivity

theorem unchanged_length_but_captured_type_is_rejected :
    run ({live with active := Function.update live.active 1 (some ⟨2, [.var 0]⟩)}).read
      1 ⟨[], waiting⟩ = .expired opening := by
  kernel_reflexivity

end Controls
end Mettapedia.Languages.Megalodon.ScopedTransformTermBinders
