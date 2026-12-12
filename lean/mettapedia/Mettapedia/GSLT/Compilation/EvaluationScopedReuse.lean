module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRuleUseControls
public import Mettapedia.OSLF.Syntax.BoundPrefixProjection
public import Batteries.Tactic.OpenPrivate
import all Mettapedia.OSLF.Syntax.ScopedPartTransfer

/-! # Reusing a captured body at different scoped use spines

For free binding syntax, two simultaneous substitutions produce the same term
exactly when their images agree at every formal that occurs in it. The capture
spine must first have recovered a body. Use spines may repeat variables or
contain compound expressions. In the contextual rule their arguments receive
the inferred metavariable assignment before this comparison.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedReuse
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.OSLF.Binding.PartTransfer (Spine move? move_exact atAs?)
open Mettapedia.OSLF.Binding.ScopedEncoding (fillContext fillContext_injective)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Metagraph.ScopedRuleUse
open private typed_same from Mettapedia.OSLF.Syntax.ScopedPartTransfer
variable {S : Signature}

/-- A freshly bound variable has the same image under both lifted substitutions.
Equality at a free variable can be read back through the injected binder prefix. -/
private theorem under_binders {Γ Θ : Ctx S} (σ τ : Sub S Γ Θ) (bs : Ctx S)
    (used : ∀ s, Var (bs ++ Γ) s → Prop) :
    (∀ s x, used s x → liftSub σ bs s x = liftSub τ bs s x) ↔
      ∀ s x, used s (weakenVar bs x) → σ s x = τ s x := by
  constructor
  · intro h s x relevant
    apply rename_injective (Strengthener.ofWeakenPrefix S bs)
    simpa only [liftSub_weakenVar] using h s _ relevant
  · intro h s x relevant
    have read := splitVar_recombine bs x
    cases row : splitVar bs x with
    | inl v =>
      simp only [row,Sum.elim_inl] at read
      rw [←read,liftSub_injPrefix,liftSub_injPrefix]
    | inr v =>
      simp only [row,Sum.elim_inr] at read
      rw [←read,liftSub_weakenVar,liftSub_weakenVar,h s v (read.symm ▸ relevant)]

mutual
/-- The used variables are the free occurrences counted by the binding signature.
The converse uses free constructor syntax, including injectivity under binders. -/
theorem bind_eq_iff : ∀ {Γ Θ : Ctx S} {k : S.Srt} (t : Term S Γ k) (σ τ : Sub S Γ Θ),
    bind σ t = bind τ t ↔ ∀ s x, 0 < countVar x t → σ s x = τ s x
  | _,_,_,.var v,σ,τ => by
    constructor
    · intro same s x used
      have selected : sameVar x v = true := by
        cases b : sameVar x v <;> simp_all [countVar]
      obtain ⟨rfl,rfl⟩ := typed_same x v selected
      exact same
    · intro h
      exact h _ v (by simp [countVar,sameVar_self])
  | _,_,_,.op op args,σ,τ => by
    change Term.op op (bindArgs σ args) = Term.op op (bindArgs τ args) ↔ _
    exact (show Term.op op (bindArgs σ args) = Term.op op (bindArgs τ args) ↔ _ from
      ⟨fun h => eq_of_heq (Term.op.inj h).2, congrArg (Term.op op)⟩).trans (bindArgs_eq_iff args σ τ)

theorem bindArgs_eq_iff : ∀ {Γ Θ : Ctx S} {arities : List (Ctx S × S.Srt)} (args : Args S arities Γ) (σ τ : Sub S Γ Θ),
    bindArgs σ args = bindArgs τ args ↔ ∀ s x, 0 < countVarArgs x args → σ s x = τ s x
  | _,_,_,.nil,_,_ => by simp [bindArgs,countVarArgs]
  | _,_,_,.cons (bs := bs) head tail,σ,τ => by
    change Args.cons (bind (liftSub σ bs) head) (bindArgs σ tail) =
      Args.cons (bind (liftSub τ bs) head) (bindArgs τ tail) ↔ _
    rw [Args.cons.injEq,bind_eq_iff head,under_binders σ τ bs (fun _ x => 0 < countVar x head),bindArgs_eq_iff tail]
    constructor
    · rintro ⟨h,t⟩ s x used
      change 0 < countVar (weakenVar bs x) head + countVarArgs x tail at used
      by_cases depends : 0 < countVar (weakenVar bs x) head
      · exact h s x depends
      · exact t s x (by omega)
    · intro agree
      exact ⟨fun s x h => agree s x (by simp only [countVarArgs]; omega),
        fun s x h => agree s x (by simp only [countVarArgs]; omega)⟩
end

/-- On a successful capture, substituting a second use spine gives the same
destination exactly on the formal support of the recovered body. -/
theorem move_reuse_iff [DecidableEq S.Srt] {Δ Γ Θ : Ctx S} {s : S.Srt}
    (cs : Spine S Δ Γ) (u v : Spine S Δ Θ) (value : Term S Γ s) (body : Term S Δ s)
    (sel : VariableArguments cs) (recognized : recognizeVariableArguments cs = some sel)
    (recovered : rename sel.rho body = value) :
    move? cs u value = move? cs v value ↔
      ∀ k x, 0 < countVar x body → argsToSub u k x = argsToSub v k x := by
  rw [(move_exact cs u value _).mpr ⟨sel,body,recognized,recovered,rfl⟩,
      (move_exact cs v value _).mpr ⟨sel,body,recognized,recovered,rfl⟩,Option.some.injEq,bind_eq_iff]

/-- At the same checked destination the surrounding term is cancellable.
One successful run supplies the capture, assignment and address evidence. -/
theorem run_reuse_iff {V : Type} [DecidableEq S.Srt] [DecidableEq V] {d : V → MetaArity S}
    (x : V) {Γ Θ A B : Ctx S} {i j : S.Srt} (source : Term (Ext S d) A i) (p : List Nat)
    (target : Term (Ext S d) B j) (q : List Nat) (cs : Spine (Ext S d) (d x).1 Γ)
    (u v : Spine (Ext S d) (d x).1 Θ) {ans : Assignment d d} {out : Term (Ext S d) B j}
    (first : run? x source p target q cs u = some (ans,out)) :
    run? x source p target q cs v = some (ans,out) ↔
      ∀ k y, 0 < countVar y (ans x) →
        argsToSub (instantiateArgs ans v) k y = argsToSub (instantiateArgs ans u) k y := by
  obtain ⟨src,val,dst,old,sel,body,read,site,rec_,recovered,absent,rfl,rfl⟩ := (run_exact ..).mp first
  have matched := (match_exact x cs val _).mpr ⟨sel,body,rec_,recovered,absent,rfl⟩
  simp only [run?,read,site,matched,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq,eq_self,
    true_and,instantiate,ContextualBinding.answer_same,fillContext_injective dst |>.eq_iff,bind_eq_iff]

namespace Controls
open ContextualBinding.Controls
open RuleSyntax.Metagraph.ScopedRuleUse.Tests
local instance : DecidableEq base.Srt := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq extended.Srt := inferInstanceAs (DecidableEq Unit)

def constant : Term extended two () := .op (.inl .constant) .nil

/-- Entire and reverse differ at both parameters, while the bound zero
inside this closed lambda is local to it and never sees either argument. -/
theorem constant_and_bound_use :
    move? entire entire constant = some constant ∧ move? entire reverse_ constant = some constant ∧
    move? entire reverse_ (lam (.var .zero)) = some (lam (.var .zero)) ∧
    argsToSub entire () .zero ≠ argsToSub reverse_ () .zero := by
  exact ⟨rfl,rfl,rfl,by intro h; cases h⟩

def projection : Term extended two () := .var .zero
def throughProjection : Spine extended two two :=
  .cons (.op (.inr (.mk fId)) entire) (.cons (.var (.succ .zero)) .nil)

/-- A different raw argument at a used slot can give the same answer: the
principal assignment reduces the two actual use arguments to the same term. -/
theorem reuse_after_assignment :
    argsToSub throughProjection () .zero ≠ argsToSub entire () .zero ∧
    (run? fId projection [] inner [] entire throughProjection).map Prod.snd = some projection ∧
    (run? fId projection [] inner [] entire entire).map Prod.snd = some projection := by
  refine ⟨?_,rfl,rfl⟩
  intro h; cases h

/-- The very same changed argument is observed when the captured body uses
it. This is the addressed two-binder rewrite on the real scoped rule. -/
theorem dependency_swap_changes_result :
    (run? fId both [1,0,0] both [0,0,0] entire entire).map Prod.snd = some both ∧
    (run? fId both [1,0,0] both [0,0,0] entire reverse_).map Prod.snd = some desired ∧ both ≠ desired :=
  ⟨rfl,swap_across_binders,original_and_destination_differ⟩

end Controls
end Mettapedia.GSLT.Compilation.EvaluationScopedReuse
