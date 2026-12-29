module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackContexts
public import Mettapedia.Languages.Lean.Spec.RevisionProducts

/-!
# Argument typings on the application spine

Each application on the way to a constant carries a typed argument
and a typed partial application at a product. For an explicit beta
redex one can instead recover the body at the bound variable. This
distinction matters because the beta rule only checks the argument
and the body. The domain recovered at a use can differ from the
domain written in the declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety Name)

namespace TypedSpine

inductive Spine (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) : Expr → Prop
  | bare {e} : (∀ x y, e ≠ .app x y) → Spine t U s Γ e
  | beta {A e B x} :
      Revision.Derives t U s (.cdecl A :: Γ) e e B → Revision.Derives t U s Γ x x A →
      Spine t U s Γ (.app (.lam A e) x)
  | apply {A B f x} :
      Spine t U s Γ f → Revision.Derives t U s Γ f f (.forallE A B) → Revision.Derives t U s Γ x x A →
      Spine t U s Γ (.app f x)

variable {t u : Theory} {U V : Nat} {s : DefinitionSafety} {Γ Δ : List LocalDecl}
    {d : LocalDecl} {A B C e f x y : Expr} {P : Name → Prop}

theorem Spine.shift (h : Spine t U s Γ e) (closed : EnvClosed t.visible t.equations)
    (d : LocalDecl) : Spine t U s (d :: Γ) e.lift := by
  induction h with
  | @bare e nonapp =>
    cases e with
    | app f a => exact (nonapp f a rfl).elim
    | _ => exact .bare (by nofun)
  | @beta A e B x body arg =>
    exact .beta (body.weakN closed (LiftCtx.succ (d := .cdecl A) LiftCtx.one)) (arg.weak closed d)
  | apply _ fn arg ih => exact .apply ih (fn.weak closed d) (arg.weak closed d)

theorem Spine.fill (h : Spine t U s (d :: Γ) e) (given : Spine t U s Γ x)
    (closed : EnvClosed t.visible t.equations) (fits : Revision.Supplies t U s Γ x d) :
    Spine t U s Γ (e.inst x) := by
  induction h with
  | @bare e nonapp =>
    cases e with
    | bvar i =>
      cases i with
      | zero => rw [Expr.inst_bvar_self,Expr.liftN_zero]; exact given
      | succ i => rw [Expr.inst_bvar_succ]; exact .bare (by nofun)
    | app f a => exact (nonapp f a rfl).elim
    | _ => exact .bare (by nofun)
  | @beta A e B a body arg =>
    exact .beta (body.supply closed fits (InstCtx.succ (d := .cdecl A) InstCtx.zero))
      (arg.supply closed fits .zero)
  | apply _ fn arg ih => exact .apply ih (fn.supply closed fits .zero) (arg.supply closed fits .zero)

theorem Spine.outside (h : Spine t U s [] e) (closed : EnvClosed t.visible t.equations)
    (bound : e.ClosedN 0) (Γ : List LocalDecl) : Spine t U s Γ e := by
  induction Γ with
  | nil => exact h
  | cons d _ ih =>
    have step := ih.shift closed d
    rwa [Expr.lift,bound.liftN_eq (Nat.le_refl 0)] at step

theorem Spine.grow (h : Spine t U s Γ e) (more : Revision.Grows t u) : Spine u U s Γ e := by
  induction h with
  | bare nonapp => exact .bare nonapp
  | beta body arg => exact .beta (body.weakenTheory more) (arg.weakenTheory more)
  | apply _ fn arg ih => exact .apply ih (fn.weakenTheory more) (arg.weakenTheory more)

theorem Spine.levels {ls : List VLevel} (h : Spine t U s [] e)
    (keep : LevelRenaming.Permitted t U ls)
    (good : ∀ l ∈ ls, l.WF V) : Spine t V s [] (e.instL ls) := by
  induction h with
  | @bare e nonapp =>
    cases e with
    | app f a => exact (nonapp f a rfl).elim
    | _ => exact .bare (by nofun)
  | beta body arg =>
    exact .beta (LevelRenaming.specialize keep good body) (LevelRenaming.specialize keep good arg)
  | apply _ fn arg ih =>
    exact .apply ih (LevelRenaming.specialize keep good fn) (LevelRenaming.specialize keep good arg)

theorem Spine.initial {xs : List Expr} (seen : Spine t U s Γ (f.appN xs)) : Spine t U s Γ f := by
  induction xs generalizing f with
  | nil => exact seen
  | cons x xs ih =>
    cases ih (f := .app f x) seen with
    | bare impossible => exact (impossible _ _ rfl).elim
    | beta => exact .bare (by nofun)
    | apply start _ _ => exact start

theorem Spine.argument {xs : List Expr} (seen : Spine t U s Γ (f.appN (x :: xs))) :
    ∃ A, Revision.Derives t U s Γ x x A := by
  cases Spine.initial (f := .app f x) (xs := xs) seen with
  | bare impossible => exact (impossible _ _ rfl).elim
  | beta _ typed | apply _ _ typed => exact ⟨_,typed⟩

theorem Spine.product {xs : List Expr} (seen : Spine t U s Γ (f.appN (x :: xs)))
    (rigid : ∀ a b, f ≠ .lam a b) :
    ∃ A B, Revision.Derives t U s Γ f f (.forallE A B) ∧ Revision.Derives t U s Γ x x A := by
  cases Spine.initial (f := .app f x) (xs := xs) seen with
  | bare impossible => exact (impossible _ _ rfl).elim
  | beta => exact (rigid _ _ rfl).elim
  | apply _ fn typed => exact ⟨_,_,fn,typed⟩

def Values (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) :=
  ∀ i value type, LocalValLookup Γ i value type → Spine t U s Γ value

theorem Values.extend (h : Values t U s Γ) (closed : EnvClosed t.visible t.equations)
    (d : LocalDecl) (newValue : ∀ A v, d = .ldecl A v → Spine t U s Γ v) :
    Values t U s (d::Γ) := by
  intro i val ty entry
  cases entry with
  | zero => exact (newValue _ _ rfl).shift closed _
  | succ old => exact (h _ _ _ old).shift closed _

/-- Only applications exposed by a visible body or a permitted
equation require separate support. -/
structure Signature (t : Theory) (s : DefinitionSafety) : Prop where
  definition : ∀ ⦃name ci v⦄, t.visible.lookup name = some ci → constAllowed s ci →
    ci.deltaValue? = some v → ∀ ⦃U⦄ ⦃ls : List VLevel⦄, (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars →
      Spine t U s [] (v.instL ls)
  equation : ∀ ⦃df⦄, t.equations df → eqAllowed s df →
    ∀ ⦃U⦄ ⦃ls : List VLevel⦄, (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
      Spine t U s [] (df.lhs.instL ls) ∧ Spine t U s [] (df.rhs.instL ls)

variable (closed : EnvClosed t.visible t.equations) (known : Signature t s)
include closed known

theorem endpoints (judgment : Revision.Derives t U s Γ x y C) (ctx : Values t U s Γ) :
    Spine t U s Γ x ∧ Spine t U s Γ y := by
  induction judgment with
  | bvar | sortDF | constDF | lamDF | forallEDF | letDF | projDF =>
    exact ⟨.bare (by nofun),.bare (by nofun)⟩
  | symm _ ih => exact (ih ctx).symm
  | trans _ _ left right => exact ⟨(left ctx).1,(right ctx).2⟩
  | appDF fn arg typed _ =>
    exact ⟨.apply (typed ctx).1 (fn.trans fn.symm) (arg.trans arg.symm),
      .apply (typed ctx).2 (fn.symm.trans fn) (arg.symm.trans arg)⟩
  | defeqDF _ _ _ terms => exact terms ctx
  | @beta Γ A e v B actual typed body arg =>
    exact ⟨.beta actual typed,(body (ctx.extend closed (.cdecl A) (by nofun))).1.fill
      (arg ctx).1 closed typed⟩
  | eta _ fn => exact ⟨.bare (by nofun),(fn ctx).1⟩
  | proofIrrel _ _ _ _ left right | unique _ _ _ _ left right _ =>
    exact ⟨(left ctx).1,(right ctx).1⟩
  | delta found legal unfolds _ _ levels size =>
    have before := known.definition found legal unfolds levels size
    have old := closed.value_closed found unfolds
    exact ⟨.bare (by nofun),before.outside closed (old.instL _) _⟩
  | extra registered legal _ _ _ levels size =>
    obtain ⟨a,b⟩ := known.equation registered legal levels size
    obtain ⟨left,right,_⟩ := closed.eqn_closed registered
    exact ⟨a.outside closed (left.instL _) _,b.outside closed (right.instL _) _⟩
  | bvarZeta lookup => exact ⟨.bare (by nofun),ctx _ _ _ lookup⟩
  | @zeta Γ A v body B typed _ arg underBinder =>
    have given := (arg ctx).1
    have inside := ctx.extend closed (.ldecl A v) (by intro _ _ eq; cases eq; exact given)
    exact ⟨.bare (by nofun),(underBinder inside).1.fill given closed typed⟩
  | natLitDF _ _ ctor | strLitDF _ _ _ ctor => exact ⟨.bare (by nofun),(ctor ctx).1⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ proj field =>
    exact ⟨(proj ctx).1,(field ctx).1⟩
  | structEta _ _ _ _ _ _ _ _ value application =>
    exact ⟨(value ctx).1,(application ctx).1⟩

theorem entered (h : ReadbackTerms.Entered .introduced U P t s Γ) : Values t U s Γ := by
  generalize eq : ReadbackTerms.LocalRule.introduced = rule at h
  induction h with
  | initial => intro _ _ _ v; cases v
  | external bad => cases eq.trans bad
  | formed _ _ ih | inhabited _ _ ih | domain _ _ ih => exact ih.extend closed _ (by nofun)
  | defined _ typed ih =>
    exact ih.extend closed _ (by intro _ _ e; cases e; exact (endpoints closed known typed ih).1)

theorem recover (ctx : ReadbackTerms.Entered .introduced U P t s Γ)
    (judgment : Revision.Derives t U s Γ x y C) : Spine t U s Γ x ∧ Spine t U s Γ y :=
  endpoints closed known judgment (entered closed known ctx)

end TypedSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
