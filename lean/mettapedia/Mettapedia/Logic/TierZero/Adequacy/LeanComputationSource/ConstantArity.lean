module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineExposure
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentWitnesses

/-!
# Constant arity in every safe mixed history

A conversion with a bare constant as an endpoint must use
the actual arity of that constant. The property is insensitive to
universe substitution, so it remains valid when projections are
enabled. Only a value exposed by substitution, local unfolding or a
global definition can turn a nonconstant into a bare constant.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open LeanDeclarations.Revised (Admits)
open IndependentWitnesses (Entry)
open ReadbackTerms (Entered)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

namespace ConstantArity

inductive Head (t : Theory) (s : DefinitionSafety) : Expr → Prop
  | other {x} : (∀ n ls, x ≠ .const n ls) → Head t s x
  | declared {n ls ci} : t.visible.lookup n = some ci → constAllowed s ci →
      ci.type.LevelWF ci.uvars → ls.length = ci.uvars → Head t s (.const n ls)

variable {t u : Theory} {s : DefinitionSafety} {U : Nat}
    {Γ : List LocalDecl} {v x y T : Expr} {P : Name → Prop}

theorem Head.grow (h : Head t s x) (more : Revision.Grows t u) : Head u s x := by
  cases h with
  | other nonconstant => exact .other nonconstant
  | declared hit safe scope size => exact .declared (more.visible.lookup hit) safe scope size

theorem Head.levels (h : Head t s x) (levels : List VLevel) : Head t s (x.instL levels) := by
  cases h with
  | other nonconstant =>
    cases x with
    | const => exact (nonconstant _ _ rfl).elim
    | _ => exact .other (by nofun)
  | declared hit safe scope size => exact .declared hit safe scope (by simpa using size)

theorem Head.shift (h : Head t s x) : Head t s x.lift := by
  cases h with
  | other nonconstant =>
    cases x with
    | const => exact (nonconstant _ _ rfl).elim
    | bvar => rw [Expr.lift,Expr.lift_bvar]; exact .other (by nofun)
    | _ => exact .other (by nofun)
  | declared hit safe scope size => exact .declared hit safe scope size

theorem Head.fill (h : Head t s x) (arg : Head t s v) : Head t s (x.inst v) := by
  cases h with
  | other nonconstant =>
    cases x with
    | const => exact (nonconstant _ _ rfl).elim
    | bvar i =>
      cases i with
      | zero => rw [Expr.inst_bvar_self,Expr.liftN_zero]; exact arg
      | succ => rw [Expr.inst_bvar_succ]; exact .other (by nofun)
    | _ => exact .other (by nofun)
  | declared hit safe scope size => exact .declared hit safe scope size

def Values (t : Theory) (s : DefinitionSafety) (Γ : List LocalDecl) :=
  ∀ i value type, LocalValLookup Γ i value type → Head t s value

theorem Values.empty : Values t s [] := by intro _ _ _ a; cases a

theorem Values.extend (h : Values t s Γ) (d : LocalDecl)
    (value : ∀ A v, d = .ldecl A v → Head t s v) : Values t s (d :: Γ) := by
  intro i v A atVal
  cases atVal with
  | zero => exact (value _ _ rfl).shift
  | succ old => exact (h _ _ _ old).shift

structure Visible (t : Theory) (s : DefinitionSafety) : Prop where
  definition : ∀ ⦃name ci v⦄, t.visible.lookup name = some ci → constAllowed s ci →
    ci.deltaValue? = some v → Head t s v
  rule : ∀ ⦃df⦄, t.equations df → eqAllowed s df → Head t s df.lhs ∧ Head t s df.rhs

theorem endpoints (seen : Visible t s) (proof : Revision.Derives t U s Γ x y T) (ctx : Values t s Γ) :
    Head t s x ∧ Head t s y := by
  induction proof with
  | bvar | sortDF | appDF | lamDF | forallEDF | letDF | projDF =>
    exact ⟨.other (by nofun),.other (by nofun)⟩
  | constDF hit safe scope _ _ size eq =>
    exact ⟨.declared hit safe scope size,.declared hit safe scope (eq.length_eq.symm.trans size)⟩
  | bvarZeta atVal => exact ⟨.other (by nofun),ctx _ _ _ atVal⟩
  | symm _ ih => exact (ih ctx).symm
  | trans _ _ left right => exact ⟨(left ctx).1,(right ctx).2⟩
  | defeqDF _ _ _ terms => exact terms ctx
  | beta _ _ body arg =>
    exact ⟨.other (by nofun),(body (ctx.extend _ (by nofun))).1.fill (arg ctx).1⟩
  | eta _ fn => exact ⟨.other (by nofun),(fn ctx).1⟩
  | proofIrrel _ _ _ _ left right | unique _ _ _ _ left right _ =>
    exact ⟨(left ctx).1,(right ctx).1⟩
  | delta hit safe body scope _ _ size =>
    exact ⟨.declared hit safe scope size,(seen.definition hit safe body).levels _⟩
  | extra law safe =>
    obtain ⟨l,r⟩ := seen.rule law safe
    exact ⟨l.levels _,r.levels _⟩
  | @zeta Γ A v _ _ _ _ arg body =>
    have given := (arg ctx).1
    have inside := ctx.extend (.ldecl A v) (by intro _ _ eq; cases eq; exact given)
    exact ⟨.other (by nofun),(body inside).1.fill given⟩
  | natLitDF _ _ ctor | strLitDF _ _ _ ctor => exact ⟨.other (by nofun),(ctor ctx).1⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ project field =>
    exact ⟨(project ctx).1,(field ctx).1⟩
  | structEta _ _ _ _ _ _ _ _ obj fields =>
    exact ⟨(obj ctx).1,(fields ctx).1⟩

theorem entered (seen : Visible t s) (ctx : Entered .introduced U P t s Γ) : Values t s Γ := by
  generalize eq : ReadbackTerms.LocalRule.introduced = rule at ctx
  induction ctx with
  | initial => exact .empty
  | external bad => cases eq.trans bad
  | formed _ _ ih | inhabited _ _ ih | domain _ _ ih => exact ih.extend _ (by nofun)
  | defined _ typed ih =>
    exact ih.extend _ (by intro _ _ e; cases e; exact (endpoints seen typed ih).1)

variable {p : AxiomPolicy}

theorem history (run : Revision.History p t) : Visible t .safe := by
  induction run with
  | empty =>
    constructor
    · intro _ _ _ h; cases h
    · rintro _ ⟨_,bad,_⟩; cases bad
  | step prior step ih =>
    obtain ⟨_,issued,rfl⟩ := LeanDeclarations.Revised.step_iff.mp step
    have grew := (issued.step.preserves prior.valid).1
    constructor
    · intro n ci v hit safe body
      rcases TypedSpine.origin prior.valid issued hit safe body with old | ⟨_,_,_,typed⟩
      · exact (ih.definition old safe body).grow grew
      · exact (endpoints ih typed .empty).1.grow grew
    · intro df active safe
      rcases (issued.equations_iff prior.valid).mp active with added | old
      · obtain ⟨⟨_,_,l⟩,_,_,r⟩ := TypedSpine.issued_rule added
        rw [l,r]
        exact ⟨.other (by nofun),.other (by nofun)⟩
      · obtain ⟨l,r⟩ := ih.rule old safe
        exact ⟨l.grow grew,r.grow grew⟩

variable {n : Name} {ls : List VLevel} (run : Revision.History p t)
    (ctx : Entered .introduced U P t .safe Γ)
include run ctx

theorem entry (proof : Revision.Derives t U .safe Γ (.const n ls) y T) :
    ∃ ci, Entry t U .safe n ls ls ci := by
  have scope := ((proof.forget (fun _ => run.valid.hidden)).levelScope
    (ReadbackContexts.levels (fun _ => run.valid.hidden) ctx)).1
  cases (endpoints (history run) proof (entered (history run) ctx)).1 with
  | other nonconstant => exact (nonconstant _ _ rfl).elim
  | declared hit safe levels size => exact ⟨_,hit,safe,levels,scope,scope,size,forall₂_equiv_refl _⟩

theorem available :
    (∃ y T, Revision.Derives t U .safe Γ (.const n ls) y T) ↔ ∃ ci, Entry t U .safe n ls ls ci := by
  constructor
  · rintro ⟨_,_,proof⟩
    exact entry run ctx proof
  · rintro ⟨ci,read⟩
    exact ⟨_,_,.constDF read.seen read.safe read.levels read.left read.right read.arity read.same⟩

end ConstantArity
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
