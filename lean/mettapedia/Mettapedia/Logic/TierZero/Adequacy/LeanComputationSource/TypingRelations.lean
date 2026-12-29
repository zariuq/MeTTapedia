module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingLevels
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ApplicationTransport

/-!
# Comparing types by structural induction on their common subject

The same induction applies to conversion paths, to paths out of
types with an observable universe, and to paths allowing an exception
for pairs of propositions. The relation-specific decisions occur at
function use, binding, projection and change of type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (Name DefinitionSafety)

namespace TypeGeneration

structure Inversion (t : Theory) (U : Nat) (s : DefinitionSafety) (P : Name → Prop) : Prop where
  sorts : ∀ ⦃Γ l m⦄, Entered .introduced U P t s Γ →
    Path t U s Γ (.sort l) (.sort m) → l ≈ m
  products : ∀ ⦃Γ A B C D⦄, Entered .introduced U P t s Γ →
    Path t U s Γ (.forallE A B) (.forallE C D) → Path t U s (.cdecl A :: Γ) B D

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x A B : Expr} {P : Name → Prop}

theorem one_type {i : Nat} (a : LocalTyLookup Γ i A) (b : LocalTyLookup Γ i B) : A = B := by
  induction a generalizing B with
  | zeroC | zeroL => cases b; rfl
  | succ _ ih =>
    cases b with
    | succ other => exact congrArg Expr.lift (ih other)

def FieldAgreement (t : Theory) (U : Nat) (s : DefinitionSafety) (P : Name → Prop) :=
  ∀ ⦃Γ n i x S T A B⦄, Entered .introduced U P t s Γ →
    Selection t U s Γ n i x S A → Selection t U s Γ n i x T B →
    Path t U s Γ S T → Path t U s Γ A B

theorem FieldAgreement.inactive (quiet : ProjectionFree.Inactive t) : FieldAgreement t U s P := by
  intro _ _ _ _ _ _ _ _ _ pick
  exact (pick.inactive quiet).elim

def SortsUnique (t : Theory) (U : Nat) (s : DefinitionSafety) (P : Name → Prop) :=
  ∀ ⦃Γ x l m⦄, Entered .introduced U P t s Γ →
    Revision.Derives t U s Γ x x (.sort l) → Revision.Derives t U s Γ x x (.sort m) → l ≈ m

theorem SortsUnique.collapse (ok : Generation t s) (ctx : Entered .introduced U P t s Γ)
    (unique : SortsUnique t U s P) (path : Path t U s Γ A B) :
    TypedProjection.Equivalent t U s Γ A B := by
  induction path with
  | same => exact .same
  | next _ step ih =>
    cases ih with
    | same => exact .atSort step
    | atSort prior =>
      have wf := ReadbackContexts.levels (fun _ => ok.closed) ctx
      have l := ((prior.forget (fun _ => ok.closed)).levelScope wf).2.2
      have r := ((step.forget (fun _ => ok.closed)).levelScope wf).2.2
      have eq := unique ctx (prior.symm.trans prior) (step.trans step.symm)
      exact .atSort ((Revision.Derives.defeqDF (.sortDF l r eq) prior).trans step)

abbrev Relation := List LocalDecl → Expr → Expr → Prop

structure Compatible (t : Theory) (U : Nat) (s : DefinitionSafety) (P : Name → Prop)
    (R : Relation) : Prop where
  path : ∀ ⦃Γ A B⦄, Path t U s Γ A B → R Γ A B
  move : ∀ ⦃Γ A B C D⦄, Entered .introduced U P t s Γ →
    Path t U s Γ A C → Path t U s Γ B D → R Γ A B → R Γ C D
  sorts : ∀ ⦃Γ l m⦄, Entered .introduced U P t s Γ → R Γ (.sort l) (.sort m) → l ≈ m
  apply : ∀ ⦃Γ A B C D x⦄, Entered .introduced U P t s Γ →
    Revision.Derives t U s Γ x x A → Revision.Derives t U s Γ x x C →
    R Γ (.forallE A B) (.forallE C D) → R Γ (B.inst x) (D.inst x)
  bind : ∀ ⦃Γ A l B C⦄, Entered .introduced U P t s Γ →
    Revision.Derives t U s Γ A A (.sort l) →
    R (.cdecl A :: Γ) B C → R Γ (.forallE A B) (.forallE A C)
  letE : ∀ ⦃Γ A v B C⦄, Entered .introduced U P t s Γ →
    Revision.Derives t U s Γ v v A →
    R (.ldecl A v :: Γ) B C → R Γ (B.inst v) (C.inst v)
  field : ∀ ⦃Γ n i x S T A B⦄, Entered .introduced U P t s Γ →
    Selection t U s Γ n i x S A → Selection t U s Γ n i x T B → R Γ S T → R Γ A B

theorem Compatible.paths (ok : Generation t s) (fields : FieldAgreement t U s P)
    (inv : Inversion t U s P) : Compatible t U s P (Path t U s) where
  path _ _ _ p := p
  move _ _ _ _ _ _ l r p := l.symm.trans (p.trans r)
  sorts := inv.sorts
  apply _ _ _ _ _ _ ctx arg _ pair := (inv.products ctx pair).fill ok.closed arg
  bind _ _ _ _ _ _ dom p := p.product dom
  letE _ _ _ _ _ _ arg p := p.fill ok.closed arg
  field := fields

theorem Generation.classify {R : Relation} (ok : Generation t s)
    (laws : Compatible t U s P R) (ctx : Entered .introduced U P t s Γ)
    (left : Revision.Derives t U s Γ x x A) (right : Revision.Derives t U s Γ x x B) :
    R Γ A B := by
  induction x generalizing Γ A B
  all_goals
    obtain ⟨ta,a,pa⟩ := (ok.recover ctx left).1
    obtain ⟨tb,b,pb⟩ := (ok.recover ctx right).1
    refine laws.move ctx pa pb ?_
  case bvar =>
    cases a with
    | variableAt first =>
      cases b with
      | variableAt second =>
        obtain rfl := one_type first second
        exact laws.path .same
  case sort => cases a; cases b; exact laws.path .same
  case const =>
    cases a with
    | constant hit safe _ wf _ size eq =>
      cases b with
      | constant again _ _ wf' _ _ eq' =>
        obtain rfl := Option.some.inj (hit.symm.trans again)
        obtain ⟨_,formed⟩ := TypeFormation.outside ok.closed (ok.types.constant hit safe wf size)
          ((ok.closed.type_closed hit).instL _) Γ
        exact laws.path (.one (ok.instances ctx (common eq eq') wf' formed))
  case app f v ihf _ =>
    cases a with
    | apply first input =>
      cases b with
      | apply second other => exact laws.apply ctx input other (ihf ctx first second)
  case lam d body _ ih =>
    cases a with
    | lambda domain first =>
      cases b with
      | lambda _ second => exact laws.bind ctx domain (ih (.formed ctx domain) first second)
  case forallE d body ihd ihb =>
    cases a with
    | product domain first =>
      cases b with
      | product other second =>
        have under := Entered.formed ctx domain
        have levels := Lean4Lean.VLevel.imax_congr (laws.sorts ctx (ihd ctx domain other))
          (laws.sorts under (ihb under first second))
        have wf := ReadbackContexts.levels (fun _ => ok.closed) ctx
        have l := ((Revision.Derives.forallEDF domain first).forget (fun _ => ok.closed)).levelScope wf
        have r := ((Revision.Derives.forallEDF other second).forget (fun _ => ok.closed)).levelScope wf
        exact laws.path (.one (.sortDF l.2.2 r.2.2 levels))
  case letE d v body _ _ ih =>
    cases a with
    | define _ value first =>
      cases b with
      | define _ _ second => exact laws.letE ctx value (ih (.defined ctx value) first second)
  case lit => cases a <;> cases b <;> exact laws.path .same
  case proj _ _ _ ih =>
    cases a with
    | projection first =>
      cases b with
      | projection second => exact laws.field ctx first second (ih ctx first.subject second.subject)

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
