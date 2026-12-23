module

public import Mettapedia.Languages.Lean.Spec.ProductTransport

/-!
# Product formation at either endpoint of typed equality

The environment supplies formation for a displayed product at
the head of a definition or an extra equation. No new information
is required for declarations entered only as signatures. The proof
covers typed beta, proof irrelevance, let reduction, local let
unfolding, literal rules and all three projection rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProductFormation

open Lean4Lean (VLevel)
open _root_.Lean (Name)

variable {E F : Env} {eqs more : Equation → Prop} {U V i : Nat} {Γ Δ : List LocalDecl}
    {d : LocalDecl} {u : VLevel} {e x y A B C D : Expr} {ls : List VLevel}

structure Bodies (E : Env) (eqs : Equation → Prop) : Prop where
  definition : ∀ {c ci v}, E.lookup c = some ci → constAllowed .safe ci →
    ci.deltaValue? = some v → Parts E eqs ci.uvars [] v
  equation : ∀ {df}, eqs df → eqAllowed .safe df →
    Parts E eqs df.uvars [] df.lhs ∧ Parts E eqs df.uvars [] df.rhs

theorem endpoints (closed : EnvClosed E eqs) (known : Bodies E eqs)
    (judgment : Judges E eqs U Γ x y C) (ctx : Locals E eqs U Γ) :
    Parts E eqs U Γ x ∧ Parts E eqs U Γ y := by
  induction judgment with
  | bvar | sortDF | constDF | appDF | lamDF | letDF | projDF =>
    constructor <;> intro _ _ impossible <;> cases impossible
  | symm _ ih => exact (ih ctx).symm
  | trans _ _ left right => exact ⟨(left ctx).1,(right ctx).2⟩
  | forallEDF domain body =>
    constructor
    · rintro _ _ equality
      cases equality
      exact ⟨⟨_,domain.trans domain.symm⟩,_,body.trans body.symm⟩
    · rintro _ _ equality
      cases equality
      exact ⟨⟨_,domain.symm.trans domain⟩,_,
        changeDomain closed domain (body.symm.trans body)⟩
  | defeqDF _ _ _ terms => exact terms ctx
  | @beta Γ A e v B _ typed body arg =>
    refine ⟨?_,?_⟩
    · intro _ _ impossible; cases impossible
    · exact (body (ctx.bound closed A)).1.instantiate (arg ctx).1 closed typed
  | eta _ fn =>
    refine ⟨?_,(fn ctx).1⟩
    intro _ _ impossible
    cases impossible
  | proofIrrel _ _ _ _ left right => exact ⟨(left ctx).1,(right ctx).1⟩
  | delta found legal unfolds _ _ levels =>
    have before := known.definition found legal unfolds
    have old := closed.value_closed found unfolds
    refine ⟨?_,(before.levels levels).outside closed (old.instL _) _⟩
    intro _ _ impossible
    cases impossible
  | extra registered legal _ _ _ levels =>
    obtain ⟨a,b⟩ := known.equation registered legal
    obtain ⟨left,right,_⟩ := closed.eqn_closed registered
    exact ⟨(a.levels levels).outside closed (left.instL _) _,
      (b.levels levels).outside closed (right.instL _) _⟩
  | bvarZeta _ lookup =>
    refine ⟨?_,ctx _ _ _ lookup⟩
    intro _ _ impossible
    cases impossible
  | @zeta Γ A v body B _ typed _ arg underBinder =>
    have given := (arg ctx).1
    refine ⟨?_,(underBinder (ctx.defined closed A given)).1.instantiate given closed typed⟩
    intro _ _ impossible
    cases impossible
  | natLitDF _ _ _ ctor | strLitDF _ _ _ ctor =>
    refine ⟨?_,(ctor ctx).1⟩
    intro _ _ impossible
    cases impossible
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ proj field =>
    exact ⟨(proj ctx).1,(field ctx).1⟩
  | structEta _ _ _ _ _ _ _ _ _ value application =>
    exact ⟨(value ctx).1,(application ctx).1⟩

theorem product (closed : EnvClosed E eqs) (known : Bodies E eqs)
    (judgment : Judges E eqs U Γ x y C) (ctx : Locals E eqs U Γ)
    (shape : x = .forallE A B ∨ y = .forallE A B) :
    IsType E eqs U Γ A ∧ IsType E eqs U (.cdecl A :: Γ) B := by
  obtain ⟨left,right⟩ := endpoints closed known judgment ctx
  exact shape.elim (left _ _) (right _ _)

theorem telescope (closed : EnvClosed E eqs) (known : Bodies E eqs)
    {ds terms : List Expr}
    (judgment : Judges E eqs U (terms.map .cdecl) x (Expr.forallTel ds B) C) :
    (typedJ true .strictNeverZero E eqs .safe).TelWF U terms ds ∧
    ∃ T, Judges E eqs U ((ds.reverse ++ terms).map .cdecl) B B T := by
  induction ds generalizing terms x C with
  | nil => exact ⟨by trivial,C,judgment.symm.trans judgment⟩
  | cons d ds ih =>
    obtain ⟨domain,_,rest⟩ := product closed known judgment (Locals.none terms)
      (.inr (show Expr.forallTel (d::ds) B = Expr.forallE d (Expr.forallTel ds B) from rfl))
    obtain ⟨tail,last⟩ := ih (terms := d::terms) rest
    refine ⟨⟨domain,tail⟩,?_⟩
    rwa [List.reverse_cons,List.append_assoc,List.singleton_append]

end Mettapedia.Languages.Lean.Spec.ProductFormation
