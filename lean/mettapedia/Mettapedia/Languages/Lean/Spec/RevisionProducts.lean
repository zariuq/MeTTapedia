module

public import Mettapedia.Languages.Lean.Spec.ProjectionFree
import Mettapedia.Languages.Lean.Spec.Versions.Eta

/-!
# Products in permission-sensitive conversions

When one endpoint is a product we can recover the formation of both
domains in their own contexts. This does not require injectivity of
products or uniqueness of typing. A definition or primitive equation
can expose a product immediately, so the signature must account for
those cases. The requirement concerns only the endpoints the theory
can actually expose.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RevisionProducts

open Lean4Lean (VLevel)
open Revision (Theory Derives)
open _root_.Lean (Name DefinitionSafety)

variable {t u : Theory} {U V : Nat} {s : DefinitionSafety} {Γ Δ : List LocalDecl}
    {d : LocalDecl} {A B C e x y : Expr} {l : VLevel} {ls : List VLevel}

def Formed (t : Theory) (s : DefinitionSafety) (U : Nat) (Γ : List LocalDecl) (e : Expr) :=
  ∃ l, Derives t U s Γ e e (.sort l)

def Parts (t : Theory) (s : DefinitionSafety) (U : Nat) (Γ : List LocalDecl) (e : Expr) :=
  ∀ A B, e = .forallE A B → Formed t s U Γ A ∧ Formed t s U (.cdecl A :: Γ) B

theorem change (closed : EnvClosed t.visible t.equations)
    (domains : Derives t U s Γ A B (.sort l))
    (body : Derives t U s (.cdecl A :: Γ) x y C) :
    Derives t U s (.cdecl B :: Γ) x y C := by
  have weaken : LiftCtx 1 1 (.cdecl A :: Γ) (.cdecl A.lift :: .cdecl B :: Γ) :=
    LiftCtx.succ (d := .cdecl A) LiftCtx.one
  have variableAt : Derives t U s (.cdecl B :: Γ) (.bvar 0) (.bvar 0) A.lift :=
    .defeqDF (domains.symm.weak closed (.cdecl B)) (.bvar .zeroC)
  have next := (body.weakN closed weaken).inst_cdecl closed variableAt
  rwa [Expr.inst_self_lift x 0,Expr.inst_self_lift y 0,Expr.inst_self_lift C 0] at next

theorem Parts.shift (h : Parts t s U Γ e) (closed : EnvClosed t.visible t.equations)
    (d : LocalDecl) : Parts t s U (d::Γ) e.lift := by
  intro X Y eq
  cases e <;> cases eq
  rename_i a b
  obtain ⟨⟨j,dom⟩,⟨k,cod⟩⟩ := h a b rfl
  exact ⟨⟨j,dom.weak closed d⟩,k,cod.weakN closed
    (LiftCtx.succ (d := .cdecl a) (LiftCtx.one (d := d)))⟩

theorem Parts.fill (h : Parts t s U (d :: Γ) e) (arg : Parts t s U Γ x)
    (closed : EnvClosed t.visible t.equations) (fits : Revision.Supplies t U s Γ x d) :
    Parts t s U Γ (e.inst x) := by
  intro X Y eq
  cases e with
  | bvar i =>
    cases i with
    | zero =>
      rw [Expr.inst_bvar_self,Expr.liftN_zero] at eq
      exact arg _ _ eq
    | succ i => rw [Expr.inst_bvar_succ] at eq; cases eq
  | forallE a b =>
    cases eq
    obtain ⟨⟨j,dom⟩,⟨k,cod⟩⟩ := h a b rfl
    exact ⟨⟨j,dom.supply closed fits .zero⟩,k,
      cod.supply closed fits (InstCtx.succ (d := .cdecl a) InstCtx.zero)⟩
  | _ => cases eq

theorem Parts.levels (h : Parts t s U [] e) (quiet : ProjectionFree.Inactive t)
    (good : ∀ u ∈ ls, u.WF V) : Parts t s V [] (e.instL ls) := by
  intro X Y eq
  cases e <;> cases eq
  rename_i a b
  obtain ⟨⟨j,dom⟩,⟨k,cod⟩⟩ := h a b rfl
  exact ⟨⟨j.inst ls,ProjectionFree.specialize quiet good dom⟩,k.inst ls,
    ProjectionFree.specialize quiet good cod⟩

theorem Parts.outside (h : Parts t s U [] e) (closed : EnvClosed t.visible t.equations)
    (bound : e.ClosedN 0) (Γ : List LocalDecl) : Parts t s U Γ e := by
  induction Γ with
  | nil => exact h
  | cons d _ ih =>
    have step := ih.shift closed d
    rwa [Expr.lift,bound.liftN_eq (Nat.le_refl 0)] at step

theorem Parts.grow (h : Parts t s U Γ e) (more : Revision.Grows t u) : Parts u s U Γ e := by
  intro a b eq
  obtain ⟨⟨j,p⟩,⟨k,q⟩⟩ := h a b eq
  exact ⟨⟨j,p.weakenTheory more⟩,k,q.weakenTheory more⟩

def Values (t : Theory) (s : DefinitionSafety) (U : Nat) (Γ : List LocalDecl) :=
  ∀ i value type, LocalValLookup Γ i value type → Parts t s U Γ value

theorem Values.extend (h : Values t s U Γ) (closed : EnvClosed t.visible t.equations)
    (d : LocalDecl) (newValue : ∀ A v, d = .ldecl A v → Parts t s U Γ v) :
    Values t s U (d::Γ) := by
  intro i val ty entry
  cases entry with
  | zero => exact (newValue _ _ rfl).shift closed _
  | succ old => exact (h _ _ _ old).shift closed _

theorem Values.plain (terms : List Expr) : Values t s U (terms.map .cdecl) := by
  suffices ∀ i v ty, LocalValLookup (terms.map LocalDecl.cdecl) i v ty → False by
    exact fun i v ty found => (this i v ty found).elim
  induction terms with
  | nil => intro _ _ _ h; cases h
  | cons _ _ ih => intro _ _ _ h; cases h with | succ old => exact ih _ _ _ old

/-- Only references that the current theory may unfold and equations
it may compute with require a formation witness. -/
structure Signature (t : Theory) (s : DefinitionSafety) : Prop where
  definition : ∀ ⦃name ci v⦄, t.visible.lookup name = some ci → constAllowed s ci →
    ci.deltaValue? = some v → ∀ ⦃U⦄ ⦃ls : List VLevel⦄, (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars →
      Parts t s U [] (v.instL ls)
  equation : ∀ ⦃df⦄, t.equations df → eqAllowed s df →
    ∀ ⦃U⦄ ⦃ls : List VLevel⦄, (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
      Parts t s U [] (df.lhs.instL ls) ∧ Parts t s U [] (df.rhs.instL ls)


theorem endpoints (closed : EnvClosed t.visible t.equations) (known : Signature t s)
    (judgment : Derives t U s Γ x y C) (ctx : Values t s U Γ) :
    Parts t s U Γ x ∧ Parts t s U Γ y := by
  induction judgment with
  | bvar | sortDF | constDF | appDF | lamDF | letDF | projDF =>
    constructor <;> intro _ _ impossible <;> cases impossible
  | symm _ ih => exact (ih ctx).symm
  | trans _ _ left right => exact ⟨(left ctx).1,(right ctx).2⟩
  | forallEDF domain body =>
    constructor
    · rintro _ _ equality
      cases equality
      exact ⟨⟨_,.trans domain (.symm domain)⟩,_,.trans body (.symm body)⟩
    · rintro _ _ equality
      cases equality
      exact ⟨⟨_,.trans (.symm domain) domain⟩,_,
        change closed domain (.trans (.symm body) body)⟩
  | defeqDF _ _ _ terms => exact terms ctx
  | @beta Γ A e v B _ typed body arg =>
    refine ⟨?_,?_⟩
    · intro _ _ impossible; cases impossible
    · exact (body (ctx.extend closed (.cdecl A) (by nofun))).1.fill (arg ctx).1 closed typed
  | eta _ fn =>
    refine ⟨?_,(fn ctx).1⟩
    intro _ _ impossible
    cases impossible
  | proofIrrel _ _ _ _ left right | unique _ _ _ _ left right _ =>
    exact ⟨(left ctx).1,(right ctx).1⟩
  | delta found legal unfolds _ _ levels size =>
    have before := known.definition found legal unfolds levels size
    have old := closed.value_closed found unfolds
    refine ⟨?_,before.outside closed (old.instL _) _⟩
    intro _ _ impossible
    cases impossible
  | extra registered legal _ _ _ levels size =>
    obtain ⟨a,b⟩ := known.equation registered legal levels size
    obtain ⟨left,right,_⟩ := closed.eqn_closed registered
    exact ⟨a.outside closed (left.instL _) _,b.outside closed (right.instL _) _⟩
  | bvarZeta lookup =>
    refine ⟨?_,ctx _ _ _ lookup⟩
    intro _ _ impossible
    cases impossible
  | @zeta Γ A v body B typed _ arg underBinder =>
    have given := (arg ctx).1
    have inside := ctx.extend closed (.ldecl A v) (by intro _ _ eq; cases eq; exact given)
    refine ⟨?_,(underBinder inside).1.fill given closed typed⟩
    intro _ _ impossible
    cases impossible
  | natLitDF _ _ ctor | strLitDF _ _ _ ctor =>
    refine ⟨?_,(ctor ctx).1⟩
    intro _ _ impossible
    cases impossible
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ proj field =>
    exact ⟨(proj ctx).1,(field ctx).1⟩
  | structEta _ _ _ _ _ _ _ _ value application =>
    exact ⟨(value ctx).1,(application ctx).1⟩

theorem telescope (closed : EnvClosed t.visible t.equations) (known : Signature t s)
    {ds terms : List Expr}
    (judgment : Derives t U s (terms.map .cdecl) x (Expr.forallTel ds B) C) :
    (Revision.familyJ t s).TelWF U terms ds ∧
    ∃ T, Derives t U s ((ds.reverse ++ terms).map .cdecl) B B T := by
  induction ds generalizing terms x C with
  | nil => exact ⟨by trivial,C,.trans (.symm judgment) judgment⟩
  | cons d ds ih =>
    obtain ⟨domain,_,rest⟩ := (endpoints closed known judgment (Values.plain terms)).2
      d (Expr.forallTel ds B) rfl
    obtain ⟨tail,last⟩ := ih (terms := d::terms) rest
    refine ⟨⟨domain,tail⟩,?_⟩
    rwa [List.reverse_cons,List.append_assoc,List.singleton_append]

end Mettapedia.Languages.Lean.Spec.RevisionProducts
