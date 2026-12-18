module

public import Mettapedia.Languages.MeTTa.Relay.InductionPrinciple
public import Mettapedia.Languages.MeTTa.Relay.TransparentComparison

/-!
# Discharging a local induction operation

An open program using induction is checked in a local context. The
operation has the generated type of a particular admitted family. We
abstract it again before leaving the context. A closed computation
requires a realizer, not just a declaration of the family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.InductionClient

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open InductionArticle SignatureFormation InductionPrinciple
open TelescopeAbstraction

variable {Q : Rules Tower.Head} {m n : Nat} {s t : Frame}

theorem close_written {Γ : Ctx Tower.Head n} {a A : Tm Tower.Head n}
    (levels : LevelModel Q Nat) (ok : CtxFormed Q Γ)
    (ty : IsType Q Γ A) (program : Typed Q Γ a A) :
    Typed Q .nil (closeTerm Γ a) (closeType Γ A) := by
  induction ok with
  | nil => exact program
  | snoc prior h ih =>
    obtain ⟨_,u,x⟩ := h
    obtain ⟨_,v,y⟩ := ty
    obtain ⟨_,join⟩ := levels.join_exists u v
    have form := Derivable.piForm x u y v join
    exact ih ⟨_,(levels.join_level join).1,form⟩
      (.lamIntro form (levels.join_level join).1 program)

structure Request where
  family : Article
  level : Nat

/-- User names have one string component. A generated operation uses
a different name constructor and is checked for freshness too. -/
def Request.key (q : Request) : DeclName := .num q.family.name q.level

inductive Local (Q : Rules Tower.Head) (s : Frame) (q : Request) : Frame → Prop where
  | intro {D : Term 0} {T : Tm Tower.Head s.size} :
      resolve s.names q.key = none →
      principle q.family q.level = some D → read s.names D = some T →
      IsType Q s.context T → Local Q s q (s.add q.key T)

variable {q : Request}

theorem Local.extension (ok : Local Q s q t) : Extension s t := by
  cases ok with
  | intro fresh _ _ _ => exact .add _ fresh _

theorem Local.formed (ok : Local Q s q t) (good : CtxFormed Q s.context) :
    CtxFormed Q t.context := by
  cases ok with
  | intro _ _ _ ty => exact .snoc good ty

theorem Local.bound (ok : Local Q s q t) :
    ∃ D, principle q.family q.level = some D ∧ Declared t q.key D := by
  cases ok with
  | intro fresh generated stored _ => exact ⟨_,generated,.add fresh stored⟩

/-- A request must be tied to the exact admitted row, not just
a family of the same name or arity. -/
inductive Scope (Q : Rules Tower.Head) (ds : List Item) :
    Frame → List Request → Frame → Prop where
  | nil {s : Frame} : Scope Q ds s [] s
  | cons {s t v : Frame} {q : Request} {qs : List Request} :
      Item.family q.family ∈ ds → Local Q s q t →
      Scope Q ds t qs v → Scope Q ds s (q::qs) v

variable {ds : List Item} {qs : List Request}

theorem Scope.extension (ok : Scope Q ds s qs t) : Extension s t := by
  induction ok with
  | nil => exact .start _
  | cons _ step _ ih => exact step.extension.trans ih

theorem Scope.formed (ok : Scope Q ds s qs t) (good : CtxFormed Q s.context) :
    CtxFormed Q t.context := by
  induction ok with
  | nil => exact good
  | cons _ step _ ih => exact ih (step.formed good)

theorem Scope.lookup (ok : Scope Q ds s qs t) (inside : q ∈ qs) :
    Item.family q.family ∈ ds ∧ ∃ T, principle q.family q.level = some T ∧ Declared t q.key T := by
  induction ok with
  | nil => contradiction
  | cons member step rest ih =>
    rcases List.mem_cons.mp inside with rfl | later
    · obtain ⟨_,result,found⟩ := step.bound
      exact ⟨member,_,result,found.kept rest.extension⟩
    exact ih later

/-- This type of certificate retains the signature, including the
proof that each family and all its constructors were formed together. -/
structure Review (Q : Rules Tower.Head) (ds : List Item) (qs : List Request)
    (clients : List Claim) where
  base : Frame
  context : Frame
  loaded : Library Q Frame.empty ds base
  bound : Scope Q ds base qs context
  use : ∀ c ∈ clients, Supported Q context c

variable {clients : List Claim} (a : Review Q ds qs clients)

theorem Review.formed (levels : LevelModel Q Nat) : CtxFormed Q a.context.context :=
  a.bound.formed (a.loaded.formed levels .nil)

/-- A checked client yields an actual closed function in the original
theory. It has not enlarged the theory with any new constants. -/
theorem Review.discharge (levels : LevelModel Q Nat) {c : Claim} (inside : c ∈ clients) :
    ∃ B w, read a.context.names c.type.erase = some B ∧ read a.context.names c.term.erase = some w ∧
      Typed Q .nil (closeTerm a.context.context w) (closeType a.context.context B) := by
  obtain ⟨B,w,u,got,term,ty,hu,prog⟩ := a.use c inside
  exact ⟨_,_,erase_resolution _ _ _ got,erase_resolution _ _ _ term,
    close_written levels (a.formed levels) ⟨u,hu,ty.erase⟩ prog.erase⟩

/-- Application of the closed program, not just substitution into
its body, at a dependent assignment of its arguments. -/
theorem apply_typed {Γ : Ctx Tower.Head n} {Δ : Ctx Tower.Head m}
    {σ : Sub Tower.Head n m} {A : Tm Tower.Head n} {f : Tm Tower.Head m}
    (env : SubstMor Q Γ Δ σ) (funTy : Typed Q Δ f (liftClosed (closeType Γ A))) :
    Typed Q Δ (applyClosed Γ σ f) (subst σ A) := by
  induction Γ with
  | nil => simpa only [applyClosed,closeType,subst_empty] using funTy
  | snoc prior domain ih =>
    have prev : SubstMor Q prior Δ (fun i => σ i.succ) := by
      intro i
      simpa only [Ctx.lookup_snoc_succ,subst_prior] using env i.succ
    have function := ih prev funTy
    have arg := env 0
    simp only [Ctx.lookup_snoc_zero,subst_prior] at arg
    have used := Derivable.appElim function arg
    simpa only [applyClosed,subst,subst_open] using used

/-- Linking a client at any dependent assignment is well typed before
execution. Beta steps alone reach the simultaneous substitution. -/
theorem Review.link (levels : LevelModel Q Nat) {c : Claim} (inside : c ∈ clients)
    {Δ : Ctx Tower.Head m} {σ : Sub Tower.Head a.context.size m}
    (env : SubstMor Q a.context.context Δ σ) :
    ∃ B w, read a.context.names c.type.erase = some B ∧ read a.context.names c.term.erase = some w ∧
      Typed Q Δ (applyClosed a.context.context σ (liftClosed (closeTerm a.context.context w)))
        (subst σ B) ∧
      BetaSteps (applyClosed a.context.context σ (liftClosed (closeTerm a.context.context w)))
        (subst σ w) := by
  obtain ⟨B,w,rB,rw,h⟩ := a.discharge levels inside
  refine ⟨B,w,rB,rw,apply_typed env ?_,applyClosed_beta _ _ _⟩
  exact h.rename (ρ := Fin.elim0) (by intro i; exact i.elim0)

open TransparentComparison

abbrev Supply := List (DeclName × ATm Tower.Head 0)

/-- Values are supplied in signature order, including the subsequent
local principles. Check the names, not merely the length or types. -/
def Supplies (s : Frame) (vs : Supply) (σ : ATm.ASub Tower.Head s.size 0) : Prop :=
  vs.length = s.size ∧ ∀ i, ∃ name,
    vs.reverse[i.val]? = some (name,σ i) ∧ resolve s.names name = some (.var i)

def reading {s : Frame} (σ : ATm.ASub Tower.Head s.size 0) : Reading s :=
  ⟨0,.nil,ATm.eraseSub σ⟩

/-- At one concrete interpretation, the two closed clients agree.
This does not confer any global computation equations on another
interpretation with the same types. -/
structure InstanceAt (Q : Rules Tower.Head) (ds : List Item) (qs : List Request)
    (vs : Supply) (c : Comparison) where
  review : Review Q ds qs [⟨c.type,c.left⟩,⟨c.type,c.right⟩]
  values : ATm.ASub Tower.Head review.context.size 0
  named : Supplies review.context vs values
  typed : ASubstMor Q review.context.context .nil values
  result : Agrees Q review.context (reading values) c

def linked {k : Nat} (Γ : Ctx Tower.Head k) (σ : Sub Tower.Head k 0)
    (w : Tm Tower.Head k) := applyClosed Γ σ (liftClosed (closeTerm Γ w))

theorem InstanceAt.agreement {vs : Supply} {c : Comparison}
    (i : InstanceAt Q ds qs vs c) (levels : LevelModel Q Nat) :
    let s := i.review.context
    let σ := ATm.eraseSub i.values
    ∃ B x y, read s.names c.type.erase = some B ∧
      read s.names c.left.erase = some x ∧ read s.names c.right.erase = some y ∧
      Typed Q .nil (linked s.context σ x) (subst σ B) ∧
      Typed Q .nil (linked s.context σ y) (subst σ B) ∧
      BetaSteps (linked s.context σ x) (subst σ x) ∧
      BetaSteps (linked s.context σ y) (subst σ y) ∧
      Equal Q .nil (subst σ x) (subst σ y) (subst σ B) := by
  obtain ⟨_,_,x,y,B,left,right,ty,h⟩ := i.result
  obtain ⟨A,u,t₁,l,typed₁,beta₁⟩ :=
    i.review.link levels (List.mem_cons_self ..) i.typed.erase
  obtain ⟨D,v,t₂,k,typed₂,beta₂⟩ :=
    i.review.link levels (List.mem_cons_of_mem _ (List.mem_cons_self ..)) i.typed.erase
  simp only [ty,left,right,Option.some.injEq] at t₁ t₂ l k
  subst A D u v
  exact ⟨B,x,y,ty,left,right,typed₁,typed₂,beta₁,beta₂,h⟩

end Mettapedia.Languages.MeTTa.Relay.InductionClient
