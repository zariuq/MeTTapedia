module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyLevels
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderAlignment

/-!
# A public header over a mixed library

The displayed parameter and family binders have the same order as
the staged reference telescope. The name environment that prints
parameters skips all earlier family binders. The environment used
for conversion keeps them. Their difference is the exact number of
earlier public families.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean.Spec
open CoreReadback (Book)
open FamilyFormation
open FieldIndices (Scope)
open Articles (Judged)
open Files (Names Issued)
open FormationSpine (Header Ready enter)
open GuardedPremises (Facts)
open ReadbackScope (Reads)
open UnseenValues (expr)
open MixedReadback (Correspondence)
open ProductFormation (signature)
open FamilyDomains (staged Uniform)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace FamilyReading

noncomputable section

variable {N : Type} {U : Nat} {R : Book N U}
    {D : ReadbackScope.Reader N U R.names} {Ω Δ : List (Ty H Empty)}
    {hs : Facts Judged (Names N) Ω} {env src : Scope (Names N) Ω}
    {Γ xs ps : List Expr} {ts : List InductiveType} {n : Nat}
    {h : Header (Names N) Ω Δ} {P : Name → Prop}

def atMembers : {Ω Δ : List (Ty H Empty)} → Header (Names N) Ω Δ →
    Scope (Names N) Ω → Scope (Names N) Δ
  | _,_,.stop,env => env
  | _,_,.parameter _ h,env | _,_,.former _ h,env => atMembers h env.push

inductive Layout (U : Nat) (P : Name → Prop) : {Ω Δ : List (Ty H Empty)} →
    Scope (Names N) Ω → Header (Names N) Ω Δ → List Expr → List InductiveType → Prop
  | stop {Ω : List (Ty H Empty)} (env : Scope (Names N) Ω) : Layout U P env .stop [] []
  | parameter {Ω Δ : List (Ty H Empty)} {env : Scope (Names N) Ω} {h : Header (Names N) (expr :: Ω) Δ}
      {a} {A : Expr} {xs : List Expr} {ts : List InductiveType} : Reads U P env a A → Layout U P env.push h xs ts →
      Layout U P env (.parameter a h) (A::xs) ts
  | former {Ω Δ : List (Ty H Empty)} {env : Scope (Names N) Ω} {h : Header (Names N) (expr :: Ω) Δ}
      {a} {n : Nat} {xs : List Expr} {ts : List InductiveType} (ty : InductiveType) : Reads U P env a ((signature ty).liftN n) →
      Layout U P env.push h xs ts →
      Layout U P env (.former a h) ((signature ty).liftN n :: xs) (ty::ts)

def Scoped (U : Nat) (P : Name → Prop) (x : Expr) := x.LevelWF U ∧ x.NamesIn P

theorem formers (gap : ScopeShift.Gap src env n 0) (scope : ∀ ty ∈ ts, Scoped U P (signature ty))
    (encoded : PublicHeader.formers src ts = some ⟨Δ,h⟩) :
    Layout U P env h (staged n ts) ts ∧
    ScopeShift.Gap (HeaderScope.push h src) (atMembers h env) (n+ts.length) 0 := by
  induction ts generalizing Ω Δ n with
  | nil =>
    rw [PublicHeader.formers] at encoded
    cases encoded
    exact ⟨.stop _,gap⟩
  | cons ty ts ih =>
    rw [PublicHeader.formers] at encoded
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at encoded
    obtain ⟨_,atHead,⟨_,tail⟩,atTail,eq⟩ := encoded
    cases eq
    obtain ⟨wf,names⟩ := scope _ List.mem_cons_self
    obtain ⟨later,distance⟩ :=
      ih (HeaderAlignment.later gap) (fun _ m => scope _ (.tail _ m)) atTail
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm n]
    exact ⟨.former ty ⟨(Expr.levelWF_liftN ..).mpr wf,(Expr.namesIn_liftN ..).mpr names,
      (gap.write _).trans atHead⟩ later,distance⟩

theorem parameters (inputs : ∀ a ∈ ps, Scoped U P a)
    (scope : ∀ ty ∈ ts, Scoped U P (signature ty))
    (encoded : PublicHeader.write env ps ts = some ⟨Δ,h⟩) :
    Layout U P env h (ps ++ staged 0 ts) ts ∧
    ScopeShift.Gap (HeaderScope.push h env) (atMembers h env) ts.length 0 := by
  induction ps generalizing Ω Δ with
  | nil =>
    have pair := formers (HeaderAlignment.no_gap env) scope encoded
    rw [Nat.zero_add] at pair
    exact pair
  | cons A ps ih =>
    rw [PublicHeader.write] at encoded
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at encoded
    obtain ⟨_,atHead,⟨_,tail⟩,atTail,eq⟩ := encoded
    cases eq
    obtain ⟨wf,names⟩ := inputs _ List.mem_cons_self
    obtain ⟨later,distance⟩ := ih (fun _ m => inputs _ (.tail _ m)) atTail
    exact ⟨.parameter ⟨wf,names,atHead⟩ later,distance⟩

theorem Layout.context (layout : Layout U R.names env h xs ts) (ctx : Context R env hs Γ)
    (typed : (Revision.familyJ R.theory R.safety).TelWF U Γ xs) :
    Context R (atMembers h env) (enter h hs) (xs.reverse ++ Γ) := by
  induction layout generalizing Γ with
  | stop => exact ctx
  | parameter read _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    obtain ⟨⟨_,head⟩,tail⟩ := typed
    exact ih (ctx.bind read head) tail
  | former _ read _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    obtain ⟨⟨_,head⟩,tail⟩ := typed
    exact ih (ctx.former read head) tail

theorem Layout.issue (layout : Layout U R.names env h xs ts) (ctx : Context R env hs Γ)
    (book : MixedReadback.Forward R) (closed : EnvClosed R.theory.visible R.theory.equations)
    {v : VLevel} (wf : v.WF U) (typed : (Revision.familyJ R.theory R.safety).TelWF U Γ xs)
    (uniform : Uniform U v ts) : Ready (Issued R.old) h hs (env.universeAt v) := by
  induction layout generalizing Γ with
  | stop => exact trivial
  | parameter read _ ih =>
    obtain ⟨⟨u,head⟩,later⟩ := typed
    exact ⟨ctx.issue_domain book closed read ⟨u,head⟩,ih (ctx.bind read head) later uniform⟩
  | former ty read _ ih =>
    obtain ⟨⟨u,head⟩,later⟩ := typed
    have raw := read
    rw [signature,ProductFormation.shift_telescope] at raw
    obtain ⟨equal,rest⟩ := List.forall_mem_cons.mp uniform
    exact ⟨ctx.issue_domain book closed read ⟨u,head⟩,
      ((ctx.forward_levels book).arity wf raw).mpr equal,ih (ctx.former read head) later rest⟩

theorem Layout.ready (layout : Layout U R.names env h xs ts) (ctx : Context R env hs Γ)
    (book : Correspondence R D) (closed : EnvClosed R.theory.visible R.theory.equations)
    {v : VLevel} (wf : v.WF U) :
    Ready (Issued R.old) h hs (env.universeAt v) ↔
      (Revision.familyJ R.theory R.safety).TelWF U Γ xs ∧ Uniform U v ts := by
  refine ⟨?_,fun h => layout.issue ctx book.forward closed wf h.1 h.2⟩
  induction layout generalizing Γ with
  | stop => simp [Block.Judgment.TelWF,Uniform]
  | parameter read _ ih =>
    rintro ⟨ok,tail⟩
    obtain ⟨u,typed⟩ := (ctx.formation book closed read).mp ok
    obtain ⟨later,uniform⟩ := ih (ctx.bind read typed) tail
    exact ⟨⟨⟨u,typed⟩,later⟩,uniform⟩
  | former ty read _ ih =>
    rintro ⟨ok,levelEq,tail⟩
    obtain ⟨u,typed⟩ := (ctx.formation book closed read).mp ok
    obtain ⟨later,uniform⟩ := ih (ctx.former read typed) tail
    rw [signature,ProductFormation.shift_telescope] at read
    have common := ((ctx.universes book).arity wf read).mp levelEq
    exact ⟨⟨⟨u,typed⟩,later⟩,List.forall_mem_cons.mpr ⟨common,uniform⟩⟩

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
