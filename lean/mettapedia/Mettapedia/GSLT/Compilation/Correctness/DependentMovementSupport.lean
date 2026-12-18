module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementReading

/-!
# Finite support of dependent endpoint inference

A suggestion supplies a type at a particular term and local context.
It can be an arbitrary function. Reading a finite declaration observes
that function on a finite set of questions. The same set accounts for
a failed suggestion on one side of an equation before the other side
is tried.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

namespace Advice

open MovementTelescopes (Site Origin)
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open ParametricDecode (Hypothesis)


structure Question where
  size : Nat
  context : Context size
  subject : Term size
  deriving DecidableEq

def Agrees (f g : Suggestions) (xs : List Question) :=
  ∀ x ∈ xs, f x.context x.subject = g x.context x.subject

variable {A B : Type}

def Supported (read : Suggestions → A) :=
  ∀ f : Suggestions, ∃ xs : List Question, ∀ g : Suggestions, Agrees f g xs → read g = read f

theorem fixed (x : A) : Supported (fun _ => x) := fun _ => ⟨[],fun _ _ => rfl⟩

theorem combine {u : Suggestions → A} {v : Suggestions → B}
    (hu : Supported u) (hv : Supported v) {C : Type} (f : A → B → C) :
    Supported (fun h => f (u h) (v h)) := by
  intro h
  obtain ⟨xs,one⟩ := hu h
  obtain ⟨ys,two⟩ := hv h
  exact ⟨xs ++ ys,fun k same => congrArg₂ f (one k
    (fun q mem => same q (List.mem_append_left _ mem)))
    (two k (fun q mem => same q (List.mem_append_right _ mem)))⟩

theorem mapped {read : Suggestions → A} (valid : Supported read) (f : A → B) :
    Supported (fun h => f (read h)) := by
  intro h
  obtain ⟨qs,yes⟩ := valid h
  exact ⟨qs,fun g same => congrArg f (yes g same)⟩

theorem pair (Γ : Context n) (x y : Term n) (f g : Suggestions)
    (same : Agrees f g [⟨n,Γ,x⟩,⟨n,Γ,y⟩]) :
    g Γ x = f Γ x ∧ g Γ y = f Γ y :=
  ⟨(same _ List.mem_cons_self).symm,(same _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm⟩

variable (e : Entry)

theorem compared (s : Scope n) (k ends) (x y : Term n) :
    Supported (fun h => comparison ds h s k ends x y) := by
  intro f
  refine ⟨[⟨_,s.context,x⟩,⟨_,s.context,y⟩],fun g same => ?_⟩
  obtain ⟨a,b⟩ := pair s.context x y f g same
  cases k with
  | holds r => cases r <;> cases ends <;> simp [comparison,a,b]
  | _ => cases ends <;> simp [comparison,a,b]

theorem under_scope (k ends x y) (bs : List TypeExpr) (s : Scope n) :
    Supported (fun h => below e ds h k ends x y bs s) := by
  induction bs generalizing n with
  | nil =>
    cases l : expression e s.names x with
    | none => simpa [below,l] using fixed (none : Option (Branch ds n))
    | some a =>
      cases r : expression e s.names y with
      | none => simpa [below,l,r] using fixed (none : Option (Branch ds n))
      | some b =>
        intro f
        obtain ⟨qs,h⟩ := compared (ds := ds) s k ends a b f
        refine ⟨qs,fun g same => ?_⟩
        simp only [below,l,r,bind,Option.bind_some,h g same]
  | cons a rest ih =>
    cases domain : s.sort a with
    | none => simpa [below,domain] using fixed (none : Option (Branch ds n))
    | some t =>
      intro f
      obtain ⟨qs,h⟩ := ih (s.bind none t) f
      refine ⟨qs,fun g same => ?_⟩
      simp only [below,domain,bind,Option.bind_some,h g same]

def Local (ds : Signature) (p : Hypothesis TypeExpr) :=
  ∀ {n} (s : Scope n), Supported (fun h => premise e ds h s p)

theorem series {ps : List (Hypothesis TypeExpr)} (ok : ∀ p ∈ ps, Local e ds p)
    (s : Scope n) : Supported (fun h => premises e ds h s ps) := by
  induction ps with
  | nil => exact fixed _
  | cons p ps ih =>
    have first := ok p List.mem_cons_self s
    have later := ih (fun q h => ok q (List.mem_cons_of_mem _ h))
    exact combine (C := Option (Branch ds n)) first later (fun a b => do return together [← a,← b])

theorem branch (p : Hypothesis TypeExpr) : Local e ds p := by
  induction p using Movements.move.induct with
  | case1 => intro n s; exact fixed _
  | case2 x a body ih =>
    intro n s
    cases domain : s.sort a with
    | none => simpa [premise,domain] using fixed (none : Option (Branch ds n))
    | some t =>
      intro f
      obtain ⟨qs,h⟩ := series e ih (s.bind (some x) t) f
      refine ⟨qs,fun g same => ?_⟩
      simp only [premise,domain,bind,Option.bind_some,h g same]
  | case3 fact body ih =>
    intro n s f
    obtain ⟨qs,h⟩ := series e ih s f
    refine ⟨qs,fun g same => ?_⟩
    simp only [premise,h g same]
  | case4 => intro n s; exact under_scope e _ _ _ _ _ _
  | case5 x t =>
    intro n s
    cases v : s.names x with
    | none => simpa [premise,v] using fixed (none : Option (Branch ds n))
    | some a =>
      cases expr : expression e s.names t with
      | none => simpa [premise,v,expr] using fixed (none : Option (Branch ds n))
      | some b =>
        intro f
        refine ⟨[⟨_,s.context,a⟩,⟨_,s.context,b⟩],fun g same => ?_⟩
        obtain ⟨hx,hy⟩ := pair s.context a b f g same
        simp only [premise,v,expr,bind,Option.bind_some,hx,hy]
  | case6 c x p ih =>
    intro n s
    cases value : s.collection c with
    | none => simpa [premise,value] using fixed (none : Option (Branch ds n))
    | some row =>
      obtain ⟨xs,k,a⟩ := row
      intro f
      obtain ⟨qs,h⟩ := ih (s.bind (some x) a) f
      refine ⟨qs,fun g same => ?_⟩
      simp only [premise,value,bind,Option.bind_some,h g same]

theorem boundary (s : Scope n) (goal : ParametricDecode.Goal) :
    Supported (fun h => result e ds h s goal) := by
  cases goal with
  | judgment => exact fixed _
  | rewriting x y | equation x y =>
    cases l : expression e s.names x with
    | none => simpa [result,l] using fixed (none : Option (Goal ds n))
    | some a =>
      cases r : expression e s.names y with
      | none => simpa [result,l,r] using fixed (none : Option (Goal ds n))
      | some b =>
        simp only [result,l,r,bind,Option.bind_some]
        exact compared s _ _ a b

private theorem finite_clause (r : Site) : Supported (fun h => openClause e ds h r) := by
  cases item : clause r.statement with
  | none => simpa [openClause,item] using fixed (none : Option (Scheme ds))
  | some c =>
    cases scope : parameters e c.arguments with
    | none => simpa [openClause,item,scope] using fixed (none : Option (Scheme ds))
    | some p =>
      let s : Scope p.size := ⟨p.context,p.names,p.sorts⟩
      have first := series (ds := ds) (ps := c.premises) e (fun q _ => branch e q) s
      have last := boundary (ds := ds) e s c.outcome
      simp only [openClause,item,scope,bind,Option.bind_some]
      exact combine (C := Option (Scheme ds)) first last (fun ps g => do return ⟨p.size,p.context,← ps,← g⟩)

theorem finite (r : Site) : Supported (fun h => lower e ds h r) := by
  cases located : e.atPosition (some r.afterObjects) with
  | none => simpa [lower,located] using fixed (none : Option (Scheme ds))
  | some current => simpa [lower,located] using finite_clause (ds := ds) current r

end Advice

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Advice.finite
