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

/-- First determine whether there is an answer. Only a successful
answer can introduce further questions, and those can depend on it. -/
theorem followed {u : Suggestions → Option A} (hu : Supported u)
    (k : A → Suggestions → Option B) (hk : ∀ a, Supported (k a)) :
    Supported (fun h => (u h).bind fun a => k a h) := by
  intro f
  obtain ⟨xs,first⟩ := hu f
  cases found : u f with
  | none =>
    refine ⟨xs,fun g agree => ?_⟩
    simp [first g agree,found]
  | some a =>
    obtain ⟨ys,next⟩ := hk a f
    refine ⟨xs ++ ys,fun g agree => ?_⟩
    simp only [first g (fun q mem => agree q (List.mem_append_left _ mem)),found,Option.bind_some]
    exact next g (fun q mem => agree q (List.mem_append_right _ mem))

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

theorem collection_support (s : Scope n) (x : Mettapedia.OSLF.MeTTaIL.Syntax.Pattern) :
    Supported (fun h => collectionHint e h s x) := by
  cases x <;> try exact fixed _
  rename_i kind fields rest
  intro f
  let xs := fields.findSome? (expression e s.names)
  refine ⟨xs.toList.map (fun x => ⟨n,s.context,x⟩), fun g agree => ?_⟩
  have same : ∀ t, xs = some t → f s.context t = g s.context t := by
    intro t ht
    apply agree ⟨n,s.context,t⟩
    simp [ht]
  unfold collectionHint
  cases h : fields.findSome? (expression e s.names) with
  | none => simp [bind,Option.bind,h]
  | some t => simp [bind,Option.bind,h,same t h]

theorem operand_support (s : Scope n) (x y) :
    Supported (fun h => operands e h s x y) := by
  cases l : expression e s.names x <;> cases r : expression e s.names y <;>
    simp only [operands,l,r]
  · exact combine (collection_support e s x) (collection_support e s y) fun a b => do
      let ty ← a <|> b
      return (← expressionAt e (some ty) s.names x, ← expressionAt e (some ty) s.names y)
  · rename_i b
    intro f
    refine ⟨[⟨n,s.context,b⟩],fun g same => ?_⟩
    have eq : f s.context b = g s.context b := same _ List.mem_cons_self
    simp only [eq]
  · rename_i a
    intro f
    refine ⟨[⟨n,s.context,a⟩],fun g same => ?_⟩
    have eq : f s.context a = g s.context a := same _ List.mem_cons_self
    simp only [eq]
  · exact fixed _

theorem patterns (s : Scope n) (k ends x y) :
    Supported (fun h => comparePatterns e ds h s k ends x y) := by
  cases ends with
  | none =>
    exact followed (operand_support e s x y)
      (fun p h => comparison ds h s k none p.1 p.2) (fun p => compared s _ _ p.1 p.2)
  | some pair =>
    obtain ⟨a,b⟩ := pair
    cases l : comparedTerm e s (some a) x <;> cases r : comparedTerm e s (some b) y <;>
      simp only [comparePatterns,l,r,bind,Option.bind]
    all_goals first | exact fixed _ | exact compared s _ _ _ _

theorem under_scope (k ends x y) (bs : List TypeExpr) (s : Scope n) :
    Supported (fun h => below e ds h k ends x y bs s) := by
  induction bs generalizing n with
  | nil =>
    exact mapped (B := Option (Branch ds n)) (patterns (ds := ds) e s k ends x y)
      (fun answer => do return Guard.ask (← answer))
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

theorem perMember_supported (ys : List String) (s : Scope n)
    {read : Suggestions → {k : Nat} → Scope k → Option (Branch ds k)}
    (ok : ∀ {k} (s : Scope k), Supported (fun h => read h s)) :
    Supported (fun h => perMember ds ys s (read h)) := by
  induction ys generalizing n with
  | nil => exact followed (ok s) (fun b _ => some fun _ => @b) fun _ => fixed _
  | cons y ys ih =>
    unfold perMember
    cases s.names y with
    | none => exact fixed none
    | some v =>
      cases v <;> try exact fixed none
      rename_i i
      dsimp only [bind]
      cases collElement? (s.context.lookup i) with
      | none => exact fixed none
      | some row =>
        obtain ⟨k,a⟩ := row
        cases k <;> try exact fixed none
        simp only [Option.bind_some]
        intro f
        obtain ⟨qs,h⟩ := ih (s.value y a) f
        refine ⟨qs,fun g same => ?_⟩
        have eq := h g same
        dsimp only at eq ⊢
        rw [eq]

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
      obtain ⟨qs,h⟩ := perMember_supported ((LocalReplies.inside c x p).filter (0 < s.tests ·))
        (s.bind (some x) a) (read := fun h _ s => premise e ds h s p) (fun s => ih s) f
      refine ⟨qs,fun g same => ?_⟩
      simp only [premise,value,bind,Option.bind_some,h g same]

theorem boundary (s : Scope n) (goal : ParametricDecode.Goal) :
    Supported (fun h => result e ds h s goal) := by
  cases goal with
  | judgment => exact fixed _
  | rewriting x y => exact patterns e s (.holds .step) none x y
  | equation x y => exact patterns e s (.holds .equation) none x y

private theorem finite_clause (r : Site) : Supported (fun h => openClause e ds h r) := by
  cases item : clause r.statement with
  | none => simpa [openClause,item] using fixed (none : Option (Scheme ds))
  | some c =>
    cases scope : parameters e c.arguments with
    | none => simpa [openClause,item,scope] using fixed (none : Option (Scheme ds))
    | some p =>
      have first := series (ds := ds) (ps := c.premises) e (fun q _ => branch e q) (c.scope p)
      have last := boundary (ds := ds) e (c.scope p) c.outcome
      simp only [openClause,item,scope,bind,Option.bind_some]
      exact combine (C := Option (Scheme ds)) first last (fun ps g => do
        return ⟨p.size,p.context,← ps,← g⟩)

theorem finite (r : Site) : Supported (fun h => lower e ds h r) := by
  cases located : e.atPosition (some r.afterObjects) with
  | none => simpa [lower,located] using fixed (none : Option (Scheme ds))
  | some current => simpa [lower,located] using finite_clause (ds := ds) current r

end Advice

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
