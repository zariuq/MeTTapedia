module

public import Mettapedia.GSLT.Core.InferenceAssumptions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.Agreement
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.BindingArguments

/-!
# Interpretations that agree up to an equation

Two interpretations of a language can send an operator to two different
terms that the receiving language proves equal. The equation is looked for
once, at formal arguments. The unrestricted test applies to all typed
arguments. The declared test also accepts a proof at the abstraction
groups specified by the source. It applies at every argument with those
binders, in every context and under any hypotheses.

A language in which the two images of every operator are equal has all these
equations. If the receiving language proves them already, they add nothing to
what it proves.

Sorts and judgments are compared as they are written. The two ends of an
equation have one sort, and no equation replaces an argument of a judgment.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.OpenAction

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand)
open Motion (Goal OpenSearch.formalLaw OpenSearch.formal_law Caller)
open IndCompiler.Contextual (Program)

/-- Two terms of one sort in a context of formal arguments. -/
structure Formal where
  size : Nat
  context : Context size
  sort : Term size
  left : Term size
  right : Term size

/-- The value of a function at a new formal argument. -/
def value {n : Nat} : Term n → Term (n+1)
  | .lam body => body
  | f => .app (rename wk f) (.var 0)

/-- Two functions of one sort at formal arguments. -/
def opened : {n : Nat} → Context n → Term n → Term n → Term n → Formal
  | _,Γ,.pi a b,u,v => opened (Γ.snoc a) b (value u) (value v)
  | n,Γ,t,u,v => ⟨n,Γ,t,u,v⟩

variable {ds : Signature} {B : Program} {e : Entry} {k : Nat}
  {f g : OpenAction ds B.root.judgments}

/-- The two images of a declared name at formal arguments. -/
def images (f g : OpenAction ds B.root.judgments) (name : DeclName) (sort : Term 0) : Formal :=
  opened .nil (expand f.symbols sort) (f.symbols name) (g.symbols name)

/-- Use an open proof at the generic fields or at their displayed
abstractions. The caller still supplies the original, unexpanded term. -/
def Formal.check (o : Formal) (B : Program) (k : Nat) (args : Arguments) (e : Entry)
    (name : DeclName) :=
  OpenSearch.formalLaw B o.context k o.sort o.left o.right ||
    match args with
    | .all => false
    | .declared =>
      let τ : Assignment o.size o.size := Arguments.slots .declared e name
      OpenSearch.formalLaw B o.context k (subst τ o.sort) (subst τ o.left) (subst τ o.right)

variable {args : Arguments}

theorem Formal.specialize {o : Formal} {name : DeclName} {n : Nat}
    {Γ : Context n} {hs : List (Call B.root.judgments n)} {σ : Assignment o.size n}
    (formed : B.root.Formed) (checked : o.check B k args e name)
    (call : Caller B.root.entry B.root.judgments o.context Γ hs σ)
    (slots : args.accepts e name σ) (q : B.Claim)
    (shape : q.val = ⟨n,Γ,hs,(Goal.equation o.sort o.left o.right).atSub σ⟩) :
    B.closed q := by
  rcases Bool.or_eq_true_iff.mp checked with direct | bound
  · obtain ⟨typed,proof⟩ := OpenSearch.formal_law formed direct call
    obtain rfl : q = ⟨_,typed⟩ := Subtype.ext shape
    exact proof
  cases args with
  | all => contradiction
  | declared =>
    let τ : Assignment o.size o.size := Arguments.slots .declared e name
    have law : OpenSearch.formalLaw B o.context k (subst τ o.sort) (subst τ o.left) (subst τ o.right) :=
      bound
    obtain ⟨typed,proof⟩ := OpenSearch.formal_law formed law call
    let r : B.Claim := ⟨_,typed⟩
    have same : IndCompiler.Contextual.Program.Shows r q := by
      unfold IndCompiler.Contextual.Program.Shows
      rw [shape]
      apply Motion.Display.agrees_complete B.root (fun _ => Iff.rfl)
        (ps := [(subst σ (subst τ o.sort),subst σ o.sort),
          (subst σ (subst τ o.left),subst σ o.left),
          (subst σ (subst τ o.right),subst σ o.right)]) rfl
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨.computation (Arguments.apply_slots slots _),
        .computation (Arguments.apply_slots slots _),.computation (Arguments.apply_slots slots _)⟩
    obtain ⟨i,agree⟩ := same
    refine Program.closed_by_use (use := .inr (.inr (.inl i,r))) (Program.display_iff.mpr agree) ?_
    intro z mem
    rw [List.mem_singleton.mp mem]
    exact proof

/-- Each judgment has one image. The images of a declared name are the same
text, or they have one sort and the receiving language proves them equal. -/
def agreeModulo (B : Program) (k : Nat) (e : Entry) (f g : OpenAction ds B.root.judgments)
    (args : Arguments := .all) : Bool :=
  (program e).profiles.all (fun p => decide (f.symbols p.1 = g.symbols p.1) ||
    decide (expand f.symbols p.2.type = expand g.symbols p.2.type) &&
      let o := images f g p.1 p.2.type
      o.check B k args e p.1) &&
  (List.finRange ds.length).all (fun i => decide (f.ports i = g.ports i))

/-- Agreement as texts is a special case. No equation has to be found. -/
theorem modulo_of_agree (same : agree e f g) : agreeModulo B k e f g args := by
  obtain ⟨names,judgments⟩ := agree_iff.mp same
  simp only [agreeModulo,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨fun p mem => .inl (names p mem),fun i _ => judgments i⟩

theorem ports_of_modulo (ok : agreeModulo B k e f g args) (i : Fin ds.length) : f.ports i = g.ports i :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_finRange i))

/-- The equations at precisely the arguments being compared. -/
def Required (B : Program) (e : Entry) (f g : OpenAction ds B.root.judgments) (q : B.Claim)
    (args : Arguments := .all) : Prop :=
  ∃ p ∈ (program e).profiles, f.symbols p.1 ≠ g.symbols p.1 ∧
    let o := images f g p.1 p.2.type
    ∃ (n : Nat) (Γ : Context n) (hs : List (Call B.root.judgments n)) (σ : Assignment o.size n),
      Caller B.root.entry B.root.judgments o.context Γ hs σ ∧ args.accepts e p.1 σ ∧
        q.val = ⟨n,Γ,hs,(Goal.equation o.sort o.left o.right).atSub σ⟩

/-- An equation found at formal arguments holds at every permitted instance. -/
theorem required_closed (formed : B.root.Formed) (ok : agreeModulo B k e f g args) {q : B.Claim}
    (needed : Required B e f g q args) : B.closed q := by
  obtain ⟨p,mem,differ,n,Γ,hs,σ,call,slots,shape⟩ := needed
  have found := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 p mem
  rcases Bool.or_eq_true_iff.mp found with same | found
  · exact (differ (of_decide_eq_true same)).elim
  exact Formal.specialize formed (Bool.and_eq_true_iff.mp found).2 call slots q shape

/-- Statements that a language proves already add nothing to it. -/
theorem adjoin_closed {E : B.Claim → Prop} (known : ∀ q, E q → B.closed q) (q : B.Claim) :
    (B.system.adjoin E).Holds q ↔ B.closed q := by
  rw [B.system.adjoin_iff E q,B.closed_iff]
  exact ⟨(InferenceTheory.Translation.id B.system).derives
    fun y given => (B.closed_iff y).mp (known y given),
    (InferenceTheory.Translation.id B.system).derives fun _ none => none.elim⟩

/-- The receiving language proves the same with the required equations and
without them. -/
theorem adjoin_required (formed : B.root.Formed) (ok : agreeModulo B k e f g args) (q : B.Claim) :
    (B.system.adjoin (fun p => Required B e f g p args)).Holds q ↔ B.closed q :=
  adjoin_closed (fun _ => required_closed formed ok) q

#print axioms modulo_of_agree
#print axioms required_closed
#print axioms adjoin_required

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.OpenAction
