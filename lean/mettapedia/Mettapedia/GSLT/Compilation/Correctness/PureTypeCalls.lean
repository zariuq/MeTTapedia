module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentCalls
public import Mettapedia.GSLT.Dedukti.GenericPureTypeSystem

/-!
# Pure type systems as ordered Transform calls

Sort axioms and product formation are parameters. The declaration of
a product determines its three sort indices, and its body is checked
in the extended context. Application substitutes into the dependent
codomain. Conversion is a premise with its own subderivation, built
from beta contractions, descent through one frame and equivalence
closure.

This is the annotated pure type system. The logic of a profile can
change while all fourteen rule sites and the underlying term language
stay fixed. No normalization or decidability of an arbitrary profile
is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PureTypeCalls

open Dedukti.GenericPureTypeSystem
open Mettapedia.TypeTheory.JudgmentDerivation (Signature Derivation)

variable {S : Type}

/-- A single enclosing constructor, including its binding position. -/
inductive Frame (S : Type) where
  | piDomain (r : ProductRule S) (body : Term S)
  | piBody (r : ProductRule S) (domain : Term S)
  | lamDomain (a : S) (body : Term S)
  | lamBody (a : S) (domain : Term S)
  | appFunction (argument : Term S)
  | appArgument (fn : Term S)

def Frame.fill (f : Frame S) (x : Term S) : Term S :=
  match f with
  | .piDomain r body => .pi r x body
  | .piBody r domain => .pi r domain x
  | .lamDomain a body => .lam a x body
  | .lamBody a domain => .lam a domain x
  | .appFunction arg => .app x arg
  | .appArgument fn => .app fn x

theorem Frame.step (f : Frame S) {x y : Term S} (h : Step x y) : Step (f.fill x) (f.fill y) := by
  cases f with
  | piDomain => exact .piDomain h
  | piBody => exact .piBody h
  | lamDomain => exact .lamDomain h
  | lamBody => exact .lamBody h
  | appFunction => exact .appFunction h
  | appArgument => exact .appArgument h

inductive Goal (S : Type) where
  | typing (Γ : SortedCtx S) (j : Judgment S)
  | step (x y : Term S)
  | equal (x y : Term S)

abbrev formed (Γ : SortedCtx S) (A : Term S) (s : S) := Goal.typing Γ (.type A s)
abbrev checks (Γ : SortedCtx S) (t A : Term S) (s : S) := Goal.typing Γ (.term t A s)

variable (P : Profile S)

def Meaning : Goal S → Prop
  | .typing Γ j => Derives P Γ j
  | .step x y => Step x y
  | .equal x y => Conv x y

/-- Each case is an instance of a single rule. The list records the
questions in their declaration order. It contains no premise proofs. -/
inductive Rule : Goal S → List (Goal S) → Type
  | sort {Γ s t} (ok : P.Axiom s t) : Rule (formed Γ (.sort s) t) []
  | pi {Γ A B r} (ok : P.Product r) :
      Rule (formed Γ (.pi r A B) r.result)
        [formed Γ A r.domain, formed ((A,r.domain) :: Γ) B r.codomain]
  | ofTerm {Γ t s u} (ok : P.Axiom s u) :
      Rule (formed Γ t s) [checks Γ t (.sort s) u]
  | toTerm {Γ t s u} (ok : P.Axiom s u) :
      Rule (checks Γ t (.sort s) u) [formed Γ t s]
  | var {Γ i A s} (ok : lookupSorted Γ i = some (A,s)) :
      Rule (checks Γ (.var i) A s) []
  | lam {Γ A b B r} (ok : P.Product r) :
      Rule (checks Γ (.lam r.domain A b) (.pi r A B) r.result)
        [formed Γ A r.domain, formed ((A,r.domain) :: Γ) B r.codomain,
          checks ((A,r.domain) :: Γ) b B r.codomain]
  | app {Γ A f a B r} (ok : P.Product r) :
      Rule (checks Γ (.app f a) (Term.subst0 a B) r.codomain)
        [formed Γ A r.domain, formed ((A,r.domain) :: Γ) B r.codomain,
          checks Γ f (.pi r A B) r.result, checks Γ a A r.domain]
  | conv {Γ t A B s} : Rule (checks Γ t B s) [checks Γ t A s, .equal A B, formed Γ B s]
  | beta {s A b a} : Rule (.step (.app (.lam s A b) a) (Term.subst0 a b)) []
  | under {x y} (f : Frame S) : Rule (.step (f.fill x) (f.fill y)) [.step x y]
  | reduce {x y} : Rule (.equal x y) [.step x y]
  | refl {x} : Rule (.equal x x) []
  | symm {x y} : Rule (.equal x y) [.equal y x]
  | trans {x y z} : Rule (.equal x z) [.equal x y, .equal y z]

inductive Site where
  | sort | pi | ofTerm | toTerm | var | lam | app | conv
  | beta | under | reduce | refl | symm | trans
  deriving DecidableEq

def Rule.site {P : Profile S} {x ps} : Rule P x ps → Site
  | .sort _ => .sort
  | .pi _ => .pi
  | .ofTerm _ => .ofTerm
  | .toTerm _ => .toTerm
  | .var _ => .var
  | .lam _ => .lam
  | .app _ => .app
  | .conv => .conv
  | .beta => .beta
  | .under _ => .under
  | .reduce => .reduce
  | .refl => .refl
  | .symm => .symm
  | .trans => .trans

def signature : Signature where
  Judgment := Goal S
  Rule x := Σ ps, Rule P x ps
  Premise r := Fin r.1.length
  hypothesis r i := r.1.get i

def layout : JudgmentCalls.Layout (signature P) where
  Site := Site
  site r := r.2.site
  count r := r.1.length
  port _ := Equiv.refl _

abbrev Provable (g : Goal S) := Nonempty (Derivation (signature P) g)
abbrev Answers (g : Goal S) := ∃ t, JudgmentCalls.returns (layout P) g t

variable {P}

/-- Validate one node from its premise judgments. -/
lemma Rule.sound {x ps} (r : Rule P x ps)
    (ih : ∀ i : Fin ps.length, Meaning P (ps.get i)) : Meaning P x := by
  cases r with
  | sort h => exact Derives.sort h
  | pi h => exact Derives.pi (ih 0) (ih 1) h
  | ofTerm h => exact Derives.ofTerm (ih 0) h
  | toTerm h => exact Derives.toTerm (ih 0) h
  | var h => exact Derives.var h
  | lam h => exact Derives.lam (ih 0) (ih 1) h (ih 2)
  | app h => exact Derives.app (ih 0) (ih 1) h (ih 2) (ih 3)
  | conv => exact Derives.conv (ih 0) (ih 1) (ih 2)
  | beta => exact Step.beta _ _ _ _
  | under f => exact f.step (ih 0)
  | reduce => exact Relation.EqvGen.rel _ _ (ih 0)
  | refl => exact Relation.EqvGen.refl _
  | symm => exact Relation.EqvGen.symm _ _ (ih 0)
  | trans => exact Relation.EqvGen.trans _ _ _ (ih 0) (ih 1)

lemma sound {g : Goal S} (h : Provable P g) : Meaning P g := by
  obtain ⟨d⟩ := h
  exact Derivation.rec (S := signature P) (motive := fun j _ => Meaning P j) (fun r _ ih => r.2.sound ih) d

lemma prove {x ps} (r : Rule P x ps) (children : ∀ p ∈ ps, Provable P p) :
    Provable P x :=
  ⟨.node ⟨ps, r⟩ (fun i => Classical.choice (children _ (List.get_mem ps i)))⟩

lemma one {x y} (r : Rule P x [y]) (p : Provable P y) : Provable P x :=
  prove r (by simpa using p)

lemma step_provable {x y : Term S} (h : Step x y) : Provable P (.step x y) := by
  induction h with
  | beta => exact prove .beta (by simp)
  | piDomain _ ih => exact one (.under (.piDomain _ _)) ih
  | piBody _ ih => exact one (.under (.piBody _ _)) ih
  | lamDomain _ ih => exact one (.under (.lamDomain _ _)) ih
  | lamBody _ ih => exact one (.under (.lamBody _ _)) ih
  | appFunction _ ih => exact one (.under (.appFunction _)) ih
  | appArgument _ ih => exact one (.under (.appArgument _)) ih

lemma conversion_provable {x y : Term S} (h : Conv x y) : Provable P (.equal x y) := by
  induction h with
  | rel _ _ r => exact one .reduce (step_provable r)
  | refl => exact prove .refl (by simp)
  | symm _ _ _ ih => exact one .symm ih
  | trans _ y _ _ _ a b => exact prove (.trans (y := y)) (by simp [a, b])

lemma typing_provable {Γ : SortedCtx S} {j : Judgment S} (h : Derives P Γ j) :
    Provable P (.typing Γ j) := by
  induction h with
  | sort ax => exact prove (.sort ax) (by simp)
  | pi _ _ prod dom cod => exact prove (.pi prod) (by simp [dom, cod])
  | ofTerm _ ax ih => exact one (.ofTerm ax) ih
  | toTerm _ ax ih => exact one (.toTerm ax) ih
  | var lookup => exact prove (.var lookup) (by simp)
  | lam _ _ prod _ dom cod body => exact prove (.lam prod) (by simp [dom, cod, body])
  | @app Γ f a A B ds cs rs _ _ prod _ _ dom cod fn arg =>
    exact prove (.app (A := A) (B := B) prod) (by simp [dom, cod, fn, arg])
  | @conv Γ t A B s _ eq _ subj target =>
    exact prove (.conv (A := A)) (by
      simp only [List.forall_mem_cons]
      exact ⟨subj, conversion_provable eq, target, by simp⟩)

/-- The returns of the compiled Transform calls coincide with typing,
one-step beta and conversion judgments for every sort profile. -/
theorem answers_iff (P : Profile S) (g : Goal S) : Answers P g ↔ Meaning P g := by
  refine (JudgmentCalls.answers_iff (layout P) g).trans ⟨sound, ?_⟩
  cases g with
  | typing => exact typing_provable
  | step => exact step_provable
  | equal => exact conversion_provable

end Mettapedia.GSLT.Compilation.Correctness.PureTypeCalls
