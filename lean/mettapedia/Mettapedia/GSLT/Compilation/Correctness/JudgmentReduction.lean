module

public import Mettapedia.GSLT.Compilation.Correctness.FiringReplay
public import Mettapedia.GSLT.Core.ProofRelevantGSLT

/-!
# Reading a typed judgment as a reduction

A declaration selects binary judgment heads on a sort, under a given
object context and a finite list of hypotheses. A proof of one selected
judgment is a move. Other selected heads generate the equations. The
resulting GSLT permits a move at any equivalent representative.

The source uses derivability in the given context. The program uses the
least solution of calls to the compiled Transform rules. These readings
agree on conversions and moves at every pair of open endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open _root_.CategoryTheory
open Mettapedia.OSLF.Binding (Ctx Args castArgsArity)
open Mettapedia.OSLF.Binding.ContextualFamily (signature)
open ContextualPresentation
open IndexedOperational (OperationalTheory OperationalTranslation)

namespace ContextualPresentation

/-- A binary judgment on a particular sort, with no additional binding
at the two endpoint slots. The endpoints have the same object scope. -/
structure Binary (A : ContextualPresentation) (s : A.binding.Srt) where
  head : A.Head
  arity : A.arity head = [([],s),([],s)]

def Binary.claim {A : ContextualPresentation} {s : A.binding.Srt}
    (j : A.Binary s) {Γ : Ctx A.binding} (x y : A.TermAt Γ s) : A.Fact :=
  ⟨j.head,Γ,castArgsArity (T := signature A.binding A.frame.arity) (Γ := Γ) j.arity.symm
    (.cons x (.cons y .nil))⟩

end ContextualPresentation

structure JudgmentReduction where
  language : ContextualPresentation
  scope : Ctx language.binding
  sort : language.binding.Srt
  assumptions : List language.Fact
  equations : List (language.Binary sort)
  steps : List (language.Binary sort)

namespace JudgmentReduction

variable (R : JudgmentReduction)

abbrev State := R.language.TermAt R.scope R.sort

abbrev Query := R.language.Binary R.sort

def sourceProof (j : R.language.Fact) :=
  R.language.stage.source.Derives (· ∈ Open.inputs R.language R.assumptions) (j,())

def answer (j : R.language.Fact) :=
  (Open.firings R.language R.assumptions).calls.leastModel j ()

theorem answer_iff (j : R.language.Fact) : R.answer j ↔ R.sourceProof j := by
  unfold sourceProof
  rw [← Open.witness_iff]
  unfold answer
  rw [← Hosting.Premises.CallReturn.OrderedRuleSystem.nonempty_derivation_iff_leastModel]
  constructor
  · rintro ⟨r⟩
    obtain ⟨d,h⟩ := (Open.trace_iff R.language R.assumptions j _).mp ⟨r,rfl⟩
    exact ⟨d,r,h⟩
  · rintro ⟨_,r,_⟩
    exact ⟨r⟩

def selected (holds : R.language.Fact → Prop) (roles : List R.Query) (x y : R.State) : Prop :=
  ∃ i : Fin roles.length, holds ((roles.get i).claim x y)

abbrev converts (holds : R.language.Fact → Prop) :=
  Relation.EqvGen (R.selected holds R.equations)

/-- Equations act at both ends. The central inference is still one
selected judgment, irrespective of how much evidence it needs. -/
def theory (holds : R.language.Fact → Prop) : GSLT where
  Term := R.State
  equations := ⟨R.converts holds, Relation.EqvGen.is_equivalence _⟩
  rewrites x y :=
    ∃ a b, R.converts holds x a ∧ R.selected holds R.steps a b ∧ R.converts holds b y
  rewrites_resp_left := by
    rintro x x' y same ⟨a,b,pre,fire,post⟩
    exact ⟨y,⟨a,b,.trans _ _ _ (.symm _ _ same) pre,fire,post⟩,.refl _⟩
  rewrites_resp_right := by
    rintro x y y' ⟨a,b,pre,fire,post⟩ same
    exact ⟨a,b,pre,fire,.trans _ _ _ post same⟩

abbrev source := R.theory R.sourceProof
abbrev program := R.theory R.answer

theorem conversion_iff (x y : R.State) : R.program.Equiv x y ↔ R.source.Equiv x y := by
  unfold program
  rw [show R.answer = R.sourceProof from funext fun j => propext (R.answer_iff j)]

theorem step_iff (x y : R.State) : R.program.Step x y ↔ R.source.Step x y := by
  unfold program
  rw [show R.answer = R.sourceProof from funext fun j => propext (R.answer_iff j)]

def comparison : (⟨R.source⟩ : OperationalTheory) ≅ ⟨R.program⟩ where
  hom := ⟨id,(R.conversion_iff _ _).mpr,(R.step_iff _ _).mpr⟩
  inv := ⟨id,(R.conversion_iff _ _).mp,(R.step_iff _ _).mp⟩
  hom_inv_id := OperationalTranslation.ext rfl
  inv_hom_id := OperationalTranslation.ext rfl

#print axioms answer_iff
#print axioms conversion_iff
#print axioms step_iff

end JudgmentReduction
end Mettapedia.GSLT.Compilation.Correctness
