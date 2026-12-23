module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityRealization

/-!
# From a section receipt to a typed identity proof

A successful interpretation supplies the base path. Independently
check the displayed family and section in the identity package.
Their original instantiations then give literal endpoints after
any assignment. Action on an arbitrary field needs only the family.
Action on two concatenated paths compares with the successive moves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Identity
open Motion (Theory)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId

namespace Path

variable {T : Theory} {n m : Nat} {Γ : Context n} {Δ : Context m}
  {A x y z : Term n} {hs : List (Call T.judgments n)}
  {σ : Assignment n m} {read : Choices T m} {d e u : Term m} {B : Term (n+1)}
  {p : Path T Γ hs A x y} {q : Path T Γ hs A y z}

theorem transport (ready : p.Supported Δ read σ) (seen : p.interpret read σ = some d)
    (family : Has (Δ.snoc (subst σ A)) (subst (liftSub σ) B) (.head U))
    (input : Has Δ u (subst σ (inst0 x B))) :
    Has Δ (Binder.move (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ y) d u)
      (subst σ (inst0 y B)) := by
  obtain ⟨index,left,right,proof⟩ := realized ready seen
  rw [subst_inst0] at input ⊢
  exact Binder.move_typed index family left right proof input

theorem composition (first : p.Supported Δ read σ) (second : q.Supported Δ read σ)
    (left : p.interpret read σ = some d) (right : q.interpret read σ = some e)
    (family : Has (Δ.snoc (subst σ A)) (subst (liftSub σ) B) (.head U))
    (input : Has Δ u (subst σ (inst0 x B))) :
    let a := subst σ A
    let b := subst (liftSub σ) B
    let v := subst σ x
    let w := subst σ y
    let t := subst σ z
    let joined := Family.concat a v w t d e
    (p.trans q).interpret read σ = some joined ∧
    Has Δ (Binder.coherence a b v w t d e u) (.id (subst σ (inst0 z B))
      (Binder.move a b v t joined u)
      (Binder.move a b w t e (Binder.move a b v w d u))) := by
  obtain ⟨index,start,mid,pf⟩ := realized first left
  obtain ⟨_,_,last,qf⟩ := realized second right
  refine ⟨by rw [interpret,left];simp [right],?_⟩
  rw [subst_inst0] at input ⊢
  exact Binder.coherence_typed index family start mid last pf qf input

end Path

namespace Section.Receipt

variable {T : Theory} {n m : Nat} {Γ : Context n} {Δ : Context m}
  {A x y : Term n} {s : Section T Γ A} {hs : List (Call T.judgments n)}
  {σ : Assignment n m} {read : Path.Choices T m} {d : Term m}

def result (r : s.Receipt hs x y) (σ : Assignment n m) (d : Term m) :=
  Binder.move (subst σ A) (subst (liftSub σ) s.fibre) (subst σ x) (subst σ y)
    d (subst σ r.before)

def witness (_r : s.Receipt hs x y) (σ : Assignment n m) (d : Term m) :=
  Binder.compare (subst σ A) (subst (liftSub σ) s.fibre) (subst (liftSub σ) s.member)
    (subst σ x) (subst σ y) d

theorem realizes (r : s.Receipt hs x y)
    (ready : r.path.Supported Δ read σ) (seen : r.path.interpret read σ = some d)
    (family : Has (Δ.snoc (subst σ A)) (subst (liftSub σ) s.fibre) (.head U))
    (member : Has (Δ.snoc (subst σ A)) (subst (liftSub σ) s.member)
      (subst (liftSub σ) s.fibre)) :
    Has Δ (r.result σ d) (subst σ (s.fibreAt y)) ∧
    Has Δ (r.witness σ d)
      (.id (subst σ (s.fibreAt y)) (r.result σ d) (subst σ r.after)) := by
  obtain ⟨index,left,right,proof⟩ := Path.realized ready seen
  simp only [result,witness,r.input,r.output,Section.point,Section.fibreAt,subst_inst0]
  exact ⟨Binder.move_typed index family left right proof
    (member.substitute (TypedEquality.SubstMor.single left)),
    Binder.compare_typed index family member left right proof⟩

end Section.Receipt

#print axioms Path.transport
#print axioms Path.composition
#print axioms Section.Receipt.realizes

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport
