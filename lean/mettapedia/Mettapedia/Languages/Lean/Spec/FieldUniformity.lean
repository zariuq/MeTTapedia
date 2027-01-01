module

public import Mettapedia.Languages.Lean.Spec.Inductive

/-!
# Transporting a strictly positive block into a marked declaration

The strictly positive judgment can use an alternative family-free
representative of a field. In the marked reading each written occurrence
must also have the common parameters. The extra evidence below inspects
the binders and indices alone. No judgment or proposed reduction is
an input to the test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Expr

namespace Nested

variable {d : InductDecl} {e : Expr}

private theorem head_clear (clear : e.mentions d.typeNames = false) :
    e.unApp.1.mentions d.typeNames = false := by
  induction e with
  | app _ _ ih _ => exact ih (Bool.or_eq_false_iff.mp clear).1
  | _ => exact clear

private theorem prefix_clear (k : Nat) (clear : e.mentions d.typeNames = false) :
    prefixCheck d k e = none := by
  have head := head_clear clear
  unfold prefixCheck
  obtain ⟨f,xs,h⟩ : ∃ f xs, e.unApp = (f,xs) := ⟨_,_,rfl⟩
  rw [h] at head ⊢
  cases f <;> try rfl
  simp only [Expr.mentions] at head
  simp [head]

theorem uniform_clear (k : Nat) (clear : e.mentions d.typeNames = false) :
    uniform d k e = true := by
  induction e generalizing k with
  | const => rw [uniform, prefix_clear k clear]; rfl
  | app f a ihf iha =>
    rw [uniform, prefix_clear k clear]
    obtain ⟨l,r⟩ := Bool.or_eq_false_iff.mp clear
    simp [ihf k l,iha k r]
  | lam _ _ l r | forallE _ _ l r =>
    obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp clear
    simp [uniform,l k a,r (k+1) b]
  | letE _ _ _ l m r =>
    simp only [mentions, Bool.or_eq_false_iff] at clear
    simp [uniform,l k clear.1.1,m k clear.1.2,r (k+1) clear.2]
  | proj _ _ _ ih => exact ih k clear
  | _ => rfl

end Nested

namespace Block

variable {d : InductDecl} {Γ : List Expr} {J JT : Judgment}
  {old : InductDecl → Prop} {marked : Bool}

theorem terminal_clear {a : Expr} {names : List Name} (clear : a.mentions names = false) :
    (terminal a).mentions names = false := by
  induction a with
  | forallE _ _ _ ih => exact ih (Bool.or_eq_false_iff.mp clear).2
  | _ => exact clear

/-- Raw and stripped inputs, before each binder is added. For a recursive
argument its displayed comparison telescope is also independent data. -/
def uniformField (d : InductDecl) (k : Nat) (f : Field) : Bool :=
  match f.kind with
  | .nonrecursive => Nested.uniform d k f.dom && Nested.uniform d k f.type
  | .recursive xs j is => decide (Inputs true d k f xs j is)

def uniformFields (d : InductDecl) : Nat → List Field → Bool
  | _, [] => true
  | k, f :: fs => uniformField d k f && uniformFields d (k+1) fs

/-- A check on the supplied reading, independent of the two typing
judgments. In particular it can be run on an embedded lean4lean block. -/
def uniformReading (d : InductDecl) : Bool :=
  d.ctors.all fun dc =>
    uniformFields d d.nparams dc.2.fields && decide (ResultIndices true d dc.1 dc.2)

theorem FieldWF.mark {f : Field} (typed : FieldWF J d Γ f)
    (uniform : uniformField d Γ.length f = true) : FieldWF J d Γ f true := by
  obtain ⟨dom,type,level,kind⟩ := f
  cases kind with
  | nonrecursive =>
    obtain ⟨level,declared,bound,a,compared,clear⟩ := typed
    obtain ⟨raw,stripped⟩ := Bool.and_eq_true_iff.mp uniform
    change a.mentions d.typeNames = false at clear
    exact ⟨level,declared,bound,a,compared,conflict_marked.mpr
      ⟨terminal_clear clear,raw,stripped,Nested.uniform_clear _ clear⟩⟩
  | recursive xs j is =>
    obtain ⟨level,declared,bound,inside,tel,args,_,indices,typed⟩ := typed
    exact ⟨level,declared,bound,inside,tel,args,of_decide_eq_true uniform,indices,typed⟩

theorem FieldsWF.mark {fs : List Field} (typed : FieldsWF J d Γ fs)
    (uniform : uniformFields d Γ.length fs = true) : FieldsWF J d Γ fs true := by
  induction fs generalizing Γ with
  | nil => trivial
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp uniform
    exact ⟨typed.1.mark head,ih typed.2 tail⟩

theorem WF.atMark (typed : WF J old JT d)
    (uniform : marked = true → uniformReading d = true) : WF J old JT d marked := by
  cases marked
  · exact typed
  refine ⟨typed.1,typed.2.1,typed.2.2.1,typed.2.2.2.1,?_⟩
  intro dc mem
  obtain ⟨fields,args,_,ret⟩ := typed.2.2.2.2 dc mem
  obtain ⟨checked,indices⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (uniform rfl) dc mem)
  rw [InductDecl.nparams, ← List.length_reverse] at checked
  exact ⟨fields.mark checked,args,of_decide_eq_true indices,ret⟩

end Block

end Mettapedia.Languages.Lean.Spec
