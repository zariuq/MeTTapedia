module

public import Mettapedia.Languages.MM0.MicromathInterpretation
public import Mettapedia.Languages.MM0.GSLTCompilation

/-!
# An interpretation using double negation

Interpret the two ground propositions by X → X and ¬¬(X → X).
Both routes produce checked equational proofs. A Boolean interpretation
of the entire starting basis rules out the corresponding single negation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.MicromathInterpretation.Controls

open Kernel GSLTAlphaExtract GSLTCompleteness GSLTPresentation
open Micromath Micromath.Implication

def declaration : TheoremDecl := ⟨[],[.term 0],.term 1⟩

def theory : Theory where
  sorts := [(0,{ provable := true })]
  terms := [(0,GSLTCompilation.constructor id [] 0),(1,GSLTCompilation.constructor id [] 0)]
  theorems := [(0,declaration)]

theorem well_formed : tableWF theory = true := by decide +kernel

/-- 0 and 1 are projections, 2 truth, 3 implication and 4 negation.
5 names ¬¬X, 6 names X → ¬¬X, 7 names X → X, 8 and 9 negate 7 once and twice.
The last two equations specialize the constant operation. -/
def basis : List Claim := [
  ⟨2,3,0,0⟩, ⟨1,3,2,1⟩, ⟨0,4,4,1⟩,
  ⟨5,4,4,1⟩, ⟨6,3,0,5⟩, ⟨7,3,0,0⟩, ⟨8,4,7,1⟩, ⟨9,4,8,1⟩,
  ⟨2,2,7,1⟩, ⟨2,2,0,9⟩]

def boolModel : Assignment Bool
  | 0, x, _ => x
  | 1, _, y => y
  | 2, _, _ => true
  | 3, x, y => !x || y
  | 4, x, _ => !x
  | 5, x, _ => !(!x)
  | 6, x, _ => !x || !(!x)
  | 7, x, _ => !x || x
  | 8, x, _ => !(!x || x)
  | 9, x, _ => !(!(!x || x))
  | _, _, _ => false

theorem projects : Projects boolModel := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem model : ∀ c ∈ basis, Holds boolModel c := by
  unfold basis Holds
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  decide +kernel

theorem no_shortcut : symbolEquality 2 6 ∉ basis ∧ symbolEquality 2 9 ∉ basis :=
  by decide +kernel

abbrev Ev := Evidence basis

def identity : Ev ⟨2,3,0,0⟩ := source (by decide)

def intro : Ev (symbolEquality 2 6) :=
  let dd : Ev (symbolEquality 0 5) :=
    sub2 (a := ⟨5,4,4,1⟩) (source (by decide)) (refl basis 4) (refl basis 1)
      (source (c := ⟨0,4,4,1⟩) (by decide)) (by decide)
  let law : Ev ⟨2,3,0,5⟩ :=
    sub1 identity (refl basis 0) (symm dd) (refl basis 2) (by decide)
  named law (source (by decide))

def reading : Reading basis 2 3 6 [7] 9 :=
  let value : Ev ⟨9,5,7,1⟩ :=
    sub2 (source (c := ⟨5,4,4,1⟩) (by decide)) (source (c := ⟨8,4,7,1⟩) (by decide))
      (second basis 7 1) (source (c := ⟨9,4,8,1⟩) (by decide)) (by decide)
  let unit : Ev ⟨9,3,2,9⟩ :=
    sub1 (source (c := ⟨1,3,2,1⟩) (by decide)) (source (c := ⟨2,2,0,9⟩) (by decide))
      (second basis 0 9) (second basis 0 9) (by decide)
  Reading.mk 7 1 (source (by decide))
    (.arrow (a := 0) (b := 5) (source (by decide)) (first basis 7 1) value unit (.leaf value))

def denote (_ : Context) (p : Preterm) : Symbol :=
  match (spine p).1 with
  | .term 0 => 7
  | .term 1 => 9
  | _ => 0

def interpretation : Interpretation theory basis where
  truth := 2
  implication := 3
  denote := denote
  law _ := 6
  library _ _ _ := intro
  instantiate c i d args inst found ok := by
    cases i with
    | succ i => contradiction
    | zero =>
      have eq : declaration = d := Option.some.inj found
      subst d
      have success := ok.eval
      unfold TheoremDecl.instantiate? at success
      split at success
      · have val : (⟨[.term 0],.term 1⟩ : TheoremInstance) = inst := Option.some.inj success
        subst inst
        exact reading
      · contradiction

def scope : interpretation.Scope where
  alpha c a b h := by
    have same : denote c a = denote c b := by
      cases h with
      | bvar => rfl
      | rvar => rfl
      | term => simp only [denote,spine_applyArgs_term]
    change Ev (symbolEquality (denote c a) (denote c b))
    rw [same]
    exact refl _ _
  weaken _ _ _ _ _ := refl _ _

def input (c : Context) : interpretation.Premises c [.term 0] := fun i =>
  Fin.cases (named identity (source (c := ⟨7,3,0,0⟩) (by decide))) (fun j => Fin.elim0 j) i

def proof : ProofWitness := .theoremApp 0 [] [.hyp 0]

theorem accepted :
    proof.check theory.termSignature theory.definitionSignature theory.theoremSignature []
      [.term 0] (.term 1) = true := by decide +kernel

theorem wrong_hypothesis :
    proof.check theory.termSignature theory.definitionSignature theory.theoremSignature []
      [.term 1] (.term 1) = false := by decide +kernel

def literal : Ev (symbolEquality 2 9) :=
  interpretation.ofChecked (interpretation.definitionFree (fun _ => rfl))
    (input []) proof (.term 1) accepted

/-- A proof using a temporary binder in the native presentation. -/
def withBinder : AlphaDeriv theory [] [.term 0] (.term 1) :=
  .dummy 0 ⟨{provable := true},rfl,rfl,rfl⟩ (by trivial)
    (.app 0 (decl := declaration) [] ⟨[.term 0],.term 1⟩ rfl
      ((TheoremDecl.instantiate_eq_some_iff _ _ _ _ _).mp rfl)
      (.cons (.hyp 0 (by decide)) .nil))

def native : Ev (symbolEquality 2 9) :=
  interpretation.native scope withBinder (by simp [Preterm.VarsBelow]) (input [])

theorem checked : Checking.accepted basis literal.val = true ∧
    Checking.accepted basis native.val = true :=
  ⟨literal.property.1, native.property.1⟩

theorem no_single_negation : IsEmpty (Ev (symbolEquality 2 8)) := by
  refine ⟨fun p => ?_⟩
  have impossible := p.holds boolModel projects model false false
  contradiction

end Mettapedia.Languages.MM0.MicromathInterpretation.Controls
