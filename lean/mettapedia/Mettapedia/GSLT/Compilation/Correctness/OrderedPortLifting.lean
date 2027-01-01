module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortTemplates
public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortCongruence

/-!
# One checked equality per expanded field

The proof compiler visits each port occurrence inside a template.
Its input evidence is indexed by the port and its actual local
depth. Arguments are traversed left to right with the preceding
ones already changed. Lambda, simultaneous binders, substitution and
collection nodes retain their native paths. The theorem needs
evidence only for occurrences actually present in this field.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open Converting (Request Ready)

open Converting (Proof)
open ContextSubstitution (Assignment lift substitute substituteList lift_lift)
open DerivedContexts (OneHoleContext)

inductive Surround where
  | apply (label : String)
  | collection (kind : CollType) (tail : Option String)

def Surround.node (outer : Surround) (ts : List Pattern) : Pattern :=
  match outer with
  | .apply op => .apply op ts
  | .collection k tail => .collection k ts tail

def Surround.place (outer : Surround) (left right : List Pattern) : OneHoleContext :=
  match outer with
  | .apply op => .apply op left .hole right
  | .collection k tail => .collection k left .hole right tail

theorem Surround.fill (outer : Surround) (xs ys : List Pattern) (x : Pattern) :
    (outer.place xs ys).fill x = outer.node (xs ++ x :: ys) := by cases outer <;> rfl

abbrev Supply := Nat → Nat → Proof
abbrev Uses := List (Nat × Nat)

mutual
def uses (d : Nat) : Pattern → Uses
  | .bvar i => if i < d then [] else [(d,i-d)]
  | .fvar _ => []
  | .lambda _ t => uses (d+1) t
  | .multiLambda n _ t => uses (d+n) t
  | .subst t u => uses (d+1) t ++ uses d u
  | .apply _ ts | .collection _ ts _ => allUses d ts

def allUses (d : Nat) : List Pattern → Uses
  | [] => []
  | t :: ts => uses d t ++ allUses d ts
end

variable (σ τ : Assignment) (proofs : Supply)

mutual
def transport (d : Nat) : Pattern → Proof
  | .bvar i => if i < d then .refl else proofs d (i-d)
  | .fvar _ => .refl
  | .lambda hint t => Proof.under (.lambda hint .hole) (transport (d+1) t)
  | .multiLambda n hints t => Proof.under (.multiLambda n hints .hole) (transport (d+n) t)
  | .subst t u =>
    let body := substitute (lift (d+1) τ) t
    let arg := substitute (lift d σ) u
    Proof.chain (.subst body arg)
      (Proof.under (.substBody .hole arg) (transport (d+1) t))
      (Proof.under (.substReplacement body .hole) (transport d u))
  | .apply op ts => arguments d (.apply op) [] ts
  | .collection k ts tail => arguments d (.collection k tail) [] ts

def arguments (d : Nat) (outer : Surround) (left : List Pattern) : List Pattern → Proof
  | [] => .refl
  | t :: ts =>
    let tail := substituteList (lift d σ) ts
    let next := substitute (lift d τ) t
    Proof.chain (outer.node (left ++ next :: tail))
      (Proof.under (outer.place left tail) (transport d t))
      (arguments d outer (left ++ [next]) ts)
end

variable {E : RelationEnv} {L : LanguageDef.Source}

def Supplied (E : RelationEnv) (L : LanguageDef.Source) (ps : Uses) :=
  ∀ p ∈ ps, Proof.verify E L (.conv
    (Substitution.liftBVars 0 p.1 (σ p.2)) (Substitution.liftBVars 0 p.1 (τ p.2)))
    (proofs p.1 p.2)

theorem split {xs ys : Uses} (h : Supplied σ τ proofs E L (xs ++ ys)) :
    Supplied σ τ proofs E L xs ∧ Supplied σ τ proofs E L ys :=
  List.forall_mem_append.mp h

mutual
theorem transported : ∀ (t : Pattern) d,
    Supplied σ τ proofs E L (uses d t) →
    Proof.verify E L (.conv (substitute (lift d σ) t) (substitute (lift d τ) t))
      (transport σ τ proofs d t)
  | .bvar i,d,h => by
    by_cases localIndex : i < d
    · simp [transport,substitute,lift,localIndex,Proof.verify,Proof.verifyList,Proof.refl,
        EngineCoded.Schematic.Uniform.Conversion.rules]
    · rw [uses,ite_eq_right localIndex] at h
      rw [transport,ite_eq_right localIndex,substitute,substitute,lift,lift,
        ite_eq_right localIndex,ite_eq_right localIndex]
      exact h (d,i-d) List.mem_cons_self
  | .fvar _,_,_ => by
    simp [transport,substitute,Proof.verify,Proof.verifyList,Proof.refl,
      EngineCoded.Schematic.Uniform.Conversion.rules]
  | .lambda hint t,d,h => by
    rw [transport,substitute,substitute,lift_lift,lift_lift]
    exact Proof.under_valid (.lambda hint .hole) _ (transported t (d+1) h)
  | .multiLambda n hints t,d,h => by
    rw [transport,substitute,substitute,lift_lift,lift_lift]
    exact Proof.under_valid (.multiLambda n hints .hole) _ (transported t (d+n) h)
  | .subst t u,d,h => by
    obtain ⟨head,tail⟩ := split σ τ proofs (xs := uses (d+1) t) (ys := uses d u) h
    rw [transport,substitute,substitute,lift_lift,lift_lift]
    exact Proof.chained
      (Proof.under_valid (.substBody .hole (substitute (lift d σ) u)) _ (transported t (d+1) head))
      (Proof.under_valid (.substReplacement (substitute (lift (d+1) τ) t) .hole) _ (transported u d tail))
  | .apply op ts,d,h => arguments_valid ts d (.apply op) [] h
  | .collection k ts tail,d,h => arguments_valid ts d (.collection k tail) [] h

theorem arguments_valid : ∀ (ts : List Pattern) d (outer : Surround) (left : List Pattern),
    Supplied σ τ proofs E L (allUses d ts) →
    Proof.verify E L (.conv (outer.node (left ++ substituteList (lift d σ) ts))
      (outer.node (left ++ substituteList (lift d τ) ts))) (arguments σ τ proofs d outer left ts)
  | [],_,_,_,_ => by
    simp [arguments,substituteList,Proof.verify,Proof.verifyList,Proof.refl,
      EngineCoded.Schematic.Uniform.Conversion.rules]
  | t :: ts,d,outer,left,h => by
    rw [allUses] at h
    obtain ⟨head,tail⟩ := split σ τ proofs h
    have first := Proof.under_valid (outer.place left (substituteList (lift d σ) ts)) _
      (transported t d head)
    rw [Surround.fill,Surround.fill] at first
    have last := arguments_valid ts d outer (left ++ [substitute (lift d τ) t]) tail
    simp only [List.append_assoc,List.cons_append,List.nil_append] at last
    rw [arguments,substituteList,substituteList]
    exact Proof.chained first last
end

#print axioms transported
#print axioms arguments_valid

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields
