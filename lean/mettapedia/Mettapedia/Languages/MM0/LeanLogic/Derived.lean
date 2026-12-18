module

public import Mettapedia.Languages.MM0.LeanLogic.Encoding

/-!
# Derived typing and conversion in MM0

These are open proofs. Only the displayed entries of the target theorem
signature are needed. All theorem arguments are variables, including the
world and the full context. No computation rule is implicit.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.Derived

open Kernel

def params : List (String × Nat) := [("n",1),("G",8),("a",9),("b",9),("A",9)]
def extra := [("B",9),("u",4)]
def contextOf (ps : List (String × Nat)) : Context :=
  .regular 7 ∅ :: ps.map (fun p => .regular p.2 ∅)

def v (i : Nat) := Preterm.var i
def args (a b A : Nat) := [world,v 1,v 2,v a,v b,v A]
def eq (a b A : Nat) := op .eq (args a b A)
def typeEq (A B u : Nat) := op .eq [world,v 1,v 2,v A,v B,op .univ [v u]]

/-- The expected shapes of the three primitives, checked against the
binary declaration table before rendering any proof. -/
def symmetry : TheoremDecl :=
  ⟨contextOf params,[eq 3 4 5],eq 4 3 5⟩

def transitivity : TheoremDecl :=
  ⟨contextOf (params ++ [("T",9)]),[eq 3 4 6,eq 4 5 6],eq 3 5 6⟩

def conversion : TheoremDecl :=
  ⟨contextOf (params ++ extra),[typeEq 3 4 7,eq 5 6 3],eq 5 6 4⟩

def symmetric := fire .symm (args 3 4 5) [.hyp 0]
def left := fire .trans [world,v 1,v 2,v 3,v 4,v 3,v 5] [.hyp 0,symmetric]
def right := fire .trans [world,v 1,v 2,v 4,v 3,v 4,v 5] [symmetric,.hyp 0]
def convertRight := fire .conv [world,v 1,v 2,v 5,v 6,v 4,v 4,v 7] [.hyp 1,right]

variable {sig : TermSignature} {rules : TheoremSignature} {defs : Definition.Signature}

theorem left_checked
    (hs : rules Rule.symm.ctorIdx = some symmetry)
    (ht : rules Rule.trans.ctorIdx = some transitivity) :
    ProofWitness.Checks sig defs rules (contextOf params) [eq 3 4 5] left (eq 3 3 5) := by
  apply (ProofWitness.proof_eq_some_iff _ _ _ _ _ _ _).mp
  simp only [left,symmetric,fire,ProofWitness.proof?,ProofWitness.children?,hs,ht,
    Option.bind_eq_bind,Option.bind_some]
  rfl

theorem right_checked
    (hs : rules Rule.symm.ctorIdx = some symmetry)
    (ht : rules Rule.trans.ctorIdx = some transitivity) :
    ProofWitness.Checks sig defs rules (contextOf params) [eq 3 4 5] right (eq 4 4 5) := by
  apply (ProofWitness.proof_eq_some_iff _ _ _ _ _ _ _).mp
  simp only [right,symmetric,fire,ProofWitness.proof?,ProofWitness.children?,hs,ht,
    Option.bind_eq_bind,Option.bind_some]
  rfl

theorem convert_checked
    (hs : rules Rule.symm.ctorIdx = some symmetry)
    (ht : rules Rule.trans.ctorIdx = some transitivity)
    (hc : rules Rule.conv.ctorIdx = some conversion) :
    ProofWitness.Checks sig defs rules (contextOf (params ++ extra))
      [eq 3 4 5,typeEq 5 6 7] convertRight (eq 4 4 6) := by
  apply (ProofWitness.proof_eq_some_iff _ _ _ _ _ _ _).mp
  simp only [convertRight,right,symmetric,fire,ProofWitness.proof?,ProofWitness.children?,hs,ht,hc,
    Option.bind_eq_bind,Option.bind_some]
  rfl

#print axioms convert_checked
#print axioms left_checked
#print axioms right_checked

end Mettapedia.Languages.MM0.LeanLogic.Derived
