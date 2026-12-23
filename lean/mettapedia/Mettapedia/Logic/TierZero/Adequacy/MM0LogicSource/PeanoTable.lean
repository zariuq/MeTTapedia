module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.LiteralPage
public import Mettapedia.Tools.KernelReflexivity

/-!
# The table of Peano arithmetic

`declarations` lists the declarations of the specification `peano.mm0` that comes with MM0, in their order: its
sorts, its primitive terms, its axioms, and the definitions that the axioms use. The other definitions of the
file are left out (`or`, `ifp`, `fal`, the subset relation, big intersections and unions, numerals, the
substitution into sets and into numbers, and everything after the recursion equations of multiplication): no
axiom mentions them.

`peano` is the resulting table. MM0 admits it (`peano_runs`), it satisfies the conditions of the agreement
theorem (`peano_admitted`), and its definitions use their arguments in scope (`peano_uses`), so that its
clauses can be written literally.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (binderSortsNonFree binderSortsNonFree_term DummyAllowedVal)

/-! ## Expressions -/

/-- The sort of formulas. -/
def wff : Nat := 0
/-- The sort of numbers. -/
def nat : Nat := 1
/-- The sort of sets of numbers. -/
def set : Nat := 2

/-- A regular variable that may depend on the bound variables `xs`. -/
def may (s : Nat) (xs : Finset Nat := ∅) : Binder := .regular s xs

/-- A term applied to arguments. -/
def call (f : Nat) (as : List Preterm) : Preterm := applyArgs (.term f) as

def im (p q : Preterm) : Preterm := call 0 [p, q]
def no (p : Preterm) : Preterm := call 1 [p]
def an (p q : Preterm) : Preterm := call 2 [p, q]
def iff (p q : Preterm) : Preterm := call 3 [p, q]
def tru : Preterm := call 4 []
def al (x : Nat) (p : Preterm) : Preterm := call 5 [.var x, p]
def ex (x : Nat) (p : Preterm) : Preterm := call 6 [.var x, p]
def eq (a b : Preterm) : Preterm := call 7 [a, b]
def ne (a b : Preterm) : Preterm := call 8 [a, b]
def sb (a : Preterm) (x : Nat) (p : Preterm) : Preterm := call 9 [a, .var x, p]
def ab (x : Nat) (p : Preterm) : Preterm := call 10 [.var x, p]
def el (a A : Preterm) : Preterm := call 11 [a, A]
def eqs (A B : Preterm) : Preterm := call 12 [A, B]
def zero : Preterm := call 13 []
def suc (n : Preterm) : Preterm := call 14 [n]
def the (A : Preterm) : Preterm := call 15 [A]
def add (a b : Preterm) : Preterm := call 16 [a, b]
def mul (a b : Preterm) : Preterm := call 17 [a, b]

/-- The variable at a position of the declaration. -/
def v (i : Nat) : Preterm := .var i

/-! ## The declarations -/

/-- **The declarations of `peano.mm0`** that the axioms use, with their names, in their order. -/
def declarations : List (String × Admission) :=
  [("wff", .sort wff { strict := true, provable := true }),
   ("im", .term 0 ⟨[may wff, may wff], wff, ∅⟩),
   ("not", .term 1 ⟨[may wff], wff, ∅⟩),
   ("ax_1", .axiomDecl 0 ⟨[may wff, may wff], [], im (v 0) (im (v 1) (v 0))⟩),
   ("ax_2", .axiomDecl 1 ⟨[may wff, may wff, may wff], [],
      im (im (v 0) (im (v 1) (v 2))) (im (im (v 0) (v 1)) (im (v 0) (v 2)))⟩),
   ("ax_3", .axiomDecl 2 ⟨[may wff, may wff], [], im (im (no (v 0)) (no (v 1))) (im (v 1) (v 0))⟩),
   ("ax_mp", .axiomDecl 3 ⟨[may wff, may wff], [im (v 0) (v 1), v 0], v 1⟩),
   ("an", .definition 2 ⟨[may wff, may wff], wff, ∅⟩ ⟨[], no (im (v 0) (no (v 1)))⟩),
   ("iff", .definition 3 ⟨[may wff, may wff], wff, ∅⟩ ⟨[], an (im (v 0) (v 1)) (im (v 1) (v 0))⟩),
   ("tru", .term 4 ⟨[], wff, ∅⟩),
   ("itru", .axiomDecl 4 ⟨[], [], tru⟩),
   ("nat", .sort nat {}),
   ("al", .term 5 ⟨[.bound nat, may wff {0}], wff, ∅⟩),
   ("ex", .definition 6 ⟨[.bound nat, may wff {0}], wff, ∅⟩ ⟨[], no (al 0 (no (v 1)))⟩),
   ("eq", .term 7 ⟨[may nat, may nat], wff, ∅⟩),
   ("ax_gen", .axiomDecl 5 ⟨[.bound nat, may wff {0}], [v 1], al 0 (v 1)⟩),
   ("ax_4", .axiomDecl 6 ⟨[.bound nat, may wff {0}, may wff {0}], [],
      im (al 0 (im (v 1) (v 2))) (im (al 0 (v 1)) (al 0 (v 2)))⟩),
   ("ax_5", .axiomDecl 7 ⟨[.bound nat, may wff], [], im (v 1) (al 0 (v 1))⟩),
   ("ax_6", .axiomDecl 8 ⟨[may nat, .bound nat], [], ex 1 (eq (v 1) (v 0))⟩),
   ("ax_7", .axiomDecl 9 ⟨[may nat, may nat, may nat], [],
      im (eq (v 0) (v 1)) (im (eq (v 0) (v 2)) (eq (v 1) (v 2)))⟩),
   ("ax_10", .axiomDecl 10 ⟨[.bound nat, may wff {0}], [], im (no (al 0 (v 1))) (al 0 (no (al 0 (v 1))))⟩),
   ("ax_11", .axiomDecl 11 ⟨[.bound nat, .bound nat, may wff {0, 1}], [],
      im (al 0 (al 1 (v 2))) (al 1 (al 0 (v 2)))⟩),
   ("ax_12", .axiomDecl 12 ⟨[.bound nat, may nat, may wff {0}], [],
      im (eq (v 0) (v 1)) (im (v 2) (al 0 (im (eq (v 0) (v 1)) (v 2))))⟩),
   ("ne", .definition 8 ⟨[may nat, may nat], wff, ∅⟩ ⟨[], no (eq (v 0) (v 1))⟩),
   ("sb", .definition 9 ⟨[may nat, .bound nat, may wff {1}], wff, ∅⟩
      ⟨[nat], al 3 (im (eq (v 3) (v 0)) (al 1 (im (eq (v 1) (v 3)) (v 2))))⟩),
   ("set", .sort set { strict := true }),
   ("ab", .term 10 ⟨[.bound nat, may wff {0}], set, ∅⟩),
   ("el", .term 11 ⟨[may nat, may set], wff, ∅⟩),
   ("elab", .axiomDecl 13 ⟨[may nat, .bound nat, may wff {1}], [], iff (el (v 0) (ab 1 (v 2))) (sb (v 0) 1 (v 2))⟩),
   ("ax_8", .axiomDecl 14 ⟨[may nat, may nat, may set], [], im (eq (v 0) (v 1)) (im (el (v 0) (v 2)) (el (v 1) (v 2)))⟩),
   ("eqs", .definition 12 ⟨[may set, may set], wff, ∅⟩ ⟨[nat], al 2 (iff (el (v 2) (v 0)) (el (v 2) (v 1)))⟩),
   ("d0", .term 13 ⟨[], nat, ∅⟩),
   ("suc", .term 14 ⟨[may nat], nat, ∅⟩),
   ("peano1", .axiomDecl 15 ⟨[may nat], [], ne (suc (v 0)) zero⟩),
   ("peano2", .axiomDecl 16 ⟨[may nat, may nat], [], iff (eq (suc (v 0)) (suc (v 1))) (eq (v 0) (v 1))⟩),
   ("peano5", .axiomDecl 17 ⟨[.bound nat, may wff {0}], [],
      im (sb zero 0 (v 1)) (im (al 0 (im (v 1) (sb (suc (v 0)) 0 (v 1)))) (al 0 (v 1)))⟩),
   ("the", .term 15 ⟨[may set], nat, ∅⟩),
   ("theid", .axiomDecl 18 ⟨[.bound nat, may set, may nat], [],
      im (eqs (v 1) (ab 0 (eq (v 0) (v 2)))) (eq (the (v 1)) (v 2))⟩),
   ("the0", .axiomDecl 19 ⟨[.bound nat, .bound nat, may set], [],
      im (no (ex 1 (eqs (v 2) (ab 0 (eq (v 0) (v 1)))))) (eq (the (v 2)) zero)⟩),
   ("add", .term 16 ⟨[may nat, may nat], nat, ∅⟩),
   ("mul", .term 17 ⟨[may nat, may nat], nat, ∅⟩),
   ("addeq", .axiomDecl 20 ⟨[may nat, may nat, may nat, may nat], [],
      im (eq (v 0) (v 1)) (im (eq (v 2) (v 3)) (eq (add (v 0) (v 2)) (add (v 1) (v 3))))⟩),
   ("muleq", .axiomDecl 21 ⟨[may nat, may nat, may nat, may nat], [],
      im (eq (v 0) (v 1)) (im (eq (v 2) (v 3)) (eq (mul (v 0) (v 2)) (mul (v 1) (v 3))))⟩),
   ("add0", .axiomDecl 22 ⟨[may nat], [], eq (add (v 0) zero) (v 0)⟩),
   ("addS", .axiomDecl 23 ⟨[may nat, may nat], [], eq (add (v 0) (suc (v 1))) (suc (add (v 0) (v 1)))⟩),
   ("mul0", .axiomDecl 24 ⟨[may nat], [], eq (mul (v 0) zero) zero⟩),
   ("mulS", .axiomDecl 25 ⟨[may nat, may nat], [], eq (mul (v 0) (suc (v 1))) (add (mul (v 0) (v 1)) (v 0))⟩)]

/-! ## The table -/

/-- The table that a list of declarations gives, without checking them. -/
def collect (T : Kernel.Theory) (as : List Admission) : Kernel.Theory := as.foldl (fun T a => a.insert T) T

/-- **The table of Peano arithmetic.** -/
def peano : Kernel.Theory := collect {} (declarations.map Prod.snd)

/-- **MM0 admits every declaration**, after those before it. -/
theorem peano_runs : Theory.Runs {} (declarations.map Prod.snd) peano :=
  (Theory.run_eq_some_iff _ _ _).mp (by kernel_reflexivity)

theorem peano_binders : binderSortsNonFree peano = true := by decide +kernel

/-- No term declares that its result depends on a bound argument. -/
theorem peano_independent : ∀ p ∈ peano.terms, p.2.dependencies = ∅ := by decide +kernel

/-- **The table satisfies the conditions of the agreement theorem.** -/
theorem peano_admitted : Admitted peano where
  runs := ⟨_, peano_runs⟩
  independent known := peano_independent _ (lookup_mem known)
  binders known _ _ here := binderSortsNonFree_term peano_binders known _ (List.mem_of_getElem? here)

theorem peano_scopes : ∀ p ∈ peano.definitions, ∀ d ∈ peano.termSignature p.1,
    inScope peano.termSignature d.arguments p.2.expression [] [] = true := by decide +kernel

/-- The definitions use their arguments in scope. -/
theorem peano_uses : ∀ f, UsesInScope peano.termSignature (symbolValue peano.termSignature peano.definitions) f :=
  uses_in_scope peano_admitted.sound.defined fun _ _ found d known => peano_scopes _ (lookup_mem found) d known

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
