"""Ask the checker generated from LeanQuotients.module about declarations of inductive types and quotients.

The right declarations must be admitted with exactly their text.  The recursors must have the types that Lean 4.38
gives them, and compute as in Lean.  Every wrong declaration stands beside a right one that differs from it in one
place.  Its proof is right but for one inference, whose condition does not hold; the checker must refuse it."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from lean_inductive_proofs import Fails, Library, article, paragraphs

# An article may end in a claim about its declarations.
CLAIMS = '''
import "LeanQuotients.module" as lean

Module Claims {
  Theory Claims() {
    lean.Quotients()
    Types { Claim; }
    Terms {
      HasType . h:Head, T:Expr |- "HasType" h T : Claim;
      Equal . a:Expr, b:Expr, T:Expr |- "Equal" a b T : Claim;
      ForAll . ^u.C:[Level -> Claim] |- "ForAll" C : Claim;
      Therefore . C:Claim |- "Therefore" C : Article;
    }
    Judgments { holds(Claim); }
    Inferences {
      eq ::= _ ≡ _ : _;
      level ::= _ ≈ _;

      HasType . h:Head, T:Expr, V:Value | says(h, (Says T V)) |- holds((HasType h T));
      Equal . a:Expr, b:Expr, T:Expr | a ≡ b : T |- holds((Equal a b T));
      ForAll . C:Level -> Claim | fresh u:Level with u ≈ u in { holds(?C[u]) } |- holds((ForAll ^u.?C[u]));
      Therefore . p:Policy, C:Claim | holds(C) |- checked(p, (Therefore C));
    }
  }
  theory Claims()
}
'''

LIBRARY = '''
Nat zero succ : Inductive 1 Large Recursive.
  Former Type ^Nat.  Where.  Constructor Nat.  Constructor (Nat -> Nat).  Complete.  Done

Bool false true : Inductive 1 Large NonRecursive.
  Former Type ^Bool.  Where.  Constructor Bool.  Constructor Bool.  Complete.  Done

True intro : Inductive 0 WithK Large NonRecursive.
  Former Prop ^True.  Where.  Structure WithEta.  Constructor True.  Complete.  Done

False : Inductive 0 Large NonRecursive.
  Former Prop ^False.  Where.  Complete.  Done

Eq.{u} refl : Inductive 0 WithK Large NonRecursive.
  Parameter (Sort u) ^A.  Parameter A ^a.  Former (A -> Prop) ^Eq.  Where.
    Constructor (Eq a).  Complete.  Done

And intro : Inductive 0 Large NonRecursive.
  Parameter Prop ^a.  Parameter Prop ^b.  Former Prop ^And.  Where.
    Structure WithEta.  Constructor (a -> b -> And).  Complete.  Done

Or inl inr : Inductive 0 Small NonRecursive.
  Parameter Prop ^a.  Parameter Prop ^b.  Former Prop ^Or.  Where.
    Constructor (a -> Or).  Constructor (b -> Or).  Complete.  Done

Exists.{u} intro : Inductive 0 Unbounded NonRecursive.
  Parameter (Sort u) ^A.  Parameter (A -> Prop) ^p.  Former Prop ^Exists.  Where.
    Constructor ((a : A) -> p a -> Exists).  Complete.  Done

Subtype.{u} mk : Inductive (max 1 u) Large NonRecursive.
  Parameter (Sort u) ^A.  Parameter (A -> Prop) ^p.  Former (Sort (max 1 u)) ^Subtype.  Where.
    Structure WithEta.  Constructor ((a : A) -> p a -> Subtype).  Complete.  Done

PUnit.{u} unit : Inductive u Large NonRecursive.
  Former (Sort u) ^PUnit.  Where.  Structure WithEta.  Constructor PUnit.  Complete.  Done

Prod.{u, v} mk : Inductive ((max u v)+1) Large NonRecursive.
  Parameter (Type u) ^A.  Parameter (Type v) ^B.  Former (Type (max u v)) ^Prod.  Where.
    Structure WithEta.  Constructor (A -> B -> Prod).  Complete.  Done

List.{u} nil cons : Inductive (u+1) Large Recursive.
  Parameter (Type u) ^A.  Former (Type u) ^List.  Where.
    Constructor List.  Constructor (A -> List -> List).  Complete.  Done

Acc.{u} intro : Inductive 0 Unbounded Recursive.
  Parameter (Sort u) ^A.  Parameter (A -> A -> Prop) ^r.  Former (A -> Prop) ^Acc.  Where.
    Constructor ((x : A) -> ((y : A) -> r y x -> Acc y) -> Acc x).  Complete.  Done

Vector.{u} nil cons : Inductive (u+1) Large Recursive.
  Parameter (Type u) ^A.  Former (Nat -> Type u) ^Vector.  Where.
    Constructor (Vector Nat.zero).
    Constructor ((n : Nat) -> A -> Vector n -> Vector (Nat.succ n)).  Complete.  Done

W.{u, v} sup : Inductive ((max u v)+1) Large Recursive.
  Parameter (Type u) ^A.  Parameter (A -> Type v) ^B.  Former (Type (max u v)) ^W.  Where.
    Constructor ((a : A) -> (B a -> W) -> W).  Complete.  Done

Even zero succ, Odd succ : Inductive 0 Unbounded Recursive.
  Former (Nat -> Prop) ^Even.  Former (Nat -> Prop) ^Odd.  Where.
    Constructor (Even Nat.zero).  Constructor ((n : Nat) -> Odd n -> Even (Nat.succ n)).  Complete.
    Constructor ((n : Nat) -> Even n -> Odd (Nat.succ n)).  Complete.  Done

Tree.{u} node : Inductive (u+1) Large Recursive.
  Parameter (Type u) ^A.  Former (Type u) ^Tree.  Nested (List.{u} Tree) (Type u) ^Trees.  Where.
    Constructor (A -> Trees -> Tree).  Complete.
    Repeats.  Repeated (List.nil.{u} Tree) Trees.
      Repeated (List.cons.{u} Tree) (Tree -> Trees -> Trees).  Complete.  Done

Forest leaf branch, Branches none more : Inductive 1 Large Recursive.
  Parameter Type ^A.  Former Type ^Forest.  Former Type ^Branches.  Where.
    Constructor Forest.  Constructor (A -> Branches -> Forest).  Complete.
    Constructor Branches.  Constructor (Forest -> Branches -> Branches).  Complete.  Done

Chain link : Inductive 1 Large Recursive.
  Parameter Type ^A.  Former Type ^Chain.  Where.
    Structure WithoutEta.  Constructor (A -> Chain -> Chain).  Complete.  Done

Same refl : Inductive 0 Small NonRecursive.
  Parameter Prop ^A.  Former Prop ^Same.  Where.  Constructor Same.  Complete.  Done

SameK refl : Inductive 0 WithK Small NonRecursive.
  Parameter Prop ^A.  Former Prop ^SameK.  Where.  Constructor SameK.  Complete.  Done

Any any : Inductive 0 Unbounded NonRecursive.
  Parameter Prop ^A.  Former Prop ^Any.  Where.  Constructor (Nat -> A -> Any).  Complete.  Done

Total.{u} total : Inductive 0 Unbounded NonRecursive.
  Parameter (Sort u) ^A.  Parameter A ^a.  Former (A -> Prop) ^Total.  Where.
    Constructor ((b : A) -> Total b).  Complete.  Done

Void : Inductive 1 Large NonRecursive.
  Parameter Type ^A.  Former Type ^Void.  Where.  Complete.  Done

HighVoid : Inductive 2 Large NonRecursive.
  Parameter Type ^A.  Former (Type 1) ^HighVoid.  Where.  Complete.  Done

Nowhere : Inductive 1 Large NonRecursive.
  Parameter Type ^A.  Former (Nat -> Type) ^Nowhere.  Where.  Complete.  Done

Box box : Inductive 1 Large NonRecursive.
  Parameter Type ^A.  Former Type ^Box.  Where.  Structure WithEta.  Constructor (A -> Box).  Complete.  Done

Bag bag : Inductive 1 Large NonRecursive.
  Parameter Type ^A.  Former Type ^Bag.  Where.  Structure WithoutEta.  Constructor (A -> Bag).  Complete.  Done

Stalk grow, Leaf bud open : Inductive 1 Large Recursive.
  Former Type ^Stalk.  Former Type ^Leaf.  Where.
    Structure WithoutEta.  Constructor (Nat -> Leaf -> Stalk).  Complete.
    Constructor Leaf.  Constructor (Stalk -> Leaf).  Complete.  Done

Grove plant : Inductive 1 Large Recursive.
  Former Type ^Grove.  Nested (Tree.{0} Grove) Type ^One.  Nested (List.{0} (Tree.{0} Grove)) Type ^More.  Where.
    Structure WithoutEta.  Constructor (One -> Grove).  Complete.
    Repeats.  Repeated (Tree.node.{0} Grove) (Grove -> More -> One).  Complete.
      Repeated (List.nil.{0} (Tree.{0} Grove)) More.
      Repeated (List.cons.{0} (Tree.{0} Grove)) (One -> More -> More).  Complete.  Done

Quot.{u} mk : Quotient Eq u

every_class.{u} (A : Sort u) (r : A -> A -> Prop) (C : Quot.{u} A r -> Prop) (h : (a : A) -> C (Quot.mk.{u} A r a))
    (q : Quot.{u} A r) : C q := Quot.ind.{u} A r C h q
'''

# The types of constants in Lean 4.38.
TYPES = '''
Odd.succ : (n : Nat) -> Even n -> Odd (Nat.succ n)

Tree.node.{u} : (A : Type u) -> A -> List.{u} (Tree.{u} A) -> Tree.{u} A

Leaf.open : Stalk -> Leaf

Grove.plant : Tree.{0} Grove -> Grove

Quot.{u} : (A : Sort u) -> (r : A -> A -> Prop) -> Sort (max 1 u)

Quot.mk.{u} : (A : Sort u) -> (r : A -> A -> Prop) -> A -> Quot.{u} A r

Nat.rec.{m} : (C : Nat -> Sort m) -> C Nat.zero -> ((n : Nat) -> C n -> C (Nat.succ n)) ->
  (t : Nat) -> C t

False.rec.{m} : (C : False -> Sort m) -> (t : False) -> C t

Eq.rec.{m, u} : (A : Sort u) -> (a : A) -> (C : (b : A) -> Eq.{u} A a b -> Sort m) ->
  C a (Eq.refl.{u} A a) -> (b : A) -> (t : Eq.{u} A a b) -> C b t

And.rec.{m} : (a b : Prop) -> (C : And a b -> Sort m) -> ((x : a) -> (y : b) -> C (And.intro a b x y)) ->
  (t : And a b) -> C t

Or.rec : (a b : Prop) -> (C : Or a b -> Prop) -> ((x : a) -> C (Or.inl a b x)) ->
  ((y : b) -> C (Or.inr a b y)) -> (t : Or a b) -> C t

List.rec.{m, u} : (A : Type u) -> (C : List.{u} A -> Sort m) -> C (List.nil.{u} A) ->
  ((a : A) -> (as : List.{u} A) -> C as -> C (List.cons.{u} A a as)) ->
  (t : List.{u} A) -> C t

Acc.rec.{u} : (A : Sort u) -> (r : A -> A -> Prop) -> (C : (x : A) -> Acc.{u} A r x -> Prop) ->
  ((x : A) -> (h : (y : A) -> r y x -> Acc.{u} A r y) -> ((y : A) -> (l : r y x) -> C y (h y l)) ->
    C x (Acc.intro.{u} A r x h)) ->
  (x : A) -> (t : Acc.{u} A r x) -> C x t

Vector.rec.{m, u} : (A : Type u) -> (C : (n : Nat) -> Vector.{u} A n -> Sort m) ->
  C Nat.zero (Vector.nil.{u} A) ->
  ((n : Nat) -> (a : A) -> (as : Vector.{u} A n) -> C n as ->
    C (Nat.succ n) (Vector.cons.{u} A n a as)) ->
  (n : Nat) -> (t : Vector.{u} A n) -> C n t

W.rec.{m, u, v} : (A : Type u) -> (B : A -> Type v) -> (C : W.{u, v} A B -> Sort m) ->
  ((a : A) -> (f : B a -> W.{u, v} A B) -> ((b : B a) -> C (f b)) -> C (W.sup.{u, v} A B a f)) ->
  (t : W.{u, v} A B) -> C t

Even.rec : (C : (n : Nat) -> Even n -> Prop) -> (D : (n : Nat) -> Odd n -> Prop) ->
  C Nat.zero Even.zero ->
  ((n : Nat) -> (h : Odd n) -> D n h -> C (Nat.succ n) (Even.succ n h)) ->
  ((n : Nat) -> (h : Even n) -> C n h -> D (Nat.succ n) (Odd.succ n h)) ->
  (n : Nat) -> (t : Even n) -> C n t

Odd.rec : (C : (n : Nat) -> Even n -> Prop) -> (D : (n : Nat) -> Odd n -> Prop) ->
  C Nat.zero Even.zero ->
  ((n : Nat) -> (h : Odd n) -> D n h -> C (Nat.succ n) (Even.succ n h)) ->
  ((n : Nat) -> (h : Even n) -> C n h -> D (Nat.succ n) (Odd.succ n h)) ->
  (n : Nat) -> (t : Odd n) -> D n t

Tree.rec.{m, u} : (A : Type u) -> (C : Tree.{u} A -> Sort m) -> (D : List.{u} (Tree.{u} A) -> Sort m) ->
  ((a : A) -> (ts : List.{u} (Tree.{u} A)) -> D ts -> C (Tree.node.{u} A a ts)) ->
  D (List.nil.{u} (Tree.{u} A)) ->
  ((t : Tree.{u} A) -> (ts : List.{u} (Tree.{u} A)) -> C t -> D ts -> D (List.cons.{u} (Tree.{u} A) t ts)) ->
  (t : Tree.{u} A) -> C t

Tree.rec_1.{m, u} : (A : Type u) -> (C : Tree.{u} A -> Sort m) -> (D : List.{u} (Tree.{u} A) -> Sort m) ->
  ((a : A) -> (ts : List.{u} (Tree.{u} A)) -> D ts -> C (Tree.node.{u} A a ts)) ->
  D (List.nil.{u} (Tree.{u} A)) ->
  ((t : Tree.{u} A) -> (ts : List.{u} (Tree.{u} A)) -> C t -> D ts -> D (List.cons.{u} (Tree.{u} A) t ts)) ->
  (ts : List.{u} (Tree.{u} A)) -> D ts

Grove.rec_2.{m} : (C : Grove -> Sort m) -> (D : Tree.{0} Grove -> Sort m) ->
  (E : List.{0} (Tree.{0} Grove) -> Sort m) ->
  ((t : Tree.{0} Grove) -> D t -> C (Grove.plant t)) ->
  ((g : Grove) -> (ts : List.{0} (Tree.{0} Grove)) -> C g -> E ts -> D (Tree.node.{0} Grove g ts)) ->
  E (List.nil.{0} (Tree.{0} Grove)) ->
  ((t : Tree.{0} Grove) -> (ts : List.{0} (Tree.{0} Grove)) -> D t -> E ts ->
    E (List.cons.{0} (Tree.{0} Grove) t ts)) ->
  (ts : List.{0} (Tree.{0} Grove)) -> E ts

Quot.lift.{u, v} : (A : Sort u) -> (r : A -> A -> Prop) -> (B : Sort v) -> (f : A -> B) ->
  ((a b : A) -> r a b -> Eq.{v} B (f a) (f b)) -> Quot.{u} A r -> B

Quot.ind.{u} : (A : Sort u) -> (r : A -> A -> Prop) -> (C : Quot.{u} A r -> Prop) ->
  ((a : A) -> C (Quot.mk.{u} A r a)) -> (q : Quot.{u} A r) -> C q
'''

# Equations that hold by computation, by eta and by the irrelevance of proofs.
EQUATIONS = '''
Nat_rec_zero.{m} (C : Nat -> Sort m) (z : C Nat.zero) (s : (n : Nat) -> C n -> C (Nat.succ n)) :
  Nat.rec.{m} C z s Nat.zero = z : C Nat.zero

Nat_rec_succ.{m} (C : Nat -> Sort m) (z : C Nat.zero) (s : (n : Nat) -> C n -> C (Nat.succ n)) (n : Nat) :
  Nat.rec.{m} C z s (Nat.succ n) = s n (Nat.rec.{m} C z s n) : C (Nat.succ n)

W_rec_sup.{m, u, v} (A : Type u) (B : A -> Type v) (C : W.{u, v} A B -> Sort m)
    (s : (a : A) -> (f : B a -> W.{u, v} A B) -> ((b : B a) -> C (f b)) -> C (W.sup.{u, v} A B a f))
    (a : A) (f : B a -> W.{u, v} A B) :
  W.rec.{m, u, v} A B C s (W.sup.{u, v} A B a f) = s a f (fun (b : B a) => W.rec.{m, u, v} A B C s (f b)) :
    C (W.sup.{u, v} A B a f)

Vector_rec_cons.{m, u} (A : Type u) (C : (n : Nat) -> Vector.{u} A n -> Sort m)
    (z : C Nat.zero (Vector.nil.{u} A))
    (s : (n : Nat) -> (a : A) -> (as : Vector.{u} A n) -> C n as -> C (Nat.succ n) (Vector.cons.{u} A n a as))
    (n : Nat) (a : A) (as : Vector.{u} A n) :
  Vector.rec.{m, u} A C z s (Nat.succ n) (Vector.cons.{u} A n a as) = s n a as (Vector.rec.{m, u} A C z s n as) :
    C (Nat.succ n) (Vector.cons.{u} A n a as)

Tree_rec_node.{m} (A : Type) (C : Tree.{0} A -> Sort m) (D : List.{0} (Tree.{0} A) -> Sort m)
    (n : (a : A) -> (ts : List.{0} (Tree.{0} A)) -> D ts -> C (Tree.node.{0} A a ts))
    (z : D (List.nil.{0} (Tree.{0} A)))
    (s : (t : Tree.{0} A) -> (ts : List.{0} (Tree.{0} A)) -> C t -> D ts -> D (List.cons.{0} (Tree.{0} A) t ts))
    (a : A) (ts : List.{0} (Tree.{0} A)) :
  Tree.rec.{m, 0} A C D n z s (Tree.node.{0} A a ts) = n a ts (Tree.rec_1.{m, 0} A C D n z s ts) :
    C (Tree.node.{0} A a ts)

Tree_rec_1_cons.{m} (A : Type) (C : Tree.{0} A -> Sort m) (D : List.{0} (Tree.{0} A) -> Sort m)
    (n : (a : A) -> (ts : List.{0} (Tree.{0} A)) -> D ts -> C (Tree.node.{0} A a ts))
    (z : D (List.nil.{0} (Tree.{0} A)))
    (s : (t : Tree.{0} A) -> (ts : List.{0} (Tree.{0} A)) -> C t -> D ts -> D (List.cons.{0} (Tree.{0} A) t ts))
    (t : Tree.{0} A) (ts : List.{0} (Tree.{0} A)) :
  Tree.rec_1.{m, 0} A C D n z s (List.cons.{0} (Tree.{0} A) t ts)
      = s t ts (Tree.rec.{m, 0} A C D n z s t) (Tree.rec_1.{m, 0} A C D n z s ts) :
    D (List.cons.{0} (Tree.{0} A) t ts)

Eq_rec_any.{m} (A : Type) (a : A) (C : (b : A) -> Eq.{1} A a b -> Sort m) (z : C a (Eq.refl.{1} A a))
    (h : Eq.{1} A a a) :
  Eq.rec.{m, 1} A a C z a h = z : C a h

Prod_fst (A B : Type) (a : A) (b : B) : Prod.1 (Prod.mk.{0, 0} A B a b) = a : A

Prod_snd (A B : Type) (a : A) (b : B) : Prod.2 (Prod.mk.{0, 0} A B a b) = b : B

Subtype_property.{u} (A : Sort u) (p : A -> Prop) (x : Subtype.{u} A p) :
  Subtype.2 x = Subtype.2 x : p (Subtype.1 x)

Prod_eta (A B : Type) (p : Prod.{0, 0} A B) :
  Prod.mk.{0, 0} A B (Prod.1 p) (Prod.2 p) = p : Prod.{0, 0} A B

And_rec_any (a b : Prop) (C : And a b -> Type) (f : (x : a) -> (y : b) -> C (And.intro a b x y)) (h : And a b) :
  And.rec.{1} a b C f h = f (And.1 h) (And.2 h) : C h

PUnit_eta.{u} (a b : PUnit.{u}) : a = b : PUnit.{u}

Chain_head (A : Type) (a : A) (c : Chain A) : Chain.1 (Chain.link A a c) = a : A

Quot_lift_mk.{u, v} (A : Sort u) (r : A -> A -> Prop) (B : Sort v) (f : A -> B)
    (h : (a b : A) -> r a b -> Eq.{v} B (f a) (f b)) (a : A) :
  Quot.lift.{u, v} A r B f h (Quot.mk.{u} A r a) = f a : B
'''

# (what is wrong, the inferences whose conditions do not hold, the declaration or claim).  In [right | wrong] the
# two differ.
PAIRS = [
    # What is said of a constant comes from the text of its declaration.
    ('the type of a type, from another text', 'TypeMember', 'Bool : [Type | Prop]'),
    ('the type of a constructor, from another text', 'ConstructorMember', 'Nat.zero : [Nat | (Nat -> Nat)]'),
    ('the type of a recursor, from another text', 'RecursorMember', '''
     Bool.rec.{m} : (C : Bool -> Sort m) -> C Bool.false ->
       [(C Bool.true -> (b : Bool) -> C b) | ((b : Bool) -> C b)]'''),
    ('the equation of a recursor, from another text', 'Computation', '''
     false.{m} (C : Bool -> Sort m) (f : C Bool.false) [(t : C Bool.true) | ] :
       Bool.rec.{m} C f [t | ] Bool.false = f : C Bool.false'''),

    # Everything in a declaration has a type.
    ('a parameter over something that is not a type', 'Conv', '''
     T c : Inductive 1 Large NonRecursive.  Parameter [Nat | Nat.zero] ^n.
       Former Type ^T.  Where.  Constructor T.  Complete.  Done'''),
    ('indices in something that is not a type', 'Conv', '''
     T : Inductive 1 Large NonRecursive.  Former ([Nat | Nat.zero] -> Type) ^T.  Where.  Complete.  Done'''),
    ('a field over something that is not a type', 'Conv', '''
     T c : Inductive 1 Large NonRecursive.
       Former Type ^T.  Where.  Constructor ([Nat | Nat.zero] -> T).  Complete.  Done'''),
    ('an index of another type', 'Conv', '''
     T c : Inductive 1 Large NonRecursive.
       Former (Nat -> Type) ^T.  Where.  Constructor (T [Nat.zero | Bool.true]).  Complete.  Done'''),
    ('a nested type with another type', 'Conv', '''
     T c : Inductive 1 Large NonRecursive.
       Former Type ^T.  Nested (Nowhere T) ([Nat | Bool] -> Type) ^N.  Where.  Constructor T.  Complete.
         Repeats.  Complete.  Done'''),

    # Universes.
    ('a field above the universe of the type', 'BelowLevel', '''
     T c d : Inductive 1 Large NonRecursive.
       Former Type ^T.  Where.  Constructor T.  Constructor ([Nat | Type] -> T).  Complete.  Done'''),
    ('a field in the universe of a parameter', 'BelowLevel', '''
     T.{u} c, S d : Inductive [(max 1 u) | 1] Large NonRecursive.  Parameter (Sort u) ^A.
       Former (Sort [(max 1 u) | 1]) ^T.  Former (Sort [(max 1 u) | 1]) ^S.  Where.
         Constructor T.  Complete.  Constructor (A -> S).  Complete.  Done'''),
    ('a field of any universe in a proposition that is not unbounded', 'BelowLevel', '''
     T c : Inductive 0 [Unbounded | Small] NonRecursive.
       Former Prop ^T.  Where.  Constructor (Nat -> T).  Complete.  Done'''),
    ('a function type at the end of the fields', 'FieldsEnd', '''
     T c : Inductive 0 Large NonRecursive.
       Former Prop ^T.  Where.  Structure WithEta.  Constructor ([True | Bool] -> T).  Complete.  Done'''),
    ('two types in different universes', 'AritySort', '''
     T c, S : Inductive 1 Large NonRecursive.  Former Type ^T.  Former (Nat -> [Type | (Type 1)]) ^S.  Where.
       Constructor T.  Complete.  Complete.  Done'''),
    ('the type of a new type mentions a new type', 'RecursionType', '''
     T c, S : Inductive 1 Large NonRecursive.
       Former Type ^T.  Former ([Nat | T] -> Type) ^S.  Where.  Constructor T.  Complete.  Complete.  Done'''),

    # Elimination.
    ('a choice in what may be a proposition', 'EliminatesType', '''
     T.{u} a b : Inductive [(max 1 u) | u] Large NonRecursive.
       Former (Sort [(max 1 u) | u]) ^T.  Where.  Constructor T.  Constructor T.  Complete.  Done'''),
    ('a choice between two propositions', 'EliminatesType', '''
     T, S : Inductive 0 [Small | Large] NonRecursive.
       Former Prop ^T.  Former Prop ^S.  Where.  Complete.  Complete.  Done'''),
    ('one constructor without eta', 'EliminatesType', '''
     T c : Inductive 0 Large NonRecursive.
       Former Prop ^T.  Where.  Structure [WithEta | WithoutEta].  Constructor (True -> T).  Complete.  Done'''),
    ('fields of any universe above Prop', 'EliminatesUnbounded', '''
     T c : Inductive [0 | 1] Unbounded NonRecursive.
       Former [Prop | Type] ^T.  Where.  Constructor (Nat -> T).  Complete.  Done'''),
    ('K above Prop', 'EliminatesConstant', '''
     T c : Inductive [0 | 1] WithK Large NonRecursive.
       Former [Prop | Type] ^T.  Where.  Constructor T.  Complete.  Done'''),
    ('K with a field', 'AppliedType', '''
     T c : Inductive 0 WithK Large NonRecursive.  Parameter Prop ^A.
       Former Prop ^T.  Where.  Structure WithEta.  Constructor [T | (A -> T)].  Complete.  Done'''),
    ('a number from a disjunction', 'IntoProp', '''
     which (h : Or True True) : [True | Bool] :=
       Or.rec.{[0 | 1]} True True (fun (x : Or True True) => [True | Bool])
         (fun (x : True) => [x | Bool.true]) (fun (x : True) => [x | Bool.false]) h'''),
    ('a number from a constructor of a disjunction', 'IntoProp', '''
     left (a b : Prop) (C : Or a b -> Sort [0 | 1]) (f : (x : a) -> C (Or.inl a b x))
         (g : (y : b) -> C (Or.inr a b y)) (x : a) :
       Or.rec.{[0 | 1]} a b C f g (Or.inl a b x) = f x : C (Or.inl a b x)'''),
    ('a number from a proposition with K that is eliminated into Prop', 'IntoProp', '''
     number (A : Prop) (h : SameK A) : [SameK A | Nat] :=
       SameK.rec.{[0 | 1]} A (fun (x : SameK A) => [SameK A | Nat]) [h | Nat.zero] h'''),
    ('the witness of an existential statement', 'IntoUnbounded', '''
     witness (A : Type) (p : A -> Prop) (h : Exists.{1} A p) : [Exists.{1} A p | A] :=
       Exists.rec.{[0 | 1], 1} A p (fun (x : Exists.{1} A p) => [Exists.{1} A p | A])
         (fun (a : A) (x : p a) => [Exists.intro.{1} A p a x | a]) h'''),

    # Structures.
    ('eta for a recursive type', 'ExtensionalEta', '''
     T c : Inductive 1 Large Recursive.
       Former Type ^T.  Where.  Structure [WithoutEta | WithEta].  Constructor (T -> T).  Complete.  Done'''),
    ('a recursive field that is not announced', 'MinorRecursive', '''
     T c : Inductive 1 Large NonRecursive.
       Former Type ^T.  Where.  Structure WithEta.  Constructor ([Nat | T] -> T).  Complete.  Done'''),
    ('projections of a family', 'MethodsStructure', '''
     T c : Inductive 1 Large NonRecursive.
       Former [Type | (Nat -> Type)] ^T.  Where.
         Structure WithEta.  Constructor [T | (T Nat.zero)].  Complete.  Done'''),
    ('projections with two constructors', 'MethodsStructure', '''
     T c d : Inductive 1 Large NonRecursive.
       Former Type ^T.  Where.  [ | Structure WithoutEta.]  Constructor T.  Constructor T.  Complete.  Done'''),
    ('projections of a proposition with fields of any universe', 'BoundedSmall', '''
     T c : Inductive 0 [Small | Unbounded] NonRecursive.
       Former Prop ^T.  Where.  Structure WithoutEta.  Constructor (True -> T).  Complete.  Done'''),
    ('a projection of an existential statement', 'StructureOf', '''
     witness (A : Type) (p : A -> Prop) (x : [Subtype | Exists].{1} A p) : A := [Subtype | Exists].1 x'''),
    ('a projection of a constructor of an existential statement', 'StructureOf', '''
     witness (A : Type) (p : A -> Prop) (a : A) (h : p a) :
       [Subtype | Exists].1 ([Subtype.mk | Exists.intro].{1} A p a h) = a : A'''),
    ('a projection by the name of another structure', 'FieldOf', '''
     first (A : Type) (p : A -> Prop) (x : Subtype.{1} A p) : A := [Subtype | Prod].1 x'''),
    ('the projection of another field', 'ArgumentLast', '''
     first (A : Type) (a b : A) : Prod.1 (Prod.mk.{0, 0} A A a b) = [a | b] : A'''),
    ('a projection of a pair without a type', 'Conv', '''
     first (A : Type) (a : A) (n : Nat) : Prod.1 (Prod.mk.{0, 0} A A [a | n] a) = [a | n] : A'''),
    ('eta for a structure without it', 'Extensionality', '''
     eta (A : Type) (x : [Box | Bag] A) : [Box.box | Bag.bag] A ([Box | Bag].1 x) = x : [Box | Bag] A'''),
    ('eta for an element without a type', 'Conv', '''
     eta (A : Type) (f : A -> Box A) (a : A) (n : Nat) : Box.box A (Box.1 (f [a | n])) = f [a | n] : Box A'''),

    # Constructors.
    ('two constructors that are equal', 'Constant', '''
     equal : Bool.true = [Bool.true | Bool.false] : Bool'''),
    ('a field that uses a new type as an argument', 'MinorField', '''
     T c : Inductive 1 Large NonRecursive.
       Former Type ^T.  Where.  Constructor (([Nat | T] -> Nat) -> T).  Complete.  Done'''),
    ('a function from a new type to itself', 'RecursiveOver', '''
     T c : Inductive 1 Large Recursive.
       Former Type ^T.  Where.  Constructor (([Nat | T] -> T) -> T).  Complete.  Done'''),
    ('a new type as an index', 'AtIndex', '''
     T, S c : Inductive 1 Large NonRecursive.  Former Type ^T.  Former (Type -> Type) ^S.  Where.
         Complete.  Constructor (S [Nat | T]).  Complete.  Done'''),
    ('a constructor that ends in another new type', 'MinorEnd', '''
     T c, S : Inductive 1 Large NonRecursive.
       Former Type ^T.  Former Type ^S.  Where.  Constructor [T | S].  Complete.  Complete.  Done'''),

    # Nested types.
    ('a constructor of its own for a nested type', 'MethodsConstructor', '''
     T c : Inductive 1 Large Recursive.
       Former Type ^T.  Nested (List.{0} T) Type ^Ts.  Where.
         Constructor (Ts -> T).  Complete.  [ | Constructor Ts.]
         Repeats.  Repeated (List.nil.{0} T) Ts.  Repeated (List.cons.{0} T) (T -> Ts -> Ts).  Complete.  Done'''),
    ('a type nested without its constructors', 'InstanceStart', '''
     T c : Inductive 1 Large NonRecursive.
       Former Type ^T.  Nested [(Void T) | Nat] Type ^N.  Where.  Constructor (Void Nat -> T).  Complete.
         Repeats.  Complete.  Done'''),
    ('a constructor that is not repeated', 'RepeatedDone', '''
     T c : Inductive 1 Large Recursive.
       Former Type ^T.  Nested (List.{0} T) Type ^Ts.  Where.  Constructor (Ts -> T).  Complete.
         Repeats.  [Repeated (List.nil.{0} T) Ts.  Repeated (List.cons.{0} T) (T -> Ts -> Ts).  Complete.
                   | ]  Done'''),
    ('a nested type twice, its constructors once', 'RepeatedDone', '''
     T c : Inductive 1 Large Recursive.
       Former Type ^T.  Nested (List.{0} T) Type ^Ts.  Nested (List.{0} T) Type ^Us.  Where.
         Constructor (Ts -> Us -> T).  Complete.
         Repeats.  Repeated (List.nil.{0} T) Ts.  Repeated (List.cons.{0} T) (T -> Ts -> Ts).  Complete.
           [Repeated (List.nil.{0} T) Us.  Repeated (List.cons.{0} T) (T -> Us -> Us).  Complete. | ]  Done'''),
    ('a repeated constructor with another type', 'RepeatedConstructor', '''
     T c : Inductive 1 Large Recursive.
       Former Type ^T.  Nested (List.{0} T) Type ^Ts.  Where.  Constructor (Ts -> T).  Complete.
         Repeats.  Repeated (List.nil.{0} T) Ts.
           Repeated (List.cons.{0} T) [(T -> Ts -> Ts) | (T -> Ts)].  Complete.  Done'''),
    ('another constructor repeated', 'RepeatedConstructor', '''
     T c : Inductive 1 Large Recursive.
       Former Type ^T.  Nested (Forest T) Type ^F.  Nested (Branches T) Type ^B.  Where.
         Constructor (F -> T).  Complete.
         Repeats.  Repeated (Forest.leaf T) F.  Repeated (Forest.branch T) (T -> B -> F).  Complete.
           Repeated ([Branches | Forest].[none | leaf] T) B.
           Repeated (Branches.more T) (F -> B -> B).  Complete.  Done'''),
    ('the types of another declaration in another order', 'NestedCopy CopyType RepeatedConstructor', '''
     T c : Inductive 1 Large Recursive.
       Former Type ^T.  Nested ([Forest | Branches] T) Type ^F.  Nested ([Branches | Forest] T) Type ^B.  Where.
         Constructor (F -> T).  Complete.
         Repeats.  Repeated (Forest.leaf T) F.  Repeated (Forest.branch T) (T -> B -> F).  Complete.
           Repeated (Branches.none T) B.  Repeated (Branches.more T) (F -> B -> B).  Complete.  Done'''),
    ('a nested type taken for what it stands for', 'Nested', '''
     T c : Inductive 1 Large Recursive.
       Former Type ^T.  Nested (Prod.{0, 0} Nat T) Type ^N.  Where.
         Constructor ((p : N) -> (q : Prod.{0, 0} Nat Nat) -> Eq.{1} Nat (Prod.1 [q | p]) Nat.zero -> T).
         Complete.  Repeats.  Repeated (Prod.mk.{0, 0} Nat T) (Nat -> T -> N).  Complete.  Done'''),
    ('a repeated constructor with a field above the universe', 'BelowLevel', '''
     T c : Inductive 0 [Unbounded | Small] Recursive.
       Former Prop ^T.  Nested (Any T) Prop ^N.  Where.  Constructor (N -> T).  Complete.
         Repeats.  Repeated (Any.any T) (Nat -> T -> N).  Complete.  Done'''),
    ('a type nested in a structure, with fields of any universe', 'BoundedSmall', '''
     T c : Inductive 0 [Small | Unbounded] Recursive.
       Former Prop ^T.  Nested (And T True) Prop ^N.  Where.  Constructor (N -> T).  Complete.
         Repeats.  Repeated (And.intro T True) (T -> True -> N).  Complete.  Done'''),
    ('a type nested in one with K', 'NestedCopy', '''
     T c : Inductive 0 Small Recursive.
       Former Prop ^T.  Nested ([Same | SameK] T) Prop ^N.  Where.  Constructor (N -> T).  Complete.
         Repeats.  Repeated ([Same | SameK].refl T) N.  Complete.  Done'''),
    ('a nested type in another universe', 'CopyType', '''
     T c : Inductive 1 Large NonRecursive.
       Former Type ^T.  Nested ([Void | HighVoid] T) [Type | (Type 1)] ^N.  Where.  Constructor T.  Complete.
         Repeats.  Complete.  Done'''),

    # Quotients.
    ('classes with a relation that is not the equality', 'DeclareQuotient', '''
     Q.{u} mk : Quotient [Eq | Total] u'''),
    ('the class of an element of another type', 'Conv', '''
     value (A B : Type) (r : A -> A -> Prop) (f : A -> B) (h : (a b : A) -> r a b -> Eq.{1} B (f a) (f b))
         (a : A) (n : Nat) :
       Quot.lift.{1, 1} A r B f h (Quot.mk.{1} A r [a | n]) = f [a | n] : B'''),
    ('a function on classes that does not respect the relation', 'Conv', '''
     value (A B : Type) (r : A -> A -> Prop) (f g : A -> B) (h : (a b : A) -> r a b -> Eq.{1} B (f a) (f b))
         (a : A) :
       Quot.lift.{1, 1} A r B [f | g] h (Quot.mk.{1} A r a) = [f | g] a : B'''),
]


def variants(source):
    """The right declaration and the wrong one"""
    return [re.sub(r'\[([^|\]]*)\|([^\]]*)\]', lambda found: found.group(side).strip(), source) for side in (1, 2)]


def compile_page(binary, compiler, directory):
    modules = Path(__file__).resolve().parents[2] / 'module'
    source, target, driver = (directory / name for name in ('claims.module', 'claims.tcalc', 'compile.metta'))
    source.write_text(CLAIMS, encoding='utf-8')
    quote = lambda path: json.dumps(str(path), ensure_ascii=False)
    driver.write_text(f'''!(import! &self {quote(compiler)})
!(case (gslt:compile-with-proofs {quote(source)} "Claims" (LCons {quote(modules)} LNil))
  (((Compiled $rules $frames $text) (fs:write {quote(target)} $text))
   ($bad $bad)))
''', encoding='utf-8')
    result = subprocess.run([binary, '--lang', 'petta', driver], text=True, capture_output=True, cwd=directory)
    if not target.is_file():
        raise RuntimeError(f'Compilation failed: {result.stdout[-400:]} {result.stderr[-400:]}')
    return target.read_text(encoding='utf-8')


def ask(binary, page, directory, questions):
    """Give each proof with the statement it is meant to show, and return the verdicts."""
    program = directory / 'questions.tcalc'
    program.write_text('\n'.join(['(budget 1000000000)', page, *(
        f'(query checked {proof} (out ("Sealed") {statement}))' for proof, statement in questions)]) + '\n',
        encoding='utf-8')
    result = subprocess.run([binary, '--lang', 'tcalc', program], text=True, capture_output=True)
    verdicts = re.findall(r'^\(queried checked (\w+)\)$', result.stdout, re.M)
    if len(verdicts) != len(questions) or set(verdicts) - {'answered', 'refused'}:
        raise RuntimeError(f'{len(questions)} questions, verdicts {verdicts[-3:]}: {result.stderr[-400:]}')
    return verdicts


def questions():
    """(what, the verdict that is right, the proof and its statement)"""
    library = Library(LIBRARY)
    for item in library.items:
        yield f'the declaration {item[0].split("_")[0]}', 'answered', article(library.with_needed(item))
    for source in paragraphs(TYPES) + paragraphs(EQUATIONS):
        yield source.split()[0], 'answered', article(library.with_needed(library.read(source)))
    for label, inference, source in PAIRS:
        right, wrong = (library.with_needed(library.read(part)) for part in variants(source))
        yield f'the right side of: {label}', 'answered', article(right)
        try:
            article(wrong)
        except Fails:
            yield label, 'refused', article(wrong, inference.split())
        else:
            raise RuntimeError(f'There is a proof of: {label}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--compiler', type=Path, required=True,
                        help='MeTTa library that provides gslt:compile-with-proofs')
    args = parser.parse_args()
    sys.setrecursionlimit(20000)
    labels, wanted, asked = zip(*questions())
    with tempfile.TemporaryDirectory() as work:
        directory, binary = Path(work), args.binary.resolve()
        page = compile_page(binary, args.compiler.resolve(), directory)
        verdicts = ask(binary, page, directory, asked)
    failed = [f'{label}: {verdict}' for label, want, verdict in zip(labels, wanted, verdicts) if verdict != want]
    print(f'{len(labels) - len(failed)} passed, {len(failed)} failed')
    if failed:
        raise SystemExit('\n'.join(failed))


if __name__ == '__main__':
    main()
