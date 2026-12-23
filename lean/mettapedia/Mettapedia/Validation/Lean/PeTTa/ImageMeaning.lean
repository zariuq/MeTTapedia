module

public import Mettapedia.Validation.Lean.PeTTa.Opening

/-!
# The four operations in the shared image space

Operations are distinguished by their authored tags. The meaning of an
image records the actual source tree, result tree and arguments in one
common graph. A retained hit thus has enough information for later
traversals even when operations have been interleaved.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace Terms

open Lean4Lean (VLevel)

def Leaf.localBound : Leaf → Nat
  | .localAt n _ => n+1
  | _ => 0

def Tree.localBound : Tree → Nat
  | .leaf l => l.localBound
  | .fork _ a b => max a.localBound b.localBound

/-- Abstract the local with the given level and type reference. -/
def Tree.close (n ty depth : Nat) : Tree → Tree
  | .leaf (.localAt m t) =>
    if m = n ∧ t = ty then .leaf (.bound depth) else .leaf (.localAt m t)
  | .leaf l => .leaf l
  | .fork k a b => .fork k (a.close n ty depth) (b.close n ty (depth+k.under))

/-- The first position at which both a key and an answer exist. -/
def atPlace {α : Type} [DecidableEq α] (x : α) : List α → List α → Option α
  | a::as, b::bs => if x = a then some b else atPlace x as bs
  | _, _ => none

deriving instance DecidableEq for Leaf, Tree

/-- The lower bound excludes subtrees which cannot contain a key.
A threshold of -1 allows replacement even at closed subtrees. -/
def Tree.put (floor : Int) (xs ys : List Tree) : Tree → Tree
  | .leaf l =>
    if (l.localBound : Int) ≤ floor then .leaf l
    else (atPlace (.leaf l) xs ys).getD (.leaf l)
  | .fork k a b =>
    if ((Tree.fork k a b).localBound : Int) ≤ floor then .fork k a b
    else (atPlace (.fork k a b) xs ys).getD (.fork k (a.put floor xs ys) (b.put floor xs ys))

/-- Substitution of universe parameters is structural. One certificate
is required for each parameter that actually occurs. -/
inductive Relabel (ps ls : List VLevel) : VLevel → VLevel → Prop
  | zero : Relabel ps ls .zero .zero
  | param {i v} : atPlace (.param i) ps ls = some v → Relabel ps ls (.param i) v
  | succ {a b} : Relabel ps ls a b → Relabel ps ls (.succ a) (.succ b)
  | max {a b c d} : Relabel ps ls a c → Relabel ps ls b d →
      Relabel ps ls (.max a b) (.max c d)
  | imax {a b c d} : Relabel ps ls a c → Relabel ps ls b d →
      Relabel ps ls (.imax a b) (.imax c d)

inductive Levels (ps ls : List VLevel) : Tree → Tree → Prop
  | bound (n) : Levels ps ls (.leaf (.bound n)) (.leaf (.bound n))
  | free (n t) : Levels ps ls (.leaf (.localAt n t)) (.leaf (.localAt n t))
  | sort {a b} : Relabel ps ls a b →
      Levels ps ls (.leaf (.sort (Universe.term a))) (.leaf (.sort (Universe.term b)))
  | const (id) {as bs} : List.Forall₂ (Relabel ps ls) as bs →
      Levels ps ls (.leaf (.const id (as.map Universe.term))) (.leaf (.const id (bs.map Universe.term)))
  | nat (n) : Levels ps ls (.leaf (.nat n)) (.leaf (.nat n))
  | str (cs) : Levels ps ls (.leaf (.str cs)) (.leaf (.str cs))
  | proj (n i) : Levels ps ls (.leaf (.proj n i)) (.leaf (.proj n i))
  | fork (k) {a b c d} : Levels ps ls a c → Levels ps ls b d →
      Levels ps ls (.fork k a b) (.fork k c d)

def closeOp (n target : Nat) := form "Close" [number n,number target]
def putOp (floor : Int) (xs ys : Opening.Args) :=
  form "Put" [Intern.int floor,.expression (Opening.refs xs),.expression (Opening.refs ys)]
def levelsOp (ps ls : List VLevel) :=
  form "Levels" [.expression (ps.map Universe.term),.expression (ls.map Universe.term)]

inductive Computed (ns : List Node) : Atom → Atom → Atom → Atom → Prop
  | opening {op d e out} : Opening.Certificate ns op d e out → Computed ns op d e out
  | closing {n ty id i j depth x} :
      Read ns id (.leaf (.localAt n ty)) → Read ns i x → Read ns j (x.close n ty depth) →
      Computed ns (closeOp n id) (number depth) (number i) (number j)
  | put {floor xs ys depth i j x} :
      Opening.Present ns xs → Opening.Present ns ys → Read ns i x →
      Read ns j (x.put floor (Opening.values xs) (Opening.values ys)) →
      Computed ns (putOp floor xs ys) (number depth) (number i) (number j)
  | levels {ps ls depth i j x y} :
      Read ns i x → Levels ps ls x y → Read ns j y →
      Computed ns (levelsOp ps ls) (number depth) (number i) (number j)

def substitution : ImageLaw where
  fact := Computed
  more inc h := by
    cases h with
    | opening proof => exact .opening (Opening.law.more inc proof)
    | closing target a b => exact .closing (target.more inc) (a.more inc) (b.more inc)
    | put xs ys a b => exact .put (xs.more inc) (ys.more inc) (a.more inc) (b.more inc)
    | levels a proof b => exact .levels (a.more inc) proof (b.more inc)

theorem Computed.opened {ns : List Node} {xs : Opening.Args} {d e out : Atom}
    (h : Computed ns (Opening.op xs) d e out) :
    Opening.Certificate ns (Opening.op xs) d e out := by
  generalize eq : Opening.op xs = op at h
  cases h with
  | opening proof => exact proof
  | closing | put | levels =>
    simp [Opening.op,openOp,Syntax.opening,form,closeOp,putOp,levelsOp] at eq

end Terms

end Mettapedia.Validation.Lean.PeTTa
