module

public import Mettapedia.Validation.Lean.PeTTa.Lists

/-!
# Binder depth in a PeTTa node

The partial application of the projection operator is stored as a leaf.
The argument of the resulting application is still traversed. A let
contains its type and value together as a Typed node, with a binder
only on the body.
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

inductive Branch where
  | app | lam | pi | letE | typed
  deriving DecidableEq

def Branch.name : Branch → String
  | .app => "App"
  | .lam => "Lam"
  | .pi => "Pi"
  | .letE => "Let"
  | .typed => "Typed"

def Branch.under : Branch → Nat
  | .app | .typed => 0
  | .lam | .pi | .letE => 1

def Branch.node (k : Branch) (a b : Atom) := form k.name [a,b]
def Branch.view (k : Branch) (a b : Atom) :=
  form "Parts" [.symbol k.name,number k.under,a,b]

inductive Leaf where
  | bound (i : Nat)
  | localAt (level type : Nat)
  | sort (l : Atom)
  | const (id : Nat) (ls : List Atom)
  | nat (n : Nat)
  | str (points : List Nat)
  | proj (parent field : Nat)

def Leaf.node : Leaf → Atom
  | .bound i => form "Bound" [number i]
  | .localAt m t => form "Local" [number m,number t]
  | .sort l => form "Sort" [l]
  | .const c ls => form "Const" [number c,.expression ls]
  | .nat n => form "Nat" [number n]
  | .str cs => form "Str" [.expression (cs.map number)]
  | .proj c i => form "Proj" [number c,number i]

def branches := [Branch.app,.lam,.pi,.letE,.typed]

namespace Syntax

def split := casesOn (.var "form")
  (branches.map (fun k => (k.node (.var "a") (.var "b"),k.view (.var "a") (.var "b"))) ++
    [(.var "_____",.symbol "Leaf")])
def whole := casesOn (.var "kind")
  (branches.map fun k => (.symbol k.name,k.node (.var "a") (.var "b")))

end Syntax

structure Shapes (p : Program) : Prop where
  parts : Definition p "kernel:parts" [.var "form"] Syntax.split
  whole : Definition p "kernel:whole" [.var "kind",.var "a",.var "b"] Syntax.whole
  tag : Serial.callable p "Parts" = false
  inert : ∀ k : Branch, Serial.callable p k.name = false

variable {p : Program} {s t : State} {a b out : Atom}

theorem Shapes.leaf (code : Shapes p) (s : State) (l : Leaf) :
    Applies p s "kernel:parts" [l.node] s [.symbol "Leaf"] := by
  let base : Subst := [("form",l.node)]
  apply code.parts.invoke (b := base) (by with_unfolding_all rfl)
  apply Returns.cases (bound := ("_____",l.node) :: base) (code := .symbol "Leaf")
    (Returns.lookup _ _ (a := l.node) rfl) _ (Returns.symbol _ _ _ _)
  cases l <;> with_unfolding_all rfl

theorem Shapes.split (code : Shapes p) (s : State) (k : Branch) (a b : Atom) :
    Applies p s "kernel:parts" [k.node a b] s [k.view a b] := by
  let base : Subst := [("form",k.node a b)]
  let env : Subst := [("b",b),("a",a)] ++ base
  apply code.parts.invoke (b := base) (by with_unfolding_all rfl)
  apply Returns.cases (bound := env) (code := k.view (.var "a") (.var "b"))
    (Returns.lookup _ _ (a := k.node a b) rfl)
  · cases k <;> with_unfolding_all rfl
  · exact Returns.fields (.cons (Returns.symbol _ _ _ _)
      (.cons (Returns.grounded _ _ _ _) (.cons (Returns.lookup _ _ rfl)
        (.cons (Returns.lookup _ _ rfl) (.nil _))))) rfl code.tag

theorem Shapes.assemble (code : Shapes p) (s : State) (k : Branch) (a b : Atom) :
    Applies p s "kernel:whole" [.symbol k.name,a,b] s [k.node a b] := by
  let env : Subst := [("b",b),("a",a),("kind",.symbol k.name)]
  apply code.whole.invoke (b := env) (by with_unfolding_all rfl)
  apply Returns.cases (bound := env) (code := k.node (.var "a") (.var "b"))
    (Returns.lookup _ _ (a := .symbol k.name) rfl)
  · cases k <;> with_unfolding_all rfl
  · have ordinary : DeclarativeSpec.controlForm (k.node (.var "a") (.var "b")) = false := by
      cases k <;> rfl
    exact Returns.pair ordinary (code.inert k) (Returns.lookup _ _ rfl) (Returns.lookup _ _ rfl)

theorem Shapes.reassembly (code : Shapes p) {k : Branch} {head depth x y : Atom}
    (read : Invokes p s "kernel:parts" [k.node a b] t [form "Parts" [head,depth,x,y]]) :
    t = s ∧ depth = number k.under ∧
      Applies p t "kernel:whole" [head,x,y] t [k.node a b] := by
  obtain ⟨rfl,same⟩ := (code.split s k a b).identified read
  cases same
  exact ⟨rfl,rfl,code.assemble _ _ _ _⟩

end Terms

end Mettapedia.Validation.Lean.PeTTa
