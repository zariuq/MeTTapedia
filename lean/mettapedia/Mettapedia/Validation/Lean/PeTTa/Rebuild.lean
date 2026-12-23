module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.ArgumentValues
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Conclusion
public import Mettapedia.Validation.Lean.PeTTa.TermShape

/-!
# The recursive calls in a term image

Read the actual child operations from execution. The code increments
the cutoff in the second child exactly at a binder, and gives each
recursive call the state left by the preceding one.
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

open Serial (Outputs)

namespace Syntax

def descend (cutoff : Atom) (child : String) := form "kernel:below"
  [.var "op",.var "o",cutoff,.var child]
def shell := form "kernel:whole" [.var "kind",.var "c",.var "d"]
def increment := form "+" [.var "k",.var "under"]
def rebuild := form "let*" [.expression [
    .expression [.var "c",descend (.var "k") "a"],
    .expression [.var "d",descend increment "b"]],form "kernel:node" [shell]]
def rebuilt := casesOn (form "kernel:parts" [.var "form"]) [
  (form "Parts" [.var "kind",.var "under",.var "a",.var "b"],rebuild),(.symbol "Leaf",.var "e")]
def rebuildArgs := [Atom.var "op",.var "o",.var "k",.var "e",.var "form"]
def base (op o : Atom) (i : Nat) (e x : Atom) : Subst :=
  [("form",x),("e",e),("k",number i),("o",o),("op",op)]
def splitEnv (op o : Atom) (i : Nat) (e : Atom) (k : Branch) (a b : Atom) : Subst :=
  [("b",b),("a",a),("under",number k.under),("kind",.symbol k.name)] ++ base op o i e (k.node a b)

end Syntax

structure Traverses (p : Program) : Prop where
  shape : Shapes p
  entry : Definition p "kernel:rebuilt" Syntax.rebuildArgs Syntax.rebuilt
  below : FunctionAt p "kernel:below" 4
  node : FunctionAt p "kernel:node" 1

variable {p : Program} {s t : State} {op o e x a b out : Atom} {i : Nat} {k : Branch}

theorem Traverses.leaf (code : Traverses p) {l : Leaf}
    (call : Invokes p s "kernel:rebuilt" [op,o,number i,e,l.node] t [out]) :
    t = s ∧ out = e := by
  apply Applies.identified _ call
  apply code.entry.invoke (b := Syntax.base op o i e l.node) (by with_unfolding_all rfl)
  apply Returns.cases (bound := Syntax.base op o i e l.node) (code := .var "e")
    (code.shape.parts.dispatch.unary rfl (Returns.lookup _ _ rfl) (code.shape.leaf s l))
  · with_unfolding_all rfl
  · exact Returns.lookup _ _ rfl

theorem Traverses.branch (code : Traverses p)
    (call : Invokes p s "kernel:rebuilt" [op,o,number i,e,k.node a b] t [out]) :
    ∃ (u v : State) (c d : Atom),
      Invokes p s "kernel:below" [op,o,number i,a] u [c] ∧
      Invokes p u "kernel:below" [op,o,number (i + k.under),b] v [d] ∧
      Invokes p v "kernel:node" [k.node c d] t [out] := by
  let env := Syntax.splitEnv op o i e k a b
  have act := code.entry.invoked (b := Syntax.base op o i e (k.node a b))
    (by with_unfolding_all rfl) call
  obtain ⟨_,_,_,_,parts,selected,action⟩ := Gives.casesOn act
  obtain ⟨rfl,eq⟩ := parts.identify (code.shape.parts.dispatch.unary rfl
    (Returns.lookup _ _ rfl) (code.shape.split _ k a b))
  rw [(List.cons.inj eq).1] at selected
  with_unfolding_all change some (env,Syntax.rebuild) = some (_,_) at selected
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj selected)
  obtain ⟨_,_,steps,build⟩ := Gives.bindings action
  obtain ⟨_,_,c,first,pat,tail⟩ := steps.prefix
  have left := code.below.with_args rfl rfl (vs := [op,o,number i,a])
    (.cons (Returns.lookup _ _ rfl) (.cons (Returns.lookup _ _ rfl)
      (.cons (Returns.lookup _ _ rfl) (.cons (Returns.lookup _ _ rfl) (.nil _))))) first
  obtain ⟨_,_,d,second,matched,done⟩ := tail.prefix
  have keep := Serial.binding_preserves pat
  have right := code.below.with_args rfl rfl (vs := [op,o,number (i+k.under),b])
    (.cons (Returns.lookup _ _ (keep _ _ rfl)) (.cons (Returns.lookup _ _ (keep _ _ rfl))
      (.cons (Returns.add (i := i) (j := k.under) (Returns.lookup _ _ (keep _ _ rfl))
        (Returns.lookup _ _ (keep _ _ rfl))) (.cons (Returns.lookup _ _ (keep _ _ rfl)) (.nil _))))) second
  cases done
  obtain ⟨_,_,whole,node⟩ := code.node.unary_inv rfl build
  obtain ⟨rfl,shape⟩ := whole.identify (code.shape.whole.dispatch.ternary rfl
    (Returns.lookup _ _ (steps.extends_lookup _ _ rfl))
    (Returns.lookup _ _ (Serial.binding_preserves matched _ _ (Serial.bound_variable pat)))
    (Returns.lookup _ _ (Serial.bound_variable matched))
    (code.shape.assemble _ k c d))
  rw [(List.cons.inj shape).1] at node
  exact ⟨_,_,_,_,left,right,node⟩

end Terms

end Mettapedia.Validation.Lean.PeTTa
