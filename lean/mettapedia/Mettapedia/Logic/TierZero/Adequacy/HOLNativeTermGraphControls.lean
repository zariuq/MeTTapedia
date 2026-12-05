import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphNamed
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphCanonical

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph.Controls
open Mettapedia.Languages.OpenTheory

private def x := Name.global "x"
private def y := Name.global "y"
private def a := Name.global "A"

private def betaPair := do
  let (g,t) ← mkType {} (.var a)
  let (g,vx) ← pushNamed g (.var x t)
  let (g,vy) ← pushNamed g (.var y t)
  let (g,lx) ← pushNamed g (.abs x t vx)
  let (g,ly) ← pushNamed g (.abs y t vy)
  let (g,p) ← pushNamed g (.app lx vx)
  let (g,q) ← pushNamed g (.app ly vx)
  let redex ← g.named[p]?
  let same ← g.named[q]?
  let arg ← g.named[vx]?
  return (redex.term == same.term, betaNamed? g p == some (redex.term,arg.term), (betaNamed? g q).isNone)

theorem alpha_shared_beta_distinct : betaPair = some (true,true,true) := by decide +kernel

private def siblings := do
  let (g,t) ← mkType {} (.var a)
  let (g,l) ← pushScope g 0 t
  let (g,r) ← pushScope g 0 t
  let (g,left) ← boundUse g l l
  let (g,right) ← boundUse g r r
  let lo ← g.uses[left]?
  let ro ← g.uses[right]?
  return (lo.term == ro.term, left != right, (absUse g l right).isNone,
    (boundUse g l r).isNone,(absUse g r right).isSome,!(closedB g lo.term))

theorem open_template_has_separate_owners : siblings = some (true,true,true,true,true,true) := by decide +kernel

/-- t(0) = x; t(n+1) = f t(n) t(n). Both positions cite the very same ID. -/
private def diamondSteps (fn : Id) : Nat → Graph → Id → Option (Graph × Id)
  | 0,g,root => some (g,root)
  | n+1,g,root => do
    let (g2,next) ← diamondSteps fn n g root
    let (g3,left) ← mkApp g2 fn next
    mkApp g3 left next

def diamondGraph (n : Nat) : Option (Graph × Id × Id) := do
  let (g,t) ← mkType {} (.var a)
  let (g,unary) ← mkArrow g t t
  let (g,binary) ← mkArrow g t unary
  let (g,f) ← mkFree g (Name.global "f") binary
  let (g,leaf) ← mkFree g x t
  let (g,root) ← diamondSteps f n g leaf
  return (g,t,root)

def diamondProfile (n : Nat) : Option (Nat × Nat × Nat) := do
  let (g,t,root) ← diamondGraph n
  let closed ← closeBody g x t root
  return (g.terms.size,closed.visited,closed.graph.terms.size)

/-- This small control runs inside Lean's kernel. -/
theorem memoized_diamond : diamondProfile 5 = some (12,12,23) := by decide +kernel

def unfoldedNodes : Nat → Nat
  | 0 => 1
  | n+1 => 3 + 2 * unfoldedNodes n

theorem unfoldedNodes_eq (n : Nat) : unfoldedNodes n + 3 = 2^(n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unfoldedNodes,show n+1+2 = (n+2)+1 by omega,pow_succ,← ih]; omega

/-- The same free node appears at two depths before x is abstracted. -/
private def differentDepths := do
  let (g,t) ← mkType {} (.var a)
  let (g,unary) ← mkArrow g t t
  let (g,binary) ← mkArrow g t unary
  let (g,f) ← mkFree g (Name.global "f") binary
  let (g,v) ← mkFree g x t
  let (g,owner) ← «abstract» g y t v
  let (g,applied) ← mkApp g owner v
  let (g,half) ← mkApp g f v
  let (g,whole) ← mkApp g half applied
  let c ← closeBody g x t whole
  let .app left right ← keyAt? c.graph c.root | none
  let .app _ direct ← keyAt? c.graph left | none
  let .app lam otherZero ← keyAt? c.graph right | none
  let .lam _ one ← keyAt? c.graph lam | none
  return (direct == otherZero,direct != one,keyAt? c.graph direct == some (TermKey.bound 0 t),
    keyAt? c.graph one == some (TermKey.bound 1 t))

theorem cache_key_contains_depth : differentDepths = some (true,true,true,true) := by decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph.Controls
