module

public import Mettapedia.Machines.ArgumentMask
public import Mettapedia.Machines.Places.SpineDomains
public import Mettapedia.Languages.Lean.Spec.ProofComparison

/-!
# Comparing selected arguments of two typed calls

The two calls must already be legal. There are two ways to save a
comparison. Proofs can be compared through the proposition obtained from
the prefix. A data comparison at a common synthesized type can also settle
the earlier argument that occupies its domain. Both casts to that domain
matter. A bare equality of untyped terms would give neither of them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.SpineDomains

open Lean4Lean
open _root_.Lean (DefinitionSafety)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Machines.Places.SpineCongruence
open Mettapedia.Machines.Places.TelescopeFormation
open Mettapedia.Machines.ArgumentBasis

/-- Slot information retained from the signature and two independent
checks of the operands. These checks do not compare the two calls. -/
structure Calls (n : Nat) where
  ext : Bool
  pg : ProjGuardPolicy
  env : Env
  eqs : Equation → Prop
  U : Nat
  V : Nat
  safety : DefinitionSafety
  context : List LocalDecl
  shape : Signature n
  levels : List VLevel
  left : Row n
  right : Row n
  automatic : Fin n → Bool
  enabled : Fin n → Bool
  closed : EnvClosed env eqs
  formed : FormedTelescope ext pg env eqs V safety [] shape.domains levels
  legal : ∀ l ∈ shape.us, l.WF U
  stable : ext = true → ProjGuardStable pg shape.us
  leftTyped : ∀ i, At ext pg env eqs U safety context shape left left i
  rightTyped : ∀ i, At ext pg env eqs U safety context shape right right i

namespace Calls

variable {n : Nat} (c : Calls n)

def plan := c.shape.plan c.automatic c.enabled

def rank (i : Fin n) :=
  have bound : i.val < c.levels.length := by
    rw [← c.formed.length_eq]
    exact Nat.lt_of_lt_of_le i.isLt c.shape.bound
  (c.levels[i.val]'bound).inst c.shape.us

def neededType (i : Fin n) := Expr.sort (c.rank i)
def leftType (i : Fin n) := c.shape.opened c.left i
def rightType (i : Fin n) := c.shape.opened c.right i

def Informs (i : Fin n) := ∃ k, Link c.plan k i

local notation "J" => TypedDefEq c.ext c.pg c.env c.eqs c.U c.safety c.context
local notation "Slot" => At c.ext c.pg c.env c.eqs c.U c.safety c.context c.shape c.left c.right

/-- The extra type information is needed only on a comparison
which also serves as a witness for an earlier position. -/
inductive Test (i : Fin n) : Prop where
  | plain (single : ¬ c.Informs i) (ok : Slot i)
  | shared (T : Expr) (value : J (c.left.atArg i) (c.right.atArg i) T)
      (left : J T (c.leftType i) (c.neededType i))
      (right : J T (c.rightType i) (c.neededType i))

/-- The declaration identifies the proof domains. A type argument
used as a domain has the indicated sort on both sides. -/
structure Licensed : Prop where
  proof : ∀ i, c.automatic i = true →
    Check.Lift c.ext c.pg c.env c.eqs c.U c.safety c.context (c.neededType i) (.sort .zero)
  source : ∀ i j, Link c.plan i j →
    J (c.neededType j) (c.leftType i) (c.neededType i) ∧
    J (c.neededType j) (c.rightType i) (c.neededType i)

theorem sameDomain {i : Fin n} (prior : ∀ j, j < i → Slot j) :
    J (c.leftType i) (c.rightType i) (c.neededType i) :=
  domain c.closed c.formed c.legal c.stable i prior

/-- A frequent case requiring no new comparison at the type slot.
After level substitution the expected sort occurs literally. -/
theorem literal (proofs : ∀ i, c.automatic i = true → c.rank i = .zero)
    (types : ∀ i j, Link c.plan i j →
      (c.shape.raw i).instL c.shape.us = c.neededType j) : c.Licensed where
  proof i yes := by
    rw [neededType, proofs i yes]
    exact .refl _
  source i j link := by
    have left := domain c.closed c.formed c.legal c.stable i
      (fun k _ => c.leftTyped k)
    have right := domain c.closed c.formed c.legal c.stable i
      (fun k _ => c.rightTyped k)
    change J (c.leftType i) (c.leftType i) (c.neededType i) at left
    change J (c.rightType i) (c.rightType i) (c.neededType i) at right
    have lx : c.leftType i = c.neededType j := by
      rw [leftType, Signature.opened, types i j link]; rfl
    have ry : c.rightType i = c.neededType j := by
      rw [rightType, Signature.opened, types i j link]; rfl
    exact ⟨by rw [← lx]; exact left,by rw [← ry]; exact right⟩

theorem compared {i : Fin n} (observed : c.Test i) : Slot i := by
  cases observed with
  | plain _ h => exact h
  | shared _ value left _ => exact .defeqDF left value

theorem informs {i j : Fin n} (link : Link c.plan i j) (observed : c.Test j) :
    J (c.left.atArg i) (c.right.atArg i) (c.neededType j) := by
  cases observed with
  | plain single => exact False.elim (single ⟨i,link⟩)
  | shared _ _ left right =>
    have domains := left.symm.trans right
    unfold leftType rightType at domains
    change Link (c.shape.plan c.automatic c.enabled) i j at link
    rw [Signature.read link,Signature.read link] at domains
    exact domains

theorem laws (license : c.Licensed) : Laws c.plan c.Test where
  prior i mark earlier := by
    have good := c.sameDomain (i := i) fun j lt => c.compared (earlier j lt)
    have equal := license.proof i mark _ _ good
    have both := TypedDefEq.proofs equal (c.leftTyped i) (c.rightTyped i)
    exact .shared _ both (good.trans good.symm) good
  later i j link observed := by
    obtain ⟨left,right⟩ := license.source i j link
    exact .shared _ (c.informs link observed) left right

/-- Equality of the two left-aligned spines is equivalent to all and
only the selected positive tests. -/
theorem exact_tests (license : c.Licensed) :
    (∀ i, Needed c.plan i → c.Test i) ↔
      ComparedLeftSpine c.ext c.pg c.env c.eqs c.U c.safety c.context
        c.shape.full c.left.args c.right.args (c.shape.result c.left) := by
  constructor
  · intro h
    exact complete fun i => c.compared (sufficient c.plan c.Test (c.laws license) h i)
  · intro h i _
    have all : ∀ j, Slot j := individual h
    have domains := c.sameDomain (i := i) fun j _ => all j
    exact .shared _ (all i) (domains.trans domains.symm) domains

/-- Fetch a finite machine word of exclusions. Arguments outside
the represented range are compared explicitly. Extra tests do not alter
the mathematical comparison of the two legal spines. -/
theorem scheduled (license : c.Licensed) {width start : Nat}
    (init : Initial c.plan width start) :
    (∀ i ∈ schedule c.plan width start, c.Test i) ↔
      ComparedLeftSpine c.ext c.pg c.env c.eqs c.U c.safety c.context
        c.shape.full c.left.args c.right.args (c.shape.result c.left) := by
  constructor
  · intro test
    have observed := admitted init c.Test (c.laws license) test
    exact complete fun i => c.compared (observed i)
  · intro h
    have roots := (c.exact_tests license).mpr h
    have all := sufficient c.plan c.Test (c.laws license) roots
    exact fun i _ => all i

/-- A successful comparison suffices for equality of the applications.
An unsuccessful one does not preclude a different head computation. -/
theorem application (license : c.Licensed) {f g : Expr} (head : J f g c.shape.full)
    (observed : ∀ i, Needed c.plan i → c.Test i) :
    J (f.appN c.left.args) (g.appN c.right.args) (c.shape.result c.left) :=
  left_spine_appN_congr head ((c.exact_tests license).mp observed)

end Calls

end Mettapedia.Machines.Places.SpineDomains
