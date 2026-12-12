module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparableFiringFrame
public import Mettapedia.Machines.AdmissionRewriting.Binary64Order
public import Mettapedia.Machines.PeTTaLeafEquality

/-! # Concrete stored-literal observers
These are literal comparisons, not unification with a pattern variable,
answer comparison up to renaming, or guest conversion. The cell instance
covers cells containing an integer at the observed cut. Big integers and
rationals here describe the representation *after* reader normalization.
The float input is the full binary64 payload, not a decimal spelling. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredDialectComparison
open Mettapedia.Logic.LP
open Mettapedia.Machines.AdmissionRewriting.MinMaxSWI (XR ofQ isNaN)
open Mettapedia.Machines.AdmissionRewriting.Binary64Order (bitsNum patVal negZeroBits)

inductive Leaf where
  | symbol (text : String) | truth (value : Bool) | string (text : String)
  | small (z : Int) | big (z : Int) | rational (q : Rat) | floatBits (bits : UInt64)
  | space (id : Nat) | intCell (id : Nat)
  deriving DecidableEq, Repr

inductive Class where
  | symbol (text : String) | truth (value : Bool) | string (text : String)
  | value (x : XR) | big (z : Int) | rational (q : Rat) | payload (bits : UInt64)
  | space (id : Nat) | cellValue (z : Int)
  deriving DecidableEq

inductive Observer where | heExact | heCompat | pettaStored
  deriving DecidableEq, Repr

abbrev Cells := Nat → Int

def classify (obs : Observer) (cells : Cells) : Leaf → Option Class
  | .symbol s => some (.symbol s)
  | .truth b => some (.truth b)
  | .string s => some (.string s)
  | .small z => some (.value (ofQ z))
  | .big z => if obs = .heExact then some (.value (ofQ z)) else some (.big z)
  | .rational q => if obs = .heExact then some (.value (ofQ q)) else some (.rational q)
  | .floatBits bits =>
    if obs = .pettaStored then some (.payload bits)
    else if isNaN (bitsNum bits) then none else some (.value (patVal bits))
  | .space h => if obs = .pettaStored then some (.space h) else none
  | .intCell h => if obs = .pettaStored then some (.cellValue (cells h)) else none

abbrev sig : LPSignature where
  constants := Leaf
  vars := Nat
  functionSymbols := Nat
  functionArity := id
  relationSymbols := Empty
  relationArity := Empty.elim
abbrev T := Term sig
def expr (kids : List T) : T := .app kids.length (fun i => kids[i])
def test (obs : Observer) (cells : Cells) (a b : T) := ComparableFiringFrame.accepts (classify obs cells) a b

def selfAllowed (obs : Observer) : Leaf → Bool
  | .space _ | .intCell _ => decide (obs = .pettaStored)
  | .floatBits b => decide (obs = .pettaStored) || !isNaN (bitsNum b)
  | _ => true

theorem leaf_domain (obs : Observer) (cells : Cells) (c : Leaf) :
    (classify obs cells c).isSome = selfAllowed obs c := by
  cases obs <;> cases c <;> simp [classify,selfAllowed] <;> split <;> simp_all

theorem petta_total (cells : Cells) (t : T) : PartialTermComparison.Good (classify .pettaStored cells) t := by
  induction t with
  | var => trivial
  | const c => change (classify .pettaStored cells c).isSome = true
               rw [leaf_domain]; cases c <;> rfl
  | app _ _ ih => exact ih

theorem petta_self (cells : Cells) (t : T) : test .pettaStored cells t t = true :=
  by
    exact (ComparableFiringFrame.matches_exact (σ := sig) (K := Class) (classify .pettaStored cells) t t).mpr
      ((PartialTermComparison.self_iff (σ := sig) (key := classify .pettaStored cells) t).mpr (petta_total cells t))

theorem he_any_subst (cells : Cells) (t : T) :
    (∀ θ : Subst sig, test .heExact cells (θ.applyTerm t) (θ.applyTerm t) = true) ↔
      PartialTermComparison.Good (classify .heExact cells) t ∧ t.freeVars = ∅ := by
  simp only [test,ComparableFiringFrame.matches_exact]
  exact PartialTermComparison.arbitrary_subst_iff (σ := sig) _ (bad := Leaf.intCell 0) rfl t

/-- Distinct cells may compare equal today and not tomorrow; no handle or
raw syntax in the compared pair has changed. -/
theorem cell_edit_changes_stored_comparison :
    let a : T := expr [.const (.intCell 0)]
    let b : T := expr [.const (.intCell 1)]
    test .pettaStored (fun _ => 5) a b = true ∧
    test .pettaStored (fun n => if n = 0 then 6 else 5) a b = false ∧
    test .heExact (fun _ => 5) a a = false := by decide +kernel

/-- PeTTa's numeric value observer and its stored-atom observer disagree
on a mixed equal number without either changing its own definition. -/
theorem different_petta_observers :
    Mettapedia.Machines.PeTTaLeafEquality.valueEq (.int 0) (.fin 0) = true ∧
    test .pettaStored (fun _ => 0) (.const (.small 0)) (.const (.floatBits negZeroBits)) = false ∧
    test .heExact (fun _ => 0) (.const (.small 0)) (.const (.floatBits negZeroBits)) = true := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredDialectComparison
