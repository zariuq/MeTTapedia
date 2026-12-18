module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-!
# Reordering an inferred sort context

The order of implicitly typed variables can change when a pair of
arguments is swapped. Retain the declaration multiset and check
lookup at every name, including in the presence of shadowing.
An open operation's argument order and an occurrence's binding
telescope are separate data and stay fixed in this comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.DeclarationOrder

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match

abbrev Context := List (String × TypeExpr)

def check (xs ys : Context) : Bool :=
  decide (ys.Perm xs) && xs.all fun x => ys.lookup x.1 == xs.lookup x.1

theorem self (xs : Context) : check xs xs := by simp [check]

theorem lookup {xs ys : Context} (ok : check xs ys) (x : String) :
    ys.lookup x = xs.lookup x := by
  obtain ⟨perm,seen⟩ := Bool.and_eq_true_iff.mp ok
  have membership : ys.Perm xs := of_decide_eq_true perm
  by_cases found : ∃ t, (x,t) ∈ xs
  · obtain ⟨t,here⟩ := found
    exact beq_iff_eq.mp (List.all_eq_true.mp seen (x,t) here)
  · have missing (p : String × TypeExpr) (present : p ∈ xs) : x != p.1 := by
      apply bne_iff_ne.mpr
      exact fun eq => found ⟨p.2,eq.symm ▸ present⟩
    rw [List.lookup_eq_none_iff.mpr (fun p h => missing _ (membership.mem_iff.mp h)),
        List.lookup_eq_none_iff.mpr missing]

def atRule (q : RewriteRule) (xs : Context) := {q with typeContext := xs}
def atLaw (q : Equation) (xs : Context) := {q with typeContext := xs}

def matchesRule (q t : RewriteRule) : Bool :=
  check q.typeContext t.typeContext && decide (atRule q t.typeContext = t)

def matchesLaw (q t : Equation) : Bool :=
  check q.typeContext t.typeContext && decide (atLaw q t.typeContext = t)

theorem position {q : RewriteRule} {xs : List RewriteRule} (present : xs.any (matchesRule q)) :
    ∃ ys, check q.typeContext ys ∧ xs[xs.findIdx (matchesRule q)]? = some (atRule q ys) := by
  have lt := List.findIdx_lt_length_of_exists (List.any_eq_true.mp present)
  obtain ⟨seen,placed⟩ := Bool.and_eq_true_iff.mp (List.findIdx_getElem (w := lt))
  exact ⟨_,seen,by rw [List.getElem?_eq_getElem lt,of_decide_eq_true placed]⟩

theorem written {q : Equation} {xs : List Equation} (present : xs.any (matchesLaw q)) :
    ∃ ys, check q.typeContext ys ∧ atLaw q ys ∈ xs := by
  obtain ⟨_,here,ok⟩ := List.any_eq_true.mp present
  obtain ⟨seen,placed⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨_,seen,by rw [of_decide_eq_true placed]; exact here⟩

variable {q : RewriteRule} (raw : q.bindings = none) (xs : Context)

include raw

theorem incoming : Inputs.schematic.start (atRule q xs) = Inputs.schematic.start q := by
  simp [Inputs.start,Address.start,Inputs.sites,dependencySites,atRule,raw]

theorem left (x : Pattern) :
    Inputs.schematic.matchLeft (atRule q xs) x = Inputs.schematic.matchLeft q x := by
  simp [Inputs.matchLeft,Inputs.leftValue,atRule,raw]

theorem right (bs : Bindings) :
    ruleReduct? (atRule q xs) bs .schematic = ruleReduct? q bs .schematic := by
  simp [ruleReduct?,Inputs.sites,dependencySites,atRule,raw]

#print axioms lookup
#print axioms incoming
#print axioms left
#print axioms right

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.DeclarationOrder
