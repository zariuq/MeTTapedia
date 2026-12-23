module

public import Mettapedia.GSLT.Compilation.Correctness.Binding.ApplicationFormation

/-!
# Shared formation evidence for repeated contexts

A shared derivation can use the same local signature and hypotheses
in thousands of rows. Check each field of that context once. Reuse an
entry only after comparing the full typing problem, including the depth,
ordered telescope, term and expected type. The same receipt reader checks
each resulting line.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.VerifiedFields

open Mettapedia.GSLT.Compilation.Correctness
open DependentJudgments

/-- Context and field receipts have different types. Equality of the
indices allows the checked evidence itself to move to the next use. -/
def same : (p q : Check) → Option (PLift (p = q))
  | @Check.scope n Γ, @Check.scope m Δ =>
    if h : n = m then by
      subst m
      exact if a : Γ = Δ then some ⟨congrArg Check.scope a⟩ else none
    else none
  | @Check.field n Γ t a, @Check.field m Δ u b =>
    if h : n = m then by
      subst m
      exact if e : Γ = Δ ∧ t = u ∧ a = b then some ⟨by rw [e.1,e.2.1,e.2.2]⟩ else none
    else none
  | _,_ => none

structure Certified (e : Entry) (q : Check) where
  data : q.Proof
  valid : Check.verify e q data

abbrev Cache (e : Entry) := List (Σ q, Certified e q)

variable (e : Entry) (fuel : Nat)

def make (q : Check) : Option (Certified e q) := do
  let pf ← ApplicationFormation.field e fuel q
  if ok : Check.verify e q pf then return ⟨pf,ok⟩
  else none

def cache (qs : List Check) : Cache e :=
  qs.filterMap fun q => (make e fuel q).map fun hit => ⟨q,hit⟩

def retrieve (c : Cache e) (q : Check) : Option (Certified e q) :=
  (c.findSome? fun ⟨p,h⟩ => (same p q).map fun eq => eq.down ▸ h) <|> make e fuel q

def supply (c : Cache e) : (qs : List Check) → Option (∀ j : Fin qs.length, Certified e (qs.get j))
  | [] => some (fun i => Fin.elim0 i)
  | q :: qs => do
    let head ← retrieve e fuel c q
    let rest ← supply c qs
    return fun i => Fin.cases (motive := fun j => Certified e ((q::qs).get j)) head rest i

structure Batch (e : Entry) (qs : List Check) where
  read : ∀ i : Fin qs.length, Certified e (qs.get i)

variable {e}

def Batch.evidence {qs} (b : Batch e qs) : Receipts qs := fun i => (b.read i).data

theorem Batch.checked {qs} (b : Batch e qs) : replay e qs b.evidence := by
  apply List.all_eq_true.mpr
  exact fun i _ => (b.read i).valid

theorem Batch.valid {qs} (b : Batch e qs) : Valid e qs :=
  (replay_iff e qs).mp ⟨_,b.checked⟩

#print axioms Batch.checked
#print axioms Batch.valid

end Mettapedia.Validation.GSLT.VerifiedFields
