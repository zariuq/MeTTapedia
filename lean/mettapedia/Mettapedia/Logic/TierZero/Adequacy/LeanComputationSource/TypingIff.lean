module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingProofRecords
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IffRecords
import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackApplications

/-!
# An observed field of the equivalence record

The two field domains depend only on the two parameters of the
receiver. The computed type therefore does not depend on which
convertible receiver was used to open the constructor telescope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name DefinitionSafety)
open ProjectionWalk (Parameters)

namespace TypeGeneration

variable {t : Theory} {U i : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {owner : Name}
    {S A x : Expr}

open EquivalenceRecord (carrier implies fields schema)

variable {p q B : Expr}

def EquivalenceOnly (t : Theory) :=
  ∀ n, t.allow Features.projections n = true → n = iffName ∧ IffInstalled t.visible

def component (i : Nat) (p q : Expr) := if i = 0 then implies p q else implies q p

theorem second_field (p q x : Expr) :
    Parameters (fields p q) [x] (.forallE (implies q p) (carrier p q).lift) := by
  rw [fields,implies]
  apply Parameters.apply
  rw [Expr.lift,Expr.inst_lift_self]
  exact .start

theorem field_domain (inside : i < 2)
    (walk : Parameters schema ([p,q] ++ (List.range i).map (fun j => Expr.proj iffName j x))
      (.forallE A B)) : A = component i p q := by
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
  · have eq := walk.unique (EquivalenceRecord.parameters p q)
    exact (Expr.forallE.inj eq).1
  · have eq := walk.unique (ReadbackWalk.join (EquivalenceRecord.parameters p q)
      (second_field p q (.proj iffName 0 x)))
    exact (Expr.forallE.inj eq).1

theorem EquivalenceOnly.proof_records (all : EquivalenceOnly t) : ProofRecords t := by
  intro _ _ _ _ _ _ _ _ _ _ _ head grant _ _ arity
  obtain ⟨rfl,name,_⟩ := all _ grant
  cases Option.some.inj (name.symm.trans head)
  rw [EquivalenceRecord.output_level arity]
  rfl

theorem Selection.iff (pick : Selection t U s Γ owner i x S A) (all : EquivalenceOnly t) :
    owner = iffName ∧ t.allow Features.projections owner = true ∧ i < 2 ∧
      ∃ p q, S = carrier p q ∧ A = component i p q := by
  obtain ⟨e,observed,_⟩ := pick
  cases observed with
  | @read _ _ _ _ _ _ _ _ _ _ _ _ _ _ us ps is _ _ _ _ _ _
      grant head ctor _ _ _ inside np ni size _ _ _ _ walk =>
    obtain ⟨rfl,name,make⟩ := all _ grant
    cases Option.some.inj (name.symm.trans head)
    cases Option.some.inj (make.symm.trans ctor)
    obtain rfl := List.length_eq_zero_iff.mp size
    obtain rfl := List.length_eq_zero_iff.mp ni
    obtain ⟨p,q,rfl⟩ := EquivalenceRecord.arguments np
    exact ⟨rfl,grant,inside,p,q,rfl,field_domain (x := e) inside (ReadbackApplications.forget walk)⟩

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
