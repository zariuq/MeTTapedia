module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalProjectionProof

/-!
# A transparent definition with a projection at its root

The second field of a proof of equivalence yields an implication.
The proposed definition preserves this projection as its actual
body. Replacing the ordinal preserves every name occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open _root_.Lean (Name)
open ReadbackScope (Reads)
open SelectedSpine (TermAt)
open FieldIndices (Scope)
open Files (Names)
open Ordinary (params)
open MixedFormation (Printed PolicyFor)
open NaturalEntailment (assertion consequence backward exampleAt)
open EquivalenceRecord (implies implication_type)
open NatLitArith (litE)
open PrintedNames (used)
open Lean4Lean (VLevel)

namespace FieldDefinition

variable {N : Type} {t : Theory} {U n i : Nat} {key : Name} {P : Name → Prop}

def typeAt (n : Nat) := implies (consequence (litE n)) (assertion (litE n))
def bodyAt (n i : Nat) := Expr.proj iffName i (exampleAt (litE n))
def entry (key : Name) (U n i : Nat) := ConstInfo.defnInfo key U (typeAt n) (bodyAt n i) .safe

theorem policy (legal : isQuotFamily key = false) (U n i : Nat) :
    PolicyFor .standard .open (entry key U n i) :=
  ⟨legal,by nofun⟩

theorem projection (numbers : NumericImport.Installed t) (current : t.revision = .v438)
    (record : IffInstalled t.visible) (grant : t.allow Features.projections iffName)
    (U n : Nat) :
    TypeGeneration.Proposition t U .safe [] (typeAt n) ∧
    Revision.Derives t U .safe [] (bodyAt n 1) (backward (litE n)) (typeAt n) := by
  obtain ⟨p,q,l,r⟩ := NaturalEntailment.maps (Γ := []) (U := U) numbers (numbers.basis.numeral n)
  exact ⟨implication_type numbers.closed q p,
    (EquivalenceRecord.projections current numbers.closed record grant p q l r).2.2⟩

theorem submission {env : Scope (Names N) (params U)} {a b : TermAt N (params U)}
    (type : Reads U P env a (typeAt n)) (body : Reads U P env b (bodyAt n 1))
    (key : Name) (j : Nat) :
    ∃ positive negative,
      Printed P env (entry key U n 1) positive ∧ Printed P env (entry key U n j) negative ∧
        used negative = used positive := by
  obtain ⟨_,other,same⟩ := NaturalEntailment.reindex_field body j
  refine ⟨_,_,.definition type body,.definition type other,?_⟩
  rw [PrintedNames.published,PrintedNames.published]
  exact congrArg (fun ns => used a ++ ((ns ++ []) ++ [])) same

theorem computes (valid : t.Valid) (stable : ProjectionUniverses.Stable t)
    (step : Revision.Single .standard t (entry key U n 1))
    (law : Revision.Derives t U .safe [] (bodyAt n 1) (backward (litE n)) (typeAt n))
    (free : t.env.lookup key = none) {V : Nat} {ls : List VLevel}
    (wf : ∀ l ∈ ls, l.WF V) (size : ls.length = U) :
    Revision.Derives (t.append [entry key U n 1]) V .safe [] (.const key ls)
      ((backward (litE n)).instL ls) ((typeAt n).instL ls) := by
  have more : Grows t (t.append [entry key U n 1]) :=
    Theory.grows_append (by simp [entry,ConstInfo.name,free]) (by simp)
  have visible : (t.append [entry key U n 1]).visible.lookup key = some (entry key U n 1) := by
    rw [Theory.visible,show (t.append [entry key U n 1]).revision = .v438 from valid.revision]
    exact Env.lookup_hideProofs (Env.lookup_extend_self _ (entry key U n 1))
  cases step with
  | definition _ _ dom val _ _ =>
    exact Revision.Derives.trans (.delta visible ⟨by nofun,by nofun⟩ rfl dom val wf size)
      ((stable.specialize valid.revision wf law).weakenTheory more)

end FieldDefinition
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
