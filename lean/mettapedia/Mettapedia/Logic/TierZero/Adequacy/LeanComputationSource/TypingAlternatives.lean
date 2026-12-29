module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingPropositions

/-!
# Uniqueness up to a pair of propositions

The second pass through structural induction now has uniqueness of
universe levels available at every intermediate type. In particular,
if both function types are propositions, both instantiated codomains
are propositions. Nothing about equality of the indices of a proof
record is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (Name DefinitionSafety)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {x A B : Expr}
    {P : Name → Prop}

def RelatedTypes (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (A B : Expr) :=
  Path t U s Γ A B ∨ Proposition t U s Γ A ∧ Proposition t U s Γ B

theorem Compatible.proofs (ok : Generation t s) (inv : Inversion t U s P)
    (fields : ProofSelections t U s P) (levels : SortsUnique t U s P) :
    Compatible t U s P (RelatedTypes t U s) where
  path _ _ _ p := .inl p
  move _ _ _ _ _ ctx l r bridge := by
    rcases bridge with route | ⟨left,right⟩
    · exact .inl (l.symm.trans (route.trans r))
    · exact .inr ⟨levels.proposition ok ctx left l,levels.proposition ok ctx right r⟩
  sorts _ _ _ ctx pair := by
    rcases pair with route | ⟨left,_⟩
    · exact inv.sorts ctx route
    · exact (ok.sort_not_proposition inv ctx _ left).elim
  apply _ _ _ _ _ _ ctx first second pair := by
    rcases pair with route | ⟨left,right⟩
    · exact .inl ((inv.products ctx route).fill ok.closed first)
    · exact .inr ⟨Proposition.apply ok inv ctx left first,Proposition.apply ok inv ctx right second⟩
  bind _ _ _ _ _ ctx dom pair := by
    rcases pair with route | ⟨left,right⟩
    · exact .inl (route.product dom)
    · exact .inr ⟨Proposition.bind ok ctx dom left,Proposition.bind ok ctx dom right⟩
  letE _ _ _ _ _ _ arg pair := by
    rcases pair with route | ⟨left,right⟩
    · exact .inl (route.fill ok.closed arg)
    · exact .inr ⟨left.inst_ldecl ok.closed arg,right.inst_ldecl ok.closed arg⟩
  field _ _ _ _ _ _ _ _ ctx first second _ := .inr ⟨fields ctx first,fields ctx second⟩

theorem Generation.path_or_propositions (ok : Generation t s) (inv : Inversion t U s P)
    (fields : ProofSelections t U s P) (levels : SortsUnique t U s P)
    (ctx : Entered .introduced U P t s Γ)
    (left : Revision.Derives t U s Γ x x A) (right : Revision.Derives t U s Γ x x B) :
    Path t U s Γ A B ∨ Proposition t U s Γ A ∧ Proposition t U s Γ B :=
  ok.classify (.proofs ok inv fields levels) ctx left right

theorem Generation.nat_path (ok : Generation t s) (inv : Inversion t U s P)
    (fields : ProofSelections t U s P) (levels : SortsUnique t U s P)
    (ctx : Entered .introduced U P t s Γ) (hit : t.visible.lookup natName = some natInductInfo)
    (num : Revision.Derives t U s Γ x x NatLitArith.natE)
    (other : Revision.Derives t U s Γ x x B) : Path t U s Γ NatLitArith.natE B :=
  (ok.path_or_propositions inv fields levels ctx num other).resolve_right
    (fun pair => ok.nat_not_proposition inv ctx hit pair.1)

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
